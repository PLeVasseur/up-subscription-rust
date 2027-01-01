// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Contributors to the Eclipse uProtocol Project

//! Pure, wire-neutral `#![no_std]` uSubscription core: relay descriptors and status
//! code points, expiry windows, a holder table generic over its capacity `H`, and the
//! subscription state-machine transitions. Serialized formats belong to the shell's
//! wire binding; nothing here encodes or decodes bytes.
//!
//! Each operation that the frozen Lean 4 specification defines is proved to refine it, in
//! the modules `UPProtocol.Spec.Execution.SubscriptionWire` and
//! `UPProtocol.Spec.Execution.Subscription`, with concrete non-vacuity witnesses in
//! `proofs/UpSubscriptionCore/Witness.lean`. The specification only refuses, so the
//! refusal reasons are defined here. The specification is `up-spec-lean4` `v0.12.1` at
//! commit `ef16835a8a83b422f54e35fefe436079d826e693` (recorded in `proofs/SPEC_PIN.json`).
//!
//! `PRODUCTION = NO-GO` · `SILICON_QUALIFICATION = NO-GO` · `ASIL-B = NO-GO` ·
//! `QEMU_EMULATED_ONLY` · `PRODUCT_QUALIFICATION_PASS = false`.
//!
//! # Example
//!
//! A service tracks one subscriber, renews it, and refuses a caller that does not fit:
//!
//! ```
//! use up_subscription_core::{
//!     ExpiryWindow, HolderTable, SubscriberHolder, SubscriptionState, TableFull,
//!     TopicRelation,
//! };
//! # fn main() -> Result<(), Box<dyn core::error::Error>> {
//! let lease = |caller_key, expiry_ms| SubscriberHolder {
//!     client_id: 7,
//!     caller_key,
//!     uses_peer: true,
//!     remote_forwarding: false,
//!     status: TopicRelation::Pending,
//!     window: ExpiryWindow { expiry_ms: Some(expiry_ms), period_ms: None },
//!     last_sample_ms: None,
//! };
//! let mut holders = HolderTable::<1>::new();
//! holders.upsert(lease(1, 1_000))?;
//! holders.upsert(lease(1, 2_000))?; // renewal
//! assert_eq!(holders.upsert(lease(2, 9_000)), Err(TableFull));
//!
//! let mut parts = SubscriptionState::new(0).into_parts();
//! parts.holders = holders;
//! let mut state = SubscriptionState::from_parts(parts)?;
//! state.age(1_500);
//! assert_eq!(state.holders().len(), 1); // the renewed lease is still alive
//! state.age(2_001);
//! assert!(state.holders().is_empty());
//! # Ok(())
//! # }
//! ```

#![no_std]
#![forbid(unsafe_code)]
#![deny(missing_docs)]
// `Debug` impls are compiled out for Charon, so the lint must be too.
#![cfg_attr(not(charon), deny(missing_debug_implementations))]

// Module dependencies are acyclic: `expiry` <- `relay` <- `holders` <- `state`.
mod expiry;
mod holders;
mod relay;
mod state;

pub use expiry::{ExpiryWindow, StopDebt};
pub use holders::{HolderTable, SubscriberHolder, TableFull};
pub use relay::{
    is_valid_ttl, AuthorityClass, RelayError, RelayKind, RelayRequest, RelayVersion,
    StatusCodeError, SubscriptionRelay, TopicAddress, TopicCheckRequest, TopicError, TopicPolicy,
    TopicRelation, DEFAULT_RELAY_TTL_MS, MAX_RELAY_TTL_MS, MAX_TIMESTAMP_MS,
};
pub use state::{
    AttemptPhase, AttemptTiming, RemoteAttempt, ResetCaller, ResetError, StateParts,
    StatePartsError, StateRefusal, SubscriptionState, SERVICE_CALLER_TYPE,
};
