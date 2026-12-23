<!-- SPDX-License-Identifier: Apache-2.0 -->
# up-subscription-rust (proven from scratch)

The [uProtocol](https://github.com/eclipse-uprotocol) uSubscription service for Rust, grown slice
by slice with machine-checked evidence. Its safety core decides subscription relays, holder
lifetimes and the remote Subscribe/Unsubscribe state machine on typed values; it encodes no
bytes and depends on no wire format. The serialized formats belong to the shell's wire binding.

**PRODUCTION = NO-GO · SILICON_QUALIFICATION = NO-GO · ASIL-B = NO-GO.** No qualified
toolchain build, ECU silicon or safety case exists yet.

## Layout

| Path | Contents |
|---|---|
| `safety-core/` | Cargo workspace with `up-subscription-core`: Rust Edition 2021, MSRV 1.88, `#![no_std]`, `#![forbid(unsafe_code)]`, no external dependencies, its own `Cargo.lock`. |
| `proofs/` | Lean 4 refinement proofs of the Charon/Aeneas extraction of `safety-core` against the pinned `up-spec-lean4` specification (see below). |
| `verification/` | Slice manifests and adapters for the shared `up-verify-harness` toolbox. |

## Specification pin

The proofs, the oracle and every vendored file under `proofs/UPProtocol/` use
[`up-spec-lean4`](https://github.com/PLeVasseur/up-spec-lean4) commit
`695061f85c74c347e10ea158906f6d5efc818c8a`, the only commit that `up-verify-harness` v1.0.0 accepts.
It predates the split that moves the Protobuf rendering out of the neutral modules, so
`Execution.SubscriptionWire` still reaches `Basics.Proto` and its payload fields hold bytes.
The core produces no bytes. The theorems relate its typed values to those fields, including
field 1, which is `Proto.uri` of the relay's topic.

## What the shell supplies

Authority names stay in the shell. It gives each distinct canonical name one `u64` key and passes
the key with the name's `AuthorityClass`. For both endpoints the binding must obtain the class
and key atomically from one canonical entry in the same table. The Edition 2024 shell should
use a checked handle and test that mismatched class/key pairs cannot enter a request.
The core compares keys to refuse a relay whose two ends
are one service instance, and returns the topic with its key so the binding can serialize it. The
proofs assume that the shell's table is injective: one name with two keys would be two authorities
to the core. Caller keys work the same way.

## Verification

Each slice is checked by `up-verify-harness` `verify_slice.sh`: workspace boundaries, `cargo fmt`,
Clippy with `-D warnings`, tests and doctests, MSRV 1.88, Miri on four targets, the Charon →
Aeneas → Lean proof gate with `leanchecker --fresh` and a kernel axiom sweep, a differential
oracle against the Lean specification with a production mutant, and a target ELF audit with
QEMU smoke runs.
