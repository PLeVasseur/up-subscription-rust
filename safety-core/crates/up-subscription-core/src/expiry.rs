// Copyright (c) 2026 Contributors to the Eclipse uProtocol Project
// SPDX-License-Identifier: Apache-2.0

//! Subscription expiry windows, lease coverage, and stop-debt accounting.

/// Holder or upstream lifetime and sampling interval preferences (spec `Options`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct ExpiryWindow {
    /// Optional inclusive absolute expiration instant in Unix milliseconds.
    pub expiry_ms: Option<u64>,
    /// Optional requested sampling interval in milliseconds.
    pub period_ms: Option<u32>,
}

impl PartialEq for ExpiryWindow {
    fn eq(&self, other: &Self) -> bool {
        same_instant(self.expiry_ms, other.expiry_ms) & same_period(self.period_ms, other.period_ms)
    }
}

impl Eq for ExpiryWindow {}

pub(crate) const fn same_instant(first: Option<u64>, second: Option<u64>) -> bool {
    match (first, second) {
        (Some(a), Some(b)) => a == b,
        (None, None) => true,
        _ => false,
    }
}

const fn same_period(first: Option<u32>, second: Option<u32>) -> bool {
    match (first, second) {
        (Some(a), Some(b)) => a == b,
        (None, None) => true,
        _ => false,
    }
}

impl ExpiryWindow {
    /// The window with neither a lifetime nor a sampling bound (spec `{}`).
    pub const fn unbounded() -> Self {
        ExpiryWindow {
            expiry_ms: None,
            period_ms: None,
        }
    }

    /// Report whether the window is still alive at `now_ms` (spec `alive`, inclusive).
    #[must_use]
    pub const fn is_alive(self, now_ms: u64) -> bool {
        !matches!(self.expiry_ms, Some(limit) if now_ms > limit)
    }

    /// Report whether this shared window covers a subscriber's lifetime and period (spec `covers`).
    #[must_use]
    pub const fn covers(self, desired: ExpiryWindow) -> bool {
        let e = (self.expiry_ms, desired.expiry_ms);
        let p = (self.period_ms, desired.period_ms);
        !matches!(e, (Some(_), None))
            & !matches!(e, (Some(s), Some(d)) if d > s)
            & !matches!(p, (Some(_), None))
            & !matches!(p, (Some(s), Some(d)) if s > d)
    }

    /// Merge two demands: longest lifetime and fastest period, omission dominating both
    /// (spec `mergeOptions`).
    pub const fn merge(self, other: ExpiryWindow) -> ExpiryWindow {
        ExpiryWindow {
            expiry_ms: match (self.expiry_ms, other.expiry_ms) {
                (Some(a), Some(b)) => Some(if a >= b { a } else { b }),
                _ => None,
            },
            period_ms: match (self.period_ms, other.period_ms) {
                (Some(a), Some(b)) => Some(if a <= b { a } else { b }),
                _ => None,
            },
        }
    }
}

/// Summary of logical remote Unsubscribe obligations in the current generation.
///
/// It abstracts spec fields `unresolved`, `pendingStops` (by count) and
/// `latestStopCmd`/`settledStops` (by `State.lastStopConfirmed`). Active stop calls are
/// tracked by the state's Unsubscribe slot, never by a counter.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct StopDebt {
    /// Whether an ended unconfirmed stop left unresolved debt (spec `unresolved`).
    pub unresolved: bool,
    /// Distinct logical stop commands still awaiting positive confirmation.
    pub pending_stop_count: u32,
    /// Whether the latest issued logical stop has been positively confirmed.
    pub latest_confirmed: bool,
}

impl PartialEq for StopDebt {
    fn eq(&self, other: &Self) -> bool {
        (self.unresolved == other.unresolved)
            & (self.pending_stop_count == other.pending_stop_count)
            & (self.latest_confirmed == other.latest_confirmed)
    }
}

impl Eq for StopDebt {}

impl StopDebt {
    /// No outstanding or settled stop in this generation (the spec `reset` values).
    pub const fn cleared() -> Self {
        StopDebt {
            unresolved: false,
            pending_stop_count: 0,
            latest_confirmed: false,
        }
    }
}
