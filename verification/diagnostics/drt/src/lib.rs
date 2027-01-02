// SPDX-License-Identifier: Apache-2.0
//! Deterministic Rust-vs-Lean Differential Random Testing (DRT) harness for `up-subscription-core`.
//!
//! Generates 660 deterministic randomized + adversarial boundary vectors across expiry windows,
//! status code points, wire-neutral relay descriptors, dynamic consumer sampling, bounded
//! `HolderTable<4>` operations, and multi-step `SubscriptionState<4>` transitions, evaluates
//! every vector through `up-subscription-core`, and cross-checks 100% verdict-for-verdict
//! agreement against the compiled Lean 4 `up-subscription-drt` oracle
//! (`UPProtocol.Spec.Execution.Subscription` and `UPProtocol.Spec.Execution.SubscriptionWire`).

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use up_subscription_core::{
    AttemptPhase, AttemptTiming, AuthorityClass, ExpiryWindow, HolderTable, MAX_RELAY_TTL_MS,
    MAX_TIMESTAMP_MS, RelayKind, RelayRequest, RelayVersion, RemoteAttempt, ResetCaller,
    ResetError, StateParts, StatusCodeError, StopDebt, SubscriberHolder, SubscriptionRelay,
    SubscriptionState, TopicAddress, TopicCheckRequest, TopicPolicy, TopicRelation, is_valid_ttl,
};

/// Fixed seed (`"UPSUBDRT"`) for reproducible deterministic DRT vector generation.
pub const DEFAULT_SEED: u64 = 0x5550_5355_4244_5254;

/// Total number of deterministic vectors enforced by the DRT harness (`>= 500`).
pub const TOTAL_VECTORS: usize = 660;

/// Number of perturbed-input live-oracle negative control probes (one per category).
pub const LIVE_NEGATIVE_CONTROLS: usize = 6;

const EXPIRY_VECTORS: usize = 100;
const CODE_VECTORS: usize = 60;
const RELAY_VECTORS: usize = 140;
const SAMPLE_VECTORS: usize = 80;
const HOLDERS_VECTORS: usize = 140;
const STATE_VECTORS: usize = 140;

const H_CAP: usize = 4;

/// Single DRT vector paired with its wire input line and expected Rust verdict line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrtCase {
    /// Stable vector identifier (e.g. `expiry_000`).
    pub id: String,
    /// Input line sent to the Lean 4 oracle on stdin.
    pub input: String,
    /// Verdict line computed by `up-subscription-core`.
    pub rust_verdict: String,
}

/// One verdict mismatch between `up-subscription-core` and the Lean 4 oracle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Divergence {
    /// Zero-based index in the corpus.
    pub index: usize,
    /// Vector identifier.
    pub id: String,
    /// Exact input vector sent to the oracle.
    pub input: String,
    /// Verdict produced by `up-subscription-core`.
    pub rust_verdict: String,
    /// Verdict produced by the Lean 4 oracle.
    pub lean_verdict: String,
}

/// Summary of a differential cross-check run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrtReport {
    /// Total number of vectors evaluated.
    pub total: usize,
    /// Number of vectors with exact verdict-for-verdict agreement.
    pub matched: usize,
    /// All observed divergences (empty on pass).
    pub divergences: Vec<Divergence>,
}

/// Deterministic SplitMix64 PRNG (zero external dependencies).
#[derive(Debug, Clone)]
struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }

    fn range_u64(&mut self, bound: u64) -> u64 {
        if bound == 0 {
            return 0;
        }
        self.next_u64() % bound
    }

    fn pick_version(&mut self) -> RelayVersion {
        if self.next_bool() {
            RelayVersion::V4
        } else {
            RelayVersion::V3
        }
    }

    fn pick_kind(&mut self) -> RelayKind {
        if self.next_bool() {
            RelayKind::Subscribe
        } else {
            RelayKind::Unsubscribe
        }
    }

    fn pick_relation(&mut self) -> TopicRelation {
        match self.range_u64(3) {
            0 => TopicRelation::Off,
            1 => TopicRelation::Pending,
            _ => TopicRelation::Active,
        }
    }

    fn pick_opt_u64(&mut self) -> Option<u64> {
        match self.range_u64(10) {
            0..=2 => None,
            3 => Some(0),
            4 => Some(1),
            5 => Some(1_000),
            6 => Some(2_000),
            7 => Some(MAX_TIMESTAMP_MS),
            8 => Some(MAX_TIMESTAMP_MS.saturating_add(1)),
            _ => Some(if self.next_bool() {
                u64::MAX
            } else {
                self.range_u64(5_000)
            }),
        }
    }

    fn pick_opt_u32(&mut self) -> Option<u32> {
        match self.range_u64(8) {
            0..=2 => None,
            3 => Some(0),
            4 => Some(1),
            5 => Some(10),
            6 => Some(u32::MAX),
            _ => Some(u32::try_from(self.range_u64(500)).unwrap_or_default()),
        }
    }

    fn pick_window(&mut self) -> ExpiryWindow {
        ExpiryWindow {
            expiry_ms: self.pick_opt_u64(),
            period_ms: self.pick_opt_u32(),
        }
    }

    fn pick_ttl(&mut self) -> u64 {
        match self.range_u64(8) {
            0 => 0,
            1 => 1,
            2 => 300_000,
            3 => MAX_RELAY_TTL_MS,
            4 => MAX_RELAY_TTL_MS.saturating_add(1),
            5 => u64::MAX,
            _ => self.range_u64(100_000).saturating_add(1),
        }
    }
}

fn b_str(b: bool) -> &'static str {
    if b { "1" } else { "0" }
}

fn ver_code(v: RelayVersion) -> u8 {
    match v {
        RelayVersion::V3 => 0,
        RelayVersion::V4 => 1,
    }
}

fn rel_code(r: TopicRelation) -> u8 {
    match r {
        TopicRelation::Off => 0,
        TopicRelation::Pending => 1,
        TopicRelation::Active => 2,
    }
}

fn rel_str(r: TopicRelation) -> &'static str {
    match r {
        TopicRelation::Off => "off",
        TopicRelation::Pending => "pending",
        TopicRelation::Active => "active",
    }
}

fn kind_code(k: RelayKind) -> u8 {
    match k {
        RelayKind::Subscribe => 0,
        RelayKind::Unsubscribe => 1,
    }
}

fn kind_str(k: RelayKind) -> &'static str {
    match k {
        RelayKind::Subscribe => "start",
        RelayKind::Unsubscribe => "stop",
    }
}

fn phase_code(p: AttemptPhase) -> u8 {
    match p {
        AttemptPhase::Live => 0,
        AttemptPhase::TimedOut => 1,
        AttemptPhase::Queued => 2,
        AttemptPhase::Superseded => 3,
    }
}

fn phase_str(p: AttemptPhase) -> &'static str {
    match p {
        AttemptPhase::Live => "live",
        AttemptPhase::TimedOut => "timed_out",
        AttemptPhase::Queued => "queued",
        AttemptPhase::Superseded => "superseded",
    }
}

fn opt_u64_str(v: Option<u64>) -> String {
    match v {
        None => "-".to_owned(),
        Some(n) => n.to_string(),
    }
}

fn opt_u32_str(v: Option<u32>) -> String {
    match v {
        None => "-".to_owned(),
        Some(n) => n.to_string(),
    }
}

fn fmt_window(w: ExpiryWindow) -> String {
    format!("{}/{}", opt_u64_str(w.expiry_ms), opt_u32_str(w.period_ms))
}

fn authority_from_code(code: u64) -> AuthorityClass {
    match code {
        0 => AuthorityClass::Local,
        1 => AuthorityClass::Wildcard,
        2 => AuthorityClass::Invalid,
        _ => AuthorityClass::Named,
    }
}

fn holder_for_policy(
    ver: RelayVersion,
    remote_cfg: bool,
    key: u64,
    client_id: u32,
    status: TopicRelation,
    window: ExpiryWindow,
    last_sample_ms: Option<u64>,
) -> SubscriberHolder {
    let remote_forwarding = (key % 2) == 1;
    let uses_peer = remote_cfg && (matches!(ver, RelayVersion::V3) || remote_forwarding);
    SubscriberHolder {
        client_id,
        caller_key: key,
        uses_peer,
        remote_forwarding,
        status,
        window,
        last_sample_ms,
    }
}

fn fmt_holder_tokens(h: &SubscriberHolder) -> String {
    format!(
        "{} {} {} {} {} {}",
        h.caller_key,
        h.client_id,
        rel_code(h.status),
        opt_u64_str(h.window.expiry_ms),
        opt_u32_str(h.window.period_ms),
        opt_u64_str(h.last_sample_ms),
    )
}

fn fmt_table_holders(table: &HolderTable<H_CAP>) -> String {
    let mut parts = Vec::new();
    for idx in 0..H_CAP {
        if let Some(h) = table.row(idx) {
            parts.push(format!("{}:{}", h.caller_key, rel_str(h.status)));
        }
    }
    if parts.is_empty() {
        "-".to_owned()
    } else {
        parts.join(",")
    }
}

fn fmt_attempt_slot(slot: Option<&RemoteAttempt>) -> String {
    match slot {
        None => "-".to_owned(),
        Some(a) => format!(
            "{}:{}:{}:{}",
            a.attempt_id(),
            phase_str(a.phase()),
            a.due_ms(),
            a.rpc_due_ms()
        ),
    }
}

/// Build a `RemoteAttempt` solely through the public `SubscriptionState::plan_attempt` and
/// `RemoteAttempt::{time_out, queue, supersede}` APIs.
#[derive(Debug, Clone, Copy)]
struct CallSpec {
    id: u64,
    episode: u64,
    kind: RelayKind,
    due: u64,
    options: ExpiryWindow,
    phase: AttemptPhase,
    seq: u64,
    rpc_due: u64,
}

fn build_attempt(spec: CallSpec) -> Result<RemoteAttempt, String> {
    let mut p = SubscriptionState::<0>::new(0).into_parts();
    p.episode = spec.episode;
    p.next_attempt_id = spec.id;
    p.sequence = spec.seq;
    let helper = SubscriptionState::from_parts(p)
        .map_err(|e| format!("helper state rejected: {:?}", e.refusal))?;
    let timing = AttemptTiming {
        timeout_ms: spec.due,
        rpc_deadline_ms: spec.rpc_due,
    };
    let mut a = helper
        .plan_attempt(spec.kind, timing, spec.options)
        .ok_or_else(|| "helper plan_attempt unexpectedly overflowed".to_owned())?;
    match spec.phase {
        AttemptPhase::Live => {}
        AttemptPhase::TimedOut => {
            a.time_out(RelayVersion::V4, spec.due, spec.id);
        }
        AttemptPhase::Queued => {
            a.time_out(RelayVersion::V4, spec.due, spec.id);
            a.queue(spec.id);
        }
        AttemptPhase::Superseded => {
            a.supersede();
        }
    }
    if a.phase() != spec.phase {
        return Err(format!(
            "failed to construct attempt in phase {:?} for kind {:?} (got {:?})",
            spec.phase,
            spec.kind,
            a.phase()
        ));
    }
    Ok(a)
}

fn fmt_call_spec_tokens(spec: Option<CallSpec>) -> String {
    match spec {
        None => "0 0 0 0 0 - - 0 0 0".to_owned(),
        Some(c) => format!(
            "1 {} {} {} {} {} {} {} {} {}",
            c.id,
            c.episode,
            kind_code(c.kind),
            c.due,
            opt_u64_str(c.options.expiry_ms),
            opt_u32_str(c.options.period_ms),
            phase_code(c.phase),
            c.seq,
            c.rpc_due,
        ),
    }
}

// ============================================================================
// Category 1: `expiry`
// ============================================================================

fn eval_expiry_case(
    id: String,
    w1: ExpiryWindow,
    w2: ExpiryWindow,
    now_ms: u64,
    kind: RelayKind,
    ttl_ms: u64,
) -> DrtCase {
    let input = format!(
        "expiry {id} {} {} {} {} {now_ms} {} {ttl_ms}",
        opt_u64_str(w1.expiry_ms),
        opt_u32_str(w1.period_ms),
        opt_u64_str(w2.expiry_ms),
        opt_u32_str(w2.period_ms),
        kind_code(kind),
    );
    let a1 = w1.is_alive(now_ms);
    let a2 = w2.is_alive(now_ms);
    let c12 = w1.covers(w2);
    let c21 = w2.covers(w1);
    let merged = w1.merge(w2);
    let adm = kind.admits_window(w1);
    let ttl_ok = is_valid_ttl(ttl_ms);
    let debt = StopDebt::cleared();
    let rust_verdict = format!(
        "expiry {id} {} {} {} {} {} {} {} {} {} {}",
        b_str(a1),
        b_str(a2),
        b_str(c12),
        b_str(c21),
        fmt_window(merged),
        b_str(adm),
        b_str(ttl_ok),
        b_str(debt.unresolved),
        debt.pending_stop_count,
        b_str(debt.latest_confirmed),
    );
    DrtCase {
        id,
        input,
        rust_verdict,
    }
}

fn generate_expiry_cases(rng: &mut Rng) -> Vec<DrtCase> {
    let mut out = Vec::with_capacity(EXPIRY_VECTORS);
    let boundaries: [(ExpiryWindow, ExpiryWindow, u64, RelayKind, u64); 12] = [
        (
            ExpiryWindow::unbounded(),
            ExpiryWindow::unbounded(),
            0,
            RelayKind::Subscribe,
            1,
        ),
        (
            ExpiryWindow {
                expiry_ms: Some(1_000),
                period_ms: Some(10),
            },
            ExpiryWindow {
                expiry_ms: Some(1_000),
                period_ms: Some(10),
            },
            1_000,
            RelayKind::Subscribe,
            300_000,
        ),
        (
            ExpiryWindow {
                expiry_ms: Some(1_000),
                period_ms: Some(20),
            },
            ExpiryWindow {
                expiry_ms: Some(1_000),
                period_ms: Some(10),
            },
            1_001,
            RelayKind::Subscribe,
            0,
        ),
        (
            ExpiryWindow {
                expiry_ms: Some(MAX_TIMESTAMP_MS),
                period_ms: Some(0),
            },
            ExpiryWindow {
                expiry_ms: Some(0),
                period_ms: Some(u32::MAX),
            },
            MAX_TIMESTAMP_MS,
            RelayKind::Subscribe,
            MAX_RELAY_TTL_MS,
        ),
        (
            ExpiryWindow {
                expiry_ms: Some(MAX_TIMESTAMP_MS.saturating_add(1)),
                period_ms: None,
            },
            ExpiryWindow::unbounded(),
            u64::MAX,
            RelayKind::Subscribe,
            MAX_RELAY_TTL_MS.saturating_add(1),
        ),
        (
            ExpiryWindow {
                expiry_ms: Some(u64::MAX),
                period_ms: Some(u32::MAX),
            },
            ExpiryWindow {
                expiry_ms: Some(u64::MAX),
                period_ms: Some(0),
            },
            u64::MAX,
            RelayKind::Unsubscribe,
            u64::MAX,
        ),
        (
            ExpiryWindow {
                expiry_ms: Some(500),
                period_ms: Some(5),
            },
            ExpiryWindow {
                expiry_ms: None,
                period_ms: None,
            },
            501,
            RelayKind::Unsubscribe,
            0,
        ),
        (
            ExpiryWindow {
                expiry_ms: None,
                period_ms: Some(5),
            },
            ExpiryWindow {
                expiry_ms: Some(500),
                period_ms: Some(10),
            },
            500,
            RelayKind::Subscribe,
            1,
        ),
        (
            ExpiryWindow {
                expiry_ms: Some(0),
                period_ms: Some(10),
            },
            ExpiryWindow {
                expiry_ms: Some(1),
                period_ms: Some(5),
            },
            0,
            RelayKind::Subscribe,
            MAX_RELAY_TTL_MS,
        ),
        (
            ExpiryWindow {
                expiry_ms: Some(0),
                period_ms: Some(10),
            },
            ExpiryWindow {
                expiry_ms: Some(0),
                period_ms: Some(20),
            },
            1,
            RelayKind::Subscribe,
            0,
        ),
        (
            ExpiryWindow {
                expiry_ms: Some(2_000),
                period_ms: None,
            },
            ExpiryWindow {
                expiry_ms: Some(1_000),
                period_ms: Some(50),
            },
            1_500,
            RelayKind::Subscribe,
            42,
        ),
        (
            ExpiryWindow {
                expiry_ms: Some(100),
                period_ms: Some(100),
            },
            ExpiryWindow {
                expiry_ms: Some(200),
                period_ms: Some(50),
            },
            250,
            RelayKind::Unsubscribe,
            MAX_RELAY_TTL_MS.saturating_add(1),
        ),
    ];
    for (idx, (w1, w2, now, kind, ttl)) in boundaries.into_iter().enumerate() {
        out.push(eval_expiry_case(
            format!("expiry_{idx:03}"),
            w1,
            w2,
            now,
            kind,
            ttl,
        ));
    }
    for idx in out.len()..EXPIRY_VECTORS {
        let w1 = rng.pick_window();
        let w2 = rng.pick_window();
        let now = match rng.range_u64(6) {
            0 => 0,
            1 => w1.expiry_ms.unwrap_or(1_000),
            2 => w1.expiry_ms.unwrap_or(1_000).saturating_add(1),
            3 => MAX_TIMESTAMP_MS,
            4 => u64::MAX,
            _ => rng.range_u64(5_000),
        };
        let kind = rng.pick_kind();
        let ttl = rng.pick_ttl();
        out.push(eval_expiry_case(
            format!("expiry_{idx:03}"),
            w1,
            w2,
            now,
            kind,
            ttl,
        ));
    }
    out
}

// ============================================================================
// Category 2: `code`
// ============================================================================

fn eval_code_case(
    id: String,
    ver: RelayVersion,
    rel: TopicRelation,
    kind: RelayKind,
    raw_code: Option<u64>,
) -> DrtCase {
    let input = format!(
        "code {id} {} {} {} {}",
        ver_code(ver),
        rel_code(rel),
        kind_code(kind),
        opt_u64_str(raw_code),
    );
    let major = ver.major();
    let mres = kind.method_resource();
    let tag = rel.code(ver);
    let dec = TopicRelation::from_code(ver, raw_code);
    let dec_str = match dec {
        None => "none",
        Some(r) => rel_str(r),
    };
    let try_str = match TopicRelation::try_from_code(ver, raw_code) {
        Ok(r) => format!("ok:{}", rel_str(r)),
        Err(StatusCodeError::Missing) => "err:missing".to_owned(),
        Err(StatusCodeError::Unknown) => "err:unknown".to_owned(),
    };
    let rust_verdict = format!("code {id} {major} {mres} {tag} {dec_str} {try_str}");
    DrtCase {
        id,
        input,
        rust_verdict,
    }
}

fn generate_code_cases(rng: &mut Rng) -> Vec<DrtCase> {
    let mut out = Vec::with_capacity(CODE_VECTORS);
    let raw_probes = [
        None,
        Some(0),
        Some(1),
        Some(2),
        Some(3),
        Some(4),
        Some(255),
        Some(u64::MAX),
    ];
    let mut idx = 0usize;
    for ver in [RelayVersion::V3, RelayVersion::V4] {
        for raw in raw_probes {
            let rel = match idx % 3 {
                0 => TopicRelation::Off,
                1 => TopicRelation::Pending,
                _ => TopicRelation::Active,
            };
            let kind = if idx.is_multiple_of(2) {
                RelayKind::Subscribe
            } else {
                RelayKind::Unsubscribe
            };
            out.push(eval_code_case(
                format!("code_{idx:03}"),
                ver,
                rel,
                kind,
                raw,
            ));
            idx += 1;
        }
    }
    while out.len() < CODE_VECTORS {
        let ver = rng.pick_version();
        let rel = rng.pick_relation();
        let kind = rng.pick_kind();
        let raw = match rng.range_u64(8) {
            0 => None,
            1 => Some(0),
            2 => Some(1),
            3 => Some(2),
            4 => Some(3),
            5 => Some(4),
            6 => Some(u64::MAX),
            _ => Some(rng.range_u64(16)),
        };
        out.push(eval_code_case(
            format!("code_{:03}", out.len()),
            ver,
            rel,
            kind,
            raw,
        ));
    }
    out
}

// ============================================================================
// Category 3: `relay`
// ============================================================================

#[derive(Debug, Clone, Copy)]
struct RelayParams {
    ver: RelayVersion,
    kind: RelayKind,
    loc_code: u64,
    src_inst: u16,
    dst_inst: u16,
    top_code: u64,
    svc: u16,
    tinst: u16,
    maj: u8,
    res: u16,
    window: ExpiryWindow,
    ttl_ms: u64,
}

fn eval_relay_case(id: String, p: RelayParams) -> Result<DrtCase, String> {
    let input = format!(
        "relay {id} {} {} {} {} {} {} {} {} {} {} {} {} {}",
        ver_code(p.ver),
        kind_code(p.kind),
        p.loc_code,
        p.src_inst,
        p.dst_inst,
        p.top_code,
        p.svc,
        p.tinst,
        p.maj,
        p.res,
        opt_u64_str(p.window.expiry_ms),
        opt_u32_str(p.window.period_ms),
        p.ttl_ms,
    );
    let loc_auth = authority_from_code(p.loc_code);
    let top_auth = authority_from_code(p.top_code);
    let topic = TopicAddress {
        authority: top_auth,
        authority_key: p.top_code,
        service: p.svc,
        instance_id: p.tinst,
        major: p.maj,
        resource: p.res,
    };
    let check = TopicCheckRequest {
        version: p.ver,
        topic,
    };
    let topic_ok = check.is_valid();
    if check.validate().is_ok() != topic_ok {
        return Err(format!(
            "relay {id}: TopicCheckRequest::validate disagreed with is_valid"
        ));
    }
    let req = RelayRequest {
        version: p.ver,
        kind: p.kind,
        local_authority: loc_auth,
        local_authority_key: p.loc_code,
        source_instance: p.src_inst,
        sink_instance: p.dst_inst,
        topic,
        window: p.window,
        ttl_ms: p.ttl_ms,
    };
    let built_res = SubscriptionRelay::try_build(req);
    let built_opt = SubscriptionRelay::build(req);
    if built_res.as_ref().ok() != built_opt.as_ref() {
        return Err(format!(
            "relay {id}: SubscriptionRelay::try_build disagreed with build"
        ));
    }
    let rel_verdict = match built_res {
        Err(_) => "none".to_owned(),
        Ok(r) => {
            if r.version() != p.ver || r.kind() != p.kind || r.topic() != topic {
                return Err(format!("relay {id}: relay getter mismatch"));
            }
            format!(
                "ok:{}:{}:{}:{}:{}:{}:{}:{}:{}:{}:{}:1",
                r.major_version(),
                kind_str(r.kind()),
                r.source_instance(),
                r.sink_instance(),
                r.sink_resource(),
                r.ttl_ms(),
                r.topic().service,
                r.topic().instance_id,
                r.topic().major,
                r.topic().resource,
                fmt_window(r.window()),
            )
        }
    };
    let rust_verdict = format!(
        "relay {id} {} {} {} {} {} {rel_verdict}",
        b_str(loc_auth.is_valid_host()),
        b_str(loc_auth.is_local()),
        b_str(loc_auth.is_wildcard()),
        b_str(loc_auth.is_named()),
        b_str(topic_ok),
    );
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn generate_relay_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut out = Vec::with_capacity(RELAY_VECTORS);
    let valid_v4 = RelayParams {
        ver: RelayVersion::V4,
        kind: RelayKind::Subscribe,
        loc_code: 3,
        src_inst: 1,
        dst_inst: 2,
        top_code: 4,
        svc: 9,
        tinst: 1,
        maj: 1,
        res: 0x8000,
        window: ExpiryWindow {
            expiry_ms: Some(5_000),
            period_ms: Some(10),
        },
        ttl_ms: 300_000,
    };
    let boundaries = [
        valid_v4,
        RelayParams {
            ver: RelayVersion::V3,
            ..valid_v4
        },
        RelayParams {
            kind: RelayKind::Unsubscribe,
            window: ExpiryWindow {
                expiry_ms: Some(u64::MAX),
                period_ms: Some(5),
            },
            ..valid_v4
        },
        RelayParams {
            ver: RelayVersion::V3,
            kind: RelayKind::Unsubscribe,
            ..valid_v4
        },
        // Source authority refusals
        RelayParams {
            loc_code: 0,
            ..valid_v4
        },
        RelayParams {
            loc_code: 1,
            ..valid_v4
        },
        RelayParams {
            loc_code: 2,
            ..valid_v4
        },
        // Instance refusals
        RelayParams {
            src_inst: 0,
            ..valid_v4
        },
        RelayParams {
            src_inst: 0xFFFF,
            ..valid_v4
        },
        RelayParams {
            dst_inst: 0,
            ..valid_v4
        },
        RelayParams {
            dst_inst: 0xFFFF,
            ..valid_v4
        },
        // Topic authority and field refusals (v3 vs v4 differences!)
        RelayParams {
            top_code: 0,
            ..valid_v4
        },
        RelayParams {
            ver: RelayVersion::V3,
            top_code: 0,
            ..valid_v4
        },
        RelayParams {
            top_code: 1,
            ..valid_v4
        },
        RelayParams {
            top_code: 2,
            ..valid_v4
        },
        RelayParams {
            tinst: 0,
            ..valid_v4
        },
        RelayParams {
            ver: RelayVersion::V3,
            tinst: 0xFFFF,
            ..valid_v4
        },
        RelayParams {
            ver: RelayVersion::V4,
            tinst: 0xFFFF,
            ..valid_v4
        },
        RelayParams {
            svc: 0xFFFF,
            ..valid_v4
        },
        RelayParams {
            ver: RelayVersion::V3,
            maj: 0xFF,
            ..valid_v4
        },
        RelayParams {
            ver: RelayVersion::V4,
            maj: 0xFF,
            ..valid_v4
        },
        RelayParams {
            res: 0x7FFF,
            ..valid_v4
        },
        RelayParams {
            res: 0xFFFF,
            ..valid_v4
        },
        // Shared instance vs distinct authority/instance
        RelayParams {
            loc_code: 4,
            dst_inst: 1,
            ..valid_v4
        },
        RelayParams {
            loc_code: 4,
            src_inst: 1,
            dst_inst: 2,
            ..valid_v4
        },
        RelayParams {
            loc_code: 3,
            top_code: 4,
            src_inst: 1,
            dst_inst: 1,
            ..valid_v4
        },
        // TTL and expiration boundaries
        RelayParams {
            ttl_ms: 0,
            ..valid_v4
        },
        RelayParams {
            ttl_ms: MAX_RELAY_TTL_MS,
            ..valid_v4
        },
        RelayParams {
            ttl_ms: MAX_RELAY_TTL_MS.saturating_add(1),
            ..valid_v4
        },
        RelayParams {
            window: ExpiryWindow {
                expiry_ms: Some(MAX_TIMESTAMP_MS),
                period_ms: None,
            },
            ..valid_v4
        },
        RelayParams {
            window: ExpiryWindow {
                expiry_ms: Some(MAX_TIMESTAMP_MS.saturating_add(1)),
                period_ms: None,
            },
            ..valid_v4
        },
    ];
    for (idx, params) in boundaries.into_iter().enumerate() {
        out.push(eval_relay_case(format!("relay_{idx:03}"), params)?);
    }
    while out.len() < RELAY_VECTORS {
        let pick_auth_code = |r: &mut Rng| -> u64 {
            match r.range_u64(10) {
                0 => 0,
                1 => 1,
                2 => 2,
                _ => 3 + r.range_u64(4),
            }
        };
        let pick_inst = |r: &mut Rng| -> u16 {
            match r.range_u64(8) {
                0 => 0,
                1 => 0xFFFF,
                2 => 1,
                3 => 2,
                4 => 0xFFFE,
                _ => u16::try_from(1 + r.range_u64(5)).unwrap_or(1),
            }
        };
        let pick_svc = |r: &mut Rng| -> u16 {
            if r.range_u64(8) == 0 {
                0xFFFF
            } else {
                u16::try_from(r.range_u64(32)).unwrap_or(1)
            }
        };
        let pick_maj = |r: &mut Rng| -> u8 {
            if r.range_u64(7) == 0 {
                0xFF
            } else {
                u8::try_from(r.range_u64(5)).unwrap_or(1)
            }
        };
        let pick_res = |r: &mut Rng| -> u16 {
            match r.range_u64(8) {
                0 => 0,
                1 => 0x7FFF,
                2 => 0xFFFF,
                _ => u16::try_from(0x8000 + r.range_u64(256)).unwrap_or(0x8000),
            }
        };
        let params = RelayParams {
            ver: rng.pick_version(),
            kind: rng.pick_kind(),
            loc_code: pick_auth_code(rng),
            src_inst: pick_inst(rng),
            dst_inst: pick_inst(rng),
            top_code: pick_auth_code(rng),
            svc: pick_svc(rng),
            tinst: pick_inst(rng),
            maj: pick_maj(rng),
            res: pick_res(rng),
            window: rng.pick_window(),
            ttl_ms: rng.pick_ttl(),
        };
        out.push(eval_relay_case(format!("relay_{:03}", out.len()), params)?);
    }
    Ok(out)
}

// ============================================================================
// Category 4: `sample`
// ============================================================================

#[derive(Debug, Clone, Copy)]
struct SampleParams {
    ver: RelayVersion,
    same_net: bool,
    same_impl: bool,
    caller_same_host: bool,
    status: TopicRelation,
    window: ExpiryWindow,
    last: Option<u64>,
    now: u64,
}

fn eval_sample_case(id: String, p: SampleParams) -> DrtCase {
    let input = format!(
        "sample {id} {} {} {} {} {} {} {} {} {}",
        ver_code(p.ver),
        b_str(p.same_net),
        b_str(p.same_impl),
        b_str(p.caller_same_host),
        rel_code(p.status),
        opt_u64_str(p.window.expiry_ms),
        opt_u32_str(p.window.period_ms),
        opt_u64_str(p.last),
        p.now,
    );
    let rf =
        !p.caller_same_host || (matches!(p.ver, RelayVersion::V4) && !(p.same_net && p.same_impl));
    let holder = SubscriberHolder {
        client_id: 7,
        caller_key: 1,
        uses_peer: true,
        remote_forwarding: rf,
        status: p.status,
        window: p.window,
        last_sample_ms: p.last,
    };
    let due = holder.is_sample_due(p.ver, p.now);
    let new_last = if due { Some(p.now) } else { p.last };
    let rust_verdict = format!(
        "sample {id} {} {} {}",
        b_str(rf),
        b_str(due),
        opt_u64_str(new_last),
    );
    DrtCase {
        id,
        input,
        rust_verdict,
    }
}

fn generate_sample_cases(rng: &mut Rng) -> Vec<DrtCase> {
    let mut out = Vec::with_capacity(SAMPLE_VECTORS);
    let base = SampleParams {
        ver: RelayVersion::V4,
        same_net: true,
        same_impl: true,
        caller_same_host: false,
        status: TopicRelation::Active,
        window: ExpiryWindow {
            expiry_ms: Some(1_000),
            period_ms: Some(10),
        },
        last: Some(100),
        now: 110,
    };
    let boundaries = [
        base,
        SampleParams { now: 109, ..base },
        SampleParams { now: 111, ..base },
        SampleParams {
            ver: RelayVersion::V3,
            now: 101,
            ..base
        },
        SampleParams {
            caller_same_host: true,
            now: 101,
            ..base
        },
        SampleParams {
            caller_same_host: true,
            same_net: false,
            now: 101,
            ..base
        },
        SampleParams {
            caller_same_host: true,
            same_impl: false,
            now: 101,
            ..base
        },
        SampleParams {
            status: TopicRelation::Pending,
            ..base
        },
        SampleParams {
            status: TopicRelation::Off,
            ..base
        },
        SampleParams { last: None, ..base },
        // Checked-add overflow boundary: u64::MAX + 1 must NOT wrap!
        SampleParams {
            last: Some(u64::MAX),
            window: ExpiryWindow {
                expiry_ms: None,
                period_ms: Some(1),
            },
            now: u64::MAX,
            ..base
        },
        SampleParams {
            last: Some(u64::MAX),
            window: ExpiryWindow {
                expiry_ms: None,
                period_ms: None,
            },
            now: u64::MAX,
            ..base
        },
        SampleParams {
            last: Some(u64::MAX - 5),
            window: ExpiryWindow {
                expiry_ms: None,
                period_ms: Some(5),
            },
            now: u64::MAX,
            ..base
        },
        SampleParams {
            last: Some(u64::MAX - 5),
            window: ExpiryWindow {
                expiry_ms: None,
                period_ms: Some(6),
            },
            now: u64::MAX,
            ..base
        },
    ];
    for (idx, p) in boundaries.into_iter().enumerate() {
        out.push(eval_sample_case(format!("sample_{idx:03}"), p));
    }
    while out.len() < SAMPLE_VECTORS {
        let last = match rng.range_u64(6) {
            0 => None,
            1 => Some(0),
            2 => Some(100),
            3 => Some(u64::MAX),
            4 => Some(u64::MAX - 10),
            _ => Some(rng.range_u64(1_000)),
        };
        let window = rng.pick_window();
        let now = match rng.range_u64(6) {
            0 => 0,
            1 => last.unwrap_or(0),
            2 => last
                .unwrap_or(0)
                .saturating_add(u64::from(window.period_ms.unwrap_or(0))),
            3 => last
                .unwrap_or(0)
                .saturating_add(u64::from(window.period_ms.unwrap_or(0)))
                .saturating_sub(1),
            4 => u64::MAX,
            _ => rng.range_u64(2_000),
        };
        let p = SampleParams {
            ver: rng.pick_version(),
            same_net: rng.next_bool(),
            same_impl: rng.next_bool(),
            caller_same_host: rng.next_bool(),
            status: rng.pick_relation(),
            window,
            last,
            now,
        };
        out.push(eval_sample_case(format!("sample_{:03}", out.len()), p));
    }
    out
}

// ============================================================================
// Category 5: `holders`
// ============================================================================

#[derive(Debug, Clone)]
struct HoldersParams {
    ver: RelayVersion,
    remote_cfg: bool,
    indef: bool,
    now_ms: u64,
    shared: ExpiryWindow,
    query_key: u64,
    remove_key: u64,
    set_rel: TopicRelation,
    rows: Vec<SubscriberHolder>,
}

fn eval_holders_case(id: String, p: &HoldersParams) -> Result<DrtCase, String> {
    let mut input = format!(
        "holders {id} {} {} {} {} {} {} {} {} {} {} {}",
        ver_code(p.ver),
        b_str(p.remote_cfg),
        b_str(p.indef),
        p.now_ms,
        opt_u64_str(p.shared.expiry_ms),
        opt_u32_str(p.shared.period_ms),
        p.query_key,
        p.remove_key,
        rel_code(p.set_rel),
        H_CAP,
        p.rows.len(),
    );
    for h in &p.rows {
        let _ = write!(input, " {}", fmt_holder_tokens(h));
    }

    let policy = TopicPolicy {
        version: p.ver,
        remote: p.remote_cfg,
        indefinite: p.indef,
    };
    let mut table = HolderTable::<H_CAP>::new();
    let mut upsert_marks = String::new();
    for h in &p.rows {
        match table.upsert(*h) {
            Ok(()) => upsert_marks.push('1'),
            Err(_) => upsert_marks.push('0'),
        }
    }
    if upsert_marks.is_empty() {
        upsert_marks.push('-');
    }

    let len = table.len();
    let empty = table.is_empty();
    let q_status = table.read_status(p.query_key);
    let has_peer = table.has_peer_demand();
    let has_alive = table.has_alive_holder(p.now_ms);
    let agg = table.aggregate_peer_demand(policy);
    let cov = table.covers_peer_demand(p.now_ms, p.shared);

    let removed = table.remove(p.remove_key);
    let after_rem_len = table.len();

    // Cross-check extracted gap-invariant `HolderTable::eq` against a freshly compacted copy.
    let mut surviving_rows = Vec::new();
    for idx in 0..H_CAP {
        if let Some(h) = table.row(idx) {
            surviving_rows.push(h);
        }
    }
    let mut compacted = HolderTable::<H_CAP>::new();
    for h in surviving_rows.iter().rev() {
        compacted
            .upsert(*h)
            .map_err(|_| format!("holders {id}: compacted table unexpectedly full"))?;
    }
    if table != compacted {
        return Err(format!(
            "holders {id}: gap-invariant HolderTable::eq failed after remove"
        ));
    }

    table.set_peer_status(p.set_rel);
    let after_set = fmt_table_holders(&table);
    table.expire(p.now_ms);
    let after_exp = fmt_table_holders(&table);

    let rem_key = opt_u64_str(removed.map(|h| h.caller_key));
    let rust_verdict = format!(
        "holders {id} {upsert_marks} {len} {} {} {} {} {} {} {rem_key} {after_rem_len} {after_set} {after_exp}",
        b_str(empty),
        rel_str(q_status),
        b_str(has_peer),
        b_str(has_alive),
        fmt_window(agg),
        b_str(cov),
    );
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn generate_holders_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut out = Vec::with_capacity(HOLDERS_VECTORS);
    // Boundary 0: empty table
    out.push(eval_holders_case(
        "holders_000".to_owned(),
        &HoldersParams {
            ver: RelayVersion::V4,
            remote_cfg: true,
            indef: false,
            now_ms: 100,
            shared: ExpiryWindow::unbounded(),
            query_key: 1,
            remove_key: 1,
            set_rel: TopicRelation::Active,
            rows: Vec::new(),
        },
    )?);
    // Boundary 1: full capacity (4 distinct callers) + 5th refused (TableFull)
    out.push(eval_holders_case(
        "holders_001".to_owned(),
        &HoldersParams {
            ver: RelayVersion::V4,
            remote_cfg: true,
            indef: false,
            now_ms: 500,
            shared: ExpiryWindow {
                expiry_ms: Some(1_000),
                period_ms: Some(5),
            },
            query_key: 1,
            remove_key: 3,
            set_rel: TopicRelation::Pending,
            rows: vec![
                holder_for_policy(
                    RelayVersion::V4,
                    true,
                    1,
                    1,
                    TopicRelation::Active,
                    ExpiryWindow {
                        expiry_ms: Some(800),
                        period_ms: Some(10),
                    },
                    None,
                ),
                holder_for_policy(
                    RelayVersion::V4,
                    true,
                    2,
                    2,
                    TopicRelation::Active,
                    ExpiryWindow {
                        expiry_ms: Some(400),
                        period_ms: Some(20),
                    },
                    None,
                ),
                holder_for_policy(
                    RelayVersion::V4,
                    true,
                    3,
                    3,
                    TopicRelation::Pending,
                    ExpiryWindow {
                        expiry_ms: Some(900),
                        period_ms: Some(5),
                    },
                    None,
                ),
                holder_for_policy(
                    RelayVersion::V4,
                    true,
                    4,
                    4,
                    TopicRelation::Off,
                    ExpiryWindow {
                        expiry_ms: None,
                        period_ms: None,
                    },
                    None,
                ),
                holder_for_policy(
                    RelayVersion::V4,
                    true,
                    5,
                    5,
                    TopicRelation::Active,
                    ExpiryWindow::unbounded(),
                    None,
                ),
            ],
        },
    )?);
    // Boundary 2: full capacity (4 distinct callers) + renewal of existing caller succeeds!
    out.push(eval_holders_case(
        "holders_002".to_owned(),
        &HoldersParams {
            ver: RelayVersion::V3,
            remote_cfg: true,
            indef: true,
            now_ms: 500,
            shared: ExpiryWindow {
                expiry_ms: None,
                period_ms: Some(5),
            },
            query_key: 1,
            remove_key: 2,
            set_rel: TopicRelation::Active,
            rows: vec![
                holder_for_policy(
                    RelayVersion::V3,
                    true,
                    1,
                    1,
                    TopicRelation::Pending,
                    ExpiryWindow {
                        expiry_ms: Some(400),
                        period_ms: Some(10),
                    },
                    None,
                ),
                holder_for_policy(
                    RelayVersion::V3,
                    true,
                    2,
                    2,
                    TopicRelation::Active,
                    ExpiryWindow {
                        expiry_ms: Some(900),
                        period_ms: Some(20),
                    },
                    None,
                ),
                holder_for_policy(
                    RelayVersion::V3,
                    true,
                    3,
                    3,
                    TopicRelation::Active,
                    ExpiryWindow {
                        expiry_ms: Some(700),
                        period_ms: Some(5),
                    },
                    None,
                ),
                holder_for_policy(
                    RelayVersion::V3,
                    true,
                    4,
                    4,
                    TopicRelation::Active,
                    ExpiryWindow {
                        expiry_ms: Some(600),
                        period_ms: None,
                    },
                    None,
                ),
                holder_for_policy(
                    RelayVersion::V3,
                    true,
                    1,
                    1,
                    TopicRelation::Pending,
                    ExpiryWindow {
                        expiry_ms: Some(1_200),
                        period_ms: Some(8),
                    },
                    None,
                ),
            ],
        },
    )?);
    // Boundary 3: single peer holder owes stop on departure in v4
    out.push(eval_holders_case(
        "holders_003".to_owned(),
        &HoldersParams {
            ver: RelayVersion::V4,
            remote_cfg: true,
            indef: false,
            now_ms: 1_000,
            shared: ExpiryWindow {
                expiry_ms: Some(1_000),
                period_ms: Some(10),
            },
            query_key: 1,
            remove_key: 1,
            set_rel: TopicRelation::Off,
            rows: vec![holder_for_policy(
                RelayVersion::V4,
                true,
                1,
                7,
                TopicRelation::Active,
                ExpiryWindow {
                    expiry_ms: Some(1_000),
                    period_ms: Some(10),
                },
                None,
            )],
        },
    )?);
    // Boundary 4: v3 pending departure with survivor still owes stop; v4 does not
    for (idx, ver) in [RelayVersion::V3, RelayVersion::V4].into_iter().enumerate() {
        out.push(eval_holders_case(
            format!("holders_{:03}", 4 + idx),
            &HoldersParams {
                ver,
                remote_cfg: true,
                indef: false,
                now_ms: 100,
                shared: ExpiryWindow::unbounded(),
                query_key: 1,
                remove_key: 2,
                set_rel: TopicRelation::Active,
                rows: vec![
                    holder_for_policy(
                        ver,
                        true,
                        1,
                        1,
                        TopicRelation::Pending,
                        ExpiryWindow::unbounded(),
                        None,
                    ),
                    holder_for_policy(
                        ver,
                        true,
                        2,
                        2,
                        TopicRelation::Active,
                        ExpiryWindow::unbounded(),
                        None,
                    ),
                ],
            },
        )?);
    }

    while out.len() < HOLDERS_VECTORS {
        let ver = rng.pick_version();
        let remote_cfg = rng.range_u64(4) != 0;
        let indef = rng.next_bool();
        let now_ms = match rng.range_u64(5) {
            0 => 0,
            1 => 1_000,
            2 => 2_000,
            3 => u64::MAX,
            _ => rng.range_u64(3_000),
        };
        let n_rows = usize::try_from(rng.range_u64(7)).unwrap_or_default();
        let mut rows = Vec::with_capacity(n_rows);
        for _ in 0..n_rows {
            let key = 1 + rng.range_u64(6);
            let cid = u32::try_from(10 + key).unwrap_or(10);
            rows.push(holder_for_policy(
                ver,
                remote_cfg,
                key,
                cid,
                rng.pick_relation(),
                rng.pick_window(),
                rng.pick_opt_u64(),
            ));
        }
        let params = HoldersParams {
            ver,
            remote_cfg,
            indef,
            now_ms,
            shared: rng.pick_window(),
            query_key: 1 + rng.range_u64(6),
            remove_key: 1 + rng.range_u64(6),
            set_rel: rng.pick_relation(),
            rows,
        };
        out.push(eval_holders_case(
            format!("holders_{:03}", out.len()),
            &params,
        )?);
    }
    Ok(out)
}

// ============================================================================
// Category 6: `state`
// ============================================================================

#[derive(Debug, Clone)]
struct StateParams {
    ver: RelayVersion,
    remote_cfg: bool,
    indef: bool,
    now_ms: u64,
    episode: u64,
    next_id: u64,
    seq: u64,
    peer_seq: Option<u64>,
    remote_status: TopicRelation,
    established: Option<ExpiryWindow>,
    promised: ExpiryWindow,
    unresolved: bool,
    pending_stop_count: u32,
    latest_confirmed: bool,
    next_stop_cmd: u64,
    failed: bool,
    remote_pending: bool,
    start_spec: Option<CallSpec>,
    stop_spec: Option<CallSpec>,
    lease_alive: bool,
    leave_key: u64,
    timeout_ms: u64,
    rpc_dl_ms: u64,
    plan_kind: RelayKind,
    plan_win: ExpiryWindow,
    timer_id: u64,
    queue_id: u64,
    fan_rel: TopicRelation,
    fan_win: ExpiryWindow,
    tick_target: u64,
    reset_caller: u16,
    holders: Vec<SubscriberHolder>,
    incoming: Vec<SubscriberHolder>,
}

fn table_from_ordered_rows(rows: &[SubscriberHolder]) -> Result<HolderTable<H_CAP>, String> {
    let mut t = HolderTable::<H_CAP>::new();
    for h in rows.iter().rev() {
        t.upsert(*h)
            .map_err(|_| "table_from_ordered_rows exceeded H_CAP".to_owned())?;
    }
    Ok(t)
}

fn eval_state_case(id: String, p: &StateParams) -> Result<DrtCase, String> {
    let mut input = format!(
        "state {id} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
        ver_code(p.ver),
        b_str(p.remote_cfg),
        b_str(p.indef),
        p.now_ms,
        p.episode,
        p.next_id,
        p.seq,
        opt_u64_str(p.peer_seq),
        rel_code(p.remote_status),
        b_str(p.established.is_some()),
        opt_u64_str(p.established.and_then(|w| w.expiry_ms)),
        opt_u32_str(p.established.and_then(|w| w.period_ms)),
        opt_u64_str(p.promised.expiry_ms),
        opt_u32_str(p.promised.period_ms),
        b_str(p.unresolved),
        p.pending_stop_count,
        b_str(p.latest_confirmed),
        p.next_stop_cmd,
        b_str(p.failed),
        b_str(p.remote_pending),
        fmt_call_spec_tokens(p.start_spec),
        fmt_call_spec_tokens(p.stop_spec),
        b_str(p.lease_alive),
        p.leave_key,
        p.timeout_ms,
        p.rpc_dl_ms,
        kind_code(p.plan_kind),
        opt_u64_str(p.plan_win.expiry_ms),
        opt_u32_str(p.plan_win.period_ms),
        p.timer_id,
        p.queue_id,
        rel_code(p.fan_rel),
        opt_u64_str(p.fan_win.expiry_ms),
        opt_u32_str(p.fan_win.period_ms),
        p.tick_target,
        p.reset_caller,
        p.holders.len(),
        p.incoming.len(),
    );
    for h in &p.holders {
        let _ = write!(input, " {}", fmt_holder_tokens(h));
    }
    for h in &p.incoming {
        let _ = write!(input, " {}", fmt_holder_tokens(h));
    }

    let holders_tbl = table_from_ordered_rows(&p.holders)?;
    let incoming_tbl = table_from_ordered_rows(&p.incoming)?;
    let current_start = match p.start_spec {
        None => None,
        Some(spec) => Some(build_attempt(spec)?),
    };
    let active_stop = match p.stop_spec {
        None => None,
        Some(spec) => Some(build_attempt(spec)?),
    };

    let parts = StateParts {
        now_ms: p.now_ms,
        holders: holders_tbl,
        remote_status: p.remote_status,
        established: p.established,
        promised: p.promised,
        episode: p.episode,
        next_attempt_id: p.next_id,
        current_start,
        active_stop,
        stop_debt: StopDebt {
            unresolved: p.unresolved,
            pending_stop_count: p.pending_stop_count,
            latest_confirmed: p.latest_confirmed,
        },
        next_stop_cmd: p.next_stop_cmd,
        failed: p.failed,
        remote_pending: p.remote_pending,
        sequence: p.seq,
        peer_sequence: p.peer_seq,
    };
    if let Err(refusal) = SubscriptionState::validate_parts(&parts) {
        return Err(format!("state {id}: invalid test StateParts: {refusal:?}"));
    }
    let mut state = SubscriptionState::from_parts(parts).map_err(|e| {
        format!(
            "state {id}: from_parts rejected valid parts: {:?}",
            e.refusal
        )
    })?;

    let policy = TopicPolicy {
        version: p.ver,
        remote: p.remote_cfg,
        indefinite: p.indef,
    };

    let live_id = opt_u64_str(state.live_start().map(RemoteAttempt::attempt_id));
    let debt = state.has_stop_debt();
    let needs = state.needs_remote_start(policy, &incoming_tbl);
    let req_start = match state.current_start() {
        None => "-".to_owned(),
        Some(a) => b_str(state.is_attempt_required(a)).to_owned(),
    };
    let req_stop = match state.active_stop() {
        None => "-".to_owned(),
        Some(a) => b_str(state.is_attempt_required(a)).to_owned(),
    };
    let sup_start = match p.start_spec {
        None => "-".to_owned(),
        Some(spec) => {
            let mut copy = build_attempt(spec)?;
            copy.supersede();
            phase_str(copy.phase()).to_owned()
        }
    };
    let sup_stop = match p.stop_spec {
        None => "-".to_owned(),
        Some(spec) => {
            let mut copy = build_attempt(spec)?;
            copy.supersede();
            phase_str(copy.phase()).to_owned()
        }
    };

    let timing = AttemptTiming {
        timeout_ms: p.timeout_ms,
        rpc_deadline_ms: p.rpc_dl_ms,
    };
    let plan_str = match state.plan_attempt(p.plan_kind, timing, p.plan_win) {
        None => "none".to_owned(),
        Some(a) => format!(
            "ok:{}:{}:{}:{}:{}:{}:{}",
            a.attempt_id(),
            a.episode(),
            kind_str(a.kind()),
            a.due_ms(),
            a.rpc_due_ms(),
            a.sequence(),
            phase_str(a.phase()),
        ),
    };

    let leave_stop_due = state.is_leave_stop_due(policy, p.leave_key, p.lease_alive);
    let eff_tick = p.tick_target.max(state.now_ms());
    let exp_stop_due = state.is_expiry_stop_due(policy, eff_tick, p.lease_alive);

    // Live transition sequence: timer -> queue -> fanout -> age -> reset.
    state.fire_timer(p.ver, p.timer_id);
    let s1_start = fmt_attempt_slot(state.current_start());
    let s1_stop = fmt_attempt_slot(state.active_stop());

    state.queue_retry(p.queue_id);
    let s2_start = fmt_attempt_slot(state.current_start());
    let s2_stop = fmt_attempt_slot(state.active_stop());

    state.apply_fanout(p.fan_rel, p.fan_win);
    let s3_rem_st = rel_str(state.remote_status());
    let s3_est = match state.established() {
        None => "-".to_owned(),
        Some(w) => fmt_window(w),
    };
    let s3_fail = b_str(state.failed());
    let s3_rem_pend = b_str(state.remote_pending());
    let s3_holders = fmt_table_holders(state.holders());

    state.age(p.tick_target);
    let s4_now = state.now_ms();
    let s4_holders = fmt_table_holders(state.holders());
    let s4_start = fmt_attempt_slot(state.current_start());
    let s4_stop = fmt_attempt_slot(state.active_stop());
    let s4_unres = b_str(state.stop_debt().unresolved);
    let s4_est = match state.established() {
        None => "-".to_owned(),
        Some(w) => fmt_window(w),
    };
    let s4_rem_st = rel_str(state.remote_status());

    let reset_res = state.reset(ResetCaller::from_caller_type(p.reset_caller));
    let reset_tag = match reset_res {
        Ok(()) => "ok",
        Err(ResetError::PermissionDenied) => "perm",
        Err(ResetError::EpisodeExhausted) => "exhausted",
    };
    let reset_str = format!(
        "{reset_tag}:{}:{}:{}:{}:{}",
        state.episode(),
        state.holders().len(),
        rel_str(state.remote_status()),
        state.next_attempt_id(),
        state.sequence(),
    );

    let rust_verdict = format!(
        "state {id} {live_id} {} {} {req_start} {req_stop} {sup_start} {sup_stop} {plan_str} {} {} {s1_start} {s1_stop} {s2_start} {s2_stop} {s3_rem_st} {s3_est} {s3_fail} {s3_rem_pend} {s3_holders} {s4_now} {s4_holders} {s4_start} {s4_stop} {s4_unres} {s4_est} {s4_rem_st} {reset_str}",
        b_str(debt),
        b_str(needs),
        b_str(leave_stop_due),
        b_str(exp_stop_due),
    );
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn generate_state_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut out = Vec::with_capacity(STATE_VECTORS);
    let peer_h1 = holder_for_policy(
        RelayVersion::V4,
        true,
        1,
        1,
        TopicRelation::Active,
        ExpiryWindow {
            expiry_ms: Some(1_000),
            period_ms: Some(10),
        },
        None,
    );

    // Boundary 0: v4 expiry stop due + successful service reset
    out.push(eval_state_case(
        "state_000".to_owned(),
        &StateParams {
            ver: RelayVersion::V4,
            remote_cfg: true,
            indef: false,
            now_ms: 900,
            episode: 0,
            next_id: 2,
            seq: 2,
            peer_seq: Some(1),
            remote_status: TopicRelation::Active,
            established: Some(ExpiryWindow {
                expiry_ms: Some(1_000),
                period_ms: Some(10),
            }),
            promised: ExpiryWindow {
                expiry_ms: Some(1_000),
                period_ms: Some(10),
            },
            unresolved: false,
            pending_stop_count: 0,
            latest_confirmed: false,
            next_stop_cmd: 0,
            failed: false,
            remote_pending: false,
            start_spec: Some(CallSpec {
                id: 0,
                episode: 0,
                kind: RelayKind::Subscribe,
                due: 900,
                options: ExpiryWindow {
                    expiry_ms: Some(1_000),
                    period_ms: Some(10),
                },
                phase: AttemptPhase::Live,
                seq: 0,
                rpc_due: 1_200,
            }),
            stop_spec: None,
            lease_alive: true,
            leave_key: 1,
            timeout_ms: 300_000,
            rpc_dl_ms: 300_000,
            plan_kind: RelayKind::Subscribe,
            plan_win: ExpiryWindow::unbounded(),
            timer_id: 0,
            queue_id: 0,
            fan_rel: TopicRelation::Active,
            fan_win: ExpiryWindow {
                expiry_ms: Some(1_000),
                period_ms: None,
            },
            tick_target: 1_500,
            reset_caller: 0,
            holders: vec![peer_h1],
            incoming: vec![peer_h1],
        },
    )?);

    // Boundary 1: plan_attempt deadline overflow + EpisodeExhausted on reset (u64::MAX)
    out.push(eval_state_case(
        "state_001".to_owned(),
        &StateParams {
            ver: RelayVersion::V4,
            remote_cfg: true,
            indef: false,
            now_ms: u64::MAX - 100,
            episode: u64::MAX,
            next_id: 5,
            seq: 5,
            peer_seq: None,
            remote_status: TopicRelation::Pending,
            established: None,
            promised: ExpiryWindow::unbounded(),
            unresolved: false,
            pending_stop_count: 1,
            latest_confirmed: false,
            next_stop_cmd: 3,
            failed: true,
            remote_pending: true,
            start_spec: None,
            stop_spec: Some(CallSpec {
                id: 4,
                episode: u64::MAX,
                kind: RelayKind::Unsubscribe,
                due: u64::MAX - 200,
                options: ExpiryWindow::unbounded(),
                phase: AttemptPhase::Superseded,
                seq: 4,
                rpc_due: u64::MAX - 50,
            }),
            lease_alive: true,
            leave_key: 1,
            timeout_ms: 300_000,
            rpc_dl_ms: 300_000,
            plan_kind: RelayKind::Unsubscribe,
            plan_win: ExpiryWindow::unbounded(),
            timer_id: 4,
            queue_id: 4,
            fan_rel: TopicRelation::Pending,
            fan_win: ExpiryWindow::unbounded(),
            tick_target: u64::MAX - 50,
            reset_caller: 0,
            holders: vec![peer_h1],
            incoming: vec![peer_h1],
        },
    )?);

    // Boundary 2: v3 strict timer boundary (now == due does NOT fire in v3) + PermissionDenied reset
    let v3_h1 = holder_for_policy(
        RelayVersion::V3,
        true,
        1,
        1,
        TopicRelation::Pending,
        ExpiryWindow {
            expiry_ms: Some(2_000),
            period_ms: None,
        },
        None,
    );
    out.push(eval_state_case(
        "state_002".to_owned(),
        &StateParams {
            ver: RelayVersion::V3,
            remote_cfg: true,
            indef: true,
            now_ms: 500,
            episode: 3,
            next_id: 10,
            seq: 10,
            peer_seq: Some(8),
            remote_status: TopicRelation::Pending,
            established: None,
            promised: ExpiryWindow {
                expiry_ms: Some(2_000),
                period_ms: None,
            },
            unresolved: true,
            pending_stop_count: 0,
            latest_confirmed: true,
            next_stop_cmd: 2,
            failed: false,
            remote_pending: true,
            start_spec: Some(CallSpec {
                id: 7,
                episode: 3,
                kind: RelayKind::Subscribe,
                due: 500,
                options: ExpiryWindow {
                    expiry_ms: Some(2_000),
                    period_ms: None,
                },
                phase: AttemptPhase::Live,
                seq: 7,
                rpc_due: 800,
            }),
            stop_spec: Some(CallSpec {
                id: 8,
                episode: 3,
                kind: RelayKind::Unsubscribe,
                due: 499,
                options: ExpiryWindow::unbounded(),
                phase: AttemptPhase::Live,
                seq: 8,
                rpc_due: 800,
            }),
            lease_alive: false,
            leave_key: 1,
            timeout_ms: 400_000,
            rpc_dl_ms: 500_000,
            plan_kind: RelayKind::Subscribe,
            plan_win: ExpiryWindow {
                expiry_ms: Some(5_000),
                period_ms: Some(25),
            },
            timer_id: 7,
            queue_id: 7,
            fan_rel: TopicRelation::Off,
            fan_win: ExpiryWindow::unbounded(),
            tick_target: 100, // backwards clock clamp!
            reset_caller: 7,
            holders: vec![v3_h1],
            incoming: vec![v3_h1],
        },
    )?);

    // Boundaries 3..=8: direct last-holder residual-lease departure (`alone` vs `mixed`,
    // open stop blocking, superseded stop allowing, survivor blocking, peer branch unchanged).
    let direct_h2 = holder_for_policy(
        RelayVersion::V4,
        true,
        2,
        2,
        TopicRelation::Active,
        ExpiryWindow::unbounded(),
        None,
    );
    let direct_h4 = holder_for_policy(
        RelayVersion::V4,
        true,
        4,
        4,
        TopicRelation::Active,
        ExpiryWindow::unbounded(),
        None,
    );
    let direct_base = StateParams {
        ver: RelayVersion::V4,
        remote_cfg: true,
        indef: true,
        now_ms: 0,
        episode: 1,
        next_id: 2,
        seq: 2,
        peer_seq: Some(0),
        remote_status: TopicRelation::Active,
        established: Some(ExpiryWindow::unbounded()),
        promised: ExpiryWindow::unbounded(),
        unresolved: false,
        pending_stop_count: 0,
        latest_confirmed: false,
        next_stop_cmd: 0,
        failed: false,
        remote_pending: false,
        start_spec: None,
        stop_spec: None,
        lease_alive: false,
        leave_key: 2,
        timeout_ms: 300_000,
        rpc_dl_ms: 300_000,
        plan_kind: RelayKind::Unsubscribe,
        plan_win: ExpiryWindow::unbounded(),
        timer_id: 9,
        queue_id: 9,
        fan_rel: TopicRelation::Active,
        fan_win: ExpiryWindow::unbounded(),
        tick_target: 0,
        reset_caller: 1,
        holders: vec![direct_h2],
        incoming: vec![direct_h2],
    };
    // state_003: direct last holder, no residual lease (`alone`) -> leave_stop_due = 0
    out.push(eval_state_case("state_003".to_owned(), &direct_base)?);
    // state_004: direct last holder, alive residual lease (`mixed`) -> leave_stop_due = 1
    out.push(eval_state_case(
        "state_004".to_owned(),
        &StateParams {
            lease_alive: true,
            ..direct_base.clone()
        },
    )?);
    // state_005: direct last holder, alive residual lease, open Live stop -> leave_stop_due = 0
    out.push(eval_state_case(
        "state_005".to_owned(),
        &StateParams {
            lease_alive: true,
            stop_spec: Some(CallSpec {
                id: 1,
                episode: 1,
                kind: RelayKind::Unsubscribe,
                due: 300_000,
                options: ExpiryWindow::unbounded(),
                phase: AttemptPhase::Live,
                seq: 1,
                rpc_due: 300_000,
            }),
            ..direct_base.clone()
        },
    )?);
    // state_006: direct last holder, alive residual lease, Superseded stop -> leave_stop_due = 1
    out.push(eval_state_case(
        "state_006".to_owned(),
        &StateParams {
            lease_alive: true,
            stop_spec: Some(CallSpec {
                id: 1,
                episode: 1,
                kind: RelayKind::Unsubscribe,
                due: 300_000,
                options: ExpiryWindow::unbounded(),
                phase: AttemptPhase::Superseded,
                seq: 1,
                rpc_due: 300_000,
            }),
            ..direct_base.clone()
        },
    )?);
    // state_007: direct holder with surviving direct holder -> leave_stop_due = 0
    out.push(eval_state_case(
        "state_007".to_owned(),
        &StateParams {
            lease_alive: true,
            holders: vec![direct_h2, direct_h4],
            ..direct_base.clone()
        },
    )?);
    // state_008: peer last holder with lease_alive = false and live stop -> leave_stop_due = 1
    out.push(eval_state_case(
        "state_008".to_owned(),
        &StateParams {
            lease_alive: false,
            leave_key: 1,
            stop_spec: Some(CallSpec {
                id: 1,
                episode: 1,
                kind: RelayKind::Unsubscribe,
                due: 300_000,
                options: ExpiryWindow::unbounded(),
                phase: AttemptPhase::Live,
                seq: 1,
                rpc_due: 300_000,
            }),
            holders: vec![peer_h1],
            incoming: vec![peer_h1],
            ..direct_base
        },
    )?);

    // Randomized valid state traces
    while out.len() < STATE_VECTORS {
        let ver = rng.pick_version();
        let remote_cfg = rng.range_u64(5) != 0;
        let indef = rng.next_bool();
        let now_ms = match rng.range_u64(6) {
            0 => 0,
            1 => 500,
            2 => 1_000,
            3 => u64::MAX - 50,
            _ => rng.range_u64(2_500),
        };
        let episode = match rng.range_u64(6) {
            0 => 0,
            1 => u64::MAX,
            _ => rng.range_u64(10),
        };
        let n_holders = usize::try_from(rng.range_u64(4)).unwrap_or_default();
        let mut holders = Vec::with_capacity(n_holders);
        for k_idx in 0..n_holders {
            let key = u64::try_from(k_idx + 1).unwrap_or(1);
            holders.push(holder_for_policy(
                ver,
                remote_cfg,
                key,
                u32::try_from(10 + key).unwrap_or(10),
                rng.pick_relation(),
                rng.pick_window(),
                rng.pick_opt_u64(),
            ));
        }
        let n_inc = usize::try_from(rng.range_u64(4)).unwrap_or_default();
        let mut incoming = Vec::with_capacity(n_inc);
        for k_idx in 0..n_inc {
            let key = u64::try_from(k_idx + 1).unwrap_or(1);
            incoming.push(holder_for_policy(
                ver,
                remote_cfg,
                key,
                u32::try_from(20 + key).unwrap_or(20),
                rng.pick_relation(),
                rng.pick_window(),
                None,
            ));
        }
        let has_peer_holder = holders.iter().any(|h| h.uses_peer);
        let want_start = has_peer_holder && rng.next_bool();
        let want_stop = rng.next_bool();
        let start_phase = match rng.range_u64(3) {
            0 => AttemptPhase::Live,
            1 => AttemptPhase::TimedOut,
            _ => AttemptPhase::Queued,
        };
        let stop_phase = match rng.range_u64(4) {
            0 => AttemptPhase::Live,
            1 => AttemptPhase::TimedOut,
            2 => AttemptPhase::Queued,
            _ => AttemptPhase::Superseded,
        };
        let base_due = now_ms.min(2_000);
        let start_due = match rng.range_u64(4) {
            0 => base_due.saturating_sub(1),
            1 => base_due,
            2 => base_due.saturating_add(1),
            _ => base_due.saturating_add(200),
        };
        let stop_due = match rng.range_u64(4) {
            0 => base_due.saturating_sub(1),
            1 => base_due,
            2 => base_due.saturating_add(1),
            _ => base_due.saturating_add(200),
        };
        let start_spec = if want_start {
            Some(CallSpec {
                id: 1,
                episode,
                kind: RelayKind::Subscribe,
                due: start_due,
                options: rng.pick_window(),
                phase: start_phase,
                seq: 1,
                rpc_due: start_due.saturating_add(rng.range_u64(300)),
            })
        } else {
            None
        };
        let stop_spec = if want_stop {
            Some(CallSpec {
                id: 2,
                episode,
                kind: RelayKind::Unsubscribe,
                due: stop_due,
                options: ExpiryWindow::unbounded(),
                phase: stop_phase,
                seq: 2,
                rpc_due: stop_due.saturating_add(rng.range_u64(300)),
            })
        } else {
            None
        };
        let next_id = 3 + rng.range_u64(5);
        let seq = 3 + rng.range_u64(5);
        let peer_seq = if rng.next_bool() {
            Some(rng.range_u64(seq))
        } else {
            None
        };
        let timeout_ms = match ver {
            RelayVersion::V4 => 300_000,
            RelayVersion::V3 => 300_000 + rng.range_u64(3) * 100_000,
        };
        let rpc_dl_ms = match rng.range_u64(5) {
            0 => 300_000,
            1 => u64::MAX,
            _ => 100_000 + rng.range_u64(500_000),
        };
        let timer_id = match rng.range_u64(3) {
            0 => 1,
            1 => 2,
            _ => 9,
        };
        let queue_id = match rng.range_u64(3) {
            0 => 1,
            1 => 2,
            _ => 9,
        };
        let tick_target = match rng.range_u64(5) {
            0 => now_ms.saturating_sub(100), // backwards clock test
            1 => now_ms,
            2 => now_ms.saturating_add(1),
            3 => now_ms.saturating_add(2_000),
            _ => rng.range_u64(4_000),
        };
        let reset_caller = if rng.range_u64(3) == 0 {
            0
        } else {
            u16::try_from(1 + rng.range_u64(10)).unwrap_or(1)
        };
        let params = StateParams {
            ver,
            remote_cfg,
            indef,
            now_ms,
            episode,
            next_id,
            seq,
            peer_seq,
            remote_status: rng.pick_relation(),
            established: if rng.next_bool() {
                Some(rng.pick_window())
            } else {
                None
            },
            promised: rng.pick_window(),
            unresolved: rng.next_bool(),
            pending_stop_count: u32::try_from(rng.range_u64(3)).unwrap_or_default(),
            latest_confirmed: rng.next_bool(),
            next_stop_cmd: rng.range_u64(5),
            failed: rng.next_bool(),
            remote_pending: rng.next_bool(),
            start_spec,
            stop_spec,
            lease_alive: rng.next_bool(),
            leave_key: 1 + rng.range_u64(4),
            timeout_ms,
            rpc_dl_ms,
            plan_kind: rng.pick_kind(),
            plan_win: rng.pick_window(),
            timer_id,
            queue_id,
            fan_rel: rng.pick_relation(),
            fan_win: rng.pick_window(),
            tick_target,
            reset_caller,
            holders,
            incoming,
        };
        out.push(eval_state_case(format!("state_{:03}", out.len()), &params)?);
    }
    Ok(out)
}

// ============================================================================
// Corpus assembly, Lean oracle invocation, comparison, and negative controls
// ============================================================================

/// Generate the complete deterministic 660-vector DRT corpus and evaluate every vector in Rust.
///
/// # Errors
///
/// Returns an error if any internal consistency check fails during vector evaluation.
pub fn generate_corpus(seed: u64) -> Result<Vec<DrtCase>, String> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(TOTAL_VECTORS);
    cases.extend(generate_expiry_cases(&mut rng));
    cases.extend(generate_code_cases(&mut rng));
    cases.extend(generate_relay_cases(&mut rng)?);
    cases.extend(generate_sample_cases(&mut rng));
    cases.extend(generate_holders_cases(&mut rng)?);
    cases.extend(generate_state_cases(&mut rng)?);
    if cases.len() != TOTAL_VECTORS {
        return Err(format!(
            "DRT corpus size mismatch: expected {TOTAL_VECTORS}, built {}",
            cases.len()
        ));
    }
    Ok(cases)
}

/// Feed `inputs` to the compiled Lean 4 `up-subscription-drt` binary on stdin and read its verdict lines.
///
/// # Errors
///
/// Returns an error if the oracle binary fails to spawn, exits non-zero, emits non-UTF-8 output,
/// or returns a different number of lines than submitted.
pub fn invoke_lean_oracle(oracle_bin: &Path, inputs: &[&str]) -> Result<Vec<String>, String> {
    let mut child = Command::new(oracle_bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn Lean oracle {}: {e}", oracle_bin.display()))?;

    {
        let mut stdin = child
            .stdin
            .take()
            .ok_or_else(|| "failed to open stdin pipe to Lean oracle".to_owned())?;
        for line in inputs {
            writeln!(stdin, "{line}")
                .map_err(|e| format!("failed writing vector to Lean oracle stdin: {e}"))?;
        }
    }

    let output = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting on Lean oracle: {e}"))?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "Lean oracle exited with {}: {}",
            output.status,
            stderr.trim()
        ));
    }

    let stdout = String::from_utf8(output.stdout)
        .map_err(|e| format!("Lean oracle stdout was not valid UTF-8: {e}"))?;
    let lines: Vec<String> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(ToOwned::to_owned)
        .collect();

    if lines.len() != inputs.len() {
        return Err(format!(
            "Lean oracle verdict count mismatch: sent {}, received {}",
            inputs.len(),
            lines.len()
        ));
    }
    Ok(lines)
}

/// Compare Rust verdicts against Lean oracle verdicts line-for-line.
///
/// # Errors
///
/// Returns an error if `cases.len() != lean_verdicts.len()`.
pub fn compare_verdicts(cases: &[DrtCase], lean_verdicts: &[String]) -> Result<DrtReport, String> {
    if cases.len() != lean_verdicts.len() {
        return Err(format!(
            "verdict slice length mismatch: rust={}, lean={}",
            cases.len(),
            lean_verdicts.len()
        ));
    }
    let mut matched = 0usize;
    let mut divergences = Vec::new();
    for (index, (case, lean)) in cases.iter().zip(lean_verdicts.iter()).enumerate() {
        if case.rust_verdict == *lean {
            matched += 1;
        } else {
            divergences.push(Divergence {
                index,
                id: case.id.clone(),
                input: case.input.clone(),
                rust_verdict: case.rust_verdict.clone(),
                lean_verdict: lean.clone(),
            });
        }
    }
    Ok(DrtReport {
        total: cases.len(),
        matched,
        divergences,
    })
}

/// Negative-control self-check #1: mutate a single Rust verdict and verify `compare_verdicts`
/// catches the exact divergence instead of silently passing.
///
/// # Errors
///
/// Returns an error if the comparator fails to detect the injected mutation.
pub fn verify_comparator_negative_control(cases: &[DrtCase]) -> Result<(), String> {
    if cases.is_empty() {
        return Err("negative control requires non-empty corpus".to_owned());
    }
    let baseline: Vec<String> = cases.iter().map(|c| c.rust_verdict.clone()).collect();
    let mut mutated = baseline.clone();
    let target_idx = cases.len() / 2;
    let target_slot = mutated
        .get_mut(target_idx)
        .ok_or_else(|| "negative control target index out of bounds".to_owned())?;
    target_slot.push_str(" MUTATED_VERDICT");

    let report = compare_verdicts(cases, &mutated)?;
    if report.divergences.len() != 1 {
        return Err(format!(
            "comparator negative control expected 1 divergence, got {}",
            report.divergences.len()
        ));
    }
    let div = report
        .divergences
        .first()
        .ok_or_else(|| "missing divergence entry".to_owned())?;
    if div.index != target_idx {
        return Err(format!(
            "comparator negative control reported index {}, expected {target_idx}",
            div.index
        ));
    }
    Ok(())
}

/// Negative-control self-check #2: feed 6 deliberately perturbed adversarial inputs (one per
/// category) to the LIVE Lean oracle vs unperturbed Rust evaluations and verify all 6 diverge,
/// proving the live Lean oracle actively computes spec verdicts rather than rubber-stamping.
///
/// # Errors
///
/// Returns an error if the live Lean oracle fails to diverge on any of the 6 perturbed probes.
pub fn verify_live_oracle_negative_controls(oracle_bin: &Path) -> Result<usize, String> {
    // 1. expiry: alive at t=1000 in Rust vs expired at t=1001 in Lean.
    let c_expiry = eval_expiry_case(
        "neg_expiry".to_owned(),
        ExpiryWindow {
            expiry_ms: Some(1_000),
            period_ms: Some(10),
        },
        ExpiryWindow {
            expiry_ms: Some(2_000),
            period_ms: Some(5),
        },
        1_000,
        RelayKind::Subscribe,
        300_000,
    );
    let bad_expiry = "expiry neg_expiry 1000 10 2000 5 1001 0 300000";

    // 2. code: v3 absent defaults to Off in Rust vs v4 absent rejected as Missing in Lean.
    let c_code = eval_code_case(
        "neg_code".to_owned(),
        RelayVersion::V3,
        TopicRelation::Off,
        RelayKind::Subscribe,
        None,
    );
    let bad_code = "code neg_code 1 0 0 -";

    // 3. relay: valid distinct endpoints in Rust vs shared endpoint in Lean.
    let c_relay = eval_relay_case(
        "neg_relay".to_owned(),
        RelayParams {
            ver: RelayVersion::V4,
            kind: RelayKind::Subscribe,
            loc_code: 3,
            src_inst: 1,
            dst_inst: 2,
            top_code: 4,
            svc: 9,
            tinst: 1,
            maj: 1,
            res: 0x8000,
            window: ExpiryWindow::unbounded(),
            ttl_ms: 300_000,
        },
    )?;
    let bad_relay = "relay neg_relay 1 0 4 1 1 4 9 1 1 32768 - - 300000";

    // 4. sample: due at now=110 in Rust vs paced out at now=109 in Lean.
    let c_sample = eval_sample_case(
        "neg_sample".to_owned(),
        SampleParams {
            ver: RelayVersion::V4,
            same_net: true,
            same_impl: true,
            caller_same_host: false,
            status: TopicRelation::Active,
            window: ExpiryWindow {
                expiry_ms: Some(1_000),
                period_ms: Some(10),
            },
            last: Some(100),
            now: 110,
        },
    );
    let bad_sample = "sample neg_sample 1 1 1 0 2 1000 10 100 109";

    // 5. holders: remote=true has peer demand in Rust vs remote=false has none in Lean.
    let h1 = holder_for_policy(
        RelayVersion::V4,
        true,
        1,
        7,
        TopicRelation::Active,
        ExpiryWindow {
            expiry_ms: Some(1_000),
            period_ms: Some(10),
        },
        None,
    );
    let c_holders = eval_holders_case(
        "neg_holders".to_owned(),
        &HoldersParams {
            ver: RelayVersion::V4,
            remote_cfg: true,
            indef: false,
            now_ms: 500,
            shared: ExpiryWindow::unbounded(),
            query_key: 1,
            remove_key: 1,
            set_rel: TopicRelation::Active,
            rows: vec![h1],
        },
    )?;
    let bad_holders = "holders neg_holders 1 0 0 500 - - 1 1 2 4 1 1 7 2 1000 10 -";

    // 6. state: direct last holder with alive residual lease (`mixed`) in Rust vs no lease
    // (`alone`) in Lean (isolating `leaveStopDue`).
    let h_direct = holder_for_policy(
        RelayVersion::V4,
        true,
        2,
        2,
        TopicRelation::Active,
        ExpiryWindow::unbounded(),
        None,
    );
    let c_state = eval_state_case(
        "neg_state".to_owned(),
        &StateParams {
            ver: RelayVersion::V4,
            remote_cfg: true,
            indef: false,
            now_ms: 100,
            episode: 0,
            next_id: 1,
            seq: 1,
            peer_seq: None,
            remote_status: TopicRelation::Active,
            established: None,
            promised: ExpiryWindow::unbounded(),
            unresolved: false,
            pending_stop_count: 0,
            latest_confirmed: false,
            next_stop_cmd: 0,
            failed: false,
            remote_pending: false,
            start_spec: None,
            stop_spec: None,
            lease_alive: true,
            leave_key: 2,
            timeout_ms: 300_000,
            rpc_dl_ms: 300_000,
            plan_kind: RelayKind::Subscribe,
            plan_win: ExpiryWindow::unbounded(),
            timer_id: 0,
            queue_id: 0,
            fan_rel: TopicRelation::Active,
            fan_win: ExpiryWindow::unbounded(),
            tick_target: 200,
            reset_caller: 0,
            holders: vec![h_direct],
            incoming: vec![h_direct],
        },
    )?;
    let bad_state = format!(
        "state neg_state 1 1 0 100 0 1 1 - 2 0 - - - - 0 0 0 0 0 0 0 0 0 0 0 - - 0 0 0 0 0 0 0 0 - - 0 0 0 0 2 300000 300000 0 - - 0 0 2 - - 200 0 1 1 {} {}",
        fmt_holder_tokens(&h_direct),
        fmt_holder_tokens(&h_direct),
    );

    let rust_cases = [c_expiry, c_code, c_relay, c_sample, c_holders, c_state];
    let perturbed = [
        bad_expiry,
        bad_code,
        bad_relay,
        bad_sample,
        bad_holders,
        bad_state.as_str(),
    ];
    let lean_out = invoke_lean_oracle(oracle_bin, &perturbed)?;
    let report = compare_verdicts(&rust_cases, &lean_out)?;
    if report.divergences.len() != rust_cases.len() {
        return Err(format!(
            "live oracle negative control expected {}/{} divergences, got {}",
            rust_cases.len(),
            rust_cases.len(),
            report.divergences.len()
        ));
    }
    Ok(report.divergences.len())
}

/// Resolve the default path to the compiled Lean oracle binary (`proofs/.lake/build/bin/up-subscription-drt`).
#[must_use]
pub fn default_oracle_path() -> PathBuf {
    if let Ok(from_env) = std::env::var("UP_SUBSCRIPTION_DRT_BIN") {
        let trimmed = from_env.trim();
        if !trimmed.is_empty() {
            return PathBuf::from(trimmed);
        }
    }
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../proofs/.lake/build/bin/up-subscription-drt")
}

/// Run the full 660-vector Rust-vs-Lean DRT cross-check plus both negative-control self-checks.
///
/// # Errors
///
/// Returns a detailed diagnostic error on any divergence, oracle error, or failed negative control.
pub fn run_full_drt(oracle_bin: &Path, seed: u64) -> Result<(DrtReport, usize), String> {
    let corpus = generate_corpus(seed)?;
    verify_comparator_negative_control(&corpus)?;
    let inputs: Vec<&str> = corpus.iter().map(|c| c.input.as_str()).collect();
    let lean_verdicts = invoke_lean_oracle(oracle_bin, &inputs)?;
    let report = compare_verdicts(&corpus, &lean_verdicts)?;
    if !report.divergences.is_empty() {
        let mut msg = format!(
            "DRT FAILED: {}/{} vectors diverged against Lean oracle {}",
            report.divergences.len(),
            report.total,
            oracle_bin.display()
        );
        for d in report.divergences.iter().take(5) {
            let _ = write!(
                msg,
                "\n  [{}] id={}\n    input: {}\n    rust : {}\n    lean : {}",
                d.index, d.id, d.input, d.rust_verdict, d.lean_verdict
            );
        }
        return Err(msg);
    }
    let live_neg = verify_live_oracle_negative_controls(oracle_bin)?;
    Ok((report, live_neg))
}
