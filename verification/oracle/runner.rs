// SPDX-License-Identifier: Apache-2.0
//! G10 Rust runner for up-subscription-core C2. Reads harness vectors (`<case-id>\t<op>\t<arg>...`)
//! on stdin and prints one observation per case in the format of `oracle/lean/Oracle.lean`:
//! `<case-id>\t<op>\tv=<n>,<n>,...\tbranch=<label>`.
//!
//! The runner plays the shell binding: it derives the cached policy facts (`remote`, `uses_peer`,
//! `remote_forwarding`, the two timeouts) from the same policy recipe the Lean oracle hands to the
//! spec's `Policy` functions, keys authority names by one table, renders a relay's typed payload
//! (its field keys, option values and field 1 as bytes from `SubscriptionRelay::topic` alone), and otherwise asks
//! the production core, through its public API only, for every decision. Tables, attempts and
//! states are built only through public constructors and transitions.
use std::io::{self, BufRead, Write};
use up_subscription_core::{
    is_valid_ttl, AttemptPhase, AttemptTiming, AuthorityClass, ExpiryWindow, HolderTable,
    RelayError, RelayKind, RelayRequest, RelayVersion, RemoteAttempt, ResetCaller, ResetError,
    StateParts, StatusCodeError, SubscriberHolder, SubscriptionRelay, SubscriptionState,
    TopicAddress, TopicCheckRequest, TopicError, TopicPolicy, TopicRelation,
};

const NOWS: [u64; 8] = [0, 1, 999, 1000, 1001, 2000, 300_000, 300_001];
const EXPS: [u64; 8] = [
    0,
    1,
    999,
    1000,
    1001,
    2000,
    253_402_300_799_999,
    253_402_300_800_000,
];
const PERS: [u64; 5] = [0, 1, 5, 10, 4_294_967_295];
const TTLS: [u64; 7] = [0, 1, 2, 300_000, 4_294_967_295, 4_294_967_296, u64::MAX];
const SERVICES: [u64; 5] = [0, 1, 65535, 9, 10];
const INSTANCES: [u64; 4] = [0, 1, 65534, 65535];
const MAJORS: [u64; 3] = [0, 1, 255];
const RESOURCES: [u64; 6] = [0, 1, 32767, 32768, 65535, 40000];
const ENDPOINTS: [u64; 5] = [0, 1, 2, 65534, 65535];
const V3_TIMEOUTS: [u64; 3] = [0, 300_000, 400_000];
/// The binding's authority table: a name's canonical key is its position.
const AUTHORITIES: [&str; 6] = ["", "*", "a", "b", "A", "B"];
/// Capacity of the state's holder table in the `state` op.
const STATE_CAPACITY: usize = 4;

fn pick(xs: &[u64], i: u64) -> u64 {
    xs.get(i as usize).copied().unwrap_or(0)
}

struct Reader<'a> {
    nums: &'a [u64],
    at: usize,
}

impl Reader<'_> {
    fn nat(&mut self) -> u64 {
        let v = self.nums.get(self.at).copied().unwrap_or(0);
        self.at += 1;
        v
    }
    fn flag(&mut self) -> bool {
        self.nat() != 0
    }
    /// `expiryKind expiryIndex periodKind periodIndex`.
    fn window(&mut self) -> ExpiryWindow {
        let ek = self.flag();
        let ei = self.nat();
        let pk = self.flag();
        let pi = self.nat();
        ExpiryWindow {
            expiry_ms: ek.then(|| pick(&EXPS, ei)),
            period_ms: pk.then(|| pick(&PERS, pi) as u32),
        }
    }
}

fn version(n: u64) -> RelayVersion {
    if n == 0 {
        RelayVersion::V3
    } else {
        RelayVersion::V4
    }
}
fn relation(n: u64) -> TopicRelation {
    match n {
        0 => TopicRelation::Off,
        1 => TopicRelation::Pending,
        _ => TopicRelation::Active,
    }
}
fn kind(n: u64) -> RelayKind {
    if n == 0 {
        RelayKind::Subscribe
    } else {
        RelayKind::Unsubscribe
    }
}
/// Reason numbers of `Oracle.lean` `topicReason`, with its labels.
fn topic_reason(e: TopicError) -> (u64, &'static str) {
    match e {
        TopicError::InvalidAuthority => (1, "invalid_authority"),
        TopicError::WildcardAuthority => (2, "wildcard_authority"),
        TopicError::LocalAuthority => (3, "local_authority"),
        TopicError::ZeroInstance => (4, "zero_instance"),
        TopicError::WildcardInstance => (5, "wildcard_instance"),
        TopicError::WildcardService => (6, "wildcard_service"),
        TopicError::WildcardMajor => (7, "wildcard_major"),
        TopicError::MethodResource => (8, "method_resource"),
        TopicError::WildcardResource => (9, "wildcard_resource"),
    }
}
/// Reason numbers of `Oracle.lean` `relayReason`, with its labels.
fn relay_reason(e: RelayError) -> (u64, &'static str) {
    match e {
        RelayError::SourceAuthority => (1, "source_authority"),
        RelayError::SourceInstance => (2, "source_instance"),
        RelayError::SinkAuthority => (3, "sink_authority"),
        RelayError::SinkInstance => (4, "sink_instance"),
        RelayError::SharedInstance => (5, "shared_instance"),
        RelayError::ZeroTtl => (6, "zero_ttl"),
        RelayError::TtlTooLong => (7, "ttl_too_long"),
        RelayError::ExpirationTooLate => (8, "expiration_too_late"),
        RelayError::Topic(e) => (10 + topic_reason(e).0, "topic"),
    }
}
fn rel_code(r: TopicRelation) -> u64 {
    match r {
        TopicRelation::Off => 0,
        TopicRelation::Pending => 1,
        TopicRelation::Active => 2,
    }
}
fn phase_code(p: AttemptPhase) -> u64 {
    match p {
        AttemptPhase::Live => 0,
        AttemptPhase::TimedOut => 1,
        AttemptPhase::Queued => 2,
        AttemptPhase::Superseded => 3,
    }
}
fn b(x: bool) -> Vec<u64> {
    vec![u64::from(x)]
}
fn opt_out(o: Option<u64>) -> Vec<u64> {
    match o {
        None => vec![0, 0],
        Some(v) => vec![1, v],
    }
}
fn window_out(w: ExpiryWindow) -> Vec<u64> {
    let mut v = opt_out(w.expiry_ms);
    v.extend(opt_out(w.period_ms.map(u64::from)));
    v
}

/// The binding's view of one deployment: the spec `Policy` recipe and the facts it caches.
struct Case {
    v4: bool,
    topic_host: &'static str,
    same_domain: bool,
    remote: bool,
    mask: u64,
    policy: TopicPolicy,
    timing: AttemptTiming,
}

/// `version topicSame sameNetwork sameImplementation localInstance peerInstance indefinite
/// v3Timeout rpc hostMask`, with the cached facts computed as the spec's `Policy` defines them.
fn read_policy(r: &mut Reader) -> Case {
    let v4 = r.nat() != 0;
    let topic_same = r.flag();
    let same_network = r.flag();
    let same_impl = r.flag();
    let li = r.nat();
    let pi = r.nat();
    let indefinite = r.flag();
    let v3t = pick(&V3_TIMEOUTS, r.nat());
    let rpc = r.nat();
    let mask = r.nat();
    let topic_host = if topic_same { "a" } else { "b" };
    let same_domain = same_network && same_impl;
    let remote = topic_host != "a" || (v4 && li != pi && !same_domain);
    let timeout_ms = if v4 { 300_000 } else { v3t.max(300_000) };
    let rpc_deadline_ms = match rpc {
        0 => timeout_ms,
        1 => 100,
        _ => 500_000,
    };
    Case {
        v4,
        topic_host,
        same_domain,
        remote,
        mask,
        policy: TopicPolicy {
            version: version(u64::from(v4)),
            remote,
            indefinite,
        },
        timing: AttemptTiming {
            timeout_ms,
            rpc_deadline_ms,
        },
    }
}

impl Case {
    fn caller_host(&self, key: u64) -> &'static str {
        if (self.mask >> key.min(63)) % 2 == 1 {
            "a"
        } else {
            "c"
        }
    }
    fn remote_forwarding(&self, key: u64) -> bool {
        self.topic_host != self.caller_host(key) || (self.v4 && !self.same_domain)
    }
    fn uses_peer(&self, key: u64) -> bool {
        (!self.v4 || self.remote_forwarding(key)) && self.remote
    }
}

/// `present key client status window lastKind lastIndex`.
fn read_holder(r: &mut Reader, c: &Case) -> Option<SubscriberHolder> {
    let present = r.flag();
    let caller_key = r.nat();
    let client_id = r.nat() as u32;
    let status = relation(r.nat());
    let window = r.window();
    let lk = r.flag();
    let li = r.nat();
    present.then(|| SubscriberHolder {
        client_id,
        caller_key,
        uses_peer: c.uses_peer(caller_key),
        remote_forwarding: c.remote_forwarding(caller_key),
        status,
        window,
        last_sample_ms: lk.then(|| pick(&NOWS, li)),
    })
}

/// Join each present row, last first, into a fresh table; refused joins leave it unchanged.
fn join_all<const H: usize>(rows: &[Option<SubscriberHolder>]) -> HolderTable<H> {
    let mut t = HolderTable::new();
    for h in rows.iter().rev().flatten() {
        let _ = t.upsert(*h);
    }
    t
}

fn holder_out(h: &SubscriberHolder) -> Vec<u64> {
    let mut v = vec![h.caller_key, u64::from(h.client_id), rel_code(h.status)];
    v.extend(window_out(h.window));
    v.extend(opt_out(h.last_sample_ms));
    v
}

fn rows_out<const H: usize>(t: &HolderTable<H>) -> Vec<u64> {
    let rows: Vec<SubscriberHolder> = (0..H).filter_map(|i| t.row(i)).collect();
    let mut v = vec![rows.len() as u64];
    for h in &rows {
        v.extend(holder_out(h));
    }
    v
}

fn call_out(a: &RemoteAttempt) -> Vec<u64> {
    let mut v = vec![
        a.attempt_id(),
        a.episode(),
        u64::from(a.kind() == RelayKind::Unsubscribe),
        a.due_ms(),
    ];
    v.extend(window_out(a.window()));
    v.extend([phase_code(a.phase()), a.sequence(), a.rpc_due_ms()]);
    v
}

fn slot_out(a: Option<&RemoteAttempt>) -> Vec<u64> {
    match a {
        None => vec![0],
        Some(a) => [vec![1], call_out(a)].concat(),
    }
}

/// A state with only the given clock and counters.
fn base(
    now_ms: u64,
    episode: u64,
    next: u64,
    seq: u64,
) -> Option<SubscriptionState<STATE_CAPACITY>> {
    let mut parts = SubscriptionState::<STATE_CAPACITY>::new(now_ms).into_parts();
    parts.episode = episode;
    parts.next_attempt_id = next;
    parts.sequence = seq;
    SubscriptionState::from_parts(parts).ok()
}

/// `now episode next seq window phase timerNow`: allocate, then drive to `phase`. The recipe's
/// deadlines never reach the 64-bit limit, so allocation always succeeds.
fn read_call_with(
    r: &mut Reader,
    c: &Case,
    k: RelayKind,
    override_ep: Option<u64>,
    avoid_id: Option<u64>,
    avoid_seq: Option<u64>,
) -> Option<(RemoteAttempt, RemoteAttempt)> {
    let now_ms = pick(&NOWS, r.nat());
    let episode = r.nat();
    let next = r.nat();
    let seq = r.nat();
    let window = r.window();
    let phase = r.nat();
    let timer_now = pick(&NOWS, r.nat());
    // Replay the same recipe twice. The detached call keeps every raw field.
    let make = |episode, next, seq| {
        let mut a = base(now_ms, episode, next, seq)?.plan_attempt(k, c.timing, window)?;
        let id = a.attempt_id();
        if phase >= 1 {
            a.time_out(c.policy.version, timer_now, id);
        }
        if phase == 2 {
            a.queue(id);
        }
        if phase == 3 {
            a.supersede();
        }
        Some(a)
    };
    let distinct = |n: u64, avoid| n.checked_add(u64::from(avoid == Some(n)));
    let valid = make(
        override_ep.unwrap_or(episode),
        distinct(next, avoid_id)?,
        distinct(seq, avoid_seq)?,
    )?;
    Some((valid, make(episode, next, seq)?))
}

fn read_call(r: &mut Reader, c: &Case, k: RelayKind) -> Option<RemoteAttempt> {
    Some(read_call_with(r, c, k, None, None, None)?.1)
}

/// The `state` recipe (see `Oracle.lean` `readState`); slot order is irrelevant to Rust.
fn read_state(
    r: &mut Reader,
    c: &Case,
) -> Option<(SubscriptionState<STATE_CAPACITY>, RemoteAttempt)> {
    let now_ms = pick(&NOWS, r.nat());
    let rows: Vec<Option<SubscriberHolder>> = (0..4).map(|_| read_holder(r, c)).collect();
    let remote_status = relation(r.nat());
    let est_present = r.flag();
    let est = r.window();
    let promised = r.window();
    let episode = r.nat();
    let mut next_attempt_id = r.nat();
    let unresolved = r.flag();
    let pending_stop_count = r.nat() as u32;
    let latest_confirmed = r.flag();
    let next_stop_cmd = r.nat();
    let failed = r.flag();
    let remote_pending = r.flag();
    let mut sequence = r.nat();
    let psp = r.flag();
    let ps = r.nat();
    let start_present = r.flag();
    let (start, start_raw) = read_call_with(r, c, RelayKind::Subscribe, Some(episode), None, None)?;
    let stop_present = r.flag();
    let (stop, _) = read_call_with(
        r,
        c,
        RelayKind::Unsubscribe,
        Some(episode),
        start_present.then_some(start.attempt_id()),
        start_present.then_some(start.sequence()),
    )?;
    let _stop_first = r.flag();
    let gap = r.nat();
    let mut holders: HolderTable<STATE_CAPACITY> = join_all(&rows);
    let _ = holders.remove(gap);
    let use_start = start_present && holders.has_peer_demand();
    let current_start = use_start.then_some(start);
    let active_stop = stop_present.then_some(stop);
    for call in [current_start.as_ref(), active_stop.as_ref()]
        .into_iter()
        .flatten()
    {
        next_attempt_id = next_attempt_id.max(call.attempt_id().checked_add(1)?);
        sequence = sequence.max(call.sequence().checked_add(1)?);
    }
    if psp {
        sequence = sequence.max(ps.checked_add(1)?);
    }
    let parts: StateParts<STATE_CAPACITY> = {
        let mut p = SubscriptionState::<STATE_CAPACITY>::new(now_ms).into_parts();
        p.holders = holders;
        p.remote_status = remote_status;
        p.established = est_present.then_some(est);
        p.promised = promised;
        p.episode = episode;
        p.next_attempt_id = next_attempt_id;
        p.current_start = current_start;
        p.active_stop = active_stop;
        p.stop_debt.unresolved = unresolved;
        p.stop_debt.pending_stop_count = pending_stop_count;
        p.stop_debt.latest_confirmed = latest_confirmed;
        p.next_stop_cmd = next_stop_cmd;
        p.failed = failed;
        p.remote_pending = remote_pending;
        p.sequence = sequence;
        p.peer_sequence = psp.then_some(ps);
        p
    };
    Some((SubscriptionState::from_parts(parts).ok()?, start_raw))
}

fn state_out(s: &SubscriptionState<STATE_CAPACITY>) -> Vec<u64> {
    let mut v = vec![s.now_ms()];
    v.extend(rows_out(s.holders()));
    v.push(rel_code(s.remote_status()));
    match s.established() {
        None => v.extend([0, 0, 0, 0, 0]),
        Some(w) => {
            v.push(1);
            v.extend(window_out(w));
        }
    }
    v.extend(window_out(s.promised()));
    v.extend([s.episode(), s.next_attempt_id()]);
    v.extend(slot_out(s.current_start()));
    v.extend(slot_out(s.active_stop()));
    let d = s.stop_debt();
    v.extend(b(d.unresolved));
    v.push(u64::from(d.pending_stop_count));
    v.extend(b(d.latest_confirmed));
    v.push(s.next_stop_cmd());
    v.extend(b(s.failed()));
    v.extend(b(s.remote_pending()));
    v.push(s.sequence());
    v.extend(opt_out(s.peer_sequence()));
    v
}

/// Authority class and canonical key of a class index (`second` selects the topic's own host).
fn authority(cls: u64, second: bool) -> (AuthorityClass, u64) {
    let (class, host) = match cls {
        0 => (AuthorityClass::Local, ""),
        1 => (AuthorityClass::Wildcard, "*"),
        2 => (AuthorityClass::Named, if second { "b" } else { "a" }),
        _ => (AuthorityClass::Invalid, if second { "B" } else { "A" }),
    };
    let key = AUTHORITIES.iter().position(|name| *name == host);
    (class, key.unwrap_or(AUTHORITIES.len()) as u64)
}

fn topic(r: &mut Reader, second: bool, cls: u64) -> TopicAddress {
    let (authority, authority_key) = authority(cls, second);
    TopicAddress {
        authority,
        authority_key,
        service: pick(&SERVICES, r.nat()) as u16,
        instance_id: pick(&INSTANCES, r.nat()) as u16,
        major: pick(&MAJORS, r.nat()) as u8,
        resource: pick(&RESOURCES, r.nat()) as u16,
    }
}

fn varint(out: &mut Vec<u64>, mut v: u64) {
    while v >= 128 {
        out.push(128 + v % 128);
        v /= 128;
    }
    out.push(v);
}

/// Field 1 of the relay payload, as the wire binding writes it from the relay's topic.
fn topic_field(t: TopicAddress) -> Vec<u64> {
    let name = AUTHORITIES
        .get(t.authority_key as usize)
        .copied()
        .unwrap_or("?");
    let mut body = Vec::new();
    varint(&mut body, 8 + 2);
    varint(&mut body, name.len() as u64);
    body.extend(name.bytes().map(u64::from));
    let numbers = [
        u64::from(t.service),
        u64::from(t.instance_id),
        u64::from(t.major),
        u64::from(t.resource),
    ];
    for (tag, value) in (2u64..).zip(numbers) {
        varint(&mut body, 8 * tag);
        varint(&mut body, value);
    }
    let mut field = Vec::new();
    varint(&mut field, 8 + 2);
    varint(&mut field, body.len() as u64);
    field.extend(body);
    field
}

/// The binding's rendering of a relay's typed payload: the spec field keys it writes.
fn field_keys(relay: &SubscriptionRelay) -> Vec<u64> {
    let w = relay.window();
    let mut keys = vec![1];
    if relay.kind() == RelayKind::Subscribe {
        match relay.version() {
            RelayVersion::V3 => {
                if w.expiry_ms.is_some() || w.period_ms.is_some() {
                    keys.push(3);
                }
            }
            RelayVersion::V4 => {
                if w.expiry_ms.is_some() {
                    keys.push(2);
                }
                if w.period_ms.is_some() {
                    keys.push(3);
                }
            }
        }
    }
    keys
}

fn table_op<const H: usize>(r: &mut Reader, c: &Case) -> (Vec<u64>, &'static str) {
    let rows: Vec<Option<SubscriberHolder>> = (0..4).map(|_| read_holder(r, c)).collect();
    let gap = r.nat();
    let key = r.nat();
    let now = pick(&NOWS, r.nat());
    let shared = r.window();
    let rel = relation(r.nat());
    let incoming = read_holder(r, c);
    let fresh = || {
        let mut t: HolderTable<H> = join_all(&rows);
        let _ = t.remove(gap);
        t
    };
    let t = fresh();
    let mut out = vec![t.len() as u64];
    out.extend(b(t.is_empty()));
    out.push(rel_code(t.read_status(key)));
    out.extend(b(t.has_peer_demand()));
    out.extend(b(t.has_alive_holder(now)));
    out.extend(window_out(t.aggregate_peer_demand(c.policy)));
    out.extend(b(t.covers_peer_demand(now, shared)));
    out.extend(b(t.is_stop_due(c.policy, key)));
    let mut set = fresh();
    set.set_peer_status(rel);
    out.extend(rows_out(&set));
    let mut expired = fresh();
    expired.expire(now);
    out.extend(rows_out(&expired));
    let mut removed = fresh();
    let found = removed.remove(key);
    out.extend(rows_out(&removed));
    match found {
        None => out.push(0),
        Some(h) => {
            out.push(1);
            out.extend(holder_out(&h));
        }
    }
    let mut up = fresh();
    let label = match incoming {
        None => {
            out.push(0);
            "none"
        }
        Some(h) => {
            if up.upsert(h).is_ok() {
                out.push(1);
                "joined"
            } else {
                out.push(2);
                "full"
            }
        }
    };
    out.extend(rows_out(&up));
    (out, label)
}

fn eval(op: &str, r: &mut Reader) -> Option<(Vec<u64>, &'static str)> {
    Some(match op {
        "codes" => {
            let v = version(r.nat());
            let rel = relation(r.nat());
            let present = r.flag();
            let value = r.nat();
            let d = TopicRelation::from_code(v, present.then_some(value));
            let explained = TopicRelation::try_from_code(v, present.then_some(value));
            let label = match d {
                None if explained == Err(StatusCodeError::Missing) => "missing",
                None => "unknown",
                Some(TopicRelation::Off) => "off",
                Some(TopicRelation::Pending) => "pending",
                Some(TopicRelation::Active) => "active",
            };
            let mut out = vec![u64::from(rel.code(v))];
            out.push(d.map_or(3, rel_code));
            out.push(match explained {
                Ok(r) => rel_code(r),
                Err(StatusCodeError::Missing) => 3,
                Err(StatusCodeError::Unknown) => 4,
            });
            (out, label)
        }
        "ttl" => {
            let ok = is_valid_ttl(pick(&TTLS, r.nat()));
            (b(ok), if ok { "valid" } else { "invalid" })
        }
        "topic" => {
            let v = version(r.nat());
            let cls = r.nat();
            let t = topic(r, true, cls);
            let request = TopicCheckRequest {
                version: v,
                topic: t,
            };
            let (reason, label) = request.validate().err().map_or((0, "valid"), topic_reason);
            (vec![u64::from(request.is_valid()), reason], label)
        }
        "admits" => {
            let k = kind(r.nat());
            let ok = k.admits_window(r.window());
            (b(ok), if ok { "admitted" } else { "rejected" })
        }
        "relay" => {
            let v = version(r.nat());
            let k = kind(r.nat());
            let (local_authority, local_authority_key) = authority(r.nat(), false);
            let source_instance = pick(&ENDPOINTS, r.nat()) as u16;
            let sink_instance = pick(&ENDPOINTS, r.nat()) as u16;
            let tcls = r.nat();
            let start = r.at;
            r.at += 4;
            let shared = r.flag();
            let after = r.at;
            r.at = start;
            let t = topic(r, !shared, tcls);
            r.at = after;
            let window = r.window();
            let ttl_ms = pick(&TTLS, r.nat());
            let req = RelayRequest {
                version: v,
                kind: k,
                local_authority,
                local_authority_key,
                source_instance,
                sink_instance,
                topic: t,
                window,
                ttl_ms,
            };
            let built = u64::from(SubscriptionRelay::build(req).is_some());
            match SubscriptionRelay::try_build(req) {
                Err(e) => {
                    let (reason, label) = relay_reason(e);
                    (vec![built, reason], label)
                }
                Ok(x) => {
                    let keys = field_keys(&x);
                    let mut out = vec![
                        built,
                        0,
                        u64::from(x.source_instance()),
                        u64::from(x.sink_instance()),
                        u64::from(x.major_version()),
                        u64::from(x.major_version()),
                        u64::from(x.sink_resource()),
                        u64::from(x.ttl_ms()),
                        keys.len() as u64,
                    ];
                    out.extend(keys);
                    let t = x.topic();
                    out.extend([
                        t.authority_key,
                        u64::from(t.service),
                        u64::from(t.instance_id),
                    ]);
                    out.extend([u64::from(t.major), u64::from(t.resource)]);
                    out.extend(topic_field(t));
                    out.extend(window_out(x.window()));
                    let label = if x.kind() == RelayKind::Subscribe {
                        "start"
                    } else {
                        "stop"
                    };
                    (out, label)
                }
            }
        }
        "window" => {
            let a = r.window();
            let c = r.window();
            let now = pick(&NOWS, r.nat());
            let cv = a.covers(c);
            let mut out = b(a.is_alive(now));
            out.extend(b(cv));
            out.extend(window_out(a.merge(c)));
            (out, if cv { "covered" } else { "uncovered" })
        }
        "table" => {
            let c = read_policy(r);
            match r.nat() {
                0 => table_op::<1>(r, &c),
                1 => table_op::<2>(r, &c),
                2 => table_op::<3>(r, &c),
                _ => table_op::<4>(r, &c),
            }
        }
        "sample" => {
            let c = read_policy(r);
            let now = pick(&NOWS, r.nat());
            match read_holder(r, &c) {
                None => (vec![0], "absent"),
                Some(mut h) => {
                    let due = h.is_sample_due(c.policy.version, now);
                    if due {
                        h.last_sample_ms = Some(now);
                    }
                    let mut out = b(due);
                    out.push(1);
                    out.extend(holder_out(&h));
                    (out, if due { "due" } else { "held" })
                }
            }
        }
        "call" => {
            let c = read_policy(r);
            let k = kind(r.nat());
            let start = r.at;
            let call = read_call(r, &c, k)?;
            let timer_now = pick(&NOWS, r.nat());
            let timer_id = r.nat();
            let queue_id = r.nat();
            let again = |c: &Case| {
                read_call(
                    &mut Reader {
                        nums: r.nums,
                        at: start,
                    },
                    c,
                    k,
                )
            };
            let mut out = call_out(&call);
            let mut sup = again(&c)?;
            sup.supersede();
            out.extend(call_out(&sup));
            let mut timed = again(&c)?;
            timed.time_out(c.policy.version, timer_now, timer_id);
            out.extend(call_out(&timed));
            let mut queued = again(&c)?;
            queued.queue(queue_id);
            out.extend(call_out(&queued));
            let label = match call.phase() {
                AttemptPhase::Live => "live",
                AttemptPhase::TimedOut => "timed_out",
                AttemptPhase::Queued => "queued",
                AttemptPhase::Superseded => "superseded",
            };
            (out, label)
        }
        "state" => {
            let c = read_policy(r);
            let start = r.at;
            let (s, start_raw) = read_state(r, &c)?;
            let query_now = pick(&NOWS, r.nat());
            // The binding's lease is alive through `query_now` or, when off, expired at 0.
            let lease_alive = r.flag() || query_now == 0;
            let alloc_kind = kind(r.nat());
            let alloc_window = r.window();
            let fan_rel = relation(r.nat());
            let fan_window = r.window();
            let timer_id = r.nat();
            let queue_id = r.nat();
            let reset_code = r.nat() as u16;
            let fresh = |c: &Case| {
                read_state(
                    &mut Reader {
                        nums: r.nums,
                        at: start,
                    },
                    c,
                )
                .map(|(state, _)| state)
            };
            let mut out = slot_out(s.live_start());
            out.extend(b(s.has_stop_debt()));
            let needs = s.needs_remote_start(c.policy, s.holders());
            out.extend(b(needs));
            for slot in [s.current_start(), s.active_stop()] {
                match slot {
                    None => out.extend([0, 0]),
                    Some(a) => {
                        out.push(1);
                        out.extend(b(s.is_attempt_required(a)));
                    }
                }
            }
            let alloc = s.plan_attempt(alloc_kind, c.timing, alloc_window)?;
            out.extend(call_out(&alloc));
            out.extend(b(s.is_expiry_stop_due(c.policy, query_now, lease_alive)));
            out.extend(b(lease_alive));
            let mut aged = fresh(&c)?;
            aged.age(query_now);
            out.extend(state_out(&aged));
            let mut fan = fresh(&c)?;
            fan.apply_fanout(fan_rel, fan_window);
            out.extend(state_out(&fan));
            let mut timer = fresh(&c)?;
            timer.fire_timer(c.policy.version, timer_id);
            out.extend(state_out(&timer));
            let mut queued = fresh(&c)?;
            queued.queue_retry(queue_id);
            out.extend(state_out(&queued));
            let mut reset = fresh(&c)?;
            let denied = match reset.reset(ResetCaller::from_caller_type(reset_code)) {
                Ok(()) => false,
                Err(ResetError::PermissionDenied) => true,
                Err(ResetError::EpisodeExhausted) => false,
            };
            out.push(u64::from(denied));
            out.extend(state_out(&reset));
            out.extend(b(s.is_attempt_required(&start_raw)));
            let label = match (needs, denied) {
                (true, true) => "needs_start_denied",
                (true, false) => "needs_start_reset",
                (false, true) => "covered_denied",
                (false, false) => "covered_reset",
            };
            (out, label)
        }
        _ => return None,
    })
}

fn main() {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    for line in stdin.lock().lines().map_while(Result::ok) {
        let mut parts = line.split('\t');
        let (Some(cid), Some(op)) = (parts.next(), parts.next()) else {
            continue;
        };
        let nums: Vec<u64> = parts.filter_map(|x| x.parse().ok()).collect();
        let mut r = Reader { nums: &nums, at: 0 };
        let (vals, label) = eval(op, &mut r).unwrap_or((Vec::new(), "unrealizable"));
        let csv: Vec<String> = vals.iter().map(u64::to_string).collect();
        let _ = writeln!(out, "{cid}\t{op}\tv={}\tbranch={label}", csv.join(","));
    }
}
