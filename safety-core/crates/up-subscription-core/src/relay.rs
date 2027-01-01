// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Contributors to the Eclipse uProtocol Project

//! V3 and V4 uSubscription relay descriptors, status code points and topic validity.
//!
//! The core is wire-neutral: a relay carries the checked endpoints, TTL, topic and
//! options as typed values, and the serialized format is chosen and produced by the
//! shell's wire binding.

use crate::expiry::ExpiryWindow;

/// Last whole millisecond of 9999-12-31 UTC, the latest Subscribe expiration accepted.
pub const MAX_TIMESTAMP_MS: u64 = 253_402_300_799_999;
/// Default request TTL in milliseconds for remote subscription relays.
pub const DEFAULT_RELAY_TTL_MS: u32 = 300_000;
/// Largest valid request TTL in milliseconds (the unsigned 32-bit range).
pub const MAX_RELAY_TTL_MS: u64 = 4_294_967_295;

/// Service generation (spec `Version`).
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum RelayVersion {
    /// Service generation v3 (nested status and attributes wrapper).
    V3,
    /// Service generation v4 (direct scalar status and flat option fields).
    V4,
}

impl RelayVersion {
    /// Return the uEntity major version of both endpoints (`3` for v3, `4` for v4).
    #[must_use]
    pub const fn major(self) -> u8 {
        match self {
            RelayVersion::V3 => 3,
            RelayVersion::V4 => 4,
        }
    }
}

/// Client-visible topic subscription relationship status (spec `Relation`).
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum TopicRelation {
    /// Unsubscribed, possibly still tracked transiently.
    Off,
    /// Subscribe request is pending remote confirmation.
    Pending,
    /// Active subscription confirmed.
    Active,
}

/// Remote command kind (spec `Kind`): Subscribe (`.start`) or Unsubscribe (`.stop`).
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum RelayKind {
    /// Remote Subscribe command (`.start`).
    Subscribe,
    /// Remote Unsubscribe command (`.stop`).
    Unsubscribe,
}

impl RelayKind {
    /// Return the remote RPC method resource (`1` Subscribe, `2` Unsubscribe).
    #[must_use]
    pub const fn method_resource(self) -> u16 {
        match self {
            RelayKind::Subscribe => 1,
            RelayKind::Unsubscribe => 2,
        }
    }

    /// Report whether `window` may accompany this command (spec `Options.validFor`).
    #[must_use]
    pub const fn admits_window(self, window: ExpiryWindow) -> bool {
        match self {
            RelayKind::Unsubscribe => true,
            RelayKind::Subscribe => !matches!(window.expiry_ms, Some(ms) if ms > MAX_TIMESTAMP_MS),
        }
    }
}

/// Classification of a UUri authority name against spec `validHost`.
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum AuthorityClass {
    /// The empty authority naming the local system (`""`).
    Local,
    /// The wildcard authority (`"*"`).
    Wildcard,
    /// A valid concrete host or IP literal.
    Named,
    /// An authority rejected by `validHost`.
    Invalid,
}

impl AuthorityClass {
    /// The name passes `validHost` (the local and wildcard names do).
    #[must_use]
    pub const fn is_valid_host(self) -> bool {
        !matches!(self, AuthorityClass::Invalid)
    }

    /// The name is the empty local authority.
    #[must_use]
    pub const fn is_local(self) -> bool {
        matches!(self, AuthorityClass::Local)
    }

    /// The name is the wildcard authority.
    #[must_use]
    pub const fn is_wildcard(self) -> bool {
        matches!(self, AuthorityClass::Wildcard)
    }

    /// The name is a valid, nonempty, non-wildcard host usable as an RPC endpoint.
    #[must_use]
    pub const fn is_named(self) -> bool {
        matches!(self, AuthorityClass::Named)
    }
}

/// A topic UUri, with its authority name replaced by its validity class and canonical key.
///
/// The core holds no strings. The shell gives every distinct canonical authority name one
/// key, as it gives every canonical caller one `caller_key`, so equal keys mean the same
/// authority and different keys mean different ones. With that key table, a `TopicAddress`
/// determines the whole topic UUri, and [`SubscriptionRelay::topic`] is enough to
/// serialize it. Derive `authority` and `authority_key` together in a single lookup
/// of the same canonical entry. The core cannot detect a mismatched class and key.
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub struct TopicAddress {
    /// Authority class of the topic host.
    pub authority: AuthorityClass,
    /// Canonical key of the topic authority name.
    pub authority_key: u64,
    /// uEntity service type.
    pub service: u16,
    /// uEntity instance number.
    pub instance_id: u16,
    /// uEntity major version.
    pub major: u8,
    /// Resource number.
    pub resource: u16,
}

/// Why a topic is not admitted by one service generation. [`TopicCheckRequest::validate`]
/// reports the first cause in the order listed here.
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum TopicError {
    /// The authority is not a valid host.
    InvalidAuthority,
    /// The authority is the wildcard.
    WildcardAuthority,
    /// The authority is the empty local name, which v4 does not admit.
    LocalAuthority,
    /// The instance is zero.
    ZeroInstance,
    /// The instance is the wildcard, which v3 does not admit.
    WildcardInstance,
    /// The service type is the wildcard.
    WildcardService,
    /// The major version is the wildcard, which v3 does not admit.
    WildcardMajor,
    /// The resource is below `0x8000`, so it names a method.
    MethodResource,
    /// The resource is the wildcard.
    WildcardResource,
}

#[cfg(not(charon))]
impl core::fmt::Display for TopicError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::InvalidAuthority => "topic authority is not a valid host",
            Self::WildcardAuthority => "topic authority is the wildcard",
            Self::LocalAuthority => "v4 topic authority is empty",
            Self::ZeroInstance => "topic instance is zero",
            Self::WildcardInstance => "v3 topic instance is the wildcard",
            Self::WildcardService => "topic service is the wildcard",
            Self::WildcardMajor => "v3 topic major version is the wildcard",
            Self::MethodResource => "topic resource is below 0x8000",
            Self::WildcardResource => "topic resource is the wildcard",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for TopicError {}

/// A topic admission question for one service generation (spec `validTopic`).
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct TopicCheckRequest {
    /// Service generation whose rules apply.
    pub version: RelayVersion,
    /// Topic under test.
    pub topic: TopicAddress,
}

impl TopicCheckRequest {
    /// Check the versioned topic rules (v4 allows a wildcard instance and major).
    ///
    /// [`TopicCheckRequest::validate`] gives the same answer with its reason.
    #[must_use]
    pub const fn is_valid(self) -> bool {
        let t = self.topic;
        let a = t.authority;
        let base =
            a.is_valid_host() & !a.is_wildcard() & (t.instance_id != 0) & (t.service != 65535);
        let res = (t.resource >= 32768) & (t.resource != 65535);
        match self.version {
            RelayVersion::V3 => base & res & (t.instance_id != 65535) & (t.major != 255),
            RelayVersion::V4 => base & res & !a.is_local(),
        }
    }

    /// Check the versioned topic rules and name the first one broken.
    ///
    /// # Errors
    ///
    /// [`TopicError`] exactly when [`TopicCheckRequest::is_valid`] is `false`.
    pub const fn validate(self) -> Result<(), TopicError> {
        let t = self.topic;
        let v3 = matches!(self.version, RelayVersion::V3);
        if !t.authority.is_valid_host() {
            return Err(TopicError::InvalidAuthority);
        }
        if t.authority.is_wildcard() {
            return Err(TopicError::WildcardAuthority);
        }
        if !v3 & t.authority.is_local() {
            return Err(TopicError::LocalAuthority);
        }
        if t.instance_id == 0 {
            return Err(TopicError::ZeroInstance);
        }
        if v3 & (t.instance_id == 65535) {
            return Err(TopicError::WildcardInstance);
        }
        if t.service == 65535 {
            return Err(TopicError::WildcardService);
        }
        if v3 & (t.major == 255) {
            return Err(TopicError::WildcardMajor);
        }
        if t.resource < 32768 {
            return Err(TopicError::MethodResource);
        }
        if t.resource == 65535 {
            return Err(TopicError::WildcardResource);
        }
        Ok(())
    }
}

/// The deployment facts of spec `Policy` that this core consumes.
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct TopicPolicy {
    /// Service rules (`Policy.version`).
    pub version: RelayVersion,
    /// A distinct peer service requires remote commands (`Policy.remote`).
    pub remote: bool,
    /// Upstream coverage drops finite lifetimes (`Policy.indefinite`).
    pub indefinite: bool,
}

/// Inputs to [`SubscriptionRelay::try_build`] (spec `relay` arguments).
///
/// Resolve each endpoint's class and key together from one canonical table entry,
/// using the same table for the local authority and the topic authority.
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct RelayRequest {
    /// Service generation, also used to validate `topic`.
    pub version: RelayVersion,
    /// Subscribe or Unsubscribe.
    pub kind: RelayKind,
    /// Class of the local service authority.
    pub local_authority: AuthorityClass,
    /// Canonical key of the local service authority name, from the same key table as
    /// [`TopicAddress::authority_key`]. [`SubscriptionRelay::try_build`] compares the two.
    pub local_authority_key: u64,
    /// Local service instance.
    pub source_instance: u16,
    /// Peer service instance at the topic authority.
    pub sink_instance: u16,
    /// Topic being relayed.
    pub topic: TopicAddress,
    /// Lifetime and sampling options carried by a Subscribe.
    pub window: ExpiryWindow,
    /// Requested TTL in milliseconds, before narrowing.
    pub ttl_ms: u64,
}

/// Why [`SubscriptionRelay::try_build`] refused a request. The first cause is reported, in
/// the order listed here.
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum RelayError {
    /// The local authority is not a concrete host name.
    SourceAuthority,
    /// The source instance is zero or the wildcard.
    SourceInstance,
    /// The topic authority, which names the peer, is not a concrete host name.
    SinkAuthority,
    /// The sink instance is zero or the wildcard.
    SinkInstance,
    /// The topic is not valid for the requested service generation.
    Topic(TopicError),
    /// Both endpoints are the same instance of the same authority.
    SharedInstance,
    /// The TTL is zero.
    ZeroTtl,
    /// The TTL is above [`MAX_RELAY_TTL_MS`].
    TtlTooLong,
    /// The Subscribe expiration is after [`MAX_TIMESTAMP_MS`].
    ExpirationTooLate,
}

#[cfg(not(charon))]
impl core::fmt::Display for RelayError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::SourceAuthority => "local authority is not a concrete host",
            Self::SourceInstance => "source instance is zero or the wildcard",
            Self::SinkAuthority => "topic authority is not a concrete host",
            Self::SinkInstance => "sink instance is zero or the wildcard",
            Self::Topic(_) => "topic is not valid for this service generation",
            Self::SharedInstance => "source and sink are the same service instance",
            Self::ZeroTtl => "request TTL is zero",
            Self::TtlTooLong => "request TTL does not fit in 32 bits",
            Self::ExpirationTooLate => "Subscribe expiration is after the year 9999",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for RelayError {
    #[inline]
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Topic(cause) => Some(cause),
            _ => None,
        }
    }
}

/// Checked remote Subscribe or Unsubscribe relay descriptor (spec `Relay`).
///
/// The method payload is described by [`SubscriptionRelay::version`],
/// [`SubscriptionRelay::kind`], [`SubscriptionRelay::topic`] and
/// [`SubscriptionRelay::window`] (spec `fields`); the shell's wire binding serializes it
/// from these values alone. The sender supplies its own service authority
/// (spec `Policy.host`) out of band when addressing the request.
///
/// ```
/// use up_subscription_core::{
///     AuthorityClass, ExpiryWindow, RelayError, RelayKind, RelayRequest, RelayVersion,
///     SubscriptionRelay, TopicAddress, DEFAULT_RELAY_TTL_MS,
/// };
///
/// let request = RelayRequest {
///     version: RelayVersion::V4,
///     kind: RelayKind::Subscribe,
///     local_authority: AuthorityClass::Named,
///     local_authority_key: 1,
///     source_instance: 1,
///     sink_instance: 2,
///     topic: TopicAddress {
///         authority: AuthorityClass::Named,
///         authority_key: 2,
///         service: 9,
///         instance_id: 1,
///         major: 1,
///         resource: 0x8000,
///     },
///     window: ExpiryWindow::unbounded(),
///     ttl_ms: 0,
/// };
/// assert_eq!(SubscriptionRelay::try_build(request), Err(RelayError::ZeroTtl));
///
/// let ttl_ms = u64::from(DEFAULT_RELAY_TTL_MS);
/// let relay = SubscriptionRelay::try_build(RelayRequest { ttl_ms, ..request })?;
/// assert_eq!((relay.major_version(), relay.sink_resource()), (4, 1));
/// assert_eq!(relay.topic(), request.topic);
///
/// // The same instance of the same authority is one endpoint, not two.
/// let looped = RelayRequest { ttl_ms, local_authority_key: 2, sink_instance: 1, ..request };
/// assert_eq!(SubscriptionRelay::try_build(looped), Err(RelayError::SharedInstance));
/// # Ok::<(), RelayError>(())
/// ```
///
/// A descriptor is neither `Copy` nor `Clone`, and only a checked request builds one:
///
/// ```compile_fail,E0382
/// use up_subscription_core::SubscriptionRelay;
/// fn twice(relay: SubscriptionRelay) -> (SubscriptionRelay, SubscriptionRelay) {
///     (relay, relay)
/// }
/// ```
///
/// ```compile_fail,E0451
/// use up_subscription_core::{
///     AuthorityClass, ExpiryWindow, RelayKind, RelayVersion, SubscriptionRelay, TopicAddress,
/// };
/// let topic = TopicAddress {
///     authority: AuthorityClass::Named,
///     authority_key: 2,
///     service: 9,
///     instance_id: 1,
///     major: 1,
///     resource: 0x8000,
/// };
/// let forged = SubscriptionRelay {
///     relay_version: RelayVersion::V4,
///     command: RelayKind::Subscribe,
///     local_instance: 0,
///     remote_instance: 0,
///     topic,
///     request_ttl_ms: 0,
///     payload_window: ExpiryWindow::unbounded(),
/// };
/// ```
#[must_use]
#[derive(PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug))]
pub struct SubscriptionRelay {
    relay_version: RelayVersion,
    command: RelayKind,
    local_instance: u16,
    remote_instance: u16,
    topic: TopicAddress,
    request_ttl_ms: u32,
    payload_window: ExpiryWindow,
}

const fn is_concrete_instance(instance_id: u16) -> bool {
    (instance_id != 0) & (instance_id != 65535)
}

impl SubscriptionRelay {
    /// Validate endpoints, topic, TTL, and options and build a relay (spec `relay`).
    ///
    /// # Errors
    ///
    /// [`RelayError`] names the first rule the request breaks, exactly when spec `relay`
    /// yields no relay.
    pub const fn try_build(request: RelayRequest) -> Result<SubscriptionRelay, RelayError> {
        let r = request;
        if !r.local_authority.is_named() {
            return Err(RelayError::SourceAuthority);
        }
        if !is_concrete_instance(r.source_instance) {
            return Err(RelayError::SourceInstance);
        }
        if !r.topic.authority.is_named() {
            return Err(RelayError::SinkAuthority);
        }
        if !is_concrete_instance(r.sink_instance) {
            return Err(RelayError::SinkInstance);
        }
        let topic = TopicCheckRequest {
            version: r.version,
            topic: r.topic,
        };
        if let Err(cause) = topic.validate() {
            return Err(RelayError::Topic(cause));
        }
        if (r.local_authority_key == r.topic.authority_key) & (r.source_instance == r.sink_instance)
        {
            return Err(RelayError::SharedInstance);
        }
        if r.ttl_ms == 0 {
            return Err(RelayError::ZeroTtl);
        }
        if !is_valid_ttl(r.ttl_ms) {
            return Err(RelayError::TtlTooLong);
        }
        if !r.kind.admits_window(r.window) {
            return Err(RelayError::ExpirationTooLate);
        }
        Ok(SubscriptionRelay {
            relay_version: r.version,
            command: r.kind,
            local_instance: r.source_instance,
            remote_instance: r.sink_instance,
            topic: r.topic,
            #[expect(
                clippy::cast_possible_truncation,
                reason = "guarded above by is_valid_ttl (<= MAX_RELAY_TTL_MS == u32::MAX); u32::try_from is not const in Rust 1.88"
            )]
            request_ttl_ms: r.ttl_ms as u32,
            payload_window: match r.kind {
                RelayKind::Subscribe => r.window,
                RelayKind::Unsubscribe => ExpiryWindow::unbounded(),
            },
        })
    }

    /// [`SubscriptionRelay::try_build`] without the reason for a refusal.
    #[must_use]
    pub const fn build(request: RelayRequest) -> Option<SubscriptionRelay> {
        match SubscriptionRelay::try_build(request) {
            Ok(relay) => Some(relay),
            Err(_) => None,
        }
    }

    /// Return the relay service generation.
    pub const fn version(&self) -> RelayVersion {
        self.relay_version
    }

    /// Return the relayed command kind.
    pub const fn kind(&self) -> RelayKind {
        self.command
    }

    /// Return the validated local source instance (`1..=65534`).
    #[must_use]
    pub const fn source_instance(&self) -> u16 {
        self.local_instance
    }

    /// Return the validated remote sink instance (`1..=65534`).
    #[must_use]
    pub const fn sink_instance(&self) -> u16 {
        self.remote_instance
    }

    /// Return the validated topic, exactly as requested. It is field 1 of the method payload
    /// for both commands (spec `fields`), and its authority is the authority of the sink.
    pub const fn topic(&self) -> TopicAddress {
        self.topic
    }

    /// Return the wire major version of both endpoints.
    #[must_use]
    pub const fn major_version(&self) -> u8 {
        self.relay_version.major()
    }

    /// Return the remote RPC method resource of the sink.
    #[must_use]
    pub const fn sink_resource(&self) -> u16 {
        self.command.method_resource()
    }

    /// Return the validated nonzero request TTL in milliseconds.
    #[must_use]
    pub const fn ttl_ms(&self) -> u32 {
        self.request_ttl_ms
    }

    /// Return the options carried by the method payload: the request window for a
    /// Subscribe, and no lifetime or period for an Unsubscribe (spec `fields`).
    pub const fn window(&self) -> ExpiryWindow {
        self.payload_window
    }
}

/// Why [`TopicRelation::try_from_code`] refused a status code point.
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum StatusCodeError {
    /// The field is absent, and v4 defines no default for it.
    Missing,
    /// The service generation does not define this code point.
    Unknown,
}

#[cfg(not(charon))]
impl core::fmt::Display for StatusCodeError {
    #[inline]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Missing => "v4 status code is absent",
            Self::Unknown => "status code is not defined for this service generation",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for StatusCodeError {}

impl TopicRelation {
    /// Return the versioned client code point (spec `tag`).
    #[must_use]
    pub const fn code(self, version: RelayVersion) -> u8 {
        match (version, self) {
            (RelayVersion::V3, TopicRelation::Off) => 0,
            (RelayVersion::V3, TopicRelation::Pending) | (RelayVersion::V4, TopicRelation::Off) => {
                1
            }
            (RelayVersion::V3, TopicRelation::Active)
            | (RelayVersion::V4, TopicRelation::Pending) => 2,
            (RelayVersion::V4, TopicRelation::Active) => 3,
        }
    }

    /// Decode a status code point, applying the v3 absent-zero default (spec `decode`).
    ///
    /// `None` is the one answer for "no such status". Use
    /// [`TopicRelation::try_from_code`] to tell an absent v4 field from an unknown code.
    #[must_use]
    pub const fn from_code(version: RelayVersion, code: Option<u64>) -> Option<TopicRelation> {
        match (version, code) {
            (RelayVersion::V3, None | Some(0)) | (RelayVersion::V4, Some(1)) => {
                Some(TopicRelation::Off)
            }
            (RelayVersion::V3, Some(1)) | (RelayVersion::V4, Some(2)) => {
                Some(TopicRelation::Pending)
            }
            (RelayVersion::V3, Some(2)) | (RelayVersion::V4, Some(3)) => {
                Some(TopicRelation::Active)
            }
            _ => None,
        }
    }
    /// Decode a status code point and explain a refusal.
    ///
    /// An absent field means [`TopicRelation::Off`] in v3 and is refused in v4:
    ///
    /// ```
    /// use up_subscription_core::{RelayVersion, StatusCodeError, TopicRelation};
    ///
    /// let decode = TopicRelation::try_from_code;
    /// assert_eq!(decode(RelayVersion::V3, None), Ok(TopicRelation::Off));
    /// assert_eq!(decode(RelayVersion::V4, None), Err(StatusCodeError::Missing));
    /// assert_eq!(decode(RelayVersion::V4, Some(0)), Err(StatusCodeError::Unknown));
    /// assert_eq!(decode(RelayVersion::V4, Some(3)), Ok(TopicRelation::Active));
    /// ```
    ///
    /// # Errors
    ///
    /// [`StatusCodeError::Missing`] for an absent v4 field and [`StatusCodeError::Unknown`]
    /// for a code point the generation does not define.
    pub const fn try_from_code(
        version: RelayVersion,
        code: Option<u64>,
    ) -> Result<TopicRelation, StatusCodeError> {
        match TopicRelation::from_code(version, code) {
            Some(relation) => Ok(relation),
            None => match code {
                Some(_) => Err(StatusCodeError::Unknown),
                None => Err(StatusCodeError::Missing),
            },
        }
    }
}

/// Validate a request TTL against the closed unsigned 32-bit nonzero range (spec `validTTL`).
#[must_use]
pub const fn is_valid_ttl(ttl_ms: u64) -> bool {
    (ttl_ms > 0) & (ttl_ms <= MAX_RELAY_TTL_MS)
}
