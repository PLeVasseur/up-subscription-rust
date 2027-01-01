<!-- SPDX-License-Identifier: Apache-2.0 -->
# up-subscription-rust (proven from scratch)

> `PRODUCTION = NO-GO` · `SILICON_QUALIFICATION = NO-GO` · `ASIL-B = NO-GO` · `QEMU_EMULATED_ONLY` · `PRODUCT_QUALIFICATION_PASS = false`

The [uProtocol](https://github.com/eclipse-uprotocol) uSubscription service for Rust, grown slice
by slice with machine-checked evidence. Its safety core decides subscription relays, holder
lifetimes and the remote Subscribe/Unsubscribe state machine on typed values; it encodes no
bytes and depends on no wire format. The serialized formats belong to the shell's wire binding.

No qualified toolchain build, ECU silicon or safety case exists yet.

## Layout

| Path | Contents |
|---|---|
| `safety-core/` | Cargo workspace with `up-subscription-core`: Rust Edition 2021, MSRV 1.88.0 (`rust-toolchain.toml`), `#![no_std]`, `#![forbid(unsafe_code)]`, zero external dependencies, workspace `safety-core/clippy.toml`, its own `Cargo.lock`. |
| `proofs/` | Lean 4 refinement proofs of the Charon/Aeneas extraction of `safety-core` against `up-spec-lean4` `v0.12.0` (`6cf520378b293f505533ab382689bcccaa2a30d8`). |
| `verification/` | Obligations manifest (`verification/obligations.json`), slice manifests, and bare-metal ELF probe/smoke sources. |
| `.github/workflows/ci.yml` | SHA-pinned stock Cargo and Lake CI workflow (format, clippy, unit/doctest, rustdoc, bare-metal target check, Lake proof build, and theorem-scoped `lake check --paranoid` multi-kernel replay). |

## Specification pin

`proofs/lakefile.toml` pins [`up-spec-lean4`](https://github.com/PLeVasseur/up-spec-lean4)
`v0.12.0` (`6cf520378b293f505533ab382689bcccaa2a30d8`). `Execution.SubscriptionWire` builds
format-neutral `UPProtocol.Basics.Field` lists rather than serialized bytes; field 1 carries
`Field.message 1 u.fields` for the relay's topic. For offline local Lake builds, pass
`--packages <json>` pointing `«up-spec-lean4»`, `aeneas`, and transitive Lean packages to local
checkouts.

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

Verification runs directly via stock Cargo (`1.88.0`) and stock Lake (`v4.36.0`):

- `cargo +1.88.0 fmt --manifest-path safety-core/Cargo.toml --check`
- `cargo +1.88.0 clippy --manifest-path safety-core/Cargo.toml --all-targets -- -D warnings`
- `cargo +1.88.0 test --manifest-path safety-core/Cargo.toml --offline`
- `RUSTDOCFLAGS="-D warnings" cargo +1.88.0 doc --manifest-path safety-core/Cargo.toml --no-deps`
- `cargo +1.88.0 check --manifest-path safety-core/Cargo.toml --target thumbv7em-none-eabihf --lib`
- `lake --no-cache --wfail build` in `proofs/` and theorem-scoped `lake check --from-export ... --paranoid`
