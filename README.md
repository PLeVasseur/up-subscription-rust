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
| `safety-core/` | Cargo workspace with `up-subscription-core`: Rust Edition 2021, MSRV 1.89 (toolchain `1.100.1` in `rust-toolchain.toml`), `#![no_std]`, `#![forbid(unsafe_code)]`, zero external dependencies, workspace `safety-core/clippy.toml`, its own `Cargo.lock`. |
| `proofs/` | Lean 4 refinement proofs of the Charon/Aeneas extraction of `safety-core` against `up-spec-lean4` `v0.12.1` (`ef16835a8a83b422f54e35fefe436079d826e693`, pinned in `proofs/SPEC_PIN.json`), plus the standalone `up-subscription-drt` Lean 4 DRT oracle (`proofs/drt/Drt.lean`, outside `UpSubscriptionCoreAllProofs`). |
| `verification/` | Bare-metal ELF probe and QEMU smoke sources (`verification/elf/{probe,smoke}.rs`) audited via `up-elf-check`, and the zero-external-dep Rust-vs-Lean DRT diagnostic lane (`verification/diagnostics/drt/`). |
| `deny.toml` | Stock `cargo-deny` policy (advisories, licenses, bans, sources). |
| `.github/workflows/ci.yml` | SHA-pinned stock Cargo, `cargo-deny`, 5-ISA `up-elf-check` + QEMU smoke, Lake proof build, `up-lean-check`, `nanoda_bin` hard-error replay, theorem-scoped `lake check --paranoid` multi-kernel replay, and live Rust-vs-Lean DRT cross-check. |

## Specification pin

`proofs/lakefile.toml` and `proofs/SPEC_PIN.json` pin [`up-spec-lean4`](https://github.com/PLeVasseur/up-spec-lean4)
`v0.12.1` (`ef16835a8a83b422f54e35fefe436079d826e693`). `Execution.SubscriptionWire` builds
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

Verification runs directly via stock Cargo (`1.100.1` primary, `1.89.0` MSRV floor), `cargo-deny`, `up-elf-check`, stock Lake (`v4.36.0`), `up-lean-check`, `nanoda_bin`, and `lake check --paranoid`:

- `cargo +1.100.1 fmt --manifest-path safety-core/Cargo.toml --check`
- `cargo +1.100.1 clippy --manifest-path safety-core/Cargo.toml --all-targets -- -D warnings`
- `cargo +1.100.1 test --manifest-path safety-core/Cargo.toml --offline`
- `cargo +1.89.0 check --manifest-path safety-core/Cargo.toml --all-targets --locked --offline`
- `cargo deny --manifest-path safety-core/Cargo.toml --config deny.toml check advisories bans licenses sources`
- `RUSTDOCFLAGS="-D warnings" cargo +1.100.1 doc --manifest-path safety-core/Cargo.toml --no-deps`
- `up-elf-check audit --crate-dir safety-core/crates/up-subscription-core --probe verification/elf/probe.rs --smoke verification/elf/smoke.rs --qemu`
- `lake --no-cache --wfail build` in `proofs/`, `up-lean-check proofs --spec <up-spec-lean4> --project proofs --gen-prefix UpSubscriptionCore --root UpSubscriptionCoreAllProofs`, `nanoda_bin` replay (`unpermitted_axiom_hard_error: true`), and theorem-scoped `lake check --from-export ... --paranoid`
- `lake --no-cache --wfail build up-subscription-drt` in `proofs/` and `UP_SUBSCRIPTION_DRT_REQUIRE=1 cargo +1.100.1 test --manifest-path verification/diagnostics/drt/Cargo.toml --locked -- --include-ignored` (660 deterministic vectors + comparator and live-oracle negative controls)
