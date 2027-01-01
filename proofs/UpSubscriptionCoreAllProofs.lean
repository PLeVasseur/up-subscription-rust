-- SPDX-License-Identifier: Apache-2.0
import UpSubscriptionCore.Equality
import UpSubscriptionCore.Relay
import UpSubscriptionCore.State
import UpSubscriptionCore.Witness

/-!
# `up-subscription-core`: release root of the refinement proofs

Imports every proof module: `Common` (abstractions, slot-array lemmas), `Expiry`, `Relay`
(wire-neutral relay descriptors and status code points), `Holders` (the holder table, proved
for every capacity `H`), `State` (attempts and the subscription state machine), `Equality`
(the extracted `PartialEq` and `Clone` instances) and `Witness` (concrete non-vacuity witnesses
for every public operation in `verification/obligations.json`).

The specification is `up-spec-lean4` `v0.12.0` (`6cf520378b293f505533ab382689bcccaa2a30d8`),
where `Subscription.fields` produces wire-format-neutral `UPProtocol.Basics.Field` lists and
field 1 carries `.message 1 u.fields`.
-/
