-- SPDX-License-Identifier: Apache-2.0
import UpSubscriptionCore.Totality
import UpSubscriptionCore.State
import UpSubscriptionCore.Relay

/-!
# `up-subscription-core`: release root of the refinement proofs

Imports every proof module: `Common` (abstractions, slot-array lemmas), `Expiry`, `Relay`
(wire-neutral relay descriptors and status code points), `Holders` (the holder table, proved
for every capacity `H`), `State` (attempts and the subscription state machine), `Equality`
(the extracted `PartialEq` and `Clone` instances) and `Totality` (every public operation returns `ok` on
every input). `verification/obligations.json` lists the A01 obligation per public operation;
`UpSubscriptionCore.Witness` applies each to concrete values.

The specification under `UPProtocol/` is `up-spec-lean4` at commit
`695061f85c74c347e10ea158906f6d5efc818c8a`, the pin of `up-verify-harness` v1.0.0. This commit predates
the split of the Protobuf rendering out of the neutral modules, so its `Subscription.fields`
holds bytes (`Basics.Proto`). The theorems about it compare field lists as a whole and take field
1 as `Proto.uri` of the relay's topic; no Rust code in the core produces those bytes.
-/
