/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.PqDir
public import LibsignalBinary.UntrustedSpecs.SignalSession.PqSessionDefs

/-!
# The `libsignal-cli` CLI's PQXDH model-level statements and deviations

**Checked by Lean.** Compatibility re-export of model-level steady-state refinement
(`PqCliSteadyRefinesSM`) and first-message roundtrip (`PqCliFirstMessageRoundtrip`, `keysAt`)
from `LibsignalBinary.UntrustedSpecs.SignalSession.PqSessionDefs`, together with the PQXDH-mode
deviation entries (see `Computational/docs/TRUSTED_BASE.md`; out-of-memory handling on the binary
is DEV-CLI15 in `CliBinaryPq.lean`).

**DEV-CLI3 (libsignal): accepted non-canonical prost encodings of pre-key messages excluded.**
`CliSpecPqxdh` covers `recv` of canonical typed pre-key messages `3 ‖ m.bytes`
(`PreKeyMessageFields.bytes`: fields in `PreKeySignalMessage::new` order, each once) AND (via
Clause 6, `PksmRejectedAt` in `PqDir.lean` / `PksmParse.lean`) every malformed or untyped tag-3
pre-key input that clean `libsignal` deterministically rejects (`pksmParse body = none`, or
`pksmParse body = some pm` with `pkToE? pm = none` and no matching session, e.g., version `< 4`
such as `0x33`/`0x22`, invalid protobuf wire syntax, or wrong-length `kyber_ciphertext` such as
trailing bytes). Only valid non-canonical prost decodings that clean `libsignal` accepts
(`pkToE? pm = some m` with reordered, unknown, or repeated fields, non-`0x44` v4 low nibble, or
trailing DJB key bytes, or `pkToE? pm = none` over a matching existing session) remain outside
`CliSpecPqxdh`. Effect: out of scope for accepted non-canonical pre-key encodings.

**DEV-PQ5 (libsignal): trust on first use.** The first call that meets the peer's identity key pins
it in `identities/<peer>`, and every later call checks the pinned key (`PqParty.trusts`,
`PqDir.lean`). Effect: out of scope against identity substitution at first contact.

**DEV-PQ8 (libsignal): the CLI's fixed environment.** The clock is `UNIX_EPOCH` (record timestamps
`0`), identities are trusted on first use (DEV-PQ5), pre-keys are looked up by id in directory
files, one-time pre-keys and one-time Kyber pre-keys are emptied on use, and a last-resort Kyber
pre-key's `.base-keys` refuses when above `fileCapBytes` or on a seen `(signed pre-key id, base key)`
(`markKyberUsed`, `removeOpk`). Effect: out of scope.

**DEV-PQ9 (libsignal): unacknowledged sessions never expire.** Because `now` is `UNIX_EPOCH` and
every reachable record has timestamp `0`, libsignal's `MAX_UNACKNOWLEDGED_SESSION_AGE` (30-day)
expiry check never fires. Effect: none.

**DEV-PQ10 (machine model): bounded inputs.** Pre-key `recv` requires inner messages below
`2^32 - 2048` bytes, and `PqxdhPartyInSpecDomain` bounds session records and directory files below
`2^31` bytes and non-`.base-keys` directory files at `fileCapBytes` (`2^21` bytes; DEV-CLI21).
Effect: restricts the adversary.

**DEV-PQ11 (libsignal): no sessions with one's own account.** The models fix `self_session = false`,
matching the distinct party UUIDs of `partyAddress`. Effect: restricts the adversary.
-/
