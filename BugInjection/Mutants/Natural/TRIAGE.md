# Natural Mutants — Complete 46-Bug Triage

This document records the complete triage of all **46 spec-blind natural mutants** registered in [`bugs.toml`](bugs.toml) (with AGPL-3.0-only Rust diffs in [`third_party/libsignal/bug-injection/patches/natural/`](../../../third_party/libsignal/bug-injection/patches/natural/)). See [`README.md`](README.md) for the concise summary and quick index of the 12 proved in-scope mutants, [`../Synthetic/README.md`](../Synthetic/README.md) for the 17 white-box specification-audit probes, and [`../../Historical/README.md`](../../Historical/README.md) for the four historical `libsignal` bugs. Every patch in this corpus was constructed spec-blind against `libsignal-protocol` (`v0.108.2`, under `#![deny(unsafe_code)]` with zero `rustc` warnings) from 15 real security vulnerabilities fixed in `signalapp/libsignal` between 2024 and 2026, without consulting our Lean specifications or `libsignal-cli` wrapper. All 46 natural mutants—including all 34 outside the Symbolic disproof set—are registered here so denominator accounting is complete and every non-disproved mutant carries an auditable justification.


---

## Headline Triage Summary Across All 46 Natural Mutants

Evaluating all 46 natural mutants against `libsignal v0.105.4` (`cliElfBytes`), [`SignalSessionSecure`](../../../Symbolic/Specifications/Security/Binary.lean) ([`Symbolic/Theorems/Security.lean`](../../../Symbolic/Theorems/Security.lean)), and the `Computational` abstract word-RAM headlines `libsignal_cli_pq_binary_correct` / `libsignal_cli_pq_secure_standard_model` / `libsignal_cli_pq_secure_random_oracle_hkdf` ([`Computational/Theorems/Main.lean`](../../../Computational/Theorems/Main.lean)) partitions the corpus into three paper categories:

| Paper Category / Scope Justification | Count | % of All 46 | % of 25 CLI-Reachable | Mutant Numbers (`nsb-syn-XX`) |
|---|---:|---:|---:|---|
| **1. In-Scope `Symbolic` Disproofs (`¬ SignalSessionSecure`; all 12 also proved in `Computational` Tier 1a)** | **12** | **26.1%** | **48.0%** | `02, 03, 05, 08, 18, 19, 20, 22, 25, 31, 33, 39` *(including `05, 08` under tightened `DEV-CLI3` Clause 6 `PksmRejectedAt`)* |
| **2. Specification Revision Exposed (`spec_revision_needed`)** | **1** | **2.2%** | **4.0%** | `26` *(exposed hardcoded `device = 1`; `Symbolic` later parameterized `DeviceId ∈ 1..=127` in [`CliAddresses.lean`](../../../Symbolic/Specifications/Refinement/CliAddresses.lean) / [`Statement.lean`](../../../Symbolic/Specifications/Refinement/Statement.lean), while `Computational` still fixes `device = 1` in [`SmDir.lean`](../../../LibsignalBinary/Specifications/SignalSession/SmDir.lean))* |
| **3a. Out of `Symbolic` Scope — Caught & Proved by `Computational` (`CliPqxdhElfCorrect`, 9/9 Tier 1a proved)** | **9** | **19.6%** | **36.0%** | `01, 16, 17, 38` *(SPQR)*; `21, 37` *(`SIGABRT` totality)*; `06, 34, 35` *(preconditions)* |
| **3b. Out of `Symbolic` Scope — Single-Session Boundary (`DEV-C-PREV` / `BobCallAllowed`)** | **1** | **2.2%** | **4.0%** | `30` *(requires `previous_sessions ≠ []`)* |
| **3c. Out of `Symbolic` Scope — Timing Side-Channels (`DEV-SM18`)** | **2** | **4.3%** | **8.0%** | `23, 24` *(identical process exit/stdio; instruction timing only)* |
| **3d. Out of `Symbolic` Scope — Neutralized by `libsignal-cli` Wrapper (`No-Op`)** | **10** | **21.7%** | — | `09, 10, 29` *(`Stores::commit` rollback on `Err`)*; `04, 07, 14, 32, 40, 44, 46` *(CLI invariants)* |
| **3e. Out of `Symbolic` Scope — Uncalled Library APIs (`Dead` in `libsignal-cli`)** | **5** | **10.9%** | — | `11, 13, 15, 28, 36` |
| **3f. Out of `Symbolic` Scope — Post-`v0.105.4` `Tahini` Additions (`v0.106–v0.108`)** | **6** | **13.0%** | — | `12, 27, 41, 42, 43, 45` |
| **Subtotal: Out of `Symbolic` Scope (Rows 3a–3f)** | **33** | **71.7%** | **48.0%** | 33 mutants with explicit scope justifications |
| **Combined `Symbolic ∪ Computational` Caught (Rows 1 + 3a)** | **21** | **45.7%** | **84.0%** | **`21 / 23` (`91.3%`)** of non-side-channel `libsignal-cli`-reachable mutants (`12` both, `0` `Symbolic`-only, `9` `Computational`-only = `21` kernel-proved `Computational` Tier 1a `BinaryRefinementRefuted` disproofs) |
| **Total Natural Mutants** | **46** | **100.0%** | **100.0%** | `nsb-syn-01` .. `nsb-syn-46` |

Across the 25 mutants that execute with observable behavioral or timing effects in `libsignal-cli`, `Computational`'s Lemma 4 (`CliPqxdhElfCorrect`) now catches and kernel-proves all **21 / 23 (91.3%)** non-side-channel CLI-reachable mutants (`12` also kernel-proved in `Symbolic`, `0` `Symbolic`-only, and `9` `Computational`-only): `Computational` catches 9 mutants triaged outside the 12-mutant `Symbolic` campaign (`4` SPQR V1 byte-transition mutants assigned to `computational_only_spqr` prior to `realOpaqueSem` closing all 11 fields of `OpaqueSymbolSemantics`—including SPQR V1—in `SignalSessionSecure`, `2` `SIGABRT` totality panics, and `3` malformed-bundle / arbitrary-`PqParty` precondition mutants), and after tightening `DEV-CLI3` with Clause 6 (`PksmRejectedAt`, [`PksmParse.lean`](../../../LibsignalBinary/Specifications/SignalSession/PksmParse.lean)), `Computational` also catches the 2 outer-envelope mutants (`05` trailing Kyber ciphertext bytes and `08` downgraded `0x33` v3 `PreKeySignalMessage`s) that originally escaped canonical-only `DEV-CLI3` / `DEV-C18` and were initially caught uniquely by `Symbolic` (`Bug05/DisproofComputational.lean` and `Bug08/DisproofComputational.lean`). Only `nsb-syn-26` exposed an unintended shared specification restriction during initial triage: both `Symbolic` (legacy `CliSetup.lean`, `addrOf`/`peerOf`) and `Computational` ([`SmDir.lean`](../../../LibsignalBinary/Specifications/SignalSession/SmDir.lean), `partyAddress`) hardcoded `device = 1` for Alice and Bob, masking duplicate `sender.device_id()` serialization. `Symbolic` subsequently closed its side by parameterizing `KeygenSetup` / `ValidAddressPair` ([`CliAddresses.lean`](../../../Symbolic/Specifications/Refinement/CliAddresses.lean), [`Statement.lean`](../../../Symbolic/Specifications/Refinement/Statement.lean)) over arbitrary valid `DeviceId ∈ 1..=127` (no multi-device witness has been recorded yet), while `Computational` still hardcodes `device = 1` in [`SmDir.lean`](../../../LibsignalBinary/Specifications/SignalSession/SmDir.lean) and [`StatementPqKeygen.lean`](../../../Computational/Specifications/Game/StatementPqKeygen.lean).

---

## Artifact Layout

For the **12 in-scope `Symbolic` mutants** (`scope = "in_scope"` in [`bugs.toml`](bugs.toml)), each mutant lives in its own `Bug<dd>/` folder containing `README.md`, `witness.json`, `Witness.lean`, `NonVacuity.lean` (kernel-checked in default `lake build`), `DisproofSymbolic.lean` (proving `¬ DY.Libsignal.Composed.Security.SignalSessionSecure mutantCliElfBytes` from the machine-free specification refutation `(S)` under [`../../Proofs/Spec/`](../../Proofs/Spec/) and the ARM64 ELF execution proof `(I)` under [`../../Proofs/Binary/`](../../Proofs/Binary/) via [`../../Framework/CliShapePlaced.lean`](../../Framework/CliShapePlaced.lean)), and `DisproofComputational.lean` (proving Tier 1a `BinaryRefinementRefuted mutantCliElfBytes` = `¬ CliPqxdhBinaryCorrect mutantCliElfBytes` via [`../../Proofs/Computational/`](../../Proofs/Computational/)). The **9 Computational-only natural mutants** (`Bug01, Bug06, Bug16, Bug17, Bug21, Bug34, Bug35, Bug37, Bug38`) each have a folder containing `DisproofComputational.lean` (`BinaryRefinementRefuted`), for `21` total kernel-proved Computational natural disproofs. All 46 AGPL-3.0-only Rust diffs live under [`third_party/libsignal/bug-injection/patches/natural/`](../../../third_party/libsignal/bug-injection/patches/natural/). The `spec_revision_needed` (`1`) and `out_of_scope` (`33`) entries record their patches and machine-readable triage metadata directly in [`bugs.toml`](bugs.toml). For pipeline and replay details, see [`../../PIPELINE.md`](../../PIPELINE.md).

### In-Scope `Symbolic` Mutants File Index (`12 / 12` Symbolic + `12 / 12` Computational Proved)

| Folder | Mutant (`scope = "in_scope"`) | Patch (`v0.105.4`) | Witness & Non-Vacuity | Disproofs | Spec Half `(S)` |
|---|---|---|---|---|---|
| [`Bug02`](Bug02/README.md) | `natural-02-pqxdh-missing-discontinuity-prefix` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/02-pqxdh-missing-discontinuity-prefix/v0.105.4.diff) | [`witness.json`](Bug02/witness.json) · [`Witness.lean`](Bug02/Witness.lean) · [`NonVacuity.lean`](Bug02/NonVacuity.lean) | [`Symbolic`](Bug02/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug02/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/Natural02PqxdhMissingDiscontinuityPrefix/Top.lean) |
| [`Bug03`](Bug03/README.md) | `natural-03-pqxdh-canonicality-wrong-key` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/03-pqxdh-canonicality-wrong-key/v0.105.4.diff) | [`witness.json`](Bug03/witness.json) · [`Witness.lean`](Bug03/Witness.lean) · [`NonVacuity.lean`](Bug03/NonVacuity.lean) | [`Symbolic`](Bug03/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug03/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/Natural03PqxdhCanonicalityWrongKey/Top.lean) |
| [`Bug05`](Bug05/README.md) | `natural-05-kem-ciphertext-prefix-slice` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/05-kem-ciphertext-prefix-slice/v0.105.4.diff) | [`witness.json`](Bug05/witness.json) · [`Witness.lean`](Bug05/Witness.lean) · [`NonVacuity.lean`](Bug05/NonVacuity.lean) | [`Symbolic`](Bug05/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug05/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/Natural05KemCiphertextPrefixSlice/Top.lean) |
| [`Bug08`](Bug08/README.md) | `natural-08-prekey-version-lt-bound` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/08-prekey-version-lt-bound/v0.105.4.diff) | [`witness.json`](Bug08/witness.json) · [`Witness.lean`](Bug08/Witness.lean) · [`NonVacuity.lean`](Bug08/NonVacuity.lean) | [`Symbolic`](Bug08/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug08/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/Natural08PrekeyVersionLtBound/Top.lean) |
| [`Bug18`](Bug18/README.md) | `natural-18-chain-key-hmac-swapped-key-and-seed` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/18-chain-key-hmac-swapped-key-and-seed/v0.105.4.diff) | [`witness.json`](Bug18/witness.json) · [`Witness.lean`](Bug18/Witness.lean) · [`NonVacuity.lean`](Bug18/NonVacuity.lean) | [`Symbolic`](Bug18/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug18/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/Natural18ChainKeyHmacSwappedKeyAndSeed/Top.lean) |
| [`Bug19`](Bug19/README.md) | `natural-19-root-key-create-chain-omits-prior-root-salt` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/19-root-key-create-chain-omits-prior-root-salt/v0.105.4.diff) | [`witness.json`](Bug19/witness.json) · [`Witness.lean`](Bug19/Witness.lean) · [`NonVacuity.lean`](Bug19/NonVacuity.lean) | [`Symbolic`](Bug19/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug19/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/Natural19RootKeyCreateChainOmitsPriorRootSalt/Top.lean) |
| [`Bug20`](Bug20/README.md) | `natural-20-skipped-message-key-find-without-remove` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/20-skipped-message-key-find-without-remove/v0.105.4.diff) | [`witness.json`](Bug20/witness.json) · [`Witness.lean`](Bug20/Witness.lean) · [`NonVacuity.lean`](Bug20/NonVacuity.lean) | [`Symbolic`](Bug20/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug20/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/Natural20SkippedMessageKeyFindWithoutRemove/Top.lean) |
| [`Bug22`](Bug22/README.md) | `natural-22-consume-message-key-off-by-one-chain-update` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/22-consume-message-key-off-by-one-chain-update/v0.105.4.diff) | [`witness.json`](Bug22/witness.json) · [`Witness.lean`](Bug22/Witness.lean) · [`NonVacuity.lean`](Bug22/NonVacuity.lean) | [`Symbolic`](Bug22/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug22/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/Natural22ConsumeMessageKeyOffByOneChainUpdate/Top.lean) |
| [`Bug25`](Bug25/README.md) | `natural-25-signal-message-mac-omits-version-byte` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/25-signal-message-mac-omits-version-byte/v0.105.4.diff) | [`witness.json`](Bug25/witness.json) · [`Witness.lean`](Bug25/Witness.lean) · [`NonVacuity.lean`](Bug25/NonVacuity.lean) | [`Symbolic`](Bug25/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug25/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/Natural25SignalMessageMacOmitsVersionByte/Top.lean) |
| [`Bug31`](Bug31/README.md) | `natural-31-pqxdh-otpk-identity-key-dh` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/31-pqxdh-otpk-identity-key-dh/v0.105.4.diff) | [`witness.json`](Bug31/witness.json) · [`Witness.lean`](Bug31/Witness.lean) · [`NonVacuity.lean`](Bug31/NonVacuity.lean) | [`Symbolic`](Bug31/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug31/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/Natural31PqxdhOtpkIdentityKeyDh/Top.lean) |
| [`Bug33`](Bug33/README.md) | `natural-33-prekey-omitted-otpk-removal` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/33-prekey-omitted-otpk-removal/v0.105.4.diff) | [`witness.json`](Bug33/witness.json) · [`Witness.lean`](Bug33/Witness.lean) · [`NonVacuity.lean`](Bug33/NonVacuity.lean) | [`Symbolic`](Bug33/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug33/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/Natural33PrekeyOmittedOtpkRemoval/Top.lean) |
| [`Bug39`](Bug39/README.md) | `natural-39-signal-message-version-low-nibble-mask` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/39-signal-message-version-low-nibble-mask/v0.105.4.diff) | [`witness.json`](Bug39/witness.json) · [`Witness.lean`](Bug39/Witness.lean) · [`NonVacuity.lean`](Bug39/NonVacuity.lean) | [`Symbolic`](Bug39/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug39/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/Natural39SignalMessageVersionLowNibbleMask/Top.lean) |

### Session-Record Leak Selectors in `harness/src/main.rs`

To support automated witness recording for `KeyInRecord` session-file secret retention and post-compromise wire-header forgery (`natural-20`, `natural-22`, `natural-39`), [`third_party/libsignal/bug-injection/harness/src/main.rs`](../../../third_party/libsignal/bug-injection/harness/src/main.rs) exposes all stored-secret disjuncts of `KeyInRecord` ([`Symbolic/Specifications/Concrete/SessionRecord.lean`](../../../Symbolic/Specifications/Concrete/SessionRecord.lean)) in `{"entry": "leak", "who": <0|1>, "secret": ...}` steps:

- `"opk"`: Bob's unconsumed `one-time-pre-keys/<opk_id>` private key (`KeyInDir`).
- `{"recv_chain_priv": idx}`: `current.receiver_chains[idx].sender_ratchet_key_private`.
- `"spqr"` (or `{"spqr": true}`): `current.pq_ratchet_state` (`SessionStructure` field 15).
- `"chain_key"` / `"sender_chain_key"` / `{"chain_key": "sender"}`: `current.sender_chain.chain_key.key` (`SessionStructure` field 6 → field 3 → field 2).
- `{"chain_key": idx}` / `{"recv_chain_key": idx}`: `current.receiver_chains[idx].chain_key.key` (`SessionStructure` field 7 → field 3 → field 2).
- `"message_keys"` / `{"message_keys": pos}` / `{"message_keys": {"chain": chain_idx, "pos": pos}}` / `{"message_keys": {"chain": chain_idx, "counter": counter}}`: cached skipped message-key `seed` (`Chain.MessageKey` field 5) inside `current.receiver_chains[chain_idx].message_keys` (`Chain` repeated field 4), handling proto3 omission of `index = 0` (field 1).
- `"root_key"` and `"sender_chain_priv"`: `current.root_key` (field 4) and `current.sender_chain.sender_ratchet_key_private` (field 6 → field 2).

---

## Complete 46-Mutant Triage Index

> **Note on Computational verdicts vs. checked-in Lean disproofs:** In the table below,
> `Caught (Correct ∧ Secure)` for `nsb-syn-19`, `nsb-syn-20`, `nsb-syn-22`, and `nsb-syn-25`
> records the analytical verdict (breaking both Lemma 4 functional refinement and game security),
> while the checked-in `Bug<dd>/DisproofComputational.lean` proofs for all **21** caught natural
> mutants currently formalize Tier 1a `BinaryRefinementRefuted` (`¬ CliPqxdhBinaryCorrect`).

| Mutant ID | Upstream Patch | Module(s) | `v0.105.4` Port | `Symbolic` (`SignalSessionSecure`) | `Computational` (`libsignal_cli_pq_binary_correct` / `libsignal_cli_pq_secure_standard_model` / `libsignal_cli_pq_secure_random_oracle_hkdf`) | Disposition |
|---|---|---|---|---|---|---|
| `nsb-syn-01` | `01-pqxdh-pqr-chain-key-alias.patch` | `pqxdh.rs` | `Exact` | Triaged to Computational (SPQR; `realOpaqueSem` now pins `S.init`) | Caught (CliPqxdhElfCorrect) | Caught by Computational (SPQR) |
| `nsb-syn-02` | `02-pqxdh-missing-discontinuity-prefix.patch` | `pqxdh.rs` | `Exact` | Caught (¬ SignalSessionSecure) | Caught (CliPqxdhElfCorrect) | In-Scope Symbolic Disproof |
| `nsb-syn-03` | `03-pqxdh-canonicality-wrong-key.patch` | `pqxdh.rs` | `Exact` | Caught (¬ SignalSessionSecure) | Caught (CliPqxdhElfCorrect) | In-Scope Symbolic Disproof |
| `nsb-syn-04` | `04-kem-decapsulate-ciphertext-keytype-dispatch.patch` | `kem.rs` | `Exact` | No-Op in cliElfBytes | No-Op in cliElfBytes | Neutralized by CLI Wrapper |
| `nsb-syn-05` | `05-kem-ciphertext-prefix-slice.patch` | `kem.rs` | `Exact` | Caught (¬ SignalSessionSecure) | Caught (CliPqxdhElfCorrect, DEV-CLI3 Clause 6) | In-Scope Symbolic Disproof |
| `nsb-syn-06` | `06-bundle-missing-kyber-sig-check.patch` | `session.rs` | `Exact` | Escapes Symbolic (DEV-PQS-BUNDLE) | Caught (CliPqxdhElfCorrect) | Caught by Computational (Precondition) |
| `nsb-syn-07` | `07-bundle-trust-direction-receiving.patch` | `session.rs` | `Exact` | No-Op in cliElfBytes | No-Op in cliElfBytes | Neutralized by CLI Wrapper |
| `nsb-syn-08` | `08-prekey-version-lt-bound.patch` | `session.rs` | `Port 1-to-1` | Caught (¬ SignalSessionSecure) | Caught (CliPqxdhElfCorrect, DEV-CLI3 Clause 6) | In-Scope Symbolic Disproof |
| `nsb-syn-09` | `09-prekey-eager-otpk-removal.patch` | `session_management.rs` | `Port 1-to-1` | No-Op in cliElfBytes (Rolled Back) | No-Op in cliElfBytes (Rolled Back) | Neutralized by CLI Wrapper |
| `nsb-syn-10` | `10-prekey-deferred-replay-gate.patch` | `session_management.rs` | `Port 1-to-1` | No-Op in cliElfBytes (Rolled Back) | No-Op in cliElfBytes (Rolled Back) | Neutralized by CLI Wrapper |
| `nsb-syn-11` | `11-kyber-store-idempotent-mark-used.patch` | `storage/inmem.rs` | `Exact` | Dead Code in cliElfBytes | Dead Code in cliElfBytes | Uncalled API in libsignal-cli |
| `nsb-syn-12` | `12-archived-prekey-overwrites-identity.patch` | `session_management.rs` | `Post-v0.105.4` | N/A (Post-v0.105.4) | N/A (Post-v0.105.4) | Post-v0.105.4 (Tahini) |
| `nsb-syn-13` | `13-alternate-identity-swapped-signer.patch` | `identity_key.rs` | `Exact` | Dead Code in cliElfBytes | Dead Code in cliElfBytes | Uncalled API in libsignal-cli |
| `nsb-syn-14` | `14-same-account-none-service-id-eq.patch` | `identity_key.rs` | `Exact` | No-Op in cliElfBytes | No-Op in cliElfBytes | Neutralized by CLI Wrapper |
| `nsb-syn-15` | `15-scannable-fingerprint-disjunctive-compare.patch` | `fingerprint.rs` | `Exact` | Dead Code in cliElfBytes | Dead Code in cliElfBytes | Uncalled API in libsignal-cli |
| `nsb-syn-16` | `16-spqr-message-key-salt-omitted.patch` | `ratchet/keys.rs` | `Exact` | Triaged to Computational (SPQR; `realOpaqueSem` now pins `S.sendKey`/`S.recvKey`) | Caught (CliPqxdhElfCorrect) | Caught by Computational (SPQR) |
| `nsb-syn-17` | `17-spqr-initial-min-version-v0-downgrade.patch` | `ratchet.rs` | `Exact` | Triaged to Computational (SPQR; `PqFromHonest` on `recv`, `realOpaqueSem` now pins `S.init`) | Caught (CliPqxdhElfCorrect) | Caught by Computational (SPQR) |
| `nsb-syn-18` | `18-chain-key-hmac-swapped-key-and-seed.patch` | `ratchet/keys.rs` | `Exact` | Caught (¬ SignalSessionSecure) | Caught (CliPqxdhElfCorrect) | In-Scope Symbolic Disproof |
| `nsb-syn-19` | `19-root-key-create-chain-omits-prior-root-salt.patch` | `ratchet/keys.rs` | `Exact` | Caught (¬ SignalSessionSecure) | Caught (Correct ∧ Secure) | In-Scope Symbolic Disproof |
| `nsb-syn-20` | `20-skipped-message-key-find-without-remove.patch` | `double_ratchet.rs` | `Exact` | Caught (¬ SignalSessionSecure) | Caught (Correct ∧ Secure) | In-Scope Symbolic Disproof |
| `nsb-syn-21` | `21-receiver-chain-eviction-pop-newest.patch` | `double_ratchet.rs` | `Exact` | Escapes Symbolic (SIGABRT = No-Op) | Caught (CliPqxdhElfCorrect) | Caught by Computational (Totality) |
| `nsb-syn-22` | `22-consume-message-key-off-by-one-chain-update.patch` | `double_ratchet.rs` | `Exact` | Caught (¬ SignalSessionSecure) | Caught (Correct ∧ Secure) | In-Scope Symbolic Disproof |
| `nsb-syn-23` | `23-triple-ratchet-cbc-decrypt-before-mac.patch` | `triple_ratchet.rs` | `Exact` | Escapes (DEV-SM18 Timing) | Escapes (DEV-SM18 Timing) | Timing Side-Channel (DEV-SM18) |
| `nsb-syn-24` | `24-signal-message-mac-non-constant-time-eq.patch` | `protocol.rs` | `Exact` | Escapes (DEV-SM18 Timing) | Escapes (DEV-SM18 Timing) | Timing Side-Channel (DEV-SM18) |
| `nsb-syn-25` | `25-signal-message-mac-omits-version-byte.patch` | `protocol.rs` | `Exact` | Caught (¬ SignalSessionSecure) | Caught (Correct ∧ Secure) | In-Scope Symbolic Disproof |
| `nsb-syn-26` | `26-serialize-addresses-duplicate-sender-device-id.patch` | `protocol.rs` | `Exact` | Spec Revision Exposed (#26) | Spec Revision Exposed (#26) | Spec Revision Exposed (device = 1) |
| `nsb-syn-27` | `27-tahini-acked-local-session-prekey-rewrap.patch` | `tahini.rs` | `Post-v0.105.4` | N/A (Post-v0.105.4) | N/A (Post-v0.105.4) | Post-v0.105.4 (Tahini) |
| `nsb-syn-28` | `28-session-usability-bitflags-equality.patch` | `state/session.rs` | `Port 1-to-1` | Dead Code in cliElfBytes | Dead Code in cliElfBytes | Uncalled API in libsignal-cli |
| `nsb-syn-29` | `29-message-encrypt-commit-before-trust-check.patch` | `session_management.rs` | `Port 1-to-1` | No-Op in cliElfBytes (Rolled Back) | No-Op in cliElfBytes (Rolled Back) | Neutralized by CLI Wrapper |
| `nsb-syn-30` | `30-trial-decrypt-mutates-active-session-in-place.patch` | `session_management.rs`, `state/session.rs` | `Port 1-to-1` | Out of Scope (BobCallAllowed / bobOff) | Out of Scope (DEV-C-PREV / DEV-CLI11) | Single-Session Boundary (DEV-C-PREV) |
| `nsb-syn-31` | `31-pqxdh-otpk-identity-key-dh.patch` | `pqxdh.rs` | `Exact` | Caught (¬ SignalSessionSecure) | Caught (CliPqxdhElfCorrect) | In-Scope Symbolic Disproof |
| `nsb-syn-32` | `32-bundle-initiate-store-session-before-save-identity.patch` | `session.rs` | `Port 1-to-1` | No-Op in cliElfBytes | No-Op in cliElfBytes | Neutralized by CLI Wrapper |
| `nsb-syn-33` | `33-prekey-omitted-otpk-removal.patch` | `session.rs`, `session_management.rs` | `Port 1-to-1` | Caught (¬ SignalSessionSecure) | Caught (CliPqxdhElfCorrect) | In-Scope Symbolic Disproof |
| `nsb-syn-34` | `34-initiator-session-ratchet-key-as-base-key.patch` | `ratchet.rs` | `Exact` | Escapes Symbolic (DEV-CLI13) | Caught (CliPqxdhElfCorrect) | Caught by Computational (Precondition) |
| `nsb-syn-35` | `35-prekey-existing-session-skips-trust-check.patch` | `session_management.rs` | `Port 1-to-1` | Escapes Symbolic (Monotonic TOFU initDirs) | Caught (CliPqxdhElfCorrect) | Caught by Computational (Precondition) |
| `nsb-syn-36` | `36-alternate-identity-missing-domain-prefix.patch` | `identity_key.rs` | `Exact` | Dead Code in cliElfBytes | Dead Code in cliElfBytes | Uncalled API in libsignal-cli |
| `nsb-syn-37` | `37-consume-message-key-unsigned-jump-underflow.patch` | `double_ratchet.rs` | `Exact` | Escapes Symbolic (SIGABRT = No-Op) | Caught (CliPqxdhElfCorrect) | Caught by Computational (Totality) |
| `nsb-syn-38` | `38-triple-ratchet-decrypt-drops-spqr-state.patch` | `triple_ratchet.rs` | `Exact` | Triaged to Computational (SPQR; `realOpaqueSem` now pins `S.recvState`) | Caught (CliPqxdhElfCorrect) | Caught by Computational (SPQR) |
| `nsb-syn-39` | `39-signal-message-version-low-nibble-mask.patch` | `protocol.rs` | `Exact` | Caught (¬ SignalSessionSecure) | Caught (CliPqxdhElfCorrect) | In-Scope Symbolic Disproof |
| `nsb-syn-40` | `40-verify-mac-addresses-non-service-id-fail-open.patch` | `protocol.rs` | `Exact` | No-Op in cliElfBytes | No-Op in cliElfBytes | Neutralized by CLI Wrapper |
| `nsb-syn-41` | `41-prekey-losing-initiation-omits-inactive-receive.patch` | `session_management.rs` | `Post-v0.105.4` | N/A (Post-v0.105.4) | N/A (Post-v0.105.4) | Post-v0.105.4 (Tahini) |
| `nsb-syn-42` | `42-tahini-placement-same-identity-conjunction.patch` | `tahini.rs` | `Post-v0.105.4` | N/A (Post-v0.105.4) | N/A (Post-v0.105.4) | Post-v0.105.4 (Tahini) |
| `nsb-syn-43` | `43-is-known-by-peer-legacy-origin-check.patch` | `state/session.rs` | `Post-v0.105.4` | N/A (Post-v0.105.4) | N/A (Post-v0.105.4) | Post-v0.105.4 (Tahini) |
| `nsb-syn-44` | `44-pending-prekey-timestamp-millis-vs-secs.patch` | `state/session.rs` | `Exact` | No-Op in cliElfBytes (DEV-PQ9) | No-Op in cliElfBytes (DEV-PQ9) | Neutralized by CLI Wrapper |
| `nsb-syn-45` | `45-archived-decrypt-on-receive-inactive-index-shift.patch` | `session_management.rs` | `Post-v0.105.4` | N/A (Post-v0.105.4) | N/A (Post-v0.105.4) | Post-v0.105.4 (Tahini) |
| `nsb-syn-46` | `46-trial-decrypt-swallows-duplicated-message-error.patch` | `session_management.rs` | `Port 1-to-1` | No-Op in cliElfBytes | No-Op in cliElfBytes | Neutralized by CLI Wrapper |

---

## Part 1: In-Scope `Symbolic` Mutants (`12 / 46 = 26.1%`)

### `#02` · `nsb-syn-02` — Omitted 0xFF Domain-Separation Prefix in PQXDH Secret Concatenation

**Upstream patch:** `02-pqxdh-missing-discontinuity-prefix.patch` (`pqxdh.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Caught (¬ SignalSessionSecure)** · `Computational`: **Caught (CliPqxdhElfCorrect)**

The X3DH and PQXDH specifications prepend 32 `0xFF` discontinuity bytes before concatenating Curve25519 Diffie-Hellman outputs so HKDF inputs can never collide with `0xFE`-prefixed XEdDSA signature transcripts computed under the same `IdentityKey`. Omitting this 32-byte prefix symmetrically in `pqxdh_initiate` and `pqxdh_accept` preserves full handshake interoperability across peers while removing cross-protocol domain separation between identity signatures and handshake key derivation.

**Verification & scope notes:** Caught by both Symbolic and Computational on a minimal two-call CLI trace ([alice init, alice send]). Unlike SPQR, KdfExtract (HKDF-SHA256) and DiffieHellman (X25519) are transparent in Symbolic/Specifications/Refinement/Concretization.lean and pinned to SHA-256 by HooksMatchPlaced / RealPrimsMatch. Omitting the 32-byte 0xFF discontinuity prefix in pqxdh_initiate changes the HKDF input buffer, so Alice's Call 1 PreKeySignalMessage carries a ciphertext body and 8-byte MAC tag that no symbolic aliceStart step can explain (¬ Explains, via the same refutation structure proved for synthetic-pqxdh-kem-ss-omitted). Computational's `libsignal_cli_pq_binary_correct` (`CliPqxdhElfCorrect`) rejects the divergent session and wire bytes on `init`/`send`; in the L4-decoupled `cliPqExpWithKeygen` security game, however, the mutant remains secure because XEdDSA uses SHA-512 while PQXDH uses HKDF-SHA256, `KeyInd` exposes no chosen-message XEdDSA signing oracle, and the byte-31 MSBs are disjoint at 160 bytes. Folder [`Bug02/`](Bug02/README.md): witness in [`Bug02/Witness.lean`](Bug02/Witness.lean), non-vacuity check in [`Bug02/NonVacuity.lean`](Bug02/NonVacuity.lean), spec half `(S)` in [`Proofs/Spec/Natural02PqxdhMissingDiscontinuityPrefix/Top.lean`](../../Proofs/Spec/Natural02PqxdhMissingDiscontinuityPrefix/Top.lean), and proved disproof in [`Bug02/DisproofSymbolic.lean`](Bug02/DisproofSymbolic.lean).

### `#03` · `nsb-syn-03` — PQXDH Responder Validates Identity Key Canonicality Instead of Ephemeral Base Key

**Upstream patch:** `03-pqxdh-canonicality-wrong-key.patch` (`pqxdh.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Caught (¬ SignalSessionSecure)** · `Computational`: **Caught (CliPqxdhElfCorrect)**

On reception of a `PreKeySignalMessage`, `pqxdh_accept` must verify that `their_ephemeral_key` (`base_key`) is a canonical, torsion-free Curve25519 point because its serialized bytes serve as the session identifier and replay-cache key while X25519 scalar multiplication clears cofactor and high-bit differences. Checking `their_identity_key.public_key().is_canonical()` instead leaves `their_ephemeral_key` unvalidated, enabling equivalent Curve25519 encodings of an existing `base_key` to derive identical session secrets under distinct session identifiers.

**Verification & scope notes:** Caught by both Symbolic and Computational. Checking parameters.their_identity_key.public_key().is_canonical() instead of their_ephemeral_key leaves Alice's incoming Curve25519 base_key unvalidated in pqxdh_accept, re-opening the exact non-canonical high-bit and 8-torsion base_key malleation attack witnessed by cheval26-small-subgroup-high-bit-cli: an attacker flips bit 255 on base_key in Alice's PreKeySignalMessage, X25519 clears the high bit so the inner MAC still verifies, and mutant Bob exits 0 while symbolic bobStart enforces canonical X25519PubCanonical base keys. Computational's CliPqxdhElfCorrect likewise refutes the mutant because pqRecvPrekeyModel enforces canonical Curve25519 encoding on m.baseKey and demands exit 1. Folder [`Bug03/`](Bug03/README.md): witness in [`Bug03/Witness.lean`](Bug03/Witness.lean), non-vacuity check in [`Bug03/NonVacuity.lean`](Bug03/NonVacuity.lean), spec half `(S)` in [`Proofs/Spec/Natural03PqxdhCanonicalityWrongKey/Top.lean`](../../Proofs/Spec/Natural03PqxdhCanonicalityWrongKey/Top.lean), and proved disproof in [`Bug03/DisproofSymbolic.lean`](Bug03/DisproofSymbolic.lean).

### `#05` · `nsb-syn-05` — KEM Ciphertext Deserialization Accepts Trailing Bytes Beyond Fixed Ciphertext Length

**Upstream patch:** `05-kem-ciphertext-prefix-slice.patch` (`kem.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Caught (¬ SignalSessionSecure)** · `Computational`: **Caught (CliPqxdhElfCorrect, DEV-CLI3 Clause 6)**

In `PreKeySignalMessage`, the outer `kyber_ciphertext` field is not directly covered by the inner `SignalMessage` MAC; instead, KEM implicit rejection binds the exact fixed-length ciphertext bytes to the derived handshake secret. Checking only `value.len() < ct_len + 1` and slicing `&value[1..=ct_len]` ignores arbitrary trailing bytes appended to `kyber_ciphertext`, permitting wire-level envelope malleation that still decapsulates to the identical shared secret and passes inner MAC verification.

**Verification & scope notes:** Caught by both Symbolic and Computational. Symbolic's ValidCall and parsePreKeyWire (WireFormat.lean:284–309) admit arbitrary prost-decoded PreKeySignalMessage envelopes, including a 1,570-byte kyber_ciphertext formed by appending a trailing byte (0x08 || ct_1568 || 0x42) onto Alice's honest handshake packet. Mutant Bob slices &value[1..=ct_len], decapsulates ct_1568 to the real shared secret, verifies the inner MAC, and exits 0; in Symbolic, HooksMatchInterpretation pins kyberDecapsSymbol only on canonical 1,568-byte ciphertexts, so bobStart rejects and SignalSessionSecure fails. In Computational, `#05` initially escaped when `DEV-CLI3` / `DEV-C18` admitted only canonical v4 `PreKeyMessageFields` (`kyber_ciphertext.len = 1569`), after which `DEV-CLI3` was tightened with Clause 6 (`PksmRejectedAt`, [`PksmParse.lean`](../../../LibsignalBinary/Specifications/SignalSession/PksmParse.lean)) requiring `exit 1` on deterministically rejected malformed tag-3 frames—including bad-length `kyber_ciphertext` with trailing bytes. Folder [`Bug05/`](Bug05/README.md): witness in [`Bug05/Witness.lean`](Bug05/Witness.lean), non-vacuity check in [`Bug05/NonVacuity.lean`](Bug05/NonVacuity.lean), spec half `(S)` in [`Proofs/Spec/Natural05KemCiphertextPrefixSlice/Top.lean`](../../Proofs/Spec/Natural05KemCiphertextPrefixSlice/Top.lean), symbolic disproof in [`Bug05/DisproofSymbolic.lean`](Bug05/DisproofSymbolic.lean), and Tier 1a computational disproof in [`Bug05/DisproofComputational.lean`](Bug05/DisproofComputational.lean).

### `#08` · `nsb-syn-08` — Off-by-One Pre-Kyber Version Check Accepts Version-3 PreKeySignalMessage Envelopes

**Upstream patch:** `08-prekey-version-lt-bound.patch` (`session.rs`; `1-to-1 backport to v0.105.4`)  
**Verdicts:** `Symbolic`: **Caught (¬ SignalSessionSecure)** · `Computational`: **Caught (CliPqxdhElfCorrect, DEV-CLI3 Clause 6)**

`PreKeySignalMessage::try_from` still parses version-3 (`CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION`) wire envelopes for structural error classification, relying on `build_prekey_session_inner` to reject `message_version() == CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION` before session setup. Using `<` instead of `==` duplicates the lower-bound check already performed in `PreKeySignalMessage::try_from` and leaves version-3 outer `PreKeySignalMessage` headers accepted whenever Kyber fields are present, enabling unauthenticated outer version-byte malleation.

**Verification & scope notes:** Ports 1-to-1 to process_prekey_impl in v0.105.4 (rust/protocol/src/session.rs:124). Because PreKeySignalMessage::try_from already rejects message_version() < 3 at wire-parse time, replacing message.message_version() == CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION with < is semantically identical to deleting the v3 rejection gate altogether (synthetic-prekey-start-v3-accept). When an active attacker downgrades the outer version byte of Alice's PreKeySignalMessage from 0x44 to 0x33, mutant Bob accepts and exits 0, violating Symbolic's p.version = 4 requirement in BytesMatchEntry and NextEventCollides (already kernel-proved for synthetic-prekey-start-v3-accept). In Computational, like `#05`, `#08` initially escaped canonical-only `DEV-CLI3` / `DEV-C18`, and is now caught under tightened `DEV-CLI3` Clause 6 (`PksmRejectedAt`, [`PksmParse.lean`](../../../LibsignalBinary/Specifications/SignalSession/PksmParse.lean)), which requires `exit 1` on downgraded version `< 4` outer `PreKeySignalMessage` frames such as `0x33`. Folder [`Bug08/`](Bug08/README.md): witness in [`Bug08/Witness.lean`](Bug08/Witness.lean), non-vacuity check in [`Bug08/NonVacuity.lean`](Bug08/NonVacuity.lean), spec half `(S)` in [`Proofs/Spec/Natural08PrekeyVersionLtBound/Top.lean`](../../Proofs/Spec/Natural08PrekeyVersionLtBound/Top.lean), symbolic disproof in [`Bug08/DisproofSymbolic.lean`](Bug08/DisproofSymbolic.lean), and Tier 1a computational disproof in [`Bug08/DisproofComputational.lean`](Bug08/DisproofComputational.lean).

### `#18` · `nsb-syn-18` — Swapped HMAC-SHA256 Key and Seed Slices in ChainKey Symmetric Ratchet Derivation

**Upstream patch:** `18-chain-key-hmac-swapped-key-and-seed.patch` (`ratchet/keys.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Caught (¬ SignalSessionSecure)** · `Computational`: **Caught (CliPqxdhElfCorrect)**

Each symmetric Double Ratchet step derives message seeds and next chain keys via `ChainKey::calculate_base_material`, which must evaluate `HMAC-SHA256(key = chain_key, input = [0x01])` and `HMAC-SHA256(key = chain_key, input = [0x02])` so the secret 256-bit chain key keys the pseudorandom function. Calling `crypto::hmac_sha256(&seed, &self.key)` swaps the two slices, keying HMAC-SHA256 with a known 1-byte constant (`0x01` or `0x02`) and hashing the secret chain key as the message input instead of evaluating a secret-keyed PRF.

**Verification & scope notes:** Caught immediately on Call 1 ([alice init, alice send]) by both Symbolic and Computational. Because ChainKey::calculate_base_material swaps the HMAC-SHA256 key and message arguments—keying HMAC with the public 1-byte constant [0x01] or [0x02] over self.key—Alice's first send derives HMAC([0x01], ck_0) instead of HMAC(ck_0, [0x01]). Transparent KdfExtract in Symbolic (Concretization.lean) pins HMAC-SHA256 byte-for-byte via HooksMatchPlaced, so no symbolic aliceStart step explains Alice's Call 1 ciphertext or MAC. In Computational, the mutant violates `CliPqxdhElfCorrect` (`libsignal_cli_pq_binary_correct`) on Call 1, while remaining secure in the L4-decoupled `cliPqExpWithKeygen` game: because `ChainKey` only ever evaluates the fixed 1-byte constants `[0x01]` and `[0x02]`, the swapped HMAC remains a 256→512-bit PRG under Signal's HMAC-SHA256 dual-PRF assumption (already assumed for `lSaltPRF32`). Folder [`Bug18/`](Bug18/README.md): witness in [`Bug18/Witness.lean`](Bug18/Witness.lean), non-vacuity check in [`Bug18/NonVacuity.lean`](Bug18/NonVacuity.lean), spec half `(S)` in [`Proofs/Spec/Natural18ChainKeyHmacSwappedKeyAndSeed/Top.lean`](../../Proofs/Spec/Natural18ChainKeyHmacSwappedKeyAndSeed/Top.lean), and proved disproof in [`Bug18/DisproofSymbolic.lean`](Bug18/DisproofSymbolic.lean).

### `#19` · `nsb-syn-19` — RootKey::create_chain Omits Current RootKey Salt From HKDF Ratchet Step

**Upstream patch:** `19-root-key-create-chain-omits-prior-root-salt.patch` (`ratchet/keys.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Caught (¬ SignalSessionSecure)** · `Computational`: **Caught (Correct ∧ Secure)**

`RootKey::create_chain` implements the Double Ratchet `KDF_RK` step by passing `Some(&self.key)` as the HKDF-SHA256 salt over each new X25519 shared secret, cryptographically chaining the PQXDH handshake root key and every prior Diffie-Hellman epoch into all subsequent chains. Passing `None` as the HKDF salt derives each new `RootKey` and `ChainKey` exclusively from the single latest ephemeral X25519 agreement. On Alice's initial sending chain, this discards the entire PQXDH root key—including identity-key DH agreements, one-time pre-key DH, and the Kyber1024 KEM secret—while breaking cross-epoch key chaining throughout the session.

**Verification & scope notes:** Caught immediately on Call 1 ([alice init, alice send]) by both Symbolic and Computational. Already during session initialization, initialize_initiator_session calls root_key.create_chain(...) to derive Alice's initial sending root and chain keys from her ephemeral ratchet DH agreement. Passing None instead of Some(&self.key) as the HKDF-SHA256 salt discards the PQXDH handshake root key, causing Alice's Call 1 PreKeySignalMessage to encrypt and MAC under keys derived from an all-zero HKDF salt—refuted by Symbolic's transparent HKDF pinning (¬ Explains). Analytically, Computational refutes both `CliPqxdhElfCorrect` (wrong session state on `init` and wrong wire bytes on `send`) and game security (`libsignal_cli_pq_secure_standard_model` / `libsignal_cli_pq_secure_random_oracle_hkdf`, destroying historical root-key accumulation across DH ratchets); the checked-in computational proof [`Bug19/DisproofComputational.lean`](Bug19/DisproofComputational.lean) formalizes Tier 1a `BinaryRefinementRefuted` (`¬ CliPqxdhBinaryCorrect`). Folder [`Bug19/`](Bug19/README.md): witness in [`Bug19/Witness.lean`](Bug19/Witness.lean), non-vacuity check in [`Bug19/NonVacuity.lean`](Bug19/NonVacuity.lean), spec half `(S)` in [`Proofs/Spec/Natural19RootKeyCreateChainOmitsPriorRootSalt/Top.lean`](../../Proofs/Spec/Natural19RootKeyCreateChainOmitsPriorRootSalt/Top.lean), symbolic disproof in [`Bug19/DisproofSymbolic.lean`](Bug19/DisproofSymbolic.lean), and Tier 1a computational disproof in [`Bug19/DisproofComputational.lean`](Bug19/DisproofComputational.lean).

### `#20` · `nsb-syn-20` — Out-of-Order Skipped Message Key Lookup Clones Key Entry Without Removing It

**Upstream patch:** `20-skipped-message-key-find-without-remove.patch` (`double_ratchet.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Caught (¬ SignalSessionSecure)** · `Computational`: **Caught (Correct ∧ Secure)**

When an incoming `SignalMessage` arrives ahead of `chain_key.index()`, `RatchetState` caches intermediate `MessageKey` seeds in `receiver_chains[i].message_keys`, and `take_skipped_key` must atomically remove the matching entry once the delayed message arrives. Looking up the protobuf entry with `.iter().find(...).cloned()` instead of `Vec::remove` leaves the skipped message key seed stored in `SessionStructure` on disk. Any out-of-order `SignalMessage` can then be replayed indefinitely without triggering `DuplicatedMessage`, and its decryption seed remains recoverable upon later device compromise.

**Verification & scope notes:** A particularly instructive natural mutant: unlike synthetic-skipped-key-replay (which had to patch both double_ratchet.rs and triple_ratchet.rs to replay a wire ciphertext), #20 mutates only RatchetState::take_skipped_key to clone key_pb without removing it. Even though SPQR V1 still consumes its own per-message key in pqr_state and blocks naive wire replay of m0, the consumed Double Ratchet seed (0, seed_0) remains persisted in receiver_chains[0].message_keys inside bob/sessions/<alice>! Symbolic's KeyInRecord (SessionRecord.lean:93–100) already exposes stored messageKeys upon disk leak, and exposeSkipped requires !receiverKeyUsedB—refuting SignalSessionSecure once the untrusted harness records a message_keys leak. Analytically, Computational refutes both `CliPqxdhElfCorrect` (persisted session protobuf retains the consumed `message_keys` entry) and game security (`libsignal_cli_pq_secure_standard_model` / `libsignal_cli_pq_secure_random_oracle_hkdf`: post-decrypt `corr-B` state compromise recovers `seed_0`, breaking forward secrecy); the checked-in computational proof [`Bug20/DisproofComputational.lean`](Bug20/DisproofComputational.lean) formalizes Tier 1a `BinaryRefinementRefuted` (`¬ CliPqxdhBinaryCorrect`). Folder [`Bug20/`](Bug20/README.md): witness in [`Bug20/Witness.lean`](Bug20/Witness.lean), non-vacuity check in [`Bug20/NonVacuity.lean`](Bug20/NonVacuity.lean), spec half `(S)` in [`Proofs/Spec/Natural20SkippedMessageKeyFindWithoutRemove/Top.lean`](../../Proofs/Spec/Natural20SkippedMessageKeyFindWithoutRemove/Top.lean), symbolic disproof in [`Bug20/DisproofSymbolic.lean`](Bug20/DisproofSymbolic.lean), and Tier 1a computational disproof in [`Bug20/DisproofComputational.lean`](Bug20/DisproofComputational.lean).

### `#22` · `nsb-syn-22` — Off-by-One Receiver Chain Update Persists Consumed ChainKey Without Stepping Past Current Counter

**Upstream patch:** `22-consume-message-key-off-by-one-chain-update.patch` (`double_ratchet.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Caught (¬ SignalSessionSecure)** · `Computational`: **Caught (Correct ∧ Secure)**

In `RatchetState::consume_message_key`, after advancing `chain_key` up to `counter` and caching any skipped keys, the stored receiver chain must be updated to `chain_key.next_chain_key()` (`counter + 1`) so the key used for `counter` can never be re-derived. Persisting `chain_key.clone()` at index `counter` keeps normal in-order and out-of-order conversations working seamlessly: when message `N + 1` later arrives, the `while chain_key.index() < counter` catch-up loop treats already-delivered message `N` as skipped and writes its key seed into `message_keys` on disk, destroying within-chain forward secrecy and allowing message replay.

**Verification & scope notes:** Caught by both Symbolic and Computational. Saving chain_key.clone() instead of chain_key.next_chain_key() at the end of RatchetState::consume_message_key leaves the already-consumed symmetric chain key ck_0 (at index 0) persisted in receiver_chains[0].chain_key inside bob/sessions/<alice> after Bob decrypts Alice's first message (and caches the already-used seed_0 into message_keys when message 1 arrives). In Symbolic, leaking Bob's session file via KeyInRecord exposes ck_0, which derives the already-decrypted message 0 key whereas symbolic bobStart already ratcheted stored receiver chain state to ck_1—violating SignalSessionSecure. Analytically, Computational refutes both `CliPqxdhElfCorrect` (persisted `chain_key` index and bytes disagree with `pqRecvPrekeyModel` after Call 2) and game security (`libsignal_cli_pq_secure_standard_model` / `libsignal_cli_pq_secure_random_oracle_hkdf`: `corr-B` forward-secrecy violation); the checked-in computational proof [`Bug22/DisproofComputational.lean`](Bug22/DisproofComputational.lean) formalizes Tier 1a `BinaryRefinementRefuted` (`¬ CliPqxdhBinaryCorrect`). Folder [`Bug22/`](Bug22/README.md): witness in [`Bug22/Witness.lean`](Bug22/Witness.lean), non-vacuity check in [`Bug22/NonVacuity.lean`](Bug22/NonVacuity.lean), spec half `(S)` in [`Proofs/Spec/Natural22ConsumeMessageKeyOffByOneChainUpdate/Top.lean`](../../Proofs/Spec/Natural22ConsumeMessageKeyOffByOneChainUpdate/Top.lean), symbolic disproof in [`Bug22/DisproofSymbolic.lean`](Bug22/DisproofSymbolic.lean), and Tier 1a computational disproof in [`Bug22/DisproofComputational.lean`](Bug22/DisproofComputational.lean).

### `#25` · `nsb-syn-25` — SignalMessage::compute_mac Slices Past Leading Wire Version Byte Leaving Header Unauthenticated

**Upstream patch:** `25-signal-message-mac-omits-version-byte.patch` (`protocol.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Caught (¬ SignalSessionSecure)** · `Computational`: **Caught (Correct ∧ Secure)**

Serialized `SignalMessage` frames begin with a 1-byte version header `((message_version & 0xF) << 4) | current_version` followed by the encoded protobuf body, and `SignalMessage::compute_mac` must authenticate the entire pre-MAC slice including byte `0`. Updating the HMAC with `&message[1..]` authenticates only the protobuf payload while symmetrically omitting byte `0` on both `SignalMessage::new` and `SignalMessage::verify_mac`, allowing an on-path attacker to mutate the wire version nibbles of any valid ciphertext without invalidating its MAC.

**Verification & scope notes:** Caught by both Symbolic and Computational—both on Call 1 send and via active wire malleation on recv. Slicing &message[1..] inside SignalMessage::compute_mac omits the leading version byte (0x44) from the HMAC-SHA256 transcript: first, Alice's Call 1 send emits an 8-byte MAC computed without byte 0, which disagrees with Symbolic's pinned transparent computeMac over full wire bytes (¬ Explains at Call 1); second, an active network attacker can flip the low nibble of byte 0 (0x44 -> 0x4f) on a valid ciphertext and have mutant Bob accept the modified packet without possessing mac_key. Analytically, Computational refutes both `CliPqxdhElfCorrect` (divergent MAC tag on `send` and unauthenticated `0x4f` acceptance on `recv`) and strong ciphertext integrity (INT-CTXT) in `libsignal_cli_pq_secure_standard_model` / `libsignal_cli_pq_secure_random_oracle_hkdf`; the checked-in computational proof [`Bug25/DisproofComputational.lean`](Bug25/DisproofComputational.lean) formalizes Tier 1a `BinaryRefinementRefuted` (`¬ CliPqxdhBinaryCorrect`). Folder [`Bug25/`](Bug25/README.md): witness in [`Bug25/Witness.lean`](Bug25/Witness.lean), non-vacuity check in [`Bug25/NonVacuity.lean`](Bug25/NonVacuity.lean), spec half `(S)` in [`Proofs/Spec/Natural25SignalMessageMacOmitsVersionByte/Top.lean`](../../Proofs/Spec/Natural25SignalMessageMacOmitsVersionByte/Top.lean), symbolic disproof in [`Bug25/DisproofSymbolic.lean`](Bug25/DisproofSymbolic.lean), and Tier 1a computational disproof in [`Bug25/DisproofComputational.lean`](Bug25/DisproofComputational.lean).

### `#31` · `nsb-syn-31` — PQXDH Optional One-Time PreKey Agreement Uses Long-Term Identity Key Instead of Ephemeral Base Key

**Upstream patch:** `31-pqxdh-otpk-identity-key-dh.patch` (`pqxdh.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Caught (¬ SignalSessionSecure)** · `Computational`: **Caught (CliPqxdhElfCorrect)**

When a recipient's `PreKeyBundle` includes a one-time EC pre-key (`OTPK_B`), PQXDH computes its fourth Diffie-Hellman secret between the initiator's ephemeral `base_key` (`EK_A`) and `OTPK_B` so both private scalars are deleted immediately after session setup. Computing that fourth agreement with the initiator's long-term `IdentityKey` (`DH(IK_A, OTPK_B)`) on both sides preserves full handshake interoperability, but because `OTPK_B`'s public key travels in cleartext in the bundle, later compromise of `IK_A` alongside the recipient's surviving pre-keys recovers the fourth DH term despite ephemeral key deletion and weakens offline deniability.

**Verification & scope notes:** Caught on Call 1 ([alice init (with_opk=true), alice send]) by both Symbolic and Computational. When Bob's bundle includes a one-time EC pre-key (with_opk: true), PQXDH computes a fourth Diffie–Hellman agreement DH4 = DH(EK_A, OTPK_B). Computing DH(IK_A, OTPK_B) instead substitutes Alice's static identity scalar for her ephemeral base scalar; because DiffieHellman and KdfExtract are transparent and pinned in Symbolic, Alice's Call 1 ciphertext and MAC diverge from symbolic aliceAgreement (¬ Explains). Computational refutes `CliPqxdhElfCorrect` (`libsignal_cli_pq_binary_correct`) whenever `b.preKeyPublic.isSome`; in the L4-decoupled `cliPqExpWithKeygen` game, however, real Kyber-1024 `KEM_SS` remains mixed into HKDF and `KeyIndQuery` exposes no `revealPqspkSk` oracle, so handshake key indistinguishability still holds. Folder [`Bug31/`](Bug31/README.md): witness in [`Bug31/Witness.lean`](Bug31/Witness.lean), non-vacuity check in [`Bug31/NonVacuity.lean`](Bug31/NonVacuity.lean), spec half `(S)` in [`Proofs/Spec/Natural31PqxdhOtpkIdentityKeyDh/Top.lean`](../../Proofs/Spec/Natural31PqxdhOtpkIdentityKeyDh/Top.lean), and proved disproof in [`Bug31/DisproofSymbolic.lean`](Bug31/DisproofSymbolic.lean).

### `#33` · `nsb-syn-33` — Fresh PreKey Session Acceptance Fails to Delete Consumed One-Time EC PreKey

**Upstream patch:** `33-prekey-omitted-otpk-removal.patch` (`session.rs`, `session_management.rs`; `1-to-1 backport to v0.105.4`)  
**Verdicts:** `Symbolic`: **Caught (¬ SignalSessionSecure)** · `Computational`: **Caught (CliPqxdhElfCorrect)**

To keep `build_prekey_session` side-effect-free prior to inner `SignalMessage` authentication, it loads the recipient's optional one-time EC pre-key without deleting it and returns its ID so `message_decrypt_prekey` can call `pre_key_store.remove_pre_key` once decryption succeeds. Tracking only `signed_ec_pre_key_id` and `kyber_pre_key_id` in `PreKeysUsed` leaves consumed one-time EC private keys in `PreKeyStore` permanently, permitting unbounded reuse across distinct `base_key` handshakes and exposing historical sessions if device storage is later compromised.

**Verification & scope notes:** Exact natural counterpart of synthetic-keep-opk (already kernel-proved on the spec side in BugInjection/Proofs/Spec/SyntheticKeepOpk/Top.lean). Omitting pre_key_store.remove_pre_key(pre_key_id) in message_decrypt_prekey leaves Bob's consumed one-time pre-key file bob/one-time-pre-keys/<id> intact on disk after handshake completion: either a second session initiation reusing that one-time pre-key succeeds with exit 0 (instead of exit 1) or a post-handshake KeyInDir leak exposes the un-erased private scalar, refuting SignalSessionSecure. Computational's CliPqxdhElfCorrect likewise refutes the mutant immediately after Bob's first recv because pqRecvPrekeyModel mandates removeOpk on Bob's pre-key directory. Folder [`Bug33/`](Bug33/README.md): witness in [`Bug33/Witness.lean`](Bug33/Witness.lean), non-vacuity check in [`Bug33/NonVacuity.lean`](Bug33/NonVacuity.lean), spec half `(S)` in [`Proofs/Spec/Natural33PrekeyOmittedOtpkRemoval/Top.lean`](../../Proofs/Spec/Natural33PrekeyOmittedOtpkRemoval/Top.lean), and proved disproof in [`Bug33/DisproofSymbolic.lean`](Bug33/DisproofSymbolic.lean).

### `#39` · `nsb-syn-39` — SignalMessage Deserialization Masks Low Version Nibble Instead of Shifting High Nibble

**Upstream patch:** `39-signal-message-version-low-nibble-mask.patch` (`protocol.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Caught (¬ SignalSessionSecure)** · `Computational`: **Caught (CliPqxdhElfCorrect)**

Serialized `SignalMessage` frames pack `(message_version << 4) | current_version` into byte `0`, requiring `SignalMessage::try_from` to shift the high nibble (`value[0] >> 4`) to recover the negotiated message version. Masking `value[0] & 0x0F` reads `current_version` (`4`) instead; because standard v4 frames encode `0x44`, normal traffic passes seamlessly while downgraded frames carrying low nibble `4` (such as `0x24` or `0x34`) bypass legacy version rejection as version-4 messages.

**Verification & scope notes:** Caught by both Symbolic and Computational. Masking value[0] & 0x0F instead of shifting value[0] >> 4 in SignalMessage::try_from reads the low nibble ('minimum supported version') as the message's actual protocol version. After leaking sender chain + SPQR keys via KeyInRecord (modeling post-compromise attacker knowledge), an adversary crafts a Whisper frame with leading version byte 0x04 (high nibble 0, low nibble 4) and a valid MAC: Symbolic's wire parser checks value[0] >> 4 == 4 (so PqFromHonest holds vacuously and receiveSignalMsg rejects version 0 while whisperTrials = [] blocks MAC-collision excuses), whereas the mutant binary reads 0x04 & 0x0F == 4 and exits 0. Computational's CliPqxdhElfCorrect (pqRecvWhisperModel) directly checks the high version nibble and refutes the mutant on both 0x04 (mutant exits 0 vs. model exit 1) and 0x40 (mutant exits 1 vs. model exit 0). Note: in the literal `cliPqExpWithKeygen` game, `Bug39` also triggers a trusted-harness parse-failure fallback artifact (`StatementPqKeygen.lean:389-396` falls back to `(s.bin.epochs.epoch, 0)` when clean `SignalMessage.tryFrom` returns `none`, and `ratchetKeyAdmissible` in `LibsignalSMInstance.lean:187` returns `true` on parse failure, misattributing a compromised epoch-10 `0x04` forgery to healed epoch 13). Folder [`Bug39/`](Bug39/README.md): witness in [`Bug39/Witness.lean`](Bug39/Witness.lean), non-vacuity check in [`Bug39/NonVacuity.lean`](Bug39/NonVacuity.lean), spec half `(S)` in [`Proofs/Spec/Natural39SignalMessageVersionLowNibbleMask/Top.lean`](../../Proofs/Spec/Natural39SignalMessageVersionLowNibbleMask/Top.lean), and proved disproof in [`Bug39/DisproofSymbolic.lean`](Bug39/DisproofSymbolic.lean).

---

## Part 2: Specification Revision Exposed (`1 / 46 = 2.2%`)

### `#26` · `nsb-syn-26` — SignalMessage::serialize_addresses Encodes Sender DeviceId Twice Leaving Recipient DeviceId Unbound

**Upstream patch:** `26-serialize-addresses-duplicate-sender-device-id.patch` (`protocol.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Spec Revision Exposed (#26)** · `Computational`: **Spec Revision Exposed (#26)**

To prevent cross-device misdelivery when linked devices of an account share the same `IdentityKey`, `SignalMessage::serialize_addresses` packs both `(sender_service_id, sender_device_id)` and `(recipient_service_id, recipient_device_id)` into the MAC-covered protobuf. Pushing `sender.device_id().into()` a second time instead of `recipient.device_id().into()` leaves the intended recipient `DeviceId` completely omitted from the authenticated transcript, allowing a malicious relay to redirect `PreKeySignalMessage`s across sibling devices of the recipient account.

**Verification & scope notes:** Mutant #26 is the single bug in the 46-mutant corpus that exposed a genuine, previously unnoticed specification scope gap across BOTH Symbolic and Computational during initial corpus triage. In SignalMessage::serialize_addresses (rust/protocol/src/protocol.rs:247), the mutant pushes sender.device_id() twice instead of recipient.device_id() into the 36-byte address-binding block authenticated by PQXDH PreKeySignalMessage MACs. The bug is fully live in libsignal-cli whenever Alice and Bob have distinct device IDs (for instance, <alice_uuid>.1 communicating with <bob_uuid>.2, since cli::address() accepts any DeviceId in 1..=127). Why the original specs missed it & current status: At initial triage, both Symbolic (legacy `CliSetup.lean`, where `addrOf` and `peerOf` hardcoded `device = 1`) and Computational (`LibsignalBinary/Specifications/SignalSession/SmDir.lean:52`, where `partyAddress P := ⟨partyAddressName P, 1⟩`) fixed `sender.device_id() == recipient.device_id() == 1` on every call, making `bytes.push(sender.device_id())` byte-for-byte identical to `bytes.push(recipient.device_id())` over the theorem domain. `Symbolic` subsequently closed its side by parameterizing `KeygenSetup` and `ValidAddressPair` (`Symbolic/Specifications/Refinement/{CliAddresses,Statement}.lean`) over arbitrary valid `DeviceId ∈ 1..=127` (so `nsb-syn-26` can now be turned into an active `Symbolic` disproof by recording a distinct-`DeviceId` witness), whereas `Computational` still fixes `device = 1` in `SmDir.lean:52` and `StatementPqKeygen.lean:86`.

---

## Part 3: Out-of-Scope Mutants & Explicit Justifications (`33 / 46 = 71.7%`)

### `#01` · `nsb-syn-01` — PQXDH Handshake KDF Aliases Initial SPQR Key to Classical Chain Key

**Upstream patch:** `01-pqxdh-pqr-chain-key-alias.patch` (`pqxdh.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Triaged to Computational (SPQR; `realOpaqueSem` now pins `S.init`)** · `Computational`: **Caught (CliPqxdhElfCorrect)**

PQXDH expands its combined Diffie-Hellman and KEM shared secret via HKDF-SHA256 into 96 independent bytes so the initial Double Ratchet root key, initial symmetric chain key, and Sparse Post-Quantum Ratchet (SPQR) root key remain cryptographically separated. When `HandshakeKeys::derive_with_label` expands only two 32-byte blocks and reuses `chain_key_bytes` as `pqr_key`, both endpoints still agree on identical session state, but any exposure of the initial classical chain state directly compromises the post-quantum authentication root.

**Verification & scope notes:** Triaged to Computational (`computational_only_spqr`): in the initial corpus triage prior to `realOpaqueSem` closing all 11 fields of `OpaqueSymbolSemantics` (zero existential `SetupSymbolSemantics`) in `SignalSessionSecure`, existential `S.init` abstracted the ML-KEM-768 braid and Reed–Solomon state machine of SPQR V1 (allowing `S.init` to map `hkdfBlock3 prk` to `realSpqrInit (hkdfBlock2 prk)` while `HwAttackerKnows` remained symbolic on HKDF blocks; `SignalSessionSecure` now pins `S.init = realSpqrInitKg` via `realOpaqueSem` in `Symbolic/Specifications/Refinement/ElfBinding.lean`). This mutation is caught directly by Computational Lemma 4 (`CliPqxdhElfCorrect` in `Computational/Theorems/Main.lean`): `realPEParams` pins concrete `LibsignalSpqrV1` initialized from the third 32-byte HKDF output block, so aliasing `pqr_key := chain_key_bytes` alters Alice's persisted `pq_ratchet_state` bytes on `init` and her derived cipher/MAC keys on Call 1 `send`.

### `#04` · `nsb-syn-04` — KEM SecretKey Decapsulation Dispatches on Ciphertext KeyType Without Matching KeyType

**Upstream patch:** `04-kem-decapsulate-ciphertext-keytype-dispatch.patch` (`kem.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **No-Op in cliElfBytes** · `Computational`: **No-Op in cliElfBytes**

Serialized KEM keys and ciphertexts carry a leading `KeyType` identifier byte, and `Key<Secret>::decapsulate` must verify that the incoming ciphertext's `KeyType` matches the secret key's own `KeyType` before invoking lattice decapsulation. Dispatching via `ct.key_type.parameters().decapsulate(&self.key_data, ct.data)` without checking equality allows an untrusted ciphertext header sharing identical key and ciphertext byte lengths (such as `MLKEM1024` vs `Kyber1024`) to process secret key material under the wrong Fujisaki-Okamoto transform.

**Verification & scope notes:** Although Key<Secret>::decapsulate is compiled into cliElfBytes, third_party/libsignal/libsignal-session/Cargo.toml enables neither the optional kyber768 feature nor mlkem1024. Consequently, kem::KeyType is compiled as a single-variant enum {Kyber1024}: Ciphertext::deserialize(ct_bytes)? already rejects every leading byte except 0x08 (KeyType::Kyber1024), making ct.key_type != self.key_type tautologically false on all reachable executions. Because the patched function is observationally identical to unmodified v0.105.4 across every possible CLI input and file state, both SignalSessionSecure and libsignal_cli_pq_secure_standard_model / libsignal_cli_pq_secure_random_oracle_hkdf hold on the mutant binary without vacuity.

### `#06` · `nsb-syn-06` — PreKeyBundle Processing Omits Identity Signature Verification on Kyber PreKey

**Upstream patch:** `06-bundle-missing-kyber-sig-check.patch` (`session.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Escapes Symbolic (DEV-PQS-BUNDLE)** · `Computational`: **Caught (CliPqxdhElfCorrect)**

When initiating a PQXDH session from a server-supplied `PreKeyBundle`, `process_prekey_bundle` must verify the peer's `IdentityKey` signature over both the classical X25519 `signed_pre_key_public` and the post-quantum `kyber_pre_key_public`. Verifying only the classical signed pre-key allows an untrusted key server or bundle relay to substitute an unauthenticated `kem::PublicKey` while preserving valid classical keys, stripping post-quantum confidentiality from the resulting session.

**Verification & scope notes:** In Symbolic, the environment admissibility predicate ValidCall enforces HonestBundleFiles (documented as DEV-PQS-BUNDLE) whenever init is invoked on Alice's directory: the symbolic trace model assumes Alice initializes from Bob's authentic pre-key bundle files rather than feeding adversary-forged kyber_pre_key_signature bytes into init. Under HonestBundleFiles, Bob's XEdDSA signature over kyber_pre_key_public is always valid, so skipping verify_signature never alters Symbolic traces. Computational's Lemma 4 (CliPqxdhElfCorrect), however, universally quantifies over all syntactically well-formed b : PreKeyBundleFields passed to init—including bundles with a corrupted 64-byte kpkSig—where pqInitModel requires exit 1 and an unchanged session directory while the mutant binary exits 0 and installs an unauthenticated KEM pre-key.

### `#07` · `nsb-syn-07` — PreKeyBundle Initiation Passes Direction::Receiving to Identity Trust Check

**Upstream patch:** `07-bundle-trust-direction-receiving.patch` (`session.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **No-Op in cliElfBytes** · `Computational`: **No-Op in cliElfBytes**

Signal clients distinguish `Direction::Receiving` from `Direction::Sending` in `IdentityKeyStore::is_trusted_identity` so incoming messages from a rotated identity can be received into an unapproved state while outgoing session initiation and encryption remain blocked until the user approves the safety-number change. Passing `Direction::Receiving` inside `process_prekey_bundle` treats bundle ingestion like an incoming message, allowing clients to establish outgoing sessions toward an unapproved changed identity without user confirmation.

**Verification & scope notes:** Full Signal mobile and desktop apps distinguish Direction::Sending from Direction::Receiving inside IdentityKeyStore::is_trusted_identity to block outgoing sends on unapproved safety-number changes. In libsignal-cli, however, IdentityFiles::is_trusted_identity (third_party/libsignal/libsignal-session/cli/src/stores.rs:280) implements strict Trust-On-First-Use (TOFU) with an unused wildcard parameter (_: Direction), checking solely whether identities/<peer> is absent or byte-equal to the candidate IdentityKey. Passing Direction::Receiving instead of Direction::Sending in process_prekey_bundle therefore executes the exact same comparison in cliElfBytes and produces zero behavioral change.

### `#09` · `nsb-syn-09` — Premature One-Time EC PreKey Deletion Before Inner SignalMessage Authentication

**Upstream patch:** `09-prekey-eager-otpk-removal.patch` (`session_management.rs`; `1-to-1 backport to v0.105.4`)  
**Verdicts:** `Symbolic`: **No-Op in cliElfBytes (Rolled Back)** · `Computational`: **No-Op in cliElfBytes (Rolled Back)**

Because the outer `PreKeySignalMessage` header carries no standalone signature or MAC, `message_decrypt_prekey` must verify and decrypt the inner `SignalMessage` against the candidate PQXDH session before removing the referenced one-time EC pre-key from `PreKeyStore`. Calling `pre_key_store.remove_pre_key` immediately after `build_prekey_session` allows unauthenticated packets referencing valid `pre_key_id` values with invalid inner ciphertexts to permanently delete the recipient's one-time pre-keys.

**Verification & scope notes:** Calling pre_key_store.remove_pre_key(pre_key_id) before inner AEAD verification in message_decrypt_prekey would delete Bob's one-time pre-key on an unauthenticated packet if store writes hit disk immediately. However, libsignal-cli wraps every protocol invocation in a transactional in-memory buffer: PreKeyFiles::remove_pre_key mutates only an in-memory Vec, and cli/src/lib.rs:93–96 invokes stores.commit() only after run(...) returns Ok(()). Whenever try_decrypt_from_record fails MAC verification, message_decrypt_prekey returns Err, libsignal-cli exits 1 without calling stores.commit(), and Bob's one-time-pre-keys/<id> file on disk remains untouched—the exact defense-in-depth property that required synthetic-exit1-eager-session-commit to patch cli/src/stores.rs alongside libsignal.

### `#10` · `nsb-syn-10` — Batched Kyber Replay-Gate Error Check Commits Session and Identity Before Rejecting Replay

**Upstream patch:** `10-prekey-deferred-replay-gate.patch` (`session_management.rs`; `1-to-1 backport to v0.105.4`)  
**Verdicts:** `Symbolic`: **No-Op in cliElfBytes (Rolled Back)** · `Computational`: **No-Op in cliElfBytes (Rolled Back)**

When an older session has been evicted from `SessionRecord`'s bounded archive, `kyber_pre_key_store.mark_kyber_pre_key_used` acts as the sole replay gate preventing a captured last-resort `PreKeySignalMessage` from reinstalling an evicted session or retired identity. Awaiting `save_identity` and `store_session` before checking `mark_kyber_result?` still returns the `reused base key` error to the caller, yet permanently overwrites `IdentityKeyStore` and installs the replayed session into `SessionStore` prior to returning `Err`.

**Verification & scope notes:** Deferring mark_kyber_result? until after identity_store.save_identity and session_store.store_session executes those store trait methods on a replayed Kyber base_key, but mark_kyber_result? still propagates Err(InvalidMessage("reused base key")) before message_decrypt_prekey returns. As documented explicitly in cli/src/stores.rs:76–78, libsignal-cli buffers all IdentityFiles and SessionFiles writes in memory and drops them whenever run(...) returns Err. Consequently, the replayed handshake still exits 1 with zero disk writes in unmodified libsignal-cli, making the library-level ordering bug a genuine binary-level no-op.

### `#11` · `nsb-syn-11` — InMemKyberPreKeyStore Treats Duplicate Base Keys as Idempotent Instead of Replay Error

**Upstream patch:** `11-kyber-store-idempotent-mark-used.patch` (`storage/inmem.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Dead Code in cliElfBytes** · `Computational`: **Dead Code in cliElfBytes**

`KyberPreKeyStore::mark_kyber_pre_key_used` is responsible for detecting and rejecting any `PreKeySignalMessage` that reuses an initiator `base_key` against the same `(kyber_prekey_id, signed_prekey_id)` pair after archive eviction or across distinct sender addresses. Implementing `InMemKyberPreKeyStore::mark_kyber_pre_key_used` to deduplicate `base_keys_seen` (`if !contains { push }`) and return `Ok(())` turns the replay gate into passive bookkeeping, allowing evicted last-resort `PreKeySignalMessage` replays to succeed silently.

**Verification & scope notes:** This patch mutates InMemKyberPreKeyStore::mark_kyber_pre_key_used in rust/protocol/src/storage/inmem.rs. Our verified binary target libsignal-cli never instantiates InMemKyberPreKeyStore; it implements its own file-backed KyberPreKeyFiles trait impl in cli/src/stores.rs:416–446 (which enforces duplicate-(kyber_id, spk_id, base_key) rejection against .base-keys on disk), and --gc-sections strips unreferenced inmem.rs methods from cliElfBytes. Note that an analogous idempotency bug injected into KyberPreKeyFiles::mark_kyber_pre_key_used would allow last-resort Kyber PreKeySignalMessage replays and would be refuted by both Symbolic and Computational.

### `#12` · `nsb-syn-12` — Archived PreKey Session Decryption Overwrites Primary Stored Identity Key

**Upstream patch:** `12-archived-prekey-overwrites-identity.patch` (`session_management.rs`; `Post-v0.105.4 Tahini`)  
**Verdicts:** `Symbolic`: **N/A (Post-v0.105.4)** · `Computational`: **N/A (Post-v0.105.4)**

When a peer rotates to a new `IdentityKey`, their previous session remains in `SessionRecord`'s archive so delayed pre-rotation messages can still decrypt, and Case 1 of `message_decrypt_prekey` must call `record_received_identity` rather than `save_identity` on archived hits. Calling `identity_store.save_identity` unconditionally whenever an existing session decrypts a `PreKeySignalMessage` causes delayed messages—or messages injected using a compromised retired identity key—to overwrite the user's newly verified `IdentityKey`.

**Verification & scope notes:** Mutant #12 replaces IdentityKeyStore::record_received_identity on SessionLocation::Archived with save_identity. Both SessionLocation::Archived and the record_received_identity trait method were introduced in libsignal v0.108.0 (commit e96e08b2, November 2026) as a follow-up to the v0.106.0 Tahini rewrite; neither symbol exists in our verified v0.105.4 baseline (b2a5c30f32), which predates Tahini and scopes out archived multi-session states via DEV-C-PREV / BobCallAllowed.

### `#13` · `nsb-syn-13` — Swapped Signer and Subject Keys in Alternate-Identity Signature Verification

**Upstream patch:** `13-alternate-identity-swapped-signer.patch` (`identity_key.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Dead Code in cliElfBytes** · `Computational`: **Dead Code in cliElfBytes**

To link a secondary identity (such as a PNI) to a trusted primary `IdentityKey` (`self`), `IdentityKey::verify_alternate_identity` must verify that `self` signed the domain-separated serialization of `other`. Verifying `other.public_key` over `self.serialize()` inverts the trust direction: any party who knows the victim's public `IdentityKey` (`self`) can generate a fresh keypair `other`, sign `self`, and pass `verify_alternate_identity`.

**Verification & scope notes:** IdentityKey::verify_alternate_identity links a user's Account Identity (ACI) and Phone Number Identity (PNI) keys for FFI bridge callers and registration services, and is never invoked by PQXDH, the Triple Ratchet, session management, or libsignal-cli. Under link-time --gc-sections, the mutated function is unreachable in cliElfBytes and outside the 1:1 session binary interface.

### `#14` · `nsb-syn-14` — Option Equality on Parsed ServiceIds Treats Non-UUID Addresses as Same Account

**Upstream patch:** `14-same-account-none-service-id-eq.patch` (`identity_key.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **No-Op in cliElfBytes** · `Computational`: **No-Op in cliElfBytes**

`IdentityKey::is_same_account` gates whether a session disables the `25,000`-message `MAX_FORWARD_JUMPS` ratchet cap (`self_session = true`), requiring both matching public keys and valid, equal `ServiceId`s on both `ProtocolAddress`es. Comparing `ServiceId::parse_from_service_id_string(...)` directly as `Option<ServiceId>` evaluates `None == None` to `true` whenever neither address name is a valid UUID `ServiceId`, enabling key-reflection sessions on non-ServiceId addresses to lift ratchet jump bounds.

**Verification & scope notes:** Comparing Option<ServiceId> values with == in IdentityKey::is_same_account misbehaves only when both self_protocol_address.name() and other_protocol_address.name() fail ServiceId::parse_from_service_id_string, yielding None == None => true. In libsignal-cli, however, cli::address() (cli/src/lib.rs:137–142) validates ServiceId::parse_from_service_id_string on both the local address file and the peer argv string before calling into libsignal-protocol, aborting with an error if either fails. Every ProtocolAddress reaching IdentityKey::is_same_account inside cliElfBytes therefore parses to Some(_), making the None == None branch dynamically unreachable.

### `#15` · `nsb-syn-15` — Disjunctive Logical Operator in ScannableFingerprint QR Comparison Accepts One-Sided MITM

**Upstream patch:** `15-scannable-fingerprint-disjunctive-compare.patch` (`fingerprint.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Dead Code in cliElfBytes** · `Computational`: **Dead Code in cliElfBytes**

A 1:1 QR `ScannableFingerprint` encodes separate iterated SHA-512 digests for the local user and remote peer, and `ScannableFingerprint::compare` must verify that both cross-paired digests (`their.local == our.remote` and `their.remote == our.local`) match. Combining the two constant-time `Choice` comparisons with `||` instead of `&&` still passes honest scans and rejects unrelated pairs, but returns `Ok(true)` during an asymmetric MITM where only one party's view of the peer's `IdentityKey` was substituted.

**Verification & scope notes:** ScannableFingerprint::compare_against in rust/protocol/src/fingerprint.rs backs interactive out-of-band QR safety-number scanning in UI clients and is never called by libsignal-cli's init, send, or recv commands. Link-time garbage collection (--gc-sections) omits fingerprint.rs from cliElfBytes.

### `#16` · `nsb-syn-16` — MessageKeyGenerator Drops SPQR Post-Quantum Key Salt During HKDF Message Key Derivation

**Upstream patch:** `16-spqr-message-key-salt-omitted.patch` (`ratchet/keys.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Triaged to Computational (SPQR; `realOpaqueSem` now pins `S.sendKey`/`S.recvKey`)** · `Computational`: **Caught (CliPqxdhElfCorrect)**

In the Triple Ratchet, `ChainKey::message_keys()` defers final key expansion as a `MessageKeyGenerator::Seed` so each incoming or outgoing message can mix the Sparse Post-Quantum Ratchet (`spqr`) output `pqr_key` into `MessageKeys::derive_keys` as the HKDF-SHA256 salt. Passing `None` instead of `pqr_key.as_deref()` in the `Self::Seed` branch causes both endpoints to derive identical `cipher_key`, `mac_key`, and `iv` material solely from the classical Double Ratchet seed. Non-empty SPQR payloads still travel on the wire and update serialized SPQR state, yet post-quantum break-in recovery is completely bypassed.

**Verification & scope notes:** Mutant #16 independently rediscovers `spqr-key-drop` (documented in `BugInjection/Mutants/Synthetic/README.md`): `MessageKeyGenerator::generate_keys` passes `None` instead of `pqr_key.as_deref()` to `MessageKeys::derive_keys`. Triaged to Computational (`computational_only_spqr`; `SignalSessionSecure` now pins all 11 fields of `OpaqueSymbolSemantics` via `realOpaqueSem`, including `S.sendKey = realSpqrSendKeyKg` and `S.recvKey = realSpqrRecvKeyKg`, so existential `OpaqueSymbolSemantics` no longer absorbs empty SPQR keys). Computational's `CliPqxdhElfCorrect` (`libsignal_cli_pq_binary_correct` in `Computational/Theorems/Main.lean`) pins concrete `LibsignalSpqrV1`, which emits a non-empty 32-byte ML-KEM-768 `pqr_key` on Alice's first `send` and immediately refutes the mutant's Call 1 ciphertext and MAC.

### `#17` · `nsb-syn-17` — Initial SPQR State Configures min_version V0 Allowing Silent Post-Quantum Ratchet Downgrade

**Upstream patch:** `17-spqr-initial-min-version-v0-downgrade.patch` (`ratchet.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Triaged to Computational (SPQR; `PqFromHonest` on `recv`, `realOpaqueSem` now pins `S.init`)** · `Computational`: **Caught (CliPqxdhElfCorrect)**

When `initialize_initiator_session` and `initialize_recipient_session` construct a version-4 PQXDH session, they initialize `spqr::Params` with both `version: spqr::Version::V1` and `min_version: spqr::Version::V1` so every message must carry valid SPQR v1 state. Setting `min_version: spqr::Version::V0` while keeping `version: spqr::Version::V1` allows honest V1 peers to negotiate V1 normally, but lets an adversary who compromises classical Double Ratchet keys strip or downgrade the `pq_ratchet` payload to V0 so `spqr::recv` yields `pqr_key = None`.

**Verification & scope notes:** Lowering SPQR initialization from `min_version: spqr::Version::V1` to `Version::V0` changes the serialized `pq_ratchet_state` protobuf on disk and allows Whisper messages with an empty `pq_ratchet` header (`[]`) to turn off post-quantum ratcheting. In Symbolic, `ValidCall` restricts incoming SPQR headers via `PqFromHonest` (`DEV-TR-SPQR-MSG`, preventing an attacker from stripping `pq_ratchet` to `[]`), and this SPQR initialization mutant was triaged to Computational (`computational_only_spqr`; prior to `realOpaqueSem` closing all 11 fields of `OpaqueSymbolSemantics`—including `S.init = realSpqrInitKg`—in `SignalSessionSecure`, existential `S.init` absorbed the altered `min_version` byte in `pq_ratchet_state`). Computational's `CliPqxdhElfCorrect` pins concrete SPQR V1 initialization parameters and Whisper receive semantics, catching both the changed `pq_ratchet_state` bytes written by `init` and the mutant's acceptance of `pq_ratchet = []` on Whisper `recv`.

### `#21` · `nsb-syn-21` — Receiver Chain Pruning Pops Newest Chain Instead of Evicting Oldest FIFO Entry

**Upstream patch:** `21-receiver-chain-eviction-pop-newest.patch` (`double_ratchet.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Escapes Symbolic (SIGABRT = No-Op)** · `Computational`: **Caught (CliPqxdhElfCorrect)**

`RatchetState::dh_ratchet_step` appends each newly derived `Chain` to the back of `self.receiver_chains` via `.push(...)` and trims entries beyond `MAX_RECEIVER_CHAINS` (`5`) from the front via `.remove(0)` so the five most recent receiving chains remain available. Calling `self.receiver_chains.pop()` instead of `remove(0)` leaves sessions working normally for the first five Diffie-Hellman turns, then on the sixth turn immediately deletes the newly pushed receiver chain. Moments later inside `consume_message_key`, `set_receiver_chain_key` hits `.expect("set_receiver_chain_key called for non-existent chain")` and panics.

**Verification & scope notes:** Replacing self.receiver_chains.remove(0) with self.receiver_chains.pop() in dh_ratchet_step pushes the newly created 6th receiving chain and immediately pops that same chain off the end of the Vec; moments later, consume_message_key → set_receiver_chain_key calls .expect("just inserted") and aborts the process with SIGABRT (exit = none, empty stdout). In Symbolic, SignalSessionSecure is a trace-safety property: MatchesEventsAt.run0 (TraceExplanation.lean:603, 664) treats any clean abort with empty stdout and unchanged disk files as a benign 0-step rejection, and CliElfProgress requires only that cliRunElf ≠ none (Outcome.aborted is a valid modeled outcome). Computational's CliPqxdhElfCorrect, by contrast, proves total functional correctness across arbitrary ratchet depths: on a valid 6th-epoch message it requires exit 0 with decrypted plaintext on stdout, directly refuting the mutant's SIGABRT.

### `#23` · `nsb-syn-23` — TripleRatchet::decrypt Executes AES-256-CBC Unpadding Before Verifying SignalMessage MAC

**Upstream patch:** `23-triple-ratchet-cbc-decrypt-before-mac.patch` (`triple_ratchet.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Escapes (DEV-SM18 Timing)** · `Computational`: **Escapes (DEV-SM18 Timing)**

1:1 `SignalMessage` payloads use AES-256-CBC with PKCS#7 padding paired with an Encrypt-then-MAC 8-byte HMAC-SHA256 tag, requiring `TripleRatchet::decrypt` to verify `verify_mac_with_addresses` before invoking `aes_256_cbc_decrypt`. Running `signal_crypto::aes_256_cbc_decrypt` before `verify_mac_with_addresses` feeds unauthenticated attacker-chosen ciphertexts directly into CBC decryption and PKCS#7 padding validation, returning distinct `"failed to decrypt"` padding errors versus `"MAC verification failed"` errors and creating a classic Vaudenay padding oracle.

**Verification & scope notes:** Running signal_crypto::aes_256_cbc_decrypt before verify_mac_with_addresses in TripleRatchet::decrypt creates a classic Vaudenay padding-oracle hazard if a caller distinguishes BadCiphertext padding errors from InvalidMessage MAC errors or measures execution time. Inside libsignal-cli, however, aes_cbc.rs never panics on malformed padding, and cli/src/lib.rs collapses every Err(_) from message_decrypt into the exact same process outcome: exit 1, empty stdout, empty stderr, and zero committed disk writes. Because our ARM64 ISA process model observes final register/memory/file/stdio outcomes rather than cycle counts or microarchitectural timing (documented under DEV-SM18), the mutant is I/O-indistinguishable from clean v0.105.4 and outside the scope of both theorems.

### `#24` · `nsb-syn-24` — Non-Constant-Time Slice Equality on Truncated 8-Byte SignalMessage HMAC Tag

**Upstream patch:** `24-signal-message-mac-non-constant-time-eq.patch` (`protocol.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Escapes (DEV-SM18 Timing)** · `Computational`: **Escapes (DEV-SM18 Timing)**

`SignalMessage` truncates its trailing HMAC-SHA256 authentication tag to `MAC_LENGTH = 8` bytes (64 bits), making constant-time tag verification via `subtle::ConstantTimeEq::ct_eq` essential in `SignalMessage::verify_mac`. Comparing `&our_mac == their_mac` uses standard Rust slice equality, which short-circuits on the first mismatching byte and leaks prefix-match timing information when forging 8-byte MAC tags.

**Verification & scope notes:** Replacing subtle::ConstantTimeEq::ct_eq with standard slice equality (&our_mac == their_mac) in SignalMessage::verify_mac computes the exact same mathematical boolean on every 8-byte tag while permitting early-exit byte-comparison timing variations. Instruction-timing and cache side-channels are explicitly out of scope for both the Symbolic trace model and the Computational RAM-model semantics (DEV-SM18).

### `#27` · `nsb-syn-27` — Tahini Retransmitted-Initiation Check Accepts PreKey Envelopes Referencing LocalAcked Sessions

**Upstream patch:** `27-tahini-acked-local-session-prekey-rewrap.patch` (`tahini.rs`; `Post-v0.105.4 Tahini`)  
**Verdicts:** `Symbolic`: **N/A (Post-v0.105.4)** · `Computational`: **N/A (Post-v0.105.4)**

When Alice initiates a session, her client generates `alice_base_key` (`SessionOrigin::LocalNew`) and transitions the session to `SessionOrigin::LocalAcked` once Bob replies; an honest peer will never send a `PreKeySignalMessage` back to Alice naming Alice's own `base_key`. Grouping `SessionOrigin::LocalAcked` with `SessionOrigin::Remote => true` in `tahini::may_match_retransmitted_initiation` rejects re-wrapped envelopes only before Bob's first reply. Once the session becomes `LocalAcked`, an attacker can wrap Bob's ordinary `Whisper` replies inside forged `PreKeySignalMessage` envelopes carrying Alice's `base_key` and force PreKey-path processing.

**Verification & scope notes:** Mutant #27 relaxes tahini::may_match_retransmitted_initiation on SessionOrigin::LocalAcked. Both rust/protocol/src/tahini.rs and SessionOrigin were introduced after v0.105.4 (in v0.106.0 Tahini and v0.108.0 commit a1e65d04). Indeed, unpatched v0.105.4 lacks session-origin tracking altogether, which is precisely why crypto-verification documents DEV-CLI13 and restricts initiator Alice from processing incoming 0x03 PreKeySignalMessage packets.

### `#28` · `nsb-syn-28` — Bitflags Equality Instead of Containment in SessionState::has_usable_sender_chain Skips Combined Checks

**Upstream patch:** `28-session-usability-bitflags-equality.patch` (`state/session.rs`; `1-to-1 backport to v0.105.4`)  
**Verdicts:** `Symbolic`: **Dead Code in cliElfBytes** · `Computational`: **Dead Code in cliElfBytes**

`SessionUsabilityRequirements` is a conjunctive `bitflags!` mask combining `NotStale` (`1 << 0`), `EstablishedWithPqxdh` (`1 << 1`), and `Spqr` (`1 << 2`), and production callers pass `SessionUsabilityRequirements::all()` or multi-flag unions to `has_usable_sender_chain`. Testing each flag with `requirements == Flag` instead of `requirements.contains(Flag)` causes every check to evaluate to `false` whenever two or more flags are combined, silently reporting expired (>30-day unacknowledged), pre-quantum X3DH, and SPQR-less sessions as usable for sending.

**Verification & scope notes:** SessionState::has_usable_sender_chain (rust/protocol/src/state/session.rs) is an advisory readiness query exported for mobile/desktop client pre-flight checks before group or multi-device fan-out; it is never called by process_prekey_bundle, message_encrypt, message_decrypt_*, or libsignal-cli, and is stripped from cliElfBytes by --gc-sections.

### `#29` · `nsb-syn-29` — message_encrypt Persists Advanced Ratchet and Tahini State Before Checking Sending Identity Trust

**Upstream patch:** `29-message-encrypt-commit-before-trust-check.patch` (`session_management.rs`; `1-to-1 backport to v0.105.4`)  
**Verdicts:** `Symbolic`: **No-Op in cliElfBytes (Rolled Back)** · `Computational`: **No-Op in cliElfBytes (Rolled Back)**

In `message_encrypt`, `OutgoingTripleRatchet::encrypt` advances the sender chain and SPQR state in memory, and `identity_store.is_trusted_identity(..., Direction::Sending)` must succeed before those mutations are applied and written to `SessionStore`. Committing `apply_to_session_state`, `tahini::on_send`, and `session_store.store_session` before checking `is_trusted_identity` still returns `Err(UntrustedIdentity)` when a contact's safety number is unapproved, but permanently advances Double Ratchet and SPQR keys on disk, burns message counters, and increments Tahini's `direction_change_ctr` toward spurious deadlock archiving.

**Verification & scope notes:** Persisting the advanced sender ratchet via session_store.store_session before checking identity_store.is_trusted_identity(..., Direction::Sending) in message_encrypt corrupts persistent state in clients whose SessionStore writes straight to SQLite. In libsignal-cli, however, SessionFiles::store_session writes only to an in-memory buffer, and when is_trusted_identity returns false, message_encrypt returns Err(UntrustedIdentity); cli/src/lib.rs:93 exits 1 without calling stores.commit(), discarding the premature session update cleanly.

### `#30` · `nsb-syn-30` — In-Place Active Session Trial Decryption Wipes Receiver Chains and SPQR State on Archived Fallback

**Upstream patch:** `30-trial-decrypt-mutates-active-session-in-place.patch` (`session_management.rs`, `state/session.rs`; `1-to-1 backport to v0.105.4`)  
**Verdicts:** `Symbolic`: **Out of Scope (BobCallAllowed / bobOff)** · `Computational`: **Out of Scope (DEV-C-PREV / DEV-CLI11)**

`TripleRatchet::from_session_state` extracts cryptographic state by calling `std::mem::take` on `state.session.receiver_chains` and `state.session.pq_ratchet_state`, restoring them only if `decrypt` succeeds; `try_decrypt_with_all_sessions` therefore must trial-decrypt against a `.clone()` of the active session. Borrowing `record.active_session_mut()` directly works on every normal active-session hit, but whenever an incoming `Whisper` message fails on the active session and subsequently decrypts on an archived session, `message_decrypt_signal` persists `SessionRecord` with the active session's `receiver_chains` and `pq_ratchet_state` permanently emptied.

**Verification & scope notes:** Ports 1-to-1 to try_decrypt_from_record in v0.105.4: borrowing record.session_state_mut() without .clone() causes a failed trial decryption on the active session to wipe its receiver_chains and pq_ratchet_state in memory via std::mem::take. On any single-session record (previous_sessions == []), however, the failed active decrypt immediately returns Err, and libsignal-cli skips Stores::commit(), rolling back the in-memory wipe! Persisting the corrupted active state to disk requires previous_sessions to contain an archived session whose fallback decryption returns Ok so Stores::commit() flushes the record. Multi-session archiving (previous_sessions ≠ []) is an explicit, documented scope boundary of both developments on v0.105.4 Sesame: Symbolic's BobCallAllowed sets bobOff = true upon PreKeyNoMatch so archived sessions are never populated, and Computational's DEV-C-PREV and DEV-CLI11 likewise restrict to single-session SessionRecords.

### `#32` · `nsb-syn-32` — PreKeyBundle Session Initiation Stores Active Session Before Reentrant Identity-Change Callback

**Upstream patch:** `32-bundle-initiate-store-session-before-save-identity.patch` (`session.rs`; `1-to-1 backport to v0.105.4`)  
**Verdicts:** `Symbolic`: **No-Op in cliElfBytes** · `Computational`: **No-Op in cliElfBytes**

In Signal client implementations such as iOS (`OWSIdentityManager`), `IdentityKeyStore::save_identity` responds to a peer's replaced `IdentityKey` by archiving all stored sessions for that account in `SessionStore`; `process_prekey_bundle` must therefore invoke `save_identity` before persisting the newly initiated session. Persisting `session_record` via `store_session` prior to `save_identity` causes an identity-change callback to immediately archive the brand-new session (`active_session` becomes `None`) and scrub its unacknowledged `pending_pre_key` and `pending_kyber_pre_key` fields via `tahini::on_archive`, breaking post-rotation session recovery.

**Verification & scope notes:** Calling session_store.store_session before identity_store.save_identity in process_prekey_bundle is only observable when a client's save_identity implementation invokes a reentrant callback into SessionStore (for example, Signal iOS archiving existing sessions upon identity change, overwriting the newly stored session). In libsignal-cli (cli/src/stores.rs), IdentityFiles and SessionFiles are completely independent in-memory Vec buffers with zero cross-store callbacks, and Stores::commit flushes them in a fixed deterministic order regardless of call order.

### `#34` · `nsb-syn-34` — Initiator Session Setup Records Initial Sending Ratchet Key Instead of PQXDH Base Key as Session ID

**Upstream patch:** `34-initiator-session-ratchet-key-as-base-key.patch` (`ratchet.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Escapes Symbolic (DEV-CLI13)** · `Computational`: **Caught (CliPqxdhElfCorrect)**

In `initialize_initiator_session`, `SessionState::new` must record `parameters.our_ephemeral_key_pair().public_key` as `alice_base_key` so both endpoints share the same Tahini `session_id`. Passing `&sending_ratchet_key.public_key` leaves outgoing `PreKeySignalMessage` packets working (via `pending_pre_key.base_key`), but causes `find_session_by_id` to miss forged `PreKey` envelopes re-wrapping messages under Alice's wire `base_key` and breaks simultaneous-initiation tiebreaking.

**Verification & scope notes:** In initialize_initiator_session, passing &sending_ratchet_key.public_key instead of &parameters.our_ephemeral_key_pair().public_key corrupts protobuf field 13 (alice_base_key) in Alice's persisted SessionStructure while leaving pending_pre_key.base_key intact—so Alice's outgoing PreKeySignalMessage wire packets are completely unchanged! In Symbolic, KeyInRecord inspects only secret key material inside session files (ignoring public field 13), and ValidCall (DEV-CLI13) forbids delivering incoming 0x03 PreKeySignalMessages to initiator Alice where find_session_by_base_key would read field 13. Computational's CliPqxdhElfCorrect (pqInitModel) verifies the byte-exact protobuf encoding of alice/sessions/<bob> written by init, catching the wrong 33-byte public key in field 13 immediately on Call 0.

### `#35` · `nsb-syn-35` — Existing-Session PreKey Decryption Skips IdentityKeyStore Trust Re-Verification

**Upstream patch:** `35-prekey-existing-session-skips-trust-check.patch` (`session_management.rs`; `1-to-1 backport to v0.105.4`)  
**Verdicts:** `Symbolic`: **Escapes Symbolic (Monotonic TOFU initDirs)** · `Computational`: **Caught (CliPqxdhElfCorrect)**

Even when an incoming `PreKeySignalMessage` matches an established session whose stored `remote_identity_key` equals `ciphertext.identity_key()`, `message_decrypt_prekey` must still query `identity_store.is_trusted_identity` because the store's pinned or trusted key for `remote_address` may have changed since that session was created. Omitting the `is_trusted_identity` check in Case 1 allows pre-key messages on archived or superseded sessions to decrypt and update store state even when a strict or key-pinning `IdentityKeyStore` now rejects that identity.

**Verification & scope notes:** Unlike synthetic-promoted-prekey-headers (which bypassed both the session remote_identity_key check and is_trusted_identity), natural mutant #35 preserves stored_ik == ciphertext.identity_key() on the matched session while deleting identity_store.is_trusted_identity(remote_address, &their_identity_key, Receiving). In Symbolic, `KeygenBoot` / `pinPeerIdentity` (`Statement.lean`) pins Alice's identity key once in bob/identities/<alice> at boot and never rotates identities/<peer> out of band, so stored_ik == ciphertext.identity_key() already implies is_trusted_identity == true on every reachable Symbolic trace. Computational's CliPqxdhElfCorrect universally quantifies over all well-formed states st : PqParty in PqxdhPartyInSpecDomain, which includes states where Bob's identity store has already moved to st.peerId = some IK_A2 ≠ g.session.remoteIdentity: there pqRecvPrekeyModel demands exit 1 (UntrustedIdentity), whereas the mutant binary exits 0.

### `#36` · `nsb-syn-36` — Alternate-Identity Signing and Verification Omit PNI Signature Domain-Separation Prefix

**Upstream patch:** `36-alternate-identity-missing-domain-prefix.patch` (`identity_key.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Dead Code in cliElfBytes** · `Computational`: **Dead Code in cliElfBytes**

`IdentityKeyPair::sign_alternate_identity` and `IdentityKey::verify_alternate_identity` prepend `[0xFF; 32] || b"Signal_PNI_Signature"` before `other.serialize()` so alternate-identity linkage signatures can never collide with other XEdDSA signatures made by the same `IdentityKey`. Signing and verifying `other.serialize()` directly passes all alternate-identity unit tests, but because `IdentityKey::serialize()` has the exact same 33-byte encoding as `PublicKey::serialize()` and every `PreKeyBundle` publishes an `IdentityKey` signature over `signed_pre_key_public.serialize()`, any user's public `SignedPreKey` signature becomes a valid `verify_alternate_identity` proof.

**Verification & scope notes:** Like #13, omitting ALTERNATE_IDENTITY_SIGNATURE_PREFIX_{1,2} affects only IdentityKeyPair::sign_alternate_identity and IdentityKey::verify_alternate_identity in rust/protocol/src/identity_key.rs. Neither method is called anywhere in 1:1 session establishment, ratcheting, or libsignal-cli, so --gc-sections eliminates both functions from cliElfBytes.

### `#37` · `nsb-syn-37` — Pre-Guard Unsigned Counter Subtraction Underflows in RatchetState::consume_message_key

**Upstream patch:** `37-consume-message-key-unsigned-jump-underflow.patch` (`double_ratchet.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Escapes Symbolic (SIGABRT = No-Op)** · `Computational`: **Caught (CliPqxdhElfCorrect)**

`RatchetState::consume_message_key` runs before `SignalMessage` MAC verification and must check `if chain_index > counter` (out-of-order or replayed counters) before subtracting `counter - chain_index`. Evaluating `(counter - chain_index)` first underflows `u32` whenever an unauthenticated packet arrives with `counter < chain_index`, triggering an immediate pre-MAC panic in production builds because the workspace `Cargo.toml` sets `overflow-checks = true` under `[profile.release]`.

**Verification & scope notes:** Evaluating let jump = (counter - chain_index) as usize before if chain_index > counter in RatchetState::consume_message_key underflows u32 whenever an out-of-order or duplicate packet arrives with counter < chain_index. Because third_party/libsignal/libsignal-session/Cargo.toml:43 compiles release binaries with overflow-checks = true and panic = "abort", the unauthenticated packet triggers panic_const_sub_overflow (SIGABRT, empty stdout). Symbolic treats clean SIGABRT aborts as safe 0-step rejections via MatchesEventsAt.run0, so SignalSessionSecure holds. Computational's CliPqxdhElfCorrect proves non-abort totality on all inputs: when counter < chain_index it requires exit 0 (if a skipped key is cached) or exit 1 (if duplicate), never Outcome.aborted, immediately refuting the mutant.

### `#38` · `nsb-syn-38` — TripleRatchet::decrypt Extracts SPQR MessageKey Without Committing Updated SPQR State

**Upstream patch:** `38-triple-ratchet-decrypt-drops-spqr-state.patch` (`triple_ratchet.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **Triaged to Computational (SPQR; `realOpaqueSem` now pins `S.recvState`)** · `Computational`: **Caught (CliPqxdhElfCorrect)**

`spqr::recv` is a pure functional state transition returning `spqr::Recv { state, key }`, requiring `TripleRatchet::decrypt` to assign `self.pqr_state = new_pqr_state` once MAC verification and AES-CBC decryption succeed. Projecting `.key` alone leaves `self.pqr_state` permanently frozen in initial version negotiation so epoch-0 exchanges continue to decrypt (`pqr_key = None`) while never completing ML-KEM epochs or scrubbing initial SPQR secrets.

**Verification & scope notes:** Projecting `.key` off `spqr::recv(...)` without committing `self.pqr_state = new_pqr_state` freezes the recipient's persisted SPQR state across incoming messages (causing subsequent honest SPQR epoch transitions to fail decryption with `exit 1` while leaving Double Ratchet anti-replay intact). Triaged to Computational (`computational_only_spqr`): later `exit 1` decryption failures are trace-safe `RunRejected` no-ops in Symbolic unless `spqr` state is leaked via `KeyInRecord` (prior to `realOpaqueSem` closing all 11 fields of `OpaqueSymbolSemantics`—including `S.recvState = realSpqrRecvStateKg`—in `SignalSessionSecure`, existential `S.recvState st _ := st` also absorbed the unadvanced `pq_ratchet_state` bytes). Computational's `CliPqxdhElfCorrect` pins concrete `LibsignalSpqrV1` state transitions, catching the unadvanced `pq_ratchet_state` bytes in `bob/sessions/<alice>` on Bob's very first `recv` as well as the subsequent honest-message decryption failures.

### `#40` · `nsb-syn-40` — SignalMessage::verify_mac_with_addresses Fails Open When Supplied Non-ServiceId Addresses

**Upstream patch:** `40-verify-mac-addresses-non-service-id-fail-open.patch` (`protocol.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **No-Op in cliElfBytes** · `Computational`: **No-Op in cliElfBytes**

When an incoming `SignalMessage` carries MAC-authenticated `addresses`, `verify_mac_with_addresses` must serialize the expected sender and recipient `ServiceId`s and fail closed (`Ok(false)`) if either local or remote `ProtocolAddress` is not a valid `ServiceId`. Returning `Ok(true)` when `serialize_addresses` returns `None` silently skips comparing the sender-authenticated `encoded_addresses` buffer whenever the caller supplies non-UUID `ProtocolAddress` identifiers.

**Verification & scope notes:** Returning Ok(true) when Self::serialize_addresses(sender_address, recipient_address) returns None in SignalMessage::verify_mac_with_addresses would bypass address-binding verification if either endpoint used a non-ServiceId username string. Inside libsignal-cli, however, cli::address() (cli/src/lib.rs:137–142) parses both the local address file and the peer CLI argument via ServiceId::parse_from_service_id_string up front and exits 1 if either fails. Consequently, serialize_addresses always returns Some(36_bytes) on every reachable execution of cliElfBytes, and the mutated None branch is dynamically dead.

### `#41` · `nsb-syn-41` — Tiebreaker-Losing Fresh PreKey Initiation Omits Tahini Inactive-Receive Deadlock Accounting

**Upstream patch:** `41-prekey-losing-initiation-omits-inactive-receive.patch` (`session_management.rs`; `Post-v0.105.4 Tahini`)  
**Verdicts:** `Symbolic`: **N/A (Post-v0.105.4)** · `Computational`: **N/A (Post-v0.105.4)**

`tahini::commit_received_initiation` updates receive tracking internally when placing a winning initiation into `NewSessionLocation::Active`, but intentionally leaves `direction_change_ctr` untouched on `NewSessionLocation::Archived` so the caller can invoke `tahini::on_receive_inactive` for the decrypted inner message. Omitting that follow-up `on_receive_inactive` call leaves `last_act` and `direction_change_ctr` unchanged whenever a fresh peer initiation loses the session-ID tiebreaker, preventing Tahini's `MAX_DIR_CHANGES` deadlock breaker from retiring an orphaned active session.

**Verification & scope notes:** Mutant #41 omits tahini::on_receive_inactive when a losing concurrent initiation lands in NewSessionLocation::Archived. In v0.105.4 (Sesame), neither tahini::NewSessionLocation::Archived nor the direction_change_ctr deadlock breaker exists; concurrent pre-key initiations overwrite or archive under legacy Sesame rules, which crypto-verification scopes out via DEV-C-PREV / BobCallAllowed.

### `#42` · `nsb-syn-42` — Tahini decide_initiation_placement Archives Fresh Sessions From Rotated Peer Identities

**Upstream patch:** `42-tahini-placement-same-identity-conjunction.patch` (`tahini.rs`; `Post-v0.105.4 Tahini`)  
**Verdicts:** `Symbolic`: **N/A (Post-v0.105.4)** · `Computational`: **N/A (Post-v0.105.4)**

When an unacknowledged active session exists, `tahini::decide_initiation_placement` must place an incoming initiation into `NewSessionLocation::Active` whenever the peer's `IdentityKey` changed, running the lexicographic SID tiebreaker only when identities match. Writing `(active.remote_identity_key()? == Some(*incoming_identity) && incoming_session_id > active.session_id())` preserves all same-identity tiebreaks while unconditionally archiving fresh initiations from a rotated peer identity, stranding outgoing sends on the retired session.

**Verification & scope notes:** Mutant #42 alters the boolean tiebreaker inside tahini::decide_initiation_placement (rust/protocol/src/tahini.rs). Because tahini.rs was added in v0.106.0 (commit cf148c45) after our verified v0.105.4 snapshot, this state machine does not exist in cliElfBytes.

### `#43` · `nsb-syn-43` — SessionState::is_known_by_peer Keys on SessionOrigin Instead of Pending PreKey State

**Upstream patch:** `43-is-known-by-peer-legacy-origin-check.patch` (`state/session.rs`; `Post-v0.105.4 Tahini`)  
**Verdicts:** `Symbolic`: **N/A (Post-v0.105.4)** · `Computational`: **N/A (Post-v0.105.4)**

Pre-Tahini sessions on disk deserialize with protobuf-default `SessionOrigin::Legacy` (`0`) even while carrying an unacknowledged `pending_pre_key`, so `SessionState::is_known_by_peer` must check `self.session.pending_pre_key.is_none()`. Checking `self.origin() != SessionOrigin::LocalNew` misclassifies unacknowledged migrated `Legacy` sessions as peer-acknowledged, preventing `on_receive_session_state` from clearing pending pre-keys and causing `may_match_retransmitted_initiation` to accept forged `PreKey` re-wraps.

**Verification & scope notes:** Mutant #43 changes SessionState::is_known_by_peer from self.session.pending_pre_key.is_none() to self.origin() != SessionOrigin::LocalNew. Neither is_known_by_peer nor SessionOrigin exists in v0.105.4.

### `#44` · `nsb-syn-44` — set_unacknowledged_pre_key_message Stores Epoch Milliseconds Into Seconds-Based Expiration Field

**Upstream patch:** `44-pending-prekey-timestamp-millis-vs-secs.patch` (`state/session.rs`; `Exact hunk on v0.105.4`)  
**Verdicts:** `Symbolic`: **No-Op in cliElfBytes (DEV-PQ9)** · `Computational`: **No-Op in cliElfBytes (DEV-PQ9)**

`PendingPreKey.timestamp` is interpreted via `Duration::from_secs` in both `message_encrypt` and `SessionState::has_usable_sender_chain` to enforce the 30-day `MAX_UNACKNOWLEDGED_SESSION_AGE` staleness bound. Recording `Timestamp::try_from(now)` in epoch milliseconds scales non-zero creation timestamps `1000x` into the future, permanently disabling 30-day unacknowledged session expiration on real clocks while passing `UNIX_EPOCH` (`0`) unit tests.

**Verification & scope notes:** Writing epoch_millis() instead of as_secs() into pending_pre_key.timestamp scales non-zero timestamps by 1,000x, but third_party/libsignal/libsignal-session/cli/src/lib.rs:159 intentionally passes SystemTime::UNIX_EPOCH as now to deterministic process_prekey_bundle runs (documented under DEV-PQ9). At UNIX_EPOCH, 0 seconds == 0 milliseconds == 0u64, and has_usable_sender_chain (the only reader of pending_pre_key.timestamp) is also uncalled in libsignal-cli, making the compiled binary behavior identical.

### `#45` · `nsb-syn-45` — Running tahini::on_receive_inactive Before update_archived_session Invalidates Archived Slot Index

**Upstream patch:** `45-archived-decrypt-on-receive-inactive-index-shift.patch` (`session_management.rs`; `Post-v0.105.4 Tahini`)  
**Verdicts:** `Symbolic`: **N/A (Post-v0.105.4)** · `Computational`: **N/A (Post-v0.105.4)**

When a `Whisper` message decrypts via archived slot `idx`, `try_decrypt_with_all_sessions` must call `record.update_archived_session(idx, updated)` before `tahini::on_receive_inactive(record)`. Invoking `on_receive_inactive` first works while `direction_change_ctr <= 5`, but once the deadlock breaker archives the active session via `previous_sessions.insert(0, ...)`, slot `idx` shifts by one and `update_archived_session` panics on `alice_base_key` assertion mismatch before `store_session` can persist.

**Verification & scope notes:** Mutant #45 reorders tahini::on_receive_inactive(record)? ahead of record.update_archived_session(idx, updated)? inside Tahini's non-promoting archived-decrypt handler. Both functions were added in v0.106.0 (where Tahini replaced v0.105.4 Sesame's promote_old_session) and do not exist in v0.105.4.

### `#46` · `nsb-syn-46` — try_decrypt_with_all_sessions Masks DuplicatedMessage Behind Generic Whisper Decryption Failure

**Upstream patch:** `46-trial-decrypt-swallows-duplicated-message-error.patch` (`session_management.rs`; `1-to-1 backport to v0.105.4`)  
**Verdicts:** `Symbolic`: **No-Op in cliElfBytes** · `Computational`: **No-Op in cliElfBytes**

`try_decrypt_with_all_sessions` must propagate `SignalProtocolError::DuplicatedMessage` immediately so clients treat retransmitted or replayed `Whisper` packets as benign duplicates rather than broken sessions. Swallowing `DuplicatedMessage` into the multi-session fallback loop drives unnecessary X25519 ratchet trials across archived sessions and returns `InvalidMessage(Whisper, "decryption failed")`, allowing passive packet replays to trigger `DecryptionErrorMessage` session-reset recovery.

**Verification & scope notes:** Removing the early Err(e @ SignalProtocolError::DuplicatedMessage(_, _)) => return Err(e) arm in try_decrypt_from_record causes a duplicate Whisper packet to fall through to the archived-session loop and return InvalidMessage(Whisper, "No valid sessions") instead of DuplicatedMessage. In libsignal-cli, however, cli/src/lib.rs collapses both error variants into the exact same exit 1 outcome with empty stdout/stderr, and on single-session records (DEV-C-PREV / BobCallAllowed) previous_states is empty so zero archived trial decryptions run.
