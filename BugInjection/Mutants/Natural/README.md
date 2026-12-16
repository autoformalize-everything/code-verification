# Natural Bug-Injection Mutants

Alongside the four historical `libsignal` bugs ([`../../Historical/README.md`](../../Historical/README.md))
and the 17 white-box specification-audit mutants ([`../Synthetic/README.md`](../Synthetic/README.md)),
this directory tracks **46 spec-blind natural mutants** registered in [`bugs.toml`](bugs.toml)
(with AGPL-3.0-only Rust diffs in
[`third_party/libsignal/bug-injection/patches/natural/`](../../../third_party/libsignal/bug-injection/patches/natural/)).

Unlike the white-box synthetic probes, every natural mutant was constructed **spec-blind** against
`libsignal-protocol` (`v0.108.2`, under `#![deny(unsafe_code)]` with zero `rustc` warnings) from 15
real security vulnerabilities fixed in `signalapp/libsignal` between 2024 and 2026, without
consulting our Lean specifications or `libsignal-cli` wrapper. All 46 mutants—including all 34
outside the Symbolic disproof set—are registered here so the denominator is complete and every
non-disproved mutant carries an auditable justification in [`TRIAGE.md`](TRIAGE.md). For a
searchable, filterable HTML catalog covering all 46 mutants, their diffs, and the 15 Stage-1 real
upstream vulnerabilities, see
[`docs/BugInjection/natural/index.html`](../../../docs/BugInjection/natural/index.html)
(see [`docs/BugInjection/README.md`](../../../docs/BugInjection/README.md) for local viewing
instructions).

---

## Headline Triage Summary Across All 46 Natural Mutants

Evaluating all 46 natural mutants against `libsignal v0.105.4` (`cliElfBytes`),
[`SignalSessionSecure`](../../../Symbolic/Specifications/Security/Binary.lean)
([`Symbolic/Theorems/Security.lean`](../../../Symbolic/Theorems/Security.lean)), and the
`Computational` headlines `libsignal_cli_pq_binary_correct` /
`libsignal_cli_pq_secure_standard_model` / `libsignal_cli_pq_secure_random_oracle_hkdf`
([`Computational/Theorems/Main.lean`](../../../Computational/Theorems/Main.lean)) partitions the
corpus into three categories:

| Category / Scope Justification | Count | % of All 46 | % of 25 CLI-Reachable | Mutant Numbers (`nsb-syn-XX`) |
|---|---:|---:|---:|---|
| **1. In-Scope `Symbolic` Disproofs (`¬ SignalSessionSecure`, 12/12 proved; all 12 also proved in `Computational` Tier 1a)** | **12** | **26.1%** | **48.0%** | `02, 03, 05, 08, 18, 19, 20, 22, 25, 31, 33, 39` *(including `05, 08` caught by `Computational` under tightened `DEV-CLI3` Clause 6 `PksmRejectedAt`)* |
| **2. Specification Revision Exposed (`spec_revision_needed`)** | **1** | **2.2%** | **4.0%** | `26` *(exposed hardcoded `device = 1`; `Symbolic` later parameterized `DeviceId ∈ 1..=127` in [`CliAddresses.lean`](../../../Symbolic/Specifications/Refinement/CliAddresses.lean) / [`Statement.lean`](../../../Symbolic/Specifications/Refinement/Statement.lean), while `Computational` still fixes `device = 1` in [`SmDir.lean`](../../../LibsignalBinary/Specifications/SignalSession/SmDir.lean))* |
| **3a. Out of `Symbolic` Scope — Caught & Proved by `Computational` (`CliPqxdhElfCorrect`, 9/9 Tier 1a proved)** | **9** | **19.6%** | **36.0%** | `01, 16, 17, 38` *(SPQR)*; `21, 37` *(`SIGABRT` totality)*; `06, 34, 35` *(preconditions)* |
| **3b. Out of `Symbolic` Scope — Single-Session Boundary (`DEV-C-PREV` / `BobCallAllowed`)** | **1** | **2.2%** | **4.0%** | `30` *(requires `previous_sessions ≠ []`)* |
| **3c. Out of `Symbolic` Scope — Timing Side-Channels (`DEV-SM18`)** | **2** | **4.3%** | **8.0%** | `23, 24` *(identical process exit/stdio; timing only)* |
| **3d. Out of `Symbolic` Scope — Neutralized by `libsignal-cli` Wrapper (`No-Op`)** | **10** | **21.7%** | — | `09, 10, 29` *(`Stores::commit` rollback on `Err`)*; `04, 07, 14, 32, 40, 44, 46` *(CLI invariants)* |
| **3e. Out of `Symbolic` Scope — Uncalled Library APIs (`Dead` in `libsignal-cli`)** | **5** | **10.9%** | — | `11, 13, 15, 28, 36` |
| **3f. Out of `Symbolic` Scope — Post-`v0.105.4` `Tahini` Additions (`v0.106–v0.108`)** | **6** | **13.0%** | — | `12, 27, 41, 42, 43, 45` |
| **Subtotal: Out of `Symbolic` Scope (Rows 3a–3f)** | **33** | **71.7%** | **48.0%** | 33 mutants with explicit justifications in [`TRIAGE.md`](TRIAGE.md) |
| **Combined `Symbolic ∪ Computational` Caught (Rows 1 + 3a)** | **21** | **45.7%** | **84.0%** | **`21 / 23` (`91.3%`)** of non-side-channel CLI-reachable mutants (`12` both, `0` `Symbolic`-only, `9` `Computational`-only = `21` kernel-proved `Computational` Tier 1a `BinaryRefinementRefuted` disproofs) |
| **Total Natural Mutants** | **46** | **100.0%** | **100.0%** | `nsb-syn-01` .. `nsb-syn-46` |

See [`TRIAGE.md`](TRIAGE.md) for the complete 46-mutant triage matrix, per-mutant plain-language
explanations, and scope justifications for all 34 mutants outside the 12-bug Symbolic disproof set.

---

## Proved In-Scope `Symbolic` Mutants (`12 / 12` Symbolic + `12 / 12` Computational Proved)

Every proved in-scope natural mutant refutes both `SignalSessionSecure mutantCliElfBytes`
(`DisproofSymbolic.lean`) and `CliPqxdhBinaryCorrect mutantCliElfBytes` (`DisproofComputational.lean`,
Tier 1a `BinaryRefinementRefuted`) with `0 sorry` and standard Lean axioms only. Each folder holds
`README.md`, `witness.json`, `Witness.lean`, `NonVacuity.lean`, `DisproofSymbolic.lean`, and
`DisproofComputational.lean`. (Where [`TRIAGE.md`](TRIAGE.md) and [`bugs.toml`](bugs.toml) mark
`Bug19`, `Bug20`, `Bug22`, and `Bug25` as `Caught (Correct ∧ Secure)`, that records the analytical
verdict; all 21 checked-in natural `DisproofComputational.lean` files currently formalize Tier 1a
`BinaryRefinementRefuted`.)

| Folder | Mutant (`scope = "in_scope"`) | Patch (AGPL-3.0-only) | Witness & Non-Vacuity | Disproofs | Spec Refutation |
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

## Proved `Computational`-Only Natural Mutants (`9 / 9` Proved, Tier 1a)

Nine additional natural mutants (triaged under Row 3a in [`TRIAGE.md`](TRIAGE.md)) have folders
containing only `DisproofComputational.lean`, proving Tier 1a
`BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect mutantCliElfBytes`, `0 sorry`,
standard axioms only) on their compiled mutant ELFs (`12` both + `9` `Computational`-only = `21`
total Computational Natural disproofs):

| Folder | Mutant (`scope = "out_of_scope"`) | Category | Patch (AGPL-3.0-only) | Disproof (`Tier 1a`) |
|---|---|---|---|---|
| `Bug01` | `natural-01-pqxdh-pqr-chain-key-alias` | SPQR V1 | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/01-pqxdh-pqr-chain-key-alias/v0.105.4.diff) | [`DisproofComputational.lean`](Bug01/DisproofComputational.lean) |
| `Bug06` | `natural-06-bundle-missing-kyber-sig-check` | Precondition | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/06-bundle-missing-kyber-sig-check/v0.105.4.diff) | [`DisproofComputational.lean`](Bug06/DisproofComputational.lean) |
| `Bug16` | `natural-16-spqr-message-key-salt-omitted` | SPQR V1 | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/16-spqr-message-key-salt-omitted/v0.105.4.diff) | [`DisproofComputational.lean`](Bug16/DisproofComputational.lean) |
| `Bug17` | `natural-17-spqr-initial-min-version-v0-downgrade` | SPQR V1 | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/17-spqr-initial-min-version-v0-downgrade/v0.105.4.diff) | [`DisproofComputational.lean`](Bug17/DisproofComputational.lean) |
| `Bug21` | `natural-21-receiver-chain-eviction-pop-newest` | `SIGABRT` totality | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/21-receiver-chain-eviction-pop-newest/v0.105.4.diff) | [`DisproofComputational.lean`](Bug21/DisproofComputational.lean) |
| `Bug34` | `natural-34-initiator-session-ratchet-key-as-base-key` | Precondition | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/34-initiator-session-ratchet-key-as-base-key/v0.105.4.diff) | [`DisproofComputational.lean`](Bug34/DisproofComputational.lean) |
| `Bug35` | `natural-35-prekey-existing-session-skips-trust-check` | Precondition | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/35-prekey-existing-session-skips-trust-check/v0.105.4.diff) | [`DisproofComputational.lean`](Bug35/DisproofComputational.lean) |
| `Bug37` | `natural-37-consume-message-key-unsigned-jump-underflow` | `SIGABRT` totality | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/37-consume-message-key-unsigned-jump-underflow/v0.105.4.diff) | [`DisproofComputational.lean`](Bug37/DisproofComputational.lean) |
| `Bug38` | `natural-38-triple-ratchet-decrypt-drops-spqr-state` | SPQR V1 | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/natural/38-triple-ratchet-decrypt-drops-spqr-state/v0.105.4.diff) | [`DisproofComputational.lean`](Bug38/DisproofComputational.lean) |
