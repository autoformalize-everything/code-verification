# Historical `libsignal` Bugs (Cheval et al. 2026 & CV2F★ CCS '26)

This directory contains all four historical `libsignal` implementation vulnerabilities registered in
[`bugs.toml`](bugs.toml): the two bugs reported by Cheval, Jacomme, and Richards (2026) and the two
Unknown Key-Share (UKS) authentication bugs reported in *CV2F★* (Blanchet, Fromherz, Jacomme, Lipp,
and Mera, ACM CCS '26, [`hal-05741445`](https://hal.science/hal-05741445)). All four disproofs
are kernel-checked with `0 sorry` and standard Lean axioms only (`propext`, `Classical.choice`,
`Quot.sound`) on both the symbolic side (`DisproofSymbolic.lean`, proving
`¬ SignalSessionSecure mutantCliElfBytes`) and the computational side (`DisproofComputational.lean`,
proving Tier 1a `BinaryRefinementRefuted mutantCliElfBytes` =
`¬ CliPqxdhBinaryCorrect mutantCliElfBytes`). We
reintroduce each bug by reverting its upstream Signal fix commit on `libsignal v0.105.4` (patches in
[`third_party/libsignal/bug-injection/patches/historical/`](../../third_party/libsignal/bug-injection/patches/historical/))
and compiling the buggy `libsignal-cli` AArch64 ELF binary.

For standalone interactive HTML walkthroughs of all four proved historical vulnerabilities
(the 2 Cheval et al. 2026 disproofs and the 2 CV2F★ CCS '26 UKS disproofs)
with ported Rust diffs, CLI attack traces, and specification diagrams, see the
**[Historical Bugs HTML Catalog](../../docs/BugInjection/historical/index.html)**
([`SmallSubgroup`](../../docs/BugInjection/historical/small-subgroup.html) ·
[`WeakState`](../../docs/BugInjection/historical/weak-state.html) ·
[`WrongReceiverUks`](../../docs/BugInjection/historical/wrong-receiver-uks.html) ·
[`WrongSenderUks`](../../docs/BugInjection/historical/wrong-sender-uks.html)).

## Index (`4 / 4` Symbolic + `4 / 4` Computational Proved)

| Folder | Bug ID (upstream fix) | Patch (AGPL) | Witness & Non-Vacuity | Disproofs | Spec Refutation | Binary Proof |
|---|---|---|---|---|---|---|
| [`SmallSubgroup`](SmallSubgroup/README.md) | `cheval26-small-subgroup` (`5293caa6`) | [`v0.105.4.diff`](../../third_party/libsignal/bug-injection/patches/historical/cheval26-small-subgroup/v0.105.4.diff)<br>[`upstream-5293caa6….diff`](../../third_party/libsignal/bug-injection/patches/historical/cheval26-small-subgroup/upstream-5293caa6cad81566b80f3c3731857bedaa78737b.diff) | [`witness.json`](SmallSubgroup/witness.json)<br>[`Witness.lean`](SmallSubgroup/Witness.lean)<br>[`NonVacuity.lean`](SmallSubgroup/NonVacuity.lean) | [`DisproofSymbolic.lean`](SmallSubgroup/DisproofSymbolic.lean)<br>[`DisproofComputational.lean`](SmallSubgroup/DisproofComputational.lean) | [`RealDisproof.lean`](../Proofs/Spec/Cheval26SmallSubgroupHighBitComp443/RealDisproof.lean) | [`Cheval26SmallSubgroupHighBitCli.lean`](../Proofs/Binary/Cheval26SmallSubgroupHighBitCli.lean)<br>[`SmallSubgroup/`](../Proofs/Binary/SmallSubgroup/) |
| [`WeakState`](WeakState/README.md) | `cheval26-weak-state` (`cd361186`) | [`v0.105.4.diff`](../../third_party/libsignal/bug-injection/patches/historical/cheval26-weak-state/v0.105.4.diff)<br>[`upstream-cd361186….diff`](../../third_party/libsignal/bug-injection/patches/historical/cheval26-weak-state/upstream-cd361186fba60c83186262d91b03af608fb8c7c3.diff) | [`witness.json`](WeakState/witness.json)<br>[`Witness.lean`](WeakState/Witness.lean)<br>[`NonVacuity.lean`](WeakState/NonVacuity.lean) | [`DisproofSymbolic.lean`](WeakState/DisproofSymbolic.lean)<br>[`DisproofComputational.lean`](WeakState/DisproofComputational.lean) | [`RealBsc.lean`](../Proofs/Spec/Cheval26WeakStateIdx1/RealBsc.lean) | [`Cheval26WeakStateIdx1Cli.lean`](../Proofs/Binary/Cheval26WeakStateIdx1Cli.lean)<br>[`WeakState/`](../Proofs/Binary/WeakState/) |
| [`WrongReceiverUks`](WrongReceiverUks/README.md) | `cv2fstar26-wrong-receiver-uks` ([`98794de7`](https://github.com/signalapp/libsignal/commit/98794de745091d678d2d1e72988eda3903e73e90)) | [`v0.105.4.diff`](../../third_party/libsignal/bug-injection/patches/historical/cv2fstar26-wrong-receiver-uks/v0.105.4.diff) | [`witness.json`](WrongReceiverUks/witness.json)<br>[`Witness.lean`](WrongReceiverUks/Witness.lean)<br>[`NonVacuity.lean`](WrongReceiverUks/NonVacuity.lean) | [`DisproofSymbolic.lean`](WrongReceiverUks/DisproofSymbolic.lean)<br>[`DisproofComputational.lean`](WrongReceiverUks/DisproofComputational.lean) | [`Top.lean`](../Proofs/Spec/Cv2fstar26WrongReceiverUks/Top.lean) | [`Cv2fstar26WrongReceiverUksCli.lean`](../Proofs/Binary/Cv2fstar26WrongReceiverUksCli.lean)<br>[`WrongReceiverUks/`](../Proofs/Binary/WrongReceiverUks/) |
| [`WrongSenderUks`](WrongSenderUks/README.md) | `cv2fstar26-wrong-sender-uks` ([`81afdfe2`](https://github.com/signalapp/libsignal/commit/81afdfe2fa581edf74b1f7bc4e477d938071b613)) | [`v0.105.4.diff`](../../third_party/libsignal/bug-injection/patches/historical/cv2fstar26-wrong-sender-uks/v0.105.4.diff) | [`witness.json`](WrongSenderUks/witness.json)<br>[`Witness.lean`](WrongSenderUks/Witness.lean)<br>[`NonVacuity.lean`](WrongSenderUks/NonVacuity.lean) | [`DisproofSymbolic.lean`](WrongSenderUks/DisproofSymbolic.lean)<br>[`DisproofComputational.lean`](WrongSenderUks/DisproofComputational.lean) | [`Top.lean`](../Proofs/Spec/Cv2fstar26WrongSenderUks/Top.lean) | [`Cv2fstar26WrongSenderUksCli.lean`](../Proofs/Binary/Cv2fstar26WrongSenderUksCli.lean)<br>[`WrongSenderUks/`](../Proofs/Binary/WrongSenderUks/) |

## Plain-Language Descriptions

### 1. [`SmallSubgroup`](SmallSubgroup/README.md) — Non-Canonical Curve25519 Base Keys (Cheval et al. §3.2.2)

When Alice initiates a PQXDH handshake, her `PreKeySignalMessage` carries a 32-byte Curve25519
ephemeral public key (`base_key`) that `libsignal` uses both to compute X25519 Diffie-Hellman
shared secrets and as the session identifier for replay tracking. However, X25519 silently ignores
the most-significant bit (bit 255) and clears Curve25519's cofactor-8 torsion subgroup, so multiple
distinct 32-byte encodings yield the exact same shared secrets.

Prior to upstream fix `5293caa6cad8`, `pqxdh_accept` did not check that `base_key` was canonical
and torsion-free. In our 3-call witness trace ([`SmallSubgroup/witness.json`](SmallSubgroup/witness.json)),
Alice runs `init` and `send`, an active network attacker flips bit 255 on `base_key` (producing an
out-of-range encoding `>= 2^255 - 19`), and Bob runs `recv`. Clean `libsignal v0.105.4` rejects
the handshake (`exit = 1`), whereas the mutant accepts (`exit = 0`) and decrypts Alice's message.
Our Lean disproof shows that no symbolic execution or collision excuse in `SignalSessionSecure`
can explain Bob accepting a non-canonical base key (the specification-level refutation), and that stepping the mutant AArch64
ELF reproduces the trace (the binary execution proof).

### 2. [`WeakState`](WeakState/README.md) — Older-Session Fallback Persists Unconfirmed State (Cheval et al. §3.2.1)

When Bob receives a `PreKeySignalMessage` carrying an unfamiliar `base_key`, `libsignal` constructs
a candidate session from the outer PQXDH header and tries to decrypt the inner `SignalMessage`
under that new session. Prior to upstream fix `cd361186fba6`, if decryption failed on the new
session, `libsignal` fell back to trial-decrypting the inner message against Bob's older sessions
while leaving the newly created, unconfirmed ("weak") session state persisted in Bob's session
record—trapping Bob's medium-term signed pre-key in storage even though the new handshake was never
authenticated.

In our 7-call witness trace ([`WeakState/witness.json`](WeakState/witness.json)), Alice establishes
session S1 and sends two PreKey messages; Bob receives the second first, caching the skipped key
for counter `0` in S1. Alice clears her session, starts a fresh session S2, and sends an S2 PreKey
message. An active attacker then splices S2's outer PQXDH header onto Alice's first S1 inner
ciphertext and delivers it to Bob. Clean `libsignal v0.105.4` rejects (`exit = 1`), whereas the
mutant falls back to S1's cached skipped key, accepts (`exit = 0`), and commits the unconfirmed S2
state. Our Lean disproof combines the machine-free specification refutation (under `PathFaithfulAt`, an
unknown `base_key` can only run `bobStart`, whose MAC check fails under S2's keys) with the 7-call
mutant ELF execution proof.

### 3. [`WrongReceiverUks`](WrongReceiverUks/README.md) — Wrong-Receiver UKS: Omitted Recipient Address Binding (CV2F★ §5.4.1)

Before `libsignal v0.91.0` (upstream fix `98794de745091d678d2d1e72988eda3903e73e90`), the inner `SignalMessage` of a
`PreKeySignalMessage` did not include the recipient's `(ServiceId, DeviceId)` address under the
message MAC, enabling a wrong-receiver Unknown Key-Share (UKS) attack even under a trusted server.
Reverting `98794de7` omits protobuf field 6 (`addresses`) on send and skips endpoint verification
in `verify_mac_with_addresses`.

In our 2-call witness trace ([`WrongReceiverUks/witness.json`](WrongReceiverUks/witness.json)),
Alice runs `init` and `send`, emitting a 1758-byte `PreKeySignalMessage` without field 6 (vs. 1796
bytes in clean `libsignal v0.105.4`), violating `SignalSessionSecure`'s send-side `GhostWFKeygen`
36-byte address-binding invariant. Our Lean disproof combines the machine-free specification
refutation (`Proofs/Spec/Cv2fstar26WrongReceiverUks/Top.lean`) with the 0-hook direct-ELF execution
proof (`Proofs/Binary/WrongReceiverUks/`, stepping `keygen` + `init` + `send`) and kernel-checked
`CoinsFreshKeygen` (`0 sorry`, standard axioms only). (Catching a receive-only omission of
`verify_mac_with_addresses` would require extending `SignalSessionSecure` to ≥3 parties.)

### 4. [`WrongSenderUks`](WrongSenderUks/README.md) — Wrong-Sender UKS: Omitted Sender Address Binding (CV2F★ §5.4.2)

Upstream commit `98794de745091d678d2d1e72988eda3903e73e90` bound only the recipient's 18-byte address in protobuf field 6 of the
inner `SignalMessage`, leaving non-Sealed-Sender messages vulnerable to a malicious-server
wrong-sender UKS attack until commit `81afdfe2fa581edf74b1f7bc4e477d938071b613` generalized field 6 to 36-byte `addresses`
(`sender || recipient`). Reverting `81afdfe2` restores the intermediate recipient-only behavior.

In our 2-call witness trace ([`WrongSenderUks/witness.json`](WrongSenderUks/witness.json)),
Alice runs `init` and `send`, emitting a 1778-byte `PreKeySignalMessage` carrying only the 18-byte
recipient address in field 6 (vs. 1796 bytes in clean `libsignal v0.105.4`), violating
`SignalSessionSecure`'s send-side `GhostWFKeygen` 36-byte address-binding invariant. Our Lean
disproof combines the machine-free specification refutation
(`Proofs/Spec/Cv2fstar26WrongSenderUks/Top.lean`) with the 0-hook direct-ELF execution proof
(`Proofs/Binary/WrongSenderUks/`, stepping `keygen` + `init` + `send`) and kernel-checked
`CoinsFreshKeygen` (`0 sorry`, standard axioms only). (Catching a receive-only omission of
`verify_mac_with_addresses` would require extending `SignalSessionSecure` to ≥3 parties.)
