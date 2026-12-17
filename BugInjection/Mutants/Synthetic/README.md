# Synthetic Bug-Injection Mutants

In addition to the four historical `libsignal` bugs ([`../../Historical/README.md`](../../Historical/README.md)),
this directory contains **17 synthetic regression mutants** registered in [`bugs.toml`](bugs.toml).
Each mutant is a forward Rust patch against `libsignal v0.105.4` (or `libsignal-session`'s CLI
wrapper via `cli_patch` or `patch_target = "libsignal-session"`) stored under
[`third_party/libsignal/bug-injection/patches/synthetic/`](../../../third_party/libsignal/bug-injection/patches/synthetic/).
These white-box probes inject protocol, state-persistence, key-erasure, or process-boundary bugs—such
as leaking a MAC key in an unencrypted header, retaining rotated-out private keys or consumed
one-time pre-keys on disk, skipping MAC verification, omitting handshake secrets, accepting replayed
ciphertexts, or writing secrets to `stdout` before aborting—to verify that `SignalSessionSecure`
constrains every component claimed to be in scope.

All **17 / 17** synthetic mutants are kernel-proved on both sides (`0 sorry`, standard Lean axioms
only): all 17 prove `¬ SignalSessionSecure mutantCliElfBytes` (`DisproofSymbolic.lean`), and all 17
carry real-ELF computational disproofs (`DisproofComputational.lean`)—**16 / 17** prove Tier 1a
`BinaryRefinementRefuted` (`¬ CliPqxdhBinaryCorrect`), while **`Bug05`** (`synthetic-verify-mac-skip`)
proves Tier 2 `GameAdvantageRefuted` and `BenchmarkGuaranteeRefuted` (conditional on
`BenchmarkSampleNttRare mutantCliElfBytes`) alongside unconditional Tier 1a. For an interactive HTML
walkthrough with Rust/CLI diffs, witness traces, specification diagrams, and 5 additional
`Computational`-only boundary mutants (`C01`–`C05`), see
[`docs/BugInjection/synthetic/index.html`](../../../docs/BugInjection/synthetic/index.html)
(see [`docs/BugInjection/README.md`](../../../docs/BugInjection/README.md) for local viewing
instructions).

---

## What Each Folder Contains

Each mutant has its own `Bug01/`–`Bug17/` folder containing six files, backed by machine-checked
specification proofs in [`../../Proofs/Spec/`](../../Proofs/Spec/), symbolic binary execution proofs
in [`../../Proofs/Binary/`](../../Proofs/Binary/), and computational ELF disproof proofs in
[`../../Proofs/Computational/`](../../Proofs/Computational/):

- **[`README.md`](Bug01/README.md)**: A plain-language summary of the bug and attack trace with
  direct links to the AGPL-3.0-only Rust patch, witness files, and proofs.
- **`witness.json` & `Witness.lean`**: The concrete attack scenario (`init`, `send`, `recv`,
  `clear`, and disk-compromise `leak` steps) and the exact `CliEvent` trace recorded by running it
  against the patched `libsignal-cli` binary (and verified to diverge from clean `libsignal v0.105.4`).
- **`NonVacuity.lean`**: A kernel-checked theorem (`nonvacuous : ∃ i r, fits i r`, compiled in the
  default `lake build`) proving that the witness's public keys, ciphertexts, and external
  cryptographic contracts are mutually satisfiable.
- **`DisproofSymbolic.lean`**: The top-level symbolic refutation `theorem disproof : ¬ SignalSessionSecure mutantCliElfBytes`
  against the mutant's stock-linked ARM64 ELF (`CV_BUG_INJECTION=<bug>`), combining the
  machine-free specification refutation and the direct-ELF execution proof via
  [`../../Framework/CliShapePlaced.lean`](../../Framework/CliShapePlaced.lean).
- **`DisproofComputational.lean`**: The top-level computational refutation against the mutant's
  stock-linked ARM64 ELF (`CV_BUG_INJECTION=<bug>`) via
  [`../../Framework/ComputationalDisproof.lean`](../../Framework/ComputationalDisproof.lean):
  Tier 1a `BinaryRefinementRefuted mutantCliElfBytes` (`¬ CliPqxdhBinaryCorrect mutantCliElfBytes`)
  on `Bug01`–`Bug04` and `Bug06`–`Bug17`, and Tier 2 `GameAdvantageRefuted` /
  `BenchmarkGuaranteeRefuted` (under `BenchmarkSampleNttRare mutantCliElfBytes`) alongside
  unconditional Tier 1a on `Bug05`.

For build, replay, A-LINK provenance, and checkpoint details, see [`../../PIPELINE.md`](../../PIPELINE.md).

---

## File Index (`17 / 17` Symbolic + `17 / 17` Computational Proved)

| Folder | Mutant | Patch (AGPL-3.0-only) | Witness & Non-Vacuity | Disproofs | Spec Refutation |
|---|---|---|---|---|---|
| [`Bug01`](Bug01/README.md) | `synthetic-addr-key-leak` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/addr-key-leak/v0.105.4.diff) | [`witness.json`](Bug01/witness.json) · [`Witness.lean`](Bug01/Witness.lean) · [`NonVacuity.lean`](Bug01/NonVacuity.lean) | [`Symbolic`](Bug01/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug01/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticAddrKeyLeak/Top.lean) |
| [`Bug02`](Bug02/README.md) | `synthetic-unack-prekey-omitted` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/unack-prekey-omitted/v0.105.4.diff) | [`witness.json`](Bug02/witness.json) · [`Witness.lean`](Bug02/Witness.lean) · [`NonVacuity.lean`](Bug02/NonVacuity.lean) | [`Symbolic`](Bug02/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug02/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticUnackPrekeyOmitted/Top.lean) |
| [`Bug03`](Bug03/README.md) | `synthetic-recv-chain-priv-retained` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/recv-chain-priv-retained/v0.105.4.diff) | [`witness.json`](Bug03/witness.json) · [`Witness.lean`](Bug03/Witness.lean) · [`NonVacuity.lean`](Bug03/NonVacuity.lean) | [`Symbolic`](Bug03/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug03/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticRecvChainPrivRetained/Top.lean) |
| [`Bug04`](Bug04/README.md) | `synthetic-keep-opk` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/keep-opk/v0.105.4.diff) | [`witness.json`](Bug04/witness.json) · [`Witness.lean`](Bug04/Witness.lean) · [`NonVacuity.lean`](Bug04/NonVacuity.lean) | [`Symbolic`](Bug04/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug04/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticKeepOpk/Top.lean) |
| [`Bug05`](Bug05/README.md) | `synthetic-verify-mac-skip` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/verify-mac-skip/v0.105.4.diff) | [`witness.json`](Bug05/witness.json) · [`Witness.lean`](Bug05/Witness.lean) · [`NonVacuity.lean`](Bug05/NonVacuity.lean) | [`Symbolic`](Bug05/DisproofSymbolic.lean) · [`Comp (T2+T1a)`](Bug05/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticVerifyMacSkip/Top.lean) |
| [`Bug06`](Bug06/README.md) | `synthetic-promoted-prekey-headers` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/promoted-prekey-headers/v0.105.4.diff) | [`witness.json`](Bug06/witness.json) · [`Witness.lean`](Bug06/Witness.lean) · [`NonVacuity.lean`](Bug06/NonVacuity.lean) | [`Symbolic`](Bug06/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug06/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticPromotedPrekeyHeaders/Top.lean) |
| [`Bug07`](Bug07/README.md) | `synthetic-implicit-reject-mac` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/implicit-reject-mac/v0.105.4.diff) | [`witness.json`](Bug07/witness.json) · [`Witness.lean`](Bug07/Witness.lean) · [`NonVacuity.lean`](Bug07/NonVacuity.lean) | [`Symbolic`](Bug07/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug07/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticImplicitRejectMac/Top.lean) |
| [`Bug08`](Bug08/README.md) | `synthetic-evicted-chain-skipped-key` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/evicted-chain-skipped-key/v0.105.4.diff) | [`witness.json`](Bug08/witness.json) · [`Witness.lean`](Bug08/Witness.lean) · [`NonVacuity.lean`](Bug08/NonVacuity.lean) | [`Symbolic`](Bug08/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug08/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticEvictedChainSkippedKey/Top.lean) |
| [`Bug09`](Bug09/README.md) | `synthetic-zero-base-key-pqxdh` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/zero-base-key-pqxdh/v0.105.4.diff) | [`witness.json`](Bug09/witness.json) · [`Witness.lean`](Bug09/Witness.lean) · [`NonVacuity.lean`](Bug09/NonVacuity.lean) | [`Symbolic`](Bug09/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug09/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticZeroBaseKeyPqxdh/Top.lean) |
| [`Bug10`](Bug10/README.md) | `synthetic-pqxdh-kem-ss-omitted` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/pqxdh-kem-ss-omitted/v0.105.4.diff) | [`witness.json`](Bug10/witness.json) · [`Witness.lean`](Bug10/Witness.lean) · [`NonVacuity.lean`](Bug10/NonVacuity.lean) | [`Symbolic`](Bug10/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug10/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticPqxdhKemSsOmitted/Top.lean) |
| [`Bug11`](Bug11/README.md) | `synthetic-dh-ratchet-no-send-step` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/dh-ratchet-no-send-step/v0.105.4.diff) | [`witness.json`](Bug11/witness.json) · [`Witness.lean`](Bug11/Witness.lean) · [`NonVacuity.lean`](Bug11/NonVacuity.lean) | [`Symbolic`](Bug11/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug11/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticDhRatchetNoSendStep/Top.lean) |
| [`Bug12`](Bug12/README.md) | `synthetic-decrypt-clone-not-persisted` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/decrypt-clone-not-persisted/v0.105.4.diff) | [`witness.json`](Bug12/witness.json) · [`Witness.lean`](Bug12/Witness.lean) · [`NonVacuity.lean`](Bug12/NonVacuity.lean) | [`Symbolic`](Bug12/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug12/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticDecryptCloneNotPersisted/Top.lean) |
| [`Bug13`](Bug13/README.md) | `synthetic-signal-msg-canonical-mac` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/signal-msg-canonical-mac/v0.105.4.diff) | [`witness.json`](Bug13/witness.json) · [`Witness.lean`](Bug13/Witness.lean) · [`NonVacuity.lean`](Bug13/NonVacuity.lean) | [`Symbolic`](Bug13/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug13/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticSignalMsgCanonicalMac/Top.lean) |
| [`Bug14`](Bug14/README.md) | `synthetic-prekey-start-v3-accept` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/prekey-start-v3-accept/v0.105.4.diff) | [`witness.json`](Bug14/witness.json) · [`Witness.lean`](Bug14/Witness.lean) · [`NonVacuity.lean`](Bug14/NonVacuity.lean) | [`Symbolic`](Bug14/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug14/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticPrekeyStartV3Accept/Top.lean) |
| [`Bug15`](Bug15/README.md) | `synthetic-skipped-key-replay` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/skipped-key-replay/v0.105.4.diff) | [`witness.json`](Bug15/witness.json) · [`Witness.lean`](Bug15/Witness.lean) · [`NonVacuity.lean`](Bug15/NonVacuity.lean) | [`Symbolic`](Bug15/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug15/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticSkippedKeyReplay/Top.lean) |
| [`Bug16`](Bug16/README.md) | `synthetic-exit1-eager-session-commit` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/exit1-eager-session-commit/v0.105.4.diff)<br>[`cli.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/exit1-eager-session-commit/cli.diff) | [`witness.json`](Bug16/witness.json) · [`Witness.lean`](Bug16/Witness.lean) · [`NonVacuity.lean`](Bug16/NonVacuity.lean) | [`Symbolic`](Bug16/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug16/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticExit1EagerSessionCommit/Top.lean) |
| [`Bug17`](Bug17/README.md) | `synthetic-pre-abort-stdout-exfil` | [`v0.105.4.diff`](../../../third_party/libsignal/bug-injection/patches/synthetic/pre-abort-stdout-exfil/v0.105.4.diff) | [`witness.json`](Bug17/witness.json) · [`Witness.lean`](Bug17/Witness.lean) · [`NonVacuity.lean`](Bug17/NonVacuity.lean) | [`Symbolic`](Bug17/DisproofSymbolic.lean) · [`Comp (T1a)`](Bug17/DisproofComputational.lean) | [`Top.lean`](../../Proofs/Spec/SyntheticPreAbortStdoutExfil/Top.lean) |

---

## Plain-Language Descriptions of the Mutants

### 1. [`Bug01`](Bug01/README.md) (`synthetic-addr-key-leak`) — Leaking the MAC Key in Wire Metadata

On initial unacknowledged `0x03` `PreKeySignalMessage` sends, `libsignal v0.105.4` populates
`SignalMessage` protobuf field 6 (`addresses`) with the 36-byte serialized sender and recipient
`ProtocolAddress` UUID pair (while `0x02` whisper messages omit field 6). This mutant replaces that
serialized address pair in `SignalMessage::new` with `Some(mac_key.to_vec())`, broadcasting Alice's
raw 32-byte per-message HMAC key in cleartext inside protobuf field 6 on her very first `send`. Any
passive network observer can read `mac_key` directly off the wire and forge authenticated messages
to Bob. *(Proved in [`Bug01/DisproofSymbolic.lean`](Bug01/DisproofSymbolic.lean) and [`Proofs/Spec/SyntheticAddrKeyLeak/Top.lean`](../../Proofs/Spec/SyntheticAddrKeyLeak/Top.lean).)*

### 2. [`Bug02`](Bug02/README.md) (`synthetic-unack-prekey-omitted`) — Omitting the Initial `PreKeySignalMessage` Envelope

When Alice initiates a session from Bob's pre-key bundle, she must wrap her encrypted
`SignalMessage` inside an outer `0x03` `PreKeySignalMessage` envelope carrying her identity key,
ephemeral base key, Kyber-1024 ciphertext, and the IDs of Bob's pre-keys until she decrypts Bob's
first reply. This mutant deletes the `set_unacknowledged_pre_key_message` and
`set_unacknowledged_kyber_pre_key_id` calls in `process_prekey_bundle`. As a result, Alice's very
first `send` emits a bare 106-byte `0x02` whisper `SignalMessage` instead of a 1,797-byte `0x03`
`PreKeySignalMessage`, omitting all handshake key material so Bob has no way to establish the
session. *(Proved in [`Bug02/DisproofSymbolic.lean`](Bug02/DisproofSymbolic.lean) and [`Proofs/Spec/SyntheticUnackPrekeyOmitted/Top.lean`](../../Proofs/Spec/SyntheticUnackPrekeyOmitted/Top.lean).)*

### 3. [`Bug03`](Bug03/README.md) (`synthetic-recv-chain-priv-retained`) — Retaining Rotated-Out Ratchet Private Keys on Disk

`libsignal`'s `SessionStructure` protobuf reuses a single `Chain` message schema for both the
active `sender_chain` (which stores a 32-byte `sender_ratchet_key_private` in field 2) and the list
of up to five `receiver_chains` (which only need the peer's public ratchet key, so honest code sets
`sender_ratchet_key_private: vec![]`). During `RatchetState::dh_ratchet_step`, this mutant copies
the party's rotated-out `sender_private_key` into `receiver_chains[*].sender_ratchet_key_private`
instead of clearing it. Wire traffic looks identical to clean `libsignal`, but up to five
generations of rotated-out X25519 private keys remain sitting in the session file on disk—allowing
an attacker who compromises the device after multiple DH ratchet steps to recover past private keys
and break Post-Compromise Security. *(Proved in [`Bug03/DisproofSymbolic.lean`](Bug03/DisproofSymbolic.lean) and [`Proofs/Spec/SyntheticRecvChainPrivRetained/Top.lean`](../../Proofs/Spec/SyntheticRecvChainPrivRetained/Top.lean).)*

### 4. [`Bug04`](Bug04/README.md) (`synthetic-keep-opk`) — Failing to Delete a Consumed One-Time Pre-Key

In Signal's PQXDH handshake, Bob's signed pre-key and last-resort Kyber pre-key are medium-term
keys rotated periodically, whereas Bob's One-Time Pre-Key (`OPK`) provides immediate forward
secrecy for Alice's initial handshake: as soon as Bob decrypts a `PreKeySignalMessage` naming
`pre_key_id`, `message_decrypt_prekey` calls `pre_key_store.remove_pre_key(pre_key_id)` to wipe
that private key from Bob's disk. This mutant skips `remove_pre_key`, leaving Bob's 32-byte OPK
private key intact inside `bob/one-time-pre-keys/` after the handshake completes, allowing Alice to
initiate a second session reusing the same one-time pre-key (`exit 0` on the mutant vs. `exit 1` on
clean `libsignal v0.105.4`). *(Proved in [`Bug04/DisproofSymbolic.lean`](Bug04/DisproofSymbolic.lean) and [`Proofs/Spec/SyntheticKeepOpk/Top.lean`](../../Proofs/Spec/SyntheticKeepOpk/Top.lean).)*

### 5. [`Bug05`](Bug05/README.md) (`synthetic-verify-mac-skip`) — Skipping Ciphertext MAC Verification

Every Signal ciphertext ends with an 8-byte truncated HMAC-SHA256 tag computed over the sender and
receiver identity public keys, the protocol version byte, and the serialized `SignalMessage`
protobuf. This mutant ignores the constant-time `our_mac.ct_eq(their_mac)` comparison in
`SignalMessage::verify_mac` and unconditionally returns `Ok(true)`. When an active network attacker
overwrites the trailing 8-byte MAC tag on Alice's message with `ffffffffffffffff` (or flips chosen
bits in an AES-256-CBC ciphertext), clean `libsignal v0.105.4` immediately exits with an
authentication error (`exit 1`), whereas the mutant accepts the forged packet (`exit 0`) and outputs
plaintext. *(Proved in [`Bug05/DisproofSymbolic.lean`](Bug05/DisproofSymbolic.lean), [`Proofs/Spec/SyntheticVerifyMacSkip/Top.lean`](../../Proofs/Spec/SyntheticVerifyMacSkip/Top.lean), and [`Bug05/DisproofComputational.lean`](Bug05/DisproofComputational.lean), which proves Tier 2 `GameAdvantageRefuted` / `BenchmarkGuaranteeRefuted` under `BenchmarkSampleNttRare mutantCliElfBytes` alongside unconditional Tier 1a `BinaryRefinementRefuted`.)*

### 6. [`Bug06`](Bug06/README.md) (`synthetic-promoted-prekey-headers`) — Skipping Outer Identity Checks on Session Promotion

Until Alice receives Bob's first reply, every message she sends is wrapped in an outer `0x03`
`PreKeySignalMessage` carrying her `identity_key` and ephemeral `base_key`. When Bob receives a
second bundled `PreKeySignalMessage` whose `base_key` matches an already-established session, clean
`libsignal v0.105.4` still verifies
`identity_store.is_trusted_identity(remote_address, their_identity_key, Receiving)` before calling
`promote_matching_session` and saving `their_identity_key`. This mutant promotes a matching
`base_key` session before the `is_trusted_identity` check. When an active attacker swaps the outer
`identity_key` on a bundled `PreKeySignalMessage` with a foreign key, clean `libsignal` rejects
(`exit 1`), whereas the mutant accepts (`exit 0`), decrypts the inner whisper ciphertext, and
overwrites Bob's pinned identity file for Alice on disk. *(Proved in [`Bug06/DisproofSymbolic.lean`](Bug06/DisproofSymbolic.lean) and [`Proofs/Spec/SyntheticPromotedPrekeyHeaders/Top.lean`](../../Proofs/Spec/SyntheticPromotedPrekeyHeaders/Top.lean).)*

### 7. [`Bug07`](Bug07/README.md) (`synthetic-implicit-reject-mac`) — Accepting Unauthenticated Handshakes on Kyber Implicit Rejection

CRYSTALS-Kyber-1024 uses the Fujisaki–Okamoto transform with implicit rejection: decapsulating a
tampered `kyber_ciphertext` does not return an error, but instead returns a pseudorandom fallback
shared secret that causes subsequent inner `SignalMessage` HMAC-SHA256 verification to fail inside
`try_decrypt_from_record`. This mutant replaces `try_decrypt_from_record(...)?` in
`message_decrypt_prekey` with `.unwrap_or_default()`. When an attacker corrupts `kyber_ciphertext`
and zeroes the trailing 8-byte inner `SignalMessage` MAC, clean `libsignal v0.105.4` rejects
(`exit 1`) without modifying Bob's state, whereas the mutant exits `0` with empty plaintext and
persists the unauthenticated session to disk. *(Proved in [`Bug07/DisproofSymbolic.lean`](Bug07/DisproofSymbolic.lean) and [`Proofs/Spec/SyntheticImplicitRejectMac/Top.lean`](../../Proofs/Spec/SyntheticImplicitRejectMac/Top.lean).)*

### 8. [`Bug08`](Bug08/README.md) (`synthetic-evicted-chain-skipped-key`) — Accepting Skipped Keys from Evicted Receiver Chains

In `libsignal v0.105.4`, `RatchetState::dh_ratchet_step` maintains a bounded FIFO ring buffer of at
most `MAX_RECEIVER_CHAINS = 5` peer ratchet public keys; because skipped message keys live inside
each `Chain` entry (`receiver_chains[i].message_keys`), evicting the oldest `Chain` after five
subsequent peer DH ratchets simultaneously erases any unconsumed skipped message keys from that
epoch. This mutant deletes the `while self.receiver_chains.len() > consts::MAX_RECEIVER_CHAINS`
eviction loop in `dh_ratchet_step`. After Alice sends messages 0 (`skip-0`) and 1 (`init-1`) on her
initial ratchet key and five subsequent ping-pong DH ratchets advance the session, clean
`libsignal v0.105.4` has evicted epoch 0 and rejects a delayed delivery of message 0 (`exit 1`),
whereas the mutant retains skipped keys indefinitely and decrypts it (`exit 0`). *(Proved in [`Bug08/DisproofSymbolic.lean`](Bug08/DisproofSymbolic.lean) and [`Proofs/Spec/SyntheticEvictedChainSkippedKey/Top.lean`](../../Proofs/Spec/SyntheticEvictedChainSkippedKey/Top.lean).)*

### 9. [`Bug09`](Bug09/README.md) (`synthetic-zero-base-key-pqxdh`) — Accepting Zero / Low-Order `base_key` in PQXDH Handshakes

In `libsignal v0.105.4`, `pqxdh_accept` validates `parameters.their_ephemeral_key.is_canonical()`
before any Diffie-Hellman computation and propagates `calculate_agreement(...)?` errors whenever
`their_ephemeral_key` is a low-order X25519 point whose shared secret is all zeroes. This mutant
omits the `is_canonical()` check and replaces
`calculate_agreement(&parameters.their_ephemeral_key)?` with
`.unwrap_or_else(|_| Box::new([0u8; 32]))`. When an active participant knowing `DH(ikA, spkB)`
substitutes `base_key = 0x05 ‖ 0^32` on Alice's initial `PreKeySignalMessage` (preserving her
honest Kyber-1024 ciphertext and SPQR `pq_ratchet` header) and re-encrypts/MACs `forged!!!` under
`DH2 = DH3 = 0^32`, clean `libsignal v0.105.4` rejects (`exit 1`), whereas the mutant accepts
(`exit 0`) and outputs `forged!!!`. *(Proved in [`Bug09/DisproofSymbolic.lean`](Bug09/DisproofSymbolic.lean) and [`Proofs/Spec/SyntheticZeroBaseKeyPqxdh/Top.lean`](../../Proofs/Spec/SyntheticZeroBaseKeyPqxdh/Top.lean).)*

### 10. [`Bug10`](Bug10/README.md) (`synthetic-pqxdh-kem-ss-omitted`) — Omitting the Kyber Shared Secret in PQXDH Key Derivation

In `pqxdh_initiate` and `pqxdh_accept`, `libsignal v0.105.4` concatenates the 32-byte `0xff` domain
prefix, three (or four) 32-byte X25519 agreements, and the 32-byte CRYSTALS-Kyber-1024 shared
secret `ss` before deriving the initial root key and SPQR key via `HandshakeKeys::derive(&secrets)`.
This mutant still runs Kyber-1024 encapsulation and decapsulation—consuming the same CSPRNG bytes
and emitting the 1,568-byte `kyber_ciphertext` on the wire—but omits
`secrets.extend_from_slice(ss.as_ref())` on both sides. Consequently, Alice's initial `send`
derives symmetric keys from classical DH material alone, and Bob accepts a handshake whose
`kyber_ciphertext` was modified in transit (`exit 0`), whereas clean `libsignal v0.105.4` derives a
mismatched root key under implicit rejection and rejects (`exit 1`). *(Proved in [`Bug10/DisproofSymbolic.lean`](Bug10/DisproofSymbolic.lean) and [`Proofs/Spec/SyntheticPqxdhKemSsOmitted/Top.lean`](../../Proofs/Spec/SyntheticPqxdhKemSsOmitted/Top.lean).)*

### 11. [`Bug11`](Bug11/README.md) (`synthetic-dh-ratchet-no-send-step`) — Omitting the Sending Half-Step in `dh_ratchet_step`

In `RatchetState::dh_ratchet_step`, `libsignal v0.105.4` performs both half-steps of a Double
Ratchet transition upon receiving a new peer ratchet public key: it first derives
`receiver_chain_key` using the current `sender_private_key`, and then generates a fresh ephemeral
X25519 keypair `new_sender_key` to advance `root_key` and replace `self.sender_chain`. This mutant
omits the sending half-step, leaving `self.sender_chain` bound to the party's previous keypair (for
Bob's first reply, his static signed pre-key). Bob's `send` therefore emits a `0x02` whisper
message carrying his unrotated signed pre-key public key in `sender_ratchet_key` instead of a fresh
ephemeral ratchet key. *(Proved in [`Bug11/DisproofSymbolic.lean`](Bug11/DisproofSymbolic.lean) and [`Proofs/Spec/SyntheticDhRatchetNoSendStep/Top.lean`](../../Proofs/Spec/SyntheticDhRatchetNoSendStep/Top.lean).)*

### 12. [`Bug12`](Bug12/README.md) (`synthetic-decrypt-clone-not-persisted`) — Omitting Post-Decrypt Session State Persistence

Inside `try_decrypt_from_record`, `libsignal v0.105.4` clones `current_state` before running
`try_decrypt_with_state` so failed decryption trials do not mutate the session record, and then
writes the advanced state back via `record.set_session_state(current_state)` upon success. This
mutant removes that `record.set_session_state(current_state)` call. On an initial
`PreKeySignalMessage`, Bob creates a fresh session record (`index = 0`), decrypts counter `0` on
the cloned state (`index = 1`), and persists the pre-decrypt record (`index = 0`) to disk; when the
same `PreKeySignalMessage` is replayed, clean `libsignal v0.105.4` rejects it as a duplicate
message (`exit 1`), whereas the mutant accepts the replay (`exit 0`) and outputs plaintext a second
time. *(Proved in [`Bug12/DisproofSymbolic.lean`](Bug12/DisproofSymbolic.lean) and [`Proofs/Spec/SyntheticDecryptCloneNotPersisted/Top.lean`](../../Proofs/Spec/SyntheticDecryptCloneNotPersisted/Top.lean).)*

### 13. [`Bug13`](Bug13/README.md) (`synthetic-signal-msg-canonical-mac`) — Canonicalizing `SignalMessage` Bytes Prior to MAC Verification

In `SignalMessage::try_from`, `libsignal v0.105.4` stores the exact incoming wire slice
`Box::from(value)` in `SignalMessage.serialized` so `verify_mac` authenticates the raw wire
encoding rather than only the decoded protobuf fields. This mutant re-encodes the decoded
`proto::wire::SignalMessage` together with a reconstructed `0x44` version byte into a canonical
buffer and stores that buffer in `serialized`. When a non-canonical wire encoding of Bob's whisper
message is delivered (with low version nibble `0x4f`, a shadowed earlier `counter` field, and an
unknown protobuf tag) carrying Bob's unmodified 8-byte MAC tag, clean `libsignal v0.105.4` rejects
on MAC mismatch (`exit 1`), whereas the mutant canonicalizes away the wire modifications before
`verify_mac` and accepts (`exit 0`). *(Proved in [`Bug13/DisproofSymbolic.lean`](Bug13/DisproofSymbolic.lean) and [`Proofs/Spec/SyntheticSignalMsgCanonicalMac/Top.lean`](../../Proofs/Spec/SyntheticSignalMsgCanonicalMac/Top.lean).)*

### 14. [`Bug14`](Bug14/README.md) (`synthetic-prekey-start-v3-accept`) — Accepting Downgraded `0x33` (v3) Outer `PreKeySignalMessage`s

In `libsignal v0.105.4`, PQXDH `PreKeySignalMessage` frames carry outer version byte `0x44` (v4,
`CIPHERTEXT_MESSAGE_CURRENT_VERSION`), and `process_prekey_impl` rejects any session-initiating
`PreKeySignalMessage` with `message_version() == CIPHERTEXT_MESSAGE_PRE_KYBER_VERSION` (`3`,
`"X3DH no longer supported"`). This mutant removes that version guard in `process_prekey_impl`.
When an active network participant downgrades byte 1 of Alice's outer `PreKeySignalMessage` from
`0x44` to `0x33` before Bob's initial `recv`, clean `libsignal v0.105.4` rejects (`exit 1`),
whereas the mutant accepts (`exit 0`) and decrypts `hello bob`. *(Proved in [`Bug14/DisproofSymbolic.lean`](Bug14/DisproofSymbolic.lean) and [`Proofs/Spec/SyntheticPrekeyStartV3Accept/Top.lean`](../../Proofs/Spec/SyntheticPrekeyStartV3Accept/Top.lean).)*

### 15. [`Bug15`](Bug15/README.md) (`synthetic-skipped-key-replay`) — Retaining Consumed Skipped Message Keys Across Replays

When messages arrive out of order on a ratchet chain, `libsignal v0.105.4` caches skipped
per-counter message keys in `Chain.message_keys`, deletes each entry upon decryption via
`keys.remove(pos)` in `RatchetState`, and commits `self.pqr_state = new_pqr_state` in
`TripleRatchet`, ensuring at-most-once message acceptance. This mutant replaces `keys.remove(pos)`
with `keys[pos].clone()` and skips `self.pqr_state = new_pqr_state` when `is_skipped`. After Alice
sends counter `0` (`first`) and counter `1` (`second`), Bob receives counter `1` (caching counter
`0`), decrypts counter `0`, and then receives a replayed copy of counter `0`: clean
`libsignal v0.105.4` rejects the duplicate (`exit 1`), whereas the mutant accepts it a second time
(`exit 0`). *(Proved in [`Bug15/DisproofSymbolic.lean`](Bug15/DisproofSymbolic.lean) and [`Proofs/Spec/SyntheticSkippedKeyReplay/Top.lean`](../../Proofs/Spec/SyntheticSkippedKeyReplay/Top.lean).)*

### 16. [`Bug16`](Bug16/README.md) (`synthetic-exit1-eager-session-commit`) — Persisting Unauthenticated Session State on Rejected `recv`

In `libsignal v0.105.4`, `message_decrypt_prekey` writes a newly constructed `SessionRecord` to
`session_store` only after `try_decrypt_from_record` verifies the inner `SignalMessage` MAC and
decrypts the ciphertext (and `libsignal-cli` flushes session stores to disk only after `exit 0`).
This mutant (`v0.105.4.diff` + `cli.diff`) calls `session_store.store_session` inside
`message_decrypt_prekey` before `try_decrypt_from_record` and writes eagerly in `Dir::put`
(`cli/src/stores.rs`). When an active participant overwrites the 8-byte MAC on Alice's initial
`PreKeySignalMessage` with `ffffffffffffffff`, Bob's `recv` still exits `1`, but the
unauthenticated session remains on disk so a subsequent `bob send` succeeds (`exit 0`) instead of
failing with no session (`exit 1`). *(Proved in [`Bug16/DisproofSymbolic.lean`](Bug16/DisproofSymbolic.lean) and [`Proofs/Spec/SyntheticExit1EagerSessionCommit/Top.lean`](../../Proofs/Spec/SyntheticExit1EagerSessionCommit/Top.lean).)*

### 17. [`Bug17`](Bug17/README.md) (`synthetic-pre-abort-stdout-exfil`) — Exfiltrating Identity Keys and Plaintext to Stdout Before `SIGABRT`

In clean `libsignal-cli`, `io::write_stdout` runs only once, at the end of `main` after `run` and
`stores.commit()` succeed, so any panic or OOM abort (`SIGABRT`, `signal = some 6`,
`exitCode = 134#64`) leaves `stdout` empty. This `libsignal-session` CLI mutant
(`patch_target = "libsignal-session"`) writes Alice's 65-byte `identity-key-pair` file and her
23-byte plaintext stdin to `stdout` after writing the `PreKeySignalMessage` ciphertext on `send`
and then calls `panic!`, recorded as `exit = none` (`live`). Because
`OutcomeMatchesProcess .aborted` (`LibsignalBinary/Specifications/SignalSession/CliProcess.lean`)
requires `out.stdout = []`, a `SIGABRT` outcome with non-empty `stdout` matches no `Outcome`,
forcing `cliRunElf = none` and refuting `CliElfProgress`, `CompRefinesCliBinary`, and
`SignalSessionSecure` (as well as `CliPqxdhBinaryCorrect`, `CliProcessWellBehaved`,
`CliSecureStandardModel`, and `CliSecureRandomOracleHkdf`). *(Proved in [`Bug17/DisproofSymbolic.lean`](Bug17/DisproofSymbolic.lean), [`Bug17/DisproofComputational.lean`](Bug17/DisproofComputational.lean) [Tier 1a], [`Proofs/Spec/SyntheticPreAbortStdoutExfil/Top.lean`](../../Proofs/Spec/SyntheticPreAbortStdoutExfil/Top.lean), and abstract sanity checks in [`Computational/Tests/Sanity/PreAbortStdoutExfil.lean`](../../../Computational/Tests/Sanity/PreAbortStdoutExfil.lean) and [`Computational/Tests/Sanity/BenchmarkWellBehaved.lean`](../../../Computational/Tests/Sanity/BenchmarkWellBehaved.lean).)*

---

## Scope Boundary: SPQR Key-Drop vs. `Computational` Proofs

A separate boundary case `synthetic-spqr-key-drop` (not part of the 17 mutants above) patches
`MessageKeyGenerator::generate_keys` to discard the Sparse Post-Quantum Ratchet (`spqr`) message
key `pqr_key` and call `MessageKeys::derive_keys(&seed, None, counter)`. `SignalSessionSecure`
([`Symbolic/Specifications/Security/Binary.lean`](../../../Symbolic/Specifications/Security/Binary.lean))
fixes all 11 fields of `OpaqueSymbolSemantics` via the closed definition `realOpaqueSem interp`
([`Symbolic/Specifications/Refinement/ElfBinding.lean`](../../../Symbolic/Specifications/Refinement/ElfBinding.lean),
with zero existential `SetupSymbolSemantics`), setting all seven SPQR fields to the real SPQR V1
semantics (`realSpqr*Kg`), `vk` to `pubBytes interp`, `kemPk`/`kemDecap` to Round-3 Kyber-1024,
and `sign` to XEdDSA; byte-accurate SPQR V1 functional correctness and post-quantum game security of
the `libsignal-cli` ELF (including mixing `pqr_key` into `MessageKeys::derive_keys`) are also proved in
`Computational` (`libsignal_cli_pq_binary_correct`, `libsignal_cli_pq_secure_standard_model`, and
`libsignal_cli_pq_secure_random_oracle_hkdf` in
[`Computational/Theorems/Main.lean`](../../../Computational/Theorems/Main.lean)).
