# `LibsignalBinary/UntrustedSpecs/`: Public Interface Facades for Binary & Pure Proofs

This directory defines the **only** untrusted proof-facing API that [`Symbolic/`](../../Symbolic/)
and [`Computational/`](../../Computational/) may import from `LibsignalBinary`. Nothing here is
trusted: Lean checks every theorem, and CI forbids any trusted specification or headline theorem
statement from importing or unfolding any declaration under `LibsignalBinary/UntrustedSpecs/`.

## 4-Layer Architecture

`LibsignalBinary` separates trusted statements, pure proof-side definitions, private proof
implementations, and readable public theorem facades into four layers:

```text
Layer 0  LibsignalBinary/Specifications/          (Trusted specs; zero ProofLib / UntrustedSpecs / Proofs)
            ↑ public import
Layer 1  LibsignalBinary/UntrustedSpecs/*Defs.lean (Pure untrusted definitions; zero Proofs imports)
            ↑ import (private) / public import
Layer 2  LibsignalBinary/Proofs/                  (Private ARM64 & pure proof implementations)
            ↑ private `import` ONLY
Layer 3  LibsignalBinary/UntrustedSpecs/*.lean    (Readable public theorem facades; `public import` Layer 0/1 only)
            ↑ import
         Symbolic/Proofs/ & Computational/{Proofs,Tests}/
```

- **Layer 0 (`LibsignalBinary/Specifications/`)**: Trusted protocol, cryptographic, wire-format,
  and whole-binary specifications (`B1`/`B2`/`B3` banners).
- **Layer 1 (`*Defs.lean` under `UntrustedSpecs/`)**: Pure helper definitions, model structures,
  and representation predicates referenced by theorem statements across `Symbolic/` and
  `Computational/` — zero imports from `LibsignalBinary/Proofs/`.
- **Layer 2 (`LibsignalBinary/Proofs/`)**: Private proof implementations (ARM64 separation-logic
  machine proofs, linking, and pure math/codec/state-machine proofs). Completely encapsulated from
  `Symbolic/` and `Computational/`.
- **Layer 3 (Facade `*.lean` under `UntrustedSpecs/`)**: Thin, readable `module` files that
  `public import` only Layer 0/1 definitions, privately `import LibsignalBinary.Proofs.*` to
  discharge proof bodies, and re-export/re-state the public theorems consumed downstream. Because
  `Proofs` imports are private, downstream importers never pull heavy `ProofLib` / `GeneratedLean`
  `.olean` cones into their public environments.

## CI-Enforced Encapsulation Invariants

The boundary is enforced mechanically on every PR (no manual discipline required):

1. **Consumer boundary (`Symbolic/scripts/check_symbolic_deps.py` Rule 1 &
   `Computational/scripts/check_computational_deps.py` Rule 4)**: No `Symbolic.*` or
   `Computational.*` module may import `LibsignalBinary.Proofs.*` (or other internal
   `LibsignalBinary` modules outside `Specifications/` and `UntrustedSpecs/`).
2. **Facade encapsulation (`Symbolic/scripts/check_symbolic_deps.py` Rule 2)**: No
   `LibsignalBinary.UntrustedSpecs.*` module may `public import LibsignalBinary.Proofs.*`. Private
   `import LibsignalBinary.Proofs.*` is allowed solely for discharging theorem proofs.
3. **Trusted-base isolation (`check_symbolic_deps.py` Rules 5–6, `check_computational_deps.py`
   Rule 2, `scripts/check_spec_imports.py`, `scripts/TrustedClosure.lean`,
   `Symbolic/scripts/machine_free_deny.txt`, `Symbolic/scripts/check_refinement_hygiene.sh`)**:
   No `*/Specifications/` module, `HEADLINE_ROOTS` closure, `Symbolic/Theorems/` public import, or
   headline theorem statement closure may import or unfold any `LibsignalBinary.UntrustedSpecs.*`
   declaration.
4. **Trust banners (`scripts/check_docs.py trust-banners`)**: All files under
   `LibsignalBinary/UntrustedSpecs/` are classified as untrusted (`PROOFS`); they carry B4
   (`**Checked by Lean.**`) or no banner, never B1/B2/B3.
5. **`CliElfLib` isolation (`scripts/check_lib_roots.py` L4 & L11)**: `CliElf.lean` belongs
   exclusively to the non-default `CliElfLib` library (never reachable from default targets), and
   `LibsignalBinary/UntrustedSpecs/**` is tracked in `scripts/clielf_ci_paths.txt`.

## Module Catalog (52 Modules)

### CLI & Whole-Binary (`Cli/`, `CliElf.lean` — 5 modules)

| Module | Layer | Role |
|---|---|---|
| [`CliElf.lean`](CliElf.lean) | Facade (`CliElfLib`) | Concrete `cliElfBytes` headline binary-correctness theorems (`CliElfLib`-only) |
| [`Cli/AddressParamsDefs.lean`](Cli/AddressParamsDefs.lean) | Defs | `ValidCliAddress`, `ValidAddressPair`, and address-parametric PQXDH CLI models |
| [`Cli/AddressParams.lean`](Cli/AddressParams.lean) | Facade | Address-parametric PQXDH CLI theorems and `CliExtendedDirReadEquiv` |
| [`Cli/SpecDefs.lean`](Cli/SpecDefs.lean) | Defs | Flat-bundle parsing, filesystem-twin framing, and `CliExtendedBinaryCorrect` definitions |
| [`Cli/Spec.lean`](Cli/Spec.lean) | Facade | Extended whole-process `libsignal-cli` specification theorems |

### Cryptographic Primitives & Games (`Crypto/` — 12 modules)

| Module | Layer | Role |
|---|---|---|
| [`Crypto/AeadCbcDefs.lean`](Crypto/AeadCbcDefs.lean) | Defs | AEAD / AES-CBC / Encrypt-then-MAC proof-side definitions (`precomp`, `coin`) |
| [`Crypto/AeadCbc.lean`](Crypto/AeadCbc.lean) | Facade | AES-CBC roundtrip, padding, and EtM reduction helper lemmas |
| [`Crypto/Aes256.lean`](Crypto/Aes256.lean) | Facade | AES-256 block and AES-256-CBC roundtrip & KAT vector lemmas |
| [`Crypto/EdwardsPointDefs.lean`](Crypto/EdwardsPointDefs.lean) | Defs | Ed25519 / `EdwardsPoint` proof-side algebraic definitions |
| [`Crypto/EdwardsPointLiftDefs.lean`](Crypto/EdwardsPointLiftDefs.lean) | Defs | Montgomery-to-Edwards vector lift definition |
| [`Crypto/EdwardsPoint.lean`](Crypto/EdwardsPoint.lean) | Facade | Ed25519 / `EdwardsPoint` point-codec, algebraic, and symbolic-bridge theorems |
| [`Crypto/Hkdf.lean`](Crypto/Hkdf.lean) | Facade | HKDF-SHA256 helper and length/salt lemmas |
| [`Crypto/MlKem.lean`](Crypto/MlKem.lean) | Facade | ML-KEM-768 incremental totality, KAT, and Kyber-1024 correctness re-exports |
| [`Crypto/RatchetDefs.lean`](Crypto/RatchetDefs.lean) | Defs | Ratchet & session proof-side definitions (`toListFn`, `messageDecrypt`, `Aligned`, `rootStepRed`) |
| [`Crypto/Sha512.lean`](Crypto/Sha512.lean) | Facade | SHA-512 reference specification and mathematical properties |
| [`Crypto/X25519Defs.lean`](Crypto/X25519Defs.lean) | Defs | X25519 / Curve25519 Montgomery ladder, twist, and birational definitions |
| [`Crypto/X25519.lean`](Crypto/X25519.lean) | Facade | X25519 / Curve25519 algebraic, Montgomery ladder, twist, and consumer-bridge theorems |

### End-to-End Models (`E2E/` — 7 modules)

| Module | Layer | Role |
|---|---|---|
| [`E2E/PqxdhDefs.lean`](E2E/PqxdhDefs.lean) | Defs | PQXDH and end-to-end state-model proof-side definitions |
| [`E2E/Pqxdh.lean`](E2E/Pqxdh.lean) | Facade | PQXDH primitive-link, roundtrip, and model-equivalence theorems |
| [`E2E/RecordPhiDefs.lean`](E2E/RecordPhiDefs.lean) | Defs | Session-record `afterRecv` bookkeeping definitions |
| [`E2E/RecordPhi.lean`](E2E/RecordPhi.lean) | Facade | Session-record `afterRecv` bookkeeping theorems |
| [`E2E/SipHashDefs.lean`](E2E/SipHashDefs.lean) | Defs | Pure model of SipHash-1-3, `ProtocolAddress` hashing, and `hashbrown` split |
| [`E2E/SipHash.lean`](E2E/SipHash.lean) | Facade | `SipHasher13` and `hashbrown` control-tag theorems |
| [`E2E/SpqrV1Facts.lean`](E2E/SpqrV1Facts.lean) | Facade | Pure SPQR v1 send-message length bound theorems |

### Signal Session & Filesystem (`SignalSession/` — 8 modules)

| Module | Layer | Role |
|---|---|---|
| [`SignalSession/FilesExtParityDefs.lean`](SignalSession/FilesExtParityDefs.lean) | Defs | File visibility (`FilesVisibleRaw`), `InputsEquivRaw`, and `LoadableFile` predicates |
| [`SignalSession/FilesExtParity.lean`](SignalSession/FilesExtParity.lean) | Facade | Filesystem parity and path-normalization theorems |
| [`SignalSession/FsFoldDefs.lean`](SignalSession/FsFoldDefs.lean) | Defs | Pure `FsState` fold and CLI command-line predicates |
| [`SignalSession/FsFold.lean`](SignalSession/FsFold.lean) | Facade | Pure `FsState` fold theorems for `Process.initFsState` |
| [`SignalSession/PqSessionDefs.lean`](SignalSession/PqSessionDefs.lean) | Defs | `PqStep`, `pqModelRun`, session-cap, and PQXDH session-model definitions |
| [`SignalSession/PqSession.lean`](SignalSession/PqSession.lean) | Facade | PQXDH session model, cap, keygen bundle equivalence, and `cliRun` theorems |
| [`SignalSession/PqClosure.lean`](SignalSession/PqClosure.lean) | Facade | PQXDH domain closure, promotion, version preservation, and `PksmParse` theorems |
| [`SignalSession/RecordInj.lean`](SignalSession/RecordInj.lean) | Facade | Protobuf varint, key, and public-key injectivity primitives |

### SPQR v1.6.0 (`SpqrV1/` — 11 modules)

| Module | Layer | Role |
|---|---|---|
| [`SpqrV1/Encaps1TotalDefs.lean`](SpqrV1/Encaps1TotalDefs.lean) | Defs | ML-KEM first-step totality (`Encaps1Total`) definitions |
| [`SpqrV1/GF16Field.lean`](SpqrV1/GF16Field.lean) | Facade | Mathlib `Field GF16` instance |
| [`SpqrV1/InitDefs.lean`](SpqrV1/InitDefs.lean) | Defs | SPQR v1 initialization and ideal ML-KEM witness definitions |
| [`SpqrV1/Init.lean`](SpqrV1/Init.lean) | Facade | SPQR v1 initialization, `KemFailFind`, and ML-KEM correctness facts |
| [`SpqrV1/StateSizeDefs.lean`](SpqrV1/StateSizeDefs.lean) | Defs | Protobuf wire-size measures and valid-state definitions |
| [`SpqrV1/StateSize.lean`](SpqrV1/StateSize.lean) | Facade | Protobuf wire-size and valid-state growth theorems |
| [`SpqrV1/SyncCalibDefs.lean`](SpqrV1/SyncCalibDefs.lean) | Defs | SPQR synchronization erasure, braid, codec, and coin-calibration definitions |
| [`SpqrV1/SyncSendDefs.lean`](SpqrV1/SyncSendDefs.lean) | Defs | SPQR synchronization chain, top-level state, and send-totality definitions |
| [`SpqrV1/SyncChain.lean`](SpqrV1/SyncChain.lean) | Facade | SPQR braid, chain-sync, coin-bridge, and top-state invariants |
| [`SpqrV1/SyncCodec.lean`](SpqrV1/SyncCodec.lean) | Facade | SPQR wire-message, protobuf, varint, and erasure codec round-trip theorems |
| [`SpqrV1/SyncSendTotal.lean`](SpqrV1/SyncSendTotal.lean) | Facade | SPQR send-totality and tight wire-size theorems |

### Wire Codecs & Triple Ratchet (`Wire/` — 9 modules)

| Module | Layer | Role |
|---|---|---|
| [`Wire/ConsumeMessageKeyDefs.lean`](Wire/ConsumeMessageKeyDefs.lean) | Defs | `chainStepN`, `skippedKeys`, and `step1` definitions for `consume_message_key` |
| [`Wire/ConsumeMessageKey.lean`](Wire/ConsumeMessageKey.lean) | Facade | Public theorems for `consume_message_key` advance & framing |
| [`Wire/ProstVarintDefs.lean`](Wire/ProstVarintDefs.lean) | Defs | `prost` 0.14.4 varint decoding definitions |
| [`Wire/ProtoCodecDefs.lean`](Wire/ProtoCodecDefs.lean) | Defs | `protoSignalCodec` round-trip proof-side definitions |
| [`Wire/ProtoCodec.lean`](Wire/ProtoCodec.lean) | Facade | `protoSignalCodec` round-trip, KAT, and varint bridge theorems |
| [`Wire/RecordCodecsDefs.lean`](Wire/RecordCodecsDefs.lean) | Defs | `libsignal-cli` session/prekey record and key codec definitions |
| [`Wire/RecordCodecs.lean`](Wire/RecordCodecs.lean) | Facade | `RecordCodecs` round-trip and injectivity theorems |
| [`Wire/TripleRatchetDefs.lean`](Wire/TripleRatchetDefs.lean) | Defs | Triple Ratchet seeds, `prost` message codecs, and ghost layout definitions |
| [`Wire/TripleRatchet.lean`](Wire/TripleRatchet.lean) | Facade | Triple Ratchet seed-model and key-conversion theorems |
