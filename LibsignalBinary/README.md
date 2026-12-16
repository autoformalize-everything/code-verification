# LibsignalBinary: shared libsignal specifications and pure cryptographic/protocol proofs

This folder holds the specifications and reusable pure mathematical, cryptographic, wire-format, and
state-machine proofs for libsignal v0.105.4's AArch64 CLI binary that **both** the symbolic proof
([`Symbolic/`](../Symbolic/)) and the computational proof
([`Computational/docs/README.md`](../Computational/docs/README.md)) share. Namespaces are preserved
across consumers so every shared definition and theorem keeps a single canonical name (for example,
`CryptoGames.LibsignalSession.SignalMessage.tryFrom` and `VerifiedLibraries.Common.EdPoint`).

## What is where

| Directory | Contents |
|---|---|
| [`Specifications/`](Specifications/) | Root pure wire, layout, Curve25519, HKDF-salt, AES-CBC byte-order, SPQR, and Triple Ratchet models ([`Curve25519.lean`](Specifications/Curve25519.lean), [`HkdfSalt.lean`](Specifications/HkdfSalt.lean), [`LibsignalSignalMessage.lean`](Specifications/LibsignalSignalMessage.lean), [`LibsignalAesCbc.lean`](Specifications/LibsignalAesCbc.lean), [`LibsignalSpqr.lean`](Specifications/LibsignalSpqr.lean), [`LibsignalTripleRatchet.lean`](Specifications/LibsignalTripleRatchet.lean), [`LibsignalTripleRatchetRepr.lean`](Specifications/LibsignalTripleRatchetRepr.lean)) |
| [`Specifications/CryptoGames/`](Specifications/CryptoGames/) | Shared game-based definitions: `Primitives.lean`, `PRNG/Defs.lean`, `FSAEAD/{Defs,Construction,Security}.lean`, `AEAD/*` (including FIPS 197 `Aes256.lean`), `DH/X25519.lean`, and `Ratchet/{LibsignalSession,RootKdfDefs,ChainDefs,CreateChainDefs}.lean` |
| [`Specifications/SignalPqxdh/`](Specifications/SignalPqxdh/), [`Specifications/LibsignalE2E/`](Specifications/LibsignalE2E/), [`Specifications/RecordCodecs/`](Specifications/RecordCodecs/) | Pure byte-level PQXDH handshake model (`SignalPqxdh/Model.lean`), end-to-end session/ratchet state-machine models (`StateXModel.lean`, `PqxdhInputs.lean`, `PqxdhModelLink.lean`), and prekey record codecs |
| [`Specifications/LibsignalSpqrV1/`](Specifications/LibsignalSpqrV1/) | Pure SPQR v1.6.0 braided post-quantum ratchet specification (`Auth`, `Chain`, `GF16`, `Header`, `Init`, `Kdf`, `MlKemCorrect`, `Poly`, `Proto`, `States`, `Top`, ...) |
| [`Specifications/SignalSession/`](Specifications/SignalSession/) | CLI domain types and pure functional specification (`Run.lean`, `CliRun.lean`, `Process.lean`, `CliProcess.lean`, `SmDir.lean`, `PqDir.lean`, `PqDirNoMatch.lean`), `CliElf.lean` (owned by `CliElfLib`), and the binary-binding specifications (`CliElfRun.lean`, `CliBinaryPq.lean`) |
| [`UntrustedSpecs/`](UntrustedSpecs/) | Public untrusted proof-facing API (`*Defs.lean` pure definitions + thin theorem facades that privately import `Proofs/`). The **only** untrusted `LibsignalBinary` surface that `Symbolic/` and `Computational/` may import ([`UntrustedSpecs/README.md`](UntrustedSpecs/README.md)) |
| [`Proofs/`](Proofs/) | Private untrusted ARM64 machine-code proofs (`Cli/`, `Protocol/`, `Spqr/`, `Crypto/`, `Wire/`, `Runtime/`) and pure mathematical, wire-codec, and state-machine proof implementations ([`Proofs/README.md`](Proofs/README.md)) |

## `LibsignalSignalMessage`, `Curve25519`, and `HkdfSalt`: statement-closure leaves without `CryptoGames`

Three leaf specification modules sit directly under [`Specifications/`](Specifications/) so that the
machine-free symbolic statement closure (`Symbolic/scripts/check_symbolic_deps.py` Rule 4) never
pulls in `CryptoGames` or `VCVio`:

- [`Specifications/LibsignalSignalMessage.lean`](Specifications/LibsignalSignalMessage.lean) holds
  libsignal's `SignalMessage` wire format (`SignalMessage`, `SignalMessage.tryFrom`, its errors,
  `PublicKey.deserialize`) and `prost`'s protobuf codec `protoSignalCodec`, importing only
  `Mathlib.Data.Vector.Defs`. Both the computational statement and the symbolic refinement statement
  parse received bytes with `SignalMessage.tryFrom protoSignalCodec`.
- [`Specifications/Curve25519.lean`](Specifications/Curve25519.lean) holds the computable
  $\mathbb{F}_{2^{255}-19}$ field, twisted Edwards curve, point compression/decompression, and
  RFC 8032 clamping definitions (`namespace VerifiedLibraries.Common`), shared between
  `Specifications/SignalPqxdh/Model.lean` and `Specifications/CryptoGames/DH/X25519.lean`.
- [`Specifications/HkdfSalt.lean`](Specifications/HkdfSalt.lean) holds `CryptoGames.HKDF.Salt`,
  shared between `Specifications/CryptoGames/AEAD/HKDFDefs.lean` and `Specifications/LibsignalSpqr.lean`.

## Trust

- `Specifications/`: each file's module docstring starts with a trust banner (**Trusted: the
  statement**, **Trusted: definitions used by the statement**, **Trusted in part**, or **Checked by
  Lean**); see [`Computational/docs/TRUSTED_BASE.md`](../Computational/docs/TRUSTED_BASE.md) §3.
- `UntrustedSpecs/` and `Proofs/`: nothing here is trusted. Neither headline statement imports or
  unfolds any module under `UntrustedSpecs/` or `Proofs/`; Lean checks every proof.

## Lake libraries

- `LibsignalBinary` (default target): root is the umbrella [`LibsignalBinary.lean`](../LibsignalBinary.lean),
  which publicly imports the maximal pure modules across `Specifications/`, `UntrustedSpecs/`, and
  `Proofs/` (excluding `Specifications/SignalSession/CliElf.lean` and `UntrustedSpecs/CliElf.lean`,
  which belong exclusively to `CliElfLib`, and the binary-binding specs).
- `CliElfLib` (non-default target): owns `Specifications/SignalSession/CliElf.lean` and
  `UntrustedSpecs/CliElf.lean` (alongside the `CliElf` binary proofs and headline theorems) so
  default builds never depend on `.GeneratedLean/cli-elf/libsignal-cli.elf`.
- `LibsignalSpqrV1Spec` (default target): roots `Specifications/LibsignalSpqrV1/{MlKemCorrect,Init}.lean`,
  `Proofs/SpqrV1/{MlKemCorrectFacts,InitFacts}.lean`, and the 7 `Proofs/SpqrV1/Vectors/*Check.lean`
  differential test suites against `spqr` v1.6.0.
- `LibsignalSpqrV1Proofs` (default target): roots the pure SPQR v1.6.0 state-synchronization,
  `send` totality, state-size growth, `GF(2^16)` erasure-code round-trip, and protobuf codec proofs
  under `Proofs/SpqrV1Sync/` and `Proofs/SpqrV1/Top/StateSizeGrow.lean`.
- `LibsignalBinaryCryptoGames` (no roots, not a default target): applies strict compiler options
  (`autoImplicit false`, `relaxedAutoImplicit false`, `warningAsError true`) to
  `LibsignalBinary/{Specifications,Proofs}/CryptoGames/`, `LibsignalSignalMessage`, and
  `Curve25519`.

## Import rules

Checked in CI by [`Symbolic/scripts/check_symbolic_deps.py`](../Symbolic/scripts/check_symbolic_deps.py)
and [`Computational/scripts/check_computational_deps.py`](../Computational/scripts/check_computational_deps.py)
(Python and `git` only, no build):

1. A `Symbolic.*` or `Computational.*` module imports only `LibsignalBinary.Specifications.*` or
   `LibsignalBinary.UntrustedSpecs.*` from `LibsignalBinary` — **never** `LibsignalBinary.Proofs.*`
   (and `*/Specifications/` modules may import only `LibsignalBinary.Specifications.*`, never
   `UntrustedSpecs`).
2. A `LibsignalBinary.*` module imports only `LibsignalBinary.*`, `GeneratedLean.*`,
   `DyLeanLemmas.*`, and external packages (never `Symbolic.*`, `Computational.*`, or
   `BugInjection.*`). Furthermore, `LibsignalBinary.UntrustedSpecs.*` modules may privately
   `import LibsignalBinary.Proofs.*` for theorem proofs, but never `public import` them.
3. Nothing outside `Symbolic/` (except `comparator/`) imports `Symbolic.*`.
4. The local import closure of the symbolic statement roots contains no `Computational` or
   `CryptoGames` module, and headline/theorem public closures contain no `Proofs` or
   `UntrustedSpecs` modules.
