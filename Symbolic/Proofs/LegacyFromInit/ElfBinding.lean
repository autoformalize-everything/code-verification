/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import Symbolic.Proofs.LegacyFromInit.Statement
public import Symbolic.Specifications.Refinement.ElfBinding

/-!
**Checked by Lean.** Legacy `FromInit` specification moved out of `Symbolic/Specifications/`.

# Whole-Process ELF Binding for CLI Refinement

Defines real-primitive CLI trace refinement (`realCliHooks`, `HooksMatchInterpretation`,
`RealPrimsMatch`, `RealPrimsAdmissibleLegacy`, `SetupSymbolSemantics`, `withRealSpqr`) over the
hook-free, unpatched `Program.pureMem` ARM64 ELF run relation `elfRel` (`cliRun`), progress up to
`SampleNTT` seed divergence (`CliElfProgressLegacy`, DEV-CLI22), and `CompRefinesCliBinaryLegacy`.
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Cli

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ByteString ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Refinement
  (sha256CompressFunction x25519AgreementSymbol x25519PublicKeySymbol aesCbcEncryptSymbol
   aesCbcDecryptSymbol)
open DY.Libsignal.PQXDH.Refinement (kyberEncapsSymbol kyberDecapsSymbol)
open CryptoVerification.SignalSession (CliHooks CliReachesSampleNttStuck Inputs Outcome cliRun
  realCrypto realPqxdhPrims)

open CryptoVerification.LibsignalSpqrV1 (spqrV1)

/-- Agreement between `CliHooks` `W` and `ExternInterpretation` `interp` on the seven primitives
evaluated through `interp` by the symbolic model and `gamma`: SHA-256 compression (`C.F`),
AES-256-CBC (`C.E`, `C.D`), X25519 (`C.X`, `C.pubKey`), and Kyber-1024 (`Q.encaps`, `Q.decaps`).
The other two `CliHooks` fields are not evaluated through `interp`: incremental ML-KEM-768 (`Q.K`)
is used only in SPQR V1 (`realSpqr*` at `realPqxdhPrims.K`), and SHA-512 compression (`Q.F512`) is
used only in XEdDSA prekey-bundle verification (`DY.Signature` and `HonestBundle`). -/
@[expose] def HooksMatchInterpretation (interp : ExternInterpretation) (W : CliHooks) : Prop :=
  W.C.F = sha256CompressFunction interp ∧
  (∀ p k iv : ByteString, k.length = 32 → iv.length = 16 → interp aesCbcEncryptSymbol [p, k, iv] =
      some (CryptoGames.LibsignalSession.aesCbcEncrypt W.C.E (CryptoGames.HKDF.bytesToKey32 k)
        (CryptoGames.CBC.bytesToBlock iv) p)) ∧
  (∀ c k iv : ByteString, k.length = 32 → iv.length = 16 → interp aesCbcDecryptSymbol [c, k, iv] =
      CryptoGames.LibsignalSession.aesCbcDecrypt W.C.D (CryptoGames.HKDF.bytesToKey32 k)
        (CryptoGames.CBC.bytesToBlock iv) c) ∧
  (∀ a b : List.Vector (BitVec 8) 32, interp x25519AgreementSymbol [a.toList, b.toList] = some (W.C.X a b).toList) ∧
  (∀ a : List.Vector (BitVec 8) 32, interp x25519PublicKeySymbol [a.toList] = some (W.C.pubKey a).toList) ∧
  (∀ (pk : List.Vector (BitVec 8) 1568) (rand : List.Vector (BitVec 8) 32),
    interp kyberEncapsSymbol [pk.toList, rand.toList] =
      some ((W.Q.encaps pk rand).1.toList ++ (W.Q.encaps pk rand).2.toList)) ∧
  (∀ (sk : List.Vector (BitVec 8) 3168) (ct : List.Vector (BitVec 8) 1568),
    interp kyberDecapsSymbol [sk.toList, ct.toList] = some (W.Q.decaps sk ct).toList)

/-- The closed CLI primitives executed by the linked ELF code (`realCrypto` and `realPqxdhPrims`
from `CliBinaryPq.lean`). -/
@[expose] noncomputable def realCliHooks : CliHooks := ⟨realCrypto, realPqxdhPrims⟩

/-- Extern interpretation `interp` agrees with the closed primitives executed by the linked ELF
(`HooksMatchInterpretation interp realCliHooks`; `realCliHooks.C.E = aes256Enc` and
`realCliHooks.C.D = aes256Dec` hold definitionally). -/
@[expose] def RealPrimsMatch (interp : ExternInterpretation) : Prop := HooksMatchInterpretation interp realCliHooks

/-- The real primitives obey the symbolic laws: some extern interpretation satisfies
`ExternContractsHoldCli` and agrees with `realCliHooks`. -/
@[expose] def RealPrimsAdmissibleLegacy : Prop :=
  ∃ interp : ExternInterpretation, ExternContractsHoldCli interp ∧ RealPrimsMatch interp

/-- Progress (no CPU fault, trap, `.OutOfMemory`, or non-termination unless the run reaches a
non-terminating `SampleNTT` entry, `CliReachesSampleNttStuck elf i`, DEV-CLI22) on every guarded
`CliCall` (`ValidCall` / `InputsFor`) at any turn reachable from `initDirs` under `elfRel elf` (no
`RealHooksAgreeOnInput` filter), for every extern interpretation satisfying the symbolic laws and
agreeing with the real primitives. -/
@[expose] def CliElfProgressLegacy (elf : ElfImage) : Prop :=
  ∀ interp : ExternInterpretation, ExternContractsHoldCli interp → RealPrimsMatch interp →
  ∀ r : ProtocolSetup, ProtocolSetupWF r →
  ∀ t : CliTurn, CliReachable (elfRel elf) interp r (CliTurn.init (initDirs interp r)) t →
  ∀ (c : CliCall) (i : CryptoVerification.SignalSession.Inputs),
    ValidCall interp r t c → InputsFor c (t.dirs c.party) i →
    cliRun elf i ≠ none ∨ CliReachesSampleNttStuck elf i

/-- Decodes the 1-byte SPQR direction parameter (`[0#8]` for `.a2b`, `[1#8]` for `.b2a`). -/
@[expose] def spqrDirOfParams? (p : HwBytes) : Option CryptoVerification.LibsignalSpqrV1.Direction :=
  if p = [0#8] then some .a2b
  else if p = [1#8] then some .b2a
  else none

/-- Decodes 4 little-endian bytes to a 32-bit SPQR chain index. -/
@[expose] def spqrIdxOfBytes? (idxBytes : HwBytes) : Option (BitVec 32) :=
  match idxBytes with
  | [b0, b1, b2, b3] =>
      some (BitVec.ofNat 32 (b0.toNat + (b1.toNat <<< 8) + (b2.toNat <<< 16) + (b3.toNat <<< 24)))
  | _ => none

/-- Serialized initial SPQR V1 state (`CryptoVerification.LibsignalSpqrV1.initialState` at
`spqrDeps realCrypto.F realPqxdhPrims.K` with `version = .v1`, `minVersion = .v1`, and
`DEFAULT_CHAIN_PARAMS`) for authentication key `k` and 1-byte direction parameter `p`. -/
@[expose] noncomputable def realSpqrInit (k p : HwBytes) : HwBytes :=
  match spqrDirOfParams? p with
  | some dir =>
      match CryptoVerification.LibsignalSpqrV1.initialState
        (CryptoVerification.LibsignalSpqrV1.spqrDeps realCrypto.F realPqxdhPrims.K)
        { direction := dir
          version := .v1
          minVersion := .v1
          authKey := k
          chainParams := CryptoVerification.LibsignalSpqrV1.DEFAULT_CHAIN_PARAMS } with
      | .ok st => st
      | .error _ => []
  | none => []

/-- Epoch-0 SPQR V1 chain key at 4-byte little-endian index `idxBytes` on `dir.switch` for
authentication key `k` and 1-byte direction parameter `p`, evaluated with `realCrypto.F`. -/
@[expose] def realSpqrChainKey (k p idxBytes : HwBytes) : HwBytes :=
  match spqrDirOfParams? p, spqrIdxOfBytes? idxBytes with
  | some dir, some idx =>
      match CryptoVerification.LibsignalSpqrV1.Chain.new
        (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith realCrypto.F) k dir.switch
        CryptoVerification.LibsignalSpqrV1.DEFAULT_CHAIN_PARAMS.intoPb with
      | .ok chain0 =>
          match chain0.recvKey (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith realCrypto.F) 0#64 idx with
          | .ok (_, key) => key
          | .error _ => []
      | .error _ => []
  | _, _ => []

/-- Post-state bytes of SPQR V1 `send` (`spqrV1 realCrypto.F realPqxdhPrims.K`), or `[]` on error. -/
@[expose] noncomputable def realSpqrSendState (st coins : HwBytes) : HwBytes :=
  match (spqrV1 realCrypto.F realPqxdhPrims.K).send st coins with
  | some (st', _, _) => st'
  | none => []

/-- Emitted step key bytes of SPQR V1 `send` (`spqrV1 realCrypto.F realPqxdhPrims.K`), or `[]`
when no step secret is emitted or on error. -/
@[expose] noncomputable def realSpqrSendKey (st coins : HwBytes) : HwBytes :=
  match (spqrV1 realCrypto.F realPqxdhPrims.K).send st coins with
  | some (_, some v, _) => v.toList
  | _ => []

/-- Serialized protocol message bytes of SPQR V1 `send` (`spqrV1 realCrypto.F realPqxdhPrims.K`),
or `[]` on error. -/
@[expose] noncomputable def realSpqrSendMsg (st coins : HwBytes) : HwBytes :=
  match (spqrV1 realCrypto.F realPqxdhPrims.K).send st coins with
  | some (_, _, msg) => msg
  | none => []

/-- Post-state bytes of SPQR V1 `recv` (`spqrV1Recv realCrypto.F realPqxdhPrims.K`), or `[]` on
error. -/
@[expose] noncomputable def realSpqrRecvState (st msg : HwBytes) : HwBytes :=
  match (CryptoVerification.LibsignalSpqrV1.spqrV1Recv realCrypto.F realPqxdhPrims.K).recv st msg with
  | .ok (st', _) => st'
  | .error _ => []

/-- Emitted step key bytes of SPQR V1 `recv` (`spqrV1Recv realCrypto.F realPqxdhPrims.K`), or `[]`
when no step secret is emitted or on error. -/
@[expose] noncomputable def realSpqrRecvKey (st msg : HwBytes) : HwBytes :=
  match (CryptoVerification.LibsignalSpqrV1.spqrV1Recv realCrypto.F realPqxdhPrims.K).recv st msg with
  | .ok (_, some k) => k
  | _ => []

/-- Opaque symbol semantics for the three per-setup handshake operations (`kemPk`, `kemDecap`,
`sign`); `withRealSpqr` supplies the seven SPQR V1 operations (`realSpqr*`) and
`vk := pubBytes interp`. -/
structure SetupSymbolSemantics where
  kemPk : HwBytes → HwBytes
  kemDecap : HwBytes → HwBytes → HwBytes
  sign : HwBytes → HwBytes → HwBytes → HwBytes

/-- Extends `T : SetupSymbolSemantics` to `OpaqueSymbolSemantics` with the seven SPQR operations
(`init`, `chainKey`, `sendState`, `sendKey`, `sendMsg`, `recvState`, `recvKey`) set to the SPQR V1
byte model (`CryptoVerification.LibsignalSpqrV1`) at `realCrypto.F` and `realPqxdhPrims.K`
(HMAC-SHA-256 over `realCrypto.F`) and `vk` set to `pubBytes interp` (the X25519 public key of the
RFC 7748-clamped secret key under `interp`). -/
@[expose] noncomputable def withRealSpqr
    (interp : ExternInterpretation) (T : SetupSymbolSemantics) : OpaqueSymbolSemantics where
  init := realSpqrInit
  chainKey := realSpqrChainKey
  sendState := realSpqrSendState
  sendKey := realSpqrSendKey
  sendMsg := realSpqrSendMsg
  recvState := realSpqrRecvState
  recvKey := realSpqrRecvKey
  kemPk := T.kemPk
  kemDecap := T.kemDecap
  vk := pubBytes interp
  sign := T.sign

/-- CLI trace refinement over run relation `R` from `initDirs` at the real primitives, with `S`
given by `withRealSpqr interp T`. -/
@[expose] def CompRefinesCliForLegacy (R : Inputs → Option Outcome → Prop) : Prop :=
  ∀ interp : ExternInterpretation, ExternContractsHoldCli interp → RealPrimsMatch interp →
  ∀ r : ProtocolSetup, ProtocolSetupWF r →
  ∃ T : SetupSymbolSemantics,
    let S := withRealSpqr interp T
    ∀ evs : List CliEvent, CliTraces R interp r (CliTurn.init (initDirs interp r)) evs → InvertsGuarded interp r evs →
        (∃ g ss vis, Explains interp r S g ss vis evs) ∨ CollisionAfterExplainedPrefix interp r S evs

/-- Whole-protocol refinement and progress for ELF image `bytes` at the real primitives: the real
primitives obey the symbolic laws (`RealPrimsAdmissibleLegacy`); `bytes` parses as `elf` (with its 5
`SampleNTT` addresses resolved fail-closed from `.symtab` via `Obj.lookupUnique`); progress holds
(`CliElfProgressLegacy`); and every guarded execution trace of `cliRun` from `initDirs` (`CliTraces`
with `ValidCall` / `InputsFor` / `LeaksFrom`, and `InvertsGuarded`; no `RealHooksAgreeOnInput`
filter under `elfRel elf`) is explained by the composed model with real SPQR V1 semantics
(`withRealSpqr`) or hits a cryptographic collision after an explained prefix. -/
@[expose] def CompRefinesCliBinaryLegacy (bytes : List (BitVec 8)) : Prop := RealPrimsAdmissibleLegacy ∧
  ∃ elf : ElfImage, ElfImage.parse bytes = .ok elf ∧ CliElfProgressLegacy elf ∧ CompRefinesCliForLegacy (elfRel elf)

end DY.Libsignal.Composed.Refinement.Cli
