/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RealSetup
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.ImplTrace.RealHybrid -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.ImplTrace.X25519Cert -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.SHARED.SpqrBytesDefs -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.ALaCarte.Basic
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma

/-!
# Certified Real-Primitive Table Bridges for `synthetic-keep-opk` (`RealTableBridge.lean`)

Bridges any `RealPrimsMatch interp` directly to the certified lookup tables of `DefsI0` /
`X25519Cert` / `RealHybrid` (X25519 public keys, all 11 X25519 DH pairs, all 193 SHA-256
compressions, AES-256-CBC encryption, and both Kyber-1024 encaps/decaps witness rows) so
`CleanGhost`, `DagDefs`, and `MemoCheck` run in milliseconds without re-evaluating primitive rounds
in the kernel.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.RealTableBridge

open ByteSpecs (hmacWith)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames.RFC7748 (decodeU255 x25519PubFromSecretRef x25519Ref)
open CryptoGames.MLKEM (kyber1024DecapsVec kyber1024EncapsVec)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement
  (aesCbcEncryptSymbol sha256CompressFunction x25519AgreementSymbol x25519PublicKeySymbol)
open DY.Libsignal.PQXDH.Refinement (kyberDecapsSymbol kyberEncapsSymbol)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup clamp kyberDecapsBytes kyberEncapsBytes)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberPk compKyberPk_length compKyberSk)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.DefsI0
  (keepOpkAesPerm keepOpkKyberCt0 keepOpkKyberCt1 keepOpkKyberE0 keepOpkKyberE1
   keepOpkKyberEncaps keepOpkKyberSs0 keepOpkKyberSs1 keepOpkLookupDh keepOpkLookupPub
   keepOpkPubOfIdx keepOpkPubOfIdx_length keepOpkSecretIdx)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.X25519Cert
  (keepOpkLookupPub_eq_x25519Pubkey_of_secretIdx keepOpkSecretIdx_some koCanonicalPointIdxOfU
   koSecretOfIdx koSecretOfIdx_length koX25519DhFast koX25519DhFast_eq_ref)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.ImplTrace.RealHybrid
  (koKyberDecapsHybrid koKyberDecapsHybrid_eq koKyberEncapsHybrid koKyberEncapsHybrid_eq
   koSha256CompressTabled koSha256CompressTabled_eq_spqr)

/-! ## 1. X25519 Public-Key & Agreement Bridges -/

theorem interp_x25519Pub_of_secretIdx {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {s : HwBytes}
    (hidx : (keepOpkSecretIdx s).isSome = true) :
    (interp x25519PublicKeySymbol [s]).getD [] = keepOpkLookupPub s := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hidx
  have hs_eq := keepOpkSecretIdx_some hi
  have hs_len : s.length = 32 := hs_eq ▸ koSecretOfIdx_length i
  let secV : List.Vector (BitVec 8) 32 := ⟨s, hs_len⟩
  have hpub := hReal.2.2.2.2.1 secV
  change interp x25519PublicKeySymbol [s] = some (x25519PubFromSecretRef secV).toList at hpub
  rw [hpub, Option.getD_some, keepOpkLookupPub_eq_x25519Pubkey_of_secretIdx hi]
  rfl

/-- All 11 unordered `(secretIdx, pubIdx)` DH pairs exercised by `KeepOpkCli`. -/
def koDhHitPair (i j : Fin 10) : Bool :=
  let lo := min i.val j.val
  let hi := max i.val j.val
  (lo == 0 && hi == 2) ||
  (lo == 1 && hi == 4) ||
  (lo == 2 && hi == 4) ||
  (lo == 2 && hi == 5) ||
  (lo == 5 && hi == 6) ||
  (lo == 3 && hi == 4) ||
  (lo == 1 && hi == 7) ||
  (lo == 2 && hi == 7) ||
  (lo == 3 && hi == 7) ||
  (lo == 2 && hi == 8) ||
  (lo == 8 && hi == 9)

def koDhHitBool (s p : HwBytes) : Bool :=
  match keepOpkSecretIdx s, koCanonicalPointIdxOfU (decodeU255 p) with
  | some i, some j => (p == keepOpkPubOfIdx j) && koDhHitPair i j
  | _, _ => false

private def koDhCertCheck (i j : Fin 10) : Bool :=
  !(koDhHitPair i j) ||
  ((koX25519DhFast ⟨koSecretOfIdx i, koSecretOfIdx_length i⟩
    ⟨keepOpkPubOfIdx j, keepOpkPubOfIdx_length j⟩).toList ==
    keepOpkLookupDh (koSecretOfIdx i) (keepOpkPubOfIdx j))

private theorem koDhHitPair_cert :
    ((List.finRange 10).all fun i =>
      (List.finRange 10).all fun j => koDhCertCheck i j) = true := by
  decide +kernel

theorem interp_x25519Dh_of_hit {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {s p : HwBytes}
    (hhit : koDhHitBool s p = true) :
    (interp x25519AgreementSymbol [s, p]).getD [] = keepOpkLookupDh s p := by
  unfold koDhHitBool at hhit
  cases hs : keepOpkSecretIdx s with
  | none => rw [hs] at hhit; cases hhit
  | some i =>
    cases hp : koCanonicalPointIdxOfU (decodeU255 p) with
    | none => rw [hs, hp] at hhit; cases hhit
    | some j =>
      rw [hs, hp] at hhit
      obtain ⟨hp_eq_b, hpair⟩ := Bool.and_eq_true_iff.mp hhit
      have hs_eq := keepOpkSecretIdx_some hs
      have hp_eq : p = keepOpkPubOfIdx j := beq_iff_eq.mp hp_eq_b
      subst hs_eq hp_eq
      let secV : List.Vector (BitVec 8) 32 := ⟨koSecretOfIdx i, koSecretOfIdx_length i⟩
      let pubV : List.Vector (BitVec 8) 32 := ⟨keepOpkPubOfIdx j, keepOpkPubOfIdx_length j⟩
      have hdh := hReal.2.2.2.1 secV pubV
      change interp x25519AgreementSymbol [koSecretOfIdx i, keepOpkPubOfIdx j] =
        some (x25519Ref secV pubV).toList at hdh
      rw [hdh, Option.getD_some, ← koX25519DhFast_eq_ref]
      have hi := List.all_eq_true.mp koDhHitPair_cert i (List.mem_finRange i)
      have hij : koDhCertCheck i j = true := List.all_eq_true.mp hi j (List.mem_finRange j)
      unfold koDhCertCheck at hij
      rw [hpair] at hij
      exact beq_iff_eq.mp hij

/-! ## 2. SHA-256 / HMAC & AES-256-CBC Bridges -/

def koHmacTabled (key msg : HwBytes) : HwBytes :=
  hmacWith koSha256CompressTabled key msg

theorem hmac_real_eq_koHmacTabled {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) (key msg : HwBytes) :
    hmacWith (sha256CompressFunction interp) key msg = koHmacTabled key msg := by
  unfold koHmacTabled
  rw [← hReal.1, koSha256CompressTabled_eq_spqr]
  rfl

theorem interp_aesEnc_eq_keepOpkAesPerm {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {k iv pt : HwBytes}
    (hk : k.length = 32) (hiv : 16 ≤ iv.length) :
    (interp aesCbcEncryptSymbol [pt, k, iv.take 16]).getD [] =
      keepOpkAesPerm k (iv.take 16) pt := by
  have hiv16 : (iv.take 16).length = 16 := by simp [Nat.min_eq_left hiv]
  have henc := hReal.2.1 pt k (iv.take 16) hk hiv16
  rw [henc, Option.getD_some]
  rfl

/-! ## 3. Kyber-1024 Row 0 & Row 1 Bridges -/

private theorem compKyberSk_len : compKyberSk.length = 3168 := by decide +kernel
private theorem keepOpkKyberE0_len : keepOpkKyberE0.length = 32 := by decide +kernel
private theorem keepOpkKyberE1_len : keepOpkKyberE1.length = 32 := by decide +kernel
private theorem keepOpkKyberCt0_len : keepOpkKyberCt0.length = 1568 := by decide +kernel
private theorem keepOpkKyberCt1_len : keepOpkKyberCt1.length = 1568 := by decide +kernel

private theorem koKyberEnc_row0_eq :
    let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, compKyberPk_length⟩
    let eV : List.Vector (BitVec 8) 32 := ⟨keepOpkKyberE0, keepOpkKyberE0_len⟩
    (koKyberEncapsHybrid pkV eV).1.toList ++ (koKyberEncapsHybrid pkV eV).2.toList =
      keepOpkKyberEncaps keepOpkKyberE0 := by
  unfold koKyberEncapsHybrid Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber.kyberEncapsHybrid
  decide +kernel

private theorem koKyberEnc_row1_eq :
    let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, compKyberPk_length⟩
    let eV : List.Vector (BitVec 8) 32 := ⟨keepOpkKyberE1, keepOpkKyberE1_len⟩
    (koKyberEncapsHybrid pkV eV).1.toList ++ (koKyberEncapsHybrid pkV eV).2.toList =
      keepOpkKyberEncaps keepOpkKyberE1 := by
  unfold koKyberEncapsHybrid
  decide +kernel

private theorem koKyberDec_row0_eq :
    let skV : List.Vector (BitVec 8) 3168 := ⟨compKyberSk, compKyberSk_len⟩
    let ctV : List.Vector (BitVec 8) 1568 := ⟨keepOpkKyberCt0, keepOpkKyberCt0_len⟩
    (koKyberDecapsHybrid skV ctV).toList = keepOpkKyberSs0 := by
  unfold koKyberDecapsHybrid Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyber.kyberDecapsHybrid
  decide +kernel

private theorem koKyberDec_row1_eq :
    let skV : List.Vector (BitVec 8) 3168 := ⟨compKyberSk, compKyberSk_len⟩
    let ctV : List.Vector (BitVec 8) 1568 := ⟨keepOpkKyberCt1, keepOpkKyberCt1_len⟩
    (koKyberDecapsHybrid skV ctV).toList = keepOpkKyberSs1 := by
  unfold koKyberDecapsHybrid
  decide +kernel

theorem interp_kyberEncaps_real_ko {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) {pk e : HwBytes}
    (hpk : pk = compKyberPk)
    (he01 : (e == keepOpkKyberE0 || e == keepOpkKyberE1) = true) :
    interp kyberEncapsSymbol [pk, e] = some (keepOpkKyberEncaps e) := by
  subst hpk
  let pkV : List.Vector (BitVec 8) 1568 := ⟨compKyberPk, compKyberPk_length⟩
  rcases Bool.or_eq_true_iff.mp he01 with he0 | he1
  · have he_eq : e = keepOpkKyberE0 := beq_iff_eq.mp he0
    subst he_eq
    let eV : List.Vector (BitVec 8) 32 := ⟨keepOpkKyberE0, keepOpkKyberE0_len⟩
    have henc := hReal.2.2.2.2.2.1 pkV eV
    change interp kyberEncapsSymbol [compKyberPk, keepOpkKyberE0] =
      some ((kyber1024EncapsVec pkV eV).1.toList ++ (kyber1024EncapsVec pkV eV).2.toList) at henc
    rw [← koKyberEncapsHybrid_eq] at henc
    exact henc.trans (congrArg some koKyberEnc_row0_eq)
  · have he_eq : e = keepOpkKyberE1 := beq_iff_eq.mp he1
    subst he_eq
    let eV : List.Vector (BitVec 8) 32 := ⟨keepOpkKyberE1, keepOpkKyberE1_len⟩
    have henc := hReal.2.2.2.2.2.1 pkV eV
    change interp kyberEncapsSymbol [compKyberPk, keepOpkKyberE1] =
      some ((kyber1024EncapsVec pkV eV).1.toList ++ (kyber1024EncapsVec pkV eV).2.toList) at henc
    rw [← koKyberEncapsHybrid_eq] at henc
    exact henc.trans (congrArg some koKyberEnc_row1_eq)

theorem kyberEncapsDecaps_row0 {interp : ExternInterpretation} {r : ProtocolSetup}
    (hReal : RealPrimsMatch interp)
    (hpk : r.opaqueBytes r.pqpkPubTerm = compKyberPk)
    (hsk : r.kyberSecB.drop 1 = compKyberSk) :
    kyberEncapsBytes interp r keepOpkKyberE0 = some (keepOpkKyberCt0, keepOpkKyberSs0) ∧
    kyberDecapsBytes interp r keepOpkKyberCt0 = some keepOpkKyberSs0 := by
  have henc := interp_kyberEncaps_real_ko (e := keepOpkKyberE0) hReal hpk (by decide +kernel)
  have h1 : kyberEncapsBytes interp r keepOpkKyberE0 = some (keepOpkKyberCt0, keepOpkKyberSs0) := by
    unfold kyberEncapsBytes
    rw [henc]
    have hraw : keepOpkKyberEncaps keepOpkKyberE0 = keepOpkKyberCt0 ++ keepOpkKyberSs0 := by
      decide +kernel
    rw [hraw]
    simp [List.take_left' keepOpkKyberCt0_len, List.drop_left' keepOpkKyberCt0_len]
  have h2 : kyberDecapsBytes interp r keepOpkKyberCt0 = some keepOpkKyberSs0 := by
    let skV : List.Vector (BitVec 8) 3168 := ⟨compKyberSk, compKyberSk_len⟩
    let ctV : List.Vector (BitVec 8) 1568 := ⟨keepOpkKyberCt0, keepOpkKyberCt0_len⟩
    have hdec := hReal.2.2.2.2.2.2 skV ctV
    change interp kyberDecapsSymbol [compKyberSk, keepOpkKyberCt0] =
      some (kyber1024DecapsVec skV ctV).toList at hdec
    rw [← koKyberDecapsHybrid_eq] at hdec
    unfold kyberDecapsBytes
    rw [hsk, hdec, koKyberDec_row0_eq]
  exact ⟨h1, h2⟩

theorem kyberEncapsDecaps_row1 {interp : ExternInterpretation} {r : ProtocolSetup}
    (hReal : RealPrimsMatch interp)
    (hpk : r.opaqueBytes r.pqpkPubTerm = compKyberPk)
    (hsk : r.kyberSecB.drop 1 = compKyberSk) :
    kyberEncapsBytes interp r keepOpkKyberE1 = some (keepOpkKyberCt1, keepOpkKyberSs1) ∧
    kyberDecapsBytes interp r keepOpkKyberCt1 = some keepOpkKyberSs1 := by
  have henc := interp_kyberEncaps_real_ko (e := keepOpkKyberE1) hReal hpk (by decide +kernel)
  have h1 : kyberEncapsBytes interp r keepOpkKyberE1 = some (keepOpkKyberCt1, keepOpkKyberSs1) := by
    unfold kyberEncapsBytes
    rw [henc]
    have hraw : keepOpkKyberEncaps keepOpkKyberE1 = keepOpkKyberCt1 ++ keepOpkKyberSs1 := by
      decide +kernel
    rw [hraw]
    simp [List.take_left' keepOpkKyberCt1_len, List.drop_left' keepOpkKyberCt1_len]
  have h2 : kyberDecapsBytes interp r keepOpkKyberCt1 = some keepOpkKyberSs1 := by
    let skV : List.Vector (BitVec 8) 3168 := ⟨compKyberSk, compKyberSk_len⟩
    let ctV : List.Vector (BitVec 8) 1568 := ⟨keepOpkKyberCt1, keepOpkKyberCt1_len⟩
    have hdec := hReal.2.2.2.2.2.2 skV ctV
    change interp kyberDecapsSymbol [compKyberSk, keepOpkKyberCt1] =
      some (kyber1024DecapsVec skV ctV).toList at hdec
    rw [← koKyberDecapsHybrid_eq] at hdec
    unfold kyberDecapsBytes
    rw [hsk, hdec, koKyberDec_row1_eq]
  exact ⟨h1, h2⟩

/-! ## 4. `RealSpqrMatch` (C1) and Certified `koSpqrChainKey` -/

open DY.Libsignal.Composed in
noncomputable def realSpqrInit (k p : HwBytes) : HwBytes :=
  match Symbolic.Swarm.SHARED.SpqrBytes.spqrDirOfParams? p with
  | some dir =>
      match CryptoVerification.LibsignalSpqrV1.initialState
        (CryptoVerification.LibsignalSpqrV1.spqrDeps
          CryptoVerification.SignalSession.realCrypto.F
          CryptoVerification.SignalSession.realPqxdhPrims.K)
        { direction := dir
          version := .v1
          minVersion := .v1
          authKey := k
          chainParams := CryptoVerification.LibsignalSpqrV1.DEFAULT_CHAIN_PARAMS } with
      | .ok st => st
      | .error _ => []
  | none => []

def realSpqrChainKey (k p idxBytes : HwBytes) : HwBytes :=
  match Symbolic.Swarm.SHARED.SpqrBytes.spqrDirOfParams? p,
        Symbolic.Swarm.SHARED.SpqrBytes.spqrIdxOfBytes? idxBytes with
  | some dir, some idx =>
      match CryptoVerification.LibsignalSpqrV1.Chain.new
        (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith
          CryptoVerification.SignalSession.realCrypto.F) k dir.switch
        CryptoVerification.LibsignalSpqrV1.DEFAULT_CHAIN_PARAMS.intoPb with
      | .ok chain0 =>
          match chain0.recvKey
            (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith
              CryptoVerification.SignalSession.realCrypto.F) 0#64 idx with
          | .ok (_, key) => key
          | .error _ => []
      | .error _ => []
  | _, _ => []

noncomputable def realSpqrSendState (st coins : HwBytes) : HwBytes :=
  match (CryptoVerification.LibsignalSpqrV1.spqrV1
      CryptoVerification.SignalSession.realCrypto.F
      CryptoVerification.SignalSession.realPqxdhPrims.K).send st coins with
  | some (st', _, _) => st'
  | none => []

noncomputable def realSpqrSendKey (st coins : HwBytes) : HwBytes :=
  match (CryptoVerification.LibsignalSpqrV1.spqrV1
      CryptoVerification.SignalSession.realCrypto.F
      CryptoVerification.SignalSession.realPqxdhPrims.K).send st coins with
  | some (_, some v, _) => v.toList
  | _ => []

noncomputable def realSpqrSendMsg (st coins : HwBytes) : HwBytes :=
  match (CryptoVerification.LibsignalSpqrV1.spqrV1
      CryptoVerification.SignalSession.realCrypto.F
      CryptoVerification.SignalSession.realPqxdhPrims.K).send st coins with
  | some (_, _, msg) => msg
  | none => []

noncomputable def realSpqrRecvState (st msg : HwBytes) : HwBytes :=
  match (CryptoVerification.LibsignalSpqrV1.spqrV1Recv
      CryptoVerification.SignalSession.realCrypto.F
      CryptoVerification.SignalSession.realPqxdhPrims.K).recv st msg with
  | .ok (st', _) => st'
  | .error _ => []

noncomputable def realSpqrRecvKey (st msg : HwBytes) : HwBytes :=
  match (CryptoVerification.LibsignalSpqrV1.spqrV1Recv
      CryptoVerification.SignalSession.realCrypto.F
      CryptoVerification.SignalSession.realPqxdhPrims.K).recv st msg with
  | .ok (_, some k) => k
  | _ => []

/-- Agreement of `S : OpaqueSymbolSemantics` on all seven SPQR operations (`init`, `chainKey`,
`sendState`, `sendKey`, `sendMsg`, `recvState`, `recvKey`) with real `LibsignalSpqrV1`,
definitionally identical to `DY.Libsignal.Composed.Refinement.Cli.RealSpqrMatch` (C1) and
`SpqrEval.RealSpqrSemantics`. -/
def RealSpqrMatch (S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics) : Prop :=
  S.init = realSpqrInit ∧
  S.chainKey = realSpqrChainKey ∧
  S.sendState = realSpqrSendState ∧
  S.sendKey = realSpqrSendKey ∧
  S.sendMsg = realSpqrSendMsg ∧
  S.recvState = realSpqrRecvState ∧
  S.recvKey = realSpqrRecvKey

abbrev RealSpqrSemantics := RealSpqrMatch

/-- Computable SPQR epoch-0 chain-key evaluator backed by `koSha256CompressTabled`. -/
def koSpqrChainKey (k p idxBytes : HwBytes) : HwBytes :=
  match Symbolic.Swarm.SHARED.SpqrBytes.spqrDirOfParams? p,
        Symbolic.Swarm.SHARED.SpqrBytes.spqrIdxOfBytes? idxBytes with
  | some dir, some idx =>
      match CryptoVerification.LibsignalSpqrV1.Chain.new
        (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith koSha256CompressTabled) k dir.switch
        CryptoVerification.LibsignalSpqrV1.DEFAULT_CHAIN_PARAMS.intoPb with
      | .ok chain0 =>
          match chain0.recvKey
            (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith koSha256CompressTabled) 0#64 idx with
          | .ok (_, key) => key
          | .error _ => []
      | .error _ => []
  | _, _ => []

theorem koSpqrChainKey_eq_real (k p idxBytes : HwBytes) :
    koSpqrChainKey k p idxBytes = realSpqrChainKey k p idxBytes := by
  unfold koSpqrChainKey realSpqrChainKey
  rw [koSha256CompressTabled_eq_spqr]
  rfl

open DY.Libsignal.Composed in
theorem gamma_spqrChainKey_real_ko (interp : ExternInterpretation)
    {S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics}
    (g : DY.Libsignal.Composed.Refinement.Ghost) (hSpqr : RealSpqrMatch S)
    (a p i : DY.Bytes) :
    DY.Libsignal.Composed.Refinement.gamma interp S g (DY.Spqr.spqrChainKey a p i) =
      DY.Libsignal.Composed.Refinement.spqrKeyBytes
        (koSpqrChainKey
          (DY.Libsignal.Composed.Refinement.gamma interp S g a)
          (DY.Libsignal.Composed.Refinement.gamma interp S g p)
          (DY.Libsignal.Composed.Refinement.gamma interp S g i)) := by
  rw [Symbolic.Swarm.CREF.TR.gamma_spqrChainKey, hSpqr.2.1, ← koSpqrChainKey_eq_real]

/-! ## 5. Scoped `KyberMismatchOn` and `StepReadsBobStartMismatch` (C2) -/

open DY.Libsignal.Composed in
/-- Representation-scoped Kyber-1024 correctness failure on `x.ct` (definitionally identical to
`DY.Libsignal.Composed.Refinement.KyberMismatchOn` in `csutton/spec-kyber-mismatch-scoped` and
`NoCollision.KyberMismatchOn`). -/
def KyberMismatchOn (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics)
    (g : DY.Libsignal.Composed.Refinement.Ghost)
    (p : DY.Libsignal.Composed.Refinement.PreKeyFields)
    (x : DY.Libsignal.Composed.Refinement.PreKeyRep) : Prop :=
  ∃ (eTerm : DY.Bytes) (ct ss : HwBytes),
    x.ct = (DY.PQKem.kemEncap r.pqpkPubTerm eTerm).1 ∧
    (DY.Libsignal.Composed.Refinement.gamma interp S g eTerm).length = 32 ∧
    p.kyberCiphertext = some (DY.Libsignal.Composed.Refinement.kyberKey ct) ∧
    kyberEncapsBytes interp r (DY.Libsignal.Composed.Refinement.gamma interp S g eTerm) =
      some (ct, ss) ∧
    kyberDecapsBytes interp r ct ≠ some ss

open DY.Libsignal.Composed in
/-- Body of `StepReadsCollisionOn` on `Step.bobStart` in `csutton/spec-kyber-mismatch-scoped`. -/
def StepReadsBobStartMismatch (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics)
    (g : DY.Libsignal.Composed.Refinement.Ghost)
    (tr : DY.ExecTrace) (input : HwBytes)
    (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) : Prop :=
  ∃ (p : DY.Libsignal.Composed.Refinement.PreKeyFields) (ek ct msg : DY.Bytes),
    DY.Libsignal.Composed.Refinement.parsePreKeyWire input = some p ∧
    tr.getMessageSentAt mh.ek = some ek ∧
    tr.getMessageSentAt mh.ct = some ct ∧
    tr.getMessageSentAt mh.msg = some msg ∧
    KyberMismatchOn interp r S g p ⟨ek, ct, msg⟩

open DY.Libsignal.Composed in
theorem kemEncap_fst_inj {pk₁ e₁ pk₂ e₂ : DY.Bytes}
    (h : (DY.PQKem.kemEncap pk₁ e₁).1 = (DY.PQKem.kemEncap pk₂ e₂).1) :
    pk₁ = pk₂ ∧ e₁ = e₂ := by
  have hv := congrArg (fun b : DY.Bytes => b.view? DY.PQKem.Encap.SubF) h
  dsimp only [DY.PQKem.kemEncap] at hv
  rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
  injection hv with hsub
  cases hsub
  exact ⟨rfl, rfl⟩

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.RealTableBridge
