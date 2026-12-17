/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesAlgKit
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import DyLeanLemmas.DY.Bytes.Basic

/-!
# `Ord`-Free `+Δ` Shift `MemoCollisionOnKeygen` & Receive-Path Refutations (`ShiftLiftNoOrd`)

Eliminates `NoDhFlip` (which depends on the opaque `Ord DY.Bytes` instance) and
`shiftMemoTermOkBool` (which depends on the opaque `DY.Bytes.rec`) from `+Δ` shift proofs:

1. `ShiftTermOk t`: `Ord`-free structural precondition (`DhNormalized ∧ NoOpaqueInDh ∧
   StrictShiftSafe ∧ NoRand11_17`) with constructors for all 23 `DY.Bytes` constructors
   and Signal/TripleRatchet/PQXDH combinators;
2. `DhFlipKeysOk P t`: tracks the secret keys `sk` inside `Dh.SubF { pk := dhPk _, sk }` subterms
   structurally (exact equivalence with `∀ b ∈ dhSkSubterms t, P b`), with all 23 unfolding
   equations and zero-`Ord` constructor `dhFlipKeysOk_dh` / `dhFlipKeysOk_agree`;
3. `gamma'_memo_shiftTerm_dhKeys`: 3-way memo decomposition (`M1` legacy image, `M2` timestamp-16
   Kyber seed, `M3` flipped `dhPk s` for `s ∈ dhKeys`) built directly on
   `ShiftLiftGamma.gamma'_memo_shiftTerm`;
4. `DhKeysDisjoint` plus turnkey builder `dhKeysDisjoint_of_bytesBool`;
5. Drop-in `*_noOrd` wrappers for `ShiftLiftMemo` and `ShiftLiftNoCol`:
   `not_memoCollisionOnKeygen_of_shift_noOrd`, `not_recvCollisionOnKeygen_of_shift_noOrd`,
   and `not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd

open scoped DY.Libsignal.Composed

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open DY.Libsignal.PQXDH (PQXDHState agree encodeEC pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open DY.Libsignal.TripleRatchet
  (TRSignalMsg TRState chainKeyAt computeMac createChain hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac
   kdfCk lit litByte parseTrSignalMsg trHonestWireMsg trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn ConcretizedTerm Ghost GhostAndSemMatchSetup
   MemoCollisionOn OpaqueSymbolSemantics PreKeyRep ProtocolSetup RecvCollisionOn TrialCtx VisEntry
   bobTrials gamma gamma' litOf plaintextTerms prefixTerms randTerm setupTrace storedStates
   trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot)
open DY.Libsignal.Composed.Refinement.Keygen
  (BobSessionStartCollidesOrImplicitRejectsOnKeygen ExternContractsHoldKeygen KeygenBoot
   KeygenPublicMatches KeygenSetup MemoCollisionOnKeygen RealPrimsMatchKg RecvCollisionOnKeygen
   keygenLrKyberSeed realOpaqueSem setupTraceN)
open Symbolic.BugInjection (PQXDHSpqrSetup fillFresh)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (stateAnchorPair suffix_drop_eq trStateProxyRoots)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (ComposedPredSpec composedBytes_ind composedPred composedRec_concat composedRec_dhPk
   composedRec_dh_pack composedRec_kdf composedRec_kemEncap composedRec_kemPk composedRec_kemRej
   composedRec_kemSS composedRec_lit composedRec_rand composedRec_sign composedRec_spqrChainKey
   composedRec_spqrInit composedRec_spqrRecvKey composedRec_spqrRecvSt composedRec_spqrSendKey
   composedRec_spqrSendMsg composedRec_spqrSendSt composedRec_sym composedRec_trWire
   composedRec_trunc composedRec_var composedRec_vk pack_concat pack_dhPk pack_kdf pack_kemPk
   pack_sym pack_trunc pack_vk)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesAlgKit
  (AlgPredCore pred_normalizeX25519Key pred_parseTrSignalMsg pred_spqrRecv pred_spqrSend
   pred_symDec)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen bridgeSem extraDelta patchInterpForKeygen)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized NoOpaqueInDh NoRand11_17 ShiftSafe Transparent dhNormalized_concat dhNormalized_dh
   dhNormalized_dhPk dhNormalized_kdf dhNormalized_kemEncap dhNormalized_kemPk dhNormalized_kemSS
   dhNormalized_lit dhNormalized_randTerm dhNormalized_spqrChainKey dhNormalized_spqrInit
   dhNormalized_spqrRecvKey dhNormalized_spqrRecvSt dhNormalized_spqrSendKey
   dhNormalized_spqrSendMsg dhNormalized_spqrSendSt dhNormalized_sym dhNormalized_trWire
   dhNormalized_trunc dhNormalized_var dhSkSubterms dhSkSubterms_concat dhSkSubterms_dhPk
   dhSkSubterms_dh_pack dhSkSubterms_kdf dhSkSubterms_kemEncap dhSkSubterms_kemPk
   dhSkSubterms_kemRej dhSkSubterms_kemSS dhSkSubterms_lit dhSkSubterms_rand dhSkSubterms_sign
   dhSkSubterms_spqrChainKey dhSkSubterms_spqrInit dhSkSubterms_spqrRecvKey
   dhSkSubterms_spqrRecvSt dhSkSubterms_spqrSendKey dhSkSubterms_spqrSendMsg
   dhSkSubterms_spqrSendSt dhSkSubterms_sym dhSkSubterms_trWire dhSkSubterms_trunc
   dhSkSubterms_var dhSkSubterms_vk gamma'_shape_of_transparent mapRandIdx_dhPk
   noOpaqueInDh_concat noOpaqueInDh_dh noOpaqueInDh_dhPk noOpaqueInDh_kdf noOpaqueInDh_kemEncap
   noOpaqueInDh_kemPk noOpaqueInDh_kemSS noOpaqueInDh_lit noOpaqueInDh_randTerm
   noOpaqueInDh_spqrChainKey noOpaqueInDh_spqrInit noOpaqueInDh_spqrRecvKey
   noOpaqueInDh_spqrRecvSt noOpaqueInDh_spqrSendKey noOpaqueInDh_spqrSendMsg
   noOpaqueInDh_spqrSendSt noOpaqueInDh_sym noOpaqueInDh_trWire noOpaqueInDh_trunc
   noOpaqueInDh_var noRand11_17_concat noRand11_17_dh noRand11_17_dhPk noRand11_17_kdf
   noRand11_17_kemEncap noRand11_17_kemPk noRand11_17_kemSS noRand11_17_lit noRand11_17_randTerm
   noRand11_17_spqrChainKey noRand11_17_spqrInit noRand11_17_spqrRecvKey noRand11_17_spqrRecvSt
   noRand11_17_spqrSendKey noRand11_17_spqrSendMsg noRand11_17_spqrSendSt noRand11_17_sym
   noRand11_17_trWire noRand11_17_trunc noRand11_17_var shiftGhost shiftIdx shiftSafe_dhPk shiftTerm
   shiftSafe_spqrChainKey shiftSafe_spqrInit shiftSafe_spqrRecvKey shiftSafe_spqrRecvSt
   shiftSafe_spqrSendKey shiftSafe_spqrSendMsg shiftSafe_spqrSendSt shiftSafe_trWire
   shiftSafe_var transparent_dhPk transparent_var)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma
  (gamma'_dhPk_eq gamma'_memo_shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (ShiftTraceRel shiftVisEntry)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (MacLenOk StrictShiftSafe TraceShiftSafe strictShiftSafe_concat strictShiftSafe_dh
   strictShiftSafe_dhPk strictShiftSafe_kdf strictShiftSafe_kemEncap strictShiftSafe_kemPk_16
   strictShiftSafe_kemSS strictShiftSafe_lit strictShiftSafe_randTerm strictShiftSafe_spqrInit
   strictShiftSafe_sym strictShiftSafe_to_shiftSafe strictShiftSafe_trunc)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (DhKeysDisjointCore ExtraLeavesDisjoint not_memoCollisionOnKeygen_of_shift_core
   pred_trStateProxyRoots shiftExtraLeavesBytesDisjointBool shiftExtraLeavesKg)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_core
   not_recvCollisionOnKeygen_of_shift_core shiftPreKeyRep)

private theorem pred_trialTerms {P : DY.Bytes → Prop}
    (hCore : AlgPredCore P)
    (hSymDec : ∀ {k iv ct pt : DY.Bytes},
      (DY.SymEnc.symDec k iv ct : Option DY.Bytes) = some pt → P ct → P pt)
    {salts : List DY.Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hsalts : ∀ s ∈ salts, P s) (hwire : P msg.wire) (hct : P msg.ciphertext)
    (hpeer : P ctx.peerIk) (hmy : P ctx.myIk)
    (hextra : ∀ e ∈ ctx.extra, P e) (hseed : ∀ sd, ctx.seed? = some sd → P sd) :
    ∀ t ∈ trialTerms salts msg ctx, P t := by
  intro t ht
  unfold trialTerms at ht
  rcases List.mem_append.mp ht with he | hrest
  · exact hextra t he
  · cases hsd : ctx.seed? with
    | none => rw [hsd] at hrest; cases hrest
    | some seed =>
      rw [hsd] at hrest
      obtain ⟨salt, hsalt, ht_s⟩ := List.mem_flatMap.mp hrest
      have hmk := hCore.trMsgKeys_ok (hsalts salt hsalt) (hseed seed hsd)
      rcases List.mem_append.mp ht_s with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl
        · exact hmk.1
        · exact hmk.2.1
        · exact hmk.2.2
        · exact hCore.computeMac_ok hmk.2.1 hpeer hmy hwire
      · exact hSymDec (Option.mem_toList.mp h2) hct

/-! ## 1. `Ord`-Free Structural Precondition `ShiftTermOk` -/

/-- `Ord`-free structural precondition for `gamma'_memo_shiftTerm_dhKeys` (no `NoDhFlip`, no
`L₀`/`Δ` parameters). -/
@[expose] def ShiftTermOk (t : DY.Bytes) : Prop :=
  DhNormalized t ∧ NoOpaqueInDh t ∧ StrictShiftSafe t ∧ NoRand11_17 t

theorem shiftTermOk_randTerm_of_ok {ts sz : Nat}
    (h : ¬ ((ts = 11 ∨ ts = 16 ∨ ts = 17) ∧ sz = 64)) :
    ShiftTermOk (randTerm ts sz) :=
  ⟨dhNormalized_randTerm ts sz, noOpaqueInDh_randTerm ts sz, strictShiftSafe_randTerm (Or.inr h),
   (noRand11_17_randTerm ts sz).mpr fun ⟨h1, h2⟩ => h ⟨by rcases h1 with rfl | rfl <;> omega, h2⟩⟩

theorem shiftTermOk_randTerm_of_ge18 {ts sz : Nat} (hge : 18 ≤ ts) :
    ShiftTermOk (randTerm ts sz) :=
  shiftTermOk_randTerm_of_ok (by omega)

theorem shiftTermOk_lit (b : ByteArray) : ShiftTermOk (DY.Literal.literalToBytes b) :=
  ⟨dhNormalized_lit b, noOpaqueInDh_lit b, strictShiftSafe_lit b, noRand11_17_lit b⟩

theorem shiftTermOk_litOf (v : HwBytes) : ShiftTermOk (litOf v) := shiftTermOk_lit _
theorem shiftTermOk_lit_str (s : String) : ShiftTermOk (lit s) := shiftTermOk_lit _
theorem shiftTermOk_litByte (b : UInt8) : ShiftTermOk (litByte b) := shiftTermOk_lit _

theorem shiftTermOk_concat_iff {l r : DY.Bytes} :
    ShiftTermOk (DY.Concat.concat l r) ↔ ShiftTermOk l ∧ ShiftTermOk r := by
  unfold ShiftTermOk
  rw [dhNormalized_concat, noOpaqueInDh_concat, strictShiftSafe_concat, noRand11_17_concat]
  tauto

theorem shiftTermOk_concat {l r : DY.Bytes} (hl : ShiftTermOk l) (hr : ShiftTermOk r) :
    ShiftTermOk (DY.Concat.concat l r) :=
  shiftTermOk_concat_iff.mpr ⟨hl, hr⟩

theorem shiftTermOk_dhPk_iff {s : DY.Bytes} :
    ShiftTermOk (DY.DiffieHellman.dhPk s) ↔ ShiftTermOk s := by
  unfold ShiftTermOk
  rw [dhNormalized_dhPk, noOpaqueInDh_dhPk, strictShiftSafe_dhPk, noRand11_17_dhPk]

theorem shiftTermOk_dhPk {s : DY.Bytes} (hs : ShiftTermOk s) :
    ShiftTermOk (DY.DiffieHellman.dhPk s) :=
  shiftTermOk_dhPk_iff.mpr hs

/-- Zero-`Ord` `ShiftTermOk` constructor for `DY.DiffieHellman.dh pk sk`. -/
theorem shiftTermOk_dh {pk sk : DY.Bytes}
    (hpk : ShiftTermOk pk) (hsk : ShiftTermOk sk)
    (htr : ∀ a, pk = DY.DiffieHellman.dhPk a → Transparent a ∧ Transparent sk) :
    ShiftTermOk (DY.DiffieHellman.dh pk sk) :=
  ⟨dhNormalized_dh hpk.1 hsk.1, noOpaqueInDh_dh hpk.2.1 hsk.2.1 htr,
   strictShiftSafe_dh hpk.2.2.1 hsk.2.2.1, noRand11_17_dh hpk.2.2.2 hsk.2.2.2⟩

theorem shiftTermOk_dh_of_transparent {pk sk : DY.Bytes}
    (hpk : ShiftTermOk pk) (hsk : ShiftTermOk sk)
    (htpk : Transparent pk) (htsk : Transparent sk) :
    ShiftTermOk (DY.DiffieHellman.dh pk sk) :=
  shiftTermOk_dh hpk hsk fun _ ha => ⟨transparent_dhPk.mp (ha ▸ htpk), htsk⟩

theorem shiftTermOk_normalizeX25519Key {t : DY.Bytes} (ht : ShiftTermOk t) :
    ShiftTermOk (DY.X25519.normalizeX25519Key t) :=
  pred_normalizeX25519Key (fun h =>
    ⟨dhNormalized_var.mp h.1, noOpaqueInDh_var.mp h.2.1,
     fun i ks g => (shiftSafe_var i ks g).mp (h.2.2.1 i ks g), noRand11_17_var.mp h.2.2.2⟩) ht

/-- Zero-`Ord` `ShiftTermOk` constructor for `DY.X25519.agree pk sk`. -/
theorem shiftTermOk_agree {pk sk : DY.Bytes}
    (hpk : ShiftTermOk pk) (hsk : ShiftTermOk sk)
    (htr : ∀ a, DY.X25519.normalizeX25519Key pk = DY.DiffieHellman.dhPk a →
      Transparent a ∧ Transparent sk) :
    ShiftTermOk (agree pk sk) :=
  shiftTermOk_dh (shiftTermOk_normalizeX25519Key hpk) hsk htr

theorem shiftTermOk_agree_of_transparent {pk sk : DY.Bytes}
    (hpk : ShiftTermOk pk) (hsk : ShiftTermOk sk)
    (htpk : Transparent pk) (htsk : Transparent sk) :
    ShiftTermOk (agree pk sk) :=
  shiftTermOk_dh_of_transparent (shiftTermOk_normalizeX25519Key hpk) hsk
    (pred_normalizeX25519Key transparent_var.mp htpk) htsk

theorem shiftTermOk_kdf {a b : DY.Bytes} (ha : ShiftTermOk a) (hb : ShiftTermOk b) :
    ShiftTermOk (DY.KdfExtract.kdfExtract a b) :=
  ⟨dhNormalized_kdf.mpr ⟨ha.1, hb.1⟩, noOpaqueInDh_kdf.mpr ⟨ha.2.1, hb.2.1⟩,
   strictShiftSafe_kdf.mpr ⟨ha.2.2.1, hb.2.2.1⟩, noRand11_17_kdf.mpr ⟨ha.2.2.2, hb.2.2.2⟩⟩

theorem shiftTermOk_sym {k iv m : DY.Bytes}
    (hk : ShiftTermOk k) (hiv : ShiftTermOk iv) (hm : ShiftTermOk m) :
    ShiftTermOk (DY.SymEnc.symEnc k iv m) :=
  ⟨dhNormalized_sym.mpr ⟨hk.1, hiv.1, hm.1⟩, noOpaqueInDh_sym.mpr ⟨hk.2.1, hiv.2.1, hm.2.1⟩,
   strictShiftSafe_sym.mpr ⟨hk.2.2.1, hiv.2.2.1, hm.2.2.1⟩,
   noRand11_17_sym.mpr ⟨hk.2.2.2, hiv.2.2.2, hm.2.2.2⟩⟩

theorem shiftTermOk_symDec {k iv ct pt : DY.Bytes}
    (hdec : (DY.SymEnc.symDec k iv ct : Option DY.Bytes) = some pt)
    (hct : ShiftTermOk ct) : ShiftTermOk pt :=
  pred_symDec (fun h =>
    ⟨(dhNormalized_sym.mp h.1).2.2, (noOpaqueInDh_sym.mp h.2.1).2.2,
     (strictShiftSafe_sym.mp h.2.2.1).2.2, (noRand11_17_sym.mp h.2.2.2).2.2⟩) hdec hct

theorem shiftTermOk_trunc {a : DY.Bytes} (ha : ShiftTermOk a) :
    ShiftTermOk (DY.Trunc.trunc8 a) :=
  ⟨dhNormalized_trunc.mpr ha.1, noOpaqueInDh_trunc.mpr ha.2.1,
   strictShiftSafe_trunc.mpr ha.2.2.1, noRand11_17_trunc.mpr ha.2.2.2⟩

theorem shiftTermOk_kemPk_16 : ShiftTermOk (DY.PQKem.kemPk (randTerm 16 64)) :=
  ⟨dhNormalized_kemPk.mpr (dhNormalized_randTerm 16 64),
   noOpaqueInDh_kemPk.mpr (noOpaqueInDh_randTerm 16 64),
   strictShiftSafe_kemPk_16,
   noRand11_17_kemPk.mpr ((noRand11_17_randTerm 16 64).mpr (by omega))⟩

theorem shiftTermOk_kemEncap {pk e : DY.Bytes} (hpk : ShiftTermOk pk) (he : ShiftTermOk e) :
    ShiftTermOk (DY.PQKem.kemEncap pk e).1 :=
  ⟨(dhNormalized_kemEncap (x := { pk, entropy := e })).mpr ⟨hpk.1, he.1⟩,
   (noOpaqueInDh_kemEncap (x := { pk, entropy := e })).mpr ⟨hpk.2.1, he.2.1⟩,
   strictShiftSafe_kemEncap hpk.2.2.1 he.2.2.1,
   (noRand11_17_kemEncap (x := { pk, entropy := e })).mpr ⟨hpk.2.2.2, he.2.2.2⟩⟩

theorem shiftTermOk_kemSS {pk e : DY.Bytes} (hpk : ShiftTermOk pk) (he : ShiftTermOk e) :
    ShiftTermOk (DY.PQKem.kemEncap pk e).2 :=
  ⟨(dhNormalized_kemSS (x := { pk, entropy := e })).mpr ⟨hpk.1, he.1⟩,
   (noOpaqueInDh_kemSS (x := { pk, entropy := e })).mpr ⟨hpk.2.1, he.2.1⟩,
   strictShiftSafe_kemSS hpk.2.2.1 he.2.2.1,
   (noRand11_17_kemSS (x := { pk, entropy := e })).mpr ⟨hpk.2.2.2, he.2.2.2⟩⟩

theorem shiftTermOk_spqrInit {a p : DY.Bytes} (ha : ShiftTermOk a) (hp : ShiftTermOk p) :
    ShiftTermOk (DY.Spqr.spqrInit a p) :=
  ⟨(dhNormalized_spqrInit (x := { authKey := a, params := p })).mpr ⟨ha.1, hp.1⟩,
   (noOpaqueInDh_spqrInit (x := { authKey := a, params := p })).mpr ⟨ha.2.1, hp.2.1⟩,
   strictShiftSafe_spqrInit ha.2.2.1 hp.2.2.1,
   (noRand11_17_spqrInit (x := { authKey := a, params := p })).mpr ⟨ha.2.2.2, hp.2.2.2⟩⟩

local macro "def_sto_s2 " n:ident "(" ty:term ")" a:ident b:ident f1:ident f2:ident f3:ident f4:ident :
    command => `(
  theorem $n {$a $b : DY.Bytes} (ha : ShiftTermOk $a) (hb : ShiftTermOk $b) :
      ShiftTermOk ((⟨$a, $b⟩ : $ty).pack) :=
    ⟨($f1).mpr ⟨ha.1, hb.1⟩, ($f2).mpr ⟨ha.2.1, hb.2.1⟩,
     fun i ks g => ($f3 i ks g).mpr ⟨ha.2.2.1 i ks g, hb.2.2.1 i ks g⟩,
     ($f4).mpr ⟨ha.2.2.2, hb.2.2.2⟩⟩)

def_sto_s2 shiftTermOk_spqrSendSt (DY.Spqr.SendState.SubF DY.Bytes) st coins
  dhNormalized_spqrSendSt noOpaqueInDh_spqrSendSt shiftSafe_spqrSendSt noRand11_17_spqrSendSt
def_sto_s2 shiftTermOk_spqrSendKey (DY.Spqr.SendKey.SubF DY.Bytes) st coins
  dhNormalized_spqrSendKey noOpaqueInDh_spqrSendKey shiftSafe_spqrSendKey noRand11_17_spqrSendKey
def_sto_s2 shiftTermOk_spqrSendMsg (DY.Spqr.SendMsg.SubF DY.Bytes) st coins
  dhNormalized_spqrSendMsg noOpaqueInDh_spqrSendMsg shiftSafe_spqrSendMsg noRand11_17_spqrSendMsg
def_sto_s2 shiftTermOk_spqrRecvSt (DY.Spqr.RecvState.SubF DY.Bytes) st msg
  dhNormalized_spqrRecvSt noOpaqueInDh_spqrRecvSt shiftSafe_spqrRecvSt noRand11_17_spqrRecvSt
def_sto_s2 shiftTermOk_spqrRecvKey (DY.Spqr.RecvKey.SubF DY.Bytes) st msg
  dhNormalized_spqrRecvKey noOpaqueInDh_spqrRecvKey shiftSafe_spqrRecvKey noRand11_17_spqrRecvKey

theorem shiftTermOk_spqrChainKey {a p i : DY.Bytes}
    (ha : ShiftTermOk a) (hp : ShiftTermOk p) (hi : ShiftTermOk i) :
    ShiftTermOk (DY.Spqr.spqrChainKey a p i) :=
  ⟨(dhNormalized_spqrChainKey (x := { authKey := a, params := p, idx := i })).mpr ⟨ha.1, hp.1, hi.1⟩,
   (noOpaqueInDh_spqrChainKey (x := { authKey := a, params := p, idx := i })).mpr ⟨ha.2.1, hp.2.1, hi.2.1⟩,
   fun interp ks g =>
     (shiftSafe_spqrChainKey interp ks g (x := { authKey := a, params := p, idx := i })).mpr
       ⟨ha.2.2.1 interp ks g, hp.2.2.1 interp ks g, hi.2.2.1 interp ks g⟩,
   (noRand11_17_spqrChainKey (x := { authKey := a, params := p, idx := i })).mpr ⟨ha.2.2.2, hp.2.2.2, hi.2.2.2⟩⟩

private theorem shiftTermOk_spqrInit_mp {x : DY.Spqr.InitState.SubF DY.Bytes}
    (h : ShiftTermOk x.pack) : ShiftTermOk x.authKey ∧ ShiftTermOk x.params :=
  ⟨⟨(dhNormalized_spqrInit.mp h.1).1, (noOpaqueInDh_spqrInit.mp h.2.1).1,
    fun i ks g => ((shiftSafe_spqrInit i ks g).mp (h.2.2.1 i ks g)).1,
    (noRand11_17_spqrInit.mp h.2.2.2).1⟩,
   ⟨(dhNormalized_spqrInit.mp h.1).2, (noOpaqueInDh_spqrInit.mp h.2.1).2,
    fun i ks g => ((shiftSafe_spqrInit i ks g).mp (h.2.2.1 i ks g)).2,
    (noRand11_17_spqrInit.mp h.2.2.2).2⟩⟩

theorem shiftTermOk_spqrSend {st coins : DY.Bytes}
    (h1 : ShiftTermOk st) (h2 : ShiftTermOk coins) :
    ShiftTermOk (DY.Spqr.spqrSend st coins).1 ∧
    ShiftTermOk (DY.Spqr.spqrSend st coins).2.1 ∧
    ShiftTermOk (DY.Spqr.spqrSend st coins).2.2 :=
  pred_spqrSend shiftTermOk_lit shiftTermOk_spqrInit_mp shiftTermOk_spqrSendSt
    shiftTermOk_spqrSendKey shiftTermOk_spqrSendMsg shiftTermOk_spqrChainKey h1 h2

theorem shiftTermOk_spqrRecv {st msg : DY.Bytes} {idx : UInt32} {r : DY.Bytes × DY.Bytes}
    (h1 : ShiftTermOk st) (h2 : ShiftTermOk msg)
    (hr : DY.Spqr.spqrRecv st msg idx = some r) :
    ShiftTermOk r.1 ∧ ShiftTermOk r.2 :=
  pred_spqrRecv shiftTermOk_lit shiftTermOk_spqrInit_mp shiftTermOk_spqrRecvSt
    shiftTermOk_spqrRecvKey shiftTermOk_spqrChainKey h1 h2 hr

theorem shiftTermOk_trWire {x : DY.TrWire.TrWireMsg.SubF DY.Bytes}
    (hrk : ShiftTermOk x.senderRatchetKey) (hct : ShiftTermOk x.ciphertext)
    (hpq : ShiftTermOk x.pqRatchet) : ShiftTermOk x.pack :=
  ⟨dhNormalized_trWire.mpr ⟨hrk.1, hct.1, hpq.1⟩,
   noOpaqueInDh_trWire.mpr ⟨hrk.2.1, hct.2.1, hpq.2.1⟩,
   fun i ks g => (shiftSafe_trWire i ks g).mpr
     ⟨hrk.2.2.1 i ks g, hct.2.2.1 i ks g, hpq.2.2.1 i ks g⟩,
   noRand11_17_trWire.mpr ⟨hrk.2.2.2, hct.2.2.2, hpq.2.2.2⟩⟩

theorem shiftTermOk_trWireMsg (v : UInt8) {rk : DY.Bytes} (c pc : UInt32) {ct pq : DY.Bytes}
    (ev : DY.TrWire.EncodingVariation)
    (hrk : ShiftTermOk rk) (hct : ShiftTermOk ct) (hpq : ShiftTermOk pq) :
    ShiftTermOk (DY.TrWire.trWireMsg v rk c pc ct pq ev) :=
  shiftTermOk_trWire
    (x := { version := v, senderRatchetKey := rk, counter := c, previousCounter := pc,
            ciphertext := ct, pqRatchet := pq, encodingVariation := ev }) hrk hct hpq

/-! ### Signal / TripleRatchet / PQXDH Combinators for `ShiftTermOk` -/

local macro "def_alg_pred_ops " P:term "| " core:term "| "
    nEC:ident nIk:ident nHmac:ident nB1:ident nB2:ident nB3:ident
    nIkm:ident nKdf:ident nCk:ident nCkAt:ident nMsg:ident nMac:ident : command => `(
  theorem $nEC {k : DY.Bytes} (hk : $P k) : $P (encodeEC k) := ($core).encodeEC_ok hk
  theorem $nIk {k : DY.Bytes} (hk : $P k) : $P (serializedIk k) := ($core).serializedIk_ok hk
  theorem $nHmac {k d : DY.Bytes} (hk : $P k) (hd : $P d) : $P (hmac k d) :=
    ($core).hmac_ok hk hd
  theorem $nB1 {prk info : DY.Bytes} (hp : $P prk) (hi : $P info) :
      $P (hkdfBlock1 prk info) := ($core).hkdfBlock1_ok hp hi
  theorem $nB2 {prk info : DY.Bytes} (hp : $P prk) (hi : $P info) :
      $P (hkdfBlock2 prk info) := ($core).hkdfBlock2_ok hp hi
  theorem $nB3 {prk info : DY.Bytes} (hp : $P prk) (hi : $P info) :
      $P (hkdfBlock3 prk info) := ($core).hkdfBlock3_ok hp hi
  theorem $nIkm {d1 d2 d3 : DY.Bytes} {d4 : Option DY.Bytes} {ss : DY.Bytes}
      (h1 : $P d1) (h2 : $P d2) (h3 : $P d3) (h4 : ∀ x, d4 = some x → $P x) (hss : $P ss) :
      $P (pqxdhIkm d1 d2 d3 d4 ss) := ($core).pqxdhIkm_ok h1 h2 h3 h4 hss
  theorem $nKdf {ikm : DY.Bytes} (h : $P ikm) :
      $P (pqxdhKdf ikm).rk ∧ $P (pqxdhKdf ikm).ck ∧ $P (pqxdhKdf ikm).pqr := ($core).pqxdhKdf_ok h
  theorem $nCk {ck : DY.Bytes} (h : $P ck) : $P (kdfCk ck).1 ∧ $P (kdfCk ck).2 :=
    ($core).kdfCk_ok h
  theorem $nCkAt {ck : DY.Bytes} (h : $P ck) : ∀ n, $P (chainKeyAt ck n) :=
    ($core).chainKeyAt_ok h
  theorem $nMsg {pqSalt seed : DY.Bytes} (h1 : $P pqSalt) (h2 : $P seed) :
      $P (trMsgKeys pqSalt seed).cipherKey ∧ $P (trMsgKeys pqSalt seed).macKey ∧
      $P (trMsgKeys pqSalt seed).iv := ($core).trMsgKeys_ok h1 h2
  theorem $nMac {mk sIk rIk w : DY.Bytes}
      (h1 : $P mk) (h2 : $P sIk) (h3 : $P rIk) (h4 : $P w) : $P (computeMac mk sIk rIk w) :=
    ($core).computeMac_ok h1 h2 h3 h4)

private theorem shiftTermOk_algCore : AlgPredCore ShiftTermOk :=
  ⟨shiftTermOk_lit, shiftTermOk_concat, shiftTermOk_kdf, shiftTermOk_trunc⟩

def_alg_pred_ops ShiftTermOk | shiftTermOk_algCore |
  shiftTermOk_encodeEC shiftTermOk_serializedIk shiftTermOk_hmac shiftTermOk_hkdfBlock1
  shiftTermOk_hkdfBlock2 shiftTermOk_hkdfBlock3 shiftTermOk_pqxdhIkm shiftTermOk_pqxdhKdf
  shiftTermOk_kdfCk shiftTermOk_chainKeyAt shiftTermOk_trMsgKeys shiftTermOk_computeMac

theorem shiftTermOk_createChain {rk theirPk ourSk : DY.Bytes}
    (hrk : ShiftTermOk rk) (hpk : ShiftTermOk theirPk) (hsk : ShiftTermOk ourSk)
    (htr : ∀ a, DY.X25519.normalizeX25519Key theirPk = DY.DiffieHellman.dhPk a →
      Transparent a ∧ Transparent ourSk) :
    ShiftTermOk (createChain rk theirPk ourSk).1 ∧ ShiftTermOk (createChain rk theirPk ourSk).2 :=
  shiftTermOk_algCore.kdfRk_ok hrk (shiftTermOk_agree hpk hsk htr)

theorem shiftTermOk_createChain_of_transparent {rk theirPk ourSk : DY.Bytes}
    (hrk : ShiftTermOk rk) (hpk : ShiftTermOk theirPk) (hsk : ShiftTermOk ourSk)
    (htpk : Transparent theirPk) (htsk : Transparent ourSk) :
    ShiftTermOk (createChain rk theirPk ourSk).1 ∧ ShiftTermOk (createChain rk theirPk ourSk).2 :=
  shiftTermOk_algCore.kdfRk_ok hrk (shiftTermOk_agree_of_transparent hpk hsk htpk htsk)

theorem shiftTermOk_trHonestWireMsg {rk ct pq : DY.Bytes} (c pc : UInt32)
    (h1 : ShiftTermOk rk) (h2 : ShiftTermOk ct) (h3 : ShiftTermOk pq) :
    ShiftTermOk (trHonestWireMsg rk c pc ct pq) :=
  shiftTermOk_trWireMsg _ c pc _ h1 h2 h3

theorem shiftTermOk_trialTerms {salts : List DY.Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hsalts : ∀ s ∈ salts, ShiftTermOk s)
    (hwire : ShiftTermOk msg.wire) (hct : ShiftTermOk msg.ciphertext)
    (hpeer : ShiftTermOk ctx.peerIk) (hmy : ShiftTermOk ctx.myIk)
    (hextra : ∀ e ∈ ctx.extra, ShiftTermOk e)
    (hseed : ∀ sd, ctx.seed? = some sd → ShiftTermOk sd) :
    ∀ t ∈ trialTerms salts msg ctx, ShiftTermOk t :=
  pred_trialTerms shiftTermOk_algCore shiftTermOk_symDec hsalts hwire hct hpeer hmy hextra hseed

theorem shiftTermOk_parseTrSignalMsg {t : DY.Bytes} {msg : TRSignalMsg}
    (ht : ShiftTermOk t) (hp : parseTrSignalMsg t = some msg) :
    ShiftTermOk msg.wire ∧ ShiftTermOk msg.mac ∧ ShiftTermOk msg.ratchetKey ∧
    ShiftTermOk msg.ciphertext ∧ ShiftTermOk msg.pqRatchet :=
  pred_parseTrSignalMsg shiftTermOk_concat_iff.mp
    (fun h =>
      ⟨⟨(dhNormalized_trWire.mp h.1).1, (noOpaqueInDh_trWire.mp h.2.1).1,
        fun i ks g => ((shiftSafe_trWire i ks g).mp (h.2.2.1 i ks g)).1,
        (noRand11_17_trWire.mp h.2.2.2).1⟩,
       ⟨(dhNormalized_trWire.mp h.1).2.1, (noOpaqueInDh_trWire.mp h.2.1).2.1,
        fun i ks g => ((shiftSafe_trWire i ks g).mp (h.2.2.1 i ks g)).2.1,
        (noRand11_17_trWire.mp h.2.2.2).2.1⟩,
       ⟨(dhNormalized_trWire.mp h.1).2.2, (noOpaqueInDh_trWire.mp h.2.1).2.2,
        fun i ks g => ((shiftSafe_trWire i ks g).mp (h.2.2.1 i ks g)).2.2,
        (noRand11_17_trWire.mp h.2.2.2).2.2⟩⟩)
    hp ht

/-- Discharges `∀ r ∈ trStateProxyRoots ls, ShiftTermOk r` directly from `ShiftTermOk` on the
fields of `ls.state`. -/
theorem shiftTermOk_trStateProxyRoots (ls : DY.PersistentLocalState.LocalState TRState)
    (hmyIk : ShiftTermOk ls.state.myIk) (hpeerIk : ShiftTermOk ls.state.peerIk)
    (hrk : ShiftTermOk ls.state.rk) (hdhs : ShiftTermOk ls.state.dhs)
    (hcks : ShiftTermOk ls.state.cks) (hsid : ShiftTermOk ls.state.sid)
    (hspqr : ShiftTermOk ls.state.spqr)
    (hrecv : ∀ c ∈ ls.state.recv, ShiftTermOk c.ratchetKey ∧ ShiftTermOk c.chainKey) :
    ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r :=
  pred_trStateProxyRoots shiftTermOk_lit shiftTermOk_concat ls
    hmyIk hpeerIk hrk hdhs hcks hsid hspqr hrecv

/-! ## 2. `DhFlipKeysOk`: Zero-`Ord` Tracking of `Dh.SubF` Secret Keys -/

private def dfkSpec (P : DY.Bytes → Prop) : ComposedPredSpec where
  onDh x rec := (∀ a, x.pk = DY.DiffieHellman.dhPk a → P x.sk) ∧ rec x.pk ∧ rec x.sk

/-- Every `Dh.SubF { pk := dhPk a, sk := b }` subterm of `t` satisfies `P b`.
Equivalent to `∀ b ∈ dhSkSubterms t, P b`, with zero `Ord` unfolding needed on `DY.DiffieHellman.dh`. -/
def DhFlipKeysOk (P : DY.Bytes → Prop) (t : DY.Bytes) : Prop :=
  composedPred (dfkSpec P) t

local macro "def_dfk2 " n:ident "(" ty:term ")" a:ident b:ident cr:ident : command =>
  let x := Lean.mkIdent `x
  `(theorem $n {P : DY.Bytes → Prop} {$x : $ty} :
        DhFlipKeysOk P ($x).pack ↔ DhFlipKeysOk P ($x).$a ∧ DhFlipKeysOk P ($x).$b :=
      iff_of_eq ($cr (dfkSpec P).toComposedRecSpec $x))
local macro "def_dfk3 " n:ident "(" ty:term ")" a:ident b:ident c:ident cr:ident : command =>
  let x := Lean.mkIdent `x
  `(theorem $n {P : DY.Bytes → Prop} {$x : $ty} :
        DhFlipKeysOk P ($x).pack ↔
          DhFlipKeysOk P ($x).$a ∧ DhFlipKeysOk P ($x).$b ∧ DhFlipKeysOk P ($x).$c :=
      iff_of_eq ($cr (dfkSpec P).toComposedRecSpec $x))

theorem dhFlipKeysOk_randTerm (P : DY.Bytes → Prop) (ts sz : Nat) :
    DhFlipKeysOk P (randTerm ts sz) :=
  (iff_of_eq (composedRec_rand (dfkSpec P).toComposedRecSpec ⟨ts, sz⟩)).mpr trivial
theorem dhFlipKeysOk_lit (P : DY.Bytes → Prop) (b : ByteArray) :
    DhFlipKeysOk P (DY.Literal.literalToBytes b) :=
  (iff_of_eq (composedRec_lit (dfkSpec P).toComposedRecSpec { lit := b })).mpr trivial
theorem dhFlipKeysOk_litOf (P : DY.Bytes → Prop) (v : HwBytes) : DhFlipKeysOk P (litOf v) :=
  dhFlipKeysOk_lit P _
theorem dhFlipKeysOk_lit_str (P : DY.Bytes → Prop) (s : String) : DhFlipKeysOk P (lit s) :=
  dhFlipKeysOk_lit P _
theorem dhFlipKeysOk_litByte (P : DY.Bytes → Prop) (b : UInt8) : DhFlipKeysOk P (litByte b) :=
  dhFlipKeysOk_lit P _
theorem dhFlipKeysOk_concat {P : DY.Bytes → Prop} {l r : DY.Bytes} :
    DhFlipKeysOk P (DY.Concat.concat l r) ↔ DhFlipKeysOk P l ∧ DhFlipKeysOk P r :=
  iff_of_eq (composedRec_concat (dfkSpec P).toComposedRecSpec l r)
theorem dhFlipKeysOk_dhPk {P : DY.Bytes → Prop} {s : DY.Bytes} :
    DhFlipKeysOk P (DY.DiffieHellman.dhPk s) ↔ DhFlipKeysOk P s :=
  iff_of_eq (composedRec_dhPk (dfkSpec P).toComposedRecSpec s)
theorem dhFlipKeysOk_dh_pack {P : DY.Bytes → Prop} {x : DY.DiffieHellman.Dh.SubF DY.Bytes} :
    DhFlipKeysOk P x.pack ↔
      (∀ a, x.pk = DY.DiffieHellman.dhPk a → P x.sk) ∧ DhFlipKeysOk P x.pk ∧ DhFlipKeysOk P x.sk :=
  iff_of_eq (composedRec_dh_pack (dfkSpec P).toComposedRecSpec x)
theorem dhFlipKeysOk_kdf {P : DY.Bytes → Prop} {a b : DY.Bytes} :
    DhFlipKeysOk P (DY.KdfExtract.kdfExtract a b) ↔ DhFlipKeysOk P a ∧ DhFlipKeysOk P b :=
  iff_of_eq (composedRec_kdf (dfkSpec P).toComposedRecSpec a b)
theorem dhFlipKeysOk_sym {P : DY.Bytes → Prop} {k i m : DY.Bytes} :
    DhFlipKeysOk P (DY.SymEnc.symEnc k i m) ↔
      DhFlipKeysOk P k ∧ DhFlipKeysOk P i ∧ DhFlipKeysOk P m :=
  iff_of_eq (composedRec_sym (dfkSpec P).toComposedRecSpec k i m)
theorem dhFlipKeysOk_trunc {P : DY.Bytes → Prop} {m : DY.Bytes} :
    DhFlipKeysOk P (DY.Trunc.trunc8 m) ↔ DhFlipKeysOk P m :=
  iff_of_eq (composedRec_trunc (dfkSpec P).toComposedRecSpec m)
theorem dhFlipKeysOk_var {P : DY.Bytes → Prop} {x : DY.X25519.Variant.SubF DY.Bytes} :
    DhFlipKeysOk P x.pack ↔ DhFlipKeysOk P x.key :=
  iff_of_eq (composedRec_var (dfkSpec P).toComposedRecSpec x)
theorem dhFlipKeysOk_kemPk {P : DY.Bytes → Prop} {s : DY.Bytes} :
    DhFlipKeysOk P (DY.PQKem.kemPk s) ↔ DhFlipKeysOk P s :=
  iff_of_eq (composedRec_kemPk (dfkSpec P).toComposedRecSpec s)
def_dfk2 dhFlipKeysOk_kemEncap (DY.PQKem.Encap.SubF DY.Bytes) pk entropy composedRec_kemEncap
def_dfk2 dhFlipKeysOk_kemSS (DY.PQKem.SharedSecret.SubF DY.Bytes) pk entropy composedRec_kemSS
def_dfk2 dhFlipKeysOk_kemRej (DY.PQKem.RejKey.SubF DY.Bytes) sk cipher composedRec_kemRej
theorem dhFlipKeysOk_vk {P : DY.Bytes → Prop} {s : DY.Bytes} :
    DhFlipKeysOk P (DY.Signature.vk s) ↔ DhFlipKeysOk P s :=
  iff_of_eq (composedRec_vk (dfkSpec P).toComposedRecSpec s)
def_dfk3 dhFlipKeysOk_sign (DY.Signature.Sign.SubF DY.Bytes) sk nonce msg composedRec_sign
def_dfk2 dhFlipKeysOk_spqrInit (DY.Spqr.InitState.SubF DY.Bytes) authKey params composedRec_spqrInit
def_dfk2 dhFlipKeysOk_spqrSendSt (DY.Spqr.SendState.SubF DY.Bytes) st coins composedRec_spqrSendSt
def_dfk2 dhFlipKeysOk_spqrSendKey (DY.Spqr.SendKey.SubF DY.Bytes) st coins composedRec_spqrSendKey
def_dfk2 dhFlipKeysOk_spqrSendMsg (DY.Spqr.SendMsg.SubF DY.Bytes) st coins composedRec_spqrSendMsg
def_dfk2 dhFlipKeysOk_spqrRecvSt (DY.Spqr.RecvState.SubF DY.Bytes) st msg composedRec_spqrRecvSt
def_dfk2 dhFlipKeysOk_spqrRecvKey (DY.Spqr.RecvKey.SubF DY.Bytes) st msg composedRec_spqrRecvKey
def_dfk3 dhFlipKeysOk_spqrChainKey (DY.Spqr.ChainKey.SubF DY.Bytes)
  authKey params idx composedRec_spqrChainKey
def_dfk3 dhFlipKeysOk_trWire (DY.TrWire.TrWireMsg.SubF DY.Bytes)
  senderRatchetKey ciphertext pqRatchet composedRec_trWire

/-- Exact equivalence between `DhFlipKeysOk P t` and `∀ b ∈ dhSkSubterms t, P b`. -/
theorem dhFlipKeysOk_iff_forall_dhSkSubterms {P : DY.Bytes → Prop} (t : DY.Bytes) :
    DhFlipKeysOk P t ↔ ∀ b ∈ dhSkSubterms t, P b := by
  refine composedBytes_ind (P := fun u => DhFlipKeysOk P u ↔ ∀ b ∈ dhSkSubterms u, P b)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  all_goals
    intro x
    try intros ih1
    try intros ih2
    try intros ih3
    try simp only [pack_concat, pack_dhPk, pack_kdf, pack_sym, pack_trunc, pack_kemPk, pack_vk]
    first
    | (rw [dhSkSubterms_rand]
       exact ⟨fun _ _ h => False.elim (List.not_mem_nil h), fun _ => dhFlipKeysOk_randTerm P _ _⟩)
    | (rw [dhSkSubterms_lit]
       exact ⟨fun _ _ h => False.elim (List.not_mem_nil h), fun _ => dhFlipKeysOk_lit P x.lit⟩)
    | (rw [dhFlipKeysOk_dh_pack, dhSkSubterms_dh_pack, ih1, ih2]
       cases hv : x.pk.view? DY.DiffieHellman.DhPk.SubF with
       | none =>
         simp only [List.nil_append, List.mem_append, or_imp, forall_and]
         refine ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨fun a ha => ?_, h1, h2⟩⟩
         rw [ha] at hv
         change ({ sk := a } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.view?
           DY.DiffieHellman.DhPk.SubF = none at hv
         rw [DY.BytesView.view_pack] at hv; cases hv
       | some p =>
         have hpk_eq : x.pk = DY.DiffieHellman.dhPk p.sk := by
           have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF x.pk
           rw [hv] at hp; exact hp.symm
         simp only [List.singleton_append, List.mem_append, List.mem_cons, or_imp, forall_and,
           forall_eq]
         exact ⟨fun ⟨hsk, h1, h2⟩ => ⟨⟨hsk p.sk hpk_eq, h1⟩, h2⟩,
           fun ⟨⟨hsk, h1⟩, h2⟩ => ⟨fun _ _ => hsk, h1, h2⟩⟩)
    | (simp only [dhFlipKeysOk_concat, dhFlipKeysOk_dhPk, dhFlipKeysOk_kdf, dhFlipKeysOk_sym,
         dhFlipKeysOk_trunc, dhFlipKeysOk_var, dhFlipKeysOk_kemPk, dhFlipKeysOk_kemEncap,
         dhFlipKeysOk_kemSS, dhFlipKeysOk_kemRej, dhFlipKeysOk_vk, dhFlipKeysOk_sign,
         dhFlipKeysOk_spqrInit, dhFlipKeysOk_spqrSendSt, dhFlipKeysOk_spqrSendKey,
         dhFlipKeysOk_spqrSendMsg, dhFlipKeysOk_spqrRecvSt, dhFlipKeysOk_spqrRecvKey,
         dhFlipKeysOk_spqrChainKey, dhFlipKeysOk_trWire,
         dhSkSubterms_concat, dhSkSubterms_dhPk, dhSkSubterms_kdf, dhSkSubterms_sym,
         dhSkSubterms_trunc, dhSkSubterms_var, dhSkSubterms_kemPk, dhSkSubterms_kemEncap,
         dhSkSubterms_kemSS, dhSkSubterms_kemRej, dhSkSubterms_vk, dhSkSubterms_sign,
         dhSkSubterms_spqrInit, dhSkSubterms_spqrSendSt, dhSkSubterms_spqrSendKey,
         dhSkSubterms_spqrSendMsg, dhSkSubterms_spqrRecvSt, dhSkSubterms_spqrRecvKey,
         dhSkSubterms_spqrChainKey, dhSkSubterms_trWire]
       first
       | (rw [ih1, ih2, ih3]; simp [or_imp, forall_and])
       | (rw [ih1, ih2]; simp [or_imp, forall_and])
       | exact ih1)

theorem dhFlipKeysOk_mono {P Q : DY.Bytes → Prop} (himp : ∀ x, P x → Q x) {t : DY.Bytes}
    (ht : DhFlipKeysOk P t) : DhFlipKeysOk Q t :=
  (dhFlipKeysOk_iff_forall_dhSkSubterms t).mpr fun b hb =>
    himp b ((dhFlipKeysOk_iff_forall_dhSkSubterms t).mp ht b hb)

/-- Key zero-`Ord` constructor for `DY.DiffieHellman.dh pk sk`: splits on `pk.view? DhPk.SubF`
and `sk ≤ p.sk` without ever unfolding `Ord DY.Bytes`. -/
theorem dhFlipKeysOk_dh {P : DY.Bytes → Prop} {pk sk : DY.Bytes}
    (hpk : DhFlipKeysOk P pk) (hsk : DhFlipKeysOk P sk)
    (hsk_in : P sk) (hpk_in : ∀ a, pk = DY.DiffieHellman.dhPk a → P a) :
    DhFlipKeysOk P (DY.DiffieHellman.dh pk sk) := by
  simp only [DY.DiffieHellman.dh]
  cases hv : pk.view? DY.DiffieHellman.DhPk.SubF with
  | none => exact dhFlipKeysOk_dh_pack.mpr ⟨fun _ _ => hsk_in, hpk, hsk⟩
  | some p =>
    have hpk_eq : pk = DY.DiffieHellman.dhPk p.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk
      rw [hv] at hp; exact hp.symm
    dsimp only; split
    · refine dhFlipKeysOk_dh_pack.mpr ⟨fun _ _ => hsk_in, ?_, hsk⟩
      change DhFlipKeysOk P (DY.DiffieHellman.dhPk p.sk); rwa [← hpk_eq]
    · exact dhFlipKeysOk_dh_pack.mpr ⟨fun _ _ => hpk_in p.sk hpk_eq,
        dhFlipKeysOk_dhPk.mpr hsk, dhFlipKeysOk_dhPk.mp (hpk_eq ▸ hpk)⟩

theorem dhFlipKeysOk_normalizeX25519Key {P : DY.Bytes → Prop} {t : DY.Bytes}
    (ht : DhFlipKeysOk P t) : DhFlipKeysOk P (DY.X25519.normalizeX25519Key t) :=
  pred_normalizeX25519Key dhFlipKeysOk_var.mp ht

theorem dhFlipKeysOk_agree {P : DY.Bytes → Prop} {pk sk : DY.Bytes}
    (hpk : DhFlipKeysOk P pk) (hsk : DhFlipKeysOk P sk)
    (hsk_in : P sk)
    (hpk_in : ∀ a, DY.X25519.normalizeX25519Key pk = DY.DiffieHellman.dhPk a → P a) :
    DhFlipKeysOk P (agree pk sk) :=
  dhFlipKeysOk_dh (dhFlipKeysOk_normalizeX25519Key hpk) hsk hsk_in hpk_in

theorem dhFlipKeysOk_agree_dhPk {P : DY.Bytes → Prop} {a b : DY.Bytes}
    (ha : DhFlipKeysOk P a) (hb : DhFlipKeysOk P b) (ha_in : P a) (hb_in : P b) :
    DhFlipKeysOk P (agree (DY.DiffieHellman.dhPk a) b) := by
  refine dhFlipKeysOk_agree (dhFlipKeysOk_dhPk.mpr ha) hb hb_in fun s hs => ?_
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq] at hs
  have heq : a = s := congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs)
  exact heq ▸ ha_in

theorem dhFlipKeysOk_symDec {P : DY.Bytes → Prop} {k iv ct pt : DY.Bytes}
    (hdec : (DY.SymEnc.symDec k iv ct : Option DY.Bytes) = some pt)
    (hct : DhFlipKeysOk P ct) : DhFlipKeysOk P pt :=
  pred_symDec (fun h => (dhFlipKeysOk_sym.mp h).2.2) hdec hct

theorem dhFlipKeysOk_spqrSend {P : DY.Bytes → Prop} {st coins : DY.Bytes}
    (h1 : DhFlipKeysOk P st) (h2 : DhFlipKeysOk P coins) :
    DhFlipKeysOk P (DY.Spqr.spqrSend st coins).1 ∧
    DhFlipKeysOk P (DY.Spqr.spqrSend st coins).2.1 ∧
    DhFlipKeysOk P (DY.Spqr.spqrSend st coins).2.2 :=
  pred_spqrSend (dhFlipKeysOk_lit P) dhFlipKeysOk_spqrInit.mp
    (fun ha hb => dhFlipKeysOk_spqrSendSt.mpr ⟨ha, hb⟩)
    (fun ha hb => dhFlipKeysOk_spqrSendKey.mpr ⟨ha, hb⟩)
    (fun ha hb => dhFlipKeysOk_spqrSendMsg.mpr ⟨ha, hb⟩)
    (fun ha hp hi => dhFlipKeysOk_spqrChainKey.mpr ⟨ha, hp, hi⟩) h1 h2

theorem dhFlipKeysOk_spqrRecv {P : DY.Bytes → Prop} {st msg : DY.Bytes} {idx : UInt32}
    {r : DY.Bytes × DY.Bytes} (h1 : DhFlipKeysOk P st) (h2 : DhFlipKeysOk P msg)
    (hr : DY.Spqr.spqrRecv st msg idx = some r) :
    DhFlipKeysOk P r.1 ∧ DhFlipKeysOk P r.2 :=
  pred_spqrRecv (dhFlipKeysOk_lit P) dhFlipKeysOk_spqrInit.mp
    (fun ha hb => dhFlipKeysOk_spqrRecvSt.mpr ⟨ha, hb⟩)
    (fun ha hb => dhFlipKeysOk_spqrRecvKey.mpr ⟨ha, hb⟩)
    (fun ha hp hi => dhFlipKeysOk_spqrChainKey.mpr ⟨ha, hp, hi⟩) h1 h2 hr

/-! ### Signal / TripleRatchet / PQXDH Combinators for `DhFlipKeysOk` -/

private theorem dhFlipKeysOk_algCore (P : DY.Bytes → Prop) : AlgPredCore (DhFlipKeysOk P) :=
  ⟨dhFlipKeysOk_lit P, fun hl hr => dhFlipKeysOk_concat.mpr ⟨hl, hr⟩,
   fun ha hb => dhFlipKeysOk_kdf.mpr ⟨ha, hb⟩, dhFlipKeysOk_trunc.mpr⟩

section
variable {P : DY.Bytes → Prop}
def_alg_pred_ops DhFlipKeysOk P | dhFlipKeysOk_algCore P |
  dhFlipKeysOk_encodeEC dhFlipKeysOk_serializedIk dhFlipKeysOk_hmac dhFlipKeysOk_hkdfBlock1
  dhFlipKeysOk_hkdfBlock2 dhFlipKeysOk_hkdfBlock3 dhFlipKeysOk_pqxdhIkm dhFlipKeysOk_pqxdhKdf
  dhFlipKeysOk_kdfCk dhFlipKeysOk_chainKeyAt dhFlipKeysOk_trMsgKeys dhFlipKeysOk_computeMac
end

theorem dhFlipKeysOk_createChain {P : DY.Bytes → Prop} {rk theirPk ourSk : DY.Bytes}
    (hrk : DhFlipKeysOk P rk) (hpk : DhFlipKeysOk P theirPk) (hsk : DhFlipKeysOk P ourSk)
    (hsk_in : P ourSk)
    (hpk_in : ∀ a, DY.X25519.normalizeX25519Key theirPk = DY.DiffieHellman.dhPk a → P a) :
    DhFlipKeysOk P (createChain rk theirPk ourSk).1 ∧
    DhFlipKeysOk P (createChain rk theirPk ourSk).2 :=
  (dhFlipKeysOk_algCore P).kdfRk_ok hrk (dhFlipKeysOk_agree hpk hsk hsk_in hpk_in)

theorem dhFlipKeysOk_trHonestWireMsg {P : DY.Bytes → Prop} {rk ct pq : DY.Bytes} (c pc : UInt32)
    (h1 : DhFlipKeysOk P rk) (h2 : DhFlipKeysOk P ct) (h3 : DhFlipKeysOk P pq) :
    DhFlipKeysOk P (trHonestWireMsg rk c pc ct pq) :=
  (dhFlipKeysOk_trWire
    (x := { version := _, senderRatchetKey := rk, counter := c, previousCounter := pc,
            ciphertext := ct, pqRatchet := pq, encodingVariation := _ })).mpr ⟨h1, h2, h3⟩

theorem dhFlipKeysOk_trialTerms {P : DY.Bytes → Prop} {salts : List DY.Bytes}
    {msg : TRSignalMsg} {ctx : TrialCtx}
    (hsalts : ∀ s ∈ salts, DhFlipKeysOk P s)
    (hwire : DhFlipKeysOk P msg.wire) (hct : DhFlipKeysOk P msg.ciphertext)
    (hpeer : DhFlipKeysOk P ctx.peerIk) (hmy : DhFlipKeysOk P ctx.myIk)
    (hextra : ∀ e ∈ ctx.extra, DhFlipKeysOk P e)
    (hseed : ∀ sd, ctx.seed? = some sd → DhFlipKeysOk P sd) :
    ∀ t ∈ trialTerms salts msg ctx, DhFlipKeysOk P t :=
  pred_trialTerms (dhFlipKeysOk_algCore P) dhFlipKeysOk_symDec
    hsalts hwire hct hpeer hmy hextra hseed

theorem dhFlipKeysOk_parseTrSignalMsg {P : DY.Bytes → Prop} {t : DY.Bytes} {msg : TRSignalMsg}
    (ht : DhFlipKeysOk P t) (hp : parseTrSignalMsg t = some msg) :
    DhFlipKeysOk P msg.wire ∧ DhFlipKeysOk P msg.mac ∧ DhFlipKeysOk P msg.ratchetKey ∧
    DhFlipKeysOk P msg.ciphertext ∧ DhFlipKeysOk P msg.pqRatchet :=
  pred_parseTrSignalMsg dhFlipKeysOk_concat.mp dhFlipKeysOk_trWire.mp hp ht

/-- Discharges `∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk P r` directly from `DhFlipKeysOk P` on
the fields of `ls.state`. -/
theorem dhFlipKeysOk_trStateProxyRoots {P : DY.Bytes → Prop}
    (ls : DY.PersistentLocalState.LocalState TRState)
    (hmyIk : DhFlipKeysOk P ls.state.myIk) (hpeerIk : DhFlipKeysOk P ls.state.peerIk)
    (hrk : DhFlipKeysOk P ls.state.rk) (hdhs : DhFlipKeysOk P ls.state.dhs)
    (hcks : DhFlipKeysOk P ls.state.cks) (hsid : DhFlipKeysOk P ls.state.sid)
    (hspqr : DhFlipKeysOk P ls.state.spqr)
    (hrecv : ∀ c ∈ ls.state.recv, DhFlipKeysOk P c.ratchetKey ∧ DhFlipKeysOk P c.chainKey) :
    ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk P r :=
  pred_trStateProxyRoots (dhFlipKeysOk_lit P) (fun hl hr => dhFlipKeysOk_concat.mpr ⟨hl, hr⟩) ls
    hmyIk hpeerIk hrk hdhs hcks hsid hspqr hrecv

/-! ## 3. `gamma'_memo_shiftTerm_dhKeys` (`NoDhFlip`-Free 3-Way Memo Decomposition) -/

/-- Exact 3-way `memo` decomposition under `shiftTerm L₀ Δ` without `NoDhFlip`: every memo entry
is either `(M1)` a shifted legacy memo entry, `(M2)` the Bob last-resort Kyber seed leaf
`(16, 64)`, or `(M3)` a flipped `dhPk s` entry for some `s ∈ dhKeys`. -/
theorem gamma'_memo_shiftTerm_dhKeys
    {interp : ExternInterpretation} {ks : KeygenSetup} {L₀ Δ : Nat} {g0 : Ghost}
    (hLaws : ExternCryptoLawsHold interp) (hL0 : 18 ≤ L₀)
    (h11 : g0.σ 11 64 = fillFresh 11 64)
    (h16 : g0.σ 16 64 = fillFresh 16 64)
    (h17 : g0.σ 17 64 = fillFresh 17 64)
    {dhKeys : List DY.Bytes} {t : DY.Bytes}
    (ht : ShiftTermOk t)
    (hdk : DhFlipKeysOk (· ∈ dhKeys) t) :
    ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost ks L₀ Δ g0) (shiftTerm L₀ Δ t)).memo,
      (∃ y ∈ (gamma' interp (bridgeSem interp ks) g0 t).memo,
        z = (shiftTerm L₀ Δ y.1, shiftTerm L₀ Δ y.2.1, y.2.2) ∧
        DhNormalized y.1 ∧ DhNormalized y.2.1) ∨
      z = (randTerm 16 64, randTerm 16 64, keygenLrKyberSeed ks.coinsB) ∨
      (∃ s ∈ dhKeys,
        z = (shiftTerm L₀ Δ (DY.DiffieHellman.dhPk s),
             shiftTerm L₀ Δ (gamma' interp (bridgeSem interp ks) g0 (DY.DiffieHellman.dhPk s)).shape,
             (gamma' interp (bridgeSem interp ks) g0 (DY.DiffieHellman.dhPk s)).bytes) ∧
        DhNormalized (DY.DiffieHellman.dhPk s) ∧
        Transparent (DY.DiffieHellman.dhPk s) ∧
        ShiftSafe interp ks g0 (DY.DiffieHellman.dhPk s)) := by
  intro z hz
  rcases gamma'_memo_shiftTerm hLaws hL0 h11 h16 h17 ht.1 ht.2.1
      (strictShiftSafe_to_shiftSafe ht.2.2.1 interp ks g0) ht.2.2.2 z hz with
      h1 | h2 | ⟨b, hb_sub, hzb, hdb, htb, hsb⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · refine Or.inr (Or.inr ⟨b, (dhFlipKeysOk_iff_forall_dhSkSubterms t).mp hdk b hb_sub, ?_,
      dhNormalized_dhPk.mpr hdb, transparent_dhPk.mpr htb, (shiftSafe_dhPk interp ks g0).mpr hsb⟩)
    rw [gamma'_shape_of_transparent interp (bridgeSem interp ks) g0 (transparent_dhPk.mpr htb),
        congrArg ConcretizedTerm.bytes (gamma'_dhPk_eq interp (bridgeSem interp ks) g0 b),
        show shiftTerm L₀ Δ (DY.DiffieHellman.dhPk b) =
          DY.DiffieHellman.dhPk (shiftTerm L₀ Δ b) from mapRandIdx_dhPk (shiftIdx L₀ Δ) b]
    exact hzb

/-! ## 4. `DhKeysDisjoint` & Turnkey Builder -/

/-- Abstract disjointness premise for flipped `dhPk s` (`s ∈ dhKeys`) entries against legacy memo
entries, each other, extra-setup leaves, `TRState` anchor suffixes, and 1-byte / participant-name
literals. -/
abbrev DhKeysDisjoint := DhKeysDisjointCore

/-- **Turnkey `RealDag` / `SafeMemo` `DhKeysDisjoint` Builder:**
Discharges `DhKeysDisjoint` directly from `shiftExtraLeavesBytesDisjointBool = true` together
with `hDhBytes`, `hDhInjAll`, `hDhPair`, and `hStsAnc`. -/
theorem dhKeysDisjoint_of_bytesBool
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    {tr0 : ExecTrace} {vis0 : List VisEntry} {newTerms0 dhKeys : List DY.Bytes}
    {allBytes injBytes anchorSfxs : List HwBytes} {extraLeaves : List (Nat × Nat × HwBytes)}
    (hDhBytes : ∀ s ∈ dhKeys, gamma interp' S0 g0 (DY.DiffieHellman.dhPk s) ∈ injBytes)
    (hDhInjAll : ∀ s ∈ dhKeys,
      ∀ y ∈ (prefixTerms r0 tr0 vis0 ++ newTerms0).flatMap
        (fun t => (gamma' interp' S0 g0 t).memo),
      gamma interp' S0 g0 (DY.DiffieHellman.dhPk s) = y.2.2 →
      (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s)).shape = y.2.1)
    (hDhPair : ∀ s₁ ∈ dhKeys, ∀ s₂ ∈ dhKeys,
      gamma interp' S0 g0 (DY.DiffieHellman.dhPk s₁) =
        gamma interp' S0 g0 (DY.DiffieHellman.dhPk s₂) →
      (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s₁)).shape =
        (gamma' interp' S0 g0 (DY.DiffieHellman.dhPk s₂)).shape)
    (hStsAnc : ∀ ls ∈ storedStates r0 tr0,
      (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
       gamma interp' S0 g0 (stateAnchorPair ls).2) ∈ anchorSfxs)
    (hb : shiftExtraLeavesBytesDisjointBool allBytes injBytes anchorSfxs extraLeaves = true) :
    DhKeysDisjoint interp' r0 S0 g0 tr0 vis0 newTerms0 extraLeaves dhKeys := by
  unfold shiftExtraLeavesBytesDisjointBool at hb
  simp only [Bool.and_eq_true] at hb
  refine ⟨hDhInjAll, hDhPair, fun s hs => ?_⟩
  have h1 := List.all_eq_true.mp hb.2 _ (hDhBytes s hs)
  simp only [Bool.and_eq_true] at h1
  refine ⟨fun e he hsub => ?_, fun ls hls hsub => ?_, bne_iff_ne.mp h1.1.2,
    fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
  · have h2 := List.all_eq_true.mp h1.1.1.1 e he
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
    exact h2 hdrop
  · have h2 := List.all_eq_true.mp h1.1.1.2 _ (hStsAnc ls hls)
    obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
    rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
    exact h2 hdrop

/-! ## 5. Drop-in `*_noOrd` Wrappers (`MemoCollision`, `Recv`, `BobStart`) -/

/-- **Universal `NoDhFlip`-Free `MemoCollisionOnKeygen` Refutation under `+Δ` Shift:**
Exact drop-in for `ShiftLiftMemo.not_memoCollisionOnKeygen_of_shift`, replacing `ShiftMemoTermOk`
with `ShiftTermOk` + `DhFlipKeysOk (· ∈ dhKeys)` + `DhKeysDisjoint`. -/
theorem not_memoCollisionOnKeygen_of_shift_noOrd
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot}
    {g0 : Ghost} {tr0 trN : ExecTrace} {vis0 : List VisEntry}
    {newTerms0 newPts0 dhKeys : List DY.Bytes}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hpref0 : setupTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ≤ tr0)
    (hprefN : setupTraceN ks ≤ trN)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hNoPost : ∀ i, baseLen w.withOpk ≤ i → tr0.getLocalStateAt PQXDHState i = none)
    (hOkNew : ∀ t ∈ newTerms0, ShiftTermOk t)
    (hDkNew : ∀ t ∈ newTerms0, DhFlipKeysOk (· ∈ dhKeys) t)
    (hOkSends : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), ShiftTermOk t)
    (hDkSends : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), DhFlipKeysOk (· ∈ dhKeys) t)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r)
    (hDkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeys) r)
    (hOkPts : ∀ t ∈ plaintextTerms vis0, ShiftTermOk t)
    (hDkPts : ∀ t ∈ plaintextTerms vis0, DhFlipKeysOk (· ∈ dhKeys) t)
    (hNoMemo0 : ¬ MemoCollisionOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 (fun u => u.AttackerKnows tr0) tr0 vis0 newTerms0 newPts0)
    (hExDisj : ExtraLeavesDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 newTerms0 (shiftExtraLeavesKg ks w.withOpk))
    (hDhDisj : DhKeysDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 newTerms0 (shiftExtraLeavesKg ks w.withOpk) dhKeys) :
    ¬ MemoCollisionOnKeygen interp ks (realOpaqueSem interp)
      (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
      (fun u => u.AttackerKnows trN) trN (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
      (newTerms0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk)))
      (newPts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk))) :=
  not_memoCollisionOnKeygen_of_shift_core (dhKeys := dhKeys)
    (P := fun t => ShiftTermOk t ∧ DhFlipKeysOk (· ∈ dhKeys) t)
    hc hcompat hgs0 hpref0 hprefN hr hNoPost
    (fun _ h => ⟨h.1.1, h.1.2.2.1⟩)
    (fun hL0 h11 h16 h17 _ h z hz =>
      (gamma'_memo_shiftTerm_dhKeys hc.1 hL0 h11 h16 h17 h.1 h.2 z hz).imp
        (fun ⟨y, hy, hzy, _, _⟩ => ⟨y, hy, hzy⟩)
        (Or.imp id fun ⟨s, hs, hzs, _, _, _⟩ => ⟨s, hs, hzs⟩))
    (fun t ht => ⟨hOkNew t ht, hDkNew t ht⟩)
    (fun t ht => ⟨hOkSends t ht, hDkSends t ht⟩)
    (fun ls hls r hr => ⟨hOkSts ls hls r hr, hDkSts ls hls r hr⟩)
    (fun t ht => ⟨hOkPts t ht, hDkPts t ht⟩)
    hNoMemo0 hExDisj hDhDisj

/-- **Drop-in `NoDhFlip`-Free `RecvCollisionOnKeygen` Refutation:**
Exact drop-in for `ShiftLiftNoCol.not_recvCollisionOnKeygen_of_shift`, replacing `ShiftMemoTermOk`
with `ShiftTermOk` + `DhFlipKeysOk (· ∈ dhKeys)` + `DhKeysDisjoint`. -/
theorem not_recvCollisionOnKeygen_of_shift_noOrd
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {rawDirA rawDirB : DirectorySnapshot} {g0 : Ghost} {tr0 trN : ExecTrace}
    {vis0 : List VisEntry} {salts0 dhKeys : List DY.Bytes} {t0 : DY.Bytes} {msg0 : TRSignalMsg}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy ks w rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hpref0 : setupTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ≤ tr0)
    (hprefN : setupTraceN ks ≤ trN)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hts : TraceShiftSafe (baseLen w.withOpk) tr0)
    (hNoPost : ∀ i, baseLen w.withOpk ≤ i → tr0.getLocalStateAt PQXDHState i = none)
    (hsalts_ok : ∀ s ∈ salts0, DhNormalized s ∧ StrictShiftSafe s)
    (hp0 : parseTrSignalMsg t0 = some msg0)
    (hmac : MacLenOk msg0.mac)
    (hOkNew : ∀ u ∈ t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0),
      ShiftTermOk u)
    (hDkNew : ∀ u ∈ t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0),
      DhFlipKeysOk (· ∈ dhKeys) u)
    (hOkSends : ∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), ShiftTermOk u)
    (hDkSends : ∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      DhFlipKeysOk (· ∈ dhKeys) u)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r)
    (hDkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeys) r)
    (hOkPts : ∀ u ∈ plaintextTerms vis0, ShiftTermOk u)
    (hDkPts : ∀ u ∈ plaintextTerms vis0, DhFlipKeysOk (· ∈ dhKeys) u)
    (hNoRecv0 : ¬ RecvCollisionOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 salts0 t0)
    (hExDisj : ExtraLeavesDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0
      (t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0))
      (shiftExtraLeavesKg ks w.withOpk))
    (hDhDisj : DhKeysDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0
      (t0 :: (whisperTrials (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
        (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
        (bridgeSem interp ks) g0 tr0 msg0).flatMap (trialTerms salts0 msg0))
      (shiftExtraLeavesKg ks w.withOpk) dhKeys) :
    ¬ RecvCollisionOnKeygen interp ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN
        (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
        (salts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk)))
        (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk) t0) :=
  not_recvCollisionOnKeygen_of_shift_core hc hcompat hgs0 hr hts hsalts_ok
    (hOkNew t0 List.mem_cons_self).1 (hOkNew t0 List.mem_cons_self).2.2.1 hp0 hmac hNoRecv0
    (fun h0 => not_memoCollisionOnKeygen_of_shift_noOrd (newPts0 := []) hc hcompat hgs0 hpref0
      hprefN hr hNoPost hOkNew hDkNew hOkSends hDkSends hOkSts hDkSts hOkPts hDkPts h0 hExDisj
      hDhDisj)

/-- **Drop-in `NoDhFlip`-Free `BobSessionStartCollidesOrImplicitRejectsOnKeygen` Refutation:**
Exact drop-in for `ShiftLiftNoCol.not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift`,
replacing `ShiftMemoTermOk` with `ShiftTermOk` + `DhFlipKeysOk (· ∈ dhKeys)` + `DhKeysDisjoint`. -/
theorem not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd
    {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {g0 : Ghost} {tr0 trN : ExecTrace}
    {vis0 : List VisEntry} {salts0 dhKeys : List DY.Bytes} {pKg p0 : PreKeyFields}
    {x0 : PreKeyRep} {msg0 : TRSignalMsg}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hPub : KeygenPublicMatches interp ks (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hgs0 : GhostAndSemMatchSetup
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0)
    (hpref0 : setupTrace (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) ≤ tr0)
    (hprefN : setupTraceN ks ≤ trN)
    (hr : ShiftTraceRel (baseLen w.withOpk) (extraDelta w.withOpk) tr0 trN)
    (hNoPost : ∀ i, baseLen w.withOpk ≤ i → tr0.getLocalStateAt PQXDHState i = none)
    (hkpk : pKg.kyberPreKeyId = some 1#32)
    (hopk : (pKg.preKeyId = none ∧ p0.preKeyId = none) ∨
      (w.withOpk = true ∧ pKg.preKeyId = some 1#32 ∧ p0.preKeyId = some w.opkId))
    (hbk : pKg.baseKey.take 33 = p0.baseKey.take 33)
    (hct_eq : pKg.kyberCiphertext = p0.kyberCiphertext)
    (hinner : pKg.inner = p0.inner)
    (hsalts_ok : ∀ s ∈ salts0, DhNormalized s ∧ StrictShiftSafe s)
    (hp0 : parseTrSignalMsg x0.msg = some msg0)
    (hmac : MacLenOk msg0.mac)
    (hOkNew : ∀ u ∈ [x0.ek, x0.ct, x0.msg] ++
        (bobTrials (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
          tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0),
      ShiftTermOk u)
    (hDkNew : ∀ u ∈ [x0.ek, x0.ct, x0.msg] ++
        (bobTrials (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
          tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0),
      DhFlipKeysOk (· ∈ dhKeys) u)
    (hOkSends : ∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), ShiftTermOk u)
    (hDkSends : ∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      DhFlipKeysOk (· ∈ dhKeys) u)
    (hOkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r)
    (hDkSts : ∀ ls ∈ storedStates
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w) tr0,
      ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeys) r)
    (hOkPts : ∀ u ∈ plaintextTerms vis0, ShiftTermOk u)
    (hDkPts : ∀ u ∈ plaintextTerms vis0, DhFlipKeysOk (· ∈ dhKeys) u)
    (hNoBob0 : ¬ BobSessionStartCollidesOrImplicitRejectsOn
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0 salts0 p0 x0)
    (hExDisj : ExtraLeavesDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0
      ([x0.ek, x0.ct, x0.msg] ++
        (bobTrials (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
          tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0))
      (shiftExtraLeavesKg ks w.withOpk))
    (hDhDisj : DhKeysDisjoint
      (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB))
      (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
      (bridgeSem interp ks) g0 tr0 vis0
      ([x0.ek, x0.ct, x0.msg] ++
        (bobTrials (compRecordsReal (patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)) w)
          tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0))
      (shiftExtraLeavesKg ks w.withOpk) dhKeys) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks
        (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0) trN
        (vis0.map (shiftVisEntry (baseLen w.withOpk) (extraDelta w.withOpk)))
        (salts0.map (shiftTerm (baseLen w.withOpk) (extraDelta w.withOpk))) pKg
        (shiftPreKeyRep (baseLen w.withOpk) (extraDelta w.withOpk) x0) :=
  not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_core hc hreal hPub hcompat hgs0 hr
    hkpk hopk hbk hct_eq hinner hsalts_ok
    (hOkNew x0.ek (by simp)).1 (hOkNew x0.ek (by simp)).2.2.1
    (hOkNew x0.ct (by simp)).1 (hOkNew x0.ct (by simp)).2.2.1
    (hOkNew x0.msg (by simp)).1 (hOkNew x0.msg (by simp)).2.2.1 hp0 hmac hNoBob0
    (fun h0 => not_memoCollisionOnKeygen_of_shift_noOrd (newPts0 := []) hc hcompat hgs0 hpref0
      hprefN hr hNoPost hOkNew hDkNew hOkSends hDkSends hOkSts hDkSts hOkPts hDkPts h0 hExDisj
      hDhDisj)

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
