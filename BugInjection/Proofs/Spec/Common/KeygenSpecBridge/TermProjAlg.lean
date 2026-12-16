/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProj
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesAlgKit
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Sign

/-!
# Algebraic Commutation and Attacker-Knowledge Preservation for `projTerm` / `unprojTerm`

Proves:
1. 12-theory algebraic commutation and `SafeTerm`/`FillAllowed` preservation for `projTerm`
   (`dh`, `X25519`, `Spqr`, `SymEnc.symDec`, `PQKem.kemDecap`, `Signature.verify`, `TrWire`,
   `parseTrSignalMsg` on `computeMac`-tailed terms);
2. Protocol key-schedule and `TRState` projection (`projRecvChain`, `projDRState`, `projTRState`);
3. Modular 29-rule induction `composed_attackerKnows_ind` over `DY.Bytes.AttackerKnows`;
4. Forward attacker-knowledge preservation `projTerm_attackerKnows_inv` (`AttackerKnows trN` →
   `SafeTerm`, `NoIkBInUnwrap`, `FillAllowed`, `EncapKnown`, and `(projTerm cfg b).AttackerKnows tr0`);
5. Reverse attacker-knowledge preservation `unprojTerm_attackerKnows` (`AttackerKnows tr0` →
   `(unprojTerm cfg (·.AttackerKnows trN) b).AttackerKnows trN`).
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg

open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement (litOf randTerm)
open DY.Libsignal.PQXDH (HandshakeKeys encodeEC encodeKEM pqxdhIkm pqxdhKdf)
open DY.Libsignal.TripleRatchet (
  DRState MessageKeys RecvChain TRSignalMsg TRState
  chainKeyAt computeMac consumeMessageKey createChain findRecvChain
  hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac initAliceState initBobState
  kdfCk kdfRk lit litByte parseTrSignalMsg pushRecvChain recvHalfStep
  setRecvChain skippedSeeds spqrA2B spqrB2A trHonestWireMsg trMsgKeys
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd (
  ComposedPredSpec attackerKnows_concat attackerKnows_litOf composedBytes_ind composedPred
  composedRec_concat composedRec_dhPk composedRec_dh_pack composedRec_kdf composedRec_kemEncap
  composedRec_kemPk composedRec_kemRej composedRec_kemSS composedRec_lit composedRec_rand
  composedRec_sign composedRec_spqrChainKey composedRec_spqrInit composedRec_spqrRecvKey
  composedRec_spqrRecvSt composedRec_spqrSendKey composedRec_spqrSendMsg composedRec_spqrSendSt
  composedRec_sym composedRec_trWire composedRec_trunc composedRec_var composedRec_vk concat_inj
  ctorIdx ctorIdx_concat ctorIdx_dh ctorIdx_dhPk ctorIdx_dh_fun ctorIdx_inv ctorIdx_kdf
  ctorIdx_kemEncap ctorIdx_kemPk ctorIdx_kemRej ctorIdx_kemSS ctorIdx_lit ctorIdx_rand
  ctorIdx_sign ctorIdx_spqrChainKey ctorIdx_spqrInit ctorIdx_spqrRecvKey ctorIdx_spqrRecvSt
  ctorIdx_spqrSendKey ctorIdx_spqrSendMsg ctorIdx_spqrSendSt ctorIdx_sym ctorIdx_trWire
  ctorIdx_trunc ctorIdx_var ctorIdx_vk pack_concat pack_dhPk pack_kdf pack_kemPk pack_sym
  pack_trunc pack_vk tagTerm tagTerm_attackerKnows tagTerm_view?_none termDepth termDepth_sym
  zeroPad zeroTree zeroTree_closed
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesAlgKit (
  AlgHomCore AlgPredCore hom_parseTrSignalMsg_of_mac_length8 hom_spqrRecv hom_spqrSend
  pred_dh_of_dhPk_dhPack pred_normalizeX25519Key pred_spqrRecv pred_spqrSend
  pred_x25519TorsionVariant
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs (
  ProjCfg SafeTerm isFillKemPk isFillKemRej isFillSign isFillTerm projTerm unprojTerm
  projTerm_concat projTerm_dhPk projTerm_dh_pack projTerm_kdf projTerm_kemEncap
  projTerm_kemPk projTerm_kemRej projTerm_kemSS projTerm_lit projTerm_rand
  projTerm_sign projTerm_spqrChainKey projTerm_spqrInit projTerm_spqrRecvKey
  projTerm_spqrRecvSt projTerm_spqrSendKey projTerm_spqrSendMsg projTerm_spqrSendSt
  projTerm_sym projTerm_trWire projTerm_trunc projTerm_var projTerm_vk
  safeTerm_concat safeTerm_dhPk safeTerm_dh_pack safeTerm_kdf safeTerm_kemEncap
  safeTerm_kemPk safeTerm_kemRej safeTerm_kemSS safeTerm_lit safeTerm_rand
  safeTerm_sign safeTerm_spqrChainKey safeTerm_spqrInit safeTerm_spqrRecvKey
  safeTerm_spqrRecvSt safeTerm_spqrSendKey safeTerm_spqrSendMsg safeTerm_spqrSendSt
  safeTerm_sym safeTerm_trWire safeTerm_trunc safeTerm_var safeTerm_vk
  unprojTerm_concat unprojTerm_dhPk unprojTerm_dh_pack unprojTerm_kdf
  unprojTerm_kemEncap unprojTerm_kemPk unprojTerm_kemRej unprojTerm_kemSS
  unprojTerm_lit unprojTerm_rand unprojTerm_sign unprojTerm_spqrChainKey
  unprojTerm_spqrInit unprojTerm_spqrRecvKey unprojTerm_spqrRecvSt
  unprojTerm_spqrSendKey unprojTerm_spqrSendMsg unprojTerm_spqrSendSt
  unprojTerm_sym unprojTerm_trWire unprojTerm_trunc unprojTerm_var unprojTerm_vk
)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs.ProjCfg
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProj (
  FillAllowed fillAllowed_concat fillAllowed_dhPk fillAllowed_dh_pack fillAllowed_kdf
  fillAllowed_kemEncap fillAllowed_kemPk fillAllowed_kemRej fillAllowed_kemSS
  fillAllowed_lit fillAllowed_rand fillAllowed_sign fillAllowed_spqrChainKey
  fillAllowed_spqrInit fillAllowed_spqrRecvKey fillAllowed_spqrRecvSt
  fillAllowed_spqrSendKey fillAllowed_spqrSendMsg fillAllowed_spqrSendSt
  fillAllowed_sym fillAllowed_trWire fillAllowed_trunc fillAllowed_var
  fillAllowed_vk fillPayload_attackerKnows projTerm_inj projTerm_literalToBytes
  projTerm_randTerm safeTerm_randTerm setupPayload_attackerKnows unprojTerm_dh
  unprojTerm_literalToBytes unprojTerm_projTerm unprojTerm_randTerm
)

/-! ## 1. 12-Theory Algebraic Commutation and Safety for `projTerm` -/

theorem safeTerm_literalToBytes (cfg : ProjCfg) (b : ByteArray) :
    SafeTerm cfg (DY.Literal.literalToBytes b) := by
  change SafeTerm cfg ({ lit := b } : DY.Literal.Literal.SubF DY.Bytes).pack
  rw [safeTerm_lit]; trivial

theorem fillAllowed_literalToBytes (cfg : ProjCfg) (af : DY.Bytes → Prop) (b : ByteArray) :
    FillAllowed cfg af (DY.Literal.literalToBytes b) := by
  change FillAllowed cfg af ({ lit := b } : DY.Literal.Literal.SubF DY.Bytes).pack
  rw [fillAllowed_lit]; trivial

theorem safeTerm_dh (cfg : ProjCfg) {a b : DY.Bytes}
    (ha : SafeTerm cfg a) (hb : SafeTerm cfg b) :
    SafeTerm cfg (DY.DiffieHellman.dh a b) := by
  have hb_ne : b ≠ randTerm cfg.baseA 32 := by
    intro h; rw [h, safeTerm_randTerm] at hb; exact hb.2.2.2.1 rfl
  simp only [DY.DiffieHellman.dh]
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none =>
    rw [safeTerm_dh_pack]; dsimp only
    refine ⟨fun s hs => ?_, Or.inr ⟨ha, hb⟩⟩
    rw [hs] at hv
    change ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.view?
      DY.DiffieHellman.DhPk.SubF = none at hv
    rw [DY.BytesView.view_pack] at hv; cases hv
  | some x =>
    have ha_eq : a = DY.DiffieHellman.dhPk x.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
      rw [hv] at hp; exact hp.symm
    dsimp only
    by_cases hle : b ≤ x.sk
    · simp only [hle, ↓reduceIte]
      rw [safeTerm_dh_pack]; dsimp only
      refine ⟨fun s hs => ?_, Or.inr ⟨by change SafeTerm cfg (DY.DiffieHellman.dhPk x.sk); rw [← ha_eq]; exact ha, hb⟩⟩
      have hseq : s = x.sk := (congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs)).symm
      rw [hseq]; exact hle
    · simp only [hle, ↓reduceIte]
      have hle' : x.sk ≤ b := (Std.Total.total (r := (· ≤ ·)) b x.sk).resolve_left hle
      rw [safeTerm_dh_pack]; dsimp only
      refine ⟨fun s hs => ?_, ?_⟩
      · have hseq : s = b := (congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hs)).symm
        rw [hseq]; exact hle'
      · by_cases hbase : x.sk = randTerm cfg.baseA 32
        · left
          refine ⟨hbase, b, rfl, ?_, hb_ne⟩
          change SafeTerm cfg (DY.DiffieHellman.dhPk b)
          rw [safeTerm_dhPk]; exact Or.inr hb
        · right
          rw [ha_eq, safeTerm_dhPk] at ha
          refine ⟨?_, ha.resolve_left hbase⟩
          change SafeTerm cfg (DY.DiffieHellman.dhPk b)
          rw [safeTerm_dhPk]; exact Or.inr hb

theorem projTerm_dh (cfg : ProjCfg) {a b : DY.Bytes} (hb : b ≠ randTerm cfg.baseA 32) :
    projTerm cfg (DY.DiffieHellman.dh a b) =
      DY.DiffieHellman.dh (projTerm cfg a) (projTerm cfg b) := by
  conv => lhs; simp only [DY.DiffieHellman.dh]
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none =>
    rw [projTerm_dh_pack]
    simp only [hb, ↓reduceIte]
  | some x =>
    have ha_eq : a = DY.DiffieHellman.dhPk x.sk := by
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a
      rw [hv] at hp; exact hp.symm
    dsimp only
    by_cases hle : b ≤ x.sk
    · simp only [hle, ↓reduceIte]
      rw [projTerm_dh_pack]; dsimp only
      simp only [hb, ↓reduceIte]
      rw [ha_eq]; rfl
    · simp only [hle, ↓reduceIte]
      rw [projTerm_dh_pack]; dsimp only
      by_cases hbase : x.sk = randTerm cfg.baseA 32
      · simp only [hbase, ↓reduceIte]
        have hv2 : ({ sk := b } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.view?
            DY.DiffieHellman.DhPk.SubF = some ⟨b⟩ := DY.BytesView.view_pack _
        rw [hv2]; dsimp only
        rw [ha_eq, hbase, projTerm_dhPk]
        simp only [↓reduceIte]
      · simp only [hbase, ↓reduceIte]
        change DY.DiffieHellman.dh (projTerm cfg (DY.DiffieHellman.dhPk b)) (projTerm cfg x.sk) = _
        rw [ha_eq, projTerm_dhPk, projTerm_dhPk]
        simp only [hb, hbase, ↓reduceIte]
        exact DY.DiffieHellman.dh_commutes (projTerm cfg b) (projTerm cfg x.sk)

private theorem ctorIdx_tagTerm (M : Nat) (pay : DY.Bytes) (v : HwBytes) :
    ctorIdx (tagTerm M pay v) = 2 := ctorIdx_concat _

private theorem projTerm_ctorIdx (cfg : ProjCfg) (t : DY.Bytes) :
    ctorIdx (projTerm cfg t) = ctorIdx t ∨ ctorIdx (projTerm cfg t) = 2 := by
  refine composedBytes_ind
    (P := fun u => ctorIdx (projTerm cfg u) = ctorIdx u ∨ ctorIdx (projTerm cfg u) = 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  all_goals
    intros
    try simp only [pack_concat, pack_dhPk, pack_kdf, pack_sym, pack_trunc, pack_kemPk, pack_vk]
    simp only [projTerm_rand, projTerm_lit, projTerm_concat, projTerm_dhPk, projTerm_dh_pack,
      projTerm_kdf, projTerm_sym, projTerm_trunc, projTerm_var, projTerm_kemPk, projTerm_kemEncap,
      projTerm_kemSS, projTerm_kemRej, projTerm_vk, projTerm_sign, projTerm_spqrInit,
      projTerm_spqrSendSt, projTerm_spqrSendKey, projTerm_spqrSendMsg, projTerm_spqrRecvSt,
      projTerm_spqrRecvKey, projTerm_spqrChainKey, projTerm_trWire]
  all_goals try split
  all_goals try split
  all_goals try split
  all_goals try split
  all_goals
    try dsimp only [DY.DiffieHellman.dhPk, DY.KdfExtract.kdfExtract, DY.SymEnc.symEnc,
      DY.Trunc.trunc8, DY.PQKem.kemPk, DY.Signature.vk, DY.Signature.sign]
    try simp only [ctorIdx_rand, ctorIdx_dh, ctorIdx_dh_fun, ctorIdx_var, ctorIdx_kemEncap,
      ctorIdx_kemSS, ctorIdx_kemRej, ctorIdx_spqrInit, ctorIdx_spqrSendSt, ctorIdx_spqrSendKey,
      ctorIdx_spqrSendMsg, ctorIdx_spqrRecvSt, ctorIdx_spqrRecvKey, ctorIdx_spqrChainKey,
      ctorIdx_trWire, ctorIdx_dhPk, ctorIdx_kdf, ctorIdx_sym, ctorIdx_trunc, ctorIdx_kemPk,
      ctorIdx_vk, ctorIdx_sign, true_or]
    try first
    | exact Or.inl rfl
    | (right; (try unfold tSpkA tPqA tOtB tSigSpkA tSigPqA tSigOtB); exact ctorIdx_tagTerm _ _ _)
    | (right; exact ctorIdx_concat _)

private theorem projTerm_view?_eq_none_of_ctorIdx
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (k : Nat) (hk_ne2 : k ≠ 2)
    (hSome : ∀ x : F DY.Bytes, ctorIdx (DY.BytesView.pack x) = k)
    (hInv : ∀ t : DY.Bytes, ctorIdx t = k → (t.view? F).isSome = true)
    (cfg : ProjCfg) (t : DY.Bytes) (hv : t.view? F = none) :
    (projTerm cfg t).view? F = none := by
  have ht_ne : ctorIdx t ≠ k := fun heq => by
    have hs := hInv t heq; rw [hv] at hs; cases hs
  have hp_ne : ctorIdx (projTerm cfg t) ≠ k := by
    rcases projTerm_ctorIdx cfg t with h | h <;> omega
  cases hvp : (projTerm cfg t).view? F with
  | none => rfl
  | some x =>
    have hp := DY.Bytes.pack_view? F (projTerm cfg t)
    rw [hvp] at hp
    exact absurd (hp ▸ hSome x) hp_ne

/-- Helper proving `(fn t).view? F = (t.view? F).map g` from `pack`-preservation and `none`-preservation. -/
private theorem view?_eq_map_of_none {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (fn : DY.Bytes → DY.Bytes) (g : F DY.Bytes → F DY.Bytes)
    (hSome : ∀ x : F DY.Bytes, fn (DY.BytesView.pack x) = DY.BytesView.pack (g x))
    (hNone : ∀ t : DY.Bytes, t.view? F = none → (fn t).view? F = none) (t : DY.Bytes) :
    (fn t).view? F = (t.view? F).map g := by
  cases hv : t.view? F with
  | none => exact hNone t hv
  | some x =>
    have hp := DY.Bytes.pack_view? F t
    rw [hv] at hp; rw [← hp, hSome x, DY.BytesView.view_pack]; rfl

theorem projTerm_view?_rand (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.Random.Random = t.view? DY.Random.Random := by
  simpa using view?_eq_map_of_none (projTerm cfg) id (projTerm_rand cfg)
    (projTerm_view?_eq_none_of_ctorIdx 0 (by omega) ctorIdx_rand (fun u => (ctorIdx_inv u).rand) cfg) t

theorem projTerm_eq_randTerm_iff (cfg : ProjCfg) (t : DY.Bytes) (i n : Nat) :
    projTerm cfg t = randTerm i n ↔ t = randTerm i n := by
  constructor
  · intro h
    have hv := projTerm_view?_rand cfg t
    rw [h] at hv
    have hvr : (randTerm i n).view? DY.Random.Random = some ⟨i, n⟩ := DY.BytesView.view_pack _
    rw [hvr] at hv
    have hp := DY.Bytes.pack_view? DY.Random.Random t
    rw [← hv] at hp
    exact hp.symm
  · rintro rfl; exact projTerm_randTerm cfg i n

theorem projTerm_view?_lit (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.Literal.Literal.SubF = t.view? DY.Literal.Literal.SubF := by
  simpa using view?_eq_map_of_none (projTerm cfg) id (projTerm_lit cfg)
    (projTerm_view?_eq_none_of_ctorIdx 1 (by omega) ctorIdx_lit (fun u => (ctorIdx_inv u).lit) cfg) t

theorem projTerm_bytesToLiteral (cfg : ProjCfg) (t : DY.Bytes) :
    DY.Literal.bytesToLiteral (projTerm cfg t) = DY.Literal.bytesToLiteral t := by
  simp only [DY.Literal.bytesToLiteral, projTerm_view?_lit]

theorem projTerm_view?_var (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.X25519.Variant.SubF =
      (t.view? DY.X25519.Variant.SubF).map (fun x => { x with key := projTerm cfg x.key }) :=
  view?_eq_map_of_none (projTerm cfg) (fun x => { x with key := projTerm cfg x.key })
    (projTerm_var cfg)
    (projTerm_view?_eq_none_of_ctorIdx 8 (by omega) ctorIdx_var (fun u => (ctorIdx_inv u).var) cfg) t

theorem projTerm_normalizeX25519Key (cfg : ProjCfg) (t : DY.Bytes) :
    projTerm cfg (DY.X25519.normalizeX25519Key t) =
      DY.X25519.normalizeX25519Key (projTerm cfg t) := by
  simp only [DY.X25519.normalizeX25519Key, projTerm_view?_var]
  cases t.view? DY.X25519.Variant.SubF <;> rfl

theorem projTerm_x25519TorsionVariant (cfg : ProjCfg) (t : DY.Bytes) (v : Fin 4) (tor : Fin 8) :
    projTerm cfg (DY.X25519.x25519TorsionVariant t v tor) =
      DY.X25519.x25519TorsionVariant (projTerm cfg t) v tor := by
  simp only [DY.X25519.x25519TorsionVariant]
  split
  · exact projTerm_normalizeX25519Key cfg t
  · rw [projTerm_var, projTerm_normalizeX25519Key]

theorem projTerm_x25519LowOrder (cfg : ProjCfg) (t : DY.Bytes) :
    DY.X25519.x25519LowOrder (projTerm cfg t) = DY.X25519.x25519LowOrder t := by
  simp only [DY.X25519.x25519LowOrder, ← projTerm_normalizeX25519Key, projTerm_bytesToLiteral]

theorem projTerm_isCanonicalKey (cfg : ProjCfg) (t : DY.Bytes) :
    DY.X25519.isCanonicalKey (projTerm cfg t) = DY.X25519.isCanonicalKey t := by
  simp only [DY.X25519.isCanonicalKey, projTerm_view?_var, projTerm_x25519LowOrder]
  cases t.view? DY.X25519.Variant.SubF <;> rfl

theorem projTerm_agree (cfg : ProjCfg) {a b : DY.Bytes} (hb : b ≠ randTerm cfg.baseA 32) :
    projTerm cfg (DY.X25519.agree a b) =
      DY.X25519.agree (projTerm cfg a) (projTerm cfg b) := by
  simp only [DY.X25519.agree, projTerm_dh cfg hb, projTerm_normalizeX25519Key]

theorem safeTerm_normalizeX25519Key (cfg : ProjCfg) {t : DY.Bytes} (ht : SafeTerm cfg t) :
    SafeTerm cfg (DY.X25519.normalizeX25519Key t) :=
  pred_normalizeX25519Key (fun h => (safeTerm_var cfg _).mp h) ht

theorem safeTerm_x25519TorsionVariant (cfg : ProjCfg) {t : DY.Bytes} (v : Fin 4) (tor : Fin 8)
    (ht : SafeTerm cfg t) :
    SafeTerm cfg (DY.X25519.x25519TorsionVariant t v tor) :=
  pred_x25519TorsionVariant (fun h => (safeTerm_var cfg _).mp h)
    (fun h => (safeTerm_var cfg _).mpr h) v tor ht

theorem safeTerm_agree (cfg : ProjCfg) {a b : DY.Bytes}
    (ha : SafeTerm cfg a) (hb : SafeTerm cfg b) :
    SafeTerm cfg (DY.X25519.agree a b) :=
  safeTerm_dh cfg (safeTerm_normalizeX25519Key cfg ha) hb

local macro "def_pv2 " n:ident "(" F:term ")" k:num a:ident b:ident
    pLem:ident cLem:ident invF:ident : command => `(
  theorem $n (cfg : ProjCfg) (t : DY.Bytes) :
      (projTerm cfg t).view? $F =
        (t.view? $F).map (fun x => ⟨projTerm cfg x.$a, projTerm cfg x.$b⟩) :=
    view?_eq_map_of_none (projTerm cfg) _ ($pLem cfg)
      (projTerm_view?_eq_none_of_ctorIdx $k (by omega) $cLem (fun u => (ctorIdx_inv u).$invF) cfg) t)

def_pv2 projTerm_view?_spqrInit (DY.Spqr.InitState.SubF) 15 authKey params
  projTerm_spqrInit ctorIdx_spqrInit spqrInit
def_pv2 projTerm_view?_spqrSendSt (DY.Spqr.SendState.SubF) 16 st coins
  projTerm_spqrSendSt ctorIdx_spqrSendSt spqrSendSt
def_pv2 projTerm_view?_spqrSendKey (DY.Spqr.SendKey.SubF) 17 st coins
  projTerm_spqrSendKey ctorIdx_spqrSendKey spqrSendKey
def_pv2 projTerm_view?_spqrSendMsg (DY.Spqr.SendMsg.SubF) 18 st coins
  projTerm_spqrSendMsg ctorIdx_spqrSendMsg spqrSendMsg
def_pv2 projTerm_view?_spqrRecvSt (DY.Spqr.RecvState.SubF) 19 st msg
  projTerm_spqrRecvSt ctorIdx_spqrRecvSt spqrRecvSt
def_pv2 projTerm_view?_spqrRecvKey (DY.Spqr.RecvKey.SubF) 20 st msg
  projTerm_spqrRecvKey ctorIdx_spqrRecvKey spqrRecvKey

theorem projTerm_view?_spqrChainKey (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.Spqr.ChainKey.SubF =
      (t.view? DY.Spqr.ChainKey.SubF).map
        (fun x => ⟨projTerm cfg x.authKey, projTerm cfg x.params, projTerm cfg x.idx⟩) :=
  view?_eq_map_of_none (projTerm cfg) _ (projTerm_spqrChainKey cfg)
    (projTerm_view?_eq_none_of_ctorIdx 21 (by omega) ctorIdx_spqrChainKey
      (fun u => (ctorIdx_inv u).spqrChainKey) cfg) t

theorem projTerm_spqrEmptyMsg (cfg : ProjCfg) (t : DY.Bytes) :
    DY.Spqr.spqrEmptyMsg (projTerm cfg t) = DY.Spqr.spqrEmptyMsg t := by
  simp only [DY.Spqr.spqrEmptyMsg, projTerm_bytesToLiteral]

theorem projTerm_spqrParamsDir? (cfg : ProjCfg) (t : DY.Bytes) :
    DY.Spqr.spqrParamsDir? (projTerm cfg t) = DY.Spqr.spqrParamsDir? t := by
  simp only [DY.Spqr.spqrParamsDir?, projTerm_bytesToLiteral]

theorem projTerm_spqrSend (cfg : ProjCfg) (st coins : DY.Bytes) :
    (projTerm cfg (DY.Spqr.spqrSend st coins).1,
     projTerm cfg (DY.Spqr.spqrSend st coins).2.1,
     projTerm cfg (DY.Spqr.spqrSend st coins).2.2) =
    DY.Spqr.spqrSend (projTerm cfg st) (projTerm cfg coins) :=
  hom_spqrSend (projTerm_literalToBytes cfg) (projTerm_view?_spqrInit cfg)
    (projTerm_spqrSendSt cfg) (projTerm_spqrSendKey cfg) (projTerm_spqrSendMsg cfg)
    (projTerm_spqrChainKey cfg) st coins

theorem projTerm_spqrRecv (cfg : ProjCfg) (st msg : DY.Bytes) (idx : UInt32) :
    (DY.Spqr.spqrRecv st msg idx).map (fun r => (projTerm cfg r.1, projTerm cfg r.2)) =
      DY.Spqr.spqrRecv (projTerm cfg st) (projTerm cfg msg) idx :=
  hom_spqrRecv (projTerm_literalToBytes cfg) (projTerm_view?_spqrInit cfg)
    (projTerm_spqrRecvSt cfg) (projTerm_spqrRecvKey cfg) (projTerm_spqrChainKey cfg)
    (projTerm_spqrEmptyMsg cfg) (projTerm_spqrParamsDir? cfg) st msg idx

theorem safeTerm_spqrSend (cfg : ProjCfg) {st coins : DY.Bytes}
    (hst : SafeTerm cfg st) (hcoins : SafeTerm cfg coins) :
    SafeTerm cfg (DY.Spqr.spqrSend st coins).1 ∧
    SafeTerm cfg (DY.Spqr.spqrSend st coins).2.1 ∧
    SafeTerm cfg (DY.Spqr.spqrSend st coins).2.2 :=
  pred_spqrSend (safeTerm_literalToBytes cfg) (fun h => (safeTerm_spqrInit cfg _).mp h)
    (fun h1 h2 => (safeTerm_spqrSendSt cfg _).mpr ⟨h1, h2⟩)
    (fun h1 h2 => (safeTerm_spqrSendKey cfg _).mpr ⟨h1, h2⟩)
    (fun h1 h2 => (safeTerm_spqrSendMsg cfg _).mpr ⟨h1, h2⟩)
    (fun h1 h2 h3 => (safeTerm_spqrChainKey cfg _).mpr ⟨h1, h2, h3⟩) hst hcoins

theorem safeTerm_spqrRecv (cfg : ProjCfg) {st msg : DY.Bytes} {idx : UInt32}
    {r : DY.Bytes × DY.Bytes}
    (hst : SafeTerm cfg st) (hmsg : SafeTerm cfg msg)
    (h : DY.Spqr.spqrRecv st msg idx = some r) :
    SafeTerm cfg r.1 ∧ SafeTerm cfg r.2 :=
  pred_spqrRecv (safeTerm_literalToBytes cfg) (fun h => (safeTerm_spqrInit cfg _).mp h)
    (fun h1 h2 => (safeTerm_spqrRecvSt cfg _).mpr ⟨h1, h2⟩)
    (fun h1 h2 => (safeTerm_spqrRecvKey cfg _).mpr ⟨h1, h2⟩)
    (fun h1 h2 h3 => (safeTerm_spqrChainKey cfg _).mpr ⟨h1, h2, h3⟩) hst hmsg h

theorem projTerm_view?_symEnc (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.SymEnc.Enc.SubF =
      (t.view? DY.SymEnc.Enc.SubF).map
        (fun x => { key := projTerm cfg x.key, iv := projTerm cfg x.iv, msg := projTerm cfg x.msg }) :=
  view?_eq_map_of_none (projTerm cfg) _ (fun x => projTerm_sym cfg x.key x.iv x.msg)
    (projTerm_view?_eq_none_of_ctorIdx 6 (by omega) ctorIdx_sym
      (fun u => (ctorIdx_inv u).sym) cfg) t

theorem projTerm_symDec_some (cfg : ProjCfg) {k iv ct msg : DY.Bytes}
    (h : DY.SymEnc.symDec k iv ct = some msg) :
    DY.SymEnc.symDec (projTerm cfg k) (projTerm cfg iv) (projTerm cfg ct) =
      some (projTerm cfg msg) := by
  have hct := DY.SymEnc.symDec_eq_some k iv ct msg h
  rw [hct, projTerm_sym]
  exact DY.SymEnc.symDec_symEnc _ _ _

theorem projTerm_symDec (cfg : ProjCfg) (hM : 1 ≤ cfg.M) {k iv ct : DY.Bytes}
    (hsk : SafeTerm cfg k) (hdk : termDepth k ≤ cfg.M)
    (hsiv : SafeTerm cfg iv) (hdiv : termDepth iv ≤ cfg.M)
    (hsct : SafeTerm cfg ct) (hdct : termDepth ct ≤ cfg.M) :
    (DY.SymEnc.symDec k iv ct).map (projTerm cfg) =
      DY.SymEnc.symDec (projTerm cfg k) (projTerm cfg iv) (projTerm cfg ct) := by
  simp only [DY.SymEnc.symDec, projTerm_view?_symEnc]
  cases hv : ct.view? DY.SymEnc.Enc.SubF with
  | none => rfl
  | some x =>
    have hp := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF ct
    rw [hv] at hp
    rw [← hp] at hsct
    change SafeTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg) at hsct
    rw [safeTerm_sym] at hsct
    have hdx1 : termDepth x.key ≤ cfg.M := by
      rw [← hp] at hdct
      change termDepth (DY.SymEnc.symEnc x.key x.iv x.msg) ≤ cfg.M at hdct
      rw [termDepth_sym] at hdct; omega
    have hdx2 : termDepth x.iv ≤ cfg.M := by
      rw [← hp] at hdct
      change termDepth (DY.SymEnc.symEnc x.key x.iv x.msg) ≤ cfg.M at hdct
      rw [termDepth_sym] at hdct; omega
    simp only [Option.map_some]
    by_cases h1 : k = x.key ∧ iv = x.iv
    · simp only [h1.1, h1.2, and_self, ↓reduceIte, Option.map_some]
    · have h2 : ¬ (projTerm cfg k = projTerm cfg x.key ∧ projTerm cfg iv = projTerm cfg x.iv) := by
        rintro ⟨hk, hiv⟩
        exact h1 ⟨projTerm_inj cfg hM hsk hdk hsct.1 hdx1 hk,
                  projTerm_inj cfg hM hsiv hdiv hsct.2.1 hdx2 hiv⟩
      simp only [h1, h2, ↓reduceIte, Option.map_none]

def_pv2 projTerm_view?_kemEncap (DY.PQKem.Encap.SubF) 10 pk entropy
  projTerm_kemEncap ctorIdx_kemEncap kemEncap

theorem projTerm_kemPk_eq_bob_iff (cfg : ProjCfg) (pk : DY.Bytes) :
    projTerm cfg pk = DY.PQKem.kemPk (randTerm 16 64) ↔ pk = DY.PQKem.kemPk (randTerm 16 64) := by
  constructor
  · intro h
    have hv : (projTerm cfg pk).view? DY.PQKem.Pk.SubF = some ⟨randTerm 16 64⟩ := by
      rw [h]; exact DY.BytesView.view_pack _
    have hpk_is_pk : ∃ s, pk = DY.PQKem.kemPk s := by
      cases hvp : pk.view? DY.PQKem.Pk.SubF with
      | some x =>
        have hp := DY.Bytes.pack_view? DY.PQKem.Pk.SubF pk
        rw [hvp] at hp; exact ⟨x.sk, hp.symm⟩
      | none =>
        have hnone : (projTerm cfg pk).view? DY.PQKem.Pk.SubF = none :=
          projTerm_view?_eq_none_of_ctorIdx 9 (by omega) ctorIdx_kemPk
            (fun u => (ctorIdx_inv u).kemPk) cfg pk hvp
        rw [hnone] at hv; cases hv
    obtain ⟨s, rfl⟩ := hpk_is_pk
    rw [projTerm_kemPk] at hv
    split at hv
    · unfold tPqA at hv; rw [tagTerm_view?_none DY.PQKem.Pk.SubF] at hv; cases hv
    · split at hv
      · unfold tOtB at hv; rw [tagTerm_view?_none DY.PQKem.Pk.SubF] at hv; cases hv
      · split at hv
        · rw [tagTerm_view?_none DY.PQKem.Pk.SubF] at hv; cases hv
        · change ({ sk := projTerm cfg s } : DY.PQKem.Pk.SubF DY.Bytes).pack.view?
            DY.PQKem.Pk.SubF = some ⟨randTerm 16 64⟩ at hv
          rw [DY.BytesView.view_pack] at hv
          injection hv with hsub
          have hs : projTerm cfg s = randTerm 16 64 := congrArg DY.PQKem.Pk.SubF.sk hsub
          rw [projTerm_eq_randTerm_iff] at hs
          rw [hs]
  · rintro rfl
    have hneA : randTerm 16 64 ≠ randTerm (cfg.baseA + 6) 64 := by
      intro he; have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he)
      dsimp only at hts; unfold baseA at hts; split at hts <;> omega
    have hne26 : randTerm 16 64 ≠ randTerm 26 64 := by
      intro he; have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he)
      dsimp only at hts; omega
    have hnf : ¬ isFillKemPk cfg (randTerm 16 64) := fun hm => hm.1 rfl
    rw [projTerm_kemPk]
    simp only [hneA, hne26, hnf, and_false, ↓reduceIte, projTerm_randTerm]

/-- Unconditional commutation of `projTerm` with Bob's last-resort Kyber decapsulation
(`randTerm 16 64`). -/
theorem projTerm_kemDecap_bob (cfg : ProjCfg) (ct : DY.Bytes) :
    (DY.PQKem.kemDecap (randTerm 16 64) ct : Option DY.Bytes).map (projTerm cfg) =
      DY.PQKem.kemDecap (randTerm 16 64) (projTerm cfg ct) := by
  simp only [DY.PQKem.kemDecap, projTerm_view?_kemEncap]
  cases ct.view? DY.PQKem.Encap.SubF with
  | none => rfl
  | some x =>
    simp only [Option.map_some]
    by_cases hpk : x.pk = DY.PQKem.kemPk (randTerm 16 64)
    · have hpk' : projTerm cfg x.pk = DY.PQKem.kemPk (randTerm 16 64) :=
        (projTerm_kemPk_eq_bob_iff cfg x.pk).mpr hpk
      have hv : (DY.PQKem.kemPk (randTerm 16 64)).view? DY.PQKem.Pk.SubF = some ⟨randTerm 16 64⟩ :=
        DY.BytesView.view_pack _
      rw [hpk', hpk, hv]
      simp only [↓reduceIte, Option.map_some, projTerm_kemSS]
      rw [← hpk, hpk', hpk]
    · have hpk' : projTerm cfg x.pk ≠ DY.PQKem.kemPk (randTerm 16 64) :=
        fun heq => hpk ((projTerm_kemPk_eq_bob_iff cfg x.pk).mp heq)
      have hvL : ∀ s : DY.PQKem.Pk.SubF DY.Bytes,
          x.pk.view? DY.PQKem.Pk.SubF = some s → randTerm 16 64 ≠ s.sk := by
        intro ⟨sk'⟩ hv heq
        dsimp only at heq
        apply hpk
        have hp := DY.Bytes.pack_view? DY.PQKem.Pk.SubF x.pk
        rw [hv] at hp; dsimp only at hp; rw [← heq] at hp; exact hp.symm
      have hvR : ∀ s : DY.PQKem.Pk.SubF DY.Bytes,
          (projTerm cfg x.pk).view? DY.PQKem.Pk.SubF = some s → randTerm 16 64 ≠ s.sk := by
        intro ⟨sk'⟩ hv heq
        dsimp only at heq
        apply hpk'
        have hp := DY.Bytes.pack_view? DY.PQKem.Pk.SubF (projTerm cfg x.pk)
        rw [hv] at hp; dsimp only at hp; rw [← heq] at hp; exact hp.symm
      cases h1 : x.pk.view? DY.PQKem.Pk.SubF with
      | none =>
        cases h2 : (projTerm cfg x.pk).view? DY.PQKem.Pk.SubF with
        | none => rfl
        | some s2 => simp only [hvR s2 h2, ↓reduceIte, Option.map_none]
      | some s1 =>
        simp only [hvL s1 h1, ↓reduceIte, Option.map_none]
        cases h2 : (projTerm cfg x.pk).view? DY.PQKem.Pk.SubF with
        | none => rfl
        | some s2 => simp only [hvR s2 h2, ↓reduceIte]

theorem projTerm_view?_trWire (cfg : ProjCfg) (t : DY.Bytes) :
    (projTerm cfg t).view? DY.TrWire.TrWireMsg.SubF =
      (t.view? DY.TrWire.TrWireMsg.SubF).map
        (fun x =>
          { x with
              senderRatchetKey := projTerm cfg x.senderRatchetKey,
              ciphertext := projTerm cfg x.ciphertext,
              pqRatchet := projTerm cfg x.pqRatchet }) :=
  view?_eq_map_of_none (projTerm cfg) _ (projTerm_trWire cfg)
    (projTerm_view?_eq_none_of_ctorIdx 22 (by omega) ctorIdx_trWire
      (fun u => (ctorIdx_inv u).trWire) cfg) t

theorem projTerm_trWireMsgFields? (cfg : ProjCfg) (t : DY.Bytes) :
    DY.TrWire.trWireMsgFields? (projTerm cfg t) =
      (DY.TrWire.trWireMsgFields? t).map
        (fun x =>
          { x with
              senderRatchetKey := projTerm cfg x.senderRatchetKey,
              ciphertext := projTerm cfg x.ciphertext,
              pqRatchet := projTerm cfg x.pqRatchet }) :=
  projTerm_view?_trWire cfg t

section KdfLengthHelper
unseal DY.Bytes

theorem kdfExtract_length (salt ikm : DY.Bytes) :
    (DY.KdfExtract.kdfExtract salt ikm).length = 32 := by
  have h : DY.Bytes.length (({ salt, ikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack) = 32 := by
    rw [DY.Bytes.length.eq]
    exact DY.KdfExtract.KdfExtract.SubF.length_eq_1 { salt, ikm } _
  exact h

end KdfLengthHelper

theorem projTerm_algHomCore (cfg : ProjCfg) : AlgHomCore (projTerm cfg) where
  lit := projTerm_literalToBytes cfg
  concat := projTerm_concat cfg
  kdf := projTerm_kdf cfg
  trunc := projTerm_trunc cfg

theorem computeMac_length (macKey senderIk receiverIk wire : DY.Bytes) :
    (computeMac macKey senderIk receiverIk wire).length = 8 := by
  unfold computeMac hmac
  rw [DY.Trunc.length_trunc8, kdfExtract_length]
  rfl

theorem projTerm_computeMac (cfg : ProjCfg) (macKey senderIk receiverIk wire : DY.Bytes) :
    projTerm cfg (computeMac macKey senderIk receiverIk wire) =
      computeMac (projTerm cfg macKey) (projTerm cfg senderIk) (projTerm cfg receiverIk)
        (projTerm cfg wire) :=
  (projTerm_algHomCore cfg).computeMac_eq macKey senderIk receiverIk wire

/-- Project a decoded `TRSignalMsg` via `projTerm cfg`. -/
@[expose] noncomputable def projTRSignalMsg (cfg : ProjCfg) (msg : TRSignalMsg) : TRSignalMsg :=
  { wire := projTerm cfg msg.wire
    mac := projTerm cfg msg.mac
    version := msg.version
    ratchetKey := projTerm cfg msg.ratchetKey
    counter := msg.counter
    ciphertext := projTerm cfg msg.ciphertext
    pqRatchet := projTerm cfg msg.pqRatchet }

theorem projTerm_parseTrSignalMsg_of_mac_length8 (cfg : ProjCfg) {t : DY.Bytes} {msg : TRSignalMsg}
    (hp : parseTrSignalMsg t = some msg)
    (hlen : (projTerm cfg msg.mac).length = 8) :
    parseTrSignalMsg (projTerm cfg t) = some (projTRSignalMsg cfg msg) :=
  hom_parseTrSignalMsg_of_mac_length8 (projTerm_concat cfg) (projTerm_trWireMsgFields? cfg) hp hlen

/-- Any `SafeTerm` signature verified under Bob's identity verification key `vk (randTerm 5 32)`
must be one of Bob's three setup signatures (`bobSpkSigTerm`, `bobLrPqSigTerm`, or `extraSigOtB`). -/
theorem safeTerm_verify_bob_eq_true (cfg : ProjCfg) {msg sig : DY.Bytes}
    (hsig : SafeTerm cfg sig)
    (hver : DY.Signature.verify (DY.Signature.vk (randTerm 5 32)) msg sig = true) :
    (sig = bobSpkSigTerm ∧ msg = encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))) ∨
    (sig = bobLrPqSigTerm ∧ msg = encodeKEM (DY.PQKem.kemPk (randTerm 16 64))) ∨
    (cfg.w.withOpk = true ∧ sig = extraSigOtB ∧
      msg = encodeKEM (DY.PQKem.kemPk (randTerm 26 64))) := by
  simp only [DY.Signature.verify] at hver
  cases hv : sig.view? DY.Signature.Sign.SubF with
  | none => rw [hv] at hver; cases hver
  | some x =>
    rw [hv] at hver
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hver
    obtain ⟨hmsg, hvk⟩ := hver
    have hsk : x.sk = randTerm 5 32 :=
      (congrArg DY.Signature.Vk.SubF.sk (DY.BytesView.pack_inj.mp hvk)).symm
    have hp := DY.Bytes.pack_view? DY.Signature.Sign.SubF sig
    rw [hv] at hp
    rw [← hp, safeTerm_sign] at hsig
    have h0ne5 : randTerm 0 32 ≠ randTerm 5 32 := by
      intro he; have hts := congrArg DY.Random.Random.timestamp (DY.BytesView.pack_inj.mp he)
      dsimp only at hts; omega
    rcases hsig with hA1 | hA2 | ⟨hw, hOt⟩ | hSpk | hPq | ⟨hne5, _, _, _⟩
    · exfalso
      have hsk0 : x.sk = randTerm 0 32 :=
        congrArg DY.Signature.Sign.SubF.sk (DY.BytesView.pack_inj.mp hA1)
      exact h0ne5 (hsk0.symm.trans hsk)
    · exfalso
      have hsk0 : x.sk = randTerm 0 32 :=
        congrArg DY.Signature.Sign.SubF.sk (DY.BytesView.pack_inj.mp hA2)
      exact h0ne5 (hsk0.symm.trans hsk)
    · right; right
      have hm : x.msg = encodeKEM (DY.PQKem.kemPk (randTerm 26 64)) :=
        congrArg DY.Signature.Sign.SubF.msg (DY.BytesView.pack_inj.mp hOt)
      exact ⟨hw, hp.symm.trans hOt, hmsg.trans hm⟩
    · left
      have hm : x.msg = encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)) :=
        congrArg DY.Signature.Sign.SubF.msg (DY.BytesView.pack_inj.mp hSpk)
      exact ⟨hp.symm.trans hSpk, hmsg.trans hm⟩
    · right; left
      have hm : x.msg = encodeKEM (DY.PQKem.kemPk (randTerm 16 64)) :=
        congrArg DY.Signature.Sign.SubF.msg (DY.BytesView.pack_inj.mp hPq)
      exact ⟨hp.symm.trans hPq, hmsg.trans hm⟩
    · exact absurd hsk hne5

/-! ## 2. Protocol Key-Schedule and State Projection -/

@[expose] noncomputable def projRecvChain (cfg : ProjCfg) (c : RecvChain) : RecvChain :=
  { c with ratchetKey := projTerm cfg c.ratchetKey, chainKey := projTerm cfg c.chainKey }

@[expose] noncomputable def projDRState (cfg : ProjCfg) (st : DRState) : DRState :=
  { st with
    myIk := projTerm cfg st.myIk
    peerIk := projTerm cfg st.peerIk
    rk := projTerm cfg st.rk
    dhs := projTerm cfg st.dhs
    cks := projTerm cfg st.cks
    sid := projTerm cfg st.sid
    recv := st.recv.map (projRecvChain cfg) }

@[expose] noncomputable def projTRState (cfg : ProjCfg) (st : TRState) : TRState :=
  { toDRState := projDRState cfg st.toDRState
    spqr := projTerm cfg st.spqr }

@[expose] noncomputable def projHandshakeKeys (cfg : ProjCfg) (k : HandshakeKeys) :
    HandshakeKeys :=
  { rk := projTerm cfg k.rk, ck := projTerm cfg k.ck, pqr := projTerm cfg k.pqr }

@[expose] noncomputable def projSessionInfo (cfg : ProjCfg)
    (s : DY.Libsignal.TripleRatchet.SessionInfo) : DY.Libsignal.TripleRatchet.SessionInfo :=
  { s with sid := projTerm cfg s.sid }

section
variable (cfg : ProjCfg)
theorem projTerm_lit (s : String) : projTerm cfg (lit s) = lit s := (projTerm_algHomCore cfg).lit_str s
theorem projTerm_litByte (b : UInt8) : projTerm cfg (litByte b) = litByte b :=
  (projTerm_algHomCore cfg).litByte_eq b
theorem projTerm_hmac (k m : DY.Bytes) :
    projTerm cfg (hmac k m) = hmac (projTerm cfg k) (projTerm cfg m) :=
  (projTerm_algHomCore cfg).hmac_eq k m
theorem projTerm_hkdfBlock1 (prk info : DY.Bytes) :
    projTerm cfg (hkdfBlock1 prk info) = hkdfBlock1 (projTerm cfg prk) (projTerm cfg info) :=
  (projTerm_algHomCore cfg).hkdfBlock1_eq prk info
theorem projTerm_hkdfBlock2 (prk info : DY.Bytes) :
    projTerm cfg (hkdfBlock2 prk info) = hkdfBlock2 (projTerm cfg prk) (projTerm cfg info) :=
  (projTerm_algHomCore cfg).hkdfBlock2_eq prk info
theorem projTerm_hkdfBlock3 (prk info : DY.Bytes) :
    projTerm cfg (hkdfBlock3 prk info) = hkdfBlock3 (projTerm cfg prk) (projTerm cfg info) :=
  (projTerm_algHomCore cfg).hkdfBlock3_eq prk info
theorem projTerm_pqxdhIkm (dh1 dh2 dh3 : DY.Bytes) (dh4 : Option DY.Bytes) (ss : DY.Bytes) :
    projTerm cfg (pqxdhIkm dh1 dh2 dh3 dh4 ss) =
      pqxdhIkm (projTerm cfg dh1) (projTerm cfg dh2) (projTerm cfg dh3)
        (dh4.map (projTerm cfg)) (projTerm cfg ss) :=
  (projTerm_algHomCore cfg).pqxdhIkm_eq dh1 dh2 dh3 dh4 ss
theorem projTerm_pqxdhKdf (ikm : DY.Bytes) :
    projHandshakeKeys cfg (pqxdhKdf ikm) = pqxdhKdf (projTerm cfg ikm) :=
  (projTerm_algHomCore cfg).pqxdhKdf_eq ikm
theorem projTerm_kdfRk (rk dhOut : DY.Bytes) :
    (projTerm cfg (kdfRk rk dhOut).1, projTerm cfg (kdfRk rk dhOut).2) =
      kdfRk (projTerm cfg rk) (projTerm cfg dhOut) :=
  (projTerm_algHomCore cfg).kdfRk_eq rk dhOut
theorem projTerm_createChain {rk theirPk ourSk : DY.Bytes} (hsk : ourSk ≠ randTerm cfg.baseA 32) :
    (projTerm cfg (createChain rk theirPk ourSk).1, projTerm cfg (createChain rk theirPk ourSk).2) =
      createChain (projTerm cfg rk) (projTerm cfg theirPk) (projTerm cfg ourSk) := by
  simp only [createChain, projTerm_kdfRk, projTerm_agree cfg hsk]
theorem projTerm_kdfCk (ck : DY.Bytes) :
    (projTerm cfg (kdfCk ck).1, projTerm cfg (kdfCk ck).2) = kdfCk (projTerm cfg ck) :=
  (projTerm_algHomCore cfg).kdfCk_eq ck
theorem projTerm_chainKeyAt (ck : DY.Bytes) (n : Nat) :
    projTerm cfg (chainKeyAt ck n) = chainKeyAt (projTerm cfg ck) n :=
  (projTerm_algHomCore cfg).chainKeyAt_eq ck n
theorem projTerm_trMsgKeys (pqSalt seed : DY.Bytes) :
    ({ cipherKey := projTerm cfg (trMsgKeys pqSalt seed).cipherKey
       macKey := projTerm cfg (trMsgKeys pqSalt seed).macKey
       iv := projTerm cfg (trMsgKeys pqSalt seed).iv } : MessageKeys) =
      trMsgKeys (projTerm cfg pqSalt) (projTerm cfg seed) :=
  (projTerm_algHomCore cfg).trMsgKeys_eq pqSalt seed
theorem projTerm_trHonestWireMsg (rk : DY.Bytes) (c pc : UInt32) (ct pq : DY.Bytes) :
    projTerm cfg (trHonestWireMsg rk c pc ct pq) =
      trHonestWireMsg (projTerm cfg rk) c pc (projTerm cfg ct) (projTerm cfg pq) :=
  projTerm_trWire cfg _
theorem projTerm_consumeMessageKey (c : RecvChain) (counter : UInt32) :
    (consumeMessageKey c counter).map (fun r => (projTerm cfg r.1, projRecvChain cfg r.2)) =
      consumeMessageKey (projRecvChain cfg c) counter :=
  (projTerm_algHomCore cfg).consumeMessageKey_eq c counter
end

theorem projTerm_recvHalfStep (cfg : ProjCfg) {st : DRState} {theirPk : DY.Bytes}
    (hdhs : st.dhs ≠ randTerm cfg.baseA 32) :
    (recvHalfStep st theirPk).map (fun r => (projTerm cfg r.1, projRecvChain cfg r.2)) =
      recvHalfStep (projDRState cfg st) (projTerm cfg theirPk) := by
  unfold recvHalfStep
  simp only [projDRState, projTerm_x25519LowOrder]
  split
  · rfl
  · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, projRecvChain]
    have hcc := projTerm_createChain cfg (rk := st.rk) (theirPk := theirPk) hdhs
    exact ⟨congrArg Prod.fst hcc, by congr 1; exact congrArg Prod.snd hcc⟩

theorem projTerm_skippedSeeds (cfg : ProjCfg) (c : RecvChain) (counter : UInt32) :
    (skippedSeeds c counter).map (projTerm cfg) =
      skippedSeeds (projRecvChain cfg c) counter := by
  unfold skippedSeeds
  simp only [List.map_map, projRecvChain]
  apply List.map_congr_left
  intro j _
  dsimp only [Function.comp]
  have hck := projTerm_kdfCk cfg (chainKeyAt c.chainKey j)
  rw [projTerm_chainKeyAt] at hck
  exact congrArg Prod.snd hck

theorem projTerm_findRecvChain (cfg : ProjCfg) (hM : 1 ≤ cfg.M)
    {recv : List RecvChain} {theirPk : DY.Bytes}
    (hrecv : ∀ c ∈ recv, SafeTerm cfg c.ratchetKey ∧ termDepth c.ratchetKey ≤ cfg.M)
    (hpk : SafeTerm cfg theirPk ∧ termDepth theirPk ≤ cfg.M) :
    (findRecvChain recv theirPk).map (projRecvChain cfg) =
      findRecvChain (recv.map (projRecvChain cfg)) (projTerm cfg theirPk) := by
  induction recv with
  | nil => rfl
  | cons c cs ih =>
    have hc := hrecv c (by simp)
    have hcs : ∀ c' ∈ cs, SafeTerm cfg c'.ratchetKey ∧ termDepth c'.ratchetKey ≤ cfg.M :=
      fun c' hc' => hrecv c' (by simp [hc'])
    simp only [findRecvChain, List.map_cons, List.find?_cons, projRecvChain]
    by_cases heq : c.ratchetKey = theirPk
    · simp [heq, projRecvChain]
    · have hne : projTerm cfg c.ratchetKey ≠ projTerm cfg theirPk :=
        fun h => heq (projTerm_inj cfg hM hc.1 hc.2 hpk.1 hpk.2 h)
      simp only [beq_eq_false_iff_ne.mpr heq, beq_eq_false_iff_ne.mpr hne]
      exact ih hcs

theorem projTerm_setRecvChain (cfg : ProjCfg) (hM : 1 ≤ cfg.M)
    {recv : List RecvChain} {c : RecvChain}
    (hrecv : ∀ c' ∈ recv, SafeTerm cfg c'.ratchetKey ∧ termDepth c'.ratchetKey ≤ cfg.M)
    (hc : SafeTerm cfg c.ratchetKey ∧ termDepth c.ratchetKey ≤ cfg.M) :
    (setRecvChain recv c).map (projRecvChain cfg) =
      setRecvChain (recv.map (projRecvChain cfg)) (projRecvChain cfg c) := by
  induction recv with
  | nil => rfl
  | cons c' cs ih =>
    have hc' := hrecv c' (by simp)
    have hcs : ∀ x ∈ cs, SafeTerm cfg x.ratchetKey ∧ termDepth x.ratchetKey ≤ cfg.M :=
      fun x hx => hrecv x (by simp [hx])
    simp only [setRecvChain, List.map_cons, projRecvChain]
    by_cases heq : c'.ratchetKey = c.ratchetKey
    · simp only [beq_iff_eq.mpr heq, beq_iff_eq.mpr (congrArg (projTerm cfg) heq), ↓reduceIte]
      congr 1; exact ih hcs
    · have hne : projTerm cfg c'.ratchetKey ≠ projTerm cfg c.ratchetKey :=
        fun h => heq (projTerm_inj cfg hM hc'.1 hc'.2 hc.1 hc.2 h)
      simp only [beq_eq_false_iff_ne.mpr heq, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
      congr 1; exact ih hcs

theorem projTerm_pushRecvChain (cfg : ProjCfg) (recv : List RecvChain) (c : RecvChain) :
    (pushRecvChain recv c).map (projRecvChain cfg) =
      pushRecvChain (recv.map (projRecvChain cfg)) (projRecvChain cfg c) := by
  simp [pushRecvChain, List.map_drop, List.map_append]

theorem projTerm_initAliceState (cfg : ProjCfg) (peer : DY.Participant)
    {myIk peerIk dhsA theirSpk rk ck pqr : DY.Bytes}
    (hdhsA : dhsA ≠ randTerm cfg.baseA 32) :
    projTRState cfg (initAliceState peer myIk peerIk dhsA theirSpk rk ck pqr) =
      initAliceState peer (projTerm cfg myIk) (projTerm cfg peerIk) (projTerm cfg dhsA)
        (projTerm cfg theirSpk) (projTerm cfg rk) (projTerm cfg ck) (projTerm cfg pqr) := by
  unfold projTRState projDRState initAliceState
  have hcc := projTerm_createChain cfg (rk := rk) (theirPk := theirSpk) hdhsA
  dsimp only
  congr 1
  · congr 1
    · exact congrArg Prod.fst hcc
    · exact congrArg Prod.snd hcc
    · rw [projTerm_concat, projTerm_dhPk]; simp only [hdhsA, ↓reduceIte]
  · unfold DY.Spqr.spqrInit spqrA2B DY.Spqr.encodeSpqrDirectionParams
    rw [projTerm_spqrInit, projTerm_literalToBytes]

theorem projTerm_initBobState (cfg : ProjCfg) (peer : DY.Participant)
    (myIk peerIk spkSk ratchetKey rk ck pqr : DY.Bytes) :
    projTRState cfg (initBobState peer myIk peerIk spkSk ratchetKey rk ck pqr) =
      initBobState peer (projTerm cfg myIk) (projTerm cfg peerIk) (projTerm cfg spkSk)
        (projTerm cfg ratchetKey) (projTerm cfg rk) (projTerm cfg ck) (projTerm cfg pqr) := by
  unfold projTRState projDRState initBobState
  dsimp only
  congr 1
  · congr 1
    rw [projTerm_concat, projTerm_normalizeX25519Key]
  · unfold DY.Spqr.spqrInit spqrB2A DY.Spqr.encodeSpqrDirectionParams
    rw [projTerm_spqrInit, projTerm_literalToBytes]

/-! ### `SafeTerm` and `FillAllowed` Preservation on Protocol Key Schedule -/

theorem safeTerm_algPredCore (cfg : ProjCfg) : AlgPredCore (SafeTerm cfg) where
  lit := safeTerm_literalToBytes cfg
  concat hl hr := (safeTerm_concat cfg _ _).mpr ⟨hl, hr⟩
  kdf ha hb := (safeTerm_kdf cfg _ _).mpr ⟨ha, hb⟩
  trunc ha := (safeTerm_trunc cfg _).mpr ha

local macro "def_alg_ops " P:term "| " core:term "| " ag:term "| "
    nLit:ident nLB:ident nHm:ident nB1:ident nB2:ident nB3:ident nRk:ident nCC:ident
    nCk:ident nCA:ident nMK:ident nMac:ident nIkm:ident nKdf:ident : command => `(
  theorem $nLit (s : String) : $P (lit s) := ($core).lit_str s
  theorem $nLB (b : UInt8) : $P (litByte b) := ($core).litByte_ok b
  theorem $nHm {k m : DY.Bytes} (hk : $P k) (hm : $P m) : $P (hmac k m) := ($core).hmac_ok hk hm
  theorem $nB1 {prk info : DY.Bytes} (hp : $P prk) (hi : $P info) : $P (hkdfBlock1 prk info) :=
    ($core).hkdfBlock1_ok hp hi
  theorem $nB2 {prk info : DY.Bytes} (hp : $P prk) (hi : $P info) : $P (hkdfBlock2 prk info) :=
    ($core).hkdfBlock2_ok hp hi
  theorem $nB3 {prk info : DY.Bytes} (hp : $P prk) (hi : $P info) : $P (hkdfBlock3 prk info) :=
    ($core).hkdfBlock3_ok hp hi
  theorem $nRk {rk dhOut : DY.Bytes} (hrk : $P rk) (hdh : $P dhOut) :
      $P (kdfRk rk dhOut).1 ∧ $P (kdfRk rk dhOut).2 := ($core).kdfRk_ok hrk hdh
  theorem $nCC {rk theirPk ourSk : DY.Bytes} (hrk : $P rk) (hpk : $P theirPk) (hsk : $P ourSk) :
      $P (createChain rk theirPk ourSk).1 ∧ $P (createChain rk theirPk ourSk).2 :=
    ($core).kdfRk_ok hrk ($ag hpk hsk)
  theorem $nCk {ck : DY.Bytes} (hck : $P ck) : $P (kdfCk ck).1 ∧ $P (kdfCk ck).2 :=
    ($core).kdfCk_ok hck
  theorem $nCA {ck : DY.Bytes} (hck : $P ck) (n : Nat) : $P (chainKeyAt ck n) :=
    ($core).chainKeyAt_ok hck n
  theorem $nMK {pqSalt seed : DY.Bytes} (hp : $P pqSalt) (hs : $P seed) :
      $P (trMsgKeys pqSalt seed).cipherKey ∧ $P (trMsgKeys pqSalt seed).macKey ∧
      $P (trMsgKeys pqSalt seed).iv := ($core).trMsgKeys_ok hp hs
  theorem $nMac {mk sIk rIk w : DY.Bytes} (h1 : $P mk) (h2 : $P sIk) (h3 : $P rIk) (h4 : $P w) :
      $P (computeMac mk sIk rIk w) := ($core).computeMac_ok h1 h2 h3 h4
  theorem $nIkm {dh1 dh2 dh3 ss : DY.Bytes} {dh4 : Option DY.Bytes}
      (h1 : $P dh1) (h2 : $P dh2) (h3 : $P dh3) (h4 : ∀ d, dh4 = some d → $P d) (hss : $P ss) :
      $P (pqxdhIkm dh1 dh2 dh3 dh4 ss) := ($core).pqxdhIkm_ok h1 h2 h3 h4 hss
  theorem $nKdf {ikm : DY.Bytes} (hikm : $P ikm) :
      $P (pqxdhKdf ikm).rk ∧ $P (pqxdhKdf ikm).ck ∧ $P (pqxdhKdf ikm).pqr :=
    ($core).pqxdhKdf_ok hikm)

section
variable (cfg : ProjCfg)
def_alg_ops (SafeTerm cfg) | (safeTerm_algPredCore cfg) | (safeTerm_agree cfg) |
  safeTerm_lit safeTerm_litByte safeTerm_hmac safeTerm_hkdfBlock1 safeTerm_hkdfBlock2
  safeTerm_hkdfBlock3 safeTerm_kdfRk safeTerm_createChain safeTerm_kdfCk safeTerm_chainKeyAt
  safeTerm_trMsgKeys safeTerm_computeMac safeTerm_pqxdhIkm safeTerm_pqxdhKdf
end

theorem fillAllowed_mono (cfg : ProjCfg) {af₁ af₂ : DY.Bytes → Prop}
    (himp : ∀ u, af₁ u → af₂ u) (t : DY.Bytes) :
    FillAllowed cfg af₁ t → FillAllowed cfg af₂ t := by
  refine composedBytes_ind (P := fun t => FillAllowed cfg af₁ t → FillAllowed cfg af₂ t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  all_goals
    intro x
    first | intro h1 h2 h3 h | intro h1 h2 h | intro h1 h | intro h
    try simp only [pack_concat, pack_dhPk, pack_kdf, pack_sym, pack_trunc, pack_kemPk, pack_vk] at h ⊢
    simp only [fillAllowed_rand, fillAllowed_lit, fillAllowed_concat, fillAllowed_dhPk,
      fillAllowed_dh_pack, fillAllowed_kdf, fillAllowed_sym, fillAllowed_trunc, fillAllowed_var,
      fillAllowed_kemPk, fillAllowed_kemEncap, fillAllowed_kemSS, fillAllowed_kemRej,
      fillAllowed_vk, fillAllowed_sign, fillAllowed_spqrInit, fillAllowed_spqrSendSt,
      fillAllowed_spqrSendKey, fillAllowed_spqrSendMsg, fillAllowed_spqrRecvSt,
      fillAllowed_spqrRecvKey, fillAllowed_spqrChainKey, fillAllowed_trWire] at h ⊢
    try first
    | exact ⟨fun hf => himp _ (h.1 hf), h1 h.2.1, h2 h.2.2.1, h3 h.2.2.2⟩
    | exact ⟨fun hf => himp _ (h.1 hf), h1 h.2.1, h2 h.2.2⟩
    | exact ⟨fun hf => himp _ (h.1 hf), h1 h.2⟩
    | exact ⟨h1 h.1, h2 h.2.1, h3 h.2.2⟩
    | exact ⟨h1 h.1, h2 h.2⟩
    | exact h1 h

theorem fillAllowed_algPredCore (cfg : ProjCfg) (af : DY.Bytes → Prop) :
    AlgPredCore (FillAllowed cfg af) where
  lit := fillAllowed_literalToBytes cfg af
  concat hl hr := (fillAllowed_concat cfg af _ _).mpr ⟨hl, hr⟩
  kdf ha hb := (fillAllowed_kdf cfg af _ _).mpr ⟨ha, hb⟩
  trunc ha := (fillAllowed_trunc cfg af _).mpr ha

theorem fillAllowed_dh (cfg : ProjCfg) (af : DY.Bytes → Prop) {a b : DY.Bytes}
    (ha : FillAllowed cfg af a) (hb : FillAllowed cfg af b) :
    FillAllowed cfg af (DY.DiffieHellman.dh a b) :=
  pred_dh_of_dhPk_dhPack (fillAllowed_dhPk cfg af _)
    (fun h1 h2 => (fillAllowed_dh_pack cfg af _).mpr ⟨h1, h2⟩) ha hb

theorem fillAllowed_normalizeX25519Key (cfg : ProjCfg) (af : DY.Bytes → Prop) {t : DY.Bytes}
    (ht : FillAllowed cfg af t) : FillAllowed cfg af (DY.X25519.normalizeX25519Key t) :=
  pred_normalizeX25519Key (fun h => (fillAllowed_var cfg af _).mp h) ht

theorem fillAllowed_x25519TorsionVariant (cfg : ProjCfg) (af : DY.Bytes → Prop) {t : DY.Bytes}
    (v : Fin 4) (tor : Fin 8) (ht : FillAllowed cfg af t) :
    FillAllowed cfg af (DY.X25519.x25519TorsionVariant t v tor) :=
  pred_x25519TorsionVariant (fun h => (fillAllowed_var cfg af _).mp h)
    (fun h => (fillAllowed_var cfg af _).mpr h) v tor ht

theorem fillAllowed_agree (cfg : ProjCfg) (af : DY.Bytes → Prop) {a b : DY.Bytes}
    (ha : FillAllowed cfg af a) (hb : FillAllowed cfg af b) :
    FillAllowed cfg af (DY.X25519.agree a b) :=
  fillAllowed_dh cfg af (fillAllowed_normalizeX25519Key cfg af ha) hb

theorem fillAllowed_spqrSend (cfg : ProjCfg) (af : DY.Bytes → Prop) {st coins : DY.Bytes}
    (hst : FillAllowed cfg af st) (hcoins : FillAllowed cfg af coins) :
    FillAllowed cfg af (DY.Spqr.spqrSend st coins).1 ∧
    FillAllowed cfg af (DY.Spqr.spqrSend st coins).2.1 ∧
    FillAllowed cfg af (DY.Spqr.spqrSend st coins).2.2 :=
  pred_spqrSend (fillAllowed_literalToBytes cfg af)
    (fun h => (fillAllowed_spqrInit cfg af _).mp h)
    (fun h1 h2 => (fillAllowed_spqrSendSt cfg af _).mpr ⟨h1, h2⟩)
    (fun h1 h2 => (fillAllowed_spqrSendKey cfg af _).mpr ⟨h1, h2⟩)
    (fun h1 h2 => (fillAllowed_spqrSendMsg cfg af _).mpr ⟨h1, h2⟩)
    (fun h1 h2 h3 => (fillAllowed_spqrChainKey cfg af _).mpr ⟨h1, h2, h3⟩) hst hcoins

theorem fillAllowed_spqrRecv (cfg : ProjCfg) (af : DY.Bytes → Prop) {st msg : DY.Bytes}
    {idx : UInt32} {r : DY.Bytes × DY.Bytes}
    (hst : FillAllowed cfg af st) (hmsg : FillAllowed cfg af msg)
    (h : DY.Spqr.spqrRecv st msg idx = some r) :
    FillAllowed cfg af r.1 ∧ FillAllowed cfg af r.2 :=
  pred_spqrRecv (fillAllowed_literalToBytes cfg af)
    (fun h => (fillAllowed_spqrInit cfg af _).mp h)
    (fun h1 h2 => (fillAllowed_spqrRecvSt cfg af _).mpr ⟨h1, h2⟩)
    (fun h1 h2 => (fillAllowed_spqrRecvKey cfg af _).mpr ⟨h1, h2⟩)
    (fun h1 h2 h3 => (fillAllowed_spqrChainKey cfg af _).mpr ⟨h1, h2, h3⟩) hst hmsg h

section
variable (cfg : ProjCfg) (af : DY.Bytes → Prop)
def_alg_ops (FillAllowed cfg af) | (fillAllowed_algPredCore cfg af) | (fillAllowed_agree cfg af) |
  fillAllowed_lit fillAllowed_litByte fillAllowed_hmac fillAllowed_hkdfBlock1 fillAllowed_hkdfBlock2
  fillAllowed_hkdfBlock3 fillAllowed_kdfRk fillAllowed_createChain fillAllowed_kdfCk
  fillAllowed_chainKeyAt fillAllowed_trMsgKeys fillAllowed_computeMac fillAllowed_pqxdhIkm
  fillAllowed_pqxdhKdf
end

/-! ## 3. Modular 29-Rule Induction over `DY.Bytes.AttackerKnows` -/

theorem kemDecap_eq_some_iff {sk ct out : DY.Bytes} :
    (DY.PQKem.kemDecap sk ct : Option DY.Bytes) = some out ↔
      ∃ e, ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).1 ∧
        out = (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).2 := by
  constructor
  · intro h
    simp only [DY.PQKem.kemDecap] at h
    cases hc : ct.view? DY.PQKem.Encap.SubF with
    | none => rw [hc] at h; cases h
    | some x =>
      rcases x with ⟨pk', e'⟩
      rw [hc] at h; dsimp only at h
      cases hp : pk'.view? DY.PQKem.Pk.SubF with
      | none => rw [hp] at h; cases h
      | some p =>
        rcases p with ⟨sk'⟩
        rw [hp] at h; dsimp only at h
        split at h
        · rename_i heq
          injection h with hout
          have hct := DY.Bytes.pack_view? DY.PQKem.Encap.SubF ct
          rw [hc] at hct; dsimp only at hct
          have hpk := DY.Bytes.pack_view? DY.PQKem.Pk.SubF pk'
          rw [hp] at hpk; dsimp only at hpk; rw [← heq] at hpk
          refine ⟨e', ?_, ?_⟩
          · rw [← hct, ← hpk]; rfl
          · rw [← hout, ← hpk]; rfl
        · cases h
  · rintro ⟨e, rfl, rfl⟩
    simp [DY.PQKem.kemDecap, DY.PQKem.kemEncap, DY.PQKem.kemPk, DY.BytesView.view_pack]

/-- Modular 29-rule least-fixpoint induction principle for `DY.Bytes.AttackerKnows` on the
12-theory composed term algebra. -/
theorem composed_attackerKnows_ind {tr : ExecTrace} {P : DY.Bytes → Prop}
    (hBase : ∀ b, tr.BaseAttackerKnows b → P b)
    (hLit : ∀ bs, P (DY.Literal.literalToBytes bs))
    (hConcat : ∀ l r, P l → P r → P (DY.Concat.concat l r))
    (hSplitL : ∀ l r, P (DY.Concat.concat l r) → P l)
    (hSplitR : ∀ l r, P (DY.Concat.concat l r) → P r)
    (hDhPk : ∀ sk, P sk → P (DY.DiffieHellman.dhPk sk))
    (hDh : ∀ pk sk, P pk → P sk → P (DY.DiffieHellman.dh pk sk))
    (hKdf : ∀ salt ikm, P salt → P ikm → P (DY.KdfExtract.kdfExtract salt ikm))
    (hSymEnc : ∀ k iv m, P k → P iv → P m → P (DY.SymEnc.symEnc k iv m))
    (hSymDec : ∀ k iv m, P k → P iv → P (DY.SymEnc.symEnc k iv m) → P m)
    (hTrunc : ∀ m, P m → P (DY.Trunc.trunc8 m))
    (hVar : ∀ k v t, P k → P (DY.X25519.x25519TorsionVariant k v t))
    (hNorm : ∀ x : DY.X25519.Variant.SubF DY.Bytes, P x.pack → P x.key)
    (hKemPk : ∀ sk, P sk → P (DY.PQKem.kemPk sk))
    (hKemEnc : ∀ pk e, P pk → P e → P (DY.PQKem.kemEncap pk e).1)
    (hKemSS : ∀ pk e, P pk → P e → P (DY.PQKem.kemEncap pk e).2)
    (hKemDec : ∀ sk e, P sk → P (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).1 →
      P (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).2)
    (hKemRej : ∀ sk ct, P sk → P ct → P (DY.PQKem.kemRejKey sk ct))
    (hVk : ∀ sk, P sk → P (DY.Signature.vk sk))
    (hSign : ∀ sk nonce msg, P sk → P nonce → P msg → P (DY.Signature.sign sk nonce msg))
    (hSpqrInit : ∀ a p, P a → P p → P (DY.Spqr.spqrInit a p))
    (hSpqrCK : ∀ a p i, P a → P p → P i → P (DY.Spqr.spqrChainKey a p i))
    (hSpqrSS : ∀ st c, P st → P c → P (DY.Spqr.spqrSend st c).1)
    (hSpqrSK : ∀ st c, P st → P c → P (DY.Spqr.spqrSend st c).2.1)
    (hSpqrSM : ∀ st c, P st → P c → P (DY.Spqr.spqrSend st c).2.2)
    (hSpqrRS : ∀ st m i r, DY.Spqr.spqrRecv st m i = some r → P st → P m → P r.1)
    (hSpqrRK : ∀ st m i r, DY.Spqr.spqrRecv st m i = some r → P st → P m → P r.2)
    (hSpqrArgInit : ∀ x : DY.Spqr.InitState.SubF DY.Bytes, P x.pack → P x.authKey ∧ P x.params)
    (hSpqrArgSS : ∀ x : DY.Spqr.SendState.SubF DY.Bytes, P x.pack → P x.st ∧ P x.coins)
    (hSpqrArgRS : ∀ x : DY.Spqr.RecvState.SubF DY.Bytes, P x.pack → P x.st ∧ P x.msg)
    (hTrWire : ∀ x : DY.TrWire.TrWireMsg.SubF DY.Bytes,
      P x.senderRatchetKey → P x.ciphertext → P x.pqRatchet → P x.pack)
    (hTrWireArg : ∀ x : DY.TrWire.TrWireMsg.SubF DY.Bytes,
      P x.pack → P x.senderRatchetKey ∧ P x.ciphertext ∧ P x.pqRatchet)
    {b : DY.Bytes} (hk : b.AttackerKnows tr) : P b := by
  refine DY.Bytes.AttackerKnows.is_least_fixpoint P b tr ?_ (fun x hx => ?_) hk
  · apply DY.SubAttackerKnowledge.combine.implies
    rintro ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, hlt⟩
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.Random.attackerKnowledge]
      intro x hx; rw [DY.Random.attKnowsRand_pred] at hx; exact hx.elim
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.Literal.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | n, hlt'⟩
      · intro x hx; dsimp [DY.Literal.attackerKnowledge.internal] at hx
        rw [DY.Literal.literalToBytes.attackerKnowledge_pred] at hx
        rcases hx with ⟨bs, rfl⟩; exact hLit bs
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.Concat.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | _ | _ | n, hlt'⟩
      · intro x hx; dsimp [DY.Concat.attackerKnowledge.internal] at hx
        rw [DY.Concat.concat.attackerKnowledge_pred] at hx
        rcases hx with ⟨l, r, rfl, hl, hr⟩; exact hConcat l r hl hr
      · intro x hx; dsimp [DY.Concat.attackerKnowledge.internal] at hx
        rw [DY.Concat.splitLeft.attackerKnowledge_pred] at hx
        rcases hx with ⟨inp, r, i, hsp, hinp⟩
        exact hSplitL x r (DY.Concat.concat_split inp i x r hsp.symm ▸ hinp)
      · intro x hx; dsimp [DY.Concat.attackerKnowledge.internal] at hx
        rw [DY.Concat.splitRight.attackerKnowledge_pred] at hx
        rcases hx with ⟨inp, l, i, hsp, hinp⟩
        exact hSplitR l x (DY.Concat.concat_split inp i l x hsp.symm ▸ hinp)
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.DiffieHellman.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | _ | n, hlt'⟩
      · intro x hx; dsimp [DY.DiffieHellman.attackerKnowledge.internal] at hx
        rw [DY.DiffieHellman.dhPk.attackerKnowledge_pred] at hx
        rcases hx with ⟨sk, rfl, hsk⟩; exact hDhPk sk hsk
      · intro x hx; dsimp [DY.DiffieHellman.attackerKnowledge.internal] at hx
        rw [DY.DiffieHellman.dh.attackerKnowledge_pred] at hx
        rcases hx with ⟨pk, sk, rfl, hpk, hsk⟩; exact hDh pk sk hpk hsk
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.KdfExtract.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | n, hlt'⟩
      · intro x hx; dsimp [DY.KdfExtract.attackerKnowledge.internal] at hx
        rw [DY.KdfExtract.kdfExtract.attackerKnowledge_pred] at hx
        rcases hx with ⟨s, i, rfl, hs, hi⟩; exact hKdf s i hs hi
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.SymEnc.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | _ | n, hlt'⟩
      · rintro x ⟨k, iv, m, rfl, hk, hiv, hm⟩; exact hSymEnc k iv m hk hiv hm
      · rintro x ⟨k, iv, ct, hdec, hk, hiv, hct⟩
        have hct_eq := DY.SymEnc.symDec_eq_some k iv ct x hdec.symm
        exact hSymDec k iv x hk hiv (hct_eq ▸ hct)
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.Trunc.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | n, hlt'⟩
      · rintro x ⟨m, rfl, hm⟩; exact hTrunc m hm
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.X25519.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | _ | n, hlt'⟩
      · rintro x ⟨k, v, t, rfl, hk⟩; exact hVar k v t hk
      · rintro x ⟨y, hp, rfl⟩; exact hNorm y hp
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.PQKem.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | _ | _ | _ | _ | n, hlt'⟩
      · rintro x ⟨sk, rfl, hsk⟩; exact hKemPk sk hsk
      · rintro x ⟨pk, e, rhs, heq, hpk, he⟩
        have h1 : x = (DY.PQKem.kemEncap pk e).1 := congrArg Prod.fst heq
        rw [h1]; exact hKemEnc pk e hpk he
      · rintro x ⟨pk, e, lhs, heq, hpk, he⟩
        have h2 : x = (DY.PQKem.kemEncap pk e).2 := congrArg Prod.snd heq
        rw [h2]; exact hKemSS pk e hpk he
      · rintro x ⟨sk, ct, hdec, hsk, hct⟩
        obtain ⟨e, rfl, rfl⟩ := kemDecap_eq_some_iff.mp hdec.symm
        exact hKemDec sk e hsk hct
      · rintro x ⟨sk, ct, rfl, hsk, hct⟩; exact hKemRej sk ct hsk hct
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.Signature.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | _ | n, hlt'⟩
      · intro x hx; dsimp [DY.Signature.attackerKnowledge.internal] at hx
        rw [DY.Signature.vk.attackerKnowledge_pred] at hx
        rcases hx with ⟨sk, rfl, hsk⟩; exact hVk sk hsk
      · intro x hx; dsimp [DY.Signature.attackerKnowledge.internal] at hx
        rw [DY.Signature.sign.attackerKnowledge_pred] at hx
        rcases hx with ⟨sk, nonce, msg, rfl, hsk, hn, hm⟩; exact hSign sk nonce msg hsk hn hm
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.Spqr.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | _ | _ | _ | _ | _ | _ | _ | n, hlt'⟩
      · rintro x ⟨a, p, rfl, ha, hp⟩; exact hSpqrInit a p ha hp
      · rintro x ⟨a, p, i, rfl, ha, hp, hi⟩; exact hSpqrCK a p i ha hp hi
      · rintro x ⟨st, c, rfl, hst, hc⟩; exact hSpqrSS st c hst hc
      · rintro x ⟨st, c, rfl, hst, hc⟩; exact hSpqrSK st c hst hc
      · rintro x ⟨st, c, rfl, hst, hc⟩; exact hSpqrSM st c hst hc
      · rintro x ⟨st, m, i, r, hrecv, rfl, hst, hm⟩; exact hSpqrRS st m i r hrecv hst hm
      · rintro x ⟨st, m, i, r, hrecv, rfl, hst, hm⟩; exact hSpqrRK st m i r hrecv hst hm
      · rintro x (⟨y, hp, rfl | rfl⟩ | ⟨y, hp, rfl | rfl⟩ | ⟨y, hp, rfl | rfl⟩)
        · exact (hSpqrArgInit y hp).1
        · exact (hSpqrArgInit y hp).2
        · exact (hSpqrArgSS y hp).1
        · exact (hSpqrArgSS y hp).2
        · exact (hSpqrArgRS y hp).1
        · exact (hSpqrArgRS y hp).2
      · omega
    · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DY.TrWire.attackerKnowledge]
      apply DY.SubAttackerKnowledge.combine'.implies
      rintro ⟨_ | _ | n, hlt'⟩
      · rintro x ⟨y, rfl, h1, h2, h3⟩; exact hTrWire y h1 h2 h3
      · rintro x ⟨y, hp, hmem⟩
        obtain ⟨h1, h2, h3⟩ := hTrWireArg y hp
        rcases hmem with rfl | rfl | rfl <;> assumption
      · omega
    · omega
  · simp only [DY.Bytes.AttackerKnows.baseKnowledge_eq_1, DY.SubAttackerKnowledge.fromPred] at hx
    exact hBase x hx

/-! ## 4. Forward Attacker-Knowledge Preservation (`projTerm_attackerKnows_inv`) -/

/-- Shared unwrap-traversing predicate specification: descends only through Dolev-Yao unwrap
destructors (`Concat`, `SymEnc.msg`, `Variant`, `Spqr.{InitState, SendState, RecvState}`,
`TrWireMsg`) and returns `True` on all opaque constructors unless overridden at `Random`/`Encap`. -/
private def unwrapPredSpec
    (onRand : DY.Random.Random DY.Bytes → Prop := fun _ => True)
    (onKemEncap : DY.PQKem.Encap.SubF DY.Bytes → Prop := fun _ => True) :
    ComposedPredSpec where
  onRand x _ := onRand x
  onDhPk _ _ := True
  onDh _ _ := True
  onKdf _ _ := True
  onSym x rec := rec x.msg
  onTrunc _ _ := True
  onKemPk _ _ := True
  onKemEncap x _ := onKemEncap x
  onKemSS _ _ := True
  onKemRej _ _ := True
  onVk _ _ := True
  onSign _ _ := True
  onSpqrSendKey _ _ := True
  onSpqrSendMsg _ _ := True
  onSpqrRecvKey _ _ := True
  onSpqrChainKey _ _ := True

local macro "def_unwrap_preds " P:term "| " sp:term "| "
    nLit:ident nCat:ident nDP:ident nDh:ident nKdf:ident nSym:ident nTr:ident nVar:ident
    nKP:ident nKS:ident nKR:ident nVk:ident nSg:ident nSI:ident nSS:ident nSK:ident nSM:ident
    nRS:ident nRK:ident nSC:ident nTW:ident : command => `(
  theorem $nLit (x : DY.Literal.Literal.SubF DY.Bytes) : $P x.pack ↔ True :=
    iff_of_eq (composedRec_lit ($sp).toComposedRecSpec x)
  theorem $nCat (l r : DY.Bytes) : $P (DY.Concat.concat l r) ↔ $P l ∧ $P r :=
    iff_of_eq (composedRec_concat ($sp).toComposedRecSpec l r)
  theorem $nDP (s : DY.Bytes) : $P (DY.DiffieHellman.dhPk s) ↔ True :=
    iff_of_eq (composedRec_dhPk ($sp).toComposedRecSpec s)
  theorem $nDh (x : DY.DiffieHellman.Dh.SubF DY.Bytes) : $P x.pack ↔ True :=
    iff_of_eq (composedRec_dh_pack ($sp).toComposedRecSpec x)
  theorem $nKdf (s i : DY.Bytes) : $P (DY.KdfExtract.kdfExtract s i) ↔ True :=
    iff_of_eq (composedRec_kdf ($sp).toComposedRecSpec s i)
  theorem $nSym (k iv m : DY.Bytes) : $P (DY.SymEnc.symEnc k iv m) ↔ $P m :=
    iff_of_eq (composedRec_sym ($sp).toComposedRecSpec k iv m)
  theorem $nTr (a : DY.Bytes) : $P (DY.Trunc.trunc8 a) ↔ True :=
    iff_of_eq (composedRec_trunc ($sp).toComposedRecSpec a)
  theorem $nVar (x : DY.X25519.Variant.SubF DY.Bytes) : $P x.pack ↔ $P x.key :=
    iff_of_eq (composedRec_var ($sp).toComposedRecSpec x)
  theorem $nKP (s : DY.Bytes) : $P (DY.PQKem.kemPk s) ↔ True :=
    iff_of_eq (composedRec_kemPk ($sp).toComposedRecSpec s)
  theorem $nKS (x : DY.PQKem.SharedSecret.SubF DY.Bytes) : $P x.pack ↔ True :=
    iff_of_eq (composedRec_kemSS ($sp).toComposedRecSpec x)
  theorem $nKR (x : DY.PQKem.RejKey.SubF DY.Bytes) : $P x.pack ↔ True :=
    iff_of_eq (composedRec_kemRej ($sp).toComposedRecSpec x)
  theorem $nVk (s : DY.Bytes) : $P (DY.Signature.vk s) ↔ True :=
    iff_of_eq (composedRec_vk ($sp).toComposedRecSpec s)
  theorem $nSg (x : DY.Signature.Sign.SubF DY.Bytes) : $P x.pack ↔ True :=
    iff_of_eq (composedRec_sign ($sp).toComposedRecSpec x)
  theorem $nSI (x : DY.Spqr.InitState.SubF DY.Bytes) : $P x.pack ↔ $P x.authKey ∧ $P x.params :=
    iff_of_eq (composedRec_spqrInit ($sp).toComposedRecSpec x)
  theorem $nSS (x : DY.Spqr.SendState.SubF DY.Bytes) : $P x.pack ↔ $P x.st ∧ $P x.coins :=
    iff_of_eq (composedRec_spqrSendSt ($sp).toComposedRecSpec x)
  theorem $nSK (x : DY.Spqr.SendKey.SubF DY.Bytes) : $P x.pack ↔ True :=
    iff_of_eq (composedRec_spqrSendKey ($sp).toComposedRecSpec x)
  theorem $nSM (x : DY.Spqr.SendMsg.SubF DY.Bytes) : $P x.pack ↔ True :=
    iff_of_eq (composedRec_spqrSendMsg ($sp).toComposedRecSpec x)
  theorem $nRS (x : DY.Spqr.RecvState.SubF DY.Bytes) : $P x.pack ↔ $P x.st ∧ $P x.msg :=
    iff_of_eq (composedRec_spqrRecvSt ($sp).toComposedRecSpec x)
  theorem $nRK (x : DY.Spqr.RecvKey.SubF DY.Bytes) : $P x.pack ↔ True :=
    iff_of_eq (composedRec_spqrRecvKey ($sp).toComposedRecSpec x)
  theorem $nSC (x : DY.Spqr.ChainKey.SubF DY.Bytes) : $P x.pack ↔ True :=
    iff_of_eq (composedRec_spqrChainKey ($sp).toComposedRecSpec x)
  theorem $nTW (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
      $P x.pack ↔ $P x.senderRatchetKey ∧ $P x.ciphertext ∧ $P x.pqRatchet :=
    iff_of_eq (composedRec_trWire ($sp).toComposedRecSpec x))

private def noIkBSpec : ComposedPredSpec :=
  unwrapPredSpec (onRand := fun x => x.pack ≠ randTerm 5 32)

/-- `randTerm 5 32` is not reachable from `t` via Dolev-Yao unwrap destructors. -/
def NoIkBInUnwrap (t : DY.Bytes) : Prop := composedPred noIkBSpec t

theorem noIkB_rand (x : DY.Random.Random DY.Bytes) : NoIkBInUnwrap x.pack ↔ x.pack ≠ randTerm 5 32 :=
  iff_of_eq (composedRec_rand noIkBSpec.toComposedRecSpec x)
theorem noIkB_kemEncap (x : DY.PQKem.Encap.SubF DY.Bytes) : NoIkBInUnwrap x.pack ↔ True :=
  iff_of_eq (composedRec_kemEncap noIkBSpec.toComposedRecSpec x)
def_unwrap_preds NoIkBInUnwrap | noIkBSpec |
  noIkB_lit noIkB_concat noIkB_dhPk noIkB_dh_pack noIkB_kdf noIkB_sym noIkB_trunc noIkB_var
  noIkB_kemPk noIkB_kemSS noIkB_kemRej noIkB_vk noIkB_sign noIkB_spqrInit noIkB_spqrSendSt
  noIkB_spqrSendKey noIkB_spqrSendMsg noIkB_spqrRecvSt noIkB_spqrRecvKey noIkB_spqrChainKey
  noIkB_trWire

theorem noIkB_ne_ikB {t : DY.Bytes} (h : NoIkBInUnwrap t) : t ≠ randTerm 5 32 := by
  intro heq; rw [heq] at h; exact (noIkB_rand ⟨5, 32⟩).mp h rfl

theorem noIkB_dh (a b : DY.Bytes) : NoIkBInUnwrap (DY.DiffieHellman.dh a b) := by
  simp only [DY.DiffieHellman.dh]
  cases a.view? DY.DiffieHellman.DhPk.SubF with
  | none => rw [noIkB_dh_pack]; trivial
  | some _ => dsimp only; split <;> (rw [noIkB_dh_pack]; trivial)

theorem noIkB_x25519TorsionVariant {t : DY.Bytes} (v : Fin 4) (tor : Fin 8) (h : NoIkBInUnwrap t) :
    NoIkBInUnwrap (DY.X25519.x25519TorsionVariant t v tor) :=
  pred_x25519TorsionVariant (fun hx => (noIkB_var _).mp hx) (fun hx => (noIkB_var _).mpr hx) v tor h

private def ekSpec (cfg : ProjCfg) (tr0 : ExecTrace) : ComposedPredSpec :=
  unwrapPredSpec (onKemEncap := fun x =>
    ∀ sk, x.pk = DY.PQKem.kemPk sk → isFillKemPk cfg sk →
      (projTerm cfg x.pk).AttackerKnows tr0 ∧ (projTerm cfg x.entropy).AttackerKnows tr0)

/-- Every unwrappable `isFillKemPk` `Encap` subterm of `t` has attacker-known projected
`(pk, entropy)` on `tr0`. -/
def EncapKnown (cfg : ProjCfg) (tr0 : ExecTrace) (t : DY.Bytes) : Prop :=
  composedPred (ekSpec cfg tr0) t

theorem encapKnown_rand (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.Random.Random DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔ True :=
  iff_of_eq (composedRec_rand (ekSpec cfg tr0).toComposedRecSpec x)
theorem encapKnown_kemEncap (cfg : ProjCfg) (tr0 : ExecTrace) (x : DY.PQKem.Encap.SubF DY.Bytes) :
    EncapKnown cfg tr0 x.pack ↔
      ∀ sk, x.pk = DY.PQKem.kemPk sk → isFillKemPk cfg sk →
        (projTerm cfg x.pk).AttackerKnows tr0 ∧ (projTerm cfg x.entropy).AttackerKnows tr0 :=
  iff_of_eq (composedRec_kemEncap (ekSpec cfg tr0).toComposedRecSpec x)
section
variable (cfg : ProjCfg) (tr0 : ExecTrace)
def_unwrap_preds (EncapKnown cfg tr0) | (ekSpec cfg tr0) |
  encapKnown_lit encapKnown_concat encapKnown_dhPk encapKnown_dh_pack encapKnown_kdf encapKnown_sym
  encapKnown_trunc encapKnown_var encapKnown_kemPk encapKnown_kemSS encapKnown_kemRej encapKnown_vk
  encapKnown_sign encapKnown_spqrInit encapKnown_spqrSendSt encapKnown_spqrSendKey
  encapKnown_spqrSendMsg encapKnown_spqrRecvSt encapKnown_spqrRecvKey encapKnown_spqrChainKey
  encapKnown_trWire
end

theorem encapKnown_mono (cfg : ProjCfg) {tr0 tr0' : ExecTrace} (hle : tr0 ≤ tr0') (t : DY.Bytes) :
    EncapKnown cfg tr0 t → EncapKnown cfg tr0' t := by
  refine composedBytes_ind (P := fun t => EncapKnown cfg tr0 t → EncapKnown cfg tr0' t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  all_goals
    intro x
    first | intro h1 h2 h3 h | intro h1 h2 h | intro h1 h | intro h
    try simp only [pack_concat, pack_dhPk, pack_kdf, pack_sym, pack_trunc, pack_kemPk, pack_vk] at h ⊢
    simp only [encapKnown_rand, encapKnown_lit, encapKnown_concat, encapKnown_dhPk,
      encapKnown_dh_pack, encapKnown_kdf, encapKnown_sym, encapKnown_trunc, encapKnown_var,
      encapKnown_kemPk, encapKnown_kemEncap, encapKnown_kemSS, encapKnown_kemRej, encapKnown_vk,
      encapKnown_sign, encapKnown_spqrInit, encapKnown_spqrSendSt, encapKnown_spqrSendKey,
      encapKnown_spqrSendMsg, encapKnown_spqrRecvSt, encapKnown_spqrRecvKey,
      encapKnown_spqrChainKey, encapKnown_trWire] at h ⊢
    try first
    | exact ⟨h1 h.1, h2 h.2.1, h3 h.2.2⟩
    | exact ⟨h1 h.1, h2 h.2⟩
    | exact h3 h
    | exact h1 h
    | (intro sk hpk hf; have ⟨hk1, hk2⟩ := h sk hpk hf
       exact ⟨DY.Bytes.AttackerKnows_le _ tr0 tr0' hle hk1,
              DY.Bytes.AttackerKnows_le _ tr0 tr0' hle hk2⟩)

theorem encapKnown_dh (cfg : ProjCfg) (tr0 : ExecTrace) (a b : DY.Bytes) :
    EncapKnown cfg tr0 (DY.DiffieHellman.dh a b) := by
  simp only [DY.DiffieHellman.dh]
  cases a.view? DY.DiffieHellman.DhPk.SubF with
  | none => rw [encapKnown_dh_pack]; trivial
  | some _ => dsimp only; split <;> (rw [encapKnown_dh_pack]; trivial)

theorem encapKnown_x25519TorsionVariant (cfg : ProjCfg) (tr0 : ExecTrace) {t : DY.Bytes}
    (v : Fin 4) (tor : Fin 8) (h : EncapKnown cfg tr0 t) :
    EncapKnown cfg tr0 (DY.X25519.x25519TorsionVariant t v tor) :=
  pred_x25519TorsionVariant (fun hx => (encapKnown_var cfg tr0 _).mp hx)
    (fun hx => (encapKnown_var cfg tr0 _).mpr hx) v tor h

/-- Combined inductive invariant proved for every attacker-known term on `trN`. -/
@[expose] def ProjKnowsInv (cfg : ProjCfg) (trN tr0 : ExecTrace) (b : DY.Bytes) : Prop :=
  SafeTerm cfg b ∧
  NoIkBInUnwrap b ∧
  FillAllowed cfg (·.AttackerKnows trN) b ∧
  EncapKnown cfg tr0 b ∧
  (projTerm cfg b).AttackerKnows tr0

private theorem attackerKnows_literalToBytes (bs : ByteArray) (tr : ExecTrace) :
    (DY.Literal.literalToBytes bs : DY.Bytes).AttackerKnows tr := by
  refine DY.Bytes.AttackerKnows.prove DY.Literal.literalToBytes.attackerKnowledge _ tr ?_
  rw [DY.Literal.literalToBytes.attackerKnowledge_pred]
  exact ⟨bs, rfl⟩

/-- Forward attacker-knowledge preservation: if every base-known message of `trN` satisfies
`ProjKnowsInv cfg trN tr0`, then every `b.AttackerKnows trN` does as well. -/
theorem projTerm_attackerKnows_inv (cfg : ProjCfg) {trN tr0 : ExecTrace}
    (hBase : ∀ b, trN.BaseAttackerKnows b → ProjKnowsInv cfg trN tr0 b)
    {b : DY.Bytes} (hk : b.AttackerKnows trN) :
    ProjKnowsInv cfg trN tr0 b := by
  have hInv : ∀ b, b.AttackerKnows trN → b.AttackerKnows trN ∧ ProjKnowsInv cfg trN tr0 b := by
    have hsp_both : ∀ l r, (DY.Concat.concat l r).AttackerKnows trN ∧
        ProjKnowsInv cfg trN tr0 (DY.Concat.concat l r) →
        (l.AttackerKnows trN ∧ ProjKnowsInv cfg trN tr0 l) ∧
        (r.AttackerKnows trN ∧ ProjKnowsInv cfg trN tr0 r) := by
      rintro l r ⟨hkc, h⟩
      have hsp := DY.Concat.attacker_knows_split (DY.Concat.concat l r) l.length trN hkc
      rw [DY.Concat.split_concat] at hsp
      have hsp0 := DY.Concat.attacker_knows_split
        (DY.Concat.concat (projTerm cfg l) (projTerm cfg r)) (projTerm cfg l).length tr0
        (by rw [← projTerm_concat]; exact h.2.2.2.2)
      rw [DY.Concat.split_concat] at hsp0
      exact ⟨⟨hsp.1, ((safeTerm_concat cfg l r).mp h.1).1, ((noIkB_concat l r).mp h.2.1).1,
              ((fillAllowed_concat cfg _ l r).mp h.2.2.1).1,
              ((encapKnown_concat cfg tr0 l r).mp h.2.2.2.1).1, hsp0.1⟩,
             ⟨hsp.2, ((safeTerm_concat cfg l r).mp h.1).2, ((noIkB_concat l r).mp h.2.1).2,
              ((fillAllowed_concat cfg _ l r).mp h.2.2.1).2,
              ((encapKnown_concat cfg tr0 l r).mp h.2.2.2.1).2, hsp0.2⟩⟩
    intro b hkb
    refine composed_attackerKnows_ind
      (P := fun x => x.AttackerKnows trN ∧ ProjKnowsInv cfg trN tr0 x)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hkb
    · intro x hx
      exact ⟨DY.Bytes.AttackerKnows.prove_from_base x trN hx, hBase x hx⟩
    · intro bs
      refine ⟨attackerKnows_literalToBytes bs trN, safeTerm_literalToBytes cfg bs,
        (noIkB_lit ⟨bs⟩).mpr trivial, fillAllowed_literalToBytes cfg _ bs,
        (encapKnown_lit cfg tr0 ⟨bs⟩).mpr trivial, ?_⟩
      rw [projTerm_literalToBytes]; exact attackerKnows_literalToBytes bs tr0
    · intro l r ⟨hkl, h1⟩ ⟨hkr, h2⟩
      refine ⟨DY.Concat.attacker_knows_concat l r trN hkl hkr,
        (safeTerm_concat cfg l r).mpr ⟨h1.1, h2.1⟩, (noIkB_concat l r).mpr ⟨h1.2.1, h2.2.1⟩,
        (fillAllowed_concat cfg _ l r).mpr ⟨h1.2.2.1, h2.2.2.1⟩,
        (encapKnown_concat cfg tr0 l r).mpr ⟨h1.2.2.2.1, h2.2.2.2.1⟩, ?_⟩
      rw [projTerm_concat]
      exact DY.Concat.attacker_knows_concat _ _ tr0 h1.2.2.2.2 h2.2.2.2.2
    · intro l r hc; exact (hsp_both l r hc).1
    · intro l r hc; exact (hsp_both l r hc).2
    · intro sk ⟨hksk, h⟩
      have hne : sk ≠ randTerm cfg.baseA 32 := fun heq => by
        have hs := h.1; rw [heq, safeTerm_randTerm] at hs; exact hs.2.2.2.1 rfl
      refine ⟨DY.DiffieHellman.attacker_knows_dhPk sk trN hksk,
        (safeTerm_dhPk cfg sk).mpr (Or.inr h.1), (noIkB_dhPk sk).mpr trivial,
        (fillAllowed_dhPk cfg _ sk).mpr h.2.2.1, (encapKnown_dhPk cfg tr0 sk).mpr trivial, ?_⟩
      rw [projTerm_dhPk]; simp only [hne, ↓reduceIte]
      exact DY.DiffieHellman.attacker_knows_dhPk _ tr0 h.2.2.2.2
    · intro pk sk ⟨hkpk, h1⟩ ⟨hksk, h2⟩
      have hne : sk ≠ randTerm cfg.baseA 32 := fun heq => by
        have hs := h2.1; rw [heq, safeTerm_randTerm] at hs; exact hs.2.2.2.1 rfl
      refine ⟨DY.DiffieHellman.attacker_knows_dh pk sk trN hkpk hksk,
        safeTerm_dh cfg h1.1 h2.1, noIkB_dh pk sk,
        fillAllowed_dh cfg _ h1.2.2.1 h2.2.2.1, encapKnown_dh cfg tr0 pk sk, ?_⟩
      rw [projTerm_dh cfg hne]
      exact DY.DiffieHellman.attacker_knows_dh _ _ tr0 h1.2.2.2.2 h2.2.2.2.2
    · intro s i ⟨hks, h1⟩ ⟨hki, h2⟩
      refine ⟨DY.KdfExtract.attacker_knows_kdfExtract s i trN hks hki,
        (safeTerm_kdf cfg s i).mpr ⟨h1.1, h2.1⟩, (noIkB_kdf s i).mpr trivial,
        (fillAllowed_kdf cfg _ s i).mpr ⟨h1.2.2.1, h2.2.2.1⟩,
        (encapKnown_kdf cfg tr0 s i).mpr trivial, ?_⟩
      rw [projTerm_kdf]
      exact DY.KdfExtract.attacker_knows_kdfExtract _ _ tr0 h1.2.2.2.2 h2.2.2.2.2
    · intro k iv m ⟨hkk, h1⟩ ⟨hkiv, h2⟩ ⟨hkm, h3⟩
      refine ⟨DY.SymEnc.attacker_knows_symEnc k iv m trN hkk hkiv hkm,
        (safeTerm_sym cfg k iv m).mpr ⟨h1.1, h2.1, h3.1⟩, (noIkB_sym k iv m).mpr h3.2.1,
        (fillAllowed_sym cfg _ k iv m).mpr ⟨h1.2.2.1, h2.2.2.1, h3.2.2.1⟩,
        (encapKnown_sym cfg tr0 k iv m).mpr h3.2.2.2.1, ?_⟩
      rw [projTerm_sym]
      exact DY.SymEnc.attacker_knows_symEnc _ _ _ tr0 h1.2.2.2.2 h2.2.2.2.2 h3.2.2.2.2
    · intro k iv m ⟨hkk, h1⟩ ⟨hkiv, h2⟩ ⟨hkct, h3⟩
      refine ⟨DY.SymEnc.attacker_knows_symDec k iv _ m trN hkk hkiv hkct (DY.SymEnc.symDec_symEnc _ _ _),
        ((safeTerm_sym cfg k iv m).mp h3.1).2.2, (noIkB_sym k iv m).mp h3.2.1,
        ((fillAllowed_sym cfg _ k iv m).mp h3.2.2.1).2.2,
        (encapKnown_sym cfg tr0 k iv m).mp h3.2.2.2.1, ?_⟩
      have hct0 : (DY.SymEnc.symEnc (projTerm cfg k) (projTerm cfg iv) (projTerm cfg m)).AttackerKnows tr0 := by
        rw [← projTerm_sym]; exact h3.2.2.2.2
      exact DY.SymEnc.attacker_knows_symDec _ _ _ _ tr0 h1.2.2.2.2 h2.2.2.2.2 hct0
        (DY.SymEnc.symDec_symEnc _ _ _)
    · intro m ⟨hkm, h⟩
      refine ⟨DY.Trunc.attacker_knows_trunc8 m trN hkm, (safeTerm_trunc cfg m).mpr h.1,
        (noIkB_trunc m).mpr trivial, (fillAllowed_trunc cfg _ m).mpr h.2.2.1,
        (encapKnown_trunc cfg tr0 m).mpr trivial, ?_⟩
      rw [projTerm_trunc]; exact DY.Trunc.attacker_knows_trunc8 _ tr0 h.2.2.2.2
    · intro k v t ⟨hkk, h⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.X25519.x25519Variant.attackerKnowledge _ trN
          ⟨k, v, t, rfl, hkk⟩,
        safeTerm_x25519TorsionVariant cfg v t h.1, noIkB_x25519TorsionVariant v t h.2.1,
        fillAllowed_x25519TorsionVariant cfg _ v t h.2.2.1,
        encapKnown_x25519TorsionVariant cfg tr0 v t h.2.2.2.1, ?_⟩
      rw [projTerm_x25519TorsionVariant]
      exact DY.Bytes.AttackerKnows.prove DY.X25519.x25519Variant.attackerKnowledge _ tr0
        ⟨projTerm cfg k, v, t, rfl, h.2.2.2.2⟩
    · intro x ⟨hkx, h⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.X25519.normalizeX25519Key.attackerKnowledge _ trN
          ⟨x, hkx, rfl⟩,
        (safeTerm_var cfg x).mp h.1, (noIkB_var x).mp h.2.1,
        (fillAllowed_var cfg _ x).mp h.2.2.1, (encapKnown_var cfg tr0 x).mp h.2.2.2.1, ?_⟩
      have h0 : ({ x with key := projTerm cfg x.key } : DY.X25519.Variant.SubF DY.Bytes).pack.AttackerKnows tr0 := by
        rw [← projTerm_var]; exact h.2.2.2.2
      exact DY.Bytes.AttackerKnows.prove DY.X25519.normalizeX25519Key.attackerKnowledge _ tr0 ⟨_, h0, rfl⟩
    · intro sk ⟨hksk, h⟩
      have hneA : sk ≠ randTerm (cfg.baseA + 6) 64 := fun heq => by
        have hs := h.1; rw [heq, safeTerm_randTerm] at hs; exact hs.2.2.2.2.2.1 rfl
      have hne26 : ¬ (cfg.w.withOpk = true ∧ sk = randTerm 26 64) := fun ⟨hw, heq⟩ => by
        have hs := h.1; rw [heq, safeTerm_randTerm] at hs; exact (hs.2.2.2.2.2.2.2 hw).1 rfl
      have hkn : (DY.PQKem.kemPk sk).AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.PQKem.kemPk.attackerKnowledge _ trN ⟨sk, rfl, hksk⟩
      refine ⟨hkn, (safeTerm_kemPk cfg sk).mpr (Or.inr (Or.inr (Or.inr h.1))),
        (noIkB_kemPk sk).mpr trivial, (fillAllowed_kemPk cfg _ sk).mpr ⟨fun _ => hkn, h.2.2.1⟩,
        (encapKnown_kemPk cfg tr0 sk).mpr trivial, ?_⟩
      rw [projTerm_kemPk]; simp only [hneA, hne26, ↓reduceIte]
      split
      · exact tagTerm_attackerKnows tr0 cfg.M (fillPayload_attackerKnows tr0 _) _
      · exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemPk.attackerKnowledge _ tr0
          ⟨projTerm cfg sk, rfl, h.2.2.2.2⟩
    · intro pk e ⟨hkpk, h1⟩ ⟨hke, h2⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapCipher.attackerKnowledge _ trN
          ⟨pk, e, (DY.PQKem.kemEncap pk e).2, rfl, hkpk, hke⟩,
        (safeTerm_kemEncap cfg ⟨pk, e⟩).mpr ⟨h1.1, h2.1⟩, (noIkB_kemEncap ⟨pk, e⟩).mpr trivial,
        (fillAllowed_kemEncap cfg _ ⟨pk, e⟩).mpr ⟨h1.2.2.1, h2.2.2.1⟩,
        (encapKnown_kemEncap cfg tr0 ⟨pk, e⟩).mpr (fun _ _ _ => ⟨h1.2.2.2.2, h2.2.2.2.2⟩), ?_⟩
      change (projTerm cfg ({ pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).AttackerKnows tr0
      rw [projTerm_kemEncap]
      exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapCipher.attackerKnowledge _ tr0
        ⟨projTerm cfg pk, projTerm cfg e, _, rfl, h1.2.2.2.2, h2.2.2.2.2⟩
    · intro pk e ⟨hkpk, h1⟩ ⟨hke, h2⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapSS.attackerKnowledge _ trN
          ⟨pk, e, (DY.PQKem.kemEncap pk e).1, rfl, hkpk, hke⟩,
        (safeTerm_kemSS cfg ⟨pk, e⟩).mpr ⟨h1.1, h2.1⟩, (noIkB_kemSS ⟨pk, e⟩).mpr trivial,
        (fillAllowed_kemSS cfg _ ⟨pk, e⟩).mpr ⟨h1.2.2.1, h2.2.2.1⟩,
        (encapKnown_kemSS cfg tr0 ⟨pk, e⟩).mpr trivial, ?_⟩
      change (projTerm cfg ({ pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).AttackerKnows tr0
      rw [projTerm_kemSS]
      exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapSS.attackerKnowledge _ tr0
        ⟨projTerm cfg pk, projTerm cfg e, _, rfl, h1.2.2.2.2, h2.2.2.2.2⟩
    · intro sk e ⟨hksk, h1⟩ ⟨hkct, h2⟩
      have hkn : (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).2.AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.PQKem.kemDecap.attackerKnowledge _ trN
          ⟨sk, _, (kemDecap_eq_some_iff.mpr ⟨e, rfl, rfl⟩).symm, hksk, hkct⟩
      refine ⟨hkn,
        (safeTerm_kemSS cfg ⟨DY.PQKem.kemPk sk, e⟩).mpr ((safeTerm_kemEncap cfg ⟨_, e⟩).mp h2.1),
        (noIkB_kemSS ⟨_, e⟩).mpr trivial,
        (fillAllowed_kemSS cfg _ ⟨_, e⟩).mpr ((fillAllowed_kemEncap cfg _ ⟨_, e⟩).mp h2.2.2.1),
        (encapKnown_kemSS cfg tr0 ⟨_, e⟩).mpr trivial, ?_⟩
      change (projTerm cfg ({ pk := DY.PQKem.kemPk sk, entropy := e } :
        DY.PQKem.SharedSecret.SubF DY.Bytes).pack).AttackerKnows tr0
      rw [projTerm_kemSS]
      by_cases hfill : isFillKemPk cfg sk
      · obtain ⟨hpk0, he0⟩ := (encapKnown_kemEncap cfg tr0 ⟨DY.PQKem.kemPk sk, e⟩).mp h2.2.2.2.1 sk rfl hfill
        exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapSS.attackerKnowledge _ tr0
          ⟨projTerm cfg (DY.PQKem.kemPk sk), projTerm cfg e, _, rfl, hpk0, he0⟩
      · have hneA : sk ≠ randTerm (cfg.baseA + 6) 64 := fun heq => by
          have hs := h1.1; rw [heq, safeTerm_randTerm] at hs; exact hs.2.2.2.2.2.1 rfl
        have hne26 : ¬ (cfg.w.withOpk = true ∧ sk = randTerm 26 64) := fun ⟨hw, heq⟩ => by
          have hs := h1.1; rw [heq, safeTerm_randTerm] at hs; exact (hs.2.2.2.2.2.2.2 hw).1 rfl
        have hpk_eq : projTerm cfg (DY.PQKem.kemPk sk) = DY.PQKem.kemPk (projTerm cfg sk) := by
          rw [projTerm_kemPk]; simp only [hneA, hne26, hfill, ↓reduceIte]
        have hct0 : (DY.PQKem.kemEncap (DY.PQKem.kemPk (projTerm cfg sk)) (projTerm cfg e)).1.AttackerKnows tr0 := by
          rw [← hpk_eq]
          have := h2.2.2.2.2
          change (projTerm cfg ({ pk := DY.PQKem.kemPk sk, entropy := e } :
            DY.PQKem.Encap.SubF DY.Bytes).pack).AttackerKnows tr0 at this
          rwa [projTerm_kemEncap] at this
        rw [hpk_eq]
        exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemDecap.attackerKnowledge _ tr0
          ⟨projTerm cfg sk, _, (kemDecap_eq_some_iff.mpr ⟨projTerm cfg e, rfl, rfl⟩).symm,
           h1.2.2.2.2, hct0⟩
    · intro sk ct ⟨hksk, h1⟩ ⟨hkct, h2⟩
      have hkn : (DY.PQKem.kemRejKey sk ct).AttackerKnows trN :=
        DY.Bytes.AttackerKnows.prove DY.PQKem.kemRejKey.attackerKnowledge _ trN ⟨sk, ct, rfl, hksk, hkct⟩
      refine ⟨hkn, (safeTerm_kemRej cfg ⟨sk, ct⟩).mpr ⟨Or.inr h1.1, h2.1⟩,
        (noIkB_kemRej ⟨sk, ct⟩).mpr trivial,
        (fillAllowed_kemRej cfg _ ⟨sk, ct⟩).mpr ⟨fun _ => hkn, h1.2.2.1, h2.2.2.1⟩,
        (encapKnown_kemRej cfg tr0 ⟨sk, ct⟩).mpr trivial, ?_⟩
      change (projTerm cfg ({ sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack).AttackerKnows tr0
      rw [projTerm_kemRej]; split
      · exact tagTerm_attackerKnows tr0 cfg.M (fillPayload_attackerKnows tr0 _) _
      · exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemRejKey.attackerKnowledge _ tr0
          ⟨projTerm cfg sk, projTerm cfg ct, rfl, h1.2.2.2.2, h2.2.2.2.2⟩
    · intro sk ⟨hksk, h⟩
      refine ⟨DY.Signature.attacker_knows_vk sk trN hksk, (safeTerm_vk cfg sk).mpr h.1,
        (noIkB_vk sk).mpr trivial, (fillAllowed_vk cfg _ sk).mpr h.2.2.1,
        (encapKnown_vk cfg tr0 sk).mpr trivial, ?_⟩
      rw [projTerm_vk]; exact DY.Signature.attacker_knows_vk _ tr0 h.2.2.2.2
    · intro sk nonce msg ⟨hksk, h1⟩ ⟨hknonce, h2⟩ ⟨hkmsg, h3⟩
      have hne5 : sk ≠ randTerm 5 32 := noIkB_ne_ikB h1.2.1
      have hneA1 : nonce ≠ randTerm (cfg.baseA + 1) 64 := fun heq => by
        have hs := h2.1; rw [heq, safeTerm_randTerm] at hs; exact hs.2.2.2.2.1 rfl
      have hneA7 : nonce ≠ randTerm (cfg.baseA + 7) 64 := fun heq => by
        have hs := h2.1; rw [heq, safeTerm_randTerm] at hs; exact hs.2.2.2.2.2.2.1 rfl
      have hne27 : cfg.w.withOpk = true → nonce ≠ randTerm 27 64 := fun hw heq => by
        have hs := h2.1; rw [heq, safeTerm_randTerm] at hs; exact (hs.2.2.2.2.2.2.2 hw).2 rfl
      have hkn : (DY.Signature.sign sk nonce msg).AttackerKnows trN :=
        DY.Signature.attacker_knows_sign sk nonce msg trN hksk hknonce hkmsg
      have hneS1 : ({ sk, nonce, msg } : DY.Signature.Sign.SubF DY.Bytes).pack ≠ cfg.extraSigSpkA := fun h =>
        hneA1 (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h))
      have hneS2 : ({ sk, nonce, msg } : DY.Signature.Sign.SubF DY.Bytes).pack ≠ cfg.extraSigPqA := fun h =>
        hneA7 (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h))
      have hneS3 : ¬ (cfg.w.withOpk = true ∧
          ({ sk, nonce, msg } : DY.Signature.Sign.SubF DY.Bytes).pack = extraSigOtB) := fun ⟨hw, h⟩ =>
        hne27 hw (congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp h))
      refine ⟨hkn,
        (safeTerm_sign cfg ⟨sk, nonce, msg⟩).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hne5, h1.1, h2.1, h3.1⟩))))),
        (noIkB_sign ⟨sk, nonce, msg⟩).mpr trivial,
        (fillAllowed_sign cfg _ ⟨sk, nonce, msg⟩).mpr ⟨fun _ => hkn, h1.2.2.1, h2.2.2.1, h3.2.2.1⟩,
        (encapKnown_sign cfg tr0 ⟨sk, nonce, msg⟩).mpr trivial, ?_⟩
      change (projTerm cfg ({ sk, nonce, msg } : DY.Signature.Sign.SubF DY.Bytes).pack).AttackerKnows tr0
      rw [projTerm_sign]; simp only [hneS1, hneS2, hneS3, ↓reduceIte]; split
      · exact tagTerm_attackerKnows tr0 cfg.M (fillPayload_attackerKnows tr0 _) _
      · exact DY.Signature.attacker_knows_sign _ _ _ tr0 h1.2.2.2.2 h2.2.2.2.2 h3.2.2.2.2
    · intro a p ⟨hka, h1⟩ ⟨hkp, h2⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrInit.attackerKnowledge _ trN ⟨a, p, rfl, hka, hkp⟩,
        (safeTerm_spqrInit cfg ⟨a, p⟩).mpr ⟨h1.1, h2.1⟩, (noIkB_spqrInit ⟨a, p⟩).mpr ⟨h1.2.1, h2.2.1⟩,
        (fillAllowed_spqrInit cfg _ ⟨a, p⟩).mpr ⟨h1.2.2.1, h2.2.2.1⟩,
        (encapKnown_spqrInit cfg tr0 ⟨a, p⟩).mpr ⟨h1.2.2.2.1, h2.2.2.2.1⟩, ?_⟩
      unfold DY.Spqr.spqrInit; rw [projTerm_spqrInit]
      exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrInit.attackerKnowledge _ tr0
        ⟨projTerm cfg a, projTerm cfg p, rfl, h1.2.2.2.2, h2.2.2.2.2⟩
    · intro a p i ⟨hka, h1⟩ ⟨hkp, h2⟩ ⟨hki, h3⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrChainKey.attackerKnowledge _ trN
          ⟨a, p, i, rfl, hka, hkp, hki⟩,
        (safeTerm_spqrChainKey cfg ⟨a, p, i⟩).mpr ⟨h1.1, h2.1, h3.1⟩,
        (noIkB_spqrChainKey ⟨a, p, i⟩).mpr trivial,
        (fillAllowed_spqrChainKey cfg _ ⟨a, p, i⟩).mpr ⟨h1.2.2.1, h2.2.2.1, h3.2.2.1⟩,
        (encapKnown_spqrChainKey cfg tr0 ⟨a, p, i⟩).mpr trivial, ?_⟩
      unfold DY.Spqr.spqrChainKey; rw [projTerm_spqrChainKey]
      exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrChainKey.attackerKnowledge _ tr0
        ⟨projTerm cfg a, projTerm cfg p, projTerm cfg i, rfl, h1.2.2.2.2, h2.2.2.2.2, h3.2.2.2.2⟩
    · intro st c ⟨hkst, h1⟩ ⟨hkc, h2⟩
      have h0 := congrArg Prod.fst (projTerm_spqrSend cfg st c); dsimp only at h0
      refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendState.attackerKnowledge _ trN ⟨st, c, rfl, hkst, hkc⟩,
        (safeTerm_spqrSend cfg h1.1 h2.1).1,
        by unfold DY.Spqr.spqrSend; dsimp only; exact (noIkB_spqrSendSt ⟨st, c⟩).mpr ⟨h1.2.1, h2.2.1⟩,
        (fillAllowed_spqrSend cfg _ h1.2.2.1 h2.2.2.1).1,
        by unfold DY.Spqr.spqrSend; dsimp only; exact (encapKnown_spqrSendSt cfg tr0 ⟨st, c⟩).mpr ⟨h1.2.2.2.1, h2.2.2.2.1⟩, ?_⟩
      rw [h0]
      exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendState.attackerKnowledge _ tr0
        ⟨projTerm cfg st, projTerm cfg c, rfl, h1.2.2.2.2, h2.2.2.2.2⟩
    · intro st c ⟨hkst, h1⟩ ⟨hkc, h2⟩
      have h0 := congrArg (fun p => p.2.1) (projTerm_spqrSend cfg st c); dsimp only at h0
      refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendKey.attackerKnowledge _ trN ⟨st, c, rfl, hkst, hkc⟩,
        (safeTerm_spqrSend cfg h1.1 h2.1).2.1,
        by unfold DY.Spqr.spqrSend; dsimp only; cases st.view? DY.Spqr.InitState.SubF
           · exact (noIkB_spqrSendKey _).mpr trivial
           · unfold DY.Spqr.spqrChainKey; exact (noIkB_spqrChainKey _).mpr trivial,
        (fillAllowed_spqrSend cfg _ h1.2.2.1 h2.2.2.1).2.1,
        by unfold DY.Spqr.spqrSend; dsimp only; cases st.view? DY.Spqr.InitState.SubF
           · exact (encapKnown_spqrSendKey cfg tr0 _).mpr trivial
           · unfold DY.Spqr.spqrChainKey; exact (encapKnown_spqrChainKey cfg tr0 _).mpr trivial, ?_⟩
      rw [h0]
      exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendKey.attackerKnowledge _ tr0
        ⟨projTerm cfg st, projTerm cfg c, rfl, h1.2.2.2.2, h2.2.2.2.2⟩
    · intro st c ⟨hkst, h1⟩ ⟨hkc, h2⟩
      have h0 := congrArg (fun p => p.2.2) (projTerm_spqrSend cfg st c); dsimp only at h0
      refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendMsg.attackerKnowledge _ trN ⟨st, c, rfl, hkst, hkc⟩,
        (safeTerm_spqrSend cfg h1.1 h2.1).2.2,
        by unfold DY.Spqr.spqrSend; dsimp only; exact (noIkB_spqrSendMsg _).mpr trivial,
        (fillAllowed_spqrSend cfg _ h1.2.2.1 h2.2.2.1).2.2,
        by unfold DY.Spqr.spqrSend; dsimp only; exact (encapKnown_spqrSendMsg cfg tr0 _).mpr trivial, ?_⟩
      rw [h0]
      exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendMsg.attackerKnowledge _ tr0
        ⟨projTerm cfg st, projTerm cfg c, rfl, h1.2.2.2.2, h2.2.2.2.2⟩
    · intro st m i r hrecv ⟨hkst, h1⟩ ⟨hkm, h2⟩
      have hr1 : r.1 = ({ st, msg := m } : DY.Spqr.RecvState.SubF DY.Bytes).pack := by
        unfold DY.Spqr.spqrRecv at hrecv; split at hrecv; · cases hrecv
        cases hv : st.view? DY.Spqr.InitState.SubF with
        | none => rw [hv] at hrecv; injection hrecv with h'; rw [← h']
        | some x =>
          rw [hv] at hrecv; dsimp only at hrecv
          cases hd : DY.Spqr.spqrParamsDir? x.params with
          | none => rw [hd] at hrecv; cases hrecv
          | some _ => rw [hd] at hrecv; injection hrecv with h'; rw [← h']
      refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvState.attackerKnowledge _ trN
          ⟨st, m, i, r, hrecv, rfl, hkst, hkm⟩,
        (safeTerm_spqrRecv cfg h1.1 h2.1 hrecv).1,
        by rw [hr1, noIkB_spqrRecvSt]; exact ⟨h1.2.1, h2.2.1⟩,
        (fillAllowed_spqrRecv cfg _ h1.2.2.1 h2.2.2.1 hrecv).1,
        by rw [hr1, encapKnown_spqrRecvSt]; exact ⟨h1.2.2.2.1, h2.2.2.2.1⟩,
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvState.attackerKnowledge _ tr0
          ⟨projTerm cfg st, projTerm cfg m, i, _, by rw [← projTerm_spqrRecv, hrecv]; rfl,
           rfl, h1.2.2.2.2, h2.2.2.2.2⟩⟩
    · intro st m i r hrecv ⟨hkst, h1⟩ ⟨hkm, h2⟩
      have hno2 : NoIkBInUnwrap r.2 ∧ EncapKnown cfg tr0 r.2 := by
        unfold DY.Spqr.spqrRecv at hrecv; split at hrecv; · cases hrecv
        cases hv : st.view? DY.Spqr.InitState.SubF with
        | none =>
          rw [hv] at hrecv; injection hrecv with h'; rw [← h']
          exact ⟨(noIkB_spqrRecvKey _).mpr trivial, (encapKnown_spqrRecvKey cfg tr0 _).mpr trivial⟩
        | some x =>
          rw [hv] at hrecv; dsimp only at hrecv
          cases hd : DY.Spqr.spqrParamsDir? x.params with
          | none => rw [hd] at hrecv; cases hrecv
          | some _ =>
            rw [hd] at hrecv; injection hrecv with h'; rw [← h']; dsimp only; split
            · exact ⟨(noIkB_lit _).mpr trivial, (encapKnown_lit cfg tr0 _).mpr trivial⟩
            · exact ⟨(noIkB_spqrChainKey _).mpr trivial, (encapKnown_spqrChainKey cfg tr0 _).mpr trivial⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvKey.attackerKnowledge _ trN
          ⟨st, m, i, r, hrecv, rfl, hkst, hkm⟩,
        (safeTerm_spqrRecv cfg h1.1 h2.1 hrecv).2, hno2.1,
        (fillAllowed_spqrRecv cfg _ h1.2.2.1 h2.2.2.1 hrecv).2, hno2.2,
        DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvKey.attackerKnowledge _ tr0
          ⟨projTerm cfg st, projTerm cfg m, i, _, by rw [← projTerm_spqrRecv, hrecv]; rfl,
           rfl, h1.2.2.2.2, h2.2.2.2.2⟩⟩
    · intro x ⟨hkx, h⟩
      have h0 : ({ authKey := projTerm cfg x.authKey, params := projTerm cfg x.params } :
          DY.Spqr.InitState.SubF DY.Bytes).pack.AttackerKnows tr0 := by
        rw [← projTerm_spqrInit]; exact h.2.2.2.2
      exact ⟨⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inl ⟨x, hkx, Or.inl rfl⟩),
              ((safeTerm_spqrInit cfg x).mp h.1).1, ((noIkB_spqrInit x).mp h.2.1).1,
              ((fillAllowed_spqrInit cfg _ x).mp h.2.2.1).1, ((encapKnown_spqrInit cfg tr0 x).mp h.2.2.2.1).1,
              DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr0 (Or.inl ⟨_, h0, Or.inl rfl⟩)⟩,
             ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inl ⟨x, hkx, Or.inr rfl⟩),
              ((safeTerm_spqrInit cfg x).mp h.1).2, ((noIkB_spqrInit x).mp h.2.1).2,
              ((fillAllowed_spqrInit cfg _ x).mp h.2.2.1).2, ((encapKnown_spqrInit cfg tr0 x).mp h.2.2.2.1).2,
              DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr0 (Or.inl ⟨_, h0, Or.inr rfl⟩)⟩⟩
    · intro x ⟨hkx, h⟩
      have h0 : ({ st := projTerm cfg x.st, coins := projTerm cfg x.coins } :
          DY.Spqr.SendState.SubF DY.Bytes).pack.AttackerKnows tr0 := by
        rw [← projTerm_spqrSendSt]; exact h.2.2.2.2
      exact ⟨⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inr (Or.inl ⟨x, hkx, Or.inl rfl⟩)),
              ((safeTerm_spqrSendSt cfg x).mp h.1).1, ((noIkB_spqrSendSt x).mp h.2.1).1,
              ((fillAllowed_spqrSendSt cfg _ x).mp h.2.2.1).1, ((encapKnown_spqrSendSt cfg tr0 x).mp h.2.2.2.1).1,
              DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr0 (Or.inr (Or.inl ⟨_, h0, Or.inl rfl⟩))⟩,
             ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inr (Or.inl ⟨x, hkx, Or.inr rfl⟩)),
              ((safeTerm_spqrSendSt cfg x).mp h.1).2, ((noIkB_spqrSendSt x).mp h.2.1).2,
              ((fillAllowed_spqrSendSt cfg _ x).mp h.2.2.1).2, ((encapKnown_spqrSendSt cfg tr0 x).mp h.2.2.2.1).2,
              DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr0 (Or.inr (Or.inl ⟨_, h0, Or.inr rfl⟩))⟩⟩
    · intro x ⟨hkx, h⟩
      have h0 : ({ st := projTerm cfg x.st, msg := projTerm cfg x.msg } :
          DY.Spqr.RecvState.SubF DY.Bytes).pack.AttackerKnows tr0 := by
        rw [← projTerm_spqrRecvSt]; exact h.2.2.2.2
      exact ⟨⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inr (Or.inr ⟨x, hkx, Or.inl rfl⟩)),
              ((safeTerm_spqrRecvSt cfg x).mp h.1).1, ((noIkB_spqrRecvSt x).mp h.2.1).1,
              ((fillAllowed_spqrRecvSt cfg _ x).mp h.2.2.1).1, ((encapKnown_spqrRecvSt cfg tr0 x).mp h.2.2.2.1).1,
              DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr0 (Or.inr (Or.inr ⟨_, h0, Or.inl rfl⟩))⟩,
             ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inr (Or.inr ⟨x, hkx, Or.inr rfl⟩)),
              ((safeTerm_spqrRecvSt cfg x).mp h.1).2, ((noIkB_spqrRecvSt x).mp h.2.1).2,
              ((fillAllowed_spqrRecvSt cfg _ x).mp h.2.2.1).2, ((encapKnown_spqrRecvSt cfg tr0 x).mp h.2.2.2.1).2,
              DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr0 (Or.inr (Or.inr ⟨_, h0, Or.inr rfl⟩))⟩⟩
    · intro x ⟨hk1, h1⟩ ⟨hk2, h2⟩ ⟨hk3, h3⟩
      refine ⟨DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ trN hk1 hk2 hk3,
        (safeTerm_trWire cfg x).mpr ⟨h1.1, h2.1, h3.1⟩,
        (noIkB_trWire x).mpr ⟨h1.2.1, h2.2.1, h3.2.1⟩,
        (fillAllowed_trWire cfg _ x).mpr ⟨h1.2.2.1, h2.2.2.1, h3.2.2.1⟩,
        (encapKnown_trWire cfg tr0 x).mpr ⟨h1.2.2.2.1, h2.2.2.2.1, h3.2.2.2.1⟩, ?_⟩
      rw [projTerm_trWire]
      exact DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ tr0 h1.2.2.2.2 h2.2.2.2.2 h3.2.2.2.2
    · intro x ⟨hkx, h⟩
      have ⟨hk1, hk2, hk3⟩ := DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ trN hkx
      have h0 : ({ x with
          senderRatchetKey := projTerm cfg x.senderRatchetKey,
          ciphertext := projTerm cfg x.ciphertext,
          pqRatchet := projTerm cfg x.pqRatchet } :
          DY.TrWire.TrWireMsg.SubF DY.Bytes).pack.AttackerKnows tr0 := by
        rw [← projTerm_trWire]; exact h.2.2.2.2
      have ⟨h10, h20, h30⟩ := DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ tr0 h0
      exact ⟨⟨hk1, ((safeTerm_trWire cfg x).mp h.1).1, ((noIkB_trWire x).mp h.2.1).1,
              ((fillAllowed_trWire cfg _ x).mp h.2.2.1).1, ((encapKnown_trWire cfg tr0 x).mp h.2.2.2.1).1, h10⟩,
             ⟨hk2, ((safeTerm_trWire cfg x).mp h.1).2.1, ((noIkB_trWire x).mp h.2.1).2.1,
              ((fillAllowed_trWire cfg _ x).mp h.2.2.1).2.1, ((encapKnown_trWire cfg tr0 x).mp h.2.2.2.1).2.1, h20⟩,
             ⟨hk3, ((safeTerm_trWire cfg x).mp h.1).2.2, ((noIkB_trWire x).mp h.2.1).2.2,
              ((fillAllowed_trWire cfg _ x).mp h.2.2.1).2.2, ((encapKnown_trWire cfg tr0 x).mp h.2.2.2.1).2.2, h30⟩⟩
  exact (hInv b hk).2

/-! ## 5. Reverse Attacker-Knowledge Preservation (`unprojTerm_attackerKnows`) -/

/-- The extra setup public terms in `setupTraceN ks` that `unprojTerm` can recover from tag terms. -/
@[expose] def ExtraSetupKnown (cfg : ProjCfg) (trN : ExecTrace) : Prop :=
  cfg.extraPubSpkA.AttackerKnows trN ∧
  cfg.extraSigSpkA.AttackerKnows trN ∧
  cfg.extraPubPqA.AttackerKnows trN ∧
  cfg.extraSigPqA.AttackerKnows trN ∧
  (cfg.w.withOpk = true → extraPubOtB.AttackerKnows trN ∧ extraSigOtB.AttackerKnows trN)

/-- Terms constructed purely from `literalToBytes` and `concat` (e.g. `zeroPad`, `zeroTree`,
`setupPayload`, `fillPayload`, and `tagTerm` halves). -/
inductive PureLitConcat : DY.Bytes → Prop where
  | lit (b : ByteArray) : PureLitConcat (DY.Literal.literalToBytes b)
  | concat {l r : DY.Bytes} : PureLitConcat l → PureLitConcat r →
      PureLitConcat (DY.Concat.concat l r)

theorem pureLitConcat_litOf (v : HwBytes) : PureLitConcat (litOf v) :=
  .lit _

theorem pureLitConcat_zeroPad : ∀ n, PureLitConcat (zeroPad n)
  | 0 => pureLitConcat_litOf []
  | n + 1 => .concat (pureLitConcat_zeroPad n) (pureLitConcat_litOf [])

theorem pureLitConcat_zeroTree (t : DY.Bytes) : PureLitConcat (zeroTree t) :=
  zeroTree_closed .lit (fun _ _ => .concat) t

theorem pureLitConcat_setupPayload (k : Nat) : PureLitConcat (setupPayload k) :=
  .concat (pureLitConcat_litOf []) (pureLitConcat_zeroPad k)

theorem pureLitConcat_fillPayload (t : DY.Bytes) : PureLitConcat (fillPayload t) :=
  .concat (pureLitConcat_zeroPad 1) (pureLitConcat_zeroTree t)

private theorem unprojTerm_concat_attackerKnows (cfg : ProjCfg) {trN : ExecTrace}
    (hExtra : ExtraSetupKnown cfg trN) {l r : DY.Bytes}
    (hl : (unprojTerm cfg (·.AttackerKnows trN) l).AttackerKnows trN)
    (hr : (unprojTerm cfg (·.AttackerKnows trN) r).AttackerKnows trN) :
    (unprojTerm cfg (·.AttackerKnows trN) (DY.Concat.concat l r)).AttackerKnows trN := by
  rw [unprojTerm_concat]
  split; exact hExtra.1
  split; exact hExtra.2.1
  split; exact hExtra.2.2.1
  split; exact hExtra.2.2.2.1
  split; · rename_i h; exact (hExtra.2.2.2.2 h.1).1
  split; · rename_i h; exact (hExtra.2.2.2.2 h.1).2
  cases l.view? DY.Literal.Literal.SubF
  case some =>
    cases r.view? DY.Concat.Concat.SubF
    case some cr =>
      dsimp only; split
      · cases cr.rhs.view? DY.Concat.Concat.SubF
        case some cp =>
          dsimp only; split
          · split
            · rename_i h; exact (Classical.choose_spec h).2.2
            · exact DY.Concat.attacker_knows_concat _ _ trN hl hr
          · exact DY.Concat.attacker_knows_concat _ _ trN hl hr
        case none => exact DY.Concat.attacker_knows_concat _ _ trN hl hr
      · exact DY.Concat.attacker_knows_concat _ _ trN hl hr
    case none => exact DY.Concat.attacker_knows_concat _ _ trN hl hr
  case none => exact DY.Concat.attacker_knows_concat _ _ trN hl hr

theorem unprojTerm_pureLitConcat_attackerKnows (cfg : ProjCfg) {trN : ExecTrace}
    (hExtra : ExtraSetupKnown cfg trN) {w : DY.Bytes} (hw : PureLitConcat w) :
    (unprojTerm cfg (·.AttackerKnows trN) w).AttackerKnows trN := by
  induction hw with
  | lit b => rw [unprojTerm_literalToBytes]; exact attackerKnows_literalToBytes b trN
  | concat _ _ ihl ihr => exact unprojTerm_concat_attackerKnows cfg hExtra ihl ihr

private theorem ctorIdx_of_isFillTerm {t : DY.Bytes} (h : isFillTerm t) :
    ctorIdx t = 9 ∨ ctorIdx t = 12 ∨ ctorIdx t = 14 := by
  rcases h with h1 | h2 | h3
  · obtain ⟨x, rfl⟩ := BytesInd.exists_pack_of_view?_isSome h1; exact Or.inl (ctorIdx_kemPk x)
  · obtain ⟨x, rfl⟩ := BytesInd.exists_pack_of_view?_isSome h2; exact Or.inr (Or.inr (ctorIdx_sign x))
  · obtain ⟨x, rfl⟩ := BytesInd.exists_pack_of_view?_isSome h3; exact Or.inr (Or.inl (ctorIdx_kemRej x))

private theorem unprojTerm_ctorIdx (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) :
    ctorIdx (unprojTerm cfg af t) = ctorIdx t ∨
    ctorIdx (unprojTerm cfg af t) = 3 ∨
    ctorIdx (unprojTerm cfg af t) = 9 ∨
    ctorIdx (unprojTerm cfg af t) = 12 ∨
    ctorIdx (unprojTerm cfg af t) = 14 := by
  refine composedBytes_ind
    (P := fun u =>
      ctorIdx (unprojTerm cfg af u) = ctorIdx u ∨ ctorIdx (unprojTerm cfg af u) = 3 ∨
      ctorIdx (unprojTerm cfg af u) = 9 ∨ ctorIdx (unprojTerm cfg af u) = 12 ∨
      ctorIdx (unprojTerm cfg af u) = 14)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  rotate_left 2
  · intro x _ _
    rw [pack_concat, unprojTerm_concat]
    split; · right; left; unfold extraPubSpkA; exact ctorIdx_dhPk ⟨_⟩
    split; · right; right; right; right; unfold extraSigSpkA; exact ctorIdx_sign ⟨_, _, _⟩
    split; · right; right; left; unfold extraPubPqA; exact ctorIdx_kemPk ⟨_⟩
    split; · right; right; right; right; unfold extraSigPqA; exact ctorIdx_sign ⟨_, _, _⟩
    split; · right; right; left; unfold extraPubOtB; exact ctorIdx_kemPk ⟨_⟩
    split; · right; right; right; right; unfold extraSigOtB; exact ctorIdx_sign ⟨_, _, _⟩
    cases x.lhs.view? DY.Literal.Literal.SubF
    · left; exact (ctorIdx_concat ⟨_, _⟩).trans (ctorIdx_concat ⟨_, _⟩).symm
    · cases x.rhs.view? DY.Concat.Concat.SubF
      · left; exact (ctorIdx_concat ⟨_, _⟩).trans (ctorIdx_concat ⟨_, _⟩).symm
      · rename_i cr; dsimp only; split
        · cases cr.rhs.view? DY.Concat.Concat.SubF
          · left; exact (ctorIdx_concat ⟨_, _⟩).trans (ctorIdx_concat ⟨_, _⟩).symm
          · dsimp only; split
            · split
              · rename_i hex
                rcases ctorIdx_of_isFillTerm (Classical.choose_spec hex).2.1 with h | h | h
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
              · left; exact (ctorIdx_concat ⟨_, _⟩).trans (ctorIdx_concat ⟨_, _⟩).symm
            · left; exact (ctorIdx_concat ⟨_, _⟩).trans (ctorIdx_concat ⟨_, _⟩).symm
        · left; exact (ctorIdx_concat ⟨_, _⟩).trans (ctorIdx_concat ⟨_, _⟩).symm
  all_goals
    intros; left
    try simp only [pack_dhPk, pack_kdf, pack_sym, pack_trunc, pack_kemPk, pack_vk]
    simp only [unprojTerm_rand, unprojTerm_lit, unprojTerm_dhPk, unprojTerm_dh_pack, unprojTerm_kdf,
      unprojTerm_sym, unprojTerm_trunc, unprojTerm_var, unprojTerm_kemPk, unprojTerm_kemEncap,
      unprojTerm_kemSS, unprojTerm_kemRej, unprojTerm_vk, unprojTerm_sign, unprojTerm_spqrInit,
      unprojTerm_spqrSendSt, unprojTerm_spqrSendKey, unprojTerm_spqrSendMsg, unprojTerm_spqrRecvSt,
      unprojTerm_spqrRecvKey, unprojTerm_spqrChainKey, unprojTerm_trWire]
    try dsimp only [DY.DiffieHellman.dhPk, DY.KdfExtract.kdfExtract, DY.SymEnc.symEnc,
      DY.Trunc.trunc8, DY.PQKem.kemPk, DY.Signature.vk, DY.Signature.sign]
    try simp only [ctorIdx_dh, ctorIdx_dh_fun, ctorIdx_var, ctorIdx_kemEncap, ctorIdx_kemSS,
      ctorIdx_kemRej, ctorIdx_spqrInit, ctorIdx_spqrSendSt, ctorIdx_spqrSendKey,
      ctorIdx_spqrSendMsg, ctorIdx_spqrRecvSt, ctorIdx_spqrRecvKey, ctorIdx_spqrChainKey,
      ctorIdx_trWire, ctorIdx_dhPk, ctorIdx_kdf, ctorIdx_sym, ctorIdx_trunc, ctorIdx_kemPk,
      ctorIdx_vk, ctorIdx_sign]

private theorem unprojTerm_view?_eq_none_of_ctorIdx
    {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (k : Nat) (hk_ne : k ≠ 3 ∧ k ≠ 9 ∧ k ≠ 12 ∧ k ≠ 14)
    (hSome : ∀ x : F DY.Bytes, ctorIdx (DY.BytesView.pack x) = k)
    (hInv : ∀ t : DY.Bytes, ctorIdx t = k → (t.view? F).isSome = true)
    (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) (hv : t.view? F = none) :
    (unprojTerm cfg af t).view? F = none := by
  have ht_ne : ctorIdx t ≠ k := fun heq => by
    have hs := hInv t heq; rw [hv] at hs; cases hs
  have hp_ne : ctorIdx (unprojTerm cfg af t) ≠ k := by
    rcases unprojTerm_ctorIdx cfg af t with h | h | h | h | h <;> omega
  cases hvp : (unprojTerm cfg af t).view? F with
  | none => rfl
  | some x =>
    have hp := DY.Bytes.pack_view? F (unprojTerm cfg af t)
    rw [hvp] at hp
    exact absurd (hp ▸ hSome x) hp_ne

theorem unprojTerm_view?_lit (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) :
    (unprojTerm cfg af t).view? DY.Literal.Literal.SubF = t.view? DY.Literal.Literal.SubF := by
  simpa using view?_eq_map_of_none (unprojTerm cfg af) id (unprojTerm_lit cfg af)
    (unprojTerm_view?_eq_none_of_ctorIdx 1 (by omega) ctorIdx_lit
      (fun u => (ctorIdx_inv u).lit) cfg af) t

theorem unprojTerm_bytesToLiteral (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) :
    DY.Literal.bytesToLiteral (unprojTerm cfg af t) = DY.Literal.bytesToLiteral t := by
  simp only [DY.Literal.bytesToLiteral, unprojTerm_view?_lit]

theorem unprojTerm_view?_var (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) :
    (unprojTerm cfg af t).view? DY.X25519.Variant.SubF =
      (t.view? DY.X25519.Variant.SubF).map (fun x => { x with key := unprojTerm cfg af x.key }) :=
  view?_eq_map_of_none (unprojTerm cfg af) _ (unprojTerm_var cfg af)
    (unprojTerm_view?_eq_none_of_ctorIdx 8 (by omega) ctorIdx_var
      (fun u => (ctorIdx_inv u).var) cfg af) t

theorem unprojTerm_normalizeX25519Key (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) :
    unprojTerm cfg af (DY.X25519.normalizeX25519Key t) =
      DY.X25519.normalizeX25519Key (unprojTerm cfg af t) := by
  simp only [DY.X25519.normalizeX25519Key, unprojTerm_view?_var]
  cases t.view? DY.X25519.Variant.SubF <;> rfl

theorem unprojTerm_x25519TorsionVariant (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes)
    (v : Fin 4) (tor : Fin 8) :
    unprojTerm cfg af (DY.X25519.x25519TorsionVariant t v tor) =
      DY.X25519.x25519TorsionVariant (unprojTerm cfg af t) v tor := by
  simp only [DY.X25519.x25519TorsionVariant]
  split
  · exact unprojTerm_normalizeX25519Key cfg af t
  · rw [unprojTerm_var, unprojTerm_normalizeX25519Key]

theorem unprojTerm_view?_spqrInit (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) :
    (unprojTerm cfg af t).view? DY.Spqr.InitState.SubF =
      (t.view? DY.Spqr.InitState.SubF).map
        (fun x => { authKey := unprojTerm cfg af x.authKey, params := unprojTerm cfg af x.params }) :=
  view?_eq_map_of_none (unprojTerm cfg af) _ (unprojTerm_spqrInit cfg af)
    (unprojTerm_view?_eq_none_of_ctorIdx 15 (by omega) ctorIdx_spqrInit
      (fun u => (ctorIdx_inv u).spqrInit) cfg af) t

theorem unprojTerm_spqrEmptyMsg (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) :
    DY.Spqr.spqrEmptyMsg (unprojTerm cfg af t) = DY.Spqr.spqrEmptyMsg t := by
  simp only [DY.Spqr.spqrEmptyMsg, unprojTerm_bytesToLiteral]

theorem unprojTerm_spqrParamsDir? (cfg : ProjCfg) (af : DY.Bytes → Prop) (t : DY.Bytes) :
    DY.Spqr.spqrParamsDir? (unprojTerm cfg af t) = DY.Spqr.spqrParamsDir? t := by
  simp only [DY.Spqr.spqrParamsDir?, unprojTerm_bytesToLiteral]

theorem unprojTerm_spqrSend (cfg : ProjCfg) (af : DY.Bytes → Prop) (st coins : DY.Bytes) :
    (unprojTerm cfg af (DY.Spqr.spqrSend st coins).1,
     unprojTerm cfg af (DY.Spqr.spqrSend st coins).2.1,
     unprojTerm cfg af (DY.Spqr.spqrSend st coins).2.2) =
    DY.Spqr.spqrSend (unprojTerm cfg af st) (unprojTerm cfg af coins) :=
  hom_spqrSend (unprojTerm_literalToBytes cfg af) (unprojTerm_view?_spqrInit cfg af)
    (unprojTerm_spqrSendSt cfg af) (unprojTerm_spqrSendKey cfg af)
    (unprojTerm_spqrSendMsg cfg af) (unprojTerm_spqrChainKey cfg af) st coins

theorem unprojTerm_spqrRecv (cfg : ProjCfg) (af : DY.Bytes → Prop) (st msg : DY.Bytes) (idx : UInt32) :
    (DY.Spqr.spqrRecv st msg idx).map (fun r => (unprojTerm cfg af r.1, unprojTerm cfg af r.2)) =
      DY.Spqr.spqrRecv (unprojTerm cfg af st) (unprojTerm cfg af msg) idx :=
  hom_spqrRecv (unprojTerm_literalToBytes cfg af) (unprojTerm_view?_spqrInit cfg af)
    (unprojTerm_spqrRecvSt cfg af) (unprojTerm_spqrRecvKey cfg af)
    (unprojTerm_spqrChainKey cfg af) (unprojTerm_spqrEmptyMsg cfg af)
    (unprojTerm_spqrParamsDir? cfg af) st msg idx

private theorem unprojTerm_split_both (cfg : ProjCfg) {trN : ExecTrace}
    (hExtra : ExtraSetupKnown cfg trN) {l r : DY.Bytes}
    (hc : (unprojTerm cfg (·.AttackerKnows trN) (DY.Concat.concat l r)).AttackerKnows trN) :
    (unprojTerm cfg (·.AttackerKnows trN) l).AttackerKnows trN ∧
    (unprojTerm cfg (·.AttackerKnows trN) r).AttackerKnows trN := by
  have hfb : (DY.Concat.concat (unprojTerm cfg (·.AttackerKnows trN) l)
      (unprojTerm cfg (·.AttackerKnows trN) r)).AttackerKnows trN →
      (unprojTerm cfg (·.AttackerKnows trN) l).AttackerKnows trN ∧
      (unprojTerm cfg (·.AttackerKnows trN) r).AttackerKnows trN := fun h => by
    have hsp := DY.Concat.attacker_knows_split _ (unprojTerm cfg (·.AttackerKnows trN) l).length trN h
    rwa [DY.Concat.split_concat] at hsp
  have htag : ∀ pay v, DY.Concat.concat l r = tagTerm cfg.M pay v → PureLitConcat pay →
      (unprojTerm cfg (·.AttackerKnows trN) l).AttackerKnows trN ∧
      (unprojTerm cfg (·.AttackerKnows trN) r).AttackerKnows trN := by
    intro pay v heq hpay; obtain ⟨rfl, rfl⟩ := concat_inj heq
    exact ⟨unprojTerm_pureLitConcat_attackerKnows cfg hExtra (pureLitConcat_litOf v),
           unprojTerm_pureLitConcat_attackerKnows cfg hExtra (.concat (pureLitConcat_zeroPad cfg.M) hpay)⟩
  rw [unprojTerm_concat] at hc
  split at hc; · exact htag _ _ ‹_› (pureLitConcat_setupPayload 0)
  split at hc; · exact htag _ _ ‹_› (pureLitConcat_setupPayload 1)
  split at hc; · exact htag _ _ ‹_› (pureLitConcat_setupPayload 2)
  split at hc; · exact htag _ _ ‹_› (pureLitConcat_setupPayload 3)
  split at hc; · exact htag _ _ ‹_ ∧ _›.2 (pureLitConcat_setupPayload 4)
  split at hc; · exact htag _ _ ‹_ ∧ _›.2 (pureLitConcat_setupPayload 5)
  cases hl : l.view? DY.Literal.Literal.SubF with
  | none => rw [hl] at hc; exact hfb hc
  | some bl =>
    cases hr : r.view? DY.Concat.Concat.SubF with
    | none => rw [hl, hr] at hc; exact hfb hc
    | some cr =>
      rcases cr with ⟨crL, crR⟩; rw [hl, hr] at hc; dsimp only at hc
      by_cases hzp : crL = zeroPad cfg.M
      · simp only [hzp, ↓reduceIte] at hc
        cases hpay : crR.view? DY.Concat.Concat.SubF with
        | none => rw [hpay] at hc; exact hfb hc
        | some cp =>
          rcases cp with ⟨cpL, cpR⟩; rw [hpay] at hc; dsimp only at hc
          by_cases h1 : cpL = zeroPad 1
          · simp only [h1, ↓reduceIte] at hc
            split at hc
            · rename_i hex
              have hl_eq : l = DY.Literal.literalToBytes bl.lit := by
                have hp := DY.Bytes.pack_view? DY.Literal.Literal.SubF l; rw [hl] at hp; exact hp.symm
              have hpay_eq : crR = DY.Concat.concat (zeroPad 1) (zeroTree (Classical.choose hex)) := by
                have hp := DY.Bytes.pack_view? DY.Concat.Concat.SubF crR
                rw [hpay] at hp; dsimp only at hp; rw [← h1, (Classical.choose_spec hex).1]; exact hp.symm
              have hr_eq : r = DY.Concat.concat (zeroPad cfg.M) crR := by
                have hp := DY.Bytes.pack_view? DY.Concat.Concat.SubF r
                rw [hr] at hp; dsimp only at hp; rw [← hzp]; exact hp.symm
              exact ⟨unprojTerm_pureLitConcat_attackerKnows cfg hExtra (hl_eq ▸ .lit bl.lit),
                     unprojTerm_pureLitConcat_attackerKnows cfg hExtra
                       (hr_eq ▸ .concat (pureLitConcat_zeroPad cfg.M)
                         (hpay_eq ▸ pureLitConcat_fillPayload (Classical.choose hex)))⟩
            · exact hfb hc
          · simp only [h1, ↓reduceIte] at hc; exact hfb hc
      · simp only [hzp, ↓reduceIte] at hc; exact hfb hc

/-- Reverse attacker-knowledge preservation: if every base-known message of `tr0` unprojects to
an attacker-known term on `trN` and `ExtraSetupKnown cfg trN` holds, then every `b.AttackerKnows tr0`
unprojects to an attacker-known term on `trN`. -/
theorem unprojTerm_attackerKnows (cfg : ProjCfg) {trN tr0 : ExecTrace}
    (hExtra : ExtraSetupKnown cfg trN)
    (hBase : ∀ b, tr0.BaseAttackerKnows b → (unprojTerm cfg (·.AttackerKnows trN) b).AttackerKnows trN)
    {b : DY.Bytes} (hk : b.AttackerKnows tr0) :
    (unprojTerm cfg (·.AttackerKnows trN) b).AttackerKnows trN := by
  let af : DY.Bytes → Prop := (·.AttackerKnows trN)
  refine composed_attackerKnows_ind
    (P := fun x => (unprojTerm cfg af x).AttackerKnows trN)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hk
  · exact hBase
  · intro bs; rw [unprojTerm_literalToBytes]; exact attackerKnows_literalToBytes bs trN
  · intro l r hl hr; exact unprojTerm_concat_attackerKnows cfg hExtra hl hr
  · intro l r hc; exact (unprojTerm_split_both cfg hExtra hc).1
  · intro l r hc; exact (unprojTerm_split_both cfg hExtra hc).2
  · intro sk h; rw [unprojTerm_dhPk]; exact DY.DiffieHellman.attacker_knows_dhPk _ trN h
  · intro pk sk h1 h2; rw [unprojTerm_dh]; exact DY.DiffieHellman.attacker_knows_dh _ _ trN h1 h2
  · intro s i h1 h2; rw [unprojTerm_kdf]; exact DY.KdfExtract.attacker_knows_kdfExtract _ _ trN h1 h2
  · intro k iv m h1 h2 h3; rw [unprojTerm_sym]; exact DY.SymEnc.attacker_knows_symEnc _ _ _ trN h1 h2 h3
  · intro k iv m h1 h2 h3
    rw [unprojTerm_sym] at h3
    exact DY.SymEnc.attacker_knows_symDec _ _ _ _ trN h1 h2 h3 (DY.SymEnc.symDec_symEnc _ _ _)
  · intro m h; rw [unprojTerm_trunc]; exact DY.Trunc.attacker_knows_trunc8 _ trN h
  · intro k v t h
    rw [unprojTerm_x25519TorsionVariant]
    exact DY.Bytes.AttackerKnows.prove DY.X25519.x25519Variant.attackerKnowledge _ trN ⟨_, v, t, rfl, h⟩
  · intro x h
    rw [unprojTerm_var] at h
    exact DY.Bytes.AttackerKnows.prove DY.X25519.normalizeX25519Key.attackerKnowledge _ trN ⟨_, h, rfl⟩
  · intro sk h
    rw [unprojTerm_kemPk]
    exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemPk.attackerKnowledge _ trN ⟨_, rfl, h⟩
  · intro pk e h1 h2
    change (unprojTerm cfg af ({ pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).AttackerKnows trN
    rw [unprojTerm_kemEncap]
    exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapCipher.attackerKnowledge _ trN ⟨_, _, _, rfl, h1, h2⟩
  · intro pk e h1 h2
    change (unprojTerm cfg af ({ pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).AttackerKnows trN
    rw [unprojTerm_kemSS]
    exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapSS.attackerKnowledge _ trN ⟨_, _, _, rfl, h1, h2⟩
  · intro sk e h1 h2
    change (unprojTerm cfg af ({ pk := DY.PQKem.kemPk sk, entropy := e } :
      DY.PQKem.Encap.SubF DY.Bytes).pack).AttackerKnows trN at h2
    rw [unprojTerm_kemEncap, unprojTerm_kemPk] at h2
    change (unprojTerm cfg af ({ pk := DY.PQKem.kemPk sk, entropy := e } :
      DY.PQKem.SharedSecret.SubF DY.Bytes).pack).AttackerKnows trN
    rw [unprojTerm_kemSS, unprojTerm_kemPk]
    exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemDecap.attackerKnowledge _ trN
      ⟨unprojTerm cfg af sk, _, (kemDecap_eq_some_iff.mpr ⟨unprojTerm cfg af e, rfl, rfl⟩).symm, h1, h2⟩
  · intro sk ct h1 h2
    change (unprojTerm cfg af ({ sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack).AttackerKnows trN
    rw [unprojTerm_kemRej]
    exact DY.Bytes.AttackerKnows.prove DY.PQKem.kemRejKey.attackerKnowledge _ trN ⟨_, _, rfl, h1, h2⟩
  · intro sk h; rw [unprojTerm_vk]; exact DY.Signature.attacker_knows_vk _ trN h
  · intro sk nonce msg h1 h2 h3
    change (unprojTerm cfg af ({ sk, nonce, msg } : DY.Signature.Sign.SubF DY.Bytes).pack).AttackerKnows trN
    rw [unprojTerm_sign]; exact DY.Signature.attacker_knows_sign _ _ _ trN h1 h2 h3
  · intro a p h1 h2
    unfold DY.Spqr.spqrInit; rw [unprojTerm_spqrInit]
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrInit.attackerKnowledge _ trN ⟨_, _, rfl, h1, h2⟩
  · intro a p i h1 h2 h3
    unfold DY.Spqr.spqrChainKey; rw [unprojTerm_spqrChainKey]
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrChainKey.attackerKnowledge _ trN ⟨_, _, _, rfl, h1, h2, h3⟩
  · intro st c h1 h2
    have h0 := congrArg Prod.fst (unprojTerm_spqrSend cfg af st c)
    dsimp only at h0; rw [h0]
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendState.attackerKnowledge _ trN ⟨_, _, rfl, h1, h2⟩
  · intro st c h1 h2
    have h0 := congrArg (fun p => p.2.1) (unprojTerm_spqrSend cfg af st c)
    dsimp only at h0; rw [h0]
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendKey.attackerKnowledge _ trN ⟨_, _, rfl, h1, h2⟩
  · intro st c h1 h2
    have h0 := congrArg (fun p => p.2.2) (unprojTerm_spqrSend cfg af st c)
    dsimp only at h0; rw [h0]
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendMsg.attackerKnowledge _ trN ⟨_, _, rfl, h1, h2⟩
  · intro st m i r hrecv h1 h2
    have hrecv' : DY.Spqr.spqrRecv (unprojTerm cfg af st) (unprojTerm cfg af m) i =
        some (unprojTerm cfg af r.1, unprojTerm cfg af r.2) := by
      rw [← unprojTerm_spqrRecv, hrecv]; rfl
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvState.attackerKnowledge _ trN
      ⟨_, _, i, _, hrecv', rfl, h1, h2⟩
  · intro st m i r hrecv h1 h2
    have hrecv' : DY.Spqr.spqrRecv (unprojTerm cfg af st) (unprojTerm cfg af m) i =
        some (unprojTerm cfg af r.1, unprojTerm cfg af r.2) := by
      rw [← unprojTerm_spqrRecv, hrecv]; rfl
    exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvKey.attackerKnowledge _ trN
      ⟨_, _, i, _, hrecv', rfl, h1, h2⟩
  · intro x h
    rw [unprojTerm_spqrInit] at h
    exact ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inl ⟨_, h, Or.inl rfl⟩),
           DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inl ⟨_, h, Or.inr rfl⟩)⟩
  · intro x h
    rw [unprojTerm_spqrSendSt] at h
    exact ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inr (Or.inl ⟨_, h, Or.inl rfl⟩)),
           DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inr (Or.inl ⟨_, h, Or.inr rfl⟩))⟩
  · intro x h
    rw [unprojTerm_spqrRecvSt] at h
    exact ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inr (Or.inr ⟨_, h, Or.inl rfl⟩)),
           DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ trN (Or.inr (Or.inr ⟨_, h, Or.inr rfl⟩))⟩
  · intro x h1 h2 h3
    rw [unprojTerm_trWire]
    exact DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ trN h1 h2 h3
  · intro x h
    rw [unprojTerm_trWire] at h
    exact DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ trN h

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg
