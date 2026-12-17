/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvMemoCombinators
import BugInjection.Proofs.Spec.Common.RealDagTermKit
import DY.Bytes.Basic
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase

/-!
# Per-Constructor `TermAtFor` and Opaque-Symbol `SafeMemoFor` Lemmas (`RecvMemoTermAt.lean`)

Provides compositional `TermAtFor` rules for all 11 `DagOp` constructors under any
`RealPrimsMatch interp` (`real = true`), opaque-node wrappers valid for all
`S : OpaqueSymbolSemantics`, `eq_of_fast`, and `safeMemoFor_trState_of_noAiSuffix`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoTermAt

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.TripleRatchet (TRState)
open DY.Libsignal.Composed.Refinement
  (OpaqueSymbolSemantics Ghost ofByteArray gamma' gamma assumedInjective)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm
  (tRnd tLit tCat tDhPk tKdf tSym tTr8 tKemEnc tKemSS tSSendSt tSSendM tTrW)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval (beqBareOptFast beqBareOptFast_true)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (ai_lit_pack_eq ai_concat_eq ai_trWire_pack_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberCt0_length)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (hmacSha256Fast gamma'_literalToBytes gamma_concat interp_x25519Dh_real x25519DhBytesFast)
open Symbolic.BugInjection.Proofs.Common.RealDagTermKit
  (DagAt literalToBytes_eq_litOf interp_kyberEncaps_row0 gamma'_litOf_eq gamma'_plaintext_eq
   dagAt_litOf dagAt_rand dagAt_concat dagAt_dhPk_real dagAt_dh_dhPk_interp dagAt_kdf_real
   dagAt_trunc8 dagAt_symEncPt_real dagAt_trWire dagAt_kemEncap_interp dagAt_kemSS_interp
   memoP_randTerm_zero memoP_plaintext opaque_kemPk opaque_spqrInit memoP_spqrSendState
   opaque_spqrSendMsg opaque_spqrChainKey memoP_lit_of memoP_concat_of memoP_mem_bool_of
   memoP_mem_slowNat_of memoP_mem_slowString_of memoP_mem_uint32_small_of
   memoP_recvTailTerm_0_1_of memoP_concatPrefixes_strict_of memoP_serialize_local_pqxdh_of
   memoP_trState_of_anchor)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0 (dhAesPt0)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagDefs (dagShape)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagData
  (dagSize opOf bytesOf shapeOf
   zPrkId zCkeyId zWmki2Id zMkeyId zWmki3Id zIvId zFmacId zMacId)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoCombinators
  (realZPrk realZCkey realZMkey realZIv realZFmac realZMac
   bytesOfReal bOfFor bOfFor_eq_bytesOf InterpMode
   dagOpRealBytesOk dagRealNodeOk dagRealNodeOkWith dagRealNodeOk_of_id
   notAnyAiNodeBytes noAiSuffix noStrictAiSuffix
   notAnyAiNodeBytesFor noAiSuffixFor noStrictAiSuffixFor
   notAnyAiNodeBytesFor_of_noAiSuffixFor notAnyAiNodeBytesFor_of_noStrictAiSuffixFor
   SafeEntryFor SafeMemoFor TermAtFor)

section Unsealed
unseal DY.Bytes

theorem eq_of_fast {a b : DY.Bytes} (h : beqBareOptFast 256 a.val b.val = some true) : a = b :=
  Subtype.ext (beqBareOptFast_true 256 a.val b.val h)

theorem literalToBytes_eq_tLit (ba : ByteArray) :
    DY.Literal.literalToBytes ba = tLit (ofByteArray ba) :=
  literalToBytes_eq_litOf ba

private theorem dagRealOpBytesOk_of_id {id : Nat} (hid : id < dagSize) :
    dagOpRealBytesOk bytesOfReal id (opOf id) (bytesOfReal id) = true := by
  have h := dagRealNodeOk_of_id hid; unfold dagRealNodeOk dagRealNodeOkWith at h
  exact ((Bool.and_eq_true _ _).mp h).1

private theorem hmacSha256Fast_length (k m : HwBytes) : (hmacSha256Fast k m).length = 32 := by
  unfold hmacSha256Fast; simp only [forceListBV8_eq, id_eq]; exact length_hmacWith_32 _ k m

private theorem bytesOfReal_tail_ai_length {id : Nat}
    (hge : zPrkId ≤ id) (hlt : id < dagSize) (hai : (opOf id).isAI = true) :
    8 ≤ (bytesOfReal id).length ∧ (bytesOfReal id).length ≤ 32 := by
  unfold zPrkId at hge; unfold dagSize at hlt
  have hcases : id = 173 ∨ id = 174 ∨ id = 175 ∨ id = 176 ∨
      id = 177 ∨ id = 178 ∨ id = 179 ∨ id = 180 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show bytesOfReal 173 = realZPrk by unfold bytesOfReal zPrkId; simp,
        show realZPrk.length = 32 from hmacSha256Fast_length _ _]; omega
  · rw [show bytesOfReal 174 = realZCkey by unfold bytesOfReal zPrkId zCkeyId; simp,
        show realZCkey.length = 32 from hmacSha256Fast_length _ _]; omega
  · rw [show (opOf 175).isAI = false by decide] at hai; cases hai
  · rw [show bytesOfReal 176 = realZMkey by
          unfold bytesOfReal zPrkId zCkeyId zWmki2Id zMkeyId; simp,
        show realZMkey.length = 32 from hmacSha256Fast_length _ _]; omega
  · rw [show (opOf 177).isAI = false by decide] at hai; cases hai
  · rw [show bytesOfReal 178 = realZIv by
          unfold bytesOfReal zPrkId zCkeyId zWmki2Id zMkeyId zWmki3Id zIvId; simp,
        show realZIv.length = 32 from hmacSha256Fast_length _ _]; omega
  · rw [show bytesOfReal 179 = realZFmac by
          unfold bytesOfReal zPrkId zCkeyId zWmki2Id zMkeyId zWmki3Id zIvId zFmacId; simp,
        show realZFmac.length = 32 from hmacSha256Fast_length _ _]; omega
  · rw [show bytesOfReal 180 = realZMac by
          unfold bytesOfReal zPrkId zCkeyId zWmki2Id zMkeyId zWmki3Id zIvId zFmacId zMacId; simp]
    rw [show realZMac.length = 8 by
          unfold realZMac
          rw [List.length_take, show realZFmac.length = 32 from hmacSha256Fast_length _ _]; decide]
    omega

theorem notAnyAiNodeBytesFor_of_lt8 (real : Bool) {bs : HwBytes}
    (h0 : notAnyAiNodeBytes bs = true) (hlen : bs.length < 8) :
    notAnyAiNodeBytesFor real bs = true := by
  rw [notAnyAiNodeBytesFor, List.all_eq_true]; intro id hid
  have hid_lt := List.mem_range.mp hid
  by_cases hlt : id < zPrkId
  · rw [bOfFor_eq_bytesOf real hlt]; exact List.all_eq_true.mp h0 id hid
  · cases hai : (opOf id).isAI
    · simp
    · simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true', beq_eq_false_iff_ne]
      intro heq; have ⟨hge8, _⟩ := bytesOfReal_tail_ai_length (Nat.not_lt.mp hlt) hid_lt hai
      have hl := congrArg List.length heq; unfold bOfFor at hl; omega

theorem noStrictAiSuffixFor_of_ge32 (real : Bool) {sfx : HwBytes}
    (h0 : noStrictAiSuffix sfx = true) (hlen : 32 ≤ sfx.length) :
    noStrictAiSuffixFor real sfx = true := by
  rw [noStrictAiSuffixFor, List.all_eq_true]; intro id hid
  have hid_lt := List.mem_range.mp hid
  by_cases hlt : id < zPrkId
  · rw [bOfFor_eq_bytesOf real hlt]; exact List.all_eq_true.mp h0 id hid
  · cases hai : (opOf id).isAI
    · simp
    · have ⟨_, hle32⟩ := bytesOfReal_tail_ai_length (Nat.not_lt.mp hlt) hid_lt hai
      have hnotlt : ¬ (sfx.length < (bOfFor real id).length) := by unfold bOfFor; omega
      simp [hnotlt]

theorem noAiSuffixFor_of_gt32 (real : Bool) {sfx : HwBytes}
    (h0 : noAiSuffix sfx = true) (hlen : 32 < sfx.length) :
    noAiSuffixFor real sfx = true := by
  rw [noAiSuffixFor, List.all_eq_true]; intro id hid
  have hid_lt := List.mem_range.mp hid
  by_cases hlt : id < zPrkId
  · rw [bOfFor_eq_bytesOf real hlt]; exact List.all_eq_true.mp h0 id hid
  · cases hai : (opOf id).isAI
    · simp
    · have ⟨_, hle32⟩ := bytesOfReal_tail_ai_length (Nat.not_lt.mp hlt) hid_lt hai
      have hnotle : ¬ (sfx.length ≤ (bOfFor real id).length) := by unfold bOfFor; omega
      simp [hnotle]

theorem safeMemoFor_randTerm_zero {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} (ts : Nat) :
    SafeMemoFor real interp S g pts (tRnd ts 0) :=
  memoP_randTerm_zero ts

theorem gamma'_plaintext_eq_for {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ts : Nat} (hg : g.σ ts 32 = dhAesPt0) :
    gamma' interp S g (tRnd ts 32) =
      { bytes := dhAesPt0, shape := tRnd ts 32, memo := [(tRnd ts 32, tRnd ts 32, dhAesPt0)] } :=
  gamma'_plaintext_eq hg

theorem safeMemoFor_plaintext {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {ts : Nat} (hmem : tRnd ts 32 ∈ pts) (hg : g.σ ts 32 = dhAesPt0) :
    SafeMemoFor real interp S g pts (tRnd ts 32) :=
  memoP_plaintext hg (Or.inl ⟨hmem, rfl⟩)

theorem gamma'_tLit_eq_for {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} (bs : HwBytes) :
    gamma' interp S g (tLit bs) =
      { bytes := bs, shape := tLit bs, memo := [(tLit bs, tLit bs, bs)] } :=
  gamma'_litOf_eq interp S g bs

private theorem mkSelf {real : Bool} {pts : List DY.Bytes} {id : Nat} {t : DY.Bytes}
    (hid : id < dagSize) (hai : assumedInjective t = true → (opOf id).isAI = true) :
    SafeEntryFor real pts (t, shapeOf id, bOfFor real id) :=
  Or.inr (Or.inr ⟨id, hid, rfl, rfl, hai⟩)

theorem termAtFor_lit {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id : Nat} {bs : HwBytes}
    (hop : opOf id = .lit bs := by decide) (hid : id < dagSize := by decide) :
    TermAtFor real interp S g pts (tLit bs) id := by
  have hok : bs = bOfFor real id := by
    have h := dagRealOpBytesOk_of_id hid; rw [hop] at h; simpa [dagOpRealBytesOk, bOfFor] using h
  have hsh : tLit bs = shapeOf id := by conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop]
  exact ⟨hid, dagAt_litOf hok hsh (mkSelf hid fun h => by cases h.symm.trans (ai_lit_pack_eq _))⟩

theorem termAtFor_litByteArray {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id : Nat} {ba : ByteArray} {bs : HwBytes} (hba : ofByteArray ba = bs)
    (hop : opOf id = .lit bs := by decide) (hid : id < dagSize := by decide) :
    TermAtFor real interp S g pts (DY.Literal.literalToBytes ba) id := by
  rw [literalToBytes_eq_tLit, hba]; exact termAtFor_lit hop hid

theorem termAtFor_rand {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id ts sz : Nat} (hop : opOf id = .rand ts sz := by decide) (hid : id < dagSize := by decide)
    (hg : g.σ ts sz = bOfFor real id) : TermAtFor real interp S g pts (tRnd ts sz) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, decide_eq_true_eq] at hok
  exact ⟨hid, dagAt_rand (Nat.ne_of_gt hok) hg (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop]); rfl)
    (mkSelf hid fun _ => by rw [hop]; rfl)⟩

theorem termAtFor_concat {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id l r : Nat} {tl tr : DY.Bytes}
    (hop : opOf id = .concat l r := by decide) (hid : id < dagSize := by decide)
    (hl : TermAtFor real interp S g pts tl l) (hr : TermAtFor real interp S g pts tr r) :
    TermAtFor real interp S g pts (tCat tl tr) id := by
  obtain ⟨⟨hlt, hrt⟩, hb_eq⟩ : (l < id ∧ r < id) ∧ bOfFor real l ++ bOfFor real r = bOfFor real id := by
    have h := dagRealOpBytesOk_of_id hid; rw [hop] at h; simpa [dagOpRealBytesOk, bOfFor] using h
  exact ⟨hid, dagAt_concat hl.2 hr.2 hb_eq
    (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hlt, hrt]); rfl)
    (mkSelf hid fun h => by rw [ai_concat_eq] at h; cases h)⟩

theorem termAtFor_dhPk {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id sk : Nat} {tsk : DY.Bytes} (hI : InterpMode real interp)
    (hop : opOf id = .dhPk sk := by decide) (hid : id < dagSize := by decide)
    (hsk : TermAtFor real interp S g pts tsk sk) : TermAtFor real interp S g pts (tDhPk tsk) id := by
  cases real
  · cases hI
  · simp only [InterpMode, ↓reduceIte] at hI
    have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
    simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    exact ⟨hid, dagAt_dhPk_real hI hsk.2 (Nat.beq_eq.mp hok.1.2) hok.2
      (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hok.1.1]); rfl)
      (mkSelf hid fun _ => by rw [hop]; rfl)⟩

theorem shapeOf_rand {id ts sz : Nat} (hop : opOf id = .rand ts sz := by decide) :
    tRnd ts sz = shapeOf id := by unfold shapeOf; rw [dagShape]; simp [hop]

theorem termAtFor_dh_dhPk {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id pk1 sk1 pk2 sk2 : Nat} {tsk1 tsk2 : DY.Bytes} (hI : InterpMode real interp)
    (hop : opOf id = .dh pk1 sk2 := by decide) (hid : id < dagSize := by decide)
    (hcomm_real : real = true →
      (bytesOfReal sk1).length = 32 ∧ (bytesOfReal pk2).length = 32 ∧
      x25519DhBytesFast (bytesOfReal sk1) (bytesOfReal pk2) = bytesOfReal id)
    (hsh1 : tsk1 = shapeOf sk1 := by rfl) (hsh2 : tsk2 = shapeOf sk2 := by rfl)
    (hsk1 : TermAtFor real interp S g pts tsk1 sk1)
    (hpk1 : TermAtFor real interp S g pts (DY.DiffieHellman.dhPk tsk1) pk1)
    (hsk2 : TermAtFor real interp S g pts tsk2 sk2)
    (hpk2 : TermAtFor real interp S g pts (DY.DiffieHellman.dhPk tsk2) pk2) :
    TermAtFor real interp S g pts (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2) id := by
  cases real
  · cases hI
  · simp only [InterpMode, ↓reduceIte] at hI
    have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
    simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hpk1_lt, hsk2_lt⟩, hsk2_len⟩, hpk1_len⟩, hb_eq1⟩ := hok
    obtain ⟨hsk1_len, hpk2_len, heq21⟩ := hcomm_real rfl
    have hs1' : DagAt interp S g (SafeEntryFor true pts) (bOfFor true sk1) tsk1 tsk1 :=
      ⟨hsk1.2.1, hsk1.2.2.1.trans hsh1.symm, hsk1.2.2.2⟩
    have hs2' : DagAt interp S g (SafeEntryFor true pts) (bOfFor true sk2) tsk2 tsk2 :=
      ⟨hsk2.2.1, hsk2.2.2.1.trans hsh2.symm, hsk2.2.2.2⟩
    have hp1' : DagAt interp S g (SafeEntryFor true pts) (bOfFor true pk1)
        (DY.DiffieHellman.dhPk tsk1) (DY.DiffieHellman.dhPk tsk1) :=
      ⟨hpk1.2.1,
       (dagAt_dhPk_real (P := fun _ => True) hI
         ⟨hsk1.2.1, hsk1.2.2.1.trans hsh1.symm, fun _ _ => trivial⟩ hsk1_len rfl rfl trivial).2.1,
       hpk1.2.2.2⟩
    have hp2' : DagAt interp S g (SafeEntryFor true pts) (bOfFor true pk2)
        (DY.DiffieHellman.dhPk tsk2) (DY.DiffieHellman.dhPk tsk2) :=
      ⟨hpk2.2.1,
       (dagAt_dhPk_real (P := fun _ => True) hI
         ⟨hsk2.2.1, hsk2.2.2.1.trans hsh2.symm, fun _ _ => trivial⟩
         (Nat.beq_eq.mp hsk2_len) rfl rfl trivial).2.1,
       hpk2.2.2.2⟩
    have hsh_id : DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2 = shapeOf id := by
      have hraw : shapeOf id = DY.DiffieHellman.dh (shapeOf pk1) (shapeOf sk2) := by
        unfold shapeOf; rw [dagShape]; simp [hop, hpk1_lt, hsk2_lt]
      rw [hraw, hpk1.2.2.1.symm.trans hp1'.2.1, ← hsh2]
    exact ⟨hid, dagAt_dh_dhPk_interp hs1' hp1' hs2' hp2'
      (by unfold bOfFor; rw [interp_x25519Dh_real hI (Nat.beq_eq.mp hsk2_len) (Nat.beq_eq.mp hpk1_len), hb_eq1])
      (by unfold bOfFor; rw [interp_x25519Dh_real hI hsk1_len hpk2_len, heq21])
      hsh_id (mkSelf hid fun _ => by rw [hop]; rfl)⟩

theorem termAtFor_kdf {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id salt ikm : Nat} {tsalt tikm : DY.Bytes} (hI : InterpMode real interp)
    (hop : opOf id = .kdf salt ikm := by decide) (hid : id < dagSize := by decide)
    (hsalt : TermAtFor real interp S g pts tsalt salt) (hikm : TermAtFor real interp S g pts tikm ikm) :
    TermAtFor real interp S g pts (tKdf tsalt tikm) id := by
  cases real
  · cases hI
  · simp only [InterpMode, ↓reduceIte] at hI
    have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
    simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    exact ⟨hid, dagAt_kdf_real hI hsalt.2 hikm.2 hok.2
      (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hok.1.1, hok.1.2]); rfl)
      (mkSelf hid fun _ => by rw [hop]; rfl)⟩

theorem termAtFor_trunc8 {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id inp : Nat} {tinp : DY.Bytes}
    (hop : opOf id = .trunc8 inp := by decide) (hid : id < dagSize := by decide)
    (hinp : TermAtFor real interp S g pts tinp inp) : TermAtFor real interp S g pts (tTr8 tinp) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  exact ⟨hid, dagAt_trunc8 hinp.2 hok.2
    (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hok.1]); rfl)
    (mkSelf hid fun _ => by rw [hop]; rfl)⟩

theorem termAtFor_symEncPt {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id key iv ts : Nat} {tkey tiv : DY.Bytes} (hI : InterpMode real interp)
    (hop : opOf id = .symEncPt key iv ts dhAesPt0 := by decide) (hid : id < dagSize := by decide)
    (hkey : TermAtFor real interp S g pts tkey key) (hiv : TermAtFor real interp S g pts tiv iv)
    (hpt_mem : tRnd ts 32 ∈ pts) (hg_pt : g.σ ts 32 = dhAesPt0) :
    TermAtFor real interp S g pts (tSym tkey tiv (tRnd ts 32)) id := by
  cases real
  · cases hI
  · simp only [InterpMode, ↓reduceIte] at hI
    have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
    simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    exact ⟨hid, dagAt_symEncPt_real hI hkey.2 hiv.2 (Nat.beq_eq.mp hok.1.1.2) hok.1.2 hg_pt
      (safeMemoFor_plaintext hpt_mem hg_pt) hok.2
      (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hok.1.1.1.1, hok.1.1.1.2]); rfl)
      (mkSelf hid fun _ => by rw [hop]; rfl)⟩

theorem termAtFor_trWire {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id : Nat} {ver : UInt8} {rk : Nat} {cnt prev : UInt32} {ct pq : Nat} {addr : HwBytes}
    {trk tct tpq : DY.Bytes}
    (hop : opOf id = .trWire ver rk cnt prev ct pq addr := by decide) (hid : id < dagSize := by decide)
    (hrk : TermAtFor real interp S g pts trk rk) (hct : TermAtFor real interp S g pts tct ct)
    (hpq : TermAtFor real interp S g pts tpq pq)
    (haddr : g.addr (tTrW ver trk cnt prev tct tpq DY.TrWire.canonicalVariation) = addr) :
    TermAtFor real interp S g pts (tTrW ver trk cnt prev tct tpq DY.TrWire.canonicalVariation) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  exact ⟨hid, dagAt_trWire hrk.2 hct.2 hpq.2 haddr hok.2
    (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hok.1.1.1, hok.1.1.2, hok.1.2]); rfl)
    (mkSelf hid fun h => by cases h.symm.trans (ai_trWire_pack_eq _))⟩

theorem termAtFor_kemEncap {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id pk ent : Nat} {tpk tent : DY.Bytes} (hI : InterpMode real interp)
    (hop : opOf id = .kemEncap pk ent := by decide) (hid : id < dagSize := by decide)
    (hpk : TermAtFor real interp S g pts tpk pk) (hent : TermAtFor real interp S g pts tent ent) :
    TermAtFor real interp S g pts (tKemEnc tpk tent) id := by
  cases real
  · cases hI
  · simp only [InterpMode, ↓reduceIte] at hI
    have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
    simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hpk_lt, hent_lt⟩, hpk_eq⟩, hent_eq⟩, hv_eq⟩ := hok
    exact ⟨hid, dagAt_kemEncap_interp hpk.2 hent.2 (by unfold bOfFor; rw [hent_eq]; decide)
      (by unfold bOfFor; rw [hpk_eq, hent_eq, interp_kyberEncaps_row0 hI, Option.getD_some,
            List.take_left' compKyberCt0_length, hv_eq])
      (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hpk_lt, hent_lt]); rfl)
      (mkSelf hid fun _ => by rw [hop]; rfl)⟩

theorem termAtFor_kemSS {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {id pk ent : Nat} {tpk tent : DY.Bytes} (hI : InterpMode real interp)
    (hop : opOf id = .kemSS pk ent := by decide) (hid : id < dagSize := by decide)
    (hpk : TermAtFor real interp S g pts tpk pk) (hent : TermAtFor real interp S g pts tent ent) :
    TermAtFor real interp S g pts (tKemSS tpk tent) id := by
  cases real
  · cases hI
  · simp only [InterpMode, ↓reduceIte] at hI
    have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
    simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hpk_lt, hent_lt⟩, hpk_eq⟩, hent_eq⟩, hv_eq⟩ := hok
    exact ⟨hid, dagAt_kemSS_interp hpk.2 hent.2 (by unfold bOfFor; rw [hent_eq]; decide)
      (by unfold bOfFor; rw [hpk_eq, hent_eq, interp_kyberEncaps_row0 hI, Option.getD_some,
            ← compKyberCt0_length, List.drop_left, hv_eq])
      (by (conv_rhs => unfold shapeOf; rw [dagShape]; simp [hop, hpk_lt, hent_lt]); rfl)
      (mkSelf hid fun _ => by rw [hop]; rfl)⟩

/-! ## Opaque-Node `TermAtFor` & `SafeMemoFor` Wrappers -/

theorem termAtFor_of_opaque_pinned {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {t : DY.Bytes} {id : Nat} {bs : HwBytes}
    (hop : opOf id = .lit bs := by decide) (hid : id < dagSize := by decide)
    (hsh_lit : (gamma' interp S g t).shape = tLit (gamma interp S g t))
    (hgam : gamma interp S g t = bOfFor real id)
    (hmemo : SafeMemoFor real interp S g pts t) : TermAtFor real interp S g pts t id := by
  have hok : bs = bOfFor real id := by
    have h := dagRealOpBytesOk_of_id hid; rw [hop] at h; simpa [dagOpRealBytesOk, bOfFor] using h
  exact ⟨hid, hgam, by rw [hsh_lit, hgam, ← hok]; unfold shapeOf; rw [dagShape]; simp [hop], hmemo⟩

theorem opaqueFor_kemPk {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {sk : DY.Bytes} (hsk : SafeMemoFor real interp S g pts sk) :
    (gamma' interp S g (DY.PQKem.kemPk sk)).shape = tLit (gamma interp S g (DY.PQKem.kemPk sk)) ∧
    SafeMemoFor real interp S g pts (DY.PQKem.kemPk sk) :=
  let h := opaque_kemPk hsk; ⟨h.1, h.2.1⟩

theorem safeMemoFor_spqrInit {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {a p : DY.Bytes} (ha : SafeMemoFor real interp S g pts a) (hp : SafeMemoFor real interp S g pts p) :
    SafeMemoFor real interp S g pts (DY.Spqr.spqrInit a p) :=
  (opaque_spqrInit ha hp).1

theorem safeMemoFor_spqrSendState {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {st c : DY.Bytes} (hst : SafeMemoFor real interp S g pts st) (hc : SafeMemoFor real interp S g pts c) :
    SafeMemoFor real interp S g pts (tSSendSt st c) :=
  memoP_spqrSendState hst hc

theorem opaqueFor_spqrSendMsg {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {st c : DY.Bytes} (hst : SafeMemoFor real interp S g pts st) (hc : SafeMemoFor real interp S g pts c) :
    (gamma' interp S g (tSSendM st c)).shape = tLit (gamma interp S g (tSSendM st c)) ∧
    SafeMemoFor real interp S g pts (tSSendM st c) :=
  let h := opaque_spqrSendMsg hst hc; ⟨h.1, h.2.1⟩

theorem opaqueFor_spqrChainKey {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {a p idx : DY.Bytes} (ha : SafeMemoFor real interp S g pts a)
    (hp : SafeMemoFor real interp S g pts p) (hidx : SafeMemoFor real interp S g pts idx) :
    (gamma' interp S g (DY.Spqr.spqrChainKey a p idx)).shape =
      tLit (gamma interp S g (DY.Spqr.spqrChainKey a p idx)) ∧
    SafeMemoFor real interp S g pts (DY.Spqr.spqrChainKey a p idx) ∧
    (gamma interp S g (DY.Spqr.spqrChainKey a p idx)).length = 32 :=
  let h := opaque_spqrChainKey ha hp hidx; ⟨h.1, h.2.1, h.2.2.2⟩

/-! ## Non-AI Literal, Concat, and `Comparse` `SafeMemoFor` Helpers -/

theorem gamma_literalToBytes_for {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} (ba : ByteArray) :
    gamma interp S g (DY.Literal.literalToBytes ba) = ofByteArray ba := by
  unfold gamma; rw [gamma'_literalToBytes]; rfl

theorem safeMemoFor_lit_nonAI {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {ba : ByteArray} (hno : notAnyAiNodeBytesFor real (ofByteArray ba) = true) :
    SafeMemoFor real interp S g pts (DY.Literal.literalToBytes ba) :=
  memoP_lit_of (Q := fun bs => notAnyAiNodeBytesFor real bs = true)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩)) hno

theorem gamma_concat_for {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} (tl tr : DY.Bytes) :
    gamma interp S g (tCat tl tr) = gamma interp S g tl ++ gamma interp S g tr :=
  gamma_concat interp S g tl tr

theorem safeMemoFor_concat_nonAI {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} {tl tr : DY.Bytes}
    (hl : SafeMemoFor real interp S g pts tl) (hr : SafeMemoFor real interp S g pts tr)
    (hno : notAnyAiNodeBytesFor real (gamma interp S g tl ++ gamma interp S g tr) = true) :
    SafeMemoFor real interp S g pts (tCat tl tr) :=
  memoP_concat_of (Q := fun bs => notAnyAiNodeBytesFor real bs = true)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩)) hl hr hno

theorem safeMemoFor_bytesLike_empty {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} :
    SafeMemoFor real interp S g pts (_root_.Comparse.BytesLike.empty : DY.Bytes) ∧
    gamma interp S g (_root_.Comparse.BytesLike.empty : DY.Bytes) = [] := by
  change SafeMemoFor real interp S g pts (DY.Literal.literalToBytes .empty) ∧
    gamma interp S g (DY.Literal.literalToBytes .empty) = []
  exact ⟨safeMemoFor_lit_nonAI (notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)),
    by rw [gamma_literalToBytes_for]; rfl⟩

theorem safeMemoFor_mem_bool {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    SafeMemoFor real interp S g pts p ∧ gamma interp S g p = (if b then [1#8] else [0#8]) ∧
    0 < (gamma interp S g p).length :=
  memoP_mem_bool_of (Q := fun bs => notAnyAiNodeBytesFor real bs = true)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))
    (notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide))
    (notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)) b hp

theorem safeMemoFor_mem_slowNat {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} :
    ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      SafeMemoFor real interp S g pts p ∧ 0 < (gamma interp S g p).length :=
  memoP_mem_slowNat_of (Q := fun bs => notAnyAiNodeBytesFor real bs = true)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))
    (notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide))
    (notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide))

theorem safeMemoFor_mem_slowString {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} {str : String}
    (hno : notAnyAiNodeBytesFor real (ofByteArray str.toUTF8) = true)
    (hne : 0 < (ofByteArray str.toUTF8).length) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize str) :
    SafeMemoFor real interp S g pts p ∧ 0 < (gamma interp S g p).length :=
  memoP_mem_slowString_of (Q := fun bs => notAnyAiNodeBytesFor real bs = true)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))
    (notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide))
    (notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)) hno hne hp

def IsU32SmallBytes (u : HwBytes) : Prop :=
  u = [0#8, 0#8, 0#8, 0#8] ∨ u = [0#8, 0#8, 0#8, 1#8] ∨ u = [1#8, 0#8, 0#8, 0#8] ∨
  u = [0#8, 0#8, 0#8, 2#8] ∨ u = [2#8, 0#8, 0#8, 0#8]

theorem safeMemoFor_mem_uint32_small {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {x : UInt32} (hx : x = 0 ∨ x = 1 ∨ x = 2) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x) :
    SafeMemoFor real interp S g pts p ∧ ∃ u : HwBytes, IsU32SmallBytes u ∧ gamma interp S g p = u :=
  memoP_mem_uint32_small_of (Q := fun bs => notAnyAiNodeBytesFor real bs = true)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))
    (fun _ hu => by rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)) hx hp

theorem safeMemoFor_recvTailTerm_0_1 {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} (rk ck : DY.Bytes) :
    let c : DY.Libsignal.TripleRatchet.RecvChain := { ratchetKey := rk, chainKey := ck, index := 0, rIdx := 1 }
    SafeMemoFor real interp S g pts (recvTailTerm c) ∧
    ∃ u : HwBytes, IsU32SmallBytes u ∧ gamma interp S g (recvTailTerm c) = u ++ [1#8, 0#8] :=
  memoP_recvTailTerm_0_1_of (Q := fun bs => notAnyAiNodeBytesFor real bs = true)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))
    (notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide))
    (notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide))
    (notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide))
    (notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide))
    (fun _ hu => by rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide))
    (fun _ hu => by rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      exact notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)) rk ck

theorem safeMemoFor_concatPrefixes_strict {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} (ps : List DY.Bytes) {s : DY.Bytes}
    (hps : ∀ p ∈ ps, SafeMemoFor real interp S g pts p ∧ 0 < (gamma interp S g p).length)
    (hs : SafeMemoFor real interp S g pts s)
    (hstrict : noStrictAiSuffixFor real (gamma interp S g s) = true) :
    SafeMemoFor real interp S g pts (_root_.Comparse.concatPrefixes ps s) ∧
    gamma interp S g s <:+ gamma interp S g (_root_.Comparse.concatPrefixes ps s) :=
  memoP_concatPrefixes_strict_of (Q := fun bs => notAnyAiNodeBytesFor real bs = true)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩)) ps hps hs
    (fun _ hlt hsuf => notAnyAiNodeBytesFor_of_noStrictAiSuffixFor hstrict hlt hsuf)

theorem safeMemoFor_serialize_local_pqxdh {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (ls : DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState)
    (hpart : notAnyAiNodeBytesFor real (ofByteArray ls.participant.toUTF8) = true)
    (hpne : 0 < (ofByteArray ls.participant.toUTF8).length)
    (hsk : SafeMemoFor real interp S g pts ls.state.sk)
    (hstrict : noStrictAiSuffixFor real (gamma interp S g ls.state.sk) = true) :
    SafeMemoFor real interp S g pts (DY.Comparse.serialize ls) :=
  memoP_serialize_local_pqxdh_of (Q := fun bs => notAnyAiNodeBytesFor real bs = true)
    (fun _ h1 h2 => Or.inr (Or.inl ⟨h1, h2⟩))
    (notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide))
    (notAnyAiNodeBytesFor_of_lt8 real (by decide +kernel) (by decide)) ls hpart hpne hsk
    (fun _ hlt hsuf => notAnyAiNodeBytesFor_of_noStrictAiSuffixFor hstrict hlt hsuf)

theorem safeMemoFor_trState_of_noAiSuffix {real : Bool} {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {ls : DY.PersistentLocalState.LocalState TRState}
    (hanc : noAiSuffixFor real
      (gamma interp S g (stateAnchorPair ls).1 ++ gamma interp S g (stateAnchorPair ls).2) = true)
    (hroots : ∀ p ∈ trStateProxyRoots ls, SafeMemoFor real interp S g pts p) :
    SafeMemoFor real interp S g pts (DY.Comparse.serialize ls) :=
  memoP_trState_of_anchor
    (fun _ hinj hsfx => Or.inr (Or.inl ⟨hinj, notAnyAiNodeBytesFor_of_noAiSuffixFor hanc hsfx⟩))
    hroots

end Unsealed

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoTermAt
