/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr  -- proof-setup: allow-public-import KSerI / spqrChainAddEpochDomSer appear in exported smallness lemmas
public import Computational.Proofs.WordRAM.Native.PqQuerySer  -- proof-setup: allow-public-import SmallP appears in exported smallness lemmas
import ProofLib.Solvers

/-!
# `SmallP` for the constant-free `KSerI` serializers (#22)

**Not trusted.** Proof-side only. Proves `KSmall N` closure under all `KSerI` combinators and
derives `sp_spqrChainAddEpochDomSer`.
-/

public section

set_option autoImplicit false

open MainSecurity (RAMInstr)
open ReductionDsl (Sig Ty)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rD rI rN rONE rT rWR rX rZ)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (iteC)
open Computational.Proofs.WordRAM.Native.PqQuerySer (sp_iteC sp_loopC)
open Computational.Proofs.WordRAM.Native.SessQuerySer (tyFlat)
open Computational.Proofs.WordRAM.Session.OuterDFNativeKitSpqr (KSerI blobBodyK blobLenK kFlatSer
  kserBase kserBool kserListInner kserListOuter kserNat kserOpt kserPrefixed kserProd kserSum
  kserUnit listBodyK listBodyK_length listCodeK natBodyK natBodyK_length navCodeK preK putBitK
  putBitK_length rdBitK spqrChainAddEpochDomSer spqrChainKSer spqrDirKSer spqrEpochLinkKSer tailK
  wrBlobK wrConstK wrConstK_length wrConstSeqK wrNatK zeroArmK)

namespace Computational.Proofs.WordRAM.Session.KSerSmall

/-! ### §1 Primitive constant-free writers -/

theorem sp_putBitK {N w o : Nat} (hw : w ≤ N) (lenR : Fin numRegs) (ho : o + 19 ≤ N) :
    SmallP N (putBitK w lenR o) := by
  rw [putBitK, smallP_append, smallP_append]
  exact ⟨by simp [preK, SmallP, SmallF]; bound_solve,
    sp_iteC (lE := 0) (lT := 5) rfl rfl (by bound_solve) trivial
      (by simp [zeroArmK, SmallP, SmallF]; bound_solve),
    by simp [tailK, SmallP, SmallF]; bound_solve⟩

theorem sp_wrConstK {N w o : Nat} (hw : w ≤ N) (lenR : Fin numRegs) (b : Bool)
    (ho : o + 20 ≤ N) : SmallP N (wrConstK w lenR b o) :=
  ⟨by cases b <;> (simp [SmallF]; try bound_solve), sp_putBitK hw lenR (by bound_solve)⟩

theorem sp_wrConstSeqK {N w : Nat} (hw : w ≤ N) (lenR : Fin numRegs) :
    ∀ (bs : List Bool) (o : Nat), o + 20 * bs.length ≤ N → SmallP N (wrConstSeqK w lenR bs o)
  | [], _, _ => trivial
  | b :: bs, o, ho => by
      simp only [List.length_cons] at ho; simp only [wrConstSeqK, smallP_append]
      exact ⟨sp_wrConstK hw lenR b (by bound_solve), sp_wrConstSeqK hw lenR bs (o + 20) (by bound_solve)⟩

theorem sp_navCodeK {N : Nat} (h1 : 1 ≤ N) (π : List Bool) : SmallP N (navCodeK π) := by
  refine ⟨trivial, ?_⟩
  induction π with
  | nil => trivial
  | cons b _ ih =>
      rw [List.flatMap_cons, smallP_append]
      cases b
      · exact ⟨⟨trivial, trivial⟩, ih⟩
      · exact ⟨⟨h1, trivial, trivial, trivial⟩, ih⟩

theorem sp_wrNatK {N w o : Nat} (hw : w ≤ N) (lenR : Fin numRegs) (ho : o + 86 ≤ N) :
    SmallP N (wrNatK w lenR o) := by
  refine ⟨by simp [SmallF], ?_⟩; rw [smallP_append, smallP_append]
  refine ⟨sp_loopC (natBodyK_length w lenR _) (by bound_solve) ?_,
    sp_wrConstK hw lenR false (by bound_solve), sp_wrConstK hw lenR false (by bound_solve)⟩
  simp only [natBodyK, smallP_append]
  exact ⟨sp_wrConstK hw lenR true (by bound_solve), by simp [SmallP, SmallF]; bound_solve,
    sp_putBitK hw lenR (by bound_solve), by simp [SmallP, SmallF]; bound_solve⟩

theorem sp_wrBlobK {N w o : Nat} (hw : w ≤ N) (lenR : Fin numRegs) (ho : o + 40 ≤ N) :
    SmallP N (wrBlobK w lenR o) := by
  have hb : ∀ o', (blobBodyK w lenR o').length = 32 := fun _ => by
    simp [blobBodyK, rdBitK, blobLenK, putBitK_length]
  rw [wrBlobK, smallP_append]
  refine ⟨by simp [blobLenK, SmallP, SmallF]; bound_solve, sp_loopC (hb _) (by bound_solve) ?_⟩
  simp only [blobBodyK, smallP_append]
  exact ⟨by simp [rdBitK, SmallP, SmallF]; bound_solve, sp_putBitK hw lenR (by bound_solve),
    by simp [blobLenK, SmallP, SmallF]; bound_solve⟩

/-! ### §2 `KSmall` and its closure under the `KSerI` combinators -/

section Closure

variable {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {lenR : Fin numRegs}

private def KSmall {lvl : Nat} {t : Ty S} {π : List Bool} (N : Nat)
    (A : KSerI lvl w enc lenR t π) : Prop :=
  ∀ o, o + A.len ≤ N → SmallP N (A.code o)

private theorem kSmall_prefixed {N lvl : Nat} (hw : w ≤ N) {t : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val) (pre : List Bool) {A : KSerI lvl w enc lenR t π}
    (hA : KSmall N A) : KSmall N (kserPrefixed h13 pre A) := fun o ho => by
  change o + (20 * pre.length + A.len) ≤ N at ho
  change SmallP N (wrConstSeqK w lenR pre o ++ A.code (o + 20 * pre.length))
  rw [smallP_append]; exact ⟨sp_wrConstSeqK hw lenR pre o (by bound_solve), hA _ (by bound_solve)⟩

private theorem kSmall_prod {N lvl : Nat} {t u : Ty S} {π : List Bool} (h13 : 13 ≤ lenR.val)
    {A : KSerI lvl w enc lenR t (π ++ [false])} {B : KSerI lvl w enc lenR u (π ++ [true])}
    (hA : KSmall N A) (hB : KSmall N B) : KSmall N (kserProd h13 A B) := fun o ho => by
  change o + (A.len + B.len) ≤ N at ho; change SmallP N (A.code o ++ B.code (o + A.len))
  rw [smallP_append]; exact ⟨hA o (by bound_solve), hB _ (by bound_solve)⟩

private theorem kSmall_opt {N lvl : Nat} (hw : w ≤ N) {t : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val) {A : KSerI lvl w enc lenR t (π ++ [false])} (hA : KSmall N A) :
    KSmall N (kserOpt h13 A) := fun o ho => by
  change o + ((navCodeK π).length + (1 + ((20 + A.len) + 2 + 20))) ≤ N at ho
  change SmallP N (navCodeK π ++ (.const rD 0 :: iteC (.eq rX rD) (o + (navCodeK π).length + 1)
      (fun o' => wrConstK w lenR true o' ++ A.code (o' + 20)) (fun o' => wrConstK w lenR false o')))
  rw [smallP_append]
  refine ⟨sp_navCodeK (by bound_solve) π, by simp [SmallF],
    sp_iteC (lE := 20 + A.len) (lT := 20) (by simp [wrConstK_length, A.code_length])
      (wrConstK_length _ _ _ _) (by bound_solve) ?_ (sp_wrConstK hw lenR false (by bound_solve))⟩
  rw [smallP_append]; exact ⟨sp_wrConstK hw lenR true (by bound_solve), hA _ (by bound_solve)⟩

private theorem kSmall_sum {N lvl : Nat} (hw : w ≤ N) {t u : Ty S} {π : List Bool}
    (h13 : 13 ≤ lenR.val) {A : KSerI lvl w enc lenR t (π ++ [true])}
    {B : KSerI lvl w enc lenR u (π ++ [true])} (hA : KSmall N A) (hB : KSmall N B) :
    KSmall N (kserSum h13 A B) := fun o ho => by
  change o + ((navCodeK π).length + (2 + ((20 + B.len) + 2 + (20 + A.len)))) ≤ N at ho
  change SmallP N (navCodeK π ++ ([.load rT rX, .const rD 0] ++
      iteC (.eq rT rD) (o + (navCodeK π).length + 2)
        (fun o' => wrConstK w lenR true o' ++ B.code (o' + 20))
        (fun o' => wrConstK w lenR false o' ++ A.code (o' + 20))))
  rw [smallP_append, smallP_append]
  refine ⟨sp_navCodeK (by bound_solve) π, by simp [SmallP, SmallF],
    sp_iteC (lE := 20 + B.len) (lT := 20 + A.len) (by simp [wrConstK_length, B.code_length])
      (by simp [wrConstK_length, A.code_length]) (by bound_solve) ?_ ?_⟩
  · rw [smallP_append]; exact ⟨sp_wrConstK hw lenR true (by bound_solve), hB _ (by bound_solve)⟩
  · rw [smallP_append]; exact ⟨sp_wrConstK hw lenR false (by bound_solve), hA _ (by bound_solve)⟩

private theorem sp_listCodeK {N lvlIn : Nat} (hw : w ≤ N) {t : Ty S} (sR sRem : Fin numRegs)
    {E : KSerI lvlIn w enc lenR t [false]} (hE : KSmall N E) (π : List Bool) (o : Nat)
    (ho : o + ((navCodeK π).length + E.len + 54) ≤ N) :
    SmallP N (listCodeK w lenR sR sRem E π o) := by
  simp only [listCodeK, smallP_append]
  refine ⟨sp_navCodeK (by bound_solve) π, by simp [SmallP, SmallF]; bound_solve,
    sp_loopC (listBodyK_length w lenR sRem E _) (by bound_solve) ?_,
    sp_wrConstK hw lenR false (by bound_solve), trivial, trivial⟩
  simp only [listBodyK, smallP_append]
  exact ⟨sp_wrConstK hw lenR true (by bound_solve), hE _ (by bound_solve),
    by simp [SmallP, SmallF]; bound_solve⟩

private theorem kSmall_flat {N : Nat} (hw : w ≤ N) (h13 : 13 ≤ lenR.val) :
    ∀ (t : Ty S) (h : tyFlat t = true) (π : List Bool),
      KSmall N (kFlatSer (w := w) (enc := enc) h13 t h π)
  | .base _, _, π => fun o ho => by
      change o + ((navCodeK π).length + 41) ≤ N at ho
      change SmallP N (navCodeK π ++ (.copy rN rX :: wrBlobK w lenR (o + (navCodeK π).length + 1)))
      rw [smallP_append]; exact ⟨sp_navCodeK (by bound_solve) π, trivial, sp_wrBlobK hw lenR (by bound_solve)⟩
  | .unit, _, _ => fun _ _ => trivial
  | .bool, _, π => fun o ho => by
      change o + ((navCodeK π).length + 20) ≤ N at ho
      change SmallP N (navCodeK π ++ (.copy rT rX :: putBitK w lenR (o + (navCodeK π).length + 1)))
      rw [smallP_append]; exact ⟨sp_navCodeK (by bound_solve) π, trivial, sp_putBitK hw lenR (by bound_solve)⟩
  | .nat, _, π => fun o ho => by
      change o + ((navCodeK π).length + 87) ≤ N at ho
      change SmallP N (navCodeK π ++ (.copy rN rX :: wrNatK w lenR (o + (navCodeK π).length + 1)))
      rw [smallP_append]; exact ⟨sp_navCodeK (by bound_solve) π, trivial, sp_wrNatK hw lenR (by bound_solve)⟩
  | .opt t, h, π => kSmall_opt hw h13 (kSmall_flat hw h13 t h (π ++ [false]))
  | .prod t u, h, π => kSmall_prod h13
      (kSmall_flat hw h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [false]))
      (kSmall_flat hw h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .sum t u, h, π => kSmall_sum hw h13
      (kSmall_flat hw h13 t (Bool.and_eq_true_iff.1 h).1 (π ++ [true]))
      (kSmall_flat hw h13 u (Bool.and_eq_true_iff.1 h).2 (π ++ [true]))
  | .list _, h, _ | .tbl _, h, _ => Bool.noConfusion h

private theorem kSmall_liftLvl {N l1 l2 : Nat} (hle : l1 ≤ l2) {t : Ty S} {π : List Bool}
    {A : KSerI l1 w enc lenR t π} (hA : KSmall N A) : KSmall N (A.liftLvl hle) := hA

private theorem sp_toNSerI {N lvl : Nat} (hw : w ≤ N) (h1 : 1 ≤ N) (hl : lvl ≤ 2) {t : Ty S}
    {π : List Bool} (h13 : 13 ≤ lenR.val) {A : KSerI lvl w enc lenR t π} (hA : KSmall N A)
    (o : Nat) (ho : o + (A.toNSerI hl h13).len ≤ N) : SmallP N ((A.toNSerI hl h13).code o) := by
  change o + (A.len + 3) ≤ N at ho
  change SmallP N (A.code o ++ [.const rONE 1, .const rZ 0, .const rWR w])
  rw [smallP_append]; exact ⟨hA o (by bound_solve), by simp [SmallP, SmallF]; bound_solve⟩

end Closure

/-! ### §3 The `.spqrChainAddEpoch` query serializer -/

/-- **`SmallP N` for the `.spqrChainAddEpoch` query serializer** (`w ≤ N`, `1 ≤ N`). -/
theorem sp_spqrChainAddEpochDomSer {ℓ : ℕ} {Pt : Type} [MainSecurity.BitCodec Pt]
    {N w : Nat} (hw : w ≤ N) (h1 : 1 ≤ N) {lenR : Fin numRegs} (h13 : 13 ≤ lenR.val)
    (pre : List Bool) (o : Nat)
    (ho : o + (spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).len ≤ N) :
    SmallP N ((spqrChainAddEpochDomSer (ℓ := ℓ) (Pt := Pt) w h13 pre).code o) := by
  have hDir : ∀ π, KSmall N (spqrDirKSer (ℓ := ℓ) (Pt := Pt) w h13 π) := fun _ =>
    kSmall_prod h13 (kSmall_liftLvl _ (kSmall_flat hw h13 _ _ _))
      (kSmall_prod h13 (kSmall_liftLvl _ (kSmall_flat hw h13 _ _ _))
        (kSmall_prod h13 (fun o' ho' => sp_listCodeK hw rWR rI (kSmall_flat hw h13 _ _ _) _ o' ho')
          (kSmall_liftLvl _ (kSmall_flat hw h13 _ _ _))))
  have hChain : ∀ π, KSmall N (spqrChainKSer (ℓ := ℓ) (Pt := Pt) w h13 π) := fun _ =>
    kSmall_prod h13 (kSmall_liftLvl _ (kSmall_flat hw h13 _ _ _))
      (kSmall_prod h13 (kSmall_liftLvl _ (kSmall_flat hw h13 _ _ _))
        (kSmall_prod h13 (fun o' ho' => sp_listCodeK hw rONE rZ
            (kSmall_prod h13 (kSmall_opt hw h13 (hDir _)) (kSmall_opt hw h13 (hDir _))) _ o' ho')
          (kSmall_liftLvl _ (kSmall_flat hw h13 _ _ _))))
  exact sp_toNSerI hw h1 le_rfl h13
    (kSmall_prefixed hw h13 _ (kSmall_prod h13 (hChain _) (kSmall_liftLvl _ (kSmall_flat hw h13 _ _ _)))) o ho

end Computational.Proofs.WordRAM.Session.KSerSmall
