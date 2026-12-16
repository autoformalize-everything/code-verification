/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.IPM.CorePkg
import ProofLib.ABI.V2.CAbiArch

/-!
# Polymorphic `[IpmLogic Prop_]` & `(A : CAbiArch Prop_)` IPM Regression Suite (`ProofLib.Testing.PolyIpmTests`)

- **Layer / Role**: Untrusted regression tests (`ProofLib:Testing`, zero ISA-specific imports).
- **Purpose**: Exercises the polymorphic `[IpmLogic Prop_]` fallback in `ProofLib.IPM.{Engine,CoreOps,Dsl,Memory}`
  across the structured `ipm` DSL (`ipm enter`, `ipm intro`, `ipm have`, `ipm update`, `ipm goal`,
  `ipm frame`), `ptsTo_slice`/`ptsTo_merge`, and architecture-polymorphic `(A : CAbiArch Prop_)`
  contracts.
-/

set_option autoImplicit false

namespace ProofLib.Testing.PolyIpmTests

open AtomSep AtomSep.IPM AtomSep.ABI.V2 VDec.IR VDec.V2

/-! ## 1. Polymorphic `{Prop_ : Type} [L : IpmLogic Prop_]` Theorems -/

/-- 1. Basic `ipm enter`, `ipm goal split left`, and `ipm frame` across 3-way AC permutation. -/
theorem poly_comm_assoc {Prop_ : Type} [L : IpmLogic Prop_] (P Q R : Prop_) :
    L.Entails (L.sepConj (L.sepConj P Q) R) (L.sepConj R (L.sepConj Q P)) := by
  ipm enter as [[h1, h2], h3]
  ipm goal split left [h3]
  · ipm goal exact h3
  · ipm frame

/-- 2. Wand introduction, `ipm goal split right`, and `ipm goal exact`. -/
theorem poly_wand_intro_splitR {Prop_ : Type} [L : IpmLogic Prop_] (P Q : Prop_) :
    L.Entails P (L.sepImp Q (L.sepConj Q P)) := by
  ipm enter as hP
  ipm intro hQ
  ipm goal split right [hP]
  · ipm goal exact hQ
  · ipm goal exact hP

/-- 3. Existential, pure, and separating-conjunction destructing + introduction. -/
theorem poly_destruct_exists_pure {Prop_ : Type} [L : IpmLogic Prop_]
    (Φ : Nat → Prop_) :
    L.Entails (L.sepExistsT fun n : Nat => L.sepConj (L.pure (n > 0)) (Φ n))
      (L.sepExistsT fun m : Nat => L.sepConj (Φ m) (L.pure (m ≥ 1))) := by
  ipm enter as h
  ipm have ⟨pure n, pure hpos, hΦ⟩ from hyp h
  ipm goal exists n
  ipm goal split left [hΦ]
  · ipm goal exact hΦ
  · ipm goal pure
    omega

/-- 4. `ipm have ... with [...]` on `L.sepForallT` + `L.sepImp` and `ipm goal apply hyp`. -/
theorem poly_specialize_forall_wand {Prop_ : Type} [L : IpmLogic Prop_]
    (P : Nat → Prop_) (Q : Prop_) :
    L.Entails
      (L.sepConj (L.sepForallT fun n : Nat => L.sepImp (P n) (L.sepImp (L.pure (n = 7)) Q)) (P 7))
      Q := by
  ipm enter as [hW, hP]
  ipm have hW from hyp hW with [val 7, hyp hP, proof (rfl : (7 : Nat) = 7)]
  ipm goal apply hyp hW

/-- 5. Persistent hypothesis promotion via local `L.Persistent` witness + duplication. -/
theorem poly_pers_dup {Prop_ : Type} [L : IpmLogic Prop_] (P Q : Prop_)
    (hPers : L.Persistent P) :
    L.Entails (L.sepConj P Q) (L.sepConj P (L.sepConj P Q)) := by
  have _ := hPers
  ipm enter as [pers hP, hQ]
  ipm goal split left []
  · ipm goal exact hP
  · ipm frame

/-- 6. Basic update elimination (`ipm update ... from hyp`) and introduction (`ipm update intro`). -/
theorem poly_bupd_mod {Prop_ : Type} [L : IpmLogic Prop_] (P Q : Prop_) :
    L.Entails (L.sepConj (L.bupd P) Q) (L.bupd (L.sepConj Q P)) := by
  ipm enter as [hP, hQ]
  ipm update hP from hyp hP
  ipm update intro
  ipm frame

/-- 7. Non-consuming pure fact extraction via `ipm have ... borrowing` from `L.ptsTo`. -/
theorem poly_pure_extract_len {Prop_ : Type} [L : IpmLogic Prop_]
    (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    L.Entails (L.ptsTo addr dq bs)
      (L.sepConj (L.pure (bs.length ≤ 2 ^ 64)) (L.ptsTo addr dq bs)) := by
  ipm enter as h
  ipm have pure hlen borrowing h by ptsTo_len_bound (L := L)
  ipm goal split left []
  · ipm goal pure; exact hlen
  · ipm goal exact h

/-- 8. Disjunction elimination (`L.sepOr`) with `ipm goal left` / `ipm goal right`. -/
theorem poly_disj_comm {Prop_ : Type} [L : IpmLogic Prop_] (P Q : Prop_) :
    L.Entails (L.sepOr P Q) (L.sepOr Q P) := by
  ipm enter as (hP | hQ)
  · ipm goal right; ipm goal exact hP
  · ipm goal left; ipm goal exact hQ

/-- 9. Byte-slice focus (`ptsTo_slice`) + restoration wand specialization. -/
theorem poly_ptsTo_slice_and_restore {Prop_ : Type} [L : IpmLogic Prop_]
    (base : BitVec 64) (b0 b1 b2 b3 : BitVec 8) :
    L.Entails (L.ptsTo base .full [b0, b1, b2, b3])
      (L.ptsTo base .full [b0, b1, b2, b3]) := by
  ipm enter as h
  ipm have [hMid, hBack] consuming h by ptsTo_slice (L := L) 1 2
  ipm have hBack from hyp hBack with [val [b1, b2], proof (by simp : ([b1, b2] : List (BitVec 8)).length = 2), hyp hMid]
  simp only [List.take, List.drop, List.cons_append, List.nil_append]
  ipm goal exact hBack

/-- 10. Adjacent byte-slice merge (`ptsTo_merge`) via `ipm have ... consuming` + `ipm frame`. -/
theorem poly_ptsTo_merge_pair {Prop_ : Type} [L : IpmLogic Prop_]
    (base : BitVec 64) (dq : Dfrac) (bs1 bs2 : List (BitVec 8)) (R : Prop_) :
    L.Entails
      (L.sepConj (L.ptsTo base dq bs1)
        (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 bs1.length) dq bs2) R))
      (L.sepConj (L.ptsTo base dq (bs1 ++ bs2)) R) := by
  ipm enter as [h1, h2, hR]
  ipm have hAll consuming [h1, h2] by ptsTo_merge (L := L)
  ipm frame

/-- 11. Structured `ipm` DSL (`ipm enter`, `ipm have`, `ipm update`, `ipm frame`). -/
theorem poly_ipm_dsl_roundtrip {Prop_ : Type} [L : IpmLogic Prop_]
    (base : BitVec 64) (bs1 bs2 : List (BitVec 8)) (R : Prop_) :
    L.Entails
      (L.sepConj (L.ptsTo base .full bs1)
        (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 bs1.length) .full bs2) (L.bupd R)))
      (L.bupd (L.sepConj (L.ptsTo base .full (bs1 ++ bs2)) R)) := by
  ipm enter as [h1, h2, hR]
  ipm have hAll := combine [h1, h2]
  ipm update hR' from hyp hR
  ipm update intro
  ipm frame

/-! ## 2. Architecture-Polymorphic `(A : CAbiArch Prop_)` Theorems -/

/-- 12. Persistent `A.FnSpecAt` duplication via `instIsPersistentFnSpecAt` (no `[IpmLogic]` binder!). -/
theorem cabi_fnSpecAt_pers_dup {Prop_ : Type} (A : CAbiArch Prop_)
    (envCtx : A.EnvCtx) (addr : BitVec 64)
    (spec : GenericCallSpec A.CallSig Prop_) (R : Prop_) :
    A.logic.Entails
      (A.logic.sepConj (A.FnSpecAt envCtx addr spec) R)
      (A.logic.sepConj (A.FnSpecAt envCtx addr spec)
        (A.logic.sepConj (A.FnSpecAt envCtx addr spec) R)) := by
  ipm enter as [pers hFn, hR]
  ipm goal split left []
  · ipm goal exact hFn
  · ipm frame

/-- 13. Polymorphic `A.fn2` + `A.frame` spec manipulation and `A.allocasUninit_nil`. -/
theorem cabi_fn2_frame_pre {Prop_ : Type} (A : CAbiArch Prop_)
    (ab : AllocaId → BitVec 64) (p q : BitVec 64) (bs1 bs2 : List (BitVec 8)) (R : Prop_) :
    let s := A.frame (A.fn2 0
      (fun a0 a1 => A.logic.sepConj (A.logic.ptsTo a0 .full bs1) (A.logic.ptsTo a1 .full bs2))
      (fun a0 a1 _ => A.logic.sepConj (A.logic.ptsTo a0 .full bs1) (A.logic.ptsTo a1 .full bs2))) R
    A.logic.Entails
      (A.logic.sepConj (A.allocasUninit ab [] 0) (s.pre [.gpr p, .gpr q]))
      (A.logic.sepConj (A.logic.ptsTo q .full bs2) (A.logic.sepConj (A.logic.ptsTo p .full bs1) R)) := by
  intro s
  dsimp only [s, CAbiArch.frame, CAbiArch.fn2, CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  rw [A.allocasUninit_nil]
  ipm enter as [_, [[h1, h2], hR]]
  ipm frame

/-- 14. Polymorphic `wpModalG` modal elimination (`ipm update` on `bupd` and `ptsToUninit`)
    directly under `(A : CAbiArch Prop_)` without any manual `letI : IpmLogic Prop_`. -/
theorem cabi_wpModalG_bupd_uninit {Prop_ : Type} (A : CAbiArch Prop_)
    (addr : BitVec 64) (n : Nat) (R : Prop_) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.bupd R) (A.logic.ptsToUninit addr n))
      (@wpModalG Prop_ A.logic
        (A.logic.sepConj R
          (A.logic.sepExistsT fun bs : List (BitVec 8) =>
            A.logic.sepConj (A.logic.pure (bs.length = n)) (A.logic.ptsTo addr .full bs)))) := by
  ipm enter as [hR, hU]
  ipm update hR from hyp hR
  ipm update exists bs, [pure hlen, hInit] from hyp hU
  ipm goal apply by wpModalG_intro (L := A.logic) _
  ipm goal split left [hR]
  · ipm goal exact hR
  · ipm goal exists bs
    ipm goal split left []
    · ipm goal pure; exact hlen
    · ipm goal exact hInit

/-- 15. Structural `IsPersistent` over `sepConj` + `ptsTo .discarded` under `(A : CAbiArch Prop_)`
    without any `[IpmLogic]` binder. -/
theorem cabi_pers_sepConj_rodata {Prop_ : Type} (A : CAbiArch Prop_)
    (envCtx : A.EnvCtx) (fnAddr roAddr : BitVec 64)
    (spec : GenericCallSpec A.CallSig Prop_) (roBs : List (BitVec 8)) (R : Prop_) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.sepConj (A.FnSpecAt envCtx fnAddr spec) (A.logic.ptsTo roAddr .discarded roBs)) R)
      (A.logic.sepConj (A.FnSpecAt envCtx fnAddr spec)
        (A.logic.sepConj (A.logic.ptsTo roAddr .discarded roBs)
          (A.logic.sepConj (A.FnSpecAt envCtx fnAddr spec) R))) := by
  ipm enter as [pers hCtx, hR]
  ipm have [pers hFn, pers hRo] from hyp hCtx
  ipm frame!

/-- 16. Polymorphic `A.fnSpecAt_frame` + `A.fnSpecAt_cSig_mono` + `ipm frame!` under `(A : CAbiArch Prop_)`. -/
theorem cabi_fnSpecAt_mono_frame {Prop_ : Type} (A : CAbiArch Prop_)
    (envCtx : A.EnvCtx) (addr : BitVec 64) (R : Prop_) (bs : List (BitVec 8)) :
    let baseSpec := A.fn1_void 0
      (fun p => A.logic.ptsTo p .full bs)
      (fun p => A.logic.ptsTo p .full bs)
    let wideSpec := A.fn1_void 16
      (fun p => A.logic.sepConj (A.logic.pure (p ≠ 0#64))
        (A.logic.sepConj R (A.logic.ptsTo p .full bs)))
      (fun p => A.logic.sepConj (A.logic.ptsTo p .full bs) R)
    A.logic.Entails (A.FnSpecAt envCtx addr baseSpec) (A.FnSpecAt envCtx addr wideSpec) := by
  intro baseSpec wideSpec
  refine A.logic.entails_trans (A.fnSpecAt_frame envCtx addr baseSpec R) ?_
  refine A.fnSpecAt_cSig_mono (Nat.zero_le 16) (fun args => ?_) (fun args _ => ?_)
  · dsimp only [baseSpec, wideSpec, CAbiArch.fn1_void]
    ipm enter as [pure hne, [hR, hBuf]]
    ipm frame!
  · dsimp only [baseSpec, wideSpec, CAbiArch.fn1_void]
    ipm enter as [hBuf, hR]
    ipm frame!

/-- 17. Polymorphic `ptsTo_slice` and `ptsTo_slice_ro0` directly under `(A : CAbiArch Prop_)` without `letI`. -/
theorem cabi_focus_and_focusRo {Prop_ : Type} (A : CAbiArch Prop_)
    (base : BitVec 64) (b0 b1 b2 b3 : BitVec 8) :
    A.logic.Entails (A.logic.ptsTo base .full [b0, b1, b2, b3])
      (A.logic.ptsTo base .full [b0, b1, b2, b3]) := by
  ipm enter as h
  ipm have [hMid, hBack] consuming h by ptsTo_slice (L := A.logic) 1 2
  ipm have [hOne, hBackRo] consuming hMid by ptsTo_slice_ro0 (L := A.logic) 1
  ipm have hBackRo from hyp hBackRo with [hyp hOne]
  ipm have hBack from hyp hBack with [val [b1, b2], proof (by simp : ([b1, b2] : List (BitVec 8)).length = 2), hyp hBackRo]
  simp only [List.take, List.drop, List.cons_append, List.nil_append]
  ipm goal exact hBack

end ProofLib.Testing.PolyIpmTests
