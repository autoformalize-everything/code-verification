/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes
public import ProofLib.IPM.Core
public import ProofLib.Effects.HoareCore

/-!
# ISA-Agnostic Persistent Code-Slice Extraction & Region-Stepper Core (`ProofLib.Effects.TacticsCore`)

- **Layer / Role**: Untrusted ISA-agnostic verification infrastructure (`ProofLib:Effects`,
  zero ISA-specific imports).
- **Purpose**: Extracts the architecture-neutral persistent `codeAt` slice-extraction laws and
  region-stepper lifting combinators (`CodeSliceArch`, `codeAt_extract_sliceG`,
  `codeAt_extract_wordG`, `reachesEffAtG_with_codeSlice`, `reachesEffAtG_with_codeWord`,
  `execAtEffG_with_codeSlice`, `execAtEffG_with_codeWord`) so per-ISA effect steppers lift into
  persistent code regions without duplicating `codeAt` slicing or framing proofs.
-/

set_option autoImplicit false

public section

namespace AtomSep.Effects

open AsmCore AsmCore.Process AtomSep AtomSep.IPM

/-! ## 1. Persistent `codeAt` Slice Descriptor & Extraction Laws -/

/-- Minimal persistent code-slice interface over any `IpmLogic Prop_` carrier. -/
structure CodeSliceArch (Prop_ : Type) (L : IpmLogic Prop_) where
  codeAt : BitVec 64 → List (BitVec 8) → Prop_
  codeAt_pers : ∀ addr bs, L.Persistent (codeAt addr bs)
  codeAt_append : ∀ {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)},
    bs1.length + bs2.length ≤ 2 ^ 64 →
    codeAt addr (bs1 ++ bs2) =
      L.sepConj (codeAt addr bs1) (codeAt (addr + BitVec.ofNat 64 bs1.length) bs2)

section CodeSlice

variable {Prop_ : Type} {L : IpmLogic Prop_} (C : CodeSliceArch Prop_ L)

/-- Extract an arbitrary byte slice `slice` at offset `off` from a persistent code region
    `C.codeAt base bs`, preserving `C.codeAt base bs` alongside `C.codeAt pc slice`. -/
theorem codeAt_extract_sliceG {base pc : BitVec 64} {bs slice : List (BitVec 8)} {off len : Nat}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + len ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off)
    (hslice : (bs.drop off).take len = slice) :
    L.Entails (C.codeAt base bs)
      (L.sepConj (C.codeAt base bs) (C.codeAt pc slice)) := by
  letI : IpmLogic Prop_ := L
  have hdup : L.Entails (C.codeAt base bs)
      (L.sepConj (C.codeAt base bs) (C.codeAt base bs)) := by
    have h := L.pers_dup_box (C.codeAt base bs)
    rw [L.pers_eq_self _ (C.codeAt_pers base bs)] at h
    exact IpmLogic.entails_of_eq h
  have hsub : L.Entails (C.codeAt base bs) (C.codeAt pc slice) := by
    have hsplit1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
    have hsplit2 : bs.drop off = (bs.drop off).take len ++ (bs.drop off).drop len :=
      (List.take_append_drop len (bs.drop off)).symm
    have hlen1 : (bs.take off).length = off := by simp [List.length_take]; omega
    have hlen12 : (bs.take off).length + (bs.drop off).length ≤ 2 ^ 64 := by
      rw [← List.length_append, ← hsplit1]; exact hlen
    have hlen2 : ((bs.drop off).take len).length + ((bs.drop off).drop len).length ≤ 2 ^ 64 := by
      rw [← List.length_append, ← hsplit2, List.length_drop]; omega
    have heq1 : C.codeAt base bs =
        L.sepConj (C.codeAt base (bs.take off))
          (C.codeAt (base + BitVec.ofNat 64 off) (bs.drop off)) := by
      rw (occs := [1]) [hsplit1]
      rw [C.codeAt_append hlen12, hlen1]
    have heq2 : C.codeAt (base + BitVec.ofNat 64 off) (bs.drop off) =
        L.sepConj (C.codeAt (base + BitVec.ofNat 64 off) ((bs.drop off).take len))
          (C.codeAt (base + BitVec.ofNat 64 off + BitVec.ofNat 64 ((bs.drop off).take len).length)
            ((bs.drop off).drop len)) := by
      rw (occs := [1]) [hsplit2]
      rw [C.codeAt_append hlen2]
    rw [heq1, heq2, ← hpc, hslice]
    exact L.entails_trans (IpmLogic.sepConj_elim_right _ _) (L.sepConj_elim_left _ _)
  exact L.entails_trans hdup (IpmLogic.sepConj_mono_right _ hsub)

/-- Extract a 4-byte little-endian instruction word `leBytes32 w` at offset `off` from a persistent
    code region `C.codeAt base bs`. -/
theorem codeAt_extract_wordG {base pc : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    {w : BitVec 32}
    (hlen : bs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ bs.length)
    (hpc : pc = base + BitVec.ofNat 64 off)
    (hslice : (bs.drop off).take 4 = leBytes32 w) :
    L.Entails (C.codeAt base bs)
      (L.sepConj (C.codeAt base bs) (C.codeAt pc (leBytes32 w))) :=
  codeAt_extract_sliceG C hlen hoff hpc hslice

end CodeSlice

/-! ## 2. Persistent-Code Region Lifting Combinators -/

section RegionLifting

variable {Prop_ Eff : Type} {A : EffHoareArch Prop_ Eff}

/-- Lift a single-instruction `ReachesEffAtG` step consuming `C.codeAt pc slice` into a
    persistent code region `C.codeAt base codeBs` (preserving `C.codeAt base codeBs` in the
    postcondition). -/
theorem reachesEffAtG_with_codeSlice (C : CodeSliceArch Prop_ A.logic)
    {onExit : ProcessOutcome → List Eff → Prop}
    {base pc nextPc : BitVec 64} {codeBs slice : List (BitVec 8)} {off len : Nat}
    {P Q : Prop_}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + len ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off)
    (hslice : (codeBs.drop off).take len = slice)
    (hstep : ReachesEffAtG A onExit pc (A.logic.sepConj (C.codeAt pc slice) P) nextPc Q) :
    ReachesEffAtG A onExit pc (A.logic.sepConj (C.codeAt base codeBs) P) nextPc
      (A.logic.sepConj (C.codeAt base codeBs) Q) := by
  letI : IpmLogic Prop_ := A.logic
  have hextr := codeAt_extract_sliceG C hclen hoff hpc hslice
  have hfr := ReachesEffAtG.frame (C.codeAt base codeBs) hstep
  refine ReachesEffAtG.conseq ?_ hfr (IpmLogic.entails_of_eq (A.logic.sepConj_comm Q _))
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left P hextr) ?_
  exact IpmLogic.entails_of_eq (by
    rw [A.logic.sepConj_assoc, A.logic.sepConj_comm (C.codeAt base codeBs) _])

/-- Specialization of `reachesEffAtG_with_codeSlice` for 4-byte instruction words (`leBytes32 w`). -/
theorem reachesEffAtG_with_codeWord (C : CodeSliceArch Prop_ A.logic)
    {onExit : ProcessOutcome → List Eff → Prop}
    {base pc nextPc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    {P Q : Prop_}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off)
    (hslice : (codeBs.drop off).take 4 = leBytes32 w)
    (hstep : ReachesEffAtG A onExit pc (A.logic.sepConj (C.codeAt pc (leBytes32 w)) P) nextPc Q) :
    ReachesEffAtG A onExit pc (A.logic.sepConj (C.codeAt base codeBs) P) nextPc
      (A.logic.sepConj (C.codeAt base codeBs) Q) :=
  reachesEffAtG_with_codeSlice C hclen hoff hpc hslice hstep

/-- Lift an exit/terminal `ExecAtEff` judgment consuming `C.codeAt pc slice` into a persistent code
    region `C.codeAt base codeBs`. -/
theorem execAtEffG_with_codeSlice (C : CodeSliceArch Prop_ A.logic)
    {onExit : ProcessOutcome → List Eff → Prop}
    {base pc : BitVec 64} {codeBs slice : List (BitVec 8)} {off len : Nat} {P : Prop_}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + len ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off)
    (hslice : (codeBs.drop off).take len = slice)
    (hstep : A.logic.Entails (A.logic.sepConj (C.codeAt pc slice) P) (A.ExecAtEff onExit pc)) :
    A.logic.Entails (A.logic.sepConj (C.codeAt base codeBs) P) (A.ExecAtEff onExit pc) := by
  letI : IpmLogic Prop_ := A.logic
  have hextr := codeAt_extract_sliceG C hclen hoff hpc hslice
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left P hextr) ?_
  refine A.logic.entails_trans ?_ (execAtEffG_frame_drop (A := A) (C.codeAt base codeBs) hstep)
  exact IpmLogic.entails_of_eq (by
    rw [A.logic.sepConj_assoc, A.logic.sepConj_comm (C.codeAt base codeBs) _])

/-- Specialization of `execAtEffG_with_codeSlice` for 4-byte instruction words (`leBytes32 w`). -/
theorem execAtEffG_with_codeWord (C : CodeSliceArch Prop_ A.logic)
    {onExit : ProcessOutcome → List Eff → Prop}
    {base pc : BitVec 64} {codeBs : List (BitVec 8)} {off : Nat} {w : BitVec 32} {P : Prop_}
    (hclen : codeBs.length ≤ 2 ^ 64) (hoff : off + 4 ≤ codeBs.length)
    (hpc : pc = base + BitVec.ofNat 64 off)
    (hslice : (codeBs.drop off).take 4 = leBytes32 w)
    (hstep : A.logic.Entails (A.logic.sepConj (C.codeAt pc (leBytes32 w)) P) (A.ExecAtEff onExit pc)) :
    A.logic.Entails (A.logic.sepConj (C.codeAt base codeBs) P) (A.ExecAtEff onExit pc) :=
  execAtEffG_with_codeSlice C hclen hoff hpc hslice hstep

end RegionLifting

end AtomSep.Effects

end
