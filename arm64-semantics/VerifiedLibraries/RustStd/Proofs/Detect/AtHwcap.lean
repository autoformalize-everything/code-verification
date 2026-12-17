/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Detect.AtHwcapV4

/-!
# `<std_detect::detect::os::aarch64::AtHwcap as core::convert::From<AuxVec>>::from` (`VerifiedLibraries.RustStd.Proofs.Detect.AtHwcap`)

Verifies the 168-instruction NEON bit-extraction routine
`rNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4fromAtom`
(`stackNeed = 0`, 34 `.rodata` SIMD mask/shift constant atoms in `AtHwcapRoCtx`), which reads
`(hwcap, hwcap2)` in `(x0, x1)` and writes the 78-byte `AtHwcap` struct to the caller-provided
`x8` indirect-result (`sret`) slot (`AtHwcapOut`), via ProofLib V4 (`AtHwcapV4`) and registers its
`@[fn_spec]` contract via `#derive_fn_specs`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

/-! ## Read-Only SIMD Constant Context -/

/-- Persistent bundle of all 34 `.rodata` SIMD shift/mask constant atoms read by
    `<AtHwcap as From<AuxVec>>::from`. -/
@[expose] def AtHwcapRoCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded std_detect_cst16_off0Atom pl ∗
  RODataAtomLoaded std_detect_cst16_off10Atom pl ∗
  RODataAtomLoaded cst16_off20Atom pl ∗
  RODataAtomLoaded cst16_off30Atom pl ∗
  RODataAtomLoaded cst16_off40Atom pl ∗
  RODataAtomLoaded cst16_off50Atom pl ∗
  RODataAtomLoaded cst16_off60Atom pl ∗
  RODataAtomLoaded cst16_off70Atom pl ∗
  RODataAtomLoaded std_detect_cst16_off80Atom pl ∗
  RODataAtomLoaded cst16_off90Atom pl ∗
  RODataAtomLoaded cst16_offa0Atom pl ∗
  RODataAtomLoaded cst16_offb0Atom pl ∗
  RODataAtomLoaded cst16_offc0Atom pl ∗
  RODataAtomLoaded cst16_offd0Atom pl ∗
  RODataAtomLoaded cst16_offe0Atom pl ∗
  RODataAtomLoaded std_detect_cst16_offf0Atom pl ∗
  RODataAtomLoaded cst16_off100Atom pl ∗
  RODataAtomLoaded cst16_off110Atom pl ∗
  RODataAtomLoaded cst16_off120Atom pl ∗
  RODataAtomLoaded cst16_off130Atom pl ∗
  RODataAtomLoaded cst16_off140Atom pl ∗
  RODataAtomLoaded cst16_off150Atom pl ∗
  RODataAtomLoaded cst16_off160Atom pl ∗
  RODataAtomLoaded cst16_off170Atom pl ∗
  RODataAtomLoaded cst16_off180Atom pl ∗
  RODataAtomLoaded cst16_off190Atom pl ∗
  RODataAtomLoaded cst16_off1a0Atom pl ∗
  RODataAtomLoaded cst16_off1b0Atom pl ∗
  RODataAtomLoaded cst16_off1c0Atom pl ∗
  RODataAtomLoaded cst16_off1d0Atom pl ∗
  RODataAtomLoaded cst16_off1e0Atom pl ∗
  RODataAtomLoaded cst16_off1f0Atom pl ∗
  RODataAtomLoaded std_detect_cst8_off0Atom pl ∗
  RODataAtomLoaded cst8_off8Atom pl

instance instSepPersistentAtHwcapRoCtx (pl : LinkPlacement) :
    SepPersistent (AtHwcapRoCtx pl) := by
  unfold AtHwcapRoCtx
  infer_instance

/-! ## Output Buffer Predicate & AAPCS64 Contract -/

/-- Full ownership of an initialized 78-byte `AtHwcap` struct at `ptr`.
    Intentionally shape-only (no pure 78-field `AT_HWCAP`/`AT_HWCAP2` bit-decoder yet):
    establishes total termination, memory safety, and 78-byte initialization for callers whose
    hardware-accelerated and fallback paths compute the same functional result. -/
@[expose] def AtHwcapOut (ptr : BitVec 64) : SepProp :=
  ∃ₛ (bs : List (BitVec 8)), ⌜bs.length = 78⌝ ∗ ptsTo ptr .full bs

/-- Shape-only AAPCS64 safety contract for `<AtHwcap as From<AuxVec>>::from`: consumes a 78-byte
    uninitialized `sret` buffer at `rb.x8 = outPtr` and initializes it to `AtHwcapOut outPtr`
    (`stackNeed = 0`, arbitrary `rb.x0`/`rb.x1` `AT_HWCAP`/`AT_HWCAP2` inputs). Individual
    AArch64 feature-bit decoding is left abstract until a caller depends on a specific bit. -/
@[expose] def atHwcapFromSpec (outPtr : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x8 = outPtr ∧ outPtr.toNat + 78 ≤ 2 ^ 64⌝ ∗ ptsToUninit outPtr 78
  post := fun _ _ => AtHwcapOut outPtr

#derive_abi_frames atHwcapFromSpec

/-! ## V4 Verification Helpers -/

private abbrev atHwcapAtom : CodeAtom :=
  rNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4fromAtom

private def atHwcapRoAtom : SymId → ObjDataAtom
  | 0 => std_detect_cst16_off0Atom
  | 1 => std_detect_cst16_off10Atom
  | 2 => cst16_off20Atom
  | 3 => cst16_off30Atom
  | 4 => cst16_off40Atom
  | 5 => cst16_off50Atom
  | 6 => cst16_off60Atom
  | 7 => cst16_off70Atom
  | 8 => std_detect_cst16_off80Atom
  | 9 => cst16_off90Atom
  | 10 => cst16_offa0Atom
  | 11 => cst16_offb0Atom
  | 12 => cst16_offc0Atom
  | 13 => cst16_offd0Atom
  | 14 => cst16_offe0Atom
  | 15 => std_detect_cst16_offf0Atom
  | 16 => cst16_off100Atom
  | 17 => cst16_off110Atom
  | 18 => cst16_off120Atom
  | 19 => cst16_off130Atom
  | 20 => cst16_off140Atom
  | 21 => cst16_off150Atom
  | 22 => cst16_off160Atom
  | 23 => cst16_off170Atom
  | 24 => cst16_off180Atom
  | 25 => cst16_off190Atom
  | 26 => cst16_off1a0Atom
  | 27 => cst16_off1b0Atom
  | 28 => cst16_off1c0Atom
  | 29 => cst16_off1d0Atom
  | 30 => cst16_off1e0Atom
  | 31 => cst16_off1f0Atom
  | 32 => std_detect_cst8_off0Atom
  | 33 => cst8_off8Atom
  | _ => std_detect_cst16_off0Atom

private def atHwcapRoWidth (s : SymId) : MemW :=
  if s < 32 then .w128 else .w64

private def atHwcapEnvCtx (pl : LinkPlacement) : Arm64EnvCtx where
  symAddr := fun s => if s < 34 then pl.atomAddr (atHwcapRoAtom s).id else 0#64
  calls := fun _ _ _ => False
  callsInd := fun _ _ _ => False

private theorem atHwcapRoCtx_ptsTo (pl : LinkPlacement) (s : SymId) (hs : s < 34) :
    AtHwcapRoCtx pl ⊢
      ptsTo (pl.atomAddr (atHwcapRoAtom s).id) .discarded
        ((atHwcapRoAtom s).bytes.take (atHwcapRoWidth s).bytes) := by
  have hslice (atom : ObjDataAtom) (w : MemW)
      (hproj : AtHwcapRoCtx pl ⊢ RODataAtomLoaded atom pl)
      (hnorel : atom.relocs = [] := by decide)
      (hlen : atom.bytes.length = atom.size := by decide)
      (hsub : 0 + w.bytes ≤ atom.size := by decide) :
      AtHwcapRoCtx pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded (atom.bytes.take w.bytes) := by
    refine Entails.trans hproj ?_
    simpa [BitVec.add_zero] using
      (RODataAtomLoaded.to_ptsTo_slice (atom := atom) (pl := pl) (off := 0) (len := w.bytes)
        hnorel hlen hsub)
  match s with
  | 0 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 1 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 2 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 3 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 4 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 5 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 6 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 7 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 8 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 9 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 10 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 11 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 12 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 13 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 14 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 15 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 16 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 17 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 18 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 19 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 20 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 21 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 22 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 23 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 24 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 25 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 26 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 27 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 28 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 29 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 30 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 31 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 32 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | 33 => exact hslice _ _ (by unfold AtHwcapRoCtx; sep_frame)
  | s + 34 => exact absurd hs (Nat.not_lt.mpr (Nat.le_add_left 34 s))

private theorem atHwcapRoAtom_take_len (s : SymId) (hs : s < 34) :
    ((atHwcapRoAtom s).bytes.take (atHwcapRoWidth s).bytes).length = (atHwcapRoWidth s).bytes := by
  have hall : (List.range 34).all (fun i =>
      ((atHwcapRoAtom i).bytes.take (atHwcapRoWidth i).bytes).length == (atHwcapRoWidth i).bytes) = true := by
    decide +kernel
  have hmem : s ∈ List.range 34 := List.mem_range.mpr hs
  have h := List.all_eq_true.mp hall s hmem
  exact beq_iff_eq.mp h

/-! ### Output-Slot Tracking & Symbolic Address Checker -/

private def SlotOwn (outPtr : BitVec 64) (off : BitVec 64) (w : MemW) (done : Bool) : SepProp :=
  if done then
    ∃ₛ bs : List (BitVec 8), ⌜bs.length = w.bytes⌝ ∗ ptsTo (outPtr + off) .full bs
  else
    ptsToUninit (outPtr + off) w.bytes

private def slotsSep (outPtr : BitVec 64) : List (BitVec 64 × MemW × Bool) → SepProp
  | [] => emp
  | (off, w, done) :: rest => SlotOwn outPtr off w done ∗ slotsSep outPtr rest

private def markSlot : List (BitVec 64 × MemW × Bool) → BitVec 64 → MemW →
    Option (List (BitVec 64 × MemW × Bool))
  | [], _, _ => none
  | (o, w0, d) :: rest, off, w =>
      if o == off && w0 == w && !d then
        some ((o, w0, true) :: rest)
      else
        (markSlot rest off w).map ((o, w0, d) :: ·)

private theorem slotsSep_store_step
    {outPtr off : BitVec 64} {w : MemW} {slots slots' : List (BitVec 64 × MemW × Bool)}
    (hmark : markSlot slots off w = some slots') :
    ∃ R : SepProp,
      (slotsSep outPtr slots ⊢ ptsToUninit (outPtr + off) w.bytes ∗ R) ∧
      (∀ bs : List (BitVec 8), bs.length = w.bytes →
        (R ∗ ptsTo (outPtr + off) .full bs) ⊢ slotsSep outPtr slots') := by
  induction slots generalizing slots' with
  | nil => simp [markSlot] at hmark
  | cons hd tl ih =>
      rcases hd with ⟨o, w0, d⟩
      unfold markSlot at hmark
      split at hmark
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨rfl, rfl⟩, rfl⟩
        cases hmark
        refine ⟨slotsSep outPtr tl, ?_, ?_⟩
        · simp [slotsSep, SlotOwn]
          exact Entails.rfl
        · intro bs hlen
          simp only [slotsSep, SlotOwn, ↓reduceIte]
          rw [sepConj_comm]
          refine sepConj_mono_left _ ?_
          exact Entails.trans (pure_sepConj_intro_left hlen Entails.rfl)
            (sepExists_intro (fun bs => ⌜bs.length = w0.bytes⌝ ∗ ptsTo (outPtr + o) .full bs) bs)
      · cases hrec : markSlot tl off w with
        | none => simp [hrec] at hmark
        | some tl' =>
            simp only [hrec, Option.map_some, Option.some.injEq] at hmark
            subst hmark
            rcases ih hrec with ⟨R, hsplit, hjoin⟩
            refine ⟨SlotOwn outPtr o w0 d ∗ R, ?_, ?_⟩
            · simp only [slotsSep]
              refine Entails.trans (sepConj_mono_right _ hsplit) ?_
              sep_perm
            · intro bs hlen
              simp only [slotsSep]
              refine Entails.trans ?_ (sepConj_mono_right _ (hjoin bs hlen))
              sep_perm

private def atHwcapInitSlots : List (BitVec 64 × MemW × Bool) := [
  (0#64, .w128, false), (16#64, .w128, false), (32#64, .w128, false), (48#64, .w128, false),
  (64#64, .w64, false), (72#64, .w32, false), (76#64, .w8, false), (77#64, .w8, false)
]

private theorem ptsToUninit_to_initSlots (outPtr : BitVec 64) :
    ptsToUninit outPtr 78 ⊢ slotsSep outPtr atHwcapInitSlots := by
  have h1 : ptsToUninit outPtr 78 =
      ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 16#64) 62 :=
    ptsToUninit_add (addr := outPtr) (m := 16) (n := 62) (by omega)
  have h2 : ptsToUninit (outPtr + 16#64) 62 =
      ptsToUninit (outPtr + 16#64) 16 ∗ ptsToUninit (outPtr + 32#64) 46 := by
    simpa using ptsToUninit_split_at outPtr 16 16 46 (by omega)
  have h3 : ptsToUninit (outPtr + 32#64) 46 =
      ptsToUninit (outPtr + 32#64) 16 ∗ ptsToUninit (outPtr + 48#64) 30 := by
    simpa using ptsToUninit_split_at outPtr 32 16 30 (by omega)
  have h4 : ptsToUninit (outPtr + 48#64) 30 =
      ptsToUninit (outPtr + 48#64) 16 ∗ ptsToUninit (outPtr + 64#64) 14 := by
    simpa using ptsToUninit_split_at outPtr 48 16 14 (by omega)
  have h5 : ptsToUninit (outPtr + 64#64) 14 =
      ptsToUninit (outPtr + 64#64) 8 ∗ ptsToUninit (outPtr + 72#64) 6 := by
    simpa using ptsToUninit_split_at outPtr 64 8 6 (by omega)
  have h6 : ptsToUninit (outPtr + 72#64) 6 =
      ptsToUninit (outPtr + 72#64) 4 ∗ ptsToUninit (outPtr + 76#64) 2 := by
    simpa using ptsToUninit_split_at outPtr 72 4 2 (by omega)
  have h7 : ptsToUninit (outPtr + 76#64) 2 =
      ptsToUninit (outPtr + 76#64) 1 ∗ ptsToUninit (outPtr + 77#64) 1 := by
    simpa using ptsToUninit_split_at outPtr 76 1 1 (by omega)
  rw [h1, h2, h3, h4, h5, h6, h7]
  simp only [slotsSep, atHwcapInitSlots, SlotOwn, MemW.bytes, BitVec.add_zero, Bool.false_eq_true,
    ↓reduceIte]
  sep_perm

private theorem doneSlots_to_atHwcapOut (outPtr : BitVec 64)
    (slots : List (BitVec 64 × MemW × Bool))
    (hshape : slots.map (fun s => (s.1, s.2.1)) = atHwcapInitSlots.map (fun s => (s.1, s.2.1)))
    (hall : slots.all (fun s => s.2.2) = true) :
    slotsSep outPtr slots ⊢ AtHwcapOut outPtr := by
  rcases slots with _ | ⟨⟨o0, w0, d0⟩, _ | ⟨⟨o1, w1, d1⟩, _ | ⟨⟨o2, w2, d2⟩, _ | ⟨⟨o3, w3, d3⟩,
    _ | ⟨⟨o4, w4, d4⟩, _ | ⟨⟨o5, w5, d5⟩, _ | ⟨⟨o6, w6, d6⟩, _ | ⟨⟨o7, w7, d7⟩, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [atHwcapInitSlots] at hshape
  rcases hshape with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall
  rcases hall with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [slotsSep, SlotOwn, MemW.bytes, BitVec.add_zero, ↓reduceIte]
  have pullHead {addr : BitVec 64} {n : Nat} {Q R : SepProp}
      (h : ∀ bs : List (BitVec 8), bs.length = n → (ptsTo addr .full bs ∗ Q) ⊢ R) :
      ((∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ ptsTo addr .full bs) ∗ Q) ⊢ R := by
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun bs => ?_
    rw [sepConj_assoc]
    exact pure_sepConj_elim_left (h bs)
  have pullMid {P : SepProp} {addr : BitVec 64} {n : Nat} {Q R : SepProp}
      (h : ∀ bs : List (BitVec 8), bs.length = n → (P ∗ ptsTo addr .full bs ∗ Q) ⊢ R) :
      (P ∗ (∃ₛ bs : List (BitVec 8), ⌜bs.length = n⌝ ∗ ptsTo addr .full bs) ∗ Q) ⊢ R := by
    rw [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_elim fun bs => ?_
    rw [sepConj_assoc, sepConj_comm P, sepConj_assoc]
    refine pure_sepConj_elim_left fun hlen => ?_
    exact Entails.trans (by sep_perm) (h bs hlen)
  refine pullHead fun b0 hb0 => pullMid fun b1 hb1 => ?_
  rw [← sepConj_assoc]
  refine pullMid fun b2 hb2 => ?_
  rw [← sepConj_assoc]
  refine pullMid fun b3 hb3 => ?_
  rw [← sepConj_assoc]
  refine pullMid fun b4 hb4 => ?_
  rw [← sepConj_assoc]
  refine pullMid fun b5 hb5 => ?_
  rw [← sepConj_assoc]
  refine pullMid fun b6 hb6 => ?_
  rw [← sepConj_assoc]
  refine pullMid fun b7 hb7 => ?_
  let bs := b0 ++ (b1 ++ (b2 ++ (b3 ++ (b4 ++ (b5 ++ (b6 ++ b7))))))
  have hlen : bs.length = 78 := by simp [bs, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  have hmerge :
      ptsTo outPtr .full bs =
        (ptsTo outPtr .full b0 ∗ ptsTo (outPtr + 16#64) .full b1 ∗
          ptsTo (outPtr + 32#64) .full b2 ∗ ptsTo (outPtr + 48#64) .full b3 ∗
          ptsTo (outPtr + 64#64) .full b4 ∗ ptsTo (outPtr + 72#64) .full b5 ∗
          ptsTo (outPtr + 76#64) .full b6 ∗ ptsTo (outPtr + 77#64) .full b7) := by
    simp only [bs]
    rw [ptsTo_append (bs1 := b0) (by simp [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]), hb0,
      show BitVec.ofNat 64 16 = 16#64 from rfl,
      ptsTo_append (bs1 := b1) (by simp [hb1, hb2, hb3, hb4, hb5, hb6, hb7]), hb1,
      show (outPtr + 16#64) + BitVec.ofNat 64 16 = outPtr + 32#64 by bv_omega,
      ptsTo_append (bs1 := b2) (by simp [hb2, hb3, hb4, hb5, hb6, hb7]), hb2,
      show (outPtr + 32#64) + BitVec.ofNat 64 16 = outPtr + 48#64 by bv_omega,
      ptsTo_append (bs1 := b3) (by simp [hb3, hb4, hb5, hb6, hb7]), hb3,
      show (outPtr + 48#64) + BitVec.ofNat 64 16 = outPtr + 64#64 by bv_omega,
      ptsTo_append (bs1 := b4) (by simp [hb4, hb5, hb6, hb7]), hb4,
      show (outPtr + 64#64) + BitVec.ofNat 64 8 = outPtr + 72#64 by bv_omega,
      ptsTo_append (bs1 := b5) (by simp [hb5, hb6, hb7]), hb5,
      show (outPtr + 72#64) + BitVec.ofNat 64 4 = outPtr + 76#64 by bv_omega,
      ptsTo_append (bs1 := b6) (by simp [hb6, hb7]), hb6,
      show (outPtr + 76#64) + BitVec.ofNat 64 1 = outPtr + 77#64 by bv_omega]
  refine Entails.trans (by sep_perm) ?_
  rw [← hmerge]
  unfold AtHwcapOut
  exact Entails.trans (pure_sepConj_intro_left hlen Entails.rfl)
    (sepExists_intro (fun bs => ⌜bs.length = 78⌝ ∗ ptsTo outPtr .full bs) bs)

private inductive AbsVal where
  | unk
  | sym (s : SymId)
  | pageHi (s : SymId)
  | pageLo (s : SymId)
  | const64 (v : BitVec 64)
  | outOff (off : BitVec 64)
  deriving DecidableEq

private def AbsVal.Denote (symAddr : SymId → BitVec 64) (outPtr : BitVec 64) :
    AbsVal → Val → Prop
  | .unk, _ => True
  | .sym s, v => v = .int .w64 (symAddr s)
  | .pageHi s, v => v = .int .w64 (symAddr s &&& 0xfffffffffffff000#64)
  | .pageLo s, v => v = .int .w64 (symAddr s &&& 0x0000000000000fff#64)
  | .const64 c, v => v = .int .w64 c
  | .outOff off, v => v = .int .w64 (outPtr + off)

private inductive EnvMatch (symAddr : SymId → BitVec 64) (outPtr : BitVec 64) :
    List AbsVal → List Val → Prop where
  | nil : EnvMatch symAddr outPtr [] []
  | cons {av aenv v env} :
      av.Denote symAddr outPtr v → EnvMatch symAddr outPtr aenv env →
      EnvMatch symAddr outPtr (av :: aenv) (v :: env)

private theorem envMatch_get {symAddr : SymId → BitVec 64} {outPtr : BitVec 64}
    {aenv : List AbsVal} {env : List Val}
    (hmatch : EnvMatch symAddr outPtr aenv env)
    {i : Nat} {av : AbsVal} (hget : aenv[i]? = some av) :
    av.Denote symAddr outPtr (envGet env i) := by
  induction hmatch generalizing i with
  | nil => simp at hget
  | cons hhd htl ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          simpa [envGet] using hhd
      | succ n =>
          simp only [List.getElem?_cons_succ] at hget
          simpa [envGet] using ih hget

private def stepAbsPure (op : CorePureOp) (args : List VarId) (aenv : List AbsVal) : AbsVal :=
  match op, args with
  | .symAddr s off, [] => if off == 0 then .sym s else .unk
  | .const .w64 c, [] => .const64 c
  | .bin .and .w64, [a, b] =>
      match aenv[a]?, aenv[b]? with
      | some (.sym s), some (.const64 c) =>
          if c == 0xfffffffffffff000#64 then .pageHi s
          else if c == 0x0000000000000fff#64 then .pageLo s
          else .unk
      | _, _ => .unk
  | .bin .add .w64, [a, b] =>
      match aenv[a]?, aenv[b]? with
      | some (.pageHi s1), some (.pageLo s2) =>
          if s1 == s2 then .sym s1 else .unk
      | some (.outOff o), some (.const64 c) => .outOff (o + c)
      | _, _ => .unk
  | _, _ => .unk

private theorem stepAbsPure_sound {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {outPtr : BitVec 64}
    {aenv : List AbsVal} {env : List Val}
    (hmatch : EnvMatch symAddr outPtr aenv env)
    (op : CorePureOp) (args : List VarId) :
    (stepAbsPure op args aenv).Denote symAddr outPtr
      (evalCorePureOp symAddr ab tls op (envGetList env args)) := by
  cases op with
  | symAddr s off =>
      cases args with
      | nil =>
          by_cases hoff : off = 0
          · subst hoff
            simp [stepAbsPure, AbsVal.Denote, evalCorePureOp]
          · simp [stepAbsPure, beq_false_of_ne hoff, AbsVal.Denote]
      | cons _ _ => simp [stepAbsPure, AbsVal.Denote]
  | const w c =>
      cases w with
      | w64 =>
          cases args with
          | nil => simp [stepAbsPure, AbsVal.Denote, evalCorePureOp]
          | cons _ _ => simp [stepAbsPure, AbsVal.Denote]
      | _ => simp [stepAbsPure, AbsVal.Denote]
  | bin bop w =>
      cases bop <;> cases w <;> try (simp [stepAbsPure, AbsVal.Denote]; done)
      · -- add .w64
        rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [stepAbsPure, AbsVal.Denote]; done)
        simp only [stepAbsPure]
        cases ha : aenv[a]? with
        | none => trivial
        | some va =>
            cases hb : aenv[b]? with
            | none => cases va <;> trivial
            | some vb =>
                have hda := envMatch_get hmatch ha
                have hdb := envMatch_get hmatch hb
                cases va <;> cases vb <;> try trivial
                · rename_i s1 s2
                  dsimp only [AbsVal.Denote] at hda hdb
                  by_cases heq : s1 = s2
                  · subst heq
                    simp only [beq_self_eq_true, ↓reduceIte, AbsVal.Denote, envGetList, List.map,
                      hda, hdb, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
                      List.getElem?_cons_succ, Option.getD_some, evalBinOp, Val.asInt, ↓reduceDIte]
                    exact congrArg (Val.int .w64) (AtomSep.Pure.pageOf_add_lo12Of (symAddr s1))
                  · simp [beq_false_of_ne heq, AbsVal.Denote]
                · rename_i o c
                  dsimp only [AbsVal.Denote] at hda hdb
                  simp only [AbsVal.Denote, envGetList, List.map, hda, hdb, evalCorePureOp,
                    argAt, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                    Option.getD_some, evalBinOp, Val.asInt, ↓reduceDIte]
                  exact congrArg (Val.int .w64) (BitVec.add_assoc outPtr o c)
      · -- and .w64
        rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [stepAbsPure, AbsVal.Denote]; done)
        simp only [stepAbsPure]
        cases ha : aenv[a]? with
        | none => trivial
        | some va =>
            cases hb : aenv[b]? with
            | none => cases va <;> trivial
            | some vb =>
                have hda := envMatch_get hmatch ha
                have hdb := envMatch_get hmatch hb
                cases va <;> cases vb <;> try trivial
                rename_i s c
                dsimp only [AbsVal.Denote] at hda hdb
                by_cases hc1 : c = 0xfffffffffffff000#64
                · subst hc1
                  simp only [beq_self_eq_true, ↓reduceIte, AbsVal.Denote, envGetList, List.map,
                    hda, hdb, evalCorePureOp, argAt, List.getD, List.getElem?_cons_zero,
                    List.getElem?_cons_succ, Option.getD_some, evalBinOp, Val.asInt, ↓reduceDIte]
                · by_cases hc2 : c = 0x0000000000000fff#64
                  · subst hc2
                    simp only [beq_false_of_ne hc1, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true,
                      AbsVal.Denote, envGetList, List.map, hda, hdb, evalCorePureOp, argAt,
                      List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                      evalBinOp, Val.asInt, ↓reduceDIte]
                  · simp [beq_false_of_ne hc1, beq_false_of_ne hc2, AbsVal.Denote]
  | _ => simp [stepAbsPure, AbsVal.Denote]

private theorem markSlot_shape {slots slots' : List (BitVec 64 × MemW × Bool)}
    {off : BitVec 64} {w : MemW} (h : markSlot slots off w = some slots') :
    slots'.map (fun s => (s.1, s.2.1)) = slots.map (fun s => (s.1, s.2.1)) := by
  induction slots generalizing slots' with
  | nil => simp [markSlot] at h
  | cons hd tl ih =>
      rcases hd with ⟨o, w0, d⟩
      unfold markSlot at h
      split at h
      · cases h; rfl
      · cases hrec : markSlot tl off w with
        | none => simp [hrec] at h
        | some tl' =>
            simp only [hrec, Option.map_some, Option.some.injEq] at h
            subst h
            simp [ih hrec]

private def checkAtHwcapOps : List Op → List AbsVal → List (BitVec 64 × MemW × Bool) → Bool
  | [], _, slots => slots.all (fun s => s.2.2)
  | .pure op args :: rest, aenv, slots =>
      checkAtHwcapOps rest (stepAbsPure op args aenv :: aenv) slots
  | .isaRaw id _ :: rest, aenv, slots =>
      match arm64RawTable id with
      | some (_, _, [_]) => checkAtHwcapOps rest (.unk :: aenv) slots
      | _ => false
  | .load w addrVar :: rest, aenv, slots =>
      match aenv[addrVar]? with
      | some (.sym s) =>
          if s < 34 && w == atHwcapRoWidth s then
            checkAtHwcapOps rest (.unk :: aenv) slots
          else
            false
      | _ => false
  | .store w addrVar _ :: rest, aenv, slots =>
      match aenv[addrVar]? with
      | some (.outOff off) =>
          match markSlot slots off w with
          | some slots' => checkAtHwcapOps rest aenv slots'
          | none => false
      | _ => false
  | _ :: _, _, _ => false

private theorem wpOps_of_checkAtHwcapOps
    {pl : LinkPlacement} {outPtr : BitVec 64} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops : List Op} {aenv : List AbsVal} {env : List Val}
    {slots : List (BitVec 64 × MemW × Bool)} {k : List Val → SepProp}
    (hchk : checkAtHwcapOps ops aenv slots = true)
    (hshape : slots.map (fun s => (s.1, s.2.1)) = atHwcapInitSlots.map (fun s => (s.1, s.2.1)))
    (hmatch : EnvMatch (atHwcapEnvCtx pl).symAddr outPtr aenv env)
    (hk : ∀ env', AtHwcapOut outPtr ⊢ k env') :
    (AtHwcapRoCtx pl ∗ slotsSep outPtr slots) ⊢
      wpOps arm64V4Arch .erased (atHwcapEnvCtx pl) cfg ab onExit ops env k := by
  induction ops generalizing aenv env slots with
  | nil =>
      simp only [checkAtHwcapOps] at hchk
      refine Entails.trans (Entails.trans (by sep_frame) (doneSlots_to_atHwcapOut outPtr slots hshape hchk)) (hk env)
  | cons op rest ih =>
      cases op with
      | pure pop args =>
          simp only [checkAtHwcapOps] at hchk
          refine wpOps_pure_erased_step_val (A := arm64V4Arch) rfl ?_
          exact ih hchk hshape (EnvMatch.cons (stepAbsPure_sound hmatch pop args) hmatch)
      | isaRaw id args =>
          simp only [checkAtHwcapOps] at hchk
          cases htab : arm64RawTable id with
          | none => simp [htab] at hchk
          | some entry =>
              rcases entry with ⟨eff, timing, retTys⟩
              rcases retTys with _ | ⟨ty, _ | _⟩
              · simp [htab] at hchk
              · simp only [htab] at hchk
                refine wpOps_cons_isaRaw_erased (eff := eff) (timing := timing) (retTys := [ty]) htab ?_
                intro outs _ hlen
                rcases outs with _ | ⟨v, _ | _⟩
                · simp at hlen
                · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
                  exact ih hchk hshape (EnvMatch.cons trivial hmatch)
                · simp at hlen
              · simp [htab] at hchk
      | load w addrVar =>
          simp only [checkAtHwcapOps] at hchk
          cases ha : aenv[addrVar]? with
          | none => simp [ha] at hchk
          | some av =>
              cases av with
              | sym s =>
                  simp only [ha, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
                  split at hchk
                  · rename_i hcond
                    rcases hcond with ⟨hs, rfl⟩
                    have haddr : (envGet env addrVar).as64 = pl.atomAddr (atHwcapRoAtom s).id := by
                      have hd : envGet env addrVar = .int .w64 ((atHwcapEnvCtx pl).symAddr s) :=
                        envMatch_get hmatch ha
                      rw [hd]
                      simp [atHwcapEnvCtx, hs, Val.as64]
                    have hdupRo : AtHwcapRoCtx pl ⊢ AtHwcapRoCtx pl ∗ AtHwcapRoCtx pl :=
                      Entails.trans (SepPersistent.persistent (P := AtHwcapRoCtx pl))
                        (by rw [pers_dup_box]; exact sepConj_mono (pers_elim _) (pers_elim _))
                    have hdup : (AtHwcapRoCtx pl ∗ slotsSep outPtr slots) ⊢
                        (ptsTo (pl.atomAddr (atHwcapRoAtom s).id) .discarded
                            ((atHwcapRoAtom s).bytes.take (atHwcapRoWidth s).bytes) ∗
                          (AtHwcapRoCtx pl ∗ slotsSep outPtr slots)) := by
                      refine Entails.trans (sepConj_mono_left _ hdupRo) ?_
                      refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _ (atHwcapRoCtx_ptsTo pl s hs))) ?_
                      sep_perm
                    refine Entails.trans hdup ?_
                    refine wpOps_load_ptsTo_erased (A := arm64V4Arch) haddr
                      (atHwcapRoAtom_take_len s hs) ?_
                    refine Entails.trans (sepConj_elim_right _ _) ?_
                    exact ih hchk hshape (EnvMatch.cons trivial hmatch)
                  · simp at hchk
              | _ => simp [ha] at hchk
      | store w addrVar valVar =>
          simp only [checkAtHwcapOps] at hchk
          cases ha : aenv[addrVar]? with
          | none => simp [ha] at hchk
          | some av =>
              cases av with
              | outOff off =>
                  simp only [ha] at hchk
                  cases hm : markSlot slots off w with
                  | none => simp [hm] at hchk
                  | some slots' =>
                      simp only [hm] at hchk
                      have haddr : (envGet env addrVar).as64 = outPtr + off := by
                        have hd : envGet env addrVar = .int .w64 (outPtr + off) :=
                          envMatch_get hmatch ha
                        rw [hd]
                      rcases slotsSep_store_step (outPtr := outPtr) hm with ⟨R, hsplit, hjoin⟩
                      have hpre : (AtHwcapRoCtx pl ∗ slotsSep outPtr slots) ⊢
                          (ptsToUninit (outPtr + off) w.bytes ∗ (AtHwcapRoCtx pl ∗ R)) :=
                        Entails.trans (sepConj_mono_right _ hsplit) (by sep_perm)
                      refine Entails.trans hpre ?_
                      refine wpOps_store_uninit_erased (A := arm64V4Arch) haddr ?_
                      have hpost :
                          (ptsTo (outPtr + off) .full (Val.encodeLE w (envGet env valVar)) ∗
                            (AtHwcapRoCtx pl ∗ R)) ⊢
                            (AtHwcapRoCtx pl ∗ slotsSep outPtr slots') := by
                        refine Entails.trans (by sep_perm :
                          _ ⊢ AtHwcapRoCtx pl ∗
                            (R ∗ ptsTo (outPtr + off) .full (Val.encodeLE w (envGet env valVar)))) ?_
                        exact sepConj_mono_right _ (hjoin _ (Val.encodeLE_length w _))
                      refine Entails.trans hpost ?_
                      exact ih hchk ((markSlot_shape hm).trans hshape) hmatch
              | _ => simp [ha] at hchk
      | _ => simp [checkAtHwcapOps] at hchk

private theorem atHwcap_ops_checked :
    checkAtHwcapOps (atHwcap_l2.blocks[0]!.ops) [.outOff 0#64, .unk, .unk] atHwcapInitSlots = true := by
  decide +kernel

/-! ## Verification -/

/-- Atom-level verification of `<AtHwcap as From<AuxVec>>::from`. -/
theorem at_hwcap_from_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outPtr : BitVec 64) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4fromAtom.id)
      (CodeAtomLoaded
          rNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4fromAtom
          pl ∗
        AtHwcapRoCtx pl)
      (atHwcapFromSpec outPtr) := by
  let envCtx := atHwcapEnvCtx pl
  have hLower :
      Arm64AbiLowerSoundTermNoTpidr onExit (pl.atomAddr atHwcapAtom.id)
        (CodeAtomLoaded atHwcapAtom pl) envCtx (aapcs64Sret 2) 0 .sysv atHwcap_l2 := by
    refine atHwcap_lower_l2 onExit pl (CodeAtomLoaded atHwcapAtom pl) envCtx Entails.rfl ?_
    intro s hs
    simp only [envCtx, atHwcapEnvCtx, hs, ↓reduceIte]
    match s with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31
    | 32 | 33 => rfl
    | s + 34 => exact absurd hs (Nat.not_lt.mpr (Nat.le_add_left 34 s))
  let v4Spec : V4CallSpec SepProp := {
    cc := ccIdAapcs64Sret
    pre := fun args =>
      ⌜∃ x0 x1, args = [.int .w64 x0, .int .w64 x1, .int .w64 outPtr]⌝ ∗
        AtHwcapRoCtx pl ∗ ptsToUninit outPtr 78
    post := fun _ _ => AtHwcapOut outPtr
  }
  let innerSpec : AbiSpec := {
    stackNeed := 0
    pre := fun rb => AtHwcapRoCtx pl ∗ (atHwcapFromSpec outPtr).pre rb
    post := (atHwcapFromSpec outPtr).post
  }
  have hInner : AbiCallOk onExit (pl.atomAddr atHwcapAtom.id)
      (CodeAtomLoaded atHwcapAtom pl) innerSpec .sysv := by
    refine abiCallOk_of_v4_noTpidr_noAllocas rfl (v4Spec := v4Spec)
      (Nat.le_refl 0) ?_ ?_ hLower ?_
    · intro rb
      simp only [innerSpec, atHwcapFromSpec, v4Spec]
      have hpull : (AtHwcapRoCtx pl ∗ ⌜rb.x8 = outPtr ∧ outPtr.toNat + 78 ≤ 2 ^ 64⌝ ∗
          ptsToUninit outPtr 78) ⊢
          (⌜rb.x8 = outPtr ∧ outPtr.toNat + 78 ≤ 2 ^ 64⌝ ∗
            (AtHwcapRoCtx pl ∗ ptsToUninit outPtr 78)) := by sep_perm
      refine Entails.trans hpull (pure_sepConj_elim_left ?_)
      rintro ⟨hx8, _⟩
      refine pure_sepConj_intro_left ?_ Entails.rfl
      exact ⟨rb.x0, rb.x1, by rw [← hx8]; rfl⟩
    · intro _ _
      exact Entails.rfl
    · intro args ab
      simp only [v4Spec]
      refine pure_sepConj_elim_left ?_
      rintro ⟨x0, x1, rfl⟩
      refine wpFnTerm_enter_erased (A := arm64V4Arch) (blk := atHwcap_l2.blocks[0]!) (by rfl) ?_
      refine Entails.trans (sepConj_mono_right _ (ptsToUninit_to_initSlots outPtr)) ?_
      have hmatch :
          EnvMatch envCtx.symAddr outPtr [.outOff 0#64, .unk, .unk]
            ([.int .w64 x0, .int .w64 x1, .int .w64 outPtr].reverse) :=
        EnvMatch.cons (by simp [AbsVal.Denote, BitVec.add_zero])
          (EnvMatch.cons trivial (EnvMatch.cons trivial EnvMatch.nil))
      refine wpOps_of_checkAtHwcapOps atHwcap_ops_checked rfl hmatch ?_
      intro env'
      exact wpTerm_ret_erased (A := arm64V4Arch) Entails.rfl
  rw [AbiCallOk.def_iff] at hInner ⊢
  intro rb cap hsp hcap
  exact Reaches.mono_pre (by dsimp only [innerSpec]; sep_perm) (hInner rb cap hsp hcap)

#derive_fn_specs sym "_RNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4from"
  from at_hwcap_from_atom_ok as at_hwcap_from_sym_ok

end VerifiedLibraries.RustStd

end
