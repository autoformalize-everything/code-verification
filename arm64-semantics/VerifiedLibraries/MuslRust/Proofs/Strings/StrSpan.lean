/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Strings.StrBasic
public import VerifiedLibraries.MuslRust.Proofs.Strings.StrSpanPure
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.BV.BitOpsEval

/-!
# Musl `strspn` Proof (`VerifiedLibraries.MuslRust.Proofs.Strings.StrSpan`)

Placement-generic AtomSep machine-code proof for `strspn` (`38` insns: `0`/`1`-byte fast paths
plus `256`-bit stack bitset initialized from `strspn_rodata_s4Atom`) in `MuslRustAtoms`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Local Slice & Bit Helpers -/

private theorem ubfx_6_2_and_byte' (b : BitVec 8) :
    BitVec.zeroExtend 64 b >>> 6 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 2 - 1) =
      BitVec.ofNat 64 (b.toNat / 64) := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  have h3 : (BitVec.ofNat 64 (Nat.shiftLeft 1 2 - 1)).toNat = 3 := by decide
  rw [BitVec.toNat_and, h3, BitVec.toNat_ushiftRight, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b.toNat / 64 < 2 ^ 64)]
  have hcases : b.toNat / 2 ^ 6 = 0 ∨ b.toNat / 2 ^ 6 = 1 ∨ b.toNat / 2 ^ 6 = 2 ∨ b.toNat / 2 ^ 6 = 3 := by omega
  rcases hcases with h | h | h | h <;> simp [h] <;> omega

private theorem readSlice_cstr_zero' {s pad : List (BitVec 8)} :
    AtomSep.Pure.readSlice (s ++ [0#8] ++ pad) s.length 1 = [0#8] := by
  have hdrop : (s ++ [0#8] ++ pad).drop s.length = 0#8 :: pad := by simp
  rw [AtomSep.Pure.readSlice, hdrop]; rfl

private theorem readSlice_cstr_at' {s pad : List (BitVec 8)} {i : Nat} (hi : i < s.length) :
    AtomSep.Pure.readSlice (s ++ [0#8] ++ pad) i 1 = [s[i]] := by
  have hlt : i < (s ++ [0#8] ++ pad).length := by simp; omega
  have hdrop := List.drop_eq_getElem_cons hlt
  have hget : (s ++ [0#8] ++ pad)[i]'hlt = s[i] := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi]
  rw [AtomSep.Pure.readSlice, hdrop, hget]; rfl

private theorem reaches_unfocus_ro' {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {base addr : BitVec 64} {dq : Dfrac} {fullBs sliceBs : List (BitVec 8)} {off len : Nat}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hslice : sliceBs = AtomSep.Pure.readSlice fullBs off len)
    (hPerm : P ⊢ (ptsTo addr dq sliceBs ∗ PtsToFocusedRest base dq fullBs off len) ∗ R)
    (hNext : Reaches onExit pc (ptsTo base dq fullBs ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hPerm (sepConj_mono (ptsTo_unfocus_ro haddr hslice) (Entails.refl _))) hNext

private theorem reaches_unfocus_write' {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {base addr : BitVec 64} {dq : Dfrac} {fullBs patch outBs : List (BitVec 8)} {off len : Nat}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hlen : patch.length = len)
    (hout : AtomSep.Pure.writeSlice fullBs off patch = outBs)
    (hPerm : P ⊢ (ptsTo addr dq patch ∗ PtsToFocusedRest base dq fullBs off len) ∗ R)
    (hNext : Reaches onExit pc (ptsTo base dq outBs ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hPerm (sepConj_mono (ptsTo_unfocus_write haddr hlen hout) (Entails.refl _))) hNext

/-! ## 2. Machine-Code Proof: `strspn` -/

private theorem strspn_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sPtr aPtr : BitVec 64) (dqS dqA : Dfrac) (s sPad a aPad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strspnAtom.id)
      (CodeAtomLoaded strspnAtom pl ∗ RODataAtomLoaded strspn_rodata_s4Atom pl)
      (strspnSpec sPtr aPtr dqS dqA s sPad a aPad) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [strspnSpec]
  sym_open_inv [cstrPtsTo] as ⟨hx0, hx1, hsLt, haLt, hsNo0, hsBound, haNo0, haBound⟩
  subst hx0; subst hx1
  have hlenS : (s ++ [0#8] ++ sPad).length = s.length + 1 + sPad.length := by simp; omega
  have hlenA : (a ++ [0#8] ++ aPad).length = a.length + 1 + aPad.length := by simp; omega
  sym_stack_alloc 32
  sym_steps
  have hRodataZero :
      leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice strspn_rodata_s4Atom.bytes 0 32) 0) ++
        leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice strspn_rodata_s4Atom.bytes 0 32) 16) =
      List.replicate 32 0#8 := by decide
  rw [hRodataZero]
  -- At `cbz w2, 0x90`
  sym_branch ha0Zero
  · -- `a = []`: jump to `+0x90`, return 0
    have haNil : a = [] := by
      cases a with
      | nil => rfl
      | cons b rest =>
        have ha0 : (AtomSep.Pure.readSlice ((b :: rest) ++ [0#8] ++ aPad) 0 1).getD 0 0#8 = b := by simp
        rw [ha0] at ha0Zero
        have hb0 := bv8_eq_zero_of_zext64 (beq_iff_eq.mp ha0Zero)
        exact absurd (hb0 ▸ List.mem_cons_self) haNo0
    subst haNil
    sym_steps
    stack_frame join (rb0.sp - 32#64)
    sym_stack_free
    dsimp only [cstrPtsTo]
    sym_ret
    · simp [bytesSpn_nil_acc]
  · cases a with
    | nil =>
      have h0 : (AtomSep.Pure.readSlice ([] ++ [0#8] ++ aPad) 0 1).getD 0 0#8 = 0#8 := by simp
      rw [h0] at ha0Zero; exact absurd ha0Zero (by decide)
    | cons a0 aRest =>
      have ha0Ne : a0 ≠ 0#8 := fun h => haNo0 (h ▸ List.mem_cons_self)
      have ha0Slice : (AtomSep.Pure.readSlice ((a0 :: aRest) ++ [0#8] ++ aPad) 0 1).getD 0 0#8 = a0 := by simp
      sym_steps
      -- At `cbz w3, 0x50`
      sym_branch ha1Zero
      · -- `aRest = []`: 1-byte fast path at `+0x50`
        have haRestNil : aRest = [] := by
          cases aRest with
          | nil => rfl
          | cons a1 a2 =>
            have ha1 : (AtomSep.Pure.readSlice ((a0 :: a1 :: a2) ++ [0#8] ++ aPad) 1 1).getD 0 0#8 = a1 := by
              simp [AtomSep.Pure.readSlice]
            rw [ha1] at ha1Zero
            have ha10 := bv8_eq_zero_of_zext64 (beq_iff_eq.mp ha1Zero)
            exact absurd (List.mem_cons_of_mem a0 (ha10 ▸ List.mem_cons_self)) haNo0
        subst haRestNil
        sym_steps 1
        have hFast : ∀ (m j : Nat) (hm : j + m = s.length) (rbL : MachineRegs),
            CalleeSavedPreserved rb0 { rbL with sp := rb0.sp } →
            Reaches onExit (pl.atomAddr strspnAtom.id + 0x54#64)
              (CodeAtomLoaded strspnAtom pl ∗ RODataAtomLoaded strspn_rodata_s4Atom pl ∗
                regsOwn { rbL with
                  x0 := rb0.x0,
                  x2 := BitVec.zeroExtend 64 a0,
                  x3 := rb0.x0 + BitVec.ofNat 64 j,
                  x30 := rb0.x30,
                  sp := rb0.sp - 32#64 } ∗
                ptsTo rb0.x0 dqS (s ++ [0#8] ++ sPad) ∗
                ptsTo (rb0.sp - 32#64) .full (List.replicate 32 0#8) ∗
                StackBelow (rb0.sp - 32#64) 0 ∗
                ptsTo rb0.x1 dqA ([a0] ++ [0#8] ++ aPad))
              fun pc' =>
                ⌜pc' = rb0.x30⌝ ∗
                sepExists fun rb' =>
                  ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                  regsOwn rb' ∗ StackBelow rb0.sp 32 ∗
                  ⌜rb'.x0 = BitVec.ofNat 64 (j + bytesSpn (s.drop j) [a0])⌝ ∗
                  cstrPtsTo rb0.x0 dqS s sPad ∗
                  cstrPtsTo rb0.x1 dqA [a0] aPad := by
          intro m
          induction m with
          | zero =>
            intro j hm rbL hcs
            have hjEq : j = s.length := by omega
            subst hjEq
            rw [ptsTo_focus_eq_simplified (base := rb0.x0) (addr := rb0.x0 + BitVec.ofNat 64 s.length)
              (dq := dqS) (fullBs := s ++ [0#8] ++ sPad) (off := s.length) (len := 1) (sliceBs := [0#8])
              rfl (by rw [hlenS]; omega) readSlice_cstr_zero']
            sym_steps
            refine reaches_unfocus_ro' (base := rb0.x0) (addr := rb0.x0 + BitVec.ofNat 64 s.length)
              (dq := dqS) (fullBs := s ++ [0#8] ++ sPad) (off := s.length) (len := 1) (sliceBs := [0#8])
              rfl readSlice_cstr_zero'.symm (by sep_perm) ?_
            sym_branch hNe
            · sym_steps
              stack_frame join (rb0.sp - 32#64)
              sym_stack_free
              dsimp only [cstrPtsTo]
              sym_ret
              · simp only [bytesSpn, Nat.add_zero]; bv_omega
            · exfalso
              have hEq : BitVec.truncate 32 0#64 = BitVec.zeroExtend 32 a0 :=
                Classical.byContradiction fun hne => by
                  have h := bne_iff_ne.mpr hne; rw [hNe] at h; exact absurd h (by decide)
              have h0 : BitVec.truncate 32 0#64 = BitVec.zeroExtend 32 (0#8 : BitVec 8) := by decide
              rw [h0] at hEq
              exact ha0Ne (bv8_eq_of_zext32_eq hEq).symm
          | succ m ih =>
            intro j hm rbL hcs
            have hjLt : j < s.length := by omega
            rw [ptsTo_focus_eq_simplified (base := rb0.x0) (addr := rb0.x0 + BitVec.ofNat 64 j)
              (dq := dqS) (fullBs := s ++ [0#8] ++ sPad) (off := j) (len := 1) (sliceBs := [s[j]])
              rfl (by rw [hlenS]; omega) (readSlice_cstr_at' hjLt)]
            sym_steps
            refine reaches_unfocus_ro' (base := rb0.x0) (addr := rb0.x0 + BitVec.ofNat 64 j)
              (dq := dqS) (fullBs := s ++ [0#8] ++ sPad) (off := j) (len := 1) (sliceBs := [s[j]])
              rfl (readSlice_cstr_at' hjLt).symm (by sep_perm) ?_
            sym_branch hNe
            · have hsjNe : s[j] ≠ a0 := by
                intro heq; rw [heq, bne_self_eq_false] at hNe; exact absurd hNe (by decide)
              sym_steps
              stack_frame join (rb0.sp - 32#64)
              sym_stack_free
              dsimp only [cstrPtsTo]
              sym_ret
              · rw [bytesSpn_drop_step hjLt, ite_eq_right (by simpa using hsjNe), Nat.add_zero]; bv_omega
            · have hsjEq : s[j] = a0 := by
                have hEq : BitVec.zeroExtend 32 s[j] = BitVec.zeroExtend 32 a0 :=
                  Classical.byContradiction fun hne => by
                    have h := bne_iff_ne.mpr hne; rw [hNe] at h; exact absurd h (by decide)
                exact bv8_eq_of_zext32_eq hEq
              sym_steps 2
              sym_bind_regs rbN
              have hnext := ih (j + 1) (by omega) rbN { hcs with sp_eq := rfl }
              refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post ?_ hnext)
              intro pc'
              refine sepConj_mono (Entails.refl _) (sepExists_mono fun rb' =>
                sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                  (sepConj_mono (pure_elim fun hr => pure_intro ?_) (Entails.refl _)))))
              rw [hr, bytesSpn_drop_step hjLt, ite_eq_left (by simp [hsjEq])]
              congr 1; omega
        rw [ha0Slice]
        sym_bind_regs rbFast0
        have hF := hFast s.length 0 (by omega) rbFast0 {}
        simp only [BitVec.add_zero, Nat.zero_add, List.drop_zero] at hF
        exact Reaches.mono_pre (by sep_perm) hF
      · -- `aRest ≠ []`: general 256-bit bitset path (`+0x2c`)
        -- Loop 2 at `+0x6c`: scan `s` from index `j`
        have hLoop2 : ∀ (bs : List (BitVec 8)) (hbsLen : bs.length = 32)
            (hInv : ∀ c : BitVec 8, bitsetHas bs c = decide (c ∈ (a0 :: aRest)))
            (m j : Nat) (hm : j + m = s.length) (rbL : MachineRegs),
            CalleeSavedPreserved rb0 { rbL with sp := rb0.sp } →
            Reaches onExit (pl.atomAddr strspnAtom.id + 0x6c#64)
              (CodeAtomLoaded strspnAtom pl ∗ RODataAtomLoaded strspn_rodata_s4Atom pl ∗
                regsOwn { rbL with
                  x0 := rb0.x0,
                  x3 := rb0.x0 + BitVec.ofNat 64 j,
                  x4 := rb0.sp - 32#64,
                  x30 := rb0.x30,
                  sp := rb0.sp - 32#64 } ∗
                ptsTo rb0.x0 dqS (s ++ [0#8] ++ sPad) ∗
                ptsTo (rb0.sp - 32#64) .full bs ∗
                StackBelow (rb0.sp - 32#64) 0 ∗
                ptsTo rb0.x1 dqA ((a0 :: aRest) ++ [0#8] ++ aPad))
              fun pc' =>
                ⌜pc' = rb0.x30⌝ ∗
                sepExists fun rb' =>
                  ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                  regsOwn rb' ∗ StackBelow rb0.sp 32 ∗
                  ⌜rb'.x0 = BitVec.ofNat 64 (j + bytesSpn (s.drop j) (a0 :: aRest))⌝ ∗
                  cstrPtsTo rb0.x0 dqS s sPad ∗
                  cstrPtsTo rb0.x1 dqA (a0 :: aRest) aPad := by
          intro bs hbsLen hInv m
          induction m with
          | zero =>
            intro j hm rbL hcs
            have hjEq : j = s.length := by omega
            subst hjEq
            rw [ptsTo_focus_eq_simplified (base := rb0.x0) (addr := rb0.x0 + BitVec.ofNat 64 s.length)
              (dq := dqS) (fullBs := s ++ [0#8] ++ sPad) (off := s.length) (len := 1) (sliceBs := [0#8])
              rfl (by rw [hlenS]; omega) readSlice_cstr_zero']
            sym_steps
            refine reaches_unfocus_ro' (base := rb0.x0) (addr := rb0.x0 + BitVec.ofNat 64 s.length)
              (dq := dqS) (fullBs := s ++ [0#8] ++ sPad) (off := s.length) (len := 1) (sliceBs := [0#8])
              rfl readSlice_cstr_zero'.symm (by sep_perm) ?_
            stack_frame join (rb0.sp - 32#64)
            sym_stack_free
            dsimp only [cstrPtsTo]
            sym_ret
            · simp only [bytesSpn, Nat.add_zero]; bv_omega
          | succ m ih =>
            intro j hm rbL hcs
            have hjLt : j < s.length := by omega
            have hsjNe : s[j] ≠ 0#8 := fun h0 => hsNo0 (h0 ▸ List.getElem_mem hjLt)
            rw [ptsTo_focus_eq_simplified (base := rb0.x0) (addr := rb0.x0 + BitVec.ofNat 64 j)
              (dq := dqS) (fullBs := s ++ [0#8] ++ sPad) (off := j) (len := 1) (sliceBs := [s[j]])
              rfl (by rw [hlenS]; omega) (readSlice_cstr_at' hjLt)]
            sym_steps
            refine reaches_unfocus_ro' (base := rb0.x0) (addr := rb0.x0 + BitVec.ofNat 64 j)
              (dq := dqS) (fullBs := s ++ [0#8] ++ sPad) (off := j) (len := 1) (sliceBs := [s[j]])
              rfl (readSlice_cstr_at' hjLt).symm (by sep_perm) ?_
            simp only [ubfx_6_2_and_byte']
            sym_branch hZero
            · exfalso
              exact hsjNe (bv8_eq_zero_of_zext64 (beq_iff_eq.mp hZero))
            · have hwLt : s[j].toNat / 64 < 4 := by have := s[j].isLt; omega
              let w := s[j].toNat / 64
              let wVal := word64OfBytesLE bs (8 * w)
              have hSliceW : AtomSep.Pure.readSlice bs (8 * w) 8 = leBytes64 wVal :=
                (AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega)).symm
              rw [ptsTo_focus_eq_simplified (base := rb0.sp - 32#64)
                (addr := rb0.sp - 32#64 + (BitVec.ofNat 64 w <<< 3))
                (dq := .full) (fullBs := bs) (off := 8 * w) (len := 8) (sliceBs := leBytes64 wVal)
                (by rw [lsl_shift_addr]) (by omega) hSliceW]
              sym_steps
              refine reaches_unfocus_ro' (base := rb0.sp - 32#64)
                (addr := rb0.sp - 32#64 + (BitVec.ofNat 64 w <<< 3))
                (dq := .full) (fullBs := bs) (off := 8 * w) (len := 8) (sliceBs := leBytes64 wVal)
                (by rw [lsl_shift_addr]) hSliceW.symm (by sep_perm) ?_
              sym_branch hBitOne
              · -- `tbnz w1, #0, 0x68`: bit is 1 (`s[j] ∈ a0 :: aRest`), advance `j + 1`
                have hMem : s[j] ∈ (a0 :: aRest) := by
                  have hbt := hInv s[j]
                  have hbit : bitsetHas bs s[j] = true := by
                    unfold bitsetHas
                    rw [← getLsbD_zero_trunc32_shr]
                    simpa [wVal, w] using hBitOne
                  rw [hbit] at hbt
                  exact of_decide_eq_true hbt.symm
                sym_steps 1
                sym_bind_regs rbN
                have hnext := ih (j + 1) (by omega) rbN { hcs with sp_eq := rfl }
                refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post ?_ hnext)
                intro pc'
                refine sepConj_mono (Entails.refl _) (sepExists_mono fun rb' =>
                  sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                    (sepConj_mono (pure_elim fun hr => pure_intro ?_) (Entails.refl _)))))
                rw [hr, bytesSpn_drop_step hjLt, ite_eq_left hMem]
                congr 1; omega
              · -- bit is 0 (`s[j] ∉ a0 :: aRest`), exit at `+0x84`
                have hNotMem : s[j] ∉ (a0 :: aRest) := by
                  intro hmem
                  have hbt := hInv s[j]
                  rw [decide_eq_true hmem] at hbt
                  have hbit : bitsetHas bs s[j] = false := by
                    unfold bitsetHas
                    rw [← getLsbD_zero_trunc32_shr]
                    simpa [wVal, w] using hBitOne
                  rw [hbit] at hbt; exact absurd hbt (by decide)
                sym_steps
                stack_frame join (rb0.sp - 32#64)
                sym_stack_free
                dsimp only [cstrPtsTo]
                sym_ret
                · rw [bytesSpn_drop_step hjLt, ite_eq_right hNotMem, Nat.add_zero]; bv_omega
        -- Loop 1 at `+0x2c`: `w2 = (a0 :: aRest)[i] ≠ 0`, `x1 = aPtr + i`, `x7 = 1`, `x4 = sp`
        have hLoop1 : ∀ (k i : Nat) (hk : i + (k + 1) = (a0 :: aRest).length)
            (bs : List (BitVec 8)) (hbsLen : bs.length = 32)
            (hInv : ∀ c : BitVec 8, bitsetHas bs c = decide (c ∈ (a0 :: aRest).take i))
            (rbL : MachineRegs),
            CalleeSavedPreserved rb0 { rbL with sp := rb0.sp } →
            Reaches onExit (pl.atomAddr strspnAtom.id + 0x2c#64)
              (CodeAtomLoaded strspnAtom pl ∗ RODataAtomLoaded strspn_rodata_s4Atom pl ∗
                regsOwn { rbL with
                  x0 := rb0.x0,
                  x1 := rb0.x1 + BitVec.ofNat 64 i,
                  x2 := BitVec.zeroExtend 64 ((a0 :: aRest)[i]'(by omega)),
                  x4 := rb0.sp - 32#64,
                  x7 := 1#64,
                  x30 := rb0.x30,
                  sp := rb0.sp - 32#64 } ∗
                ptsTo rb0.x1 dqA ((a0 :: aRest) ++ [0#8] ++ aPad) ∗
                ptsTo (rb0.sp - 32#64) .full bs ∗
                StackBelow (rb0.sp - 32#64) 0 ∗
                ptsTo rb0.x0 dqS (s ++ [0#8] ++ sPad))
              fun pc' =>
                ⌜pc' = rb0.x30⌝ ∗
                sepExists fun rb' =>
                  ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                  regsOwn rb' ∗ StackBelow rb0.sp 32 ∗
                  ⌜rb'.x0 = BitVec.ofNat 64 (bytesSpn s (a0 :: aRest))⌝ ∗
                  cstrPtsTo rb0.x0 dqS s sPad ∗
                  cstrPtsTo rb0.x1 dqA (a0 :: aRest) aPad := by
          intro k
          induction k with
          | zero =>
            intro i hk bs hbsLen hInv rbL hcs
            have hiLt : i < (a0 :: aRest).length := by omega
            have hiNext : i + 1 = (a0 :: aRest).length := by omega
            have hwLt : (a0 :: aRest)[i].toNat / 64 < 4 := by have := (a0 :: aRest)[i].isLt; omega
            let w := (a0 :: aRest)[i].toNat / 64
            let wVal := word64OfBytesLE bs (8 * w)
            have hSliceW : AtomSep.Pure.readSlice bs (8 * w) 8 = leBytes64 wVal :=
              (AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega)).symm
            have hSliceEnd : AtomSep.Pure.readSlice ((a0 :: aRest) ++ [0#8] ++ aPad) (i + 1) 1 = [0#8] := by
              rw [hiNext]; exact readSlice_cstr_zero'
            sym_steps 2
            simp only [ubfx_6_2_and_byte']
            rw [ptsTo_focus_eq_simplified (base := rb0.x1) (addr := rb0.x1 + BitVec.ofNat 64 (i + 1))
              (dq := dqA) (fullBs := (a0 :: aRest) ++ [0#8] ++ aPad) (off := i + 1) (len := 1)
              (sliceBs := [0#8]) rfl (by rw [hlenA]; omega) hSliceEnd]
            rw [ptsTo_focus_eq_simplified (base := rb0.sp - 32#64)
              (addr := rb0.sp - 32#64 + (BitVec.ofNat 64 w <<< 3))
              (dq := .full) (fullBs := bs) (off := 8 * w) (len := 8) (sliceBs := leBytes64 wVal)
              (by rw [lsl_shift_addr]) (by omega) hSliceW]
            sym_steps 7
            simp only [toNat_zext64_mod64]
            rw [BitVec.or_comm (1#64 <<< ((a0 :: aRest)[i].toNat % 64))]
            have ⟨hbsLen', hInv'⟩ := bitsetHas_update bs hbsLen (a0 :: aRest)[i]
            have hInvFull : ∀ c : BitVec 8,
                bitsetHas (AtomSep.Pure.writeSlice bs (8 * w)
                  (leBytes64 (wVal ||| (1#64 <<< ((a0 :: aRest)[i].toNat % 64))))) c =
                  decide (c ∈ (a0 :: aRest)) := by
              intro c
              rw [hInv' c, hInv c]
              have htake : (a0 :: aRest).take (i + 1) = a0 :: aRest := by
                rw [hiNext, List.take_length]
              have hmem := mem_take_succ hiLt c
              rw [htake] at hmem
              by_cases hceq : c = (a0 :: aRest)[i]
              · subst hceq
                have h1 : (a0 :: aRest)[i] ∈ (a0 :: aRest) := hmem.mpr (Or.inl rfl)
                rw [decide_eq_true h1]; simp
              · have hne : (c == (a0 :: aRest)[i]) = false := beq_eq_false_iff_ne.mpr hceq
                rw [hne, Bool.false_or]
                by_cases hm : c ∈ (a0 :: aRest).take i
                · have h1 : c ∈ (a0 :: aRest) := hmem.mpr (Or.inr hm)
                  rw [decide_eq_true hm, decide_eq_true h1]
                · have h1 : c ∉ (a0 :: aRest) := fun h => (hmem.mp h).elim hceq hm
                  rw [decide_eq_false hm, decide_eq_false h1]
            refine reaches_unfocus_ro' (base := rb0.x1) (addr := rb0.x1 + BitVec.ofNat 64 (i + 1))
              (dq := dqA) (fullBs := (a0 :: aRest) ++ [0#8] ++ aPad) (off := i + 1) (len := 1)
              (sliceBs := [0#8]) rfl hSliceEnd.symm (by sep_perm) ?_
            refine reaches_unfocus_write' (base := rb0.sp - 32#64)
              (addr := rb0.sp - 32#64 + (BitVec.ofNat 64 w <<< 3)) (dq := .full)
              (fullBs := bs) (patch := leBytes64 (wVal ||| (1#64 <<< ((a0 :: aRest)[i].toNat % 64))))
              (outBs := AtomSep.Pure.writeSlice bs (8 * w)
                (leBytes64 (wVal ||| (1#64 <<< ((a0 :: aRest)[i].toNat % 64)))))
              (off := 8 * w) (len := 8) (by rw [lsl_shift_addr]) (leBytes64_len _) rfl (by sep_perm) ?_
            sym_bind_regs rb2
            have h2 := hLoop2 _ hbsLen' hInvFull s.length 0 (by omega) rb2 { hcs with sp_eq := rfl }
            simp only [BitVec.add_zero, Nat.zero_add, List.drop_zero] at h2
            exact Reaches.mono_pre (by sep_perm) h2
          | succ k ih =>
            intro i hk bs hbsLen hInv rbL hcs
            have hiLt : i < (a0 :: aRest).length := by omega
            have hi1Lt : i + 1 < (a0 :: aRest).length := by omega
            have hnextNe : (a0 :: aRest)[i + 1] ≠ 0#8 := fun h0 => haNo0 (h0 ▸ List.getElem_mem hi1Lt)
            have hwLt : (a0 :: aRest)[i].toNat / 64 < 4 := by have := (a0 :: aRest)[i].isLt; omega
            let w := (a0 :: aRest)[i].toNat / 64
            let wVal := word64OfBytesLE bs (8 * w)
            have hSliceW : AtomSep.Pure.readSlice bs (8 * w) 8 = leBytes64 wVal :=
              (AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega)).symm
            sym_steps 2
            simp only [ubfx_6_2_and_byte']
            rw [ptsTo_focus_eq_simplified (base := rb0.x1) (addr := rb0.x1 + BitVec.ofNat 64 (i + 1))
              (dq := dqA) (fullBs := (a0 :: aRest) ++ [0#8] ++ aPad) (off := i + 1) (len := 1)
              (sliceBs := [(a0 :: aRest)[i + 1]]) rfl (by rw [hlenA]; omega) (readSlice_cstr_at' hi1Lt)]
            rw [ptsTo_focus_eq_simplified (base := rb0.sp - 32#64)
              (addr := rb0.sp - 32#64 + (BitVec.ofNat 64 w <<< 3))
              (dq := .full) (fullBs := bs) (off := 8 * w) (len := 8) (sliceBs := leBytes64 wVal)
              (by rw [lsl_shift_addr]) (by omega) hSliceW]
            sym_steps 4
            sym_branch hMore
            · simp only [toNat_zext64_mod64]
              rw [BitVec.or_comm (1#64 <<< ((a0 :: aRest)[i].toNat % 64))]
              have ⟨hbsLen', hInv'⟩ := bitsetHas_update bs hbsLen (a0 :: aRest)[i]
              have hInvNext : ∀ c : BitVec 8,
                  bitsetHas (AtomSep.Pure.writeSlice bs (8 * w)
                    (leBytes64 (wVal ||| (1#64 <<< ((a0 :: aRest)[i].toNat % 64))))) c =
                    decide (c ∈ (a0 :: aRest).take (i + 1)) := by
                intro c
                rw [hInv' c, hInv c]
                have hmem := mem_take_succ hiLt c
                by_cases hceq : c = (a0 :: aRest)[i]
                · subst hceq
                  have h1 : (a0 :: aRest)[i] ∈ (a0 :: aRest).take (i + 1) := hmem.mpr (Or.inl rfl)
                  rw [decide_eq_true h1]; simp
                · have hne : (c == (a0 :: aRest)[i]) = false := beq_eq_false_iff_ne.mpr hceq
                  rw [hne, Bool.false_or]
                  by_cases hm : c ∈ (a0 :: aRest).take i
                  · have h1 : c ∈ (a0 :: aRest).take (i + 1) := hmem.mpr (Or.inr hm)
                    rw [decide_eq_true hm, decide_eq_true h1]
                  · have h1 : c ∉ (a0 :: aRest).take (i + 1) := fun h => (hmem.mp h).elim hceq hm
                    rw [decide_eq_false hm, decide_eq_false h1]
              refine reaches_unfocus_ro' (base := rb0.x1) (addr := rb0.x1 + BitVec.ofNat 64 (i + 1))
                (dq := dqA) (fullBs := (a0 :: aRest) ++ [0#8] ++ aPad) (off := i + 1) (len := 1)
                (sliceBs := [(a0 :: aRest)[i + 1]]) rfl (readSlice_cstr_at' hi1Lt).symm (by sep_perm) ?_
              refine reaches_unfocus_write' (base := rb0.sp - 32#64)
                (addr := rb0.sp - 32#64 + (BitVec.ofNat 64 w <<< 3)) (dq := .full)
                (fullBs := bs) (patch := leBytes64 (wVal ||| (1#64 <<< ((a0 :: aRest)[i].toNat % 64))))
                (outBs := AtomSep.Pure.writeSlice bs (8 * w)
                  (leBytes64 (wVal ||| (1#64 <<< ((a0 :: aRest)[i].toNat % 64)))))
                (off := 8 * w) (len := 8) (by rw [lsl_shift_addr]) (leBytes64_len _) rfl (by sep_perm) ?_
              sym_bind_regs rbN
              have hnext := ih (i + 1) (by omega) _ hbsLen' hInvNext rbN { hcs with sp_eq := rfl }
              exact Reaches.mono_pre (by sep_perm) hnext
            · exfalso
              have h0 := bv8_eq_zero_of_zext64
                (Classical.byContradiction fun hne => by
                  have h1 := bne_iff_ne.mpr hne; rw [hMore] at h1; exact absurd h1 (by decide))
              exact hnextNe h0
        have hInv0 : ∀ c : BitVec 8, bitsetHas (List.replicate 32 0#8) c = decide (c ∈ (a0 :: aRest).take 0) := by
          intro c; rw [bitsetHas_zero]; rfl
        rw [ha0Slice]
        sym_bind_regs rbLoop0
        have h1 := hLoop1 aRest.length 0 (by simp) (List.replicate 32 0#8) (by decide) hInv0
          rbLoop0 {}
        simp only [BitVec.add_zero, List.getElem_cons_zero] at h1
        exact Reaches.mono_pre (by sep_perm) h1

/-! ## 3. Public Interface -/

public section

/-- Persistent code and rodata context for `strspn`. -/
@[expose] def strSpnCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded strspnAtom pl ∗
  RODataAtomLoaded strspn_rodata_s4Atom pl

instance instSepPersistentStrSpnCodeCtx (pl : LinkPlacement) :
    SepPersistent (strSpnCodeCtx pl) := by
  unfold strSpnCodeCtx; infer_instance

/-- Layout-generic placement predicate for `strspn`. -/
@[expose] def StrSpnPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "strspn" = pl.atomAddr strspnAtom.id

/-- Compositional interface for `strspn`. -/
structure StrSpnIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  strspn_ok : ∀ sPtr aPtr dqS dqA s sPad a aPad,
    AbiCallOk onExit (pl.symAddr "strspn") Ctx (strspnSpec sPtr aPtr dqS dqA s sPad a aPad)

attribute [instance] StrSpnIface.isPers

/-- Build `StrSpnIface` from `StrSpnPlacement`. -/
def mkStrSpnIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StrSpnPlacement pl) : StrSpnIface onExit pl where
  Ctx := strSpnCodeCtx pl
  strspn_ok sPtr aPtr dqS dqA s sPad a aPad := by
    rw [hPl]
    exact strspn_atom_ok onExit pl sPtr aPtr dqS dqA s sPad a aPad

@[fn_spec "strspn"]
theorem strspn_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "strspn" = pl.atomAddr strspnAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded strspnAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded strspn_rodata_s4Atom pl)
    (sPtr aPtr : BitVec 64) (dqS dqA : Dfrac) (s sPad a aPad : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strspn") ctx
      (strspnSpec sPtr aPtr dqS dqA s sPad a aPad) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx
    (by rw [pers_dup ctx]; exact sepConj_mono hcode hro)
    (strspn_atom_ok onExit pl sPtr aPtr dqS dqA s sPad a aPad)

end

end VerifiedLibraries.MuslRust
