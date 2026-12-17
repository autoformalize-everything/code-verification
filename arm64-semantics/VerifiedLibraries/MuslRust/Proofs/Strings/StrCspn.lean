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
# Musl `fseek` & `strcspn` Proofs (`VerifiedLibraries.MuslRust.Proofs.Strings.StrCspn`)

Placement-generic AtomSep machine-code proofs for `fseek` (`1` insn tail-jump to `__fseeko`)
and `strcspn` (`43` insns: `0`/`1`-byte fast path via `__strchrnul` + `256`-bit stack bitset)
in `MuslRustAtoms`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Local Bit Helpers -/

private theorem ofNat64_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem ubfx_6_2_and_byte (b : BitVec 8) :
    BitVec.zeroExtend 64 b >>> 6 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 2 - 1) =
      BitVec.ofNat 64 (b.toNat / 64) := by
  apply BitVec.eq_of_toNat_eq
  have hb := b.isLt
  have h3 : (BitVec.ofNat 64 (Nat.shiftLeft 1 2 - 1)).toNat = 3 := by decide
  rw [BitVec.toNat_and, h3, BitVec.toNat_ushiftRight, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b.toNat / 64 < 2 ^ 64)]
  have hlt4 : b.toNat / 2 ^ 6 < 4 := by omega
  have hcases : b.toNat / 2 ^ 6 = 0 ∨ b.toNat / 2 ^ 6 = 1 ∨ b.toNat / 2 ^ 6 = 2 ∨ b.toNat / 2 ^ 6 = 3 := by omega
  rcases hcases with h | h | h | h <;> simp [h] <;> omega

private theorem readSlice_cstr_zero {s pad : List (BitVec 8)} :
    AtomSep.Pure.readSlice (s ++ [0#8] ++ pad) s.length 1 = [0#8] := by
  have hdrop : (s ++ [0#8] ++ pad).drop s.length = 0#8 :: pad := by simp
  rw [AtomSep.Pure.readSlice, hdrop]; rfl

private theorem readSlice_cstr_at {s pad : List (BitVec 8)} {i : Nat} (hi : i < s.length) :
    AtomSep.Pure.readSlice (s ++ [0#8] ++ pad) i 1 = [s[i]] := by
  have hlt : i < (s ++ [0#8] ++ pad).length := by simp; omega
  have hdrop := List.drop_eq_getElem_cons hlt
  have hget : (s ++ [0#8] ++ pad)[i]'hlt = s[i] := by
    rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hi]
  rw [AtomSep.Pure.readSlice, hdrop, hget]; rfl

private theorem reaches_unfocus_ro {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {base addr : BitVec 64} {dq : Dfrac} {fullBs sliceBs : List (BitVec 8)} {off len : Nat}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hslice : sliceBs = AtomSep.Pure.readSlice fullBs off len)
    (hPerm : P ⊢ (ptsTo addr dq sliceBs ∗ PtsToFocusedRest base dq fullBs off len) ∗ R)
    (hNext : Reaches onExit pc (ptsTo base dq fullBs ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hPerm (sepConj_mono (ptsTo_unfocus_ro haddr hslice) (Entails.refl _))) hNext

private theorem reaches_unfocus_write {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {base addr : BitVec 64} {dq : Dfrac} {fullBs patch outBs : List (BitVec 8)} {off len : Nat}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hlen : patch.length = len)
    (hout : AtomSep.Pure.writeSlice fullBs off patch = outBs)
    (hPerm : P ⊢ (ptsTo addr dq patch ∗ PtsToFocusedRest base dq fullBs off len) ∗ R)
    (hNext : Reaches onExit pc (ptsTo base dq outBs ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hPerm (sepConj_mono (ptsTo_unfocus_write haddr hlen hout) (Entails.refl _))) hNext

/-! ## 2. Machine-Code Proof: `fseek` -/

private theorem fseek_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hVen : pl.veneerAt fseekAtom.id 0 = none)
    (spec : AbiSpec)
    (hFseeko : AbiCallOk onExit (pl.symAddr "__fseeko") ctxDeps spec) :
    AbiCallOk onExit (pl.atomAddr fseekAtom.id)
      (CodeAtomLoaded fseekAtom pl ∗ ctxDeps) spec := by
  intro rb0 cap hsp hcap
  sym_jump
  refine Reaches.mono_pre ?_ (hFseeko rb0 cap hsp hcap)
  sep_perm

/-! ## 2. Machine-Code Proof: `strcspn` -/

private theorem strcspn_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hVenChrnul : pl.veneerAt strcspnAtom.id 0x2c = none)
    (hVenMemset : pl.veneerAt strcspnAtom.id 0x54 = none)
    (hChrnul : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctxDeps memsetUninitSpec)
    (sPtr rPtr : BitVec 64) (dqS dqR : Dfrac) (s sPad r rPad : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strcspnAtom.id)
      (CodeAtomLoaded strcspnAtom pl ∗ ctxDeps)
      (strcspnSpec sPtr rPtr dqS dqR s sPad r rPad) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [strcspnSpec]
  sym_open_inv [cstrPtsTo] as ⟨hx0, hx1, hsLt, hrLt, hrNo0, hrBound⟩
  subst hx0; subst hx1
  sym_stack_alloc 80
  stack_frame split (rb0.sp - 80#64) [48, 32]
  sym_steps
  -- At `cbz w1, 0x28` after `ldrb w1, [x1]`
  sym_branch hr0Zero
  · -- `r = []`: jump to `+0x28`, call `__strchrnul(s, 0)`
    have hrNil : r = [] := by
      cases r with
      | nil => rfl
      | cons b rest =>
        have hr0 : (AtomSep.Pure.readSlice ((b :: rest) ++ [0#8] ++ rPad) 0 1).getD 0 0#8 = b := by
          simp
        rw [hr0] at hr0Zero
        have hb0 := bv8_eq_zero_of_zext64 (beq_iff_eq.mp hr0Zero)
        exact absurd (hb0 ▸ List.mem_cons_self) hrNo0
    subst hrNil
    sym_steps
    sym_call (hChrnul rb0.x0 dqS s sPad)
    sym_open_inv [cstrPaddedPtsTo] as ⟨hret, hsNz, hsNo0, hsPad7, hsBound⟩
    sym_steps
    stack_frame join (rb0.sp - 80#64)
    sym_stack_free
    dsimp only [cstrPaddedPtsTo, cstrPtsTo]
    sym_ret
    · rw [hret]
      have htr : BitVec.truncate 8 (BitVec.zeroExtend 64
          ((AtomSep.Pure.readSlice ([0#8] ++ rPad) 0 1).getD 0 0#8)) = 0#8 := by
        simp [AtomSep.Pure.readSlice]
      rw [htr, bytesFindIdx_none_of_not_mem s 0#8 hsNo0, bytesCspn_nil_rej]
      dsimp only
      bv_omega
  · -- `r ≠ []`: read `r[1]` and check `cbnz w0, 0x44`
    cases r with
    | nil =>
      have h0 : (AtomSep.Pure.readSlice ([] ++ [0#8] ++ rPad) 0 1).getD 0 0#8 = 0#8 := by simp
      rw [h0] at hr0Zero; exact absurd hr0Zero (by decide)
    | cons r0 rRest =>
      sym_steps
      sym_branch hr1Nz
      · -- `rRest ≠ []`: general 256-bit bitset path (`+0x44`)
        sym_open_inv [cstrPaddedPtsTo] as ⟨hsNz, hsNo0, hsPad7, hsBound⟩
        sym_steps
        sym_call hMemset
        sym_open_inv as ⟨_⟩
        sym_steps 1
        have hZeroByte : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)) = 0#8 := by decide
        simp only [hZeroByte]
        have hlenS : (s ++ [0#8] ++ sPad).length = s.length + 1 + sPad.length := by simp; omega
        have hlenR : ((r0 :: rRest) ++ [0#8] ++ rPad).length = (r0 :: rRest).length + 1 + rPad.length := by
          simp; omega
        let savedStk : SepProp :=
          ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (rb0.sp - 80#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (rb0.sp - 80#64 + 16#64 + 16#64) .full (leBytes64 rb0.x21) ∗
          ptsToUninit (rb0.sp - 80#64 + 16#64 + 16#64 + 8#64) 8 ∗
          StackBelow (rb0.sp - 80#64) 32
        -- Loop 2 at `+0x84`: scan `s` from index `j`
        have hLoop2 : ∀ (bs : List (BitVec 8)) (hbsLen : bs.length = 32)
            (hInv : ∀ c : BitVec 8, bitsetHas bs c = decide (c ∈ (r0 :: rRest)))
            (m j : Nat) (hm : j + m = s.length) (rbL : MachineRegs),
            CalleeSavedPreserved rb0 { rbL with
              x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21,
              x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp } →
            Reaches onExit (pl.atomAddr strcspnAtom.id + 0x84#64)
              (CodeAtomLoaded strcspnAtom pl ∗
                regsOwn { rbL with
                  x3 := rb0.x0 + BitVec.ofNat 64 j,
                  x20 := rb0.sp - 80#64 + 48#64,
                  x21 := rb0.x0,
                  sp := rb0.sp - 80#64 } ∗
                ptsTo rb0.x0 dqS (s ++ [0#8] ++ sPad) ∗
                ptsTo (rb0.sp - 80#64 + 48#64) .full bs ∗
                ptsTo rb0.x1 dqR ((r0 :: rRest) ++ [0#8] ++ rPad) ∗
                savedStk ∗ ctxDeps)
              fun pc' =>
                ⌜pc' = rb0.x30⌝ ∗
                sepExists fun rb' =>
                  ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                  regsOwn rb' ∗ StackBelow rb0.sp 112 ∗
                  ⌜rb'.x0 = BitVec.ofNat 64 (j + bytesCspn (s.drop j) (r0 :: rRest))⌝ ∗
                  cstrPaddedPtsTo rb0.x0 dqS s sPad ∗
                  cstrPtsTo rb0.x1 dqR (r0 :: rRest) rPad := by
          intro bs hbsLen hInv m
          induction m with
          | zero =>
            intro j hm rbL hcs
            have hjEq : j = s.length := by omega
            subst hjEq
            rw [ptsTo_focus_eq_simplified (base := rb0.x0) (addr := rb0.x0 + BitVec.ofNat 64 s.length)
              (dq := dqS) (fullBs := s ++ [0#8] ++ sPad) (off := s.length) (len := 1) (sliceBs := [0#8])
              rfl (by rw [hlenS]; omega) readSlice_cstr_zero]
            dsimp only [savedStk]
            sym_steps
            refine reaches_unfocus_ro (base := rb0.x0) (addr := rb0.x0 + BitVec.ofNat 64 s.length)
              (dq := dqS) (fullBs := s ++ [0#8] ++ sPad) (off := s.length) (len := 1) (sliceBs := [0#8])
              rfl readSlice_cstr_zero.symm (by sep_perm) ?_
            stack_frame join (rb0.sp - 80#64)
            sym_stack_free
            dsimp only [cstrPaddedPtsTo, cstrPtsTo]
            sym_ret
            · simp only [bytesCspn, Nat.add_zero]; bv_omega
          | succ m ih =>
            intro j hm rbL hcs
            have hjLt : j < s.length := by omega
            have hsjNe : s[j] ≠ 0#8 := fun h0 => hsNo0 (h0 ▸ List.getElem_mem hjLt)
            rw [ptsTo_focus_eq_simplified (base := rb0.x0) (addr := rb0.x0 + BitVec.ofNat 64 j)
              (dq := dqS) (fullBs := s ++ [0#8] ++ sPad) (off := j) (len := 1) (sliceBs := [s[j]])
              rfl (by rw [hlenS]; omega) (readSlice_cstr_at hjLt)]
            sym_steps
            refine reaches_unfocus_ro (base := rb0.x0) (addr := rb0.x0 + BitVec.ofNat 64 j)
              (dq := dqS) (fullBs := s ++ [0#8] ++ sPad) (off := j) (len := 1) (sliceBs := [s[j]])
              rfl (readSlice_cstr_at hjLt).symm (by sep_perm) ?_
            simp only [ubfx_6_2_and_byte]
            sym_branch hZero
            · exfalso
              exact hsjNe (bv8_eq_zero_of_zext64 (beq_iff_eq.mp hZero))
            · have hwLt : s[j].toNat / 64 < 4 := by have := s[j].isLt; omega
              let w := s[j].toNat / 64
              let wVal := word64OfBytesLE bs (8 * w)
              have hSliceW : AtomSep.Pure.readSlice bs (8 * w) 8 = leBytes64 wVal :=
                (AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega)).symm
              rw [ptsTo_focus_eq_simplified (base := rb0.sp - 80#64 + 48#64)
                (addr := rb0.sp - 80#64 + 48#64 + (BitVec.ofNat 64 w <<< 3))
                (dq := .full) (fullBs := bs) (off := 8 * w) (len := 8) (sliceBs := leBytes64 wVal)
                (by rw [lsl_shift_addr]) (by omega) hSliceW]
              sym_steps
              refine reaches_unfocus_ro (base := rb0.sp - 80#64 + 48#64)
                (addr := rb0.sp - 80#64 + 48#64 + (BitVec.ofNat 64 w <<< 3))
                (dq := .full) (fullBs := bs) (off := 8 * w) (len := 8) (sliceBs := leBytes64 wVal)
                (by rw [lsl_shift_addr]) hSliceW.symm (by sep_perm) ?_
              sym_branch hBitZero
              · -- bit is 0 (`s[j] ∉ r0 :: rRest`), advance `j + 1`
                have hNotMem : s[j] ∉ (r0 :: rRest) := by
                  intro hmem
                  have hbt := hInv s[j]
                  rw [decide_eq_true hmem] at hbt
                  have hbit : bitsetHas bs s[j] = false := by
                    unfold bitsetHas
                    rw [← getLsbD_zero_trunc32_shr]
                    simpa [wVal, w] using hBitZero
                  rw [hbit] at hbt; exact absurd hbt (by decide)
                sym_steps 1
                sym_bind_regs rbN
                have hnext := ih (j + 1) (by omega) rbN
                  { hcs with x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl }
                refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post ?_ hnext)
                intro pc'
                refine sepConj_mono (Entails.refl _) (sepExists_mono fun rb' =>
                  sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                    (sepConj_mono (pure_elim fun hr => pure_intro ?_) (Entails.refl _)))))
                rw [hr, bytesCspn_drop_step hjLt, ite_eq_right hNotMem]
                congr 1; omega
              · -- bit is 1 (`s[j] ∈ r0 :: rRest`), exit at `+0x9c`
                have hMem : s[j] ∈ (r0 :: rRest) := by
                  have hbt := hInv s[j]
                  have hbit : bitsetHas bs s[j] = true := by
                    unfold bitsetHas
                    rw [← getLsbD_zero_trunc32_shr]
                    simpa [wVal, w] using hBitZero
                  rw [hbit] at hbt
                  exact of_decide_eq_true hbt.symm
                dsimp only [savedStk]
                sym_steps
                stack_frame join (rb0.sp - 80#64)
                sym_stack_free
                dsimp only [cstrPaddedPtsTo, cstrPtsTo]
                sym_ret
                · rw [bytesCspn_drop_step hjLt, ite_eq_left hMem, Nat.add_zero]; bv_omega
        -- Loop 1 at `+0x5c`: build bitset from `r0 :: rRest`
        have hLoop1 : ∀ (k i : Nat) (hk : i + k = (r0 :: rRest).length)
            (bs : List (BitVec 8)) (hbsLen : bs.length = 32)
            (hInv : ∀ c : BitVec 8, bitsetHas bs c = decide (c ∈ (r0 :: rRest).take i))
            (rbL : MachineRegs),
            CalleeSavedPreserved rb0 { rbL with
              x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21,
              x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp } →
            Reaches onExit (pl.atomAddr strcspnAtom.id + 0x5c#64)
              (CodeAtomLoaded strcspnAtom pl ∗
                regsOwn { rbL with
                  x3 := 1#64,
                  x19 := rb0.x1 + BitVec.ofNat 64 i,
                  x20 := rb0.sp - 80#64 + 48#64,
                  x21 := rb0.x0,
                  sp := rb0.sp - 80#64 } ∗
                ptsTo rb0.x1 dqR ((r0 :: rRest) ++ [0#8] ++ rPad) ∗
                ptsTo (rb0.sp - 80#64 + 48#64) .full bs ∗
                ptsTo rb0.x0 dqS (s ++ [0#8] ++ sPad) ∗
                savedStk ∗ ctxDeps)
              fun pc' =>
                ⌜pc' = rb0.x30⌝ ∗
                sepExists fun rb' =>
                  ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
                  regsOwn rb' ∗ StackBelow rb0.sp 112 ∗
                  ⌜rb'.x0 = BitVec.ofNat 64 (bytesCspn s (r0 :: rRest))⌝ ∗
                  cstrPaddedPtsTo rb0.x0 dqS s sPad ∗
                  cstrPtsTo rb0.x1 dqR (r0 :: rRest) rPad := by
          intro k
          induction k with
          | zero =>
            intro i hk bs hbsLen hInv rbL hcs
            have hiEq : i = (r0 :: rRest).length := by omega
            subst hiEq
            rw [ptsTo_focus_eq_simplified (base := rb0.x1) (addr := rb0.x1 + BitVec.ofNat 64 (r0 :: rRest).length)
              (dq := dqR) (fullBs := (r0 :: rRest) ++ [0#8] ++ rPad) (off := (r0 :: rRest).length)
              (len := 1) (sliceBs := [0#8]) rfl (by rw [hlenR]; omega) readSlice_cstr_zero]
            sym_steps 7
            refine reaches_unfocus_ro (base := rb0.x1) (addr := rb0.x1 + BitVec.ofNat 64 (r0 :: rRest).length)
              (dq := dqR) (fullBs := (r0 :: rRest) ++ [0#8] ++ rPad) (off := (r0 :: rRest).length)
              (len := 1) (sliceBs := [0#8]) rfl readSlice_cstr_zero.symm (by sep_perm) ?_
            have hInvFull : ∀ c : BitVec 8, bitsetHas bs c = decide (c ∈ (r0 :: rRest)) := by
              intro c; simpa [List.take_length] using hInv c
            sym_bind_regs rb2
            have h2 := hLoop2 bs hbsLen hInvFull s.length 0 (by omega) rb2
              { hcs with x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl }
            simp only [BitVec.add_zero, Nat.zero_add, List.drop_zero] at h2
            exact Reaches.mono_pre (by sep_perm) h2
          | succ k ih =>
            intro i hk bs hbsLen hInv rbL hcs
            have hiLt : i < (r0 :: rRest).length := by omega
            have hriNe : (r0 :: rRest)[i] ≠ 0#8 := fun h0 => hrNo0 (h0 ▸ List.getElem_mem hiLt)
            rw [ptsTo_focus_eq_simplified (base := rb0.x1) (addr := rb0.x1 + BitVec.ofNat 64 i)
              (dq := dqR) (fullBs := (r0 :: rRest) ++ [0#8] ++ rPad) (off := i) (len := 1)
              (sliceBs := [(r0 :: rRest)[i]]) rfl (by rw [hlenR]; omega) (readSlice_cstr_at hiLt)]
            sym_steps
            refine reaches_unfocus_ro (base := rb0.x1) (addr := rb0.x1 + BitVec.ofNat 64 i)
              (dq := dqR) (fullBs := (r0 :: rRest) ++ [0#8] ++ rPad) (off := i) (len := 1)
              (sliceBs := [(r0 :: rRest)[i]]) rfl (readSlice_cstr_at hiLt).symm (by sep_perm) ?_
            simp only [ubfx_6_2_and_byte]
            sym_branch hEnd
            · exfalso
              exact hriNe (bv8_eq_zero_of_zext64 (beq_iff_eq.mp hEnd))
            · have hwLt : (r0 :: rRest)[i].toNat / 64 < 4 := by have := (r0 :: rRest)[i].isLt; omega
              let w := (r0 :: rRest)[i].toNat / 64
              let wVal := word64OfBytesLE bs (8 * w)
              have hSliceW : AtomSep.Pure.readSlice bs (8 * w) 8 = leBytes64 wVal :=
                (AtomSep.Pure.leBytes64_word64OfBytesLE_eq_readSlice (by omega)).symm
              rw [ptsTo_focus_eq_simplified (base := rb0.sp - 80#64 + 48#64)
                (addr := rb0.sp - 80#64 + 48#64 + (BitVec.ofNat 64 w <<< 3))
                (dq := .full) (fullBs := bs) (off := 8 * w) (len := 8) (sliceBs := leBytes64 wVal)
                (by rw [lsl_shift_addr]) (by omega) hSliceW]
              sym_steps 4
              simp only [toNat_zext64_mod64]
              rw [BitVec.or_comm (1#64 <<< ((r0 :: rRest)[i].toNat % 64))]
              have ⟨hbsLen', hInv'⟩ := bitsetHas_update bs hbsLen (r0 :: rRest)[i]
              have hInvNext : ∀ c : BitVec 8,
                  bitsetHas (AtomSep.Pure.writeSlice bs (8 * w)
                    (leBytes64 (wVal ||| (1#64 <<< ((r0 :: rRest)[i].toNat % 64))))) c =
                    decide (c ∈ (r0 :: rRest).take (i + 1)) := by
                intro c
                rw [hInv' c, hInv c]
                have hmem := mem_take_succ hiLt c
                by_cases hceq : c = (r0 :: rRest)[i]
                · subst hceq
                  have h1 : (r0 :: rRest)[i] ∈ (r0 :: rRest).take (i + 1) := hmem.mpr (Or.inl rfl)
                  rw [decide_eq_true h1]; simp
                · have hne : (c == (r0 :: rRest)[i]) = false := beq_eq_false_iff_ne.mpr hceq
                  rw [hne, Bool.false_or]
                  by_cases hm : c ∈ (r0 :: rRest).take i
                  · have h1 : c ∈ (r0 :: rRest).take (i + 1) := hmem.mpr (Or.inr hm)
                    rw [decide_eq_true hm, decide_eq_true h1]
                  · have h1 : c ∉ (r0 :: rRest).take (i + 1) := fun h =>
                      (hmem.mp h).elim hceq hm
                    rw [decide_eq_false hm, decide_eq_false h1]
              refine reaches_unfocus_write (base := rb0.sp - 80#64 + 48#64)
                (addr := rb0.sp - 80#64 + 48#64 + (BitVec.ofNat 64 w <<< 3)) (dq := .full)
                (fullBs := bs) (patch := leBytes64 (wVal ||| (1#64 <<< ((r0 :: rRest)[i].toNat % 64))))
                (outBs := AtomSep.Pure.writeSlice bs (8 * w)
                  (leBytes64 (wVal ||| (1#64 <<< ((r0 :: rRest)[i].toNat % 64)))))
                (off := 8 * w) (len := 8) (by rw [lsl_shift_addr]) (leBytes64_len _) rfl (by sep_perm) ?_
              sym_bind_regs rbN
              have hnext := ih (i + 1) (by omega) _ hbsLen' hInvNext rbN
                { hcs with x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x29_eq := rfl, sp_eq := rfl }
              exact Reaches.mono_pre (by sep_perm) hnext
        have hInv0 : ∀ c : BitVec 8, bitsetHas (List.replicate 32 0#8) c = decide (c ∈ (r0 :: rRest).take 0) := by
          intro c; rw [bitsetHas_zero]; rfl
        sym_bind_regs rbStart
        have hcs1 : CalleeSavedPreserved rb0
            { rbStart with
              x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21,
              x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp } :=
          { hcs with
            x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
            x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
            x29_eq := rfl, sp_eq := rfl }
        have h1 := hLoop1 (r0 :: rRest).length 0 (by omega) (List.replicate 32 0#8) (by decide) hInv0
          rbStart hcs1
        have hRep32 : List.replicate 32 (0#8 : BitVec 8) =
            [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8,
             0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := rfl
        simp only [BitVec.add_zero, hRep32] at h1
        dsimp only [savedStk] at h1
        exact Reaches.mono_pre (by sep_perm) h1
      · -- `rRest = []`: `r = [r0]`, call `__strchrnul(s, r0)`
        have hrRestNil : rRest = [] := by
          cases rRest with
          | nil => rfl
          | cons r1 r2 =>
            have hr1 : (AtomSep.Pure.readSlice ((r0 :: r1 :: r2) ++ [0#8] ++ rPad) 1 1).getD 0 0#8 = r1 := by
              simp [AtomSep.Pure.readSlice]
            rw [hr1] at hr1Nz
            have hr10 := bv8_eq_zero_of_zext64
              (Classical.byContradiction fun hne => by
                have := bne_iff_ne.mpr hne; rw [hr1Nz] at this; exact absurd this (by decide))
            exact absurd (List.mem_cons_of_mem r0 (hr10 ▸ List.mem_cons_self)) hrNo0
        subst hrRestNil
        sym_steps
        sym_call (hChrnul rb0.x0 dqS s sPad)
        sym_open_inv [cstrPaddedPtsTo] as ⟨hret, hsNz, hsNo0, hsPad7, hsBound⟩
        sym_steps
        stack_frame join (rb0.sp - 80#64)
        sym_stack_free
        dsimp only [cstrPaddedPtsTo, cstrPtsTo]
        sym_ret
        · rw [hret]
          have hr0 : (AtomSep.Pure.readSlice ([r0] ++ [0#8] ++ rPad) 0 1).getD 0 0#8 = r0 := by
            simp [AtomSep.Pure.readSlice]
          have htr : BitVec.truncate 8 (BitVec.zeroExtend 64
              ((AtomSep.Pure.readSlice ([r0] ++ [0#8] ++ rPad) 0 1).getD 0 0#8)) = r0 := by
            rw [hr0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
          rw [htr, bytesCspn_singleton_eq_findIdx]
          cases bytesFindIdx s r0 <;> bv_omega

/-! ## 3. Public Interface -/

public section

/-- Persistent code context for `fseek` and `strcspn`. -/
@[expose] def strCspnCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded fseekAtom pl ∗
  CodeAtomLoaded strcspnAtom pl

instance instSepPersistentStrCspnCodeCtx (pl : LinkPlacement) :
    SepPersistent (strCspnCodeCtx pl) := by
  unfold strCspnCodeCtx; infer_instance

/-- Layout-generic placement predicates for `fseek` and `strcspn`. -/
@[expose] def StrCspnPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "fseek" = pl.atomAddr fseekAtom.id ∧
  pl.symAddr "strcspn" = pl.atomAddr strcspnAtom.id ∧
  pl.veneerAt fseekAtom.id 0 = none ∧
  pl.veneerAt strcspnAtom.id 0x2c = none ∧
  pl.veneerAt strcspnAtom.id 0x54 = none

/-- Compositional interface for `fseek` and `strcspn`. -/
structure StrCspnIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  fseek_ok : ∀ (spec : AbiSpec),
    AbiCallOk onExit (pl.symAddr "__fseeko") Ctx spec →
    AbiCallOk onExit (pl.symAddr "fseek") Ctx spec
  strcspn_ok : ∀ sPtr rPtr dqS dqR s sPad r rPad,
    AbiCallOk onExit (pl.symAddr "strcspn") Ctx (strcspnSpec sPtr rPtr dqS dqR s sPad r rPad)

attribute [instance] StrCspnIface.isPers

/-- Build `StrCspnIface` from `StrCspnPlacement`, `__strchrnul`, and `memset`. -/
def mkStrCspnIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxDeps : SepProp} [SepPersistent ctxDeps]
    (hPl : StrCspnPlacement pl)
    (hChrnul : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "__strchrnul") ctxDeps (strchrnulSpec ptr dq s pad))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctxDeps memsetUninitSpec) :
    StrCspnIface onExit pl where
  Ctx := strCspnCodeCtx pl ∗ ctxDeps
  fseek_ok spec hFseeko := by
    rw [hPl.1]
    have h := fseek_atom_ok onExit pl hPl.2.2.1 spec hFseeko
    exact AbiCallOk.mono_ctx (by unfold strCspnCodeCtx; sep_perm) h
  strcspn_ok sPtr rPtr dqS dqR s sPad r rPad := by
    rw [hPl.2.1]
    have h := strcspn_atom_ok onExit pl hPl.2.2.2.1 hPl.2.2.2.2 hChrnul hMemset
      sPtr rPtr dqS dqR s sPad r rPad
    exact AbiCallOk.mono_ctx (by unfold strCspnCodeCtx; sep_perm) h

@[fn_spec "fseek"]
theorem fseek_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "fseek" = pl.atomAddr fseekAtom.id)
    (hven : pl.veneerAt fseekAtom.id 0 = none)
    (hcode : ctx ⊢ CodeAtomLoaded fseekAtom pl)
    (spec : AbiSpec)
    (hFseeko : AbiCallOk onExit (pl.symAddr "__fseeko") ctx spec) :
    AbiCallOk onExit (pl.symAddr "fseek") ctx spec := by
  rw [hsym]
  exact AbiCallOk.mono_ctx
    (Entails.trans (pers_dup ctx ▸ Entails.refl _) (sepConj_mono hcode (Entails.refl ctx)))
    (fseek_atom_ok onExit pl hven spec hFseeko)

@[fn_spec "strcspn"]
theorem strcspn_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hsym : pl.symAddr "strcspn" = pl.atomAddr strcspnAtom.id)
    (hvenChrnul : pl.veneerAt strcspnAtom.id 0x2c = none)
    (hvenMemset : pl.veneerAt strcspnAtom.id 0x54 = none)
    (hcode : ctx ⊢ CodeAtomLoaded strcspnAtom pl)
    (hChrnul : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "__strchrnul") ctx (strchrnulSpec ptr dq s pad))
    (hMemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec)
    (sPtr rPtr : BitVec 64) (dqS dqR : Dfrac) (s sPad r rPad : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcspn") ctx
      (strcspnSpec sPtr rPtr dqS dqR s sPad r rPad) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx
    (Entails.trans (pers_dup ctx ▸ Entails.refl _) (sepConj_mono hcode (Entails.refl ctx)))
    (strcspn_atom_ok onExit pl hvenChrnul hvenMemset hChrnul hMemset
      sPtr rPtr dqS dqR s sPad r rPad)

end

end VerifiedLibraries.MuslRust
