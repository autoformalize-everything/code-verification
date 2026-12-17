/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Common.AtomSepHoareBase
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Runtime.AllocShims
import GeneratedLean.RuntimeAtoms

/-!
# Generic Pooled `RawVec` Growth Proofs (`Protocol.RawVecGenBase`)

Heap-parametric `0-sorry` `AbiCallOk` proofs for `RawVecInner::finish_grow`,
`RawVecInner::do_reserve_and_handle` (`u8`), and `RawVec::grow_one` (`104`B / `24`B),
shared by `PoolAlloc4e5`, `PoolAlloc5c2`, and `PoolAlloc5c2a`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.RawVecGenBase

open Arm64 (BitfieldOp USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails Reaches StackBelow regsOwn
  ptsTo ptsToU64 ptsToUninit bupd_mono sepExists_intro sepConj_mono_right
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.RustStd (
  rustAllocSym rustReallocSym rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rawVecGrowCapGen rawVecGrowCapGen_ge_double
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom
)
open LibsignalBinary.Generated.Runtime (
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom
)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (
  reaches_pure_4th reaches_contradict_false ptsToU64_pair_eq
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_no_alloc_shim_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  protoFinishGrowAtom protoDoReserveAtom growOneChainAtom rawVecGrowOneCap
)

attribute [local simp] rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30

abbrev stdFinishGrowAtom :=
  rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom

abbrev stdGrowOneVecU8Atom :=
  rNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VechEE8grow_oneCsiKaSbYLw9fL_3stdAtom

/-! ## 1. Pure Arithmetic, Guard, & Stack Helpers -/

theorem abiCallOk_pure_guard {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {s1 s2 : AbiSpec} {φ : Prop}
    (hstk : s2.stackNeed ≤ s1.stackNeed)
    (hpre : ∀ rb, s1.pre rb ⊢ ⌜φ⌝ ∗ s2.pre rb)
    (hpost : ∀ rb rb', φ → s2.post rb rb' ⊢ s1.post rb rb')
    (hok : φ → AbiCallOk onExit entry ctx s2) :
    AbiCallOk onExit entry ctx s1 := by
  intro rb cap hsp hcap
  refine Reaches.mono_pre
    (P' := ⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ s2.pre rb))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb))))
      (by sep_perm))
    (Reaches.pure_left fun hφ =>
      AbiCallOk.conseq (spec := s2)
        (spec' := { stackNeed := s1.stackNeed, pre := s2.pre, post := s1.post })
        hstk (fun _ => Entails.rfl) (fun rb0 rb' => hpost rb0 rb' hφ) (hok hφ) rb cap hsp hcap)

theorem sp64_sret_props {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) (h64 : 64 ≤ sp.toNat) :
    (sp - 64#64) + 8#64 ≠ 0#64 ∧
    ((sp - 64#64) + 8#64).toNat % 8 = 0 ∧
    ((sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 64#64).toNat = sp.toNat - 64 :=
    BitVec.toNat_sub_of_le (BitVec.le_def.mpr h64)
  have hadd : ((sp - 64#64) + 8#64).toNat = sp.toNat - 56 := by
    rw [BitVec.toNat_add, hsub]; change (sp.toNat - 64 + 8) % 2 ^ 64 = sp.toNat - 56
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨?_, by omega, by omega⟩
  intro hz; have h0 : ((sp - 64#64) + 8#64).toNat = 0 := by rw [hz]; rfl
  omega

theorem bv_max_if {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if BitVec.ofNat 64 b < BitVec.ofNat 64 a then BitVec.ofNat 64 a else BitVec.ofNat 64 b) =
      BitVec.ofNat 64 (Nat.max a b) := by
  have hlt : (BitVec.ofNat 64 b < BitVec.ofNat 64 a) ↔ b < a := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha]
  split
  · next h => exact congrArg (BitVec.ofNat 64) (by have := hlt.mp h; unfold Nat.max; omega)
  · next h =>
    have hn : ¬ b < a := fun hba => h (hlt.mpr hba)
    exact congrArg (BitVec.ofNat 64) (by unfold Nat.max; omega)

private theorem umulh_zero {a b : BitVec 64} (h : a.toNat * b.toNat ≤ 2 ^ 30) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have ha : (a.zeroExtend 128).toNat = a.toNat := by have := a.isLt; simp; omega
  have hb : (b.zeroExtend 128).toNat = b.toNat := by have := b.isLt; simp; omega
  have hp : (a.zeroExtend 128 * b.zeroExtend 128).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, ha, hb, Nat.mod_eq_of_lt (by omega)]
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hp]; omega

private theorem mul_toNat_1g {a b : BitVec 64} (h : a.toNat * b.toNat ≤ 2 ^ 30) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]

private theorem not_isize_sub_align_lt {sz align : BitVec 64}
    (hsz : sz.toNat ≤ 2 ^ 30) (ha : align.toNat ≤ 16) :
    ¬ (0x8000000000000000#64 - align < sz) := by
  rw [BitVec.lt_def,
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change align.toNat ≤ 2 ^ 63; omega)]
  change ¬ (2 ^ 63 - align.toNat < sz.toNat); omega

private theorem grow_cap_u8_aux {oldCap : Nat} {dblBv x1 x2 : BitVec 64}
    (hdbl : dblBv = BitVec.ofNat 64 (2 * oldCap))
    (hcap : 2 * oldCap ≤ 2 ^ 30) (hsum : x1.toNat + x2.toNat ≤ 2 ^ 30) (altBv : BitVec 64) :
    (let minCap := if (1#64 == 1#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)
       else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
     let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then dblBv else altBv
     let m1 := if decide (dbl < x2 + x1) = true then x2 + x1 else dbl
     if decide (minCap < m1) = true then m1 else minCap) =
      BitVec.ofNat 64 (rawVecGrowCapGen 1 oldCap (x1.toNat + x2.toNat)) := by
  have hadd : x2 + x1 = BitVec.ofNat 64 (x1.toNat + x2.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have h1eq : (1#64 == 1#64) = true := rfl
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
  have hm8 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = BitVec.ofNat 64 8 := rfl
  dsimp only; rw [h1eq, hubfm]
  simp only [↓reduceIte, decide_eq_true_eq, hadd, hdbl, hm8]
  rw [bv_max_if (by omega) (by omega),
    bv_max_if (Nat.max_lt.mpr ⟨by omega, by omega⟩) (by decide)]
  rfl

private theorem cap0_reg :
    (if decide (4#64 < if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
      else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) = true then
      if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
      else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
    else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) = 4#64 := rfl

private theorem grow_one_cap_reg {oldCap : Nat} (hdbl : 2 * oldCap < 2 ^ 64) :
    (let dbl := if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
        BitVec.ofNat 64 oldCap <<< 1
      else (BitVec.ofNat 64 oldCap &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
     if decide (4#64 < dbl) = true then dbl
     else BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) =
      BitVec.ofNat 64 (rawVecGrowOneCap oldCap) := by
  have hdbl_eq : BitVec.ofNat 64 oldCap <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
  have hm4 : BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) = BitVec.ofNat 64 4 := rfl
  dsimp only; rw [hubfm]
  simp only [↓reduceIte, decide_eq_true_eq, hdbl_eq, hm4]
  exact bv_max_if hdbl (by decide)

/-! ## 2. Heap-Parametric Alloc/Realloc & `finish_grow` Step Specs -/

@[expose] def rvAllocStepSpec (block : BitVec 64 → Nat → SepProp)
    (stackNeed req : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.toNat = req ∧ 1 ≤ req ∧ req ≤ 2 ^ 30 ∧
      rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ req⌝ ∗ heapIn
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
      rb'.x0.toNat + req ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb'.x0 req ∗ block rb'.x0 req ∗ heapOut

#derive_abi_frames rvAllocStepSpec

@[expose] def rvReallocStepSpec (block : BitVec 64 → Nat → SepProp)
    (stackNeed : Nat) (oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldReq newReq : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = oldPtr ∧ rb.x1.toNat = oldReq ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ newReq ∧
      rb.x3.toNat = newReq ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
      1 ≤ newReq ∧ newReq ≤ 2 ^ 30⌝ ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heapIn
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧
      rb'.x0.toNat + newReq ≤ USER_VA_LIMIT ∧ rb'.x0.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo rb'.x0 .full bs ∗ ptsToUninit (rb'.x0 + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block rb'.x0 newReq ∗ heapOut

#derive_abi_frames rvReallocStepSpec

@[expose] def rvFinishGrowFreshSpec (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (newReq stackSub : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := 48 + stackSub
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
      rb.x5.toNat * rb.x3.toNat = newReq ∧ 1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
      (rb.x4 = 1#64 ∨ rb.x4 = 8#64) ∧ rb.x4.toNat ≤ newReq⌝ ∗
    ptsToUninit outPtr 24 ∗ heapIn
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗ heapOut

#derive_abi_frames rvFinishGrowFreshSpec

@[expose] def rvFinishGrowReallocSpec (block : BitVec 64 → Nat → SepProp)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldReq newReq stackSub : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := 48 + stackSub
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 ≠ 0#64 ∧ rb.x2 = oldPtr ∧
      oldPtr ≠ 0#64 ∧ rb.x5.toNat * rb.x1.toNat = oldReq ∧ rb.x5.toNat * rb.x3.toNat = newReq ∧
      bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧ 1 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
      (rb.x4 = 1#64 ∨ rb.x4 = 8#64) ∧ rb.x4.toNat ≤ newReq⌝ ∗
    ptsToUninit outPtr 24 ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heapIn
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗ heapOut

#derive_abi_frames rvFinishGrowReallocSpec

attribute [local simp]
  rvAllocStepSpec_frameX16 rvAllocStepSpec_frameX30
  rvReallocStepSpec_frameX16 rvReallocStepSpec_frameX30
  rvFinishGrowFreshSpec_frameX16 rvFinishGrowFreshSpec_frameX30
  rvFinishGrowReallocSpec_frameX16 rvFinishGrowReallocSpec_frameX30

set_option hygiene false in
local macro "prove_rv_fg_fresh" : tactic => `(tactic| {
  have hshim := rust_no_alloc_shim_in_runtime_ctx (onExit := onExit) (pl := pl) hplR hrt
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [rvFinishGrowFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, hout24, hx1, hmul, hn1, hn1g, hal4, halNew⟩ => ?_
  subst hx0
  have humulh := umulh_zero (hmul ▸ hn1g)
  have hmul_tn : (rb.x5 * rb.x3).toNat = newReq := (mul_toNat_1g (hmul ▸ hn1g)).trans hmul
  have hmul_bv : rb.x5 * rb.x3 = BitVec.ofNat 64 newReq := by
    apply BitVec.eq_of_toNat_eq; rw [hmul_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal16 : rb.x4.toNat ≤ 16 := by rcases hal4 with hx4 | hx4 <;> rw [hx4] <;> decide
  sym_stack_alloc 48; sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps; sym_branch hbr_isize
    · exfalso; simp only [decide_eq_true_eq] at hbr_isize
      exact not_isize_sub_align_lt (hmul_tn ▸ hn1g) hal16 hbr_isize
    · sym_branch hbr_old0
      · sym_branch hbr_new0
        · exfalso; simp only [beq_iff_eq] at hbr_new0
          have hz : (rb.x5 * rb.x3).toNat = 0 := by rw [hbr_new0]; rfl
          omega
        · sym_call hshim; sym_steps; sym_call halloc
          sym_branch hbr_nz
          · sym_steps; sym_stack_free; rw [hmul_bv]; sym_ret
            refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame
          · simp only [bne_eq_false_iff_eq] at hbr_nz
            simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
            exact reaches_contradict_false (by sep_cancel)
      · exfalso; simp [hx1] at hbr_old0 })

set_option hygiene false in
local macro "prove_rv_fg_realloc" : tactic => `(tactic| {
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [rvFinishGrowReallocSpec]
  refine reaches_pure_4th fun ⟨hx0, hout24, hx1_ne, hx2, hold_nz, hmOld, hmNew,
    hbsOld, holdNew, hn1, hn1g, hal4, halNew⟩ => ?_
  subst hx0 hx2
  have humulh := umulh_zero (hmNew ▸ hn1g)
  have hmul_tn : (rb.x5 * rb.x3).toNat = newReq := (mul_toNat_1g (hmNew ▸ hn1g)).trans hmNew
  have hold_tn : (rb.x5 * rb.x1).toNat = oldReq :=
    (mul_toNat_1g (by omega : rb.x5.toNat * rb.x1.toNat ≤ 2 ^ 30)).trans hmOld
  have hmul_bv : rb.x5 * rb.x3 = BitVec.ofNat 64 newReq := by
    apply BitVec.eq_of_toNat_eq; rw [hmul_tn, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hal16 : rb.x4.toNat ≤ 16 := by rcases hal4 with hx4 | hx4 <;> rw [hx4] <;> decide
  sym_stack_alloc 48; sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps; sym_branch hbr_isize
    · exfalso; simp only [decide_eq_true_eq] at hbr_isize
      exact not_isize_sub_align_lt (hmul_tn ▸ hn1g) hal16 hbr_isize
    · sym_branch hbr_old0
      · exfalso; simp only [beq_iff_eq] at hbr_old0; exact hx1_ne hbr_old0
      · sym_steps; sym_call hrealloc
        sym_branch hbr_nz
        · sym_steps; sym_stack_free; rw [hmul_bv]; sym_ret
          refine Entails.trans ?_ (bupd_mono (sepExists_intro _ rb_ret.x0)); sep_frame
        · simp only [bne_eq_false_iff_eq] at hbr_nz
          simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel) })

theorem proto_fg_fresh_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (newReq stackSub : Nat) (heapIn heapOut : SepProp)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hstk : 64 ≤ stackSub)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rvAllocStepSpec block stackSub newReq heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (rvFinishGrowFreshSpec block outPtr newReq stackSub heapIn heapOut) := by
  have hplR := hpl.runtime
  have hcode : ctx ⊢ CodeAtomLoaded protoFinishGrowAtom pl :=
    Entails.trans halloc_ctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven_shim := hpl.no_veneers protoFinishGrowAtom.id 0x68
  have hven_alloc := hpl.no_veneers protoFinishGrowAtom.id 0x74
  prove_rv_fg_fresh

theorem std_fg_fresh_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (outPtr : BitVec 64)
    (newReq stackSub : Nat) (heapIn heapOut : SepProp)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hstk : 64 ≤ stackSub)
    (halloc : AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rvAllocStepSpec block stackSub newReq heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr stdFinishGrowAtom.id) ctx
      (rvFinishGrowFreshSpec block outPtr newReq stackSub heapIn heapOut) := by
  have hcode : ctx ⊢ CodeAtomLoaded stdFinishGrowAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven_shim := hplR.ven_finish_grow_std_shim
  have hven_alloc := hplR.ven_finish_grow_std_alloc
  prove_rv_fg_fresh

theorem proto_fg_realloc_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldReq newReq stackSub : Nat) (heapIn heapOut : SepProp)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrealloc : AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rvReallocStepSpec block stackSub oldPtr bs oldReq newReq heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (rvFinishGrowReallocSpec block outPtr oldPtr bs oldReq newReq stackSub heapIn heapOut) := by
  have hcode : ctx ⊢ CodeAtomLoaded protoFinishGrowAtom pl :=
    Entails.trans halloc_ctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven_realloc := hpl.no_veneers protoFinishGrowAtom.id 0x58
  prove_rv_fg_realloc

theorem std_fg_realloc_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldReq newReq stackSub : Nat) (heapIn heapOut : SepProp)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hrealloc : AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rvReallocStepSpec block stackSub oldPtr bs oldReq newReq heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr stdFinishGrowAtom.id) ctx
      (rvFinishGrowReallocSpec block outPtr oldPtr bs oldReq newReq stackSub heapIn heapOut) := by
  have hcode : ctx ⊢ CodeAtomLoaded stdFinishGrowAtom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven_realloc := hplR.ven_finish_grow_std_realloc
  prove_rv_fg_realloc

/-! ## 3. Generic `do_reserve_and_handle` (`u8`) & `grow_one` (`104`B / `24`B) -/

@[expose] def rvDoReserveFreshU8Spec (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (newCap stackSub : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := 112 + stackSub
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 30 ∧
      rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat) = newCap ∧ newCap ≤ 2 ^ 30⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ heapIn
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ block newPtr newCap ∗ heapOut

@[expose] def rvDoReserveGrowU8Spec (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap newCap stackSub : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := 112 + stackSub
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
      1 ≤ oldCap ∧ 2 * oldCap ≤ 2 ^ 30 ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 30 ∧
      rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) = newCap ∧ newCap ≤ 2 ^ 30⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block oldPtr oldCap ∗ heapIn
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗ heapOut

set_option hygiene false in
local macro "prove_rv_do_reserve_tail" capBv:term "," hdblPrf:term : tactic => `(tactic| {
  have hge8 : 8 ≤ newCap := by rw [← hcap_eq]; exact Nat.le_max_right _ _
  have hnew_tn : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 $capBv oldPtr)]
  sym_stack_alloc 64; sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps
    have hcap_reg := $hdblPrf
    rw [hx4, hcap_reg, hcap_eq, hx3]
    obtain ⟨_, _, hsret_bnd⟩ := sp64_sret_props hsp hsp_bound
    have hm_new : (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 newCap).toNat = newCap := by
      change 1 * _ = _; rw [hnew_tn, Nat.one_mul]
    have ha1 : (1#64 : BitVec 64) = 1#64 ∨ (1#64 : BitVec 64) = 8#64 := Or.inl rfl
    have ha1_le : (1#64 : BitVec 64).toNat ≤ newCap := by change 1 ≤ newCap; omega
    have hfg1 := hfg ((rb.sp - 64#64) + 8#64)
    sym_call hfg1
    sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_bnd⟩
    sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
    refine Entails.trans ?_ (bupd_mono (sepExists_intro _ newPtr)); sep_frame })

theorem proto_do_reserve_fresh_u8_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (newCap stackSub : Nat) (heapIn heapOut : SepProp)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (rvFinishGrowFreshSpec block outPtr newCap stackSub heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr protoDoReserveAtom.id) ctx
      (rvDoReserveFreshU8Spec block selfPtr oldPtr newCap stackSub heapIn heapOut) := by
  have hcode : ctx ⊢ CodeAtomLoaded protoDoReserveAtom pl :=
    Entails.trans halloc_ctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven_fg := hpl.no_veneers protoDoReserveAtom.id 0x54
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rvDoReserveFreshU8Spec]
  refine reaches_pure_4th fun ⟨hx0, hself16, hx3, hx4, hsum1g, hcap_eq, hcap1g⟩ => ?_
  subst hx0
  prove_rv_do_reserve_tail 0#64, (grow_cap_u8_aux (oldCap := 0) rfl (by decide) hsum1g)

theorem proto_do_reserve_grow_u8_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldCap newCap stackSub : Nat) (heapIn heapOut : SepProp)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (rvFinishGrowReallocSpec block outPtr oldPtr bs oldCap newCap stackSub heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr protoDoReserveAtom.id) ctx
      (rvDoReserveGrowU8Spec block selfPtr oldPtr bs oldCap newCap stackSub heapIn heapOut) := by
  have hcode : ctx ⊢ CodeAtomLoaded protoDoReserveAtom pl :=
    Entails.trans halloc_ctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven_fg := hpl.no_veneers protoDoReserveAtom.id 0x54
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rvDoReserveGrowU8Spec]
  refine reaches_pure_4th fun ⟨hx0, hself16, hx3, hx4, hold1, hold2g, hold_nz, hbs_le,
    hsum1g, hcap_eq, hcap1g⟩ => ?_
  subst hx0
  have hold_le_new : oldCap ≤ newCap := by
    rw [← hcap_eq]; have := rawVecGrowCapGen_ge_double 1 oldCap (rb.x1.toNat + rb.x2.toNat); omega
  have hold_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hold_ne0 : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro hz; have h0 := congrArg BitVec.toNat hz; rw [hold_tn] at h0; change oldCap = 0 at h0; omega
  have hdbl : BitVec.ofNat 64 oldCap <<< 1 = BitVec.ofNat 64 (2 * oldCap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hm_old : (1#64 : BitVec 64).toNat * (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    change 1 * _ = _; rw [hold_tn, Nat.one_mul]
  prove_rv_do_reserve_tail (BitVec.ofNat 64 oldCap), (grow_cap_u8_aux hdbl hold2g hsum1g)

@[expose] def rvGrowOneFreshSpec (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (elemSize stackSub : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := 112 + stackSub
  pre := fun rb =>
    let newReq := elemSize * 4
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 8 ≤ newReq ∧ newReq ≤ 2 ^ 30⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ heapIn
  post := fun _ _ =>
    let newReq := elemSize * 4
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ block newPtr newReq ∗ heapOut

@[expose] def rvGrowOneGrowSpec (block : BitVec 64 → Nat → SepProp)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (elemSize oldCap stackSub : Nat) (heapIn heapOut : SepProp) : AbiSpec where
  stackNeed := 112 + stackSub
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧ 8 ≤ elemSize ∧ newReq ≤ 2 ^ 30⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗ heapIn
  post := fun _ _ =>
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      block newPtr newReq ∗ heapOut

set_option hygiene false in
local macro "prove_rv_grow_one_fresh" req:num szBv:term : tactic => `(tactic| {
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rvGrowOneFreshSpec]
  refine reaches_pure_4th fun ⟨hx0, _, _, _⟩ => ?_
  subst hx0
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 0#64 oldPtr)]
  sym_stack_alloc 64; sym_steps; rw [cap0_reg]
  obtain ⟨_, _, hsret_bnd⟩ := sp64_sret_props hsp hsp_bound
  have hm_req : (BitVec.zeroExtend 64 (BitVec.truncate 32 $szBv)).toNat *
      (4#64 : BitVec 64).toNat = $req := rfl
  have ha8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 1#64 ∨
      BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64) ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ $req := ⟨Or.inr rfl, by decide⟩
  have hfg1 := hfg ((rb.sp - 64#64) + 8#64)
  sym_call hfg1
  sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_bnd⟩
  sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ newPtr)); sep_frame })

set_option hygiene false in
local macro "prove_rv_grow_one_grow" sz:num szBv:term : tactic => `(tactic| {
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rvGrowOneGrowSpec]
  refine reaches_pure_4th fun ⟨hx0, _, hold1, hold_nz, hbs_le, _, hnew1g⟩ => ?_
  subst hx0
  let newCap := rawVecGrowOneCap oldCap
  have hge2 : 2 * oldCap ≤ newCap := Nat.le_max_left _ _
  have hge4 : 4 ≤ newCap := Nat.le_max_right _ _
  have hold_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnew_tn : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hold_ne0 : BitVec.ofNat 64 oldCap ≠ 0#64 := by
    intro hz; have h0 := congrArg BitVec.toNat hz; rw [hold_tn] at h0; change oldCap = 0 at h0; omega
  sep_rw [Entails.of_eq (ptsToU64_pair_eq rb.x0 (BitVec.ofNat 64 oldCap) oldPtr)]
  sym_stack_alloc 64; sym_steps
  rw [grow_one_cap_reg (by omega : 2 * oldCap < 2 ^ 64)]
  obtain ⟨_, _, hsret_bnd⟩ := sp64_sret_props hsp hsp_bound
  have hm_old : (BitVec.zeroExtend 64 (BitVec.truncate 32 $szBv)).toNat *
      (BitVec.ofNat 64 oldCap).toNat = $sz * oldCap := by change $sz * _ = _; rw [hold_tn]
  have hm_new : (BitVec.zeroExtend 64 (BitVec.truncate 32 $szBv)).toNat *
      (BitVec.ofNat 64 newCap).toNat = $sz * newCap := by change $sz * _ = _; rw [hnew_tn]
  have ha8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 1#64 ∨
      BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64) ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat ≤ $sz * newCap :=
    ⟨Or.inr rfl, by change 8 ≤ $sz * newCap; omega⟩
  have hfg1 := hfg ((rb.sp - 64#64) + 8#64)
  sym_call hfg1
  sym_open_inv as ⟨newPtr, hnew_nz, hnew_al, hnew_va, hnew_bnd⟩
  sym_steps; sym_stack_free; rw [← ptsToU64_pair_eq]; sym_ret
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ newPtr)); sep_frame })

theorem grow_one_104_fresh_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (stackSub : Nat) (heapIn heapOut : SepProp)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (rvFinishGrowFreshSpec block outPtr 416 stackSub heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr growOneChainAtom.id) ctx
      (rvGrowOneFreshSpec block selfPtr oldPtr 104 stackSub heapIn heapOut) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneChainAtom pl :=
    Entails.trans halloc_ctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven_fg := hpl.no_veneers growOneChainAtom.id 0x38
  prove_rv_grow_one_fresh 416 104#64

theorem grow_one_104_grow_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldCap stackSub : Nat) (heapIn heapOut : SepProp)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (rvFinishGrowReallocSpec block outPtr oldPtr bs (104 * oldCap)
        (104 * rawVecGrowOneCap oldCap) stackSub heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr growOneChainAtom.id) ctx
      (rvGrowOneGrowSpec block selfPtr oldPtr bs 104 oldCap stackSub heapIn heapOut) := by
  have hcode : ctx ⊢ CodeAtomLoaded growOneChainAtom pl :=
    Entails.trans halloc_ctx (by unfold ProtocolAllocDropCtx; sep_cancel)
  have hven_fg := hpl.no_veneers growOneChainAtom.id 0x38
  prove_rv_grow_one_grow 104 104#64

theorem grow_one_24_fresh_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (stackSub : Nat) (heapIn heapOut : SepProp)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr stdFinishGrowAtom.id) ctx
      (rvFinishGrowFreshSpec block outPtr 96 stackSub heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr stdGrowOneVecU8Atom.id) ctx
      (rvGrowOneFreshSpec block selfPtr oldPtr 24 stackSub heapIn heapOut) := by
  have hcode : ctx ⊢ CodeAtomLoaded stdGrowOneVecU8Atom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hplR.ven_grow_one_std_fg
  have hfg := fun outPtr => by
    have h := hfg outPtr; rw [← hplR.alias_finish_grow_std] at h; exact h
  prove_rv_grow_one_fresh 96 24#64

theorem grow_one_24_grow_gen_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (selfPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (oldCap stackSub : Nat) (heapIn heapOut : SepProp)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hfg : ∀ outPtr, AbiCallOk onExit (pl.atomAddr stdFinishGrowAtom.id) ctx
      (rvFinishGrowReallocSpec block outPtr oldPtr bs (24 * oldCap)
        (24 * rawVecGrowOneCap oldCap) stackSub heapIn heapOut)) :
    AbiCallOk onExit (pl.atomAddr stdGrowOneVecU8Atom.id) ctx
      (rvGrowOneGrowSpec block selfPtr oldPtr bs 24 oldCap stackSub heapIn heapOut) := by
  have hcode : ctx ⊢ CodeAtomLoaded stdGrowOneVecU8Atom pl :=
    Entails.trans hrt (by unfold RuntimeLoadedCtx; sep_cancel)
  have hven := hplR.ven_grow_one_std_fg
  have hfg := fun outPtr => by
    have h := hfg outPtr; rw [← hplR.alias_finish_grow_std] at h; exact h
  prove_rv_grow_one_grow 24 24#64

end LibsignalBinary.Proofs.Protocol.RawVecGenBase
