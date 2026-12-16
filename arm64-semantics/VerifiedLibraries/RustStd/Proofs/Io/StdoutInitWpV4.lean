/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Pure.StdoutPure
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLockBase
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutInitV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

/-!
# V4 `wpFnTerm` Proofs for `StdoutInit` Atoms (`Io.StdoutInitWpV4`)

Proves erased-mode V4 `wpFnTerm` contracts for the three V4-certified atoms in `StdoutInitV4`:
- `stdoutInitClosure_l2`
- `stdoutInitVtableShim_l2` (identical IR to `stdoutInitClosure_l2`)
- `stdoutInitializeFast_l2`
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

private theorem align4_and3_zero {p : BitVec 64} (h : p.toNat % 4 = 0) :
    p &&& 3#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 3 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl]
  have hmod : p.toNat &&& 3 = p.toNat % 4 := by
    change p.toNat &&& (2 ^ 2 - 1) = p.toNat % 2 ^ 2
    exact Nat.and_two_pow_sub_one_eq_mod p.toNat 2
  omega

private theorem encodeLE_w128_zero :
    Val.encodeLE .w128 (.v128 0#128) = leBytes64 0#64 ++ leBytes64 0#64 := by decide

private theorem encodeLE_w128_0_1024 :
    Val.encodeLE .w128 (.v128 0x00000000000004000000000000000000#128) =
      leBytes64 0#64 ++ leBytes64 1024#64 := by decide

private theorem split_zero_u64_u32_u32 (addr : BitVec 64) :
    ptsTo addr .full (leBytes64 0#64 ++ leBytes64 0#64) =
      (ptsToU64 addr .full 0#64 ∗ ptsToU32 (addr + 8#64) .full 0#32 ∗
        ptsToU32 (addr + 12#64) .full 0#32) := by
  have h1 := ptsTo_append (addr := addr) (dq := .full)
    (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
  rw [show BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 from rfl] at h1
  have h2 := ptsTo_append (addr := addr + 8#64) (dq := .full)
    (bs1 := leBytes32 0#32) (bs2 := leBytes32 0#32) (by decide)
  rw [show BitVec.ofNat 64 (leBytes32 0#32).length = 4#64 from rfl, BitVec.add_assoc] at h2
  have hz : leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 := by decide
  rw [h1]; conv => lhs; arg 2; rw [hz]
  rw [h2]; rfl

private theorem split_u64_pair_16 (addr v1 v2 : BitVec 64) :
    ptsTo (addr + 16#64) .full (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 (addr + 16#64) .full v1 ∗ ptsToU64 (addr + 24#64) .full v2) := by
  have h := ptsTo_append (addr := addr + 16#64) (dq := .full)
    (bs1 := leBytes64 v1) (bs2 := leBytes64 v2) (by simp)
  rw [show BitVec.ofNat 64 (leBytes64 v1).length = 8#64 from rfl, BitVec.add_assoc] at h
  exact h

private theorem split_rep16_zeros (addr : BitVec 64) :
    ptsTo addr .full (List.replicate 16 0#8) =
      (ptsTo addr .full (List.replicate 8 0#8) ∗
        ptsTo (addr + 8#64) .full (List.replicate 8 0#8)) := by
  have h := ptsTo_append (addr := addr) (dq := .full)
    (bs1 := List.replicate 8 0#8) (bs2 := List.replicate 8 0#8) (by decide)
  have hrep : List.replicate 16 (0#8 : BitVec 8) = List.replicate 8 0#8 ++ List.replicate 8 0#8 := by decide
  rw [hrep]; simpa using h

public theorem stdoutInitClosure_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (base closurePtr slotPtr : BitVec 64)
    (physAvail slotsAvail : Nat)
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {shimSpec allocSpec : V4CallSpec SepProp}
    (hShim : envCtx.calls 0 (ccId_gpr 0 0) shimSpec)
    (hShimPre : emp ⊢ shimSpec.pre [])
    (hShimPost : ∀ rets, shimSpec.post [] rets ⊢ ⌜rets = []⌝)
    (hAlloc : envCtx.calls 1 (ccId_gpr 2 1) allocSpec)
    (hAllocPre :
      (⌜Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail⌝ ∗
        m.Heap physAvail slotsAvail) ⊢
      allocSpec.pre [.int .w64 1024#64, .int .w64 1#64])
    (hAllocPost : ∀ rets,
      allocSpec.post [.int .w64 1024#64, .int .w64 1#64] rets ⊢
      ∃ₛ bufPtr : BitVec 64,
        ⌜rets = [.int .w64 bufPtr] ∧ bufPtr ≠ 0#64 ∧
          bufPtr.toNat % 16 = 0 ∧
          bufPtr.toNat + 1024 ≤ USER_VA_LIMIT ∧
          bufPtr.toNat + 1024 ≤ 2 ^ 64⌝ ∗
        ptsToUninit bufPtr 1024 ∗ m.Block bufPtr 1024 ∗
        m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP)) :
    (⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
      slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
      base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 64 ≤ 2 ^ 48 ∧
      Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail⌝ ∗
      ptsToU64 closurePtr .full slotPtr ∗
      ptsToU64 slotPtr .full base ∗
      ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
      ptsTo (base + 32#64) .full (List.replicate 16 0#8) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8) ∗
      m.Heap physAvail slotsAvail) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdoutInitClosure_l2 ab
      (fun rets => |==> (⌜rets = []⌝ ∗
        ptsToU64 closurePtr .full slotPtr ∗
        ptsToU64 slotPtr .full 0#64 ∗
        (⌜base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 64 ≤ 2 ^ 48⌝ ∗
          ptsToU64 base .full 0#64 ∗
          ptsToU32 (base + 8#64) .full 0#32 ∗
          ptsToU32 (base + 12#64) .full 0#32 ∗
          ptsToU64 (base + 16#64) .full 0#64 ∗
          ∃ₛ bufPtr : BitVec 64,
            ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
              bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
              bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧
              Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP []⌝ ∗
            bufWriterStdoutFields (base + 24#64) 1024#64 bufPtr 0 ∗
            bufWriterStdoutBuf 1024#64 bufPtr [] ∗
            ptsTo (base + 49#64) .full (List.replicate 7 0#8) ∗
            m.Block bufPtr Pure.STDOUT_BUF_CAP) ∗
        m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP)))
      (fun _ => ⌜False⌝) (fun out _ => onExit out)
      [.int .w64 closurePtr] := by
  apply pure_sepConj_elim_left
  rintro ⟨_, _, _, _, hbase_ne, hbase_al, hbase_bnd, hphys, hslots⟩
  -- Block 0: load slotPtr, load base, store 0 at slotPtr, test base == 0 → false → Block 1
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_load_step (addr := closurePtr) (dq := .full) (bs := leBytes64 slotPtr)
    (F := ptsToU64 slotPtr .full base ∗
      ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
      ptsTo (base + 32#64) .full (List.replicate 16 0#8) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8) ∗
      m.Heap physAvail slotsAvail)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 slotPtr) (by dsimp only [ptsToU64]; sep_perm) ?_
  refine StdoutV4.wp_load_step (addr := slotPtr) (dq := .full) (bs := leBytes64 base)
    (F := ptsTo closurePtr .full (leBytes64 slotPtr) ∗
      ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
      ptsTo (base + 32#64) .full (List.replicate 16 0#8) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8) ∗
      m.Heap physAvail slotsAvail)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 base) (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_store_full_step (addr := slotPtr) (oldBs := leBytes64 base) (newBs := leBytes64 0#64)
    (F := ptsTo closurePtr .full (leBytes64 slotPtr) ∗
      ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
      ptsTo (base + 32#64) .full (List.replicate 16 0#8) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8) ∗
      m.Heap physAvail slotsAvail)
    rfl (by simp) rfl (by sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
    (by simp [ProofLib.V4.evalCmpPred, hbase_ne]) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 1: call shim, call __rust_alloc(1024, 1), test bufPtr == 0 → false → Block 2
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_call_step (spec := shimSpec) (argVals := [])
    (F := ptsTo closurePtr .full (leBytes64 slotPtr) ∗
      ptsTo slotPtr .full (leBytes64 0#64) ∗
      ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
      ptsTo (base + 32#64) .full (List.replicate 16 0#8) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8) ∗
      m.Heap physAvail slotsAvail)
    rfl hShim
    (Entails.trans (by rw [emp_sepConj]; sep_perm : _ ⊢ emp ∗ _) (sepConj_mono_left _ hShimPre))
    (fun rets0 => ?_)
  refine Entails.trans (sepConj_mono_left _ (hShimPost rets0)) ?_
  apply pure_sepConj_elim_left; intro hrets0; subst hrets0
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_call_step (spec := allocSpec)
    (argVals := [.int .w64 1024#64, .int .w64 1#64])
    (F := ptsTo closurePtr .full (leBytes64 slotPtr) ∗
      ptsTo slotPtr .full (leBytes64 0#64) ∗
      ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
      ptsTo (base + 32#64) .full (List.replicate 16 0#8) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8))
    rfl hAlloc
    (Entails.trans (by
        refine StdoutV4.sepConj_pure_intro_l ⟨hphys, hslots⟩ ?_; sep_perm)
      (sepConj_mono_left _ hAllocPre))
    (fun rets1 => ?_)
  refine Entails.trans (sepConj_mono_left _ (hAllocPost rets1)) ?_
  rw [sepExists_sepConj_left]
  apply sepExists_elim; intro bufPtr
  apply StdoutV4.sepConj_pure_elim_l
  rintro ⟨hrets1, hbuf_ne, hbuf_al, hbuf_va, hbuf_bnd⟩
  subst hrets1
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
    (by simp [ProofLib.V4.evalCmpPred, hbuf_ne]) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 2: initialize 56-byte StdoutPayloadReady fields
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const128
  refine StdoutV4.wp_store_full_step (addr := base) (oldBs := List.replicate 16 0#8)
    (newBs := leBytes64 0#64 ++ leBytes64 0#64)
    (F := ptsToUninit bufPtr 1024 ∗ m.Block bufPtr 1024 ∗
      m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP) ∗
      ptsTo closurePtr .full (leBytes64 slotPtr) ∗
      ptsTo slotPtr .full (leBytes64 0#64) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
      ptsTo (base + 32#64) .full (List.replicate 16 0#8) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8))
    rfl (by decide) encodeLE_w128_zero (by sep_perm) ?_
  apply StdoutV4.wp_pure_const128
  refine StdoutV4.wp_store_full_step (addr := base + 16#64) (oldBs := List.replicate 16 0#8)
    (newBs := leBytes64 0#64 ++ leBytes64 1024#64)
    (F := ptsTo base .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsToUninit bufPtr 1024 ∗ m.Block bufPtr 1024 ∗
      m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP) ∗
      ptsTo closurePtr .full (leBytes64 slotPtr) ∗
      ptsTo slotPtr .full (leBytes64 0#64) ∗
      ptsTo (base + 32#64) .full (List.replicate 16 0#8) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8))
    rfl (by decide) encodeLE_w128_0_1024 (by sep_perm) ?_
  refine StdoutV4.wp_store_full_step (addr := base + 32#64) (oldBs := List.replicate 8 0#8)
    (newBs := leBytes64 bufPtr)
    (F := ptsTo (base + 16#64) .full (leBytes64 0#64 ++ leBytes64 1024#64) ∗
      ptsTo base .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsToUninit bufPtr 1024 ∗ m.Block bufPtr 1024 ∗
      m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP) ∗
      ptsTo closurePtr .full (leBytes64 slotPtr) ∗
      ptsTo slotPtr .full (leBytes64 0#64) ∗
      ptsTo (base + 32#64 + 8#64) .full (List.replicate 8 0#8) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8))
    rfl (by decide) rfl (by rw [split_rep16_zeros (base + 32#64)]; sep_perm) ?_
  refine StdoutV4.wp_store_full_step (addr := base + 32#64 + 8#64) (oldBs := List.replicate 8 0#8)
    (newBs := leBytes64 0#64)
    (F := ptsTo (base + 32#64) .full (leBytes64 bufPtr) ∗
      ptsTo (base + 16#64) .full (leBytes64 0#64 ++ leBytes64 1024#64) ∗
      ptsTo base .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsToUninit bufPtr 1024 ∗ m.Block bufPtr 1024 ∗
      m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP) ∗
      ptsTo closurePtr .full (leBytes64 slotPtr) ∗
      ptsTo slotPtr .full (leBytes64 0#64) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8))
    rfl (by decide) rfl (by sep_perm) ?_
  refine StdoutV4.wp_store_full_step (addr := base + 48#64) (oldBs := [0#8]) (newBs := [0#8])
    (F := ptsTo (base + 32#64 + 8#64) .full (leBytes64 0#64) ∗
      ptsTo (base + 32#64) .full (leBytes64 bufPtr) ∗
      ptsTo (base + 16#64) .full (leBytes64 0#64 ++ leBytes64 1024#64) ∗
      ptsTo base .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsToUninit bufPtr 1024 ∗ m.Block bufPtr 1024 ∗
      m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
        (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP) ∗
      ptsTo closurePtr .full (leBytes64 slotPtr) ∗
      ptsTo slotPtr .full (leBytes64 0#64) ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8))
    rfl rfl rfl (by dsimp only [ptsToU8]; sep_perm) ?_
  refine StdoutV4.wp_ret_step (retVals := []) rfl ?_
  refine Entails.trans ?_ (bupd_intro _)
  refine pure_sepConj_intro_left rfl ?_
  dsimp only [bufWriterStdoutFields, bufWriterStdoutBuf, Pure.STDOUT_BUF_CAP, List.length_nil]
  simp only [BitVec.add_assoc, ptsTo_nil, emp_sepConj, BitVec.add_zero]
  rw [split_zero_u64_u32_u32 base, split_u64_pair_16 base 0#64 1024#64]
  have hinv := Pure.LineWriterBufInv_init 1024
  have h32_8 : (32#64 : BitVec 64) + 8#64 = 40#64 := rfl
  have h24_8 : (24#64 : BitVec 64) + 8#64 = 32#64 := rfl
  have h24_16 : (24#64 : BitVec 64) + 16#64 = 40#64 := rfl
  have h24_24 : (24#64 : BitVec 64) + 24#64 = 48#64 := rfl
  have h1024_0 : (1024#64 : BitVec 64).toNat - 0 = 1024 := rfl
  rw [h32_8, h24_8, h24_16, h24_24, h1024_0]
  refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepExists_intro _ bufPtr)))))))))
  dsimp only [ptsToU64, ptsToU8]
  sep_cancel

public theorem stdoutInitVtableShim_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (base closurePtr slotPtr : BitVec 64)
    (physAvail slotsAvail : Nat)
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {shimSpec allocSpec : V4CallSpec SepProp}
    (hShim : envCtx.calls 0 (ccId_gpr 0 0) shimSpec)
    (hShimPre : emp ⊢ shimSpec.pre [])
    (hShimPost : ∀ rets, shimSpec.post [] rets ⊢ ⌜rets = []⌝)
    (hAlloc : envCtx.calls 1 (ccId_gpr 2 1) allocSpec)
    (hAllocPre :
      (⌜Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail⌝ ∗
        m.Heap physAvail slotsAvail) ⊢
      allocSpec.pre [.int .w64 1024#64, .int .w64 1#64])
    (hAllocPost : ∀ rets,
      allocSpec.post [.int .w64 1024#64, .int .w64 1#64] rets ⊢
      ∃ₛ bufPtr : BitVec 64,
        ⌜rets = [.int .w64 bufPtr] ∧ bufPtr ≠ 0#64 ∧
          bufPtr.toNat % 16 = 0 ∧
          bufPtr.toNat + 1024 ≤ USER_VA_LIMIT ∧
          bufPtr.toNat + 1024 ≤ 2 ^ 64⌝ ∗
        ptsToUninit bufPtr 1024 ∗ m.Block bufPtr 1024 ∗
        m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP)) :
    (⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
      slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
      base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 64 ≤ 2 ^ 48 ∧
      Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP ≤ slotsAvail⌝ ∗
      ptsToU64 closurePtr .full slotPtr ∗
      ptsToU64 slotPtr .full base ∗
      ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
      ptsTo (base + 32#64) .full (List.replicate 16 0#8) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8) ∗
      m.Heap physAvail slotsAvail) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdoutInitVtableShim_l2 ab
      (fun rets => |==> (⌜rets = []⌝ ∗
        ptsToU64 closurePtr .full slotPtr ∗
        ptsToU64 slotPtr .full 0#64 ∗
        (⌜base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 64 ≤ 2 ^ 48⌝ ∗
          ptsToU64 base .full 0#64 ∗
          ptsToU32 (base + 8#64) .full 0#32 ∗
          ptsToU32 (base + 12#64) .full 0#32 ∗
          ptsToU64 (base + 16#64) .full 0#64 ∗
          ∃ₛ bufPtr : BitVec 64,
            ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
              bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
              bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧
              Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP []⌝ ∗
            bufWriterStdoutFields (base + 24#64) 1024#64 bufPtr 0 ∗
            bufWriterStdoutBuf 1024#64 bufPtr [] ∗
            ptsTo (base + 49#64) .full (List.replicate 7 0#8) ∗
            m.Block bufPtr Pure.STDOUT_BUF_CAP) ∗
        m.Heap (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDOUT_BUF_CAP)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDOUT_BUF_CAP)))
      (fun _ => ⌜False⌝) (fun out _ => onExit out)
      [.int .w64 closurePtr] :=
  stdoutInitClosure_wp m base closurePtr slotPtr physAvail slotsAvail
    hShim hShimPre hShimPost hAlloc hAllocPre hAllocPost

public theorem stdoutInitializeFast_wp {onExit : ProcessOutcome → Prop}
    (base : BitVec 64) (Rest : SepProp)
    (hbase_al : base.toNat % 8 = 0) (hbase_bnd : base.toNat + 64 ≤ 2 ^ 48)
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    (hSym : envCtx.symAddr 0 = base) :
    (ptsToU32 (base + 56#64) .full 0#32 ∗ Rest) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdoutInitializeFast_l2 ab
      (fun rets => |==> (⌜rets = []⌝ ∗ ptsToU32 (base + 56#64) .full 0#32 ∗ Rest))
      (fun _ => ⌜False⌝) (fun out _ => onExit out) [] := by
  have honce_al : (base + 56#64).toNat % 4 = 0 := by
    have hadd : (base + 56#64).toNat = base.toNat + 56 := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by change base.toNat + 56 < 2 ^ 64; omega)
    omega
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_nil]
  apply StdoutV4.wp_pure_symAddr (res := base + 56#64) (by simp [hSym])
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_and rfl rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true)
    (by simp [ProofLib.V4.evalCmpPred, align4_and3_zero honce_al]) ?_
  apply StdoutV4.wp_assert_step rfl
  refine StdoutV4.wp_loadAtm_step (addr := base + 56#64) (dq := .full)
    (bs := leBytes32 0#32) (F := Rest)
    rfl (by simp) (StdoutV4.decodeLE_w32_leBytes32 0#32) (by dsimp only [ptsToU32]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_nil]
  refine StdoutV4.wp_ret_step (retVals := []) rfl ?_
  refine Entails.trans ?_ (bupd_intro _)
  refine pure_sepConj_intro_left rfl ?_
  dsimp only [ptsToU32]; sep_perm

end VerifiedLibraries.RustStd
