/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutInit
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutCleanupV4
import VerifiedLibraries.RustStd.Proofs.Io.StdoutV4Helpers

/-!
# V4 `wpFnTerm` Proofs for `StdoutCleanup` Atoms (`Io.StdoutCleanupWpV4`)

Proves erased-mode V4 `wpFnTerm` contracts for all four V4-certified atoms in `StdoutCleanupV4`:
- `stdoutCleanupClosure_l2`
- `stdoutCleanupVtableShim_l2` (identical IR to `stdoutCleanupClosure_l2`)
- `stdoutCleanupInitFast_l2`
- `dropGlueLineWriter_l2`
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.Arm64.V4 VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

private theorem align4_and3_zero_cl {p : BitVec 64} (h : p.toNat % 4 = 0) :
    p &&& 3#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, show (3#64 : BitVec 64).toNat = 3 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl]
  have hmod : p.toNat &&& 3 = p.toNat % 4 := by
    change p.toNat &&& (2 ^ 2 - 1) = p.toNat % 2 ^ 2
    exact Nat.and_two_pow_sub_one_eq_mod p.toNat 2
  omega

private theorem encodeLE_w128_zero_rep :
    Val.encodeLE .w128 (.v128 0#128) = List.replicate 16 0#8 := by decide

private theorem encodeLE_w128_one_zero :
    Val.encodeLE .w128 (.v128 1#128) = leBytes64 1#64 ++ leBytes64 0#64 := by decide

private theorem merge_zero32_cl (base : BitVec 64) :
    (ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8)) =
      ptsTo base .full (List.replicate 32 0#8) := by
  have heq : List.replicate 32 (0#8 : BitVec 8) =
      List.replicate 16 0#8 ++ List.replicate 16 0#8 := by decide
  rw [heq, ptsTo_append (by decide)]; rfl

private theorem split_u64_pair_32 (base v1 v2 : BitVec 64) :
    ptsTo (base + 32#64) .full (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 (base + 32#64) .full v1 ∗ ptsToU64 (base + 40#64) .full v2) := by
  have h := ptsTo_append (addr := base + 32#64) (dq := .full)
    (bs1 := leBytes64 v1) (bs2 := leBytes64 v2) (by simp)
  rw [show BitVec.ofNat 64 (leBytes64 v1).length = 8#64 from rfl, BitVec.add_assoc] at h
  exact h

private theorem bwFields_pad7_to_uninit32_v4 (bwPtr cap bufPtr : BitVec 64) :
    (bufWriterStdoutFields bwPtr cap bufPtr 0 ∗
      ptsTo (bwPtr + 25#64) .full (List.replicate 7 0#8)) ⊢
      |==> ptsToUninit bwPtr 32 := by
  unfold bufWriterStdoutFields ptsToU64 ptsToU8
  let bs32 := leBytes64 cap ++ (leBytes64 bufPtr ++ (leBytes64 0#64 ++ ([0#8] ++ List.replicate 7 0#8)))
  have hlen : bs32.length = 32 := by
    dsimp only [bs32]; simp
  have hmerge :
      ptsTo bwPtr .full bs32 =
        ((ptsTo bwPtr .full (leBytes64 cap) ∗
          ptsTo (bwPtr + 0x8#64) .full (leBytes64 bufPtr) ∗
          ptsTo (bwPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 0)) ∗
          ptsTo (bwPtr + 0x18#64) .full [0#8]) ∗
          ptsTo (bwPtr + 25#64) .full (List.replicate 7 0#8)) := by
    dsimp only [bs32]
    rw [ptsTo_append (by simp), ptsTo_append (by simp),
        ptsTo_append (by decide), ptsTo_append (by decide)]
    simp only [length_leBytes64, List.length_cons, List.length_nil, BitVec.add_assoc]
    rw [show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
      show (8#64 : BitVec 64) + 16#64 = 24#64 from rfl,
      show (8#64 : BitVec 64) + (8#64 + (8#64 + BitVec.ofNat 64 (0 + 1))) = 25#64 by decide]
    ac_rfl
  refine Entails.trans (Entails.of_eq hmerge.symm) ?_
  rw [← hlen]
  exact ptsTo_uninit_of_full bwPtr bs32

public theorem stdoutCleanupClosure_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (closurePtr envPtr flagPtr : BitVec 64)
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} :
    (let base := stdoutGlobalAddr pl
     ⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
       envPtr.toNat % 8 = 0 ∧ envPtr.toNat + 16 ≤ 2 ^ 64 ∧
       flagPtr ≠ 0#64 ∧
       base.toNat % 8 = 0 ∧ base.toNat + 64 ≤ 2 ^ 48⌝ ∗
     ptsToU64 closurePtr .full envPtr ∗
     ptsToU64 envPtr .full flagPtr ∗
     ptsToU64 (envPtr + 8#64) .full base ∗
     ptsToU8 flagPtr .full 0#8 ∗
     StdoutPayloadZero pl) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdoutCleanupClosure_l2 ab
      (fun rets => |==> (⌜rets = []⌝ ∗
        ptsToU64 closurePtr .full envPtr ∗
        ptsToU64 envPtr .full 0#64 ∗
        ptsToU64 (envPtr + 8#64) .full (stdoutGlobalAddr pl) ∗
        ptsToU8 flagPtr .full 1#8 ∗
        (ptsTo (stdoutGlobalAddr pl) .full (List.replicate 32 0#8) ∗
         ptsToU64 (stdoutGlobalAddr pl + 32#64) .full 1#64 ∗
         ptsToU64 (stdoutGlobalAddr pl + 40#64) .full 0#64 ∗
         ptsToU8 (stdoutGlobalAddr pl + 48#64) .full 0#8 ∗
         ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8))))
      (fun _ => ⌜False⌝) (fun out _ => onExit out)
      [.int .w64 closurePtr] := by
  dsimp only [StdoutPayloadZero]
  apply pure_sepConj_elim_left
  rintro ⟨_, _, _, _, hflag_ne, _, _⟩
  let base := stdoutGlobalAddr pl
  -- Block 0: load envPtr, load flagPtr, load base, store 0 at envPtr, test flagPtr == 0 → false → Block 1
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_load_step (addr := closurePtr) (dq := .full) (bs := leBytes64 envPtr)
    (F := ptsToU64 envPtr .full flagPtr ∗
      ptsToU64 (envPtr + 8#64) .full base ∗
      ptsToU8 flagPtr .full 0#8 ∗
      ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
      ptsTo (base + 32#64) .full (List.replicate 16 0#8) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8))
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 envPtr) (by dsimp only [ptsToU64]; sep_perm) ?_
  refine StdoutV4.wp_load_step (addr := envPtr) (dq := .full) (bs := leBytes64 flagPtr)
    (F := ptsTo closurePtr .full (leBytes64 envPtr) ∗
      ptsToU64 (envPtr + 8#64) .full base ∗
      ptsToU8 flagPtr .full 0#8 ∗
      ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
      ptsTo (base + 32#64) .full (List.replicate 16 0#8) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8))
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 flagPtr) (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_load_step (addr := envPtr + 8#64) (dq := .full) (bs := leBytes64 base)
    (F := ptsTo envPtr .full (leBytes64 flagPtr) ∗
      ptsTo closurePtr .full (leBytes64 envPtr) ∗
      ptsToU8 flagPtr .full 0#8 ∗
      ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
      ptsTo (base + 32#64) .full (List.replicate 16 0#8) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8))
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 base) (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_store_full_step (addr := envPtr) (oldBs := leBytes64 flagPtr) (newBs := leBytes64 0#64)
    (F := ptsTo (envPtr + 8#64) .full (leBytes64 base) ∗
      ptsTo closurePtr .full (leBytes64 envPtr) ∗
      ptsToU8 flagPtr .full 0#8 ∗
      ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
      ptsTo (base + 32#64) .full (List.replicate 16 0#8) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8))
    rfl (by simp) rfl (by sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false)
    (by simp [ProofLib.V4.evalCmpPred, hflag_ne]) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 1: write flag=1, dummy payload at base
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const128
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_store_full_step (addr := flagPtr) (oldBs := [0#8]) (newBs := [1#8])
    (F := ptsTo envPtr .full (leBytes64 0#64) ∗
      ptsTo (envPtr + 8#64) .full (leBytes64 base) ∗
      ptsTo closurePtr .full (leBytes64 envPtr) ∗
      ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
      ptsTo (base + 32#64) .full (List.replicate 16 0#8) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8))
    rfl rfl rfl (by dsimp only [ptsToU8]; sep_perm) ?_
  apply StdoutV4.wp_pure_const128
  refine StdoutV4.wp_store_full_step (addr := base + 32#64) (oldBs := List.replicate 16 0#8)
    (newBs := leBytes64 1#64 ++ leBytes64 0#64)
    (F := ptsTo flagPtr .full [1#8] ∗
      ptsTo envPtr .full (leBytes64 0#64) ∗
      ptsTo (envPtr + 8#64) .full (leBytes64 base) ∗
      ptsTo closurePtr .full (leBytes64 envPtr) ∗
      ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
      ptsToU8 (base + 48#64) .full 0#8 ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8))
    rfl (by decide) encodeLE_w128_one_zero (by sep_perm) ?_
  refine StdoutV4.wp_store_full_step (addr := base + 48#64) (oldBs := [0#8]) (newBs := [0#8])
    (F := ptsTo (base + 32#64) .full (leBytes64 1#64 ++ leBytes64 0#64) ∗
      ptsTo flagPtr .full [1#8] ∗
      ptsTo envPtr .full (leBytes64 0#64) ∗
      ptsTo (envPtr + 8#64) .full (leBytes64 base) ∗
      ptsTo closurePtr .full (leBytes64 envPtr) ∗
      ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8))
    rfl rfl rfl (by dsimp only [ptsToU8]; sep_perm) ?_
  refine StdoutV4.wp_store_full_step (addr := base) (oldBs := List.replicate 16 0#8)
    (newBs := List.replicate 16 0#8)
    (F := ptsTo (base + 48#64) .full [0#8] ∗
      ptsTo (base + 32#64) .full (leBytes64 1#64 ++ leBytes64 0#64) ∗
      ptsTo flagPtr .full [1#8] ∗
      ptsTo envPtr .full (leBytes64 0#64) ∗
      ptsTo (envPtr + 8#64) .full (leBytes64 base) ∗
      ptsTo closurePtr .full (leBytes64 envPtr) ∗
      ptsTo (base + 16#64) .full (List.replicate 16 0#8) ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8))
    rfl (by decide) encodeLE_w128_zero_rep (by sep_perm) ?_
  refine StdoutV4.wp_store_full_step (addr := base + 16#64) (oldBs := List.replicate 16 0#8)
    (newBs := List.replicate 16 0#8)
    (F := ptsTo base .full (List.replicate 16 0#8) ∗
      ptsTo (base + 48#64) .full [0#8] ∗
      ptsTo (base + 32#64) .full (leBytes64 1#64 ++ leBytes64 0#64) ∗
      ptsTo flagPtr .full [1#8] ∗
      ptsTo envPtr .full (leBytes64 0#64) ∗
      ptsTo (envPtr + 8#64) .full (leBytes64 base) ∗
      ptsTo closurePtr .full (leBytes64 envPtr) ∗
      ptsTo (base + 49#64) .full (List.replicate 7 0#8))
    rfl (by decide) encodeLE_w128_zero_rep (by sep_perm) ?_
  refine StdoutV4.wp_ret_step (retVals := []) rfl ?_
  refine Entails.trans ?_ (bupd_intro _)
  refine pure_sepConj_intro_left rfl ?_
  rw [← merge_zero32_cl base, split_u64_pair_32 base 1#64 0#64]
  dsimp only [ptsToU64, ptsToU8]
  sep_perm

public theorem stdoutCleanupVtableShim_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (closurePtr envPtr flagPtr : BitVec 64)
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} :
    (let base := stdoutGlobalAddr pl
     ⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
       envPtr.toNat % 8 = 0 ∧ envPtr.toNat + 16 ≤ 2 ^ 64 ∧
       flagPtr ≠ 0#64 ∧
       base.toNat % 8 = 0 ∧ base.toNat + 64 ≤ 2 ^ 48⌝ ∗
     ptsToU64 closurePtr .full envPtr ∗
     ptsToU64 envPtr .full flagPtr ∗
     ptsToU64 (envPtr + 8#64) .full base ∗
     ptsToU8 flagPtr .full 0#8 ∗
     StdoutPayloadZero pl) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdoutCleanupVtableShim_l2 ab
      (fun rets => |==> (⌜rets = []⌝ ∗
        ptsToU64 closurePtr .full envPtr ∗
        ptsToU64 envPtr .full 0#64 ∗
        ptsToU64 (envPtr + 8#64) .full (stdoutGlobalAddr pl) ∗
        ptsToU8 flagPtr .full 1#8 ∗
        (ptsTo (stdoutGlobalAddr pl) .full (List.replicate 32 0#8) ∗
         ptsToU64 (stdoutGlobalAddr pl + 32#64) .full 1#64 ∗
         ptsToU64 (stdoutGlobalAddr pl + 40#64) .full 0#64 ∗
         ptsToU8 (stdoutGlobalAddr pl + 48#64) .full 0#8 ∗
         ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8))))
      (fun _ => ⌜False⌝) (fun out _ => onExit out)
      [.int .w64 closurePtr] :=
  stdoutCleanupClosure_wp closurePtr envPtr flagPtr

public theorem stdoutCleanupInitFast_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqOnce : Dfrac) (flagPtr : BitVec 64) (Rest : SepProp)
    (hbase_al : (stdoutGlobalAddr pl).toNat % 8 = 0)
    (hbase_bnd : (stdoutGlobalAddr pl).toNat + 64 ≤ 2 ^ 48)
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    (hSym : envCtx.symAddr 0 = stdoutGlobalAddr pl) :
    (ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ Rest) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdoutCleanupInitFast_l2 ab
      (fun rets => |==> (⌜rets = []⌝ ∗
        ptsToU32 (stdoutGlobalAddr pl + 56#64) dqOnce 0#32 ∗ Rest))
      (fun _ => ⌜False⌝) (fun out _ => onExit out) [.int .w64 flagPtr] := by
  have honce_al := stdoutGlobal_once_align hbase_al hbase_bnd
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_symAddr (res := stdoutGlobalAddr pl + 56#64) (by simp [hSym])
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_and rfl rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true)
    (by simp [ProofLib.V4.evalCmpPred, align4_and3_zero_cl honce_al]) ?_
  apply StdoutV4.wp_assert_step rfl
  refine StdoutV4.wp_loadAtm_step (addr := stdoutGlobalAddr pl + 56#64) (dq := dqOnce)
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

public theorem dropGlueLineWriter_wp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (bufBytes outBytes : List (BitVec 8)) (Rest : SepProp)
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {flushSpec : BitVec 64 → V4CallSpec SepProp}
    {deallocSpec : BitVec 64 → V4CallSpec SepProp}
    (hFlush : ∀ bufPtr, envCtx.calls 0 (ccId_gpr 1 1) (flushSpec bufPtr))
    (hFlushPre : ∀ bufPtr,
      (⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
        bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
        bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64 ∧
        Pure.LineWriterBufInv Pure.STDOUT_BUF_CAP bufBytes⌝ ∗
        bufWriterStdoutFields (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr bufBytes.length ∗
        bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗ stdoutStream outBytes) ⊢
      (flushSpec bufPtr).pre [.int .w64 (stdoutGlobalAddr pl + 24#64)])
    (hFlushPost : ∀ bufPtr rets,
      (flushSpec bufPtr).post [.int .w64 (stdoutGlobalAddr pl + 24#64)] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗
        bufWriterStdoutFields (stdoutGlobalAddr pl + 24#64) 1024#64 bufPtr 0 ∗
        bufWriterStdoutBuf 1024#64 bufPtr [] ∗ stdoutStream (outBytes ++ bufBytes))
    (hDealloc : ∀ bufPtr, envCtx.calls 1 (ccId_gpr 3 0) (deallocSpec bufPtr))
    (hDeallocPre : ∀ bufPtr,
      (⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
        bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ USER_VA_LIMIT ∧
        bufPtr.toNat + Pure.STDOUT_BUF_CAP ≤ 2 ^ 64⌝ ∗
        ptsToUninit bufPtr 1024 ∗ m.Block bufPtr 1024 ∗ m.Heap physAvail slotsAvail) ⊢
      (deallocSpec bufPtr).pre [.int .w64 bufPtr, .int .w64 1024#64, .int .w64 1#64])
    (hDeallocPost : ∀ bufPtr rets,
      (deallocSpec bufPtr).post [.int .w64 bufPtr, .int .w64 1024#64, .int .w64 1#64] rets ⊢
      ⌜rets = []⌝ ∗ m.Heap physAvail slotsAvail) :
    (StdoutLineWriterReady pl m bufBytes ∗ m.Heap physAvail slotsAvail ∗ stdoutStream outBytes ∗ Rest) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg dropGlueLineWriter_l2 ab
      (fun rets => |==> (Rest ∗ ⌜rets = []⌝ ∗
        ptsToUninit (stdoutGlobalAddr pl + 24#64) 32 ∗
        m.Heap physAvail slotsAvail ∗ stdoutStream (outBytes ++ bufBytes)))
      (fun _ => ⌜False⌝) (fun out _ => onExit out)
      [.int .w64 (stdoutGlobalAddr pl + 24#64)] := by
  let bwPtr := stdoutGlobalAddr pl + 24#64
  dsimp only [StdoutLineWriterReady]
  rw [sepExists_sepConj_left]
  apply sepExists_elim; intro bufPtr
  apply StdoutV4.sepConj_pure_elim_l
  rintro ⟨hbuf_ne, hbuf_al, hbuf_va, hbuf_bnd, hinv⟩
  -- Block 0: load panicked byte at bwPtr + 24 = 0#8, test bit 0 → false → Block 1
  apply StdoutV4.wpFnTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_load_step (addr := bwPtr + 24#64) (dq := .full) (bs := [0#8])
    (F := ptsToU64 bwPtr .full 1024#64 ∗
      ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
      ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 bufBytes.length) ∗
      bufWriterStdoutBuf 1024#64 bufPtr bufBytes ∗
      ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
      m.Block bufPtr Pure.STDOUT_BUF_CAP ∗
      m.Heap physAvail slotsAvail ∗ stdoutStream outBytes ∗ Rest)
    rfl rfl (StdoutV4.decodeLE_w8_singleton 0#8)
    (by dsimp only [bufWriterStdoutFields, ptsToU8, bwPtr]; sep_perm) ?_
  apply StdoutV4.wp_pure_zext rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_and rfl rfl
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 1: call flush_buf(bwPtr), returns [0#64], eq 0 → true → Block 3
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_or_zero_l rfl rfl
  refine StdoutV4.wp_call_step (spec := flushSpec bufPtr) (argVals := [.int .w64 bwPtr])
    (F := ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
      m.Block bufPtr Pure.STDOUT_BUF_CAP ∗ m.Heap physAvail slotsAvail ∗ Rest)
    rfl (hFlush bufPtr)
    (Entails.trans (by
        refine StdoutV4.sepConj_pure_intro_l ⟨hbuf_ne, hbuf_al, hbuf_va, hbuf_bnd, hinv⟩ ?_
        dsimp only [bufWriterStdoutFields, ptsToU8, bwPtr]; sep_perm)
      (sepConj_mono_left _ (hFlushPre bufPtr)))
    (fun rets0 => ?_)
  refine Entails.trans (sepConj_mono_left _ (hFlushPost bufPtr rets0)) ?_
  apply StdoutV4.sepConj_pure_elim_l; intro hrets0; subst hrets0
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := true) (by decide) ?_
  refine StdoutV4.wp_condBr_true_step rfl rfl ?_
  -- Block 3: load cap = 1024#64 at bwPtr, eq 0 → false → Block 4
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  refine StdoutV4.wp_load_step (addr := bwPtr) (dq := .full) (bs := leBytes64 1024#64)
    (F := ptsToU64 (bwPtr + 8#64) .full bufPtr ∗
      ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 0) ∗
      ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗
      stdoutStream (outBytes ++ bufBytes) ∗
      ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
      m.Block bufPtr Pure.STDOUT_BUF_CAP ∗ m.Heap physAvail slotsAvail ∗ Rest)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 1024#64)
    (by dsimp only [bufWriterStdoutFields, ptsToU64, bwPtr]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_pure_cmp rfl rfl (res := false) (by decide) ?_
  refine StdoutV4.wp_condBr_false_step rfl rfl ?_
  -- Block 4: load bufPtr at bwPtr + 8, call __rust_dealloc(bufPtr, 1024, 1) → Block 5 → ret []
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_add rfl rfl
  refine StdoutV4.wp_load_step (addr := bwPtr + 8#64) (dq := .full) (bs := leBytes64 bufPtr)
    (F := ptsTo bwPtr .full (leBytes64 1024#64) ∗
      ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 0) ∗
      ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
      bufWriterStdoutBuf 1024#64 bufPtr [] ∗
      stdoutStream (outBytes ++ bufBytes) ∗
      ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
      m.Block bufPtr Pure.STDOUT_BUF_CAP ∗ m.Heap physAvail slotsAvail ∗ Rest)
    rfl (by simp) (StdoutV4.decodeLE_w64_leBytes64 bufPtr) (by dsimp only [ptsToU64]; sep_perm) ?_
  apply StdoutV4.wp_pure_const
  apply StdoutV4.wp_pure_const
  refine StdoutV4.wp_call_step (spec := deallocSpec bufPtr)
    (argVals := [.int .w64 bufPtr, .int .w64 1024#64, .int .w64 1#64])
    (F := ptsTo bwPtr .full (leBytes64 1024#64) ∗
      ptsTo (bwPtr + 8#64) .full (leBytes64 bufPtr) ∗
      ptsToU64 (bwPtr + 16#64) .full (BitVec.ofNat 64 0) ∗
      ptsToU8 (bwPtr + 24#64) .full 0#8 ∗
      ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8) ∗
      stdoutStream (outBytes ++ bufBytes) ∗ Rest)
    rfl (hDealloc bufPtr)
    (Entails.trans (by
        refine StdoutV4.sepConj_pure_intro_l ⟨hbuf_ne, hbuf_al, hbuf_va, hbuf_bnd⟩ ?_
        dsimp only [bufWriterStdoutBuf, Pure.STDOUT_BUF_CAP]
        simp only [ptsTo_nil, emp_sepConj, BitVec.add_zero, List.length_nil]
        rw [show (1024#64 : BitVec 64).toNat - 0 = 1024 from rfl]
        sep_perm)
      (sepConj_mono_left _ (hDeallocPre bufPtr)))
    (fun rets1 => ?_)
  refine Entails.trans (sepConj_mono_left _ (hDeallocPost bufPtr rets1)) ?_
  apply StdoutV4.sepConj_pure_elim_l; intro hrets1; subst hrets1
  refine StdoutV4.wp_br_step rfl ?_
  apply StdoutV4.wpBlockTerm_unfold_blk rfl
  dsimp only [List.reverse_nil]
  refine StdoutV4.wp_ret_step (retVals := []) rfl ?_
  have hrec := bwFields_pad7_to_uninit32_v4 bwPtr 1024#64 bufPtr
  have h49 : bwPtr + 25#64 = stdoutGlobalAddr pl + 49#64 := by
    dsimp only [bwPtr]; rw [BitVec.add_assoc]; rfl
  rw [h49] at hrec
  refine Entails.trans (by dsimp only [bufWriterStdoutFields, ptsToU64, ptsToU8]; sep_perm :
    _ ⊢ (bufWriterStdoutFields bwPtr 1024#64 bufPtr 0 ∗ ptsTo (stdoutGlobalAddr pl + 49#64) .full (List.replicate 7 0#8)) ∗
      (Rest ∗ m.Heap physAvail slotsAvail ∗ stdoutStream (outBytes ++ bufBytes))) ?_
  refine Entails.trans (sepConj_mono_left _ hrec) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  exact bupd_mono (by
    refine Entails.trans (by sep_perm : _ ⊢ Rest ∗ _)
      (sepConj_mono_right _ (pure_sepConj_intro_left rfl Entails.rfl)))

end VerifiedLibraries.RustStd
