/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.V4.RustMainV4Env
import ProofLib.Pure.Bytes
import ProofLib.Sep.Focus
meta import Lean

/-!
# V4 `Shallow` Epilogue, Line-Too-Long Exit, & Pre-Scan Loops for `hashbrown_cli::main`

Proves the shared exit blocks (`b7`, `b6`, `b5`), the `line.len() > 4096` error exit
(`b52` → `b56` → `b5`), and both pre-scan loops (`b14..b17` inner byte scan and `b10..b17`
outer line scan) as certified `RegionLiftTerm` loops (`regionLiftTerm_loop`, `regionLiftTerm_seq`)
over `WorldState SepProp` (`stdinBufMem` + `wpOps_load_bufByte` / `wpOps_load_world`) against
`CaseStudies.Hashbrown.Generated.V4.CliRustMainV4.cliRustMain_l2`.
-/

set_option autoImplicit false

namespace CaseStudies.Hashbrown.Proofs.V4

open CaseStudies.Hashbrown

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Shallow CaseStudies.Hashbrown.Generated.V4.CliRustMainV4

local elab "wp_l2_enter" : tactic => wpL2EnterCore
local macro "wp_l2_steps" : tactic => `(tactic| (wp_l2_enter; wp_erased_steps))

public section

/-! ## 1. Shared Epilogue (`Blocks 7, 6, 5`) -/

/-- Block 7 (`ret [exitVal]`): reclaims alloca resources and exits with `(cliExitByte origStdin).zeroExtend 64`. -/
theorem rust_main_ret_wp_v4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
    {rs : RustStdIface onExit pl m}
    {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse dqPanic : Dfrac} {lseFlag : BitVec 8}
    {origStdin outInit errInit : List (BitVec 8)}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {exitVal : BitVec 64}
    (hBnd0 : (ab 0).toNat + 128 ≤ 2 ^ 64) (hBnd1 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hexit : exitVal = (cliExitByte origStdin).zeroExtend 64) :
    (RustMainExitRes pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit ∗
      ptsToUninit (ab 0) 8 ∗
      (|==> ptsToUninit (rmBase ab) 120) ∗
      (|==> ptsToUninit (ab 1) 8)) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        (rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit ab)
        tailPost (fun out _ => onExit out) 7 [.int .w64 exitVal] := by
  wp_l2_steps
  dsimp only [rustMainRetPost, RustMainExitRes, cliRustMain_l2, allocaRes, allocaResAux]
  refine Entails.trans (Q :=
    ((|==> ptsToUninit (rmBase ab) 120) ∗ (|==> ptsToUninit (ab 1) 8) ∗
      (|==> m.Heap (Pure.hashbrownNetBudget origStdin.length) 64)) ∗
    (ptsToUninit (ab 0) 8 ∗ StdinInstanceReady pl m ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m (cliFinalSc origStdin) (outInit ++ cliFinalOut origStdin) ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [] ∗ stderrStream (errInit ++ cliFinalErr origStdin))) (by sep_perm) ?_
  have hB3 := bupd_sepConj_both (Entails.refl (|==> ptsToUninit (rmBase ab) 120))
    (bupd_sepConj_both (Entails.refl (|==> ptsToUninit (ab 1) 8))
      (Entails.refl (|==> m.Heap (Pure.hashbrownNetBudget origStdin.length) 64)))
  refine Entails.trans (sepConj_mono_left _ hB3) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  refine Entails.trans (Q := (ptsToUninit (ab 0) 8 ∗ ptsToUninit (rmBase ab) 120) ∗
    (ptsToUninit (ab 1) 8 ∗ StdinInstanceReady pl m ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m (cliFinalSc origStdin) (outInit ++ cliFinalOut origStdin) ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [] ∗ stderrStream (errInit ++ cliFinalErr origStdin) ∗
      m.Heap (Pure.hashbrownNetBudget origStdin.length) 64)) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left _ (ptsToUninit_merge_8_120 (ab 0))) ?_
  have hBnd1' : (ab (0 + 1)).toNat + 8 ≤ 2 ^ 64 := hBnd1
  refine Entails.trans (Q := (ptsToUninit (ab 0) 128 ∗ ptsToUninit (ab (0 + 1)) 8 ∗ emp) ∗
    (StdinInstanceReady pl m ∗ StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m (cliFinalSc origStdin) (outInit ++ cliFinalOut origStdin) ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [] ∗ stderrStream (errInit ++ cliFinalErr origStdin) ∗
      m.Heap (Pure.hashbrownNetBudget origStdin.length) 64)) (by sep_perm) ?_
  refine sepConj_mono
    (pure_sepConj_intro_left hBnd0 (sepConj_mono_right _ (pure_sepConj_intro_left hBnd1' (Entails.refl _))))
    (retPost_intro fun rb' hRet => by
      have hx0 : rb'.x0 = (cliExitByte origStdin).zeroExtend 64 := by
        change [Val.int .w64 rb'.x0] = [Val.int .w64 exitVal] at hRet
        rw [← hexit]; injection (List.cons.inj hRet).1
      exact pure_sepConj_intro_left hx0 (Entails.refl _))

/-- Block 6 (`dealloc(vec)` → Block 7): deallocates non-empty `Vec<u8>` buffer and exits cleanly. -/
theorem rust_main_dealloc_wp_v4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
    {rs : RustStdIface onExit pl m}
    {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse dqPanic : Dfrac} {lseFlag : BitVec 8}
    {origStdin outInit errInit : List (BitVec 8)}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    {finalCap : Nat} {finalPtr exitCode : BitVec 64}
    (hrs : ctx ⊢ rs.Ctx)
    (hBnd0 : (ab 0).toNat + 128 ≤ 2 ^ 64) (hBnd1 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hexit : (exitCode.truncate 32).zeroExtend 64 = (cliExitByte origStdin).zeroExtend 64)
    (hptr_ne : finalPtr ≠ 0#64)
    (hle_cap : origStdin.length ≤ finalCap)
    (hcap_max : finalCap ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (ptsToUninit (ab 0) 8 ∗
      ptsToU64 (rmBase ab) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (rmBase ab + 8#64) .full finalPtr ∗
      ptsToU64 (rmBase ab + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      (|==> ptsToUninit (rmBase ab + 24#64) 96) ∗
      (|==> ptsToUninit (ab 1) 8) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      m.Block finalPtr finalCap ∗
      RustMainExitRes pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        (rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit ab)
        tailPost (fun out _ => onExit out) 6 [.int .w64 (BitVec.ofNat 64 finalCap), .int .w64 exitCode] := by
  wp_l2_steps
  rw [ab0_add_16]
  wp_erased_steps
  have hcap_le64 : finalCap ≤ 2 ^ 64 := by dsimp only [Mallocng.Pure.MAX_MALLOC_REQ] at hcap_max; omega
  let netB := Pure.hashbrownNetBudget origStdin.length
  have hdealloc := rs.rust_dealloc_block_ok_in_ctx hrs finalPtr finalCap netB 64
  refine wpOps_call_abi0 (cc := aapcs64CallConv 3 0 0 0 false) (ctx := ctx) (sym := 3) (ccId := 4)
    (stackNeed := rs.deallocStackNeed) (sig := CallSig.c 3 0 rs.deallocStackNeed .sysv)
    (hRetLocs := rfl)
    (hSig := callConvToCallSig?_aapcs64C 3 0 rs.deallocStackNeed .sysv)
    (hOk := hdealloc) (hStack := Nat.le_refl _)
    (preP := ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      m.Block finalPtr finalCap ∗ (|==> m.Heap netB 64))
    (Q := m.Heap (netB + Mallocng.Pure.freePhysRefund finalCap) 64)
    (F := ptsToU64 (rmBase ab + 8#64) .full finalPtr ∗
      ptsToUninit (ab 0) 8 ∗ ptsToU64 (rmBase ab) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (rmBase ab + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      (|==> ptsToUninit (rmBase ab + 24#64) 96) ∗ (|==> ptsToUninit (ab 1) 8) ∗
      StdinInstanceReady pl m ∗ StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m (cliFinalSc origStdin) (outInit ++ cliFinalOut origStdin) ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [] ∗ stderrStream (errInit ++ cliFinalErr origStdin))
    ?_ ?_ ?_ (fun _ _ => Entails.refl _) ?_
  · intro _ h
    simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase, BitVec.add_zero] using h
  · dsimp only [RustMainExitRes, netB]; unfold ptsToU64; sep_perm
  · intro rb hArgs
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at hArgs
    have hx0 : rb.x0 = finalPtr := (readArgs_c3 (Or.inl hArgs)).1
    dsimp only [freeBlockBudgetSpec]
    have hreclaim := m.reclaim_vec_prefix (ptr := finalPtr) (bs := origStdin) (req := finalCap)
      hle_cap hcap_le64
    refine Entails.trans (Q := (ptsTo finalPtr .full origStdin ∗
        ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
        m.Block finalPtr finalCap) ∗ (|==> m.Heap netB 64)) (by sep_perm) ?_
    exact Entails.trans (bupd_sepConj_both hreclaim (Entails.refl _))
      (bupd_mono (pure_sepConj_intro_left ⟨hx0, hptr_ne⟩ (by sep_perm)))
  wp_erased_steps
  refine Entails.trans ?_ (rust_main_ret_wp_v4 (ctx := ctx) (ta := ta) (rs := rs)
    (cfg := cfg) (ab := ab) (tailPost := tailPost) hBnd0 hBnd1 hexit)
  have hheap' : m.Heap (netB + Mallocng.Pure.freePhysRefund finalCap) 64 ⊢
      |==> m.Heap (Pure.hashbrownNetBudget origStdin.length) 64 :=
    Entails.trans (m.Heap_mono (Nat.le_add_right netB _) (Nat.le_refl 64)) (bupd_intro _)
  have hvec120 :
      (ptsToU64 (rmBase ab) .full (BitVec.ofNat 64 finalCap) ∗
        ptsToU64 (rmBase ab + 8#64) .full finalPtr ∗
        ptsToU64 (rmBase ab + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
        (|==> ptsToUninit (rmBase ab + 24#64) 96)) ⊢
      |==> ptsToUninit (rmBase ab) 120 := by
    refine Entails.trans (Q := (ptsToU64 (rmBase ab) .full (BitVec.ofNat 64 finalCap) ∗
        ptsToU64 (rmBase ab + 8#64) .full finalPtr ∗
        ptsToU64 (rmBase ab + 16#64) .full (BitVec.ofNat 64 origStdin.length)) ∗
      (|==> ptsToUninit (rmBase ab + 24#64) 96)) (by sep_perm) ?_
    refine Entails.trans (bupd_frame_l _ _) ?_
    refine Entails.trans (bupd_mono (Entails.trans (by sep_perm)
      (vec_and_rest_to_uninit120 (rmBase ab) (BitVec.ofNat 64 finalCap) finalPtr
        (BitVec.ofNat 64 origStdin.length)))) ?_
    rw [bupd_trans]; exact Entails.refl _
  dsimp only [RustMainExitRes]
  refine Entails.trans (Q := m.Heap (netB + Mallocng.Pure.freePhysRefund finalCap) 64 ∗
    (ptsToU64 (rmBase ab) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (rmBase ab + 8#64) .full finalPtr ∗
      ptsToU64 (rmBase ab + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      (|==> ptsToUninit (rmBase ab + 24#64) 96)) ∗
    (ptsToUninit (ab 0) 8 ∗ (|==> ptsToUninit (ab 1) 8) ∗
      StdinInstanceReady pl m ∗ StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m (cliFinalSc origStdin) (outInit ++ cliFinalOut origStdin) ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [] ∗ stderrStream (errInit ++ cliFinalErr origStdin))) (by sep_perm) ?_
  exact Entails.trans (sepConj_mono hheap' (sepConj_mono_left _ hvec120)) (by sep_perm)

/-- Block 5 (`epilogue`): branches on `finalCap = 0` vs `finalCap ≠ 0` and exits cleanly. -/
theorem rust_main_epilogue_wp_v4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
    {rs : RustStdIface onExit pl m}
    {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse dqPanic : Dfrac} {lseFlag : BitVec 8}
    {origStdin outInit errInit : List (BitVec 8)}
    {oldPtr finalPtr exitCode : BitVec 64} {phys1 slots1 finalCap physFinal slotsFinal : Nat}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (hrs : ctx ⊢ rs.Ctx)
    (hBnd0 : (ab 0).toNat + 128 ≤ 2 ^ 64) (hBnd1 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hexit : (exitCode.truncate 32).zeroExtend 64 = (cliExitByte origStdin).zeroExtend 64)
    (hvec : HashbrownStdinVecResultProps oldPtr finalPtr origStdin
      phys1 slots1 finalCap physFinal slotsFinal) :
    (ptsToUninit (ab 0) 8 ∗
      ptsToU64 (rmBase ab) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (rmBase ab + 8#64) .full finalPtr ∗
      ptsToU64 (rmBase ab + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      (|==> ptsToUninit (rmBase ab + 24#64) 96) ∗
      (|==> ptsToUninit (ab 1) 8) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      RustMainExitRes pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        (rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit ab)
        tailPost (fun out _ => onExit out) 5 [.int .w64 exitCode] := by
  have ⟨hle_cap, hcap_max, _, hcap_zero, hcap_nz, _, _, _, _⟩ := hvec
  wp_l2_steps
  wp_erased_split hbr
  · have hcap0 : finalCap = 0 := by
      have hlt64 : finalCap < 2 ^ 64 := by dsimp only [Mallocng.Pure.MAX_MALLOC_REQ] at hcap_max; omega
      have heq : BitVec.ofNat 64 finalCap = 0#64 := beq_iff_eq.mp hbr
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64] at ht; exact ht
    have ⟨horig_nil, _, _, _⟩ := hcap_zero hcap0
    subst hcap0; subst horig_nil
    simp only [↓reduceIte, List.length_nil, Nat.sub_self, ptsTo_nil, ptsToUninit_zero]
    refine Entails.trans ?_ (rust_main_ret_wp_v4 (ctx := ctx) (ta := ta) (rs := rs)
      (cfg := cfg) (ab := ab) (tailPost := tailPost) hBnd0 hBnd1 hexit)
    have hvec120 :
        (ptsToU64 (rmBase ab) .full 0#64 ∗ ptsToU64 (rmBase ab + 8#64) .full finalPtr ∗
          ptsToU64 (rmBase ab + 16#64) .full 0#64 ∗ (|==> ptsToUninit (rmBase ab + 24#64) 96)) ⊢
        |==> ptsToUninit (rmBase ab) 120 := by
      refine Entails.trans (Q := (ptsToU64 (rmBase ab) .full 0#64 ∗
          ptsToU64 (rmBase ab + 8#64) .full finalPtr ∗
          ptsToU64 (rmBase ab + 16#64) .full 0#64) ∗
        (|==> ptsToUninit (rmBase ab + 24#64) 96)) (by sep_perm) ?_
      refine Entails.trans (bupd_frame_l _ _) ?_
      refine Entails.trans (bupd_mono (Entails.trans (by sep_perm)
        (vec_and_rest_to_uninit120 (rmBase ab) 0#64 finalPtr 0#64))) ?_
      rw [bupd_trans]; exact Entails.refl _
    refine Entails.trans (Q := (ptsToU64 (rmBase ab) .full 0#64 ∗
        ptsToU64 (rmBase ab + 8#64) .full finalPtr ∗ ptsToU64 (rmBase ab + 16#64) .full 0#64 ∗
        (|==> ptsToUninit (rmBase ab + 24#64) 96)) ∗
      (RustMainExitRes pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag [] outInit errInit ∗
        ptsToUninit (ab 0) 8 ∗ (|==> ptsToUninit (ab 1) 8))) (by sep_perm) ?_
    exact Entails.trans (sepConj_mono_left _ hvec120) (by sep_perm)
  · have hcap0 : finalCap ≠ 0 := fun hz => by subst hz; simp at hbr
    have ⟨_, hptr_ne, _, _⟩ := hcap_nz hcap0
    simp only [hcap0, ↓reduceIte]
    exact Entails.trans (by sep_perm)
      (rust_main_dealloc_wp_v4 hrs hBnd0 hBnd1 hexit hptr_ne hle_cap hcap_max)

/-! ## 2. Line-Too-Long Exit (`Block 52` → `Block 56` → `Block 5`) -/

/-- Block 52 → Block 56 → Block 5: handles `(splitLines origStdin).any (·.length > MaxLineLen) = true`. -/
theorem rust_main_line_too_long_wp_v4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {ta : HashbrownTableAlloc onExit pl m}
    {rs : RustStdIface onExit pl m}
    {tp tid : BitVec 64} {dqCap dqTp dqTid dqLse dqPanic : Dfrac} {lseFlag : BitVec 8}
    {origStdin outInit errInit : List (BitVec 8)} {physInit slotsInit : Nat}
    {oldPtr finalPtr : BitVec 64} {phys1 slots1 finalCap physFinal slotsFinal : Nat}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {tailPost : List Val → SepProp}
    (hpl : RustMainPlacement pl) (hpl_err : StderrPlacement pl)
    (hro_long : ctx ⊢ RODataAtomLoaded lineTooLongMsgAtom pl)
    (hctx_err : ctx ⊢ StderrCodeCtx pl) (hrs : ctx ⊢ rs.Ctx)
    (hstdout_invs : StdoutCliInvs pl tp tid)
    (hab_invs : RustMainAllocaInvsV4 ab)
    (hBnd0 : (ab 0).toNat + 128 ≤ 2 ^ 64) (hBnd1 : (ab 1).toNat + 8 ≤ 2 ^ 64)
    (hphys_init : hashbrownMainPhysNeed origStdin.length ≤ physInit)
    (hslots_init : hashbrownMainSlotsNeed ≤ slotsInit)
    (hphys1 : phys1 = physInit - Mallocng.Pure.mallocPhysCost RustStd.Pure.STDIN_BUF_CAP)
    (hslots1 : slots1 = slotsInit - Mallocng.Pure.mallocSlotsCost RustStd.Pure.STDIN_BUF_CAP)
    (hvec : HashbrownStdinVecResultProps oldPtr finalPtr origStdin
      phys1 slots1 finalCap physFinal slotsFinal)
    (hany : ((splitLines origStdin).any (fun l => decide (l.length > MaxLineLen))) = true) :
    (ptsToUninit (ab 0) 8 ∗
      ptsToU64 (rmBase ab) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (rmBase ab + 8#64) .full finalPtr ∗
      ptsToU64 (rmBase ab + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      (|==> ptsToUninit (rmBase ab + 24#64) 96) ∗
      (|==> ptsToUninit (ab 1) 8) ∗
      ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      StdinInstanceReady pl m ∗
      StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m true outInit ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [] ∗
      stderrStream errInit ∗
      ta.InitHeap 2 physFinal slotsFinal) ⊢
      wpBlockTerm arm64V4Arch .erased
        (rustMainEnvCtx onExit pl ctx (rustMainCalleeStack m ta rs)) cfg cliRustMain_l2 ab
        (rustMainRetPost pl m tp tid dqCap dqTp dqTid dqLse dqPanic lseFlag origStdin outInit errInit ab)
        tailPost (fun out _ => onExit out) 52 [.int .w64 (ab 0 + 128#64)] := by
  wp_l2_steps
  rw [rustMainEnvCtx_symAddr_5 _ _ _ _ hpl, rustMainEnvCtx_symAddr_22, ab0_add_32]
  refine wpOps_store_bupd_erased (A := arm64V4Arch) (a := rmBase ab + 24#64)
    (F := ptsToUninit (rmBase ab + 32#64) 88 ∗ ptsToUninit (ab 0) 8 ∗
      ptsToU64 (rmBase ab) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (rmBase ab + 8#64) .full finalPtr ∗
      ptsToU64 (rmBase ab + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      (|==> ptsToUninit (ab 1) 8) ∗ ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      StdinInstanceReady pl m ∗ StdoutCliEnv pl tp tid dqCap dqTp dqTid dqLse lseFlag ∗
      StdoutCliOwn pl m true outInit ∗ BssDataAtomInit stderrInstanceDataAtom pl ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [] ∗ stderrStream errInit ∗ ta.InitHeap 2 physFinal slotsFinal)
    (hAddr := rfl)
    (hBupd := by
      refine Entails.trans (Q := (|==> ptsToUninit (rmBase ab + 24#64) 96) ∗ _) (by sep_perm) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      rw [split96_alloca0_head8 (rmBase ab)]
      change _ ⊢ ptsToUninit (rmBase ab + 24#64) 8 ∗ _
      sep_perm) ?_
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.encodeLE]
  change (ptsToU64 (rmBase ab + 24#64) .full (pl.atomAddr stderrInstanceDataAtom.id) ∗ _) ⊢ _
  have herr_ok := stderr_write_all_ro_ok (onExit := onExit) lineTooLongMsgAtom
    (rmBase ab + 24#64) tp tid .full dqTp dqTid dqLse lseFlag errInit hpl_err hctx_err hro_long
  refine wpOps_call_abi1 (cc := aapcs64CallConv 3 1 0 0 false) (ctx := ctx) (sym := 12) (ccId := 8)
    (stackNeed := 256) (sig := CallSig.c 3 1 256 .sysv)
    (hRetLocs := rfl)
    (hSig := callConvToCallSig?_aapcs64C 3 1 256 .sysv)
    (hOk := herr_ok) (hStack := Nat.le_refl _)
    (preP := ptsToU64 (rmBase ab + 24#64) .full (pl.atomAddr stderrInstanceDataAtom.id) ∗
      tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream errInit)
    (Q := fun r0 => ⌜r0 = 0#64⌝ ∗
      ptsToU64 (rmBase ab + 24#64) .full (pl.atomAddr stderrInstanceDataAtom.id) ∗
      tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      BssDataAtomInit stderrInstanceDataAtom pl ∗ stderrStream (errInit ++ lineTooLongMsgAtom.bytes))
    (F := ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
      ptsToUninit (rmBase ab + 32#64) 88 ∗ ptsToUninit (ab 0) 8 ∗
      ptsToU64 (rmBase ab) .full (BitVec.ofNat 64 finalCap) ∗
      ptsToU64 (rmBase ab + 8#64) .full finalPtr ∗
      ptsToU64 (rmBase ab + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
      (|==> ptsToUninit (ab 1) 8) ∗ ptsTo finalPtr .full origStdin ∗
      ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
      (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
      StdinInstanceReady pl m ∗ StdoutCliOwn pl m true outInit ∗
      ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
      stdinStream [] ∗ ta.InitHeap 2 physFinal slotsFinal)
    ?_ ?_ ?_ (fun _ _ => Entails.refl _) ?_
  · intro _ h
    simpa [rustMainEnvCtx, rustMainCalleeStack, LinkPlacement.resolveTarget,
      LinkPlacement.targetBase, BitVec.add_zero, stderrWriteAllSym] using h
  · dsimp only [StdoutCliEnv]; unfold ptsToU64; sep_perm
  · intro rb hArgs
    dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some] at hArgs
    rcases readArgs_c3 (Or.inr (Or.inl hArgs)) with ⟨hx0, hx1, hx2⟩
    dsimp only [stderrWriteAllRoSpec]
    exact Entails.trans (pure_sepConj_intro_left
      ⟨hx0, hx1, by rw [hx2]; decide, hab_invs.map_al8, hstdout_invs⟩ (Entails.refl _)) (bupd_intro _)
  intro r0
  refine Entails.trans (Q := ⌜r0 = 0#64⌝ ∗ _) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hr0 => ?_
  subst hr0
  wp_erased_steps
  wp_erased_split hbr
  · wp_l2_steps
    have ⟨_, _, _, _, _, hpf_lo, _, hsf_lo, _⟩ := hvec
    have hpa_ge : Pure.hashbrownNetBudget origStdin.length ≤ physFinal :=
      ((phys_need_all hphys_init).2.2 hphys1 hpf_lo).2
    have hsa_ge : 64 ≤ slotsFinal :=
      ((slots_need_all hslots_init).2.2 hslots1 hsf_lo).2
    have hout_eq : cliFinalOut origStdin = [] := by simp [cliFinalOut, hany]
    have hsc_eq : cliFinalSc origStdin = true := by simp [cliFinalSc, hout_eq]
    have herr_eq : cliFinalErr origStdin = lineTooLongMsgAtom.bytes := by
      simp only [cliFinalErr, hany, ↓reduceIte]; decide
    have hexit_eq : cliExitByte origStdin = 1#8 := by simp [cliExitByte, hany]
    refine Entails.trans ?_ (rust_main_epilogue_wp_v4 hrs hBnd0 hBnd1 (by rw [hexit_eq]; rfl) hvec)
    have h96 :
        (ptsToU64 (rmBase ab + 24#64) .full (pl.atomAddr stderrInstanceDataAtom.id) ∗
          ptsToUninit (rmBase ab + 32#64) 88) ⊢ |==> ptsToUninit (rmBase ab + 24#64) 96 := by
      rw [split96_alloca0_head8 (rmBase ab)]
      exact Entails.trans (sepConj_mono_left _ (rm_ptsToU64_to_uninit _ _)) (bupd_frame_r _ _)
    have hheap : ta.InitHeap 2 physFinal slotsFinal ⊢
        |==> m.Heap (Pure.hashbrownNetBudget origStdin.length) 64 :=
      Entails.trans (initHeap_to_heap m ta (k := 2) hpa_ge hsa_ge) (bupd_intro _)
    dsimp only [RustMainExitRes, StdoutCliEnv]
    rw [hout_eq, hsc_eq, herr_eq, List.append_nil]
    refine Entails.trans (Q :=
      (ptsToU64 (rmBase ab + 24#64) .full (pl.atomAddr stderrInstanceDataAtom.id) ∗
        ptsToUninit (rmBase ab + 32#64) 88) ∗ ta.InitHeap 2 physFinal slotsFinal ∗
      (ptsToUninit (ab 0) 8 ∗ ptsToU64 (rmBase ab) .full (BitVec.ofNat 64 finalCap) ∗
        ptsToU64 (rmBase ab + 8#64) .full finalPtr ∗
        ptsToU64 (rmBase ab + 16#64) .full (BitVec.ofNat 64 origStdin.length) ∗
        (|==> ptsToUninit (ab 1) 8) ∗ ptsTo finalPtr .full origStdin ∗
        ptsToUninit (finalPtr + BitVec.ofNat 64 origStdin.length) (finalCap - origStdin.length) ∗
        (if finalCap = 0 then emp else m.Block finalPtr finalCap) ∗
        StdinInstanceReady pl m ∗ ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
        tpidrOwn dqTp tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdoutCliOwn pl m true outInit ∗ BssDataAtomInit stderrInstanceDataAtom pl ∗
        ptsToU64 (pl.symAddr stdinGlobalPanicCountSym) dqPanic 0#64 ∗
        stdinStream [] ∗ stderrStream (errInit ++ lineTooLongMsgAtom.bytes))) (by sep_perm) ?_
    exact Entails.trans (sepConj_mono h96 (sepConj_mono_left _ hheap)) (by sep_perm)
  · simp at hbr

/-! ## 3. Shallow `RegionLiftTerm` Pre-Scan Loops (`Blocks 14..17`, `Blocks 10..17`) -/

/-- Pure helper: byte at `idx` in `(origStdin.take bodyLen).drop pos` equals `origStdin[pos + idx]`. -/
theorem take_drop_getElem_eq {origStdin : List (BitVec 8)} {bodyLen pos idx : Nat}
    (hbody : bodyLen ≤ origStdin.length) (hidx : idx < ((origStdin.take bodyLen).drop pos).length) :
    ((origStdin.take bodyLen).drop pos)[idx]'hidx =
      origStdin[pos + idx]'(by simp only [List.length_drop, List.length_take] at hidx; omega) := by
  simp [List.getElem_drop, List.getElem_take]

/-- Pure helper: length of `(origStdin.take bodyLen).drop pos` is `bodyLen - pos`. -/
theorem take_drop_length_eq {origStdin : List (BitVec 8)} {bodyLen pos : Nat}
    (hbody : bodyLen ≤ origStdin.length) :
    ((origStdin.take bodyLen).drop pos).length = bodyLen - pos := by
  simp [List.length_drop, List.length_take, Nat.min_eq_left hbody]

/-- Pure helper: `((origStdin.take bodyLen).drop pos).drop (k + 1) = (origStdin.take bodyLen).drop (pos + k + 1)`. -/
theorem take_drop_drop_eq {origStdin : List (BitVec 8)} {bodyLen pos k : Nat} :
    ((origStdin.take bodyLen).drop pos).drop (k + 1) =
      (origStdin.take bodyLen).drop (pos + k + 1) := by
  rw [List.drop_drop, Nat.add_assoc]

/-- Inner byte scan (`Blocks 14..17` → `Block 11`) lifted via `RegionLiftTerm` + `regionLiftTerm_loop`
    over `WorldState SepProp` (`w.mem = stdinBufMem origPtr origStdin`, `wpOps_load_bufByte`). -/
theorem rust_main_prescan_byte_region {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (w0 : WorldState SepProp) (origPtr : BitVec 64) (origStdin : List (BitVec 8))
    (bodyLen pos : Nat)
    (hMem : w0.mem = stdinBufMem origPtr origStdin)
    (hBnd : origPtr.toNat + origStdin.length ≤ 2 ^ 64)
    (hBody : bodyLen ≤ origStdin.length)
    (hLt64 : origStdin.length < 2 ^ 64) :
    let rem := (origStdin.take bodyLen).drop pos
    RegionLiftTerm arm64V4Arch .erased envCtx cfg cliRustMain_l2 ab post tailPost
      (fun out _ => onExit out) sepPropState
      { entry := 14, bodyBlocks := [14, 15, 16, 17], exits := [11] }
      (fun args w =>
        w = w0 ∧ ∃ idx : Nat, ∃ hidx : idx < rem.length,
          args = blk14ArgsV4 ab (BitVec.ofNat 64 rem.length) origPtr
            (origPtr + BitVec.ofNat 64 pos) (BitVec.ofNat 64 bodyLen) (BitVec.ofNat 64 idx) ∧
          ∀ j (hj : j < idx), rem[j]'(Nat.lt_trans hj hidx) ≠ 0x0a#8)
      (fun exitBlk exitArgs w' =>
        exitBlk = 11 ∧ w' = w0 ∧
        ((∃ k : Nat, k < rem.length ∧
            Pure.splitOnByte 0x0a#8 rem =
              rem.take k :: Pure.splitOnByte 0x0a#8 (rem.drop (k + 1)) ∧
            exitArgs = blk11ArgsV4 ab (BitVec.ofNat 64 (rem.drop (k + 1)).length)
              origPtr (origPtr + BitVec.ofNat 64 (pos + k + 1)) 0#64
              (BitVec.ofNat 64 bodyLen) (BitVec.ofNat 64 k)) ∨
          (Pure.splitOnByte 0x0a#8 rem = [rem] ∧
            ∃ nextLen nextPtr,
              exitArgs = blk11ArgsV4 ab nextLen origPtr nextPtr 1#64
                (BitVec.ofNat 64 bodyLen) (BitVec.ofNat 64 rem.length)))) := by
  intro rem
  have hRemLen : rem.length = bodyLen - pos := take_drop_length_eq hBody
  have hRemLt64 : rem.length < 2 ^ 64 := by omega
  refine regionLiftTerm_loop _
    (fun args _ => rem.length - (args.getD 5 (.int .w64 0#64)).as64.toNat) _ fun meas => ?_
  intro args w F ⟨⟨hW, idx, hidx, hArgs, hno⟩, hMeas⟩ hExit
  subst w; subst hArgs
  dsimp only [blk14ArgsV4, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.as64] at hMeas
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)] at hMeas
  have hOff : pos + idx < origStdin.length := by omega
  have hByteEq : origStdin[pos + idx]'hOff = rem[idx]'hidx :=
    (take_drop_getElem_eq hBody hidx).symm
  dsimp only [blk14ArgsV4]
  wp_l2_steps
  rcases w0 with ⟨mem0, u0⟩
  dsimp only at hMem; subst hMem
  refine wpOps_load_bufByte (base := origPtr) (bs := origStdin) (u := u0) (off := pos + idx)
    hBnd hOff (by
      dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]) ?_
  rw [hByteEq]
  wp_erased_steps
  wp_erased_split hbr
  · -- Found `0x0a` at `idx` → Block 17 → exit Block 11
    have hnl : rem[idx]'hidx = 0x0a#8 := by
      have h32 : (rem[idx]'hidx).zeroExtend 32 = 10#32 := by
        have := beq_iff_eq.mp hbr
        bv_omega
      exact (zext32_eq_0a_iff _).mp h32
    wp_l2_steps
    have hsplit := splitOnByte_of_first_sep hidx hnl hno
    have hrem_len :
        ~~~(BitVec.ofNat 64 idx) + BitVec.ofNat 64 rem.length =
          BitVec.ofNat 64 (rem.drop (idx + 1)).length := by
      have hdl : (rem.drop (idx + 1)).length = rem.length - (idx + 1) := List.length_drop
      rw [hdl]; exact not_add_ofNat_eq_sub hidx hRemLt64
    have hptr1 : origPtr + BitVec.ofNat 64 pos + BitVec.ofNat 64 idx + 1#64 =
        origPtr + BitVec.ofNat 64 (pos + idx + 1) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      rfl
    have hz0 : BitVec.zeroExtend W.w64.bits (0#32 ||| 0#32) = 0#64 := rfl
    rw [hrem_len, hptr1, hz0]
    exact hExit 11 _ ⟨stdinBufMem origPtr origStdin, u0⟩ (by simp)
      (Or.inr ⟨by simp, rfl, rfl, Or.inl ⟨idx, hidx, hsplit, rfl⟩⟩)
  · -- Not `0x0a` at `idx` → Block 15
    have hne : rem[idx]'hidx ≠ 0x0a#8 := fun heq => by
      rw [heq] at hbr; simp at hbr
    have hno' : ∀ j (hj : j < idx + 1), rem[j]'(by omega) ≠ 0x0a#8 := fun j hj =>
      if hje : j = idx then hje ▸ hne else hno j (by omega)
    have hidx1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
      rw [← BitVec.ofNat_add]
    wp_l2_steps
    wp_erased_split hne_end
    · -- `idx + 1 ≠ rem.length` → back-edge to Block 14
      have hlt_next : idx + 1 < rem.length :=
        Classical.byContradiction fun hge => by
          have heq : idx + 1 = rem.length := by omega
          rw [hidx1, heq] at hne_end; simp at hne_end
      rw [hidx1]
      refine hExit 14 _ ⟨stdinBufMem origPtr origStdin, u0⟩ (by simp)
        (Or.inl ⟨rfl, ⟨rfl, idx + 1, hlt_next, rfl, hno'⟩, ?_⟩)
      dsimp only [blk14ArgsV4, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, Val.as64]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]; omega
    · -- `idx + 1 = rem.length` → Block 16 → exit Block 11 (`done = 1`)
      have heq_len : idx + 1 = rem.length := by
        rw [hidx1] at hne_end
        have heq : BitVec.ofNat 64 rem.length = BitVec.ofNat 64 (idx + 1) := bne_eq_false_iff_eq.mp hne_end
        have ht := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt64,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; omega
      have hsplit : Pure.splitOnByte 0x0a#8 rem = [rem] :=
        splitOnByte_of_no_sep fun j hj => hno' j (by omega)
      wp_l2_steps
      have h1_eq : BitVec.zeroExtend W.w64.bits 1#32 = 1#64 := rfl
      rw [h1_eq, BitVec.zero_or]
      exact hExit 11 _ ⟨stdinBufMem origPtr origStdin, u0⟩ (by simp)
        (Or.inr ⟨by simp, rfl, rfl, Or.inr ⟨hsplit, _, _, rfl⟩⟩)

/-- Outer pre-scan loop (`Blocks 10..17` → `Block 19` on pass, `Block 52` on fail) lifted via
    `RegionLiftTerm` + `regionLiftTerm_loop` + `regionLiftTerm_seq` over `WorldState SepProp`. -/
theorem rust_main_prescan_loop_region {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    (w0 : WorldState SepProp) (origPtr : BitVec 64) (origStdin : List (BitVec 8))
    (bodyLen : Nat)
    (hMem : w0.mem = stdinBufMem origPtr origStdin)
    (hBnd : origPtr.toNat + origStdin.length ≤ 2 ^ 64)
    (hBody : bodyLen ≤ origStdin.length)
    (hLt64 : origStdin.length < 2 ^ 64) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg cliRustMain_l2 ab post tailPost
      (fun out _ => onExit out) sepPropState
      { entry := 12, bodyBlocks := [10, 11, 12, 13, 14, 15, 16, 17], exits := [19, 52] }
      (fun args w =>
        w = w0 ∧ ∃ pos : Nat, pos ≤ bodyLen ∧
          args = blk12ArgsV4 ab (BitVec.ofNat 64 (bodyLen - pos)) origPtr
            (origPtr + BitVec.ofNat 64 pos) 0#64 (BitVec.ofNat 64 bodyLen) ∧
          ((Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)).any (fun l => decide (l.length > 4096))) =
            ((Pure.splitOnByte 0x0a#8 ((origStdin.take bodyLen).drop pos)).any
              (fun l => decide (l.length > 4096))))
      (fun exitBlk exitArgs w' =>
        w' = w0 ∧
        ((exitBlk = 19 ∧
            exitArgs = [.int .w64 (ab 0 + 128#64), .int .w64 origPtr, .int .w64 (BitVec.ofNat 64 bodyLen)] ∧
            ((Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)).any (fun l => decide (l.length > 4096))) = false) ∨
          (exitBlk = 52 ∧
            exitArgs = [.int .w64 (ab 0 + 128#64)] ∧
            ((Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)).any (fun l => decide (l.length > 4096))) = true))) := by
  refine regionLiftTerm_loop _
    (fun args _ => (args.getD 1 (.int .w64 0#64)).as64.toNat) _ fun meas => ?_
  intro args w F ⟨⟨hW, pos, hpos_le, hArgs, hany_eq⟩, hMeas⟩ hExit
  subst w; subst hArgs
  dsimp only [blk12ArgsV4, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.as64] at hMeas
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bodyLen - pos < 2 ^ 64)] at hMeas
  dsimp only [blk12ArgsV4]
  -- Block 12 (`done = 0` → Block 13)
  wp_l2_steps
  wp_erased_split hdone
  · simp at hdone
  · -- Block 13 (`remLen == 0`?)
    wp_l2_steps
    wp_erased_split hempty
    · -- `bodyLen - pos = 0`: Block 10 → Block 11 → Block 12 (`done = 1`) → exit Block 19
      have hlen0 : bodyLen - pos = 0 := by
        have heq : BitVec.ofNat 64 (bodyLen - pos) = 0#64 := beq_iff_eq.mp hempty
        have ht := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; exact ht
      have hdrop_nil : (origStdin.take bodyLen).drop pos = [] :=
        List.eq_nil_of_length_eq_zero (by rw [take_drop_length_eq hBody]; exact hlen0)
      have hany_f : ((Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)).any
          (fun l => decide (l.length > 4096))) = false := by
        rw [hany_eq, hdrop_nil]; decide
      wp_l2_steps
      wp_l2_steps
      wp_l2_steps
      exact hExit 19 _ w0 (by simp) (Or.inr ⟨by simp, rfl, Or.inl ⟨rfl, rfl, hany_f⟩⟩)
    · -- `bodyLen - pos > 0`: run inner byte scanner `rust_main_prescan_byte_region` (Block 14 → Block 11)
      have hpos_lt : pos < bodyLen :=
        Classical.byContradiction fun hge => by
          have hz : bodyLen - pos = 0 := by omega
          rw [hz] at hempty; simp at hempty
      let rem := (origStdin.take bodyLen).drop pos
      have hRemLen : rem.length = bodyLen - pos := take_drop_length_eq hBody
      have hByteLift := rust_main_prescan_byte_region (onExit := onExit) (envCtx := envCtx)
        (cfg := cfg) (ab := ab) (post := post) (tailPost := tailPost)
        w0 origPtr origStdin bodyLen pos hMem hBnd hBody hLt64
      dsimp only at hByteLift
      have hStep14 := regionLiftTerm_seq
        (rv₁ := { entry := 14, bodyBlocks := [14, 15, 16, 17], exits := [11] })
        (rvOut := { entry := 14, bodyBlocks := [11, 12, 14, 15, 16, 17], exits := [12, 19, 52] })
        (exitPost := fun b args' w' =>
          (b = 12 ∧ (w' = w0 ∧ ∃ pos' : Nat, pos' ≤ bodyLen ∧
              args' = blk12ArgsV4 ab (BitVec.ofNat 64 (bodyLen - pos')) origPtr
                (origPtr + BitVec.ofNat 64 pos') 0#64 (BitVec.ofNat 64 bodyLen) ∧
              ((Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)).any (fun l => decide (l.length > 4096))) =
                ((Pure.splitOnByte 0x0a#8 ((origStdin.take bodyLen).drop pos')).any
                  (fun l => decide (l.length > 4096)))) ∧
            (args'.getD 1 (.int .w64 0#64)).as64.toNat < meas) ∨
          (b ∈ ([19, 52] : List BlockId) ∧ w' = w0 ∧
            ((b = 19 ∧
                args' = [.int .w64 (ab 0 + 128#64), .int .w64 origPtr, .int .w64 (BitVec.ofNat 64 bodyLen)] ∧
                ((Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)).any (fun l => decide (l.length > 4096))) = false) ∨
              (b = 52 ∧
                args' = [.int .w64 (ab 0 + 128#64)] ∧
                ((Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)).any (fun l => decide (l.length > 4096))) = true))))
        rfl hByteLift fun b hb => by
        simp only [List.mem_singleton] at hb; subst hb
        intro a11 w11 F11 ⟨_, hW11, hres⟩ hExit11
        subst w11
        rcases hres with ⟨k, hk_lt, hsplit, hA11⟩ | ⟨hsplit, nextLen, nextPtr, hA11⟩
        · -- Found newline at `k`: Block 11 checks `k > 4096`
          change k < rem.length at hk_lt
          change Pure.splitOnByte 0x0a#8 rem = rem.take k :: Pure.splitOnByte 0x0a#8 (rem.drop (k + 1)) at hsplit
          subst hA11; dsimp only [blk11ArgsV4]
          wp_l2_steps
          wp_erased_split hhi
          · have hk_gt : 4096 < k := by
              simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hhi
              omega
            have hany_t : ((Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)).any
                (fun l => decide (l.length > 4096))) = true := by
              rw [hany_eq, show (origStdin.take bodyLen).drop pos = rem from rfl, hsplit,
                List.any_cons, List.length_take_of_le (Nat.le_of_lt hk_lt)]
              simp [hk_gt]
            exact hExit11 52 _ w0 (by simp) (Or.inr ⟨by simp, rfl, Or.inr ⟨rfl, rfl, hany_t⟩⟩)
          · have hk_le : k ≤ 4096 := by
              have hnot : ¬ (4096#64 < BitVec.ofNat 64 k) := fun hlt => by
                rw [← BitVec.ult_iff_lt] at hlt; simp [hlt] at hhi
              simp only [BitVec.lt_def, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hnot
              omega
            have hdrop_len : ((origStdin.take bodyLen).drop pos |>.drop (k + 1)).length =
                bodyLen - (pos + k + 1) := by
              change (rem.drop (k + 1)).length = _; rw [List.length_drop, hRemLen]; omega
            have hany_rec :
                ((Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)).any (fun l => decide (l.length > 4096))) =
                ((Pure.splitOnByte 0x0a#8 ((origStdin.take bodyLen).drop (pos + k + 1))).any
                  (fun l => decide (l.length > 4096))) := by
              rw [hany_eq, show (origStdin.take bodyLen).drop pos = rem from rfl, hsplit,
                List.any_cons, List.length_take_of_le (Nat.le_of_lt hk_lt), take_drop_drop_eq]
              simp [show ¬ (4096 < k) by omega]
            rw [hdrop_len]
            refine hExit11 12 _ w0 (by simp) (Or.inl ⟨rfl, ⟨rfl, pos + k + 1, by omega, rfl, hany_rec⟩, ?_⟩)
            dsimp only [blk12ArgsV4, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
              Option.getD_some, Val.as64]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        · -- No newline in `rem` (`done = 1`): Block 11 checks `rem.length > 4096`
          change Pure.splitOnByte 0x0a#8 rem = [rem] at hsplit
          subst hA11; dsimp only [blk11ArgsV4]
          wp_l2_steps
          wp_erased_split hhi
          · have hk_gt : 4096 < rem.length := by
              change (4096#64).ult (BitVec.ofNat 64 rem.length) = true at hhi
              simp only [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : rem.length < 2 ^ 64)] at hhi
              omega
            have hany_t : ((Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)).any
                (fun l => decide (l.length > 4096))) = true := by
              rw [hany_eq, show (origStdin.take bodyLen).drop pos = rem from rfl, hsplit,
                List.any_cons, List.any_nil]; simp [hk_gt]
            exact hExit11 52 _ w0 (by simp) (Or.inr ⟨by simp, rfl, Or.inr ⟨rfl, rfl, hany_t⟩⟩)
          · have hk_le : rem.length ≤ 4096 := by
              have hnot : ¬ (4096#64 < BitVec.ofNat 64 rem.length) := fun hlt => by
                rw [← BitVec.ult_iff_lt] at hlt
                change (BitVec.ult 4096#64 (BitVec.ofNat 64 rem.length)) = false at hhi
                simp [hlt] at hhi
              simp only [BitVec.lt_def, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : rem.length < 2 ^ 64)] at hnot
              omega
            have hany_f : ((Pure.splitOnByte 0x0a#8 (origStdin.take bodyLen)).any
                (fun l => decide (l.length > 4096))) = false := by
              rw [hany_eq, show (origStdin.take bodyLen).drop pos = rem from rfl, hsplit,
                List.any_cons, List.any_nil]; simp [show ¬ (4096 < rem.length) by omega]
            wp_l2_steps
            exact hExit11 19 _ w0 (by simp) (Or.inr ⟨by simp, rfl, Or.inl ⟨rfl, rfl, hany_f⟩⟩)
      rw [← hRemLen]
      exact hStep14 _ w0 F ⟨rfl, 0, by change 0 < rem.length; omega, rfl, fun _ hj => by omega⟩ hExit

end

end CaseStudies.Hashbrown.Proofs.V4
