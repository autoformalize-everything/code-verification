/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartV4
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.Rt.V4StepHelpers

/-!
# V4 WP Proof of `lang_start_internal` Main-Call & Cleanup Tail (`BLK 20 → 31 → 21 → 22`)

- **Layer / Role**: Untrusted proof leaf (`Role::Proof`, `0` TCB).
- **Purpose**: Proves the polymorphic V4 `wpBlockTerm` theorem for `BLK 20` of `langStart_l2`
  (storing `ARGC`/`ARGV`, invoking `main` via indirect `BLR`, checking `CLEANUP` state `3#32`,
  running `Once::call`, storing `MAIN_THREAD_ERRNO`, returning sign-extended `retCode`, and
  reclaiming `[ab 0 .. ab 0 + 160)` via `|==>`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.RtV4

open Arm64
open AsmCore.Process
open AtomSep
open ProofLib.V4
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4

private theorem cleanup_align_mask {a : BitVec 64} (hal : a.toNat % 4 = 0) :
    (a &&& 3#64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h3 : (3#64 : BitVec 64).toNat = 2 ^ 2 - 1 := rfl
  rw [h3, Nat.and_two_pow_sub_one_eq_mod]
  simpa using hal

private theorem shl32_ashr32_eq_signExtend (v : BitVec 64) :
    (v <<< (32#64).toNat).sshiftRight (32#64).toNat = (v.truncate 32).signExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend,
    BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.toNat_ofNat, BitVec.msb_eq_getLsbD_last]
  have h32 : 32 % 2 ^ 64 = 32 := rfl
  rw [h32]
  by_cases hlt : i < 32
  · have h1 : 32 + i < 64 := by omega
    have h2 : ¬ (32 + i < 32) := by omega
    have h3 : 32 + i - 32 = i := by omega
    have h4 : ¬ (64 ≤ i) := by omega
    simp [hlt, hi, h1, h2, h3, h4]
  · have h1 : ¬ (32 + i < 64) := by omega
    have h4 : ¬ (64 ≤ i) := by omega
    simp [hlt, hi, h1, h4]

private theorem split_stack_for_cleanup {a : BitVec 64} {actBs : List (BitVec 8)}
    (hlen : actBs.length = 152) :
    (ptsTo a .full actBs ∗ ptsToUninit (a + 152#64) 8) ⊢
      (ptsTo a .full (actBs.take 8) ∗
       ptsTo (a + 8#64) .full (actBs.drop 8) ∗
       ptsToUninit (a + 152#64) 4 ∗
       ptsToUninit (a + 156#64) 1 ∗
       ptsToUninit (a + 157#64) 3) := by
  have hAct : actBs = actBs.take 8 ++ actBs.drop 8 := (List.take_append_drop 8 actBs).symm
  have hLen1 : (actBs.take 8).length = 8 := by simp [hlen]
  have hLen2 : (actBs.drop 8).length = 144 := by simp [hlen]
  have hP1 : ptsTo a .full actBs =
      (ptsTo a .full (actBs.take 8) ∗ ptsTo (a + 8#64) .full (actBs.drop 8)) := by
    have h := ptsTo_append (addr := a) (dq := .full) (bs1 := actBs.take 8) (bs2 := actBs.drop 8)
      (by rw [hLen1, hLen2]; omega)
    rw [← hAct, hLen1] at h; exact h
  have hU1 : ptsToUninit (a + 152#64) 8 =
      (ptsToUninit (a + 152#64) 4 ∗ ptsToUninit (a + 156#64) 4) := by
    have h := ptsToUninit_add (addr := a + 152#64) (m := 4) (n := 4) (by omega)
    have hadd : a + 152#64 + BitVec.ofNat 64 4 = a + 156#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hadd] at h; exact h
  have hU2 : ptsToUninit (a + 156#64) 4 =
      (ptsToUninit (a + 156#64) 1 ∗ ptsToUninit (a + 157#64) 3) := by
    have h := ptsToUninit_add (addr := a + 156#64) (m := 1) (n := 3) (by omega)
    have hadd : a + 156#64 + BitVec.ofNat 64 1 = a + 157#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hadd] at h; exact h
  rw [hP1, hU1, hU2]
  sep_perm

private theorem reclaim_stack_after_cleanup {a : BitVec 64} {bs0 bs8 : List (BitVec 8)} {b156 : BitVec 8}
    (hl0 : bs0.length = 8) (hl8 : bs8.length = 144) (hnw : a.toNat + 160 ≤ 2 ^ 64) :
    (ptsTo a .full bs0 ∗ ptsTo (a + 8#64) .full bs8 ∗
     ptsToUninit (a + 152#64) 4 ∗ ptsTo (a + 156#64) .full [b156] ∗
     ptsToUninit (a + 157#64) 3) ⊢
      |==> allocaRes langStart_l2.allocas (fun _ => a) := by
  have hu0 : ptsTo a .full bs0 ⊢ |==> ptsToUninit a 8 := by
    rw [← hl0]; exact ptsTo_uninit_of_full a bs0
  have hu8 : ptsTo (a + 8#64) .full bs8 ⊢ |==> ptsToUninit (a + 8#64) 144 := by
    rw [← hl8]; exact ptsTo_uninit_of_full (a + 8#64) bs8
  have hu156 : ptsTo (a + 156#64) .full [b156] ⊢ |==> ptsToUninit (a + 156#64) 1 :=
    ptsTo_uninit_of_full (a + 156#64) [b156]
  have hStep :
      (ptsTo a .full bs0 ∗ ptsTo (a + 8#64) .full bs8 ∗
       ptsToUninit (a + 152#64) 4 ∗ ptsTo (a + 156#64) .full [b156] ∗
       ptsToUninit (a + 157#64) 3) ⊢
        |==> (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 144 ∗
              ptsToUninit (a + 152#64) 4 ∗ ptsToUninit (a + 156#64) 1 ∗
              ptsToUninit (a + 157#64) 3) := by
    refine Entails.trans (sepConj_mono hu0 (sepConj_mono hu8
      (sepConj_mono Entails.rfl (sepConj_mono hu156 Entails.rfl)))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
      (sepConj_mono Entails.rfl (bupd_frame_r _ _)))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_frame_l _ _))) ?_
    refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _)) ?_
    exact bupd_sepConj _ _
  refine Entails.trans hStep (bupd_mono ?_)
  have hM1 : (ptsToUninit (a + 156#64) 1 ∗ ptsToUninit (a + 157#64) 3) =
      ptsToUninit (a + 156#64) 4 := by
    have h := (ptsToUninit_add (addr := a + 156#64) (m := 1) (n := 3) (by omega)).symm
    have hadd : a + 156#64 + BitVec.ofNat 64 1 = a + 157#64 := by rw [BitVec.add_assoc]; rfl
    rw [hadd] at h; exact h
  have hM2 : (ptsToUninit (a + 152#64) 4 ∗ ptsToUninit (a + 156#64) 4) =
      ptsToUninit (a + 152#64) 8 := by
    have h := (ptsToUninit_add (addr := a + 152#64) (m := 4) (n := 4) (by omega)).symm
    have hadd : a + 152#64 + BitVec.ofNat 64 4 = a + 156#64 := by rw [BitVec.add_assoc]; rfl
    rw [hadd] at h; exact h
  have hM3 : (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 144) =
      ptsToUninit a 152 := by
    exact (ptsToUninit_add (addr := a) (m := 8) (n := 144) (by omega)).symm
  have hM4 : (ptsToUninit a 152 ∗ ptsToUninit (a + 152#64) 8) =
      ptsToUninit a 160 := by
    exact (ptsToUninit_add (addr := a) (m := 152) (n := 8) (by omega)).symm
  have hAlloca : allocaRes langStart_l2.allocas (fun _ => a) =
      (⌜a.toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsToUninit a 160 ∗ emp) := by
    change allocaRes [{ size := 160, align := 16 }] (fun _ => a) = _
    exact allocaRes_singleton _ _
  rw [hAlloca]
  refine Entails.trans (Q := (ptsToUninit a 8 ∗ ptsToUninit (a + 8#64) 144) ∗
      (ptsToUninit (a + 152#64) 4 ∗ (ptsToUninit (a + 156#64) 1 ∗ ptsToUninit (a + 157#64) 3)))
      (by sep_perm) ?_
  rw [hM1, hM2, hM3, hM4]
  refine pure_sepConj_intro_left hnw ?_
  exact Entails.of_eq (sepConj_emp _).symm

private theorem wpOps_callInd_eq
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {tgtVar : VarId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → SepProp} {P : SepProp}
    (tgt : BitVec 64) (spec : V4CallSpec SepProp) (argVals : List Val)
    (hTgt : (envGet env tgtVar).as64 = tgt)
    (hArgs : envGetList env argVars = argVals)
    (hCall : envCtx.callsInd tgt cc spec)
    (hRest : ∀ retVals : List Val,
      (P ∗ spec.post argVals retVals) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    (spec.pre argVals ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.callInd tgtVar cc argVars :: rest) env k := by
  exact wpOps_callInd_erased_rule (A := arm64V4Arch) (spec := spec) (F := P)
    (hCall := by change envCtx.callsInd (envGet env tgtVar).as64 cc spec; rw [hTgt]; exact hCall)
    (hPre := by rw [arm64V4Arch_logic_sepConj, hArgs]; exact Entails.rfl)
    (hCont := fun retVals => by
      rw [arm64V4Arch_logic_sepConj, hArgs]
      exact Entails.trans (by rw [sepConj_comm]; exact Entails.rfl) (hRest retVals))

private theorem bitvec_add_ofInt_zero (x : BitVec 64) : x + BitVec.ofInt 64 0 = x := by
  change x + 0#64 = x; exact BitVec.add_zero x

local macro "v4_skip_pure" : tactic =>
  `(tactic| (
    refine wpOps_skipPure_eq rfl ?_
    dsimp only [stepPurePrefix, evalCorePureOp, evalBinOp, evalCmpPred, argAt, envGetList, envGet,
      List.map, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD,
      List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    try simp only [Val.asInt_int, bitvec_add_ofInt_zero]))

public section

/-- Polymorphic V4 WP theorem for the main-call + cleanup tail (`BLK 20 → 31 → 21 → 22`) of
    `langStart_l2`. Reclaims `[ab 0 .. ab 0 + 160)` via `|==>` at `Term.ret`. -/
theorem langStart_wpBlock20
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {unixBase cleanupAddr cleanupVtabAddr cleanupPanicLocAddr : BitVec 64}
    {mainDataPtr argvVal vtablePtr argcVal mainFnAddr errnoPtr : BitVec 64}
    {retCode : BitVec 32} {dqVt : Dfrac} {actBs : List (BitVec 8)}
    {mainPre mainPost mainFrame cleanupPre cleanupPost errnoPre errnoPost casPre casPost frame : SepProp}
    {mainSpec onceSpec errnoSpec cas8AcqSpec : V4CallSpec SepProp}
    (hSym11 : envCtx.symAddr 11 = unixBase)
    (hSym13 : envCtx.symAddr 13 = cleanupAddr)
    (hSym14 : envCtx.symAddr 14 = cleanupVtabAddr)
    (hSym15 : envCtx.symAddr 15 = cleanupPanicLocAddr)
    (hCleanupAl : cleanupAddr.toNat % 4 = 0)
    (hActLen : actBs.length = 152)
    (hAbNw : (ab 0).toNat + 160 ≤ 2 ^ 64)
    (hMainCall : envCtx.callsInd mainFnAddr 6 mainSpec)
    (hMainPre :
      (ptsTo (unixBase + 24#64) .full (leBytes64 argcVal) ∗
       ptsTo (unixBase + 32#64) .full (leBytes64 argvVal) ∗ mainPre) ⊢
      mainSpec.pre [.int .w64 mainDataPtr] ∗ mainFrame)
    (hMainPost : ∀ retVals, mainSpec.post [.int .w64 mainDataPtr] retVals ⊢
      ∃ₛ r : BitVec 64, ⌜retVals = [.int .w64 r] ∧ r.truncate 32 = retCode⌝ ∗ mainPost)
    (hMainToCleanup : (mainPost ∗ mainFrame) ⊢
      ptsTo (unixBase + 24#64) .full (leBytes64 argcVal) ∗
      ptsTo (unixBase + 32#64) .full (leBytes64 argvVal) ∗
      ptsTo cleanupAddr .full (leBytes32 3#32) ∗ cleanupPre)
    (hOnceCall : envCtx.calls 6 25 onceSpec)
    (hOncePre :
      (ptsTo cleanupAddr .full (leBytes32 3#32) ∗
       ptsTo (ab 0) .full (leBytes64 (ab 0 + 156#64)) ∗
       ptsTo (ab 0 + 156#64) .full [1#8] ∗
       cleanupPre) ⊢
      onceSpec.pre [.int .w64 cleanupAddr, .int .w64 0#64, .int .w64 (ab 0),
                    .int .w64 cleanupVtabAddr, .int .w64 cleanupPanicLocAddr])
    (hOncePost : ∀ retVals,
      onceSpec.post [.int .w64 cleanupAddr, .int .w64 0#64, .int .w64 (ab 0),
                     .int .w64 cleanupVtabAddr, .int .w64 cleanupPanicLocAddr] retVals ⊢
      ⌜retVals = []⌝ ∗
        ptsTo (ab 0) .full (leBytes64 (ab 0 + 156#64)) ∗
        ptsTo (ab 0 + 156#64) .full [0#8] ∗
        cleanupPost)
    (hCleanupToErrno : cleanupPost ⊢ errnoPre ∗ casPre)
    (hErrnoCall : envCtx.calls 7 1 errnoSpec)
    (hErrnoPre : errnoPre ⊢ errnoSpec.pre [])
    (hErrnoPost : ∀ retVals, errnoSpec.post [] retVals ⊢
      ⌜retVals = [.int .w64 errnoPtr]⌝ ∗ errnoPost)
    (hCasCall : envCtx.calls 8 16 cas8AcqSpec)
    (hCasPre : (ptsTo (unixBase + 104#64) .full (leBytes64 0#64) ∗ casPre) ⊢
      cas8AcqSpec.pre [.int .w64 0#64, .int .w64 errnoPtr, .int .w64 (unixBase + 104#64)])
    (hCasPost : ∀ retVals,
      cas8AcqSpec.post [.int .w64 0#64, .int .w64 errnoPtr, .int .w64 (unixBase + 104#64)] retVals ⊢
      ⌜retVals = [.int .w64 0#64]⌝ ∗ casPost)
    (hFinalPost :
      (ptsTo (unixBase + 24#64) .full (leBytes64 argcVal) ∗
       ptsTo (unixBase + 32#64) .full (leBytes64 argvVal) ∗
       ptsTo (vtablePtr + 40#64) dqVt (leBytes64 mainFnAddr) ∗
       errnoPost ∗ casPost ∗ frame) ⊢
      post [.int .w64 (retCode.signExtend 64)]) :
    (ptsTo (ab 0) .full actBs ∗
     ptsToUninit (ab 0 + 152#64) 8 ∗
     ptsTo (unixBase + 24#64) .full (leBytes64 0#64) ∗
     ptsTo (unixBase + 32#64) .full (leBytes64 0#64) ∗
     ptsTo (unixBase + 104#64) .full (leBytes64 0#64) ∗
     ptsTo (vtablePtr + 40#64) dqVt (leBytes64 mainFnAddr) ∗
     mainPre ∗ frame) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg langStart_l2 ab
        (fun rets => |==> (allocaRes langStart_l2.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes langStart_l2.allocas ab ∗ tailPost rets))
        onExit 20
        [.int .w64 mainDataPtr, .int .w64 argvVal, .int .w64 vtablePtr,
         .int .w64 argcVal, .int .w64 (ab 0 + 160#64)] := by
  have hAllocaEq : allocaRes langStart_l2.allocas ab = allocaRes langStart_l2.allocas (fun _ => ab 0) := by
    change allocaRes [{ size := 160, align := 16 }] ab =
      allocaRes [{ size := 160, align := 16 }] (fun _ => ab 0)
    simp only [allocaRes_singleton]
  -- Split the stack buffer upfront into [0..8), [8..152), [152..156), [156..157), [157..160)
  refine Entails.trans
    (Q := (ptsTo (ab 0) .full actBs ∗ ptsToUninit (ab 0 + 152#64) 8) ∗
      (ptsTo (unixBase + 24#64) .full (leBytes64 0#64) ∗
       ptsTo (unixBase + 32#64) .full (leBytes64 0#64) ∗
       ptsTo (unixBase + 104#64) .full (leBytes64 0#64) ∗
       ptsTo (vtablePtr + 40#64) dqVt (leBytes64 mainFnAddr) ∗
       mainPre ∗ frame)) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (split_stack_for_cleanup hActLen) Entails.rfl) ?_
  -- Step BLK 20
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 20 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  -- [0] symAddr 11 24
  v4_skip_pure; rw [hSym11]
  -- [1] store w64 (unixBase + 24) argcVal
  refine Entails.trans (Q := ptsTo (unixBase + 24#64) .full (leBytes64 0#64) ∗ _) (by sep_perm) ?_
  refine wpOps_store_full_eq (unixBase + 24#64) (leBytes64 0#64) (leBytes64 argcVal)
    (by rfl) (by rfl) (by simp [envGet, encodeLE_w64]) ?_
  -- [2..3] const 8, add
  v4_skip_pure
  -- [4] store w64 (unixBase + 32) argvVal
  refine Entails.trans (Q := ptsTo (unixBase + 32#64) .full (leBytes64 0#64) ∗ _) (by sep_perm) ?_
  refine wpOps_store_full_eq (unixBase + 32#64) (leBytes64 0#64) (leBytes64 argvVal)
    (by change unixBase + 24#64 + 8#64 = unixBase + 32#64; rw [BitVec.add_assoc]; rfl)
    (by rfl) (by simp [envGet, encodeLE_w64]) ?_
  -- [5..6] const 40, add -> vtablePtr + 40
  v4_skip_pure
  -- [7] load w64 (vtablePtr + 40) -> mainFnAddr
  refine Entails.trans (Q := ptsTo (vtablePtr + 40#64) dqVt (leBytes64 mainFnAddr) ∗ _) (by sep_perm) ?_
  refine wpOps_load_eq (vtablePtr + 40#64) dqVt (leBytes64 mainFnAddr) (.int .w64 mainFnAddr)
    (by rfl) (by rfl) (decodeLE_w64 _) ?_
  -- [8..9] const 0, or -> mainDataPtr
  v4_skip_pure; rw [BitVec.zero_or]
  -- [10] callInd mainFnAddr 6 [mainDataPtr]
  refine Entails.trans (Q := mainSpec.pre [.int .w64 mainDataPtr] ∗ mainFrame ∗ _)
    (Entails.trans
      (Q := (ptsTo (unixBase + 24#64) .full (leBytes64 argcVal) ∗
             ptsTo (unixBase + 32#64) .full (leBytes64 argvVal) ∗ mainPre) ∗ _)
      (by sep_perm)
      (Entails.trans (sepConj_mono hMainPre Entails.rfl) (by sep_perm))) ?_
  refine wpOps_callInd_eq mainFnAddr mainSpec [.int .w64 mainDataPtr]
    (by rfl) (by rfl) hMainCall ?_
  intro retMain
  refine Entails.trans (Q := mainSpec.post [.int .w64 mainDataPtr] retMain ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hMainPost retMain) Entails.rfl) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rMain => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨hRetMainEq, hTruncMain⟩ => ?_
  subst hRetMainEq
  refine Entails.trans (Q := (mainPost ∗ mainFrame) ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono hMainToCleanup Entails.rfl) ?_
  -- [11..19] shl 32, ashr 32, symAddr 13, and 3, eq 0
  v4_skip_pure; rw [hSym13]
  -- [20] assert ((cleanupAddr &&& 3#64) == 0#64)
  refine wpOps_assert_erased (A := arm64V4Arch)
    (by simp [envGet, Val.asBool, cleanup_align_mask hCleanupAl]) ?_
  -- [21] loadAtm w32 acquire cleanupAddr -> 3#32
  refine Entails.trans (Q := ptsTo cleanupAddr .full (leBytes32 3#32) ∗ _) (by sep_perm) ?_
  refine wpOps_loadAtm_eq cleanupAddr .full (leBytes32 3#32) (.int .w32 3#32)
    (by rfl) (by rfl) (decodeLE_w32 _) ?_
  -- [22..23] const 0#32, cmp ne -> true
  v4_skip_pure
  -- TERM of BLK 20: condBr 0 31 [8, 21] 21 [8] (takes true -> BLK 31)
  dsimp only [wpOps]
  have hSextEq : (rMain <<< ((32#64).toNat % W.w64.bits)).sshiftRight ((32#64).toNat % W.w64.bits) =
      retCode.signExtend 64 := by
    change (rMain <<< (32#64).toNat).sshiftRight (32#64).toNat = retCode.signExtend 64
    rw [shl32_ashr32_eq_signExtend, hTruncMain]
  refine wpTerm_condBr_true [.int .w64 (retCode.signExtend 64), .int .w64 (ab 0 + 160#64)]
    (by rfl) (by dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD]; rw [hSextEq]) ?_
  -- Step BLK 31
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 31 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  -- [0..6] pure ops -> addr = ab 0 + 156#64, val = 1#8
  v4_skip_pure
  -- [7] store w8 (ab 0 + 156#64) 1#8
  refine Entails.trans (Q := ptsToUninit (ab 0 + 156#64) 1 ∗ _) (by sep_perm) ?_
  refine wpOps_store_uninit_eq (w := .w8) (ab 0 + 156#64) [1#8]
    (by
      change ab 0 + 160#64 + 0xfffffffffffffffc#64 = ab 0 + 156#64
      rw [BitVec.add_assoc]; congr 1)
    (by simp [envGet, encodeLE_w8]) ?_
  -- [8] allocaAddr 0 0 -> ab 0
  v4_skip_pure
  -- [9] store w64 (ab 0) (ab 0 + 156#64)
  refine Entails.trans (Q := ptsTo (ab 0) .full (actBs.take 8) ∗ _) (by sep_perm) ?_
  refine wpOps_store_full_eq (ab 0) (actBs.take 8) (leBytes64 (ab 0 + 156#64))
    (by rfl) (by simp [hActLen])
    (by
      have hSub : ab 0 + 160#64 - 4#64 = ab 0 + 156#64 := by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
      simp [envGet, encodeLE_w64, hSub]) ?_
  -- [10..17] pure ops preparing Once::call args
  v4_skip_pure; rw [hSym13, hSym14, hSym15]
  -- [18] call 6 25 [cleanupAddr, 0#64, ab 0, cleanupVtabAddr, cleanupPanicLocAddr]
  refine Entails.trans
    (Q := onceSpec.pre [.int .w64 cleanupAddr, .int .w64 0#64, .int .w64 (ab 0),
                        .int .w64 cleanupVtabAddr, .int .w64 cleanupPanicLocAddr] ∗ _)
    (Entails.trans
      (Q := (ptsTo cleanupAddr .full (leBytes32 3#32) ∗
             ptsTo (ab 0) .full (leBytes64 (ab 0 + 156#64)) ∗
             ptsTo (ab 0 + 156#64) .full [1#8] ∗
             cleanupPre) ∗ _)
      (by sep_perm) (sepConj_mono hOncePre Entails.rfl)) ?_
  refine wpOps_call_eq onceSpec _ (by simp [envGetList, envGet]) hOnceCall ?_
  intro retOnce
  refine Entails.trans
    (Q := onceSpec.post [.int .w64 cleanupAddr, .int .w64 0#64, .int .w64 (ab 0),
                         .int .w64 cleanupVtabAddr, .int .w64 cleanupPanicLocAddr] retOnce ∗ _)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hOncePost retOnce) Entails.rfl) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hRetOnceEq => ?_
  subst hRetOnceEq
  refine Entails.trans (Q := cleanupPost ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono hCleanupToErrno Entails.rfl) ?_
  -- TERM of BLK 31: br 21 [17] -> [retCode.signExtend 64]
  dsimp only [wpOps]
  refine wpTerm_br_eq [.int .w64 (retCode.signExtend 64)] (by rfl) ?_
  -- Step BLK 21
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 21 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  -- [0] call 7 1 [] (__errno_location)
  refine Entails.trans (Q := errnoSpec.pre [] ∗ _)
    (Entails.trans (Q := errnoPre ∗ _) (by sep_perm) (sepConj_mono hErrnoPre Entails.rfl)) ?_
  refine wpOps_call_eq errnoSpec [] (by rfl) hErrnoCall ?_
  intro retErrno
  refine Entails.trans (Q := errnoSpec.post [] retErrno ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hErrnoPost retErrno) Entails.rfl) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hRetErrnoEq => ?_
  subst hRetErrnoEq
  -- [1..8] pure ops preparing __aarch64_cas8_acq
  v4_skip_pure; rw [hSym11, BitVec.zero_or]
  -- [9] call 8 16 [0#64, errnoPtr, unixBase + 104#64]
  refine Entails.trans
    (Q := cas8AcqSpec.pre [.int .w64 0#64, .int .w64 errnoPtr, .int .w64 (unixBase + 104#64)] ∗ _)
    (Entails.trans
      (Q := (ptsTo (unixBase + 104#64) .full (leBytes64 0#64) ∗ casPre) ∗ _)
      (by sep_perm) (sepConj_mono hCasPre Entails.rfl)) ?_
  refine wpOps_call_eq cas8AcqSpec _ (by simp [envGetList, envGet]) hCasCall ?_
  intro retCas
  refine Entails.trans
    (Q := cas8AcqSpec.post [.int .w64 0#64, .int .w64 errnoPtr, .int .w64 (unixBase + 104#64)] retCas ∗ _)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono (hCasPost retCas) Entails.rfl) ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hRetCasEq => ?_
  subst hRetCasEq
  -- [10..11] const 0, cmp ne -> false
  v4_skip_pure
  -- TERM of BLK 21: condBr 0 23 [] 22 [12] (takes false -> BLK 22)
  dsimp only [wpOps]
  refine wpTerm_condBr_false [.int .w64 (retCode.signExtend 64)]
    (by rfl) (by rfl) ?_
  -- Step BLK 22
  refine wpBlockTerm_step_erased _ _ langStart_l2 ab _ _ onExit 22 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  -- [0..1] const 0, or -> retCode.signExtend 64
  v4_skip_pure; rw [BitVec.zero_or]
  -- TERM of BLK 22: ret [0]
  dsimp only [wpOps]
  refine wpTerm_ret_eq [.int .w64 (retCode.signExtend 64)] (by rfl) ?_
  -- Reclaim stack [ab 0 .. ab 0 + 160) via |==> and deliver post
  rw [hAllocaEq]
  refine Entails.trans
    (Q := (ptsTo (ab 0) .full (leBytes64 (ab 0 + 156#64)) ∗
           ptsTo (ab 0 + 8#64) .full (actBs.drop 8) ∗
           ptsToUninit (ab 0 + 152#64) 4 ∗
           ptsTo (ab 0 + 156#64) .full [0#8] ∗
           ptsToUninit (ab 0 + 157#64) 3) ∗
          (ptsTo (unixBase + 24#64) .full (leBytes64 argcVal) ∗
           ptsTo (unixBase + 32#64) .full (leBytes64 argvVal) ∗
           ptsTo (vtablePtr + 40#64) dqVt (leBytes64 mainFnAddr) ∗
           errnoPost ∗ casPost ∗ frame))
    (by sep_perm) ?_
  refine Entails.trans
    (sepConj_mono (reclaim_stack_after_cleanup (by rfl) (by simp [hActLen]) hAbNw) hFinalPost) ?_
  exact bupd_frame_r _ _

end

end VerifiedLibraries.RustStd.RtV4
