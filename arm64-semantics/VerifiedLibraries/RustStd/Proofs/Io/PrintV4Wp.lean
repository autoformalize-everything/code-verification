/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Io.PrintV4
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers

/-!
# V4 WP Proofs for `std::io::stdio::_print` (`Io.PrintV4Wp`)

Proves `wpFnTerm` directly against the kernel-checked L2 IR (`stdio_print_ready_l2` and
`stdio_print_first_l2`) for both the steady-state (`Once.state = 0`) and cold-start
(`Once.state = 3` → `OnceLock::initialize`) paths of `stdio::_print`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Io.PrintV4Wp

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.Arm64.V4
open VerifiedLibraries.RustStd
open VerifiedLibraries.RustStd.Io.PrintV4

private theorem wpOps_cons_store_uninit_erased_val
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : Val.encodeLE w (envGet env valVar) = bs)
    (hRest : (F ∗ ptsTo addr .full bs) ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr w.bytes ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  wpOps_store_uninit_erased (A := arm64V4Arch) hAddr (by
    rw [hVal]; exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest)

private theorem wpOps_cons_loadAtm_erased_val
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {ord : AtomOrd} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {F : SepProp} {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hRest : (F ∗ ptsTo addr dq bs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo addr dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.loadAtm w ord addrVar :: rest) env k :=
  wpOps_loadAtm_ptsTo_erased (A := arm64V4Arch) hAddr hLen
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest)

private theorem frame_pure_elim {F R G : SepProp} {p : Prop}
    (h : p → (F ∗ R) ⊢ G) : (F ∗ ⌜p⌝ ∗ R) ⊢ G :=
  Entails.trans (by sep_perm) (pure_sepConj_elim_left h)

private theorem wpOps_cons_call_erased_frame
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env args : List Val} {k : List Val → SepProp} {spec : V4CallSpec SepProp} {P0 Frame : SepProp}
    (hArgs : envGetList env argVars = args)
    (hCall : envCtx.calls sym cc spec)
    (hPre : P0 ⊢ spec.pre args ∗ Frame)
    (hRest : ∀ retVals : List Val,
      (Frame ∗ spec.post args retVals) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    P0 ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_call_erased_rule (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (ab := ab) (onExit := onExit) (F := Frame) (spec := spec) hCall ?_ ?_
  · change P0 ⊢ spec.pre (envGetList env argVars) ∗ Frame
    rw [hArgs]; exact hPre
  · intro retVals
    change (spec.post (envGetList env argVars) retVals ∗ Frame) ⊢ _
    rw [hArgs]
    exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hRest retVals)

private theorem split_uninit64_eq (base : BitVec 64) :
    ptsToUninit base 64 =
      (ptsToUninit base 8 ∗
       ptsToUninit (base + 8#64) 8 ∗
       ptsToUninit (base + 16#64) 8 ∗
       ptsToUninit (base + 24#64) 8 ∗
       ptsToUninit (base + 32#64) 8 ∗
       ptsToUninit (base + 40#64) 24) := by
  have h1 : ptsToUninit base (8 + 56) = ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 56 :=
    ptsToUninit_add (by decide)
  have h2 : ptsToUninit (base + 8#64) (8 + 48) =
      ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 8#64 + 8#64) 48 :=
    ptsToUninit_add (by decide)
  have h3 : ptsToUninit (base + 16#64) (8 + 40) =
      ptsToUninit (base + 16#64) 8 ∗ ptsToUninit (base + 16#64 + 8#64) 40 :=
    ptsToUninit_add (by decide)
  have h4 : ptsToUninit (base + 24#64) (8 + 32) =
      ptsToUninit (base + 24#64) 8 ∗ ptsToUninit (base + 24#64 + 8#64) 32 :=
    ptsToUninit_add (by decide)
  have h5 : ptsToUninit (base + 32#64) (8 + 24) =
      ptsToUninit (base + 32#64) 8 ∗ ptsToUninit (base + 32#64 + 8#64) 24 :=
    ptsToUninit_add (by decide)
  have ha16 : base + 8#64 + 8#64 = base + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha24 : base + 16#64 + 8#64 = base + 24#64 := by rw [BitVec.add_assoc]; rfl
  have ha32 : base + 24#64 + 8#64 = base + 32#64 := by rw [BitVec.add_assoc]; rfl
  have ha40 : base + 32#64 + 8#64 = base + 40#64 := by rw [BitVec.add_assoc]; rfl
  change ptsToUninit base (8 + 56) = _
  rw [h1]
  change _ ∗ ptsToUninit (base + 8#64) (8 + 48) = _
  rw [h2, ha16]
  change _ ∗ _ ∗ ptsToUninit (base + 16#64) (8 + 40) = _
  rw [h3, ha24]
  change _ ∗ _ ∗ _ ∗ ptsToUninit (base + 24#64) (8 + 32) = _
  rw [h4, ha32]
  change _ ∗ _ ∗ _ ∗ _ ∗ ptsToUninit (base + 32#64) (8 + 24) = _
  rw [h5, ha40]

private theorem merge_uninit64 (base : BitVec 64)
    (b0 b8 b16 b32 : List (BitVec 8))
    (h0 : b0.length = 8) (h8 : b8.length = 8) (h16 : b16.length = 8) (h32 : b32.length = 8) :
    (ptsTo base .full b0 ∗
     ptsTo (base + 8#64) .full b8 ∗
     ptsTo (base + 16#64) .full b16 ∗
     ptsToUninit (base + 24#64) 8 ∗
     ptsTo (base + 32#64) .full b32 ∗
     ptsToUninit (base + 40#64) 24) ⊢
      |==> ptsToUninit base 64 := by
  have u0 : ptsTo base .full b0 ⊢ |==> ptsToUninit base 8 := by
    rw [← h0]; exact ptsTo_uninit_of_full base b0
  have u8 : ptsTo (base + 8#64) .full b8 ⊢ |==> ptsToUninit (base + 8#64) 8 := by
    rw [← h8]; exact ptsTo_uninit_of_full _ b8
  have u16 : ptsTo (base + 16#64) .full b16 ⊢ |==> ptsToUninit (base + 16#64) 8 := by
    rw [← h16]; exact ptsTo_uninit_of_full _ b16
  have u32 : ptsTo (base + 32#64) .full b32 ⊢ |==> ptsToUninit (base + 32#64) 8 := by
    rw [← h32]; exact ptsTo_uninit_of_full _ b32
  rw [split_uninit64_eq base]
  refine Entails.trans (sepConj_mono u0 (sepConj_mono u8 (sepConj_mono u16
    (sepConj_mono (bupd_intro _) (sepConj_mono u32 (bupd_intro _)))))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (bupd_sepConj _ _))))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (bupd_sepConj _ _)))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
    (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_sepConj _ _)) (bupd_sepConj _ _)

private theorem bitvec_and3_eq_zero_of_mod4 {x : BitVec 64} (h : x.toNat % 4 = 0) :
    x &&& 3#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change x.toNat &&& 3 = 0
  rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact h

/-- Shared block 2 → block 3 (`write_fmt` + return + alloca reclaim) WP step for both
    `stdio_print_ready_l2` and `stdio_print_first_l2`. -/
private theorem stdio_print_blk2_wp
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (templatePtr argsPtr stdoutAddr : BitVec 64)
    (b0 b8 : List (BitVec 8)) (h0 : b0.length = 8) (h8 : b8.length = 8)
    (wfPre wfPost frame : SepProp)
    (wfSpec : V4CallSpec SepProp)
    (hAlloc : fn.allocas = [{ size := 64, align := 8 }])
    (hBlk2 : fn.blocks[2]? = some stdio_print_ready_l2.blocks[2])
    (hBlk3 : fn.blocks[3]? = some stdio_print_ready_l2.blocks[3])
    (hSym4 : envCtx.symAddr 4 = stdoutAddr)
    (hCallWf : envCtx.calls 1 (ccId_gpr 3 1) wfSpec)
    (hWfPre : (ptsToU64 (ab 0 + 32#64) .full (ab 0 + 16#64) ∗
        ptsToU64 (ab 0 + 16#64) .full stdoutAddr ∗ wfPre) ⊢
      wfSpec.pre [.int .w64 (ab 0 + 32#64), .int .w64 templatePtr, .int .w64 argsPtr])
    (hWfPost : ∀ rets, wfSpec.post [.int .w64 (ab 0 + 32#64), .int .w64 templatePtr, .int .w64 argsPtr] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 (ab 0 + 32#64) .full (ab 0 + 16#64) ∗
        ptsToU64 (ab 0 + 16#64) .full stdoutAddr ∗ wfPost) :
    (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗
     ptsTo (ab 0) .full b0 ∗
     ptsTo (ab 0 + 8#64) .full b8 ∗
     ptsToUninit (ab 0 + 16#64) 8 ∗
     ptsToUninit (ab 0 + 24#64) 8 ∗
     ptsToUninit (ab 0 + 32#64) 8 ∗
     ptsToUninit (ab 0 + 40#64) 24 ∗
     wfPre ∗ frame) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ ⌜rets = []⌝ ∗ wfPost ∗ frame))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ ⌜rets = []⌝ ∗ wfPost ∗ frame))
        (fun out _ => onExit out) 2 [.int .w64 argsPtr, .int .w64 templatePtr] := by
  wp_erased_enter with hBlk2
  wp_erased_pure
  refine Entails.trans (by sep_perm)
    (wpOps_cons_store_uninit_erased_val (addr := ab 0 + 16#64) (bs := leBytes64 stdoutAddr)
      rfl (by
        dsimp only [Val.encodeLE, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
        change leBytes64 (envCtx.symAddr 4) = leBytes64 stdoutAddr
        rw [hSym4]) ?_)
  wp_erased_pure
  refine Entails.trans (by sep_perm)
    (wpOps_cons_store_uninit_erased_val (addr := ab 0 + 32#64) (bs := leBytes64 (ab 0 + 16#64))
      rfl rfl ?_)
  have hWfPre' :
      (ptsTo (ab 0 + 32#64) .full (leBytes64 (ab 0 + 16#64)) ∗
        ptsTo (ab 0 + 16#64) .full (leBytes64 stdoutAddr) ∗ wfPre) ⊢
      wfSpec.pre [.int .w64 (ab 0 + 32#64), .int .w64 templatePtr, .int .w64 argsPtr] := by
    dsimp only [ptsToU64] at hWfPre
    exact hWfPre
  refine wpOps_cons_call_erased_frame
    (args := [.int .w64 (ab 0 + 32#64), .int .w64 templatePtr, .int .w64 argsPtr])
    (Frame := ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsTo (ab 0) .full b0 ∗ ptsTo (ab 0 + 8#64) .full b8 ∗
      ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 24 ∗ frame)
    ?_ hCallWf
    (Entails.trans (by sep_perm) (sepConj_mono_left _ hWfPre')) ?_
  · dsimp only [envGetList, envGet, List.map, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simp only [BitVec.zero_or]
  intro wfRets
  refine Entails.trans (sepConj_mono_right _ (hWfPost wfRets)) ?_
  refine frame_pure_elim fun hWfRet => ?_
  subst hWfRet
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  dsimp only [envGetList, List.map]
  wp_erased_enter with hBlk3
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, ptsToU64]
  rw [hAlloc]
  dsimp only [allocaRes, allocaResAux]
  rw [sepConj_emp]
  have hMerge :=
    sepConj_mono_left (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ wfPost ∗ frame)
      (merge_uninit64 (ab 0) b0 b8 (leBytes64 stdoutAddr) (leBytes64 (ab 0 + 16#64))
        h0 h8 (by simp [leBytes64]) (by simp [leBytes64]))
  refine Entails.trans (by sep_perm) (Entails.trans hMerge ?_)
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  have hPure : (emp : SepProp) ⊢ ⌜([] : List Val) = []⌝ := pure_intro rfl
  refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
  refine Entails.trans (sepConj_mono_left _ hPure) ?_
  sep_perm

/-- Reusable V4 WP proof for `stdio::_print` on the steady-state (`Once.state = 0`) path. -/
theorem stdio_print_ready_v4_wp
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (templatePtr argsPtr stdoutAddr : BitVec 64) (dqOnce : Dfrac)
    (capPre capPost wfPre wfPost : SepProp)
    (capSpec wfSpec : V4CallSpec SepProp)
    (hSym4 : envCtx.symAddr 4 = stdoutAddr)
    (hOnceAl : (stdoutAddr + 56#64).toNat % 4 = 0)
    (hCallCap : envCtx.calls 0 (ccId_gpr 2 1) capSpec)
    (hCapPre : capPre ⊢ capSpec.pre [.int .w64 templatePtr, .int .w64 argsPtr])
    (hCapPost : ∀ rets, capSpec.post [.int .w64 templatePtr, .int .w64 argsPtr] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗ capPost)
    (hCallWf : envCtx.calls 1 (ccId_gpr 3 1) wfSpec)
    (hWfPre : (ptsToU64 (ab 0 + 32#64) .full (ab 0 + 16#64) ∗
        ptsToU64 (ab 0 + 16#64) .full stdoutAddr ∗ wfPre) ⊢
      wfSpec.pre [.int .w64 (ab 0 + 32#64), .int .w64 templatePtr, .int .w64 argsPtr])
    (hWfPost : ∀ rets, wfSpec.post [.int .w64 (ab 0 + 32#64), .int .w64 templatePtr, .int .w64 argsPtr] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 (ab 0 + 32#64) .full (ab 0 + 16#64) ∗
        ptsToU64 (ab 0 + 16#64) .full stdoutAddr ∗ wfPost) :
    (capPre ∗ ptsToU32 (stdoutAddr + 56#64) dqOnce 0#32 ∗ wfPre ∗
        allocaRes stdio_print_ready_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg stdio_print_ready_l2 ab
        (fun rets => |==> (allocaRes stdio_print_ready_l2.allocas ab ∗
          ⌜rets = []⌝ ∗ wfPost ∗ (capPost ∗ ptsToU32 (stdoutAddr + 56#64) dqOnce 0#32)))
        (fun rets => |==> (allocaRes stdio_print_ready_l2.allocas ab ∗
          ⌜rets = []⌝ ∗ wfPost ∗ (capPost ∗ ptsToU32 (stdoutAddr + 56#64) dqOnce 0#32)))
        (fun out _ => onExit out) [.int .w64 templatePtr, .int .w64 argsPtr] := by
  dsimp only [wpFnTerm]
  have hAllEq : allocaRes stdio_print_ready_l2.allocas ab =
      (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 64) := by
    dsimp only [stdio_print_ready_l2, allocaRes, allocaResAux]
    rw [sepConj_emp]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (by rw [hAllEq, split_uninit64_eq (ab 0)]; exact Entails.refl _)))) ?_
  wp_erased_enter
  wp_erased_pure
  refine Entails.trans (by sep_perm)
    (wpOps_cons_store_uninit_erased_val (addr := ab 0) (bs := leBytes64 (envCtx.symAddr 3))
      rfl rfl ?_)
  wp_erased_pure
  refine Entails.trans (by sep_perm)
    (wpOps_cons_store_uninit_erased_val (addr := ab 0 + 8#64) (bs := leBytes64 6#64)
      rfl rfl ?_)
  refine wpOps_cons_call_erased_frame
    (args := [.int .w64 templatePtr, .int .w64 argsPtr])
    (Frame := ptsToU32 (stdoutAddr + 56#64) dqOnce 0#32 ∗ wfPre ∗ ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗
      ptsTo (ab 0) .full (leBytes64 (envCtx.symAddr 3)) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 6#64) ∗
      ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
      ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 24)
    rfl hCallCap
    (Entails.trans (by sep_perm) (sepConj_mono_left _ hCapPre)) ?_
  intro capRets
  refine Entails.trans (sepConj_mono_right _ (hCapPost capRets)) ?_
  refine frame_pure_elim fun hCapRet => ?_
  subst hCapRet
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  dsimp only [envGetList, envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [BitVec.zero_or]
  wp_erased_enter
  wp_erased_pure
  refine wpOps_assert_erased (A := arm64V4Arch) ?_ ?_
  · dsimp only [Val.asBool, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
    change ((envCtx.symAddr 4 + 56#64) &&& 3#64 == 0#64) = true
    simp only [hSym4, bitvec_and3_eq_zero_of_mod4 hOnceAl, beq_self_eq_true]
  dsimp only [ptsToU32]
  refine Entails.trans (by sep_perm)
    (wpOps_cons_loadAtm_erased_val (addr := stdoutAddr + 56#64) (dq := dqOnce) (bs := leBytes32 0#32)
      (by
        dsimp only [Val.as64, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
        change envCtx.symAddr 4 + 56#64 = _
        rw [hSym4]) rfl ?_)
  have hDec0 : Val.decodeLE .w32 (leBytes32 0#32) = .int .w32 0#32 := rfl
  rw [hDec0]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  dsimp only [envGetList, envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine Entails.trans (by sep_perm)
    (stdio_print_blk2_wp onExit envCtx cfg stdio_print_ready_l2 ab templatePtr argsPtr stdoutAddr
      (leBytes64 (envCtx.symAddr 3)) (leBytes64 6#64)
      (by simp [leBytes64]) (by simp [leBytes64])
      wfPre wfPost (capPost ∗ ptsTo (stdoutAddr + 56#64) dqOnce (leBytes32 0#32)) wfSpec
      rfl rfl rfl hSym4 hCallWf hWfPre hWfPost)

/-- Reusable V4 WP proof for `stdio::_print` on the cold-start (`Once.state = 3` → `initialize`) path. -/
theorem stdio_print_first_v4_wp
    (onExit : ProcessOutcome → Prop)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (templatePtr argsPtr stdoutAddr : BitVec 64)
    (capPre capPost initPreRest initPostRest wfPre wfPost : SepProp)
    (capSpec initSpec wfSpec : V4CallSpec SepProp)
    (hSym4 : envCtx.symAddr 4 = stdoutAddr)
    (hOnceAl : (stdoutAddr + 56#64).toNat % 4 = 0)
    (hCallCap : envCtx.calls 0 (ccId_gpr 2 1) capSpec)
    (hCapPre : capPre ⊢ capSpec.pre [.int .w64 templatePtr, .int .w64 argsPtr])
    (hCapPost : ∀ rets, capSpec.post [.int .w64 templatePtr, .int .w64 argsPtr] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗ capPost)
    (hCallInit : envCtx.calls 2 (ccId_gpr 0 0) initSpec)
    (hInitPre : (ptsToU32 (stdoutAddr + 56#64) .full 3#32 ∗ initPreRest) ⊢ initSpec.pre [])
    (hInitPost : ∀ rets, initSpec.post [] rets ⊢ ⌜rets = []⌝ ∗ wfPre ∗ initPostRest)
    (hCallWf : envCtx.calls 1 (ccId_gpr 3 1) wfSpec)
    (hWfPre : (ptsToU64 (ab 0 + 32#64) .full (ab 0 + 16#64) ∗
        ptsToU64 (ab 0 + 16#64) .full stdoutAddr ∗ wfPre) ⊢
      wfSpec.pre [.int .w64 (ab 0 + 32#64), .int .w64 templatePtr, .int .w64 argsPtr])
    (hWfPost : ∀ rets, wfSpec.post [.int .w64 (ab 0 + 32#64), .int .w64 templatePtr, .int .w64 argsPtr] rets ⊢
      ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsToU64 (ab 0 + 32#64) .full (ab 0 + 16#64) ∗
        ptsToU64 (ab 0 + 16#64) .full stdoutAddr ∗ wfPost) :
    (capPre ∗ ptsToU32 (stdoutAddr + 56#64) .full 3#32 ∗ initPreRest ∗
        allocaRes stdio_print_first_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg stdio_print_first_l2 ab
        (fun rets => |==> (allocaRes stdio_print_first_l2.allocas ab ∗
          ⌜rets = []⌝ ∗ wfPost ∗ (capPost ∗ initPostRest)))
        (fun rets => |==> (allocaRes stdio_print_first_l2.allocas ab ∗
          ⌜rets = []⌝ ∗ wfPost ∗ (capPost ∗ initPostRest)))
        (fun out _ => onExit out) [.int .w64 templatePtr, .int .w64 argsPtr] := by
  dsimp only [wpFnTerm]
  have hAllEq : allocaRes stdio_print_first_l2.allocas ab =
      (⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 64) := by
    dsimp only [stdio_print_first_l2, allocaRes, allocaResAux]
    rw [sepConj_emp]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (by rw [hAllEq, split_uninit64_eq (ab 0)]; exact Entails.refl _)))) ?_
  wp_erased_enter
  wp_erased_pure
  refine Entails.trans (by sep_perm)
    (wpOps_cons_store_uninit_erased_val (addr := ab 0) (bs := leBytes64 (envCtx.symAddr 3))
      rfl rfl ?_)
  wp_erased_pure
  refine Entails.trans (by sep_perm)
    (wpOps_cons_store_uninit_erased_val (addr := ab 0 + 8#64) (bs := leBytes64 6#64)
      rfl rfl ?_)
  refine wpOps_cons_call_erased_frame
    (args := [.int .w64 templatePtr, .int .w64 argsPtr])
    (Frame := ptsToU32 (stdoutAddr + 56#64) .full 3#32 ∗ initPreRest ∗ ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗
      ptsTo (ab 0) .full (leBytes64 (envCtx.symAddr 3)) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 6#64) ∗
      ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
      ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 24)
    rfl hCallCap
    (Entails.trans (by sep_perm) (sepConj_mono_left _ hCapPre)) ?_
  intro capRets
  refine Entails.trans (sepConj_mono_right _ (hCapPost capRets)) ?_
  refine frame_pure_elim fun hCapRet => ?_
  subst hCapRet
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  dsimp only [envGetList, envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  simp only [BitVec.zero_or]
  wp_erased_enter
  wp_erased_pure
  refine wpOps_assert_erased (A := arm64V4Arch) ?_ ?_
  · dsimp only [Val.asBool, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some]
    change ((envCtx.symAddr 4 + 56#64) &&& 3#64 == 0#64) = true
    simp only [hSym4, bitvec_and3_eq_zero_of_mod4 hOnceAl, beq_self_eq_true]
  dsimp only [ptsToU32]
  refine Entails.trans (by sep_perm)
    (wpOps_cons_loadAtm_erased_val (addr := stdoutAddr + 56#64) (dq := .full) (bs := leBytes32 3#32)
      (by
        dsimp only [Val.as64, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
        change envCtx.symAddr 4 + 56#64 = _
        rw [hSym4]) rfl ?_)
  have hDec3 : Val.decodeLE .w32 (leBytes32 3#32) = .int .w32 3#32 := rfl
  rw [hDec3]
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_true_erased (A := arm64V4Arch) rfl ?_
  dsimp only [envGetList, envGet, List.map, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  -- Block 4: call `OnceLock<Stdout>::initialize` (`sym 2`, `ccId_gpr 0 0`)
  wp_erased_enter
  have hInitPre' : (ptsTo (stdoutAddr + 56#64) .full (leBytes32 3#32) ∗ initPreRest) ⊢ initSpec.pre [] := by
    dsimp only [ptsToU32] at hInitPre
    exact hInitPre
  refine wpOps_cons_call_erased_frame
    (args := [])
    (Frame := capPost ∗ ⌜(ab 0).toNat + 64 ≤ 2 ^ 64⌝ ∗
      ptsTo (ab 0) .full (leBytes64 (envCtx.symAddr 3)) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 6#64) ∗
      ptsToUninit (ab 0 + 16#64) 8 ∗ ptsToUninit (ab 0 + 24#64) 8 ∗
      ptsToUninit (ab 0 + 32#64) 8 ∗ ptsToUninit (ab 0 + 40#64) 24)
    rfl hCallInit
    (Entails.trans (by sep_perm) (sepConj_mono_left _ hInitPre')) ?_
  intro initRets
  refine Entails.trans (sepConj_mono_right _ (hInitPost initRets)) ?_
  refine frame_pure_elim fun hInitRet => ?_
  subst hInitRet
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_br_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, envGet, List.map, List.reverse, List.reverseAux, List.nil_append, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine Entails.trans (by sep_perm)
    (stdio_print_blk2_wp onExit envCtx cfg stdio_print_first_l2 ab templatePtr argsPtr stdoutAddr
      (leBytes64 (envCtx.symAddr 3)) (leBytes64 6#64)
      (by simp [leBytes64]) (by simp [leBytes64])
      wfPre wfPost (capPost ∗ initPostRest) wfSpec
      rfl rfl rfl hSym4 hCallWf hWfPre hWfPost)

end VerifiedLibraries.RustStd.Io.PrintV4Wp
