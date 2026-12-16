/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecPure
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrowV4

/-!
# `alloc::raw_vec::RawVecInner::finish_grow` (`VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow`)

Verifies `_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std`
(`180` B) for both non-OOM growth regimes:
1. **Fresh allocation** (`old_cap = 0`, `newReq = elem_size * new_cap ≥ 1`), calling
   `__rust_no_alloc_shim_is_unstable_v2` and `__rust_alloc(newReq, align)`.
2. **Existing-allocation growth** (`old_cap ≥ 1`, `oldReq = elem_size * old_cap ≤ newReq`), calling
   `__rust_realloc(oldPtr, oldReq, align, newReq)` and refunding `freePhysRefund oldReq`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-- Contract for `__rust_no_alloc_shim_is_unstable_v2()` (`ret`). -/
def rustNoAllocShimSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun _ _ => emp

#derive_abi_frames rustNoAllocShimSpec

/-- Non-OOM fresh-allocation contract for `RawVecInner::finish_grow` when `old_cap = 0`
    (`rb.x0 = outPtr`, `rb.x1 = 0#64`, `rb.x3 = new_cap`, `rb.x4 = align`, `rb.x5 = elem_size`). -/
def finishGrowFreshSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + allocStackNeed
  pre := fun rb =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 = 0#64 ∧
      1 ≤ newReq ∧
      newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      Mallocng.Pure.mallocPhysCost newReq ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsToUninit newPtr newReq ∗
    block newPtr newReq ∗
    heap (physAvail - Mallocng.Pure.mallocPhysCost newReq)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost newReq)

#derive_abi_frames finishGrowFreshSpec

/-- Non-OOM growth contract for `RawVecInner::finish_grow` when `old_cap > 0` (`rb.x1 ≠ 0#64`,
    `rb.x0 = outPtr`, `rb.x2 = oldPtr`, `rb.x3 = new_cap`, `rb.x4 = align`, `rb.x5 = elem_size`). -/
def finishGrowReallocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + reallocStackNeed
  pre := fun rb =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let align := rb.x4.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 ≠ 0#64 ∧
      rb.x2 = oldPtr ∧
      oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧
      oldReq ≤ newReq ∧
      1 ≤ newReq ∧
      newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      Mallocng.Pure.reallocPhysCost newReq ≤ physAvail ∧
      Mallocng.Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let oldReq := rb.x5.toNat * rb.x1.toNat
    let newReq := rb.x5.toNat * rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full newPtr ∗
    ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap (physAvail - Mallocng.Pure.reallocPhysCost newReq + Mallocng.Pure.freePhysRefund oldReq)
      (slotsAvail - Mallocng.Pure.reallocSlotsCost newReq)

#derive_abi_frames finishGrowReallocSpec

private theorem max_malloc_req_lt_pow64 : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by
  dsimp [Mallocng.Pure.MAX_MALLOC_REQ]
  omega

private theorem umulh_eq_zero_of_le_max {a b : BitVec 64}
    (h : a.toNat * b.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64) = 0#64 := by
  have hlt64 : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h max_malloc_req_lt_pow64
  apply BitVec.eq_of_toNat_eq
  have ha : (a.zeroExtend 128).toNat = a.toNat := by
    have := a.isLt
    simp
    omega
  have hb : (b.zeroExtend 128).toNat = b.toNat := by
    have := b.isLt
    simp
    omega
  have hprod : (a.zeroExtend 128 * b.zeroExtend 128).toNat = a.toNat * b.toNat := by
    rw [BitVec.toNat_mul, ha, hb, Nat.mod_eq_of_lt (by omega)]
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hprod]
  omega

private theorem mul_eq_ofNat_of_le_max {a b : BitVec 64}
    (h : a.toNat * b.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    a * b = BitVec.ofNat 64 (a.toNat * b.toNat) := by
  have hlt64 : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h max_malloc_req_lt_pow64
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]

private theorem mul_toNat_of_le_max {a b : BitVec 64}
    (h : a.toNat * b.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ) :
    (a * b).toNat = a.toNat * b.toNat := by
  have hlt64 : a.toNat * b.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt h max_malloc_req_lt_pow64
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt hlt64]

private theorem not_ult_isize_max_sub_align {c sz align : BitVec 64}
    (hc : c.toNat = 2 ^ 63)
    (hsz : sz.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ) (ha : align.toNat ≤ 16) :
    (c - align).ult sz = false := by
  rw [BitVec.ult]; simp only [decide_eq_false_iff_not]
  have hle : align ≤ c := by rw [BitVec.le_def, hc]; omega
  rw [BitVec.toNat_sub_of_le hle, hc]
  dsimp [Mallocng.Pure.MAX_MALLOC_REQ] at hsz
  omega

private theorem errnoOwn_dup_tpidr :
    VerifiedLibraries.MuslRust.ErrnoOwn ⊢
      ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ VerifiedLibraries.MuslRust.ErrnoOwn := by
  unfold VerifiedLibraries.MuslRust.ErrnoOwn
  refine sepExists_elim fun tp => sepExists_elim fun e => ?_
  refine Entails.trans (tpidrOwn_dup_left tp _) ?_
  refine Entails.trans ?_ (sepExists_intro _ tp)
  exact sepConj_mono_right _
    (Entails.trans (sepExists_intro (fun e' => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full e') e)
      (sepExists_intro (fun tp' => ∃ₛ e' : BitVec 32, tpidrOwn .discarded tp' ∗ ptsToU32 (tp' - 0xa4#64) .full e') tp))

private theorem mallocng_heap_dup_tpidr {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat) :
    m.Heap physAvail slotsAvail ⊢
      ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ m.Heap physAvail slotsAvail := by
  refine Entails.trans (m.split_errno physAvail slotsAvail) ?_
  refine Entails.trans (exists_tpidrOwn_dup_frame errnoOwn_dup_tpidr) ?_
  exact sepExists_mono fun _ => sepConj_mono_right _ (m.join_errno physAvail slotsAvail)

private theorem ptsToUninit_24_split (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 : ptsToUninit p (8 + 16) = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 16) :=
    ptsToUninit_add (by omega)
  have h2 : ptsToUninit (p + 8#64) (8 + 8) =
      (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 8#64 + 8#64) 8) :=
    ptsToUninit_add (by omega)
  have h16 : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [h16] at h2
  exact h1.trans (by rw [h2])

private theorem wpBlockTerm_step_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg)
    (fn : ProofLib.V4.V4Fn) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (post tailPost : List ProofLib.V4.Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (bid : ProofLib.V4.BlockId) (blk : ProofLib.V4.V4Block) (args : List ProofLib.V4.Val)
    (hBlk : fn.blocks[bid]? = some blk) (P : SepProp)
    (hCont : P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env => ProofLib.V4.wpTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx bid
        (ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env)) :
    P ⊢ ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args :=
  ProofLib.V4.Tactics.wpBlockTerm_enter_erased (A := ProofLib.Arm64.V4.arm64V4Arch) hBlk hCont

private theorem wpOps_cons_store_uninit_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : ProofLib.V4.MemW) (addrVar valVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp) (F : SepProp) (addr : BitVec 64) {n : Nat}
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = addr)
    (hRest : (F ∗ ptsTo addr .full (ProofLib.V4.Val.encodeLE w (ProofLib.V4.envGet env valVar))) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest env k)
    (hn : n = w.bytes := by rfl) :
    (ptsToUninit addr n ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.store w addrVar valVar :: rest) env k := by
  subst hn
  exact ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := ProofLib.Arm64.V4.arm64V4Arch) hAddr
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest)

private theorem wpOps_cons_call_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sym : ProofLib.V4.SymId) (cc : ProofLib.V4.CallConvId) (argVars : List ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp)
    (spec : ProofLib.V4.V4CallSpec SepProp) (F : SepProp)
    (hCall : envCtx.calls sym cc spec)
    (hCont : ∀ retVals : List ProofLib.V4.Val,
      (F ∗ spec.post (ProofLib.V4.envGetList env argVars) retVals) ⊢
        ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest
          (retVals.reverse ++ env) k) :
    (spec.pre (ProofLib.V4.envGetList env argVars) ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.call sym cc argVars :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_call_erased_rule ProofLib.Arm64.V4.arm64V4Arch envCtx cfg ab onExit
    hCall (Entails.refl _) (fun retVals => Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hCont retVals))

private theorem wpTerm_condBr_false_erased {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx}
    {bid : ProofLib.V4.BlockId}
    {jump : ProofLib.V4.BlockId → List ProofLib.V4.Val → SepProp}
    {post tailPost : List ProofLib.V4.Val → SepProp}
    {cVar : ProofLib.V4.VarId} {tId fId : ProofLib.V4.BlockId}
    {tArgs fArgs : List ProofLib.V4.VarId} {env : List ProofLib.V4.Val} {P : SepProp}
    (hc : (ProofLib.V4.envGet env cVar).asBool = false)
    (h : P ⊢ jump fId (ProofLib.V4.envGetList env fArgs)) :
    P ⊢ ProofLib.V4.wpTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx bid jump post tailPost
      (ProofLib.V4.Term.condBr cVar tId tArgs fId fArgs) env :=
  ProofLib.V4.Tactics.wpTerm_condBr_false_erased (A := ProofLib.Arm64.V4.arm64V4Arch) hc h

private theorem wpTerm_condBr_true_erased {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx}
    {bid : ProofLib.V4.BlockId}
    {jump : ProofLib.V4.BlockId → List ProofLib.V4.Val → SepProp}
    {post tailPost : List ProofLib.V4.Val → SepProp}
    {cVar : ProofLib.V4.VarId} {tId fId : ProofLib.V4.BlockId}
    {tArgs fArgs : List ProofLib.V4.VarId} {env : List ProofLib.V4.Val} {P : SepProp}
    (hc : (ProofLib.V4.envGet env cVar).asBool = true)
    (h : P ⊢ jump tId (ProofLib.V4.envGetList env tArgs)) :
    P ⊢ ProofLib.V4.wpTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx bid jump post tailPost
      (ProofLib.V4.Term.condBr cVar tId tArgs fId fArgs) env :=
  ProofLib.V4.Tactics.wpTerm_condBr_true_erased (A := ProofLib.Arm64.V4.arm64V4Arch) hc h

private theorem evalCorePureOp_bin64 (s : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (t : BitVec 64)
    (bop : ProofLib.V4.BinOp) (a b : BitVec 64) :
    ProofLib.V4.evalCorePureOp s ab t (.bin bop .w64) [.int .w64 a, .int .w64 b] =
      .int .w64 (ProofLib.V4.evalBinOp bop .w64 a b) := by
  simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt]

private theorem evalCorePureOp_cmp64 (s : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (t : BitVec 64)
    (pred : ProofLib.V4.CmpPred) (a b : BitVec 64) :
    ProofLib.V4.evalCorePureOp s ab t (.cmp pred .w64) [.int .w64 a, .int .w64 b] =
      .bool (ProofLib.V4.evalCmpPred pred .w64 a b) := by
  simp [ProofLib.V4.evalCorePureOp, ProofLib.V4.argAt, ProofLib.V4.Val.asInt]

private theorem wpOps_pure_const {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : ProofLib.V4.W} {c : BitVec w.bits} {rest : List ProofLib.V4.Op}
    {env : List ProofLib.V4.Val} {k : List ProofLib.V4.Val → SepProp} {P : SepProp}
    (h : P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int w c :: env) k) :
    P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
      (.pure (.const w c) [] :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_pure_erased_step ProofLib.Arm64.V4.arm64V4Arch envCtx cfg ab onExit h

private theorem wpOps_pure_bin64 {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {bop : ProofLib.V4.BinOp} {v1 v2 : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List ProofLib.V4.Val} {k : List ProofLib.V4.Val → SepProp} {P : SepProp}
    (a b : BitVec 64) (r : BitVec 64)
    (h1 : ProofLib.V4.envGet env v1 = .int .w64 a)
    (h2 : ProofLib.V4.envGet env v2 = .int .w64 b)
    (hr : ProofLib.V4.evalBinOp bop .w64 a b = r)
    (h : P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 r :: env) k) :
    P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
      (.pure (.bin bop .w64) [v1, v2] :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := ProofLib.Arm64.V4.arm64V4Arch) ?_ h
  simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, h1, h2]
  rw [evalCorePureOp_bin64, hr]

private theorem wpOps_pure_cmp64 {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {pred : ProofLib.V4.CmpPred} {v1 v2 : ProofLib.V4.VarId} {rest : List ProofLib.V4.Op}
    {env : List ProofLib.V4.Val} {k : List ProofLib.V4.Val → SepProp} {P : SepProp}
    (a b : BitVec 64) (r : Bool)
    (h1 : ProofLib.V4.envGet env v1 = .int .w64 a)
    (h2 : ProofLib.V4.envGet env v2 = .int .w64 b)
    (hr : ProofLib.V4.evalCmpPred pred .w64 a b = r)
    (h : P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest
      (.bool r :: env) k) :
    P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
      (.pure (.cmp pred .w64) [v1, v2] :: rest) env k := by
  refine ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := ProofLib.Arm64.V4.arm64V4Arch) ?_ h
  simp only [ProofLib.V4.Tactics.envGetList_cons, ProofLib.V4.Tactics.envGetList_nil, h1, h2]
  rw [evalCorePureOp_cmp64, hr]

private theorem finishGrow3std_epilogue_wp {onExit : ProcessOutcome → Prop}
    {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx} {tp : BitVec 64}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    {post tailPost : List ProofLib.V4.Val → SepProp}
    {outPtr newPtr newReqBv : BitVec 64} {R : SepProp}
    (hRet : (ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
        ptsToU64 (outPtr + 16#64) .full newReqBv ∗ R) ⊢ post [.int .w64 newPtr]) :
    (ptsToUninit outPtr 24 ∗ R) ⊢
      ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := tp }
        AllocV4.finishGrow3std_l2 ab post tailPost (fun out _ => onExit out)
        9 [.int .w64 newPtr, .int .w64 outPtr, .int .w64 newReqBv] := by
  open ProofLib.V4 ProofLib.Arm64.V4 in
  rw [ptsToUninit_24_split outPtr]
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 9 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  refine wpOps_pure_const ?_
  refine wpOps_pure_const ?_
  refine wpOps_pure_bin64 outPtr 8#64 (outPtr + 8#64) rfl rfl rfl ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit (outPtr + 8#64) 8 ∗ (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 16#64) 8 ∗ R)) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (outPtr + 8#64) rfl ?_
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.encodeLE, Val.as64]
  refine wpOps_pure_const ?_
  refine wpOps_pure_const ?_
  refine wpOps_pure_bin64 0#64 newReqBv newReqBv rfl rfl BitVec.zero_or ?_
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_br_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 10 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map]
  refine wpOps_pure_bin64 outPtr 16#64 (outPtr + 16#64) rfl rfl rfl ?_
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit (outPtr + 16#64) 8 ∗
        (ptsToUninit outPtr 8 ∗ ptsTo (outPtr + 8#64) .full (leBytes64 newPtr) ∗ R)) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ (outPtr + 16#64) rfl ?_
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.encodeLE, Val.as64]
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToUninit outPtr 8 ∗
        (ptsTo (outPtr + 8#64) .full (leBytes64 newPtr) ∗
         ptsTo (outPtr + 16#64) .full (leBytes64 newReqBv) ∗ R)) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 _ _ _ _ _ _ outPtr rfl ?_
  dsimp only [envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.encodeLE, Val.as64]
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  dsimp only [envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.map]
  refine Entails.trans (by sep_perm :
      _ ⊢ ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
        ptsToU64 (outPtr + 16#64) .full newReqBv ∗ R) hRet

private theorem finishGrow3std_prologue_wp {onExit : ProcessOutcome → Prop}
    {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx} {tp : BitVec 64}
    {ab : ProofLib.V4.AllocaId → BitVec 64}
    {post tailPost : List ProofLib.V4.Val → SepProp}
    {x0 x1 x2 x3 x4 x5 : BitVec 64} {R : SepProp}
    (hnewMax : x5.toNat * x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (halign16 : x4.toNat ≤ 16)
    (hCont : R ⊢
      ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := tp }
        AllocV4.finishGrow3std_l2 ab post tailPost (fun out _ => onExit out)
        2 [.int .w64 x1, .int .w64 x2, .int .w64 x5, .int .w64 x0, .int .w64 (x5 * x3), .int .w64 x4]) :
    R ⊢
      ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := tp }
        AllocV4.finishGrow3std_l2 ab post tailPost (fun out _ => onExit out)
        0 [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5] := by
  open ProofLib.V4 ProofLib.Arm64.V4 in
  have humulh : (((x5.zeroExtend 128 * x3.zeroExtend 128) >>> 64).truncate 64) = 0#64 :=
    umulh_eq_zero_of_le_max hnewMax
  have hmul_toNat : (x5 * x3).toNat = x5.toNat * x3.toNat :=
    mul_toNat_of_le_max hnewMax
  have hc : (0x8000000000000000#64).toNat = 2 ^ 63 := by
    rw [BitVec.toNat_ofNat]
  have hult : (0x8000000000000000#64 - x4).ult (x5 * x3) = false :=
    not_ult_isize_max_sub_align hc (by rw [hmul_toNat]; exact hnewMax) halign16
  -- Block 0
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  refine ProofLib.Arm64.V4.Bridges.wpOps_cons_umulh_erased (va := x5) (vb := x3) rfl ?_
  rw [humulh]
  refine wpOps_pure_const ?_
  refine wpOps_pure_bin64 0#64 x0 x0 rfl rfl BitVec.zero_or ?_
  refine wpOps_pure_const ?_
  refine wpOps_pure_const ?_
  refine wpOps_pure_const ?_
  refine wpOps_pure_const ?_
  refine wpOps_pure_cmp64 0#64 0#64 false rfl rfl rfl ?_
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased rfl ?_
  -- Block 1
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map]
  refine wpOps_pure_bin64 x5 x3 (x5 * x3) rfl rfl rfl ?_
  refine wpOps_pure_const ?_
  refine wpOps_pure_const ?_
  refine wpOps_pure_bin64 0#64 x4 x4 rfl rfl BitVec.zero_or ?_
  refine wpOps_pure_bin64 0x8000000000000000#64 x4 (0x8000000000000000#64 - x4) rfl rfl rfl ?_
  refine wpOps_pure_cmp64 (x5 * x3) (0x8000000000000000#64 - x4) false rfl rfl hult ?_
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased rfl ?_
  dsimp only [envGetList, envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.map]
  exact hCont

theorem finish_grow_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_shim :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x68 = none)
    (hven_alloc :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x74 = none)
    (hshim :
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
        ctx rustNoAllocShimSpec)
    (halloc :
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
        ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
      ctx
      (finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail allocStackNeed) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.AllocV4 in
  let shimV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 0 0
      pre := fun args => match args with | [] => emp | _ => ⌜False⌝
      post := fun args rets => match args, rets with | [], [] => emp | _, _ => ⌜False⌝ }
  let allocV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [.int .w64 reqBv, .int .w64 alignBv] =>
            let req := reqBv.toNat
            let align := alignBv.toNat
            ⌜1 ≤ req ∧ req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              align ≤ 16 ∧ align ≤ req ∧
              Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
              Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
            m.Heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [.int .w64 ptr] =>
            match args with
            | [.int .w64 reqBv, .int .w64 _] =>
                let req := reqBv.toNat
                ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
                  ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
                ptsToUninit ptr req ∗ m.Block ptr req ∗
                m.Heap (physAvail - Mallocng.Pure.mallocPhysCost req)
                  (slotsAvail - Mallocng.Pure.mallocSlotsCost req)
            | _ => ⌜False⌝
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        (sym = 1 ∧ ccId = ccId_gpr 0 0 ∧ spec = shimV4) ∨
        (sym = 2 ∧ ccId = ccId_gpr 2 1 ∧ spec = allocV4)
      callsInd := fun _ _ _ => False }
  have hShimFn :
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv) shimV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc0_0) (stackNeed := 0)
      (callConvToCallSig?_cc0_0 0 .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  have hAllocFn :
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 allocStackNeed .sysv) allocV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := allocStackNeed)
      (callConvToCallSig?_cc2_1 allocStackNeed .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc
  have hLower := finishGrow3std_lower_fresh_l2 (envCtx := envCtx) allocStackNeed
    hcode hven_shim hven_alloc
    (fun _ h => by rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ <;> cases h0)
    (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨h0, _⟩; exact hShimFn; cases h0)
    (fun _ h => by rcases h with ⟨h0, _⟩ | ⟨_, _, rfl⟩; cases h0; exact hAllocFn)
  refine abiCallOk_of_v4_tpidrSplit (cc := cc6_1)
    (post := fun rb rets =>
      match rets with
      | [.int .w64 newPtr] =>
          let newReq := rb.x5.toNat * rb.x3.toNat
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
          ptsToU64 outPtr .full 0#64 ∗
          ptsToU64 (outPtr + 8#64) .full newPtr ∗
          ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
          ptsToUninit newPtr newReq ∗ m.Block newPtr newReq ∗
          m.Heap (physAvail - Mallocng.Pure.mallocPhysCost newReq)
            (slotsAvail - Mallocng.Pure.mallocSlotsCost newReq)
      | _ => ⌜False⌝)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [finishGrowFreshSpec]
      refine Entails.trans (by sep_perm : _ ⊢ m.Heap physAvail slotsAvail ∗ _) ?_
      refine Entails.trans (exists_tpidrOwn_dup_frame (mallocng_heap_dup_tpidr m physAvail slotsAvail)) ?_
      exact sepExists_mono fun _ => by sep_perm)
    (fun _ _ _ => Entails.rfl)
    hLower (fun tp rb ab => ?_)
  dsimp only [finishGrowFreshSpec, wpFnTerm]
  change ((⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
      1 ≤ rb.x5.toNat * rb.x3.toNat ∧ rb.x5.toNat * rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
      Mallocng.Pure.mallocPhysCost (rb.x5.toNat * rb.x3.toNat) ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost (rb.x5.toNat * rb.x3.toNat) ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗ m.Heap physAvail slotsAvail) ∗ emp) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } finishGrow3std_l2 ab _ _ _ 0
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5]
  refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
  refine pure_sepConj_elim_left fun ⟨hx0, _, hx1, hnew1, hnewMax, halign16, halignNew, hphys, hslots⟩ => ?_
  have hmul_toNat : (rb.x5 * rb.x3).toNat = rb.x5.toNat * rb.x3.toNat :=
    mul_toNat_of_le_max hnewMax
  have hmul_eq : rb.x5 * rb.x3 = BitVec.ofNat 64 (rb.x5.toNat * rb.x3.toNat) :=
    mul_eq_ofNat_of_le_max hnewMax
  have hmul_ne0 : (rb.x5 * rb.x3 == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro hz
    have := congrArg BitVec.toNat hz; rw [hmul_toNat] at this; change rb.x5.toNat * rb.x3.toNat = 0 at this; omega
  -- Blocks 0..1
  refine finishGrow3std_prologue_wp hnewMax halign16 ?_
  -- Block 2 (`old_cap = 0` -> Block 5)
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 2 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  refine wpOps_pure_const ?_
  refine wpOps_pure_cmp64 rb.x1 0#64 true rfl rfl (by simp [evalCmpPred, hx1]) ?_
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  refine wpTerm_condBr_true_erased rfl ?_
  -- Block 5 (`newReq ≠ 0` -> Block 6)
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 5 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map]
  refine wpOps_pure_const ?_
  refine wpOps_pure_cmp64 (rb.x5 * rb.x3) 0#64 false rfl rfl hmul_ne0 ?_
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased rfl ?_
  -- Block 6 (`call shim`, `call alloc`)
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 6 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map]
  refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
  refine wpOps_cons_call_erased _ _ _ _ 1 0 [] _ _ _ shimV4 _ (Or.inl ⟨rfl, rfl, rfl⟩) ?_
  intro retsShim
  cases retsShim with
  | cons _ _ =>
      exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
  | nil =>
      dsimp only [shimV4, envGetList, List.map, List.reverse, List.reverseAux, List.nil_append]
      refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
      refine wpOps_pure_const ?_
      refine wpOps_pure_bin64 0#64 (rb.x5 * rb.x3) (rb.x5 * rb.x3) rfl rfl BitVec.zero_or ?_
      refine wpOps_pure_const ?_
      refine wpOps_pure_bin64 0#64 rb.x4 rb.x4 rfl rfl BitVec.zero_or ?_
      refine Entails.trans ?_ (wpOps_cons_call_erased _ _ _ _ 2 11 [2, 0] _ _ _ allocV4
        (ptsToUninit outPtr 24) (Or.inr ⟨rfl, rfl, rfl⟩) ?_)
      · dsimp only [allocV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, List.map]
        simp only [hmul_toNat]
        refine Entails.trans (by sep_perm : _ ⊢ m.Heap physAvail slotsAvail ∗ ptsToUninit outPtr 24) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hnew1, hnewMax, halign16, halignNew, hphys, hslots⟩ Entails.rfl)
      intro retsAlloc
      rcases retsAlloc with _ | ⟨vPtr, _ | _⟩
      · exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
      · rcases vPtr with ⟨w, newPtr⟩ | _ | _
        · cases w with
          | w64 =>
              dsimp only [allocV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some, List.map,
                List.reverse, List.reverseAux, List.cons_append, List.nil_append]
              simp only [hmul_toNat]
              rw [sepConj_comm (ptsToUninit outPtr 24), sepConj_assoc]
              refine pure_sepConj_elim_left fun ⟨hptr_ne, hptr_al, hptr_va, hptr_64⟩ => ?_
              refine wpOps_pure_const ?_
              refine wpOps_pure_cmp64 newPtr 0#64 true rfl rfl (bne_iff_ne.mpr hptr_ne) ?_
              refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
              refine wpTerm_condBr_true_erased rfl ?_
              dsimp only [envGetList, envGet, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some, List.map]
              rw [hx0]
              refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 24 ∗ _)
                (finishGrow3std_epilogue_wp ?_)
              rw [hmul_eq]
              refine Entails.trans ?_ (bupd_intro _)
              refine Entails.trans ?_ (Entails.of_eq (emp_sepConj _).symm)
              exact pure_sepConj_intro_left ⟨hptr_ne, hptr_al, hptr_va, hptr_64⟩ (by sep_perm)
          | _ => dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
        · dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
        · dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
      · dsimp only [allocV4]
        rcases vPtr with ⟨w, _⟩ | _ | _
        · cases w <;> exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
        · exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
        · exact Entails.trans (sepConj_elim_right _ _) (false_elim _)

theorem finish_grow_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_realloc :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x58 = none)
    (hrealloc :
      ∀ oldReq : Nat,
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
          ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
      ctx
      (finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail reallocStackNeed) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.AllocV4 in
  let reallocV4 : Nat → V4CallSpec SepProp := fun oldReq =>
    { cc := ccId_gpr 4 1
      pre := fun args =>
        match args with
        | [.int .w64 p, .int .w64 _, .int .w64 alignBv, .int .w64 newReqBv] =>
            let align := alignBv.toNat
            let newReq := newReqBv.toNat
            ⌜p = oldPtr ∧ oldPtr ≠ 0#64 ∧ align ≤ 16 ∧ align ≤ newReq ∧
              bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧ 1 ≤ newReq ∧
              newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              Mallocng.Pure.reallocPhysCost newReq ≤ physAvail ∧
              Mallocng.Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
            ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            m.Block oldPtr oldReq ∗ m.Heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [.int .w64 newPtr] =>
            match args with
            | [.int .w64 _, .int .w64 _, .int .w64 _, .int .w64 newReqBv] =>
                let newReq := newReqBv.toNat
                ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
                  newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
                ptsTo newPtr .full bs ∗
                ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
                m.Block newPtr newReq ∗
                m.Heap (physAvail - Mallocng.Pure.reallocPhysCost newReq + Mallocng.Pure.freePhysRefund oldReq)
                  (slotsAvail - Mallocng.Pure.reallocSlotsCost newReq)
            | _ => ⌜False⌝
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        sym = 0 ∧ ccId = ccId_gpr 4 1 ∧ ∃ oldReq : Nat, spec = reallocV4 oldReq
      callsInd := fun _ _ _ => False }
  have hReallocFn : ∀ oldReq : Nat,
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 4 1 reallocStackNeed .sysv) (reallocV4 oldReq)) :=
    fun oldReq =>
      fnSpecAt_of_abiCallOk_v4 (cc := cc4_1) (stackNeed := reallocStackNeed)
        (callConvToCallSig?_cc4_1 reallocStackNeed .sysv) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hrealloc oldReq)
  have hLower := finishGrow3std_lower_realloc_l2 (envCtx := envCtx) reallocStackNeed
    hcode hven_realloc
    (fun _ ⟨_, _, oldReq, hEq⟩ => hEq ▸ hReallocFn oldReq)
    (fun _ ⟨h0, _⟩ => by cases h0)
    (fun _ ⟨h0, _⟩ => by cases h0)
  refine abiCallOk_of_v4_tpidrSplit (cc := cc6_1)
    (post := fun rb rets =>
      match rets with
      | [.int .w64 newPtr] =>
          let oldReq := rb.x5.toNat * rb.x1.toNat
          let newReq := rb.x5.toNat * rb.x3.toNat
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
          ptsToU64 outPtr .full 0#64 ∗
          ptsToU64 (outPtr + 8#64) .full newPtr ∗
          ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
          m.Block newPtr newReq ∗
          m.Heap (physAvail - Mallocng.Pure.reallocPhysCost newReq + Mallocng.Pure.freePhysRefund oldReq)
            (slotsAvail - Mallocng.Pure.reallocSlotsCost newReq)
      | _ => ⌜False⌝)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [finishGrowReallocSpec]
      refine Entails.trans (by sep_perm : _ ⊢ m.Heap physAvail slotsAvail ∗ _) ?_
      refine Entails.trans (exists_tpidrOwn_dup_frame (mallocng_heap_dup_tpidr m physAvail slotsAvail)) ?_
      exact sepExists_mono fun _ => by sep_perm)
    (fun _ _ _ => Entails.rfl)
    hLower (fun tp rb ab => ?_)
  dsimp only [finishGrowReallocSpec, wpFnTerm]
  change ((⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 ≠ 0#64 ∧
      rb.x2 = oldPtr ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ rb.x5.toNat * rb.x1.toNat ∧
      rb.x5.toNat * rb.x1.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
      1 ≤ rb.x5.toNat * rb.x3.toNat ∧ rb.x5.toNat * rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      rb.x4.toNat ≤ 16 ∧ rb.x4.toNat ≤ rb.x5.toNat * rb.x3.toNat ∧
      Mallocng.Pure.reallocPhysCost (rb.x5.toNat * rb.x3.toNat) ≤ physAvail ∧
      Mallocng.Pure.reallocSlotsCost (rb.x5.toNat * rb.x3.toNat) ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 24 ∗ ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (rb.x5.toNat * rb.x1.toNat - bs.length) ∗
    m.Block oldPtr (rb.x5.toNat * rb.x1.toNat) ∗ m.Heap physAvail slotsAvail) ∗ emp) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } finishGrow3std_l2 ab _ _ _ 0
      [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4, .int .w64 rb.x5]
  refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
  refine pure_sepConj_elim_left
    fun ⟨hx0, _, hx1_ne, hx2, hold_ne, hbsOld, holdNew, hnew1, hnewMax, halign16, halignNew, hphys, hslots⟩ => ?_
  have hmul_toNat : (rb.x5 * rb.x3).toNat = rb.x5.toNat * rb.x3.toNat :=
    mul_toNat_of_le_max hnewMax
  have hmul_eq : rb.x5 * rb.x3 = BitVec.ofNat 64 (rb.x5.toNat * rb.x3.toNat) :=
    mul_eq_ofNat_of_le_max hnewMax
  have hx1_beq : (rb.x1 == 0#64) = false := beq_eq_false_iff_ne.mpr hx1_ne
  -- Blocks 0..1
  refine finishGrow3std_prologue_wp hnewMax halign16 ?_
  -- Block 2 (`old_cap ≠ 0` -> Block 3)
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 2 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux]
  refine wpOps_pure_const ?_
  refine wpOps_pure_cmp64 rb.x1 0#64 false rfl rfl hx1_beq ?_
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased rfl ?_
  -- Block 3 (`call realloc`)
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 3 _ _ rfl _ ?_
  dsimp only [List.reverse, List.reverseAux, envGetList, envGet, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map]
  refine wpOps_pure_const ?_
  refine wpOps_pure_bin64 rb.x5 rb.x1 (rb.x5 * rb.x1) rfl rfl rfl ?_
  refine wpOps_pure_bin64 0#64 (rb.x5 * rb.x1) (rb.x5 * rb.x1) rfl rfl (BitVec.zero_add _) ?_
  refine wpOps_pure_const ?_
  refine wpOps_pure_bin64 0#64 rb.x2 rb.x2 rfl rfl BitVec.zero_or ?_
  refine wpOps_pure_const ?_
  refine wpOps_pure_bin64 0#64 rb.x4 rb.x4 rfl rfl BitVec.zero_or ?_
  refine wpOps_pure_const ?_
  refine wpOps_pure_bin64 0#64 (rb.x5 * rb.x3) (rb.x5 * rb.x3) rfl rfl BitVec.zero_or ?_
  let oldReq := rb.x5.toNat * rb.x1.toNat
  refine Entails.trans ?_ (wpOps_cons_call_erased _ _ _ _ 0 21 [4, 7, 2, 0] _ _ _ (reallocV4 oldReq)
    (ptsToUninit outPtr 24) ⟨rfl, rfl, oldReq, rfl⟩ ?_)
  · dsimp only [reallocV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.map]
    simp only [hmul_toNat]
    refine Entails.trans (by sep_perm :
        _ ⊢ (ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          m.Block oldPtr oldReq ∗ m.Heap physAvail slotsAvail) ∗ ptsToUninit outPtr 24) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨hx2, hold_ne, halign16, halignNew, hbsOld, holdNew, hnew1, hnewMax, hphys, hslots⟩ Entails.rfl)
  intro retsRealloc
  rcases retsRealloc with _ | ⟨vPtr, _ | _⟩
  · exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
  · rcases vPtr with ⟨w, newPtr⟩ | _ | _
    · cases w with
      | w64 =>
          dsimp only [reallocV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, List.map,
            List.reverse, List.reverseAux, List.cons_append, List.nil_append]
          simp only [hmul_toNat]
          rw [sepConj_comm (ptsToUninit outPtr 24), sepConj_assoc]
          refine pure_sepConj_elim_left fun ⟨hptr_ne, hptr_al, hptr_va, hptr_64⟩ => ?_
          refine wpOps_pure_const ?_
          refine wpOps_pure_cmp64 newPtr 0#64 true rfl rfl (bne_iff_ne.mpr hptr_ne) ?_
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
          refine wpTerm_condBr_true_erased rfl ?_
          dsimp only [envGetList, envGet, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, List.map]
          rw [hx0]
          refine Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 24 ∗ _)
            (finishGrow3std_epilogue_wp ?_)
          rw [hmul_eq]
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (Entails.of_eq (emp_sepConj _).symm)
          exact pure_sepConj_intro_left ⟨hptr_ne, hptr_al, hptr_va, hptr_64⟩ (by sep_perm)
      | _ => dsimp only [reallocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
    · dsimp only [reallocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
    · dsimp only [reallocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
  · dsimp only [reallocV4]
    rcases vPtr with ⟨w, _⟩ | _ | _
    · cases w <;> exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
    · exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
    · exact Entails.trans (sepConj_elim_right _ _) (false_elim _)

@[fn_spec "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std"]
theorem finish_grow_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (outPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hsym :
      pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std" =
        pl.atomAddr
          rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_shim :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x68 = none)
    (hven_alloc :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x74 = none)
    (hshim :
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
        ctx rustNoAllocShimSpec)
    (halloc :
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
        ctx (rdlAllocSpec m.Heap m.Block physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std")
      ctx
      (finishGrowFreshSpec m.Heap m.Block outPtr physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  exact finish_grow_fresh_atom_ok m outPtr physAvail slotsAvail allocStackNeed
    hcode hven_shim hven_alloc hshim halloc

@[fn_spec "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std"]
theorem finish_grow_realloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (physAvail slotsAvail reallocStackNeed : Nat)
    (hsym :
      pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std" =
        pl.atomAddr
          rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom pl)
    (hven_realloc :
      pl.veneerAt
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3stdAtom.id
        0x58 = none)
    (hrealloc :
      ∀ oldReq : Nat,
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
          ctx (rdlReallocGrowSpec m.Heap m.Block oldPtr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growCsiKaSbYLw9fL_3std")
      ctx
      (finishGrowReallocSpec m.Heap m.Block outPtr oldPtr bs physAvail slotsAvail reallocStackNeed) := by
  rw [hsym]
  exact finish_grow_realloc_atom_ok m outPtr oldPtr bs physAvail slotsAvail reallocStackNeed
    hcode hven_realloc hrealloc

end VerifiedLibraries.RustStd
end
