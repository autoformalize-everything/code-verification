/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecHelpersPure
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveAllocV4

/-!
# Pool-Polymorphic `liballoc` `RawVecInner::{finish_grow, do_reserve_and_handle}` (`VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveAlloc`)

Verifies the `u8`-specialized (`elemSize = 1`, `elemAlign = 1`, `minCap = 8`) `liballoc`
`RawVecInner` helpers over arbitrary pool-polymorphic `RawVecPoolOps B onExit pl`:
1. `liballoc` `RawVecInner::finish_grow` (`168` B, `rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom`)
   on fresh (`old_cap = 0`) and realloc (`1 ≤ old_cap`) paths;
2. `liballoc` 3-argument `RawVecInner::do_reserve_and_handle` (`120` B,
   `rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom`)
   on fresh, realloc, and unified `RustRawVecAt` contracts;
3. `@[fn_spec]` symbol exports via `#derive_fn_specs`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-! ## 1. Pool-Polymorphic `liballoc` `RawVecInner::finish_grow` (`168` B) -/

/-- Pool-polymorphic fresh-allocation (`old_cap = 0`) contract for `liballoc`'s `u8`-specialized
    `finish_grow` (`168` B: `x0 = outPtr`, `x1 = 0#64`, `x3 = new_cap`, implicit `align = 1`). -/
@[expose] def allocFinishGrowFreshPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canAlloc : Nat → Nat → Prop)
    (outPtr : BitVec 64) (allocStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + allocStackNeed
  pre := fun rb =>
    let newReq := rb.x3.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 = 0#64 ∧
      1 ≤ newReq ∧
      newReq ≤ 2 ^ 62 ∧
      canAlloc newReq 1⌝ ∗
    ptsToUninit outPtr 24 ∗
    heapIn
  post := fun rb rb' =>
    let newReq := rb.x3.toNat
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
    heapOut newReq

#derive_abi_frames allocFinishGrowFreshPoolSpec

/-- Pool-polymorphic reallocation growth (`old_cap > 0`) contract for `liballoc`'s `u8`-specialized
    `finish_grow` (`168` B: `x0 = outPtr`, `x1 = old_cap ≠ 0`, `x2 = oldPtr`, `x3 = new_cap`,
    implicit `align = 1`). -/
@[expose] def allocFinishGrowReallocPoolSpec (heapIn : SepProp) (heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canRealloc : Nat → Nat → Nat → Prop)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8)) (reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + reallocStackNeed
  pre := fun rb =>
    let oldReq := rb.x1.toNat
    let newReq := rb.x3.toNat
    ⌜rb.x0 = outPtr ∧
      outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      rb.x1 ≠ 0#64 ∧
      rb.x2 = oldPtr ∧
      oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧
      1 ≤ oldReq ∧
      oldReq ≤ newReq ∧
      newReq ≤ 2 ^ 62 ∧
      canRealloc oldReq newReq 1⌝ ∗
    ptsToUninit outPtr 24 ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block oldPtr oldReq ∗
    heapIn
  post := fun rb rb' =>
    let oldReq := rb.x1.toNat
    let newReq := rb.x3.toNat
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
    heapOut oldReq newReq

#derive_abi_frames allocFinishGrowReallocPoolSpec

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rustAllocPoolSpec_frameX16 rustAllocPoolSpec_frameX30
  rustReallocPoolSpec_frameX16 rustReallocPoolSpec_frameX30
  allocFinishGrowFreshPoolSpec_frameX16 allocFinishGrowFreshPoolSpec_frameX30
  allocFinishGrowReallocPoolSpec_frameX16 allocFinishGrowReallocPoolSpec_frameX30

private theorem reaches_contradict_false_alloc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

private theorem reaches_pure_4th_alloc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest))
    (Reaches.pure_left hk)

private theorem bv64_getLsbD63_false_of_le_pow62 {x : BitVec 64} (hx : x.toNat ≤ 2 ^ 62) :
    x.getLsbD 63 = false := by
  have hlt : x.toNat < 2 ^ 63 := by omega
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : x.toNat / 2 ^ 63 = 0 := Nat.div_eq_of_lt hlt
  rw [hdiv]; rfl

private theorem bv64_ofNat_toNat_eq (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by
  exact BitVec.eq_of_toNat_eq (by simp)

private theorem sp_out_no_wrap_alloc {sp : BitVec 64}
    (hsp : 64 ≤ sp.toNat) :
    (sp - 64#64 + 8#64).toNat + 24 ≤ 2 ^ 64 := by
  bv_omega

private theorem ptsToUninit_split_24_8_8_8 (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)
  have h16 : (p + 8#64) + 8#64 = p + 16#64 := by bv_omega
  rw [h16] at h2
  simpa [h2] using h1

private theorem reclaim_out24 (p a b c : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ ptsToU64 (p + 16#64) .full c) ⊢
      |==> ptsToUninit p 24 := by
  rw [ptsToUninit_split_24_8_8_8 p]
  have h1 : ptsToU64 p .full a ⊢ |==> ptsToUninit p 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full p (leBytes64 a)
  have h2 : ptsToU64 (p + 8#64) .full b ⊢ |==> ptsToUninit (p + 8#64) 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (p + 8#64) (leBytes64 b)
  have h3 : ptsToU64 (p + 16#64) .full c ⊢ |==> ptsToUninit (p + 16#64) 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (p + 16#64) (leBytes64 c)
  refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 h3)) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  exact bupd_sepConj _ _

private theorem bv64_and_sign_eq_zero_of_le_pow62 {x : BitVec 64} (hx : x.toNat ≤ 2 ^ 62) :
    (x &&& 0x8000000000000000#64 != 0#64) = false := by
  have h0 : x &&& 0x8000000000000000#64 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h63 : i = 63
    · subst h63
      have : x.getLsbD 63 = false := by
        rw [BitVec.getLsbD_eq_getElem (by omega)]
        simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
        omega
      rw [this]; rfl
    · have : (0x8000000000000000#64 : BitVec 64).getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi]
        simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hi63 : i < 63 := by omega
        have hd : 2 ^ 63 / 2 ^ i = 2 ^ (63 - i) := by
          rw [Nat.pow_div (by omega) (by decide)]
        have hmod : (2 ^ (63 - i)) % 2 = 0 := by
          have : 63 - i = (62 - i) + 1 := by omega
          rw [this, Nat.pow_succ]; omega
        rw [show (9223372036854775808 : Nat) = 2 ^ 63 from rfl, hd, hmod]
      rw [this, Bool.and_false]
  rw [h0]; rfl

private def evalPureOps (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tls : BitVec 64) :
    List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId) →
      List ProofLib.V4.Val → List ProofLib.V4.Val
  | [], env => env
  | (pop, args) :: rest, env =>
      evalPureOps symAddr ab tls rest
        (ProofLib.V4.evalCorePureOp symAddr ab tls pop (ProofLib.V4.envGetList env args) :: env)

private theorem evalPureOps_nil (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tls : BitVec 64) (env : List ProofLib.V4.Val) :
    evalPureOps symAddr ab tls [] env = env := rfl

private theorem evalPureOps_step (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tls : BitVec 64)
    (pop : ProofLib.V4.CorePureOp) (args : List ProofLib.V4.VarId)
    (rest : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId)) (env : List ProofLib.V4.Val) :
    evalPureOps symAddr ab tls ((pop, args) :: rest) env =
      evalPureOps symAddr ab tls rest
        (ProofLib.V4.evalCorePureOp symAddr ab tls pop (ProofLib.V4.envGetList env args) :: env) := rfl

private def splitPureOps : List ProofLib.V4.Op →
    List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId) × List ProofLib.V4.Op
  | .pure pop args :: rest =>
      match splitPureOps rest with
      | (ps, tl) => ((pop, args) :: ps, tl)
  | ops => ([], ops)

private theorem wpOps_skipPure {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops : List ProofLib.V4.Op}
    {pures : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId)}
    {rest : List ProofLib.V4.Op} {env : List ProofLib.V4.Val}
    {k : List ProofLib.V4.Val → SepProp} {P : SepProp}
    (hSplit : splitPureOps ops = (pures, rest))
    (hCont : ∀ env', env' = evalPureOps envCtx.symAddr ab cfg.tlsBase pures env →
      P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :
    P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  induction ops generalizing pures env with
  | nil =>
      simp only [splitPureOps, Prod.mk.injEq] at hSplit
      rcases hSplit with ⟨rfl, rfl⟩
      exact hCont env rfl
  | cons op tl ih =>
      cases op with
      | pure pop args =>
          simp only [splitPureOps] at hSplit
          rcases hTl : splitPureOps tl with ⟨ps', rest'⟩
          rw [hTl] at hSplit
          injection hSplit with hp hr
          subst hp; subst hr
          exact ProofLib.V4.Tactics.wpOps_pure_erased_step ProofLib.Arm64.V4.arm64V4Arch
            envCtx cfg ab onExit (ih hTl (fun env' h => hCont env' h))
      | _ =>
          simp only [splitPureOps, Prod.mk.injEq] at hSplit
          rcases hSplit with ⟨rfl, rfl⟩
          exact hCont env rfl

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

private theorem wpOps_cons_load_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : ProofLib.V4.MemW) (addrVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp) (F : SepProp)
    (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hRest : (F ∗ ptsTo addr dq bs) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest
        (ProofLib.V4.Val.decodeLE w bs :: env) k) :
    (ptsTo addr dq bs ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.load w addrVar :: rest) env k := by
  refine Entails.trans (sepConj_mono_left F (ProofLib.Arm64.V4.Bridges.shallow_ptsTo_noWrap (addr := addr) (dq := dq) (bs := bs))) ?_
  refine Entails.trans (by sep_perm : (⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr dq bs) ∗ F ⊢
      ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ (ptsTo addr dq bs ∗ F)) ?_
  refine pure_sepConj_elim_left fun hNoWrap => ?_
  let st := memStateSingleImmut dq addr bs
  rw [← memStateSingleImmut_interp_eq dq addr bs]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0)
    rfl hNoWrap (memStateSingleImmut_wellSized dq addr bs) (by rw [hAddr]; simp) (by simp [hLen]) ?_
  rw [memStateSingleImmut_interp_eq]
  have hVal : st.loadVal w ⟨0, 0, w.bytes⟩ = ProofLib.V4.Val.decodeLE w bs := by
    simp only [st, ProofLib.V4.Shallow.MemState.loadVal, ProofLib.V4.Shallow.MemState.readSlice,
      memStateSingleImmut, memStateOfEntries, List.getElem?_cons_zero, List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq hLen)]
  rw [hVal]
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest

private theorem wpOps_cons_store_full_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : ProofLib.V4.MemW) (addrVar valVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp) (F : SepProp)
    (addr : BitVec 64) (oldBs : List (BitVec 8))
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = addr)
    (hLen : oldBs.length = w.bytes)
    (hRest : (F ∗ ptsTo addr .full (ProofLib.V4.Val.encodeLE w (ProofLib.V4.envGet env valVar))) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full oldBs ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.store w addrVar valVar :: rest) env k := by
  refine Entails.trans (sepConj_mono_left F (ProofLib.Arm64.V4.Bridges.shallow_ptsTo_noWrap (addr := addr) (dq := .full) (bs := oldBs))) ?_
  refine Entails.trans (by sep_perm : (⌜addr.toNat + oldBs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr .full oldBs) ∗ F ⊢
      ⌜addr.toNat + oldBs.length ≤ 2 ^ 64⌝ ∗ (ptsTo addr .full oldBs ∗ F)) ?_
  refine pure_sepConj_elim_left fun hNoWrap => ?_
  let st := memStateSingleMut addr oldBs
  rw [← memStateSingleMut_interp_eq addr oldBs]
  refine wpOps_cons_store_shallow_off_erased (st := st) (oid := 0) (off := 0)
    rfl rfl hNoWrap (memStateSingleMut_wellSized addr oldBs) (by rw [hAddr]; simp) (by simp [hLen]) ?_
  have hNew : ProofLib.V4.Shallow.interp (L := ProofLib.Arm64.V4.arm64V4Arch.logic)
      (st.storeVal w ⟨0, 0, w.bytes⟩ (ProofLib.V4.envGet env valVar)) =
      ptsTo addr .full (ProofLib.V4.Val.encodeLE w (ProofLib.V4.envGet env valVar)) := by
    change (ptsTo addr .full (List.take 0 oldBs ++
      ProofLib.V4.Val.encodeLE w (ProofLib.V4.envGet env valVar) ++
      List.drop (0 + w.bytes) oldBs) ∗ emp) = _
    simp only [List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_nil_of_le (Nat.le_of_eq hLen), List.append_nil, sepConj_emp]
  rw [hNew]
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest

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

private theorem finishGrowB7_block9_wp
    {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post tailPost : List ProofLib.V4.Val → SepProp}
    (outPtr newCapBv newPtr : BitVec 64) (R : SepProp)
    (hPost : (ptsToU64 outPtr .full 0#64 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗
        ptsToU64 (outPtr + 16#64) .full newCapBv ∗ R) ⊢ post [.int .w64 newPtr]) :
    (ptsToUninit outPtr 24 ∗ R) ⊢
      ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
        AllocV4.finishGrowB7_l2 ab post tailPost onExit 9
        [.int .w64 newPtr, .int .w64 newCapBv, .int .w64 outPtr] := by
  open ProofLib.V4 ProofLib.Arm64.V4 in
  rw [ptsToUninit_split_24_8_8_8 outPtr]
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 9 _ _ rfl _ ?_
  refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env0 hEnv0 => ?_
  refine Entails.trans
    (by sep_perm : _ ⊢ ptsToUninit (outPtr + 8#64) 8 ∗
      (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 16#64) 8 ∗ R)) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 4 _ env0 _ _ (outPtr + 8#64)
    (by subst hEnv0; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
      List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
  have hv1 : Val.encodeLE .w64 (envGet env0 4) = leBytes64 newPtr := by
    subst hEnv0; simp [evalPureOps, evalCorePureOp, envGet, List.reverse, List.reverseAux,
      List.getD, Val.encodeLE]
  rw [hv1]
  refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env1 hEnv1 => ?_
  refine Entails.trans
    (by sep_perm : _ ⊢ ptsToUninit (outPtr + 16#64) 8 ∗
      (ptsToUninit outPtr 8 ∗ ptsToU64 (outPtr + 8#64) .full newPtr ∗ R)) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 5 _ env1 _ _ (outPtr + 16#64)
    (by subst hEnv1; subst hEnv0; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt,
      envGet, List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
  have hv2 : Val.encodeLE .w64 (envGet env1 5) = leBytes64 newCapBv := by
    subst hEnv1; subst hEnv0; simp [evalPureOps, evalCorePureOp, envGet, List.reverse,
      List.reverseAux, List.getD, Val.encodeLE]
  rw [hv2]
  refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env2 hEnv2 => ?_
  refine Entails.trans
    (by sep_perm : _ ⊢ ptsToUninit outPtr 8 ∗
      (ptsToU64 (outPtr + 8#64) .full newPtr ∗ ptsToU64 (outPtr + 16#64) .full newCapBv ∗ R)) ?_
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 5 0 _ env2 _ _ outPtr
    (by subst hEnv2; subst hEnv1; subst hEnv0; simp [evalPureOps, evalCorePureOp, envGet,
      List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
  have hv3 : Val.encodeLE .w64 (envGet env2 0) = leBytes64 0#64 := by
    subst hEnv2; subst hEnv1; subst hEnv0; simp [evalPureOps, evalCorePureOp, envGet,
      List.reverse, List.reverseAux, List.getD, Val.encodeLE]
  rw [hv3]
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  have hret : envGetList env2 [7] = [.int .w64 newPtr] := by
    subst hEnv2; subst hEnv1; subst hEnv0; simp [evalPureOps, evalCorePureOp, envGetList, envGet,
      List.reverse, List.reverseAux, List.getD]
  rw [hret]
  refine Entails.trans ?_ hPost
  have hpt : ptsTo outPtr .full (leBytes64 0#64) = ptsToU64 outPtr .full 0#64 := rfl
  rw [hpt]
  sep_perm

/-- Pool-polymorphic verification of `liballoc`'s `RawVecInner::finish_grow` (`168` B) on fresh
    allocations (`old_cap = 0`). -/
theorem alloc_finish_grow_fresh_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : Nat → Nat → Prop) (outPtr : BitVec 64) (allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x54 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x60 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocPoolSpec heapIn heapOut block canAlloc allocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id)
      ctx (allocFinishGrowFreshPoolSpec heapIn heapOut block canAlloc outPtr allocStackNeed) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.AllocV4 in
  let shimV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 0 0
      pre := fun args => match args with | [] => emp | _ => ⌜False⌝
      post := fun _ rets => match rets with | [] => emp | _ => ⌜False⌝ }
  let allocV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [v0, v1] =>
          match v0, v1 with
          | .int .w64 reqBv, .int .w64 alignBv =>
            ⌜1 ≤ reqBv.toNat ∧ reqBv.toNat ≤ 2 ^ 62 ∧ alignBv.toNat ≤ 16 ∧
              alignBv.toNat ≤ reqBv.toNat ∧ canAlloc reqBv.toNat alignBv.toNat⌝ ∗ heapIn
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [r0] =>
          match args, r0 with
          | [.int .w64 reqBv, .int .w64 _], .int .w64 ptr =>
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit ptr reqBv.toNat ∗ block ptr reqBv.toNat ∗ heapOut reqBv.toNat
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝ }
  let fgV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 4 1
      pre := fun args =>
        match args with
        | [v0, v1, v2, v3] =>
          match v0, v1, v2, v3 with
          | .int .w64 x0, .int .w64 x1, .int .w64 _, .int .w64 x3 =>
            ⌜x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ x1 = 0#64 ∧
              1 ≤ x3.toNat ∧ x3.toNat ≤ 2 ^ 62 ∧ canAlloc x3.toNat 1⌝ ∗
            ptsToUninit outPtr 24 ∗ heapIn
          | _, _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 _, .int .w64 _, .int .w64 _, .int .w64 x3], [.int .w64 newPtr] =>
            let newReq := x3.toNat
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
            ptsToU64 outPtr .full 0#64 ∗
            ptsToU64 (outPtr + 8#64) .full newPtr ∗
            ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
            ptsToUninit newPtr newReq ∗ block newPtr newReq ∗ heapOut newReq
        | _, _ => ⌜False⌝ }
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
  have hLower := finishGrowB7_lower_fresh_l2 (envCtx := envCtx) allocStackNeed
    hcode hven_shim hven_alloc
    (fun _ h => by rcases h with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ <;> cases h0)
    (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨h0, _, _⟩; exact hShimFn; cases h0)
    (fun _ h => by rcases h with ⟨h0, _, _⟩ | ⟨_, _, rfl⟩; cases h0; exact hAllocFn)
  refine abiCallOk_of_v4_noTpidr (v4Spec := fgV4)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hLower (fun args ab => ?_)
  dsimp only [fgV4, allocaRes, finishGrowB7_l2, wpFnTerm]
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · cases v0 with
    | int w0 x0 => cases w0 with
      | w64 =>
        cases v1 with
        | int w1 x1 => cases w1 with
          | w64 =>
            cases v2 with
            | int w2 x2 => cases w2 with
              | w64 =>
                cases v3 with
                | int w3 x3 => cases w3 with
                  | w64 =>
                    dsimp only
                    refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
                    refine pure_sepConj_elim_left fun ⟨hx0, hout_bnd, hx1, hnew1, hnew62, hcan⟩ => ?_
                    subst x0; subst hx1
                    -- Block 0
                    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
                    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env0 hEnv0 => ?_
                    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                    subst hEnv0
                    have hSign := bv64_and_sign_eq_zero_of_le_pow62 hnew62
                    simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt,
                      envGetList, envGet, List.reverse, List.reverseAux, List.getD,
                      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map,
                      Val.asBool, ↓reduceDIte, BitVec.zero_or, hSign, Bool.false_eq_true, ↓reduceIte]
                    -- Block 1
                    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
                    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env1 hEnv1 => ?_
                    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                    subst hEnv1
                    simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt,
                      envGetList, envGet, List.reverse, List.reverseAux, List.getD,
                      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map,
                      Val.asBool, ↓reduceDIte, BitVec.zero_or, beq_self_eq_true, ↓reduceIte]
                    -- Block 5
                    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 5 _ _ rfl _ ?_
                    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env5 hEnv5 => ?_
                    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                    subst hEnv5
                    have hx3_nz : (x3 == 0#64) = false := by
                      refine beq_eq_false_iff_ne.mpr fun h0 => ?_
                      have := congrArg BitVec.toNat h0
                      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
                    simp only [evalPureOps, evalCorePureOp, evalCmpPred, argAt, Val.asInt,
                      envGetList, envGet, List.reverse, List.reverseAux, List.getD,
                      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map,
                      Val.asBool, ↓reduceDIte, hx3_nz, Bool.false_eq_true, ↓reduceIte]
                    -- Block 6: call shim, call alloc, condBr to 9
                    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 6 _ _ rfl _ ?_
                    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
                    refine wpOps_cons_call_erased _ _ _ _ 1 (ccId_gpr 0 0) [] _ _ _ shimV4 _
                      (Or.inl ⟨rfl, rfl, rfl⟩) fun shimRets => ?_
                    rcases shimRets with _ | _
                    · dsimp only [shimV4]
                      refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
                      refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env6 hEnv6 => ?_
                      have hallocArgs : envGetList env6 [2, 0] = [.int .w64 x3, .int .w64 1#64] := by
                        subst hEnv6
                        simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList,
                          envGet, List.reverse, List.reverseAux, List.getD, BitVec.zero_or]
                      refine Entails.trans (Q := allocV4.pre (envGetList env6 [2, 0]) ∗ ptsToUninit outPtr 24)
                        (by
                          rw [hallocArgs]; dsimp only [allocV4]
                          refine Entails.trans (by sep_perm : _ ⊢ heapIn ∗ ptsToUninit outPtr 24) ?_
                          exact sepConj_mono_left _
                            (pure_sepConj_intro_left ⟨hnew1, hnew62, by decide, hnew1, hcan⟩ Entails.rfl)) ?_
                      refine wpOps_cons_call_erased _ _ _ _ 2 (ccId_gpr 2 1) [2, 0] _ env6 _ allocV4 _
                        (Or.inr ⟨rfl, rfl, rfl⟩) fun allocRets => ?_
                      rw [hallocArgs]
                      rcases allocRets with _ | ⟨ar0, _ | _⟩
                      · dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                      · cases ar0 with
                        | int arw newPtr => cases arw with
                          | w64 =>
                            dsimp only [allocV4]
                            refine Entails.trans (by sep_perm : _ ⊢
                              ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
                                newPtr.toNat + x3.toNat ≤ USER_VA_LIMIT ∧
                                newPtr.toNat + x3.toNat ≤ 2 ^ 64⌝ ∗
                              ptsToUninit outPtr 24 ∗
                              (ptsToUninit newPtr x3.toNat ∗ block newPtr x3.toNat ∗ heapOut x3.toNat)) ?_
                            refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_al, hptr_va, hptr_64⟩ => ?_
                            refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env6b hEnv6b => ?_
                            refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                            refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                            subst hEnv6b; subst hEnv6
                            have hptr_ne0 : (newPtr != 0#64) = true := bne_iff_ne.mpr hptr_nz
                            simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
                              Val.asInt, envGetList, envGet, List.reverse, List.reverseAux,
                              List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero,
                              List.getElem?_cons_succ, Option.getD_some, List.map, Val.asBool,
                              ↓reduceDIte, BitVec.zero_or, hptr_ne0, ↓reduceIte]
                            refine finishGrowB7_block9_wp outPtr x3 newPtr _ ?_
                            dsimp only [fgV4]
                            refine Entails.trans ?_ (Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
                            rw [bv64_ofNat_toNat_eq x3]
                            refine pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_va, hptr_64⟩ Entails.rfl
                          | _ => dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                        | _ => dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                      · dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                    · dsimp only [shimV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                  | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
                | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
              | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
            | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
          | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
        | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
      | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
    | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)

/-- Pool-polymorphic verification of `liballoc`'s `RawVecInner::finish_grow` (`168` B) on existing
    allocations (`old_cap > 0`). -/
theorem alloc_finish_grow_realloc_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canRealloc : Nat → Nat → Nat → Prop) (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x28 = none)
    (hrealloc : ∀ oldReq : Nat,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
        (rustReallocPoolSpec heapIn (heapOut oldReq) block oldPtr bs oldReq
          (canRealloc oldReq) reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id)
      ctx (allocFinishGrowReallocPoolSpec heapIn heapOut block canRealloc outPtr oldPtr bs
        reallocStackNeed) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.AllocV4 in
  intro rb cap hsp hcap
  let oldReq := rb.x1.toNat
  let reallocV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 4 1
      pre := fun args =>
        match args with
        | [v0, v1, v2, v3] =>
          match v0, v1, v2, v3 with
          | .int .w64 p, .int .w64 oldBv, .int .w64 alignBv, .int .w64 newBv =>
            ⌜p = oldPtr ∧ oldBv.toNat = oldReq ∧ oldPtr ≠ 0#64 ∧
              alignBv.toNat ≤ 16 ∧ alignBv.toNat ≤ newBv.toNat ∧
              bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ newBv.toNat ∧ newBv.toNat ≤ 2 ^ 62 ∧
              canRealloc oldReq newBv.toNat alignBv.toNat⌝ ∗
            ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            block oldPtr oldReq ∗ heapIn
          | _, _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [r0] =>
          match args, r0 with
          | [.int .w64 _, .int .w64 _, .int .w64 _, .int .w64 newBv], .int .w64 newPtr =>
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + newBv.toNat ≤ USER_VA_LIMIT ∧ newPtr.toNat + newBv.toNat ≤ 2 ^ 64⌝ ∗
            ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newBv.toNat - bs.length) ∗
            block newPtr newBv.toNat ∗ heapOut oldReq newBv.toNat
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec => sym = 0 ∧ ccId = ccId_gpr 4 1 ∧ spec = reallocV4
      callsInd := fun _ _ _ => False }
  have hReallocFn :
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 4 1 reallocStackNeed .sysv) reallocV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc4_1) (stackNeed := reallocStackNeed)
      (callConvToCallSig?_cc4_1 reallocStackNeed .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hrealloc oldReq)
  have hLower := finishGrowB7_lower_realloc_l2 (envCtx := envCtx) reallocStackNeed
    hcode hven_realloc (fun _ ⟨_, _, hEq⟩ => hEq ▸ hReallocFn)
    (fun _ ⟨h0, _, _⟩ => by cases h0) (fun _ ⟨h0, _, _⟩ => by cases h0)
  let postV4 : List Val → SepProp := fun rets =>
    match rets with
    | [.int .w64 newPtr] =>
        let newReq := rb.x3.toNat
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
        ptsToU64 outPtr .full 0#64 ∗
        ptsToU64 (outPtr + 8#64) .full newPtr ∗
        ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
        ptsTo newPtr .full bs ∗
        ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        block newPtr newReq ∗ heapOut oldReq newReq
    | _ => ⌜False⌝
  obtain ⟨ab, hReach⟩ := hLower 0#64 rb cap postV4 postV4 hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hReach)
  · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepImp_intro ?_
    dsimp only [allocFinishGrowReallocPoolSpec, allocaRes, finishGrowB7_l2, wpFnTerm]
    change (_ ∗ emp) ⊢ wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } finishGrowB7_l2 ab
      _ _ _ 0 [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3]
    refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
    refine pure_sepConj_elim_left fun
      ⟨hx0, hout_bnd, hx1_nz, hx2, hold_nz, hbs_le, hold1, hold_le, hnew62, hcan⟩ => ?_
    -- Block 0
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env0 hEnv0 => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    subst hEnv0
    have hSign := bv64_and_sign_eq_zero_of_le_pow62 hnew62
    simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt,
      envGetList, envGet, List.reverse, List.reverseAux, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.map, Val.asBool, ↓reduceDIte,
      BitVec.zero_or, hSign, Bool.false_eq_true, ↓reduceIte]
    -- Block 1
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env1 hEnv1 => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    subst hEnv1
    have hx1_eq0 : (rb.x1 == 0#64) = false := beq_eq_false_iff_ne.mpr hx1_nz
    simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt,
      envGetList, envGet, List.reverse, List.reverseAux, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.map, Val.asBool, ↓reduceDIte,
      BitVec.zero_or, hx1_eq0, Bool.false_eq_true, ↓reduceIte]
    -- Block 2: call realloc, condBr to 9
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 2 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env2 hEnv2 => ?_
    have hreArgs : envGetList env2 [4, 9, 2, 0] =
        [.int .w64 rb.x2, .int .w64 rb.x1, .int .w64 1#64, .int .w64 rb.x3] := by
      subst hEnv2
      simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet,
        List.reverse, List.reverseAux, List.getD, BitVec.zero_or]
    refine Entails.trans (Q := reallocV4.pre (envGetList env2 [4, 9, 2, 0]) ∗ ptsToUninit outPtr 24)
      (by
        rw [hreArgs]; dsimp only [reallocV4]
        refine Entails.trans
          (by sep_perm : _ ⊢
            (ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
              block oldPtr oldReq ∗ heapIn) ∗ ptsToUninit outPtr 24) ?_
        exact sepConj_mono_left _
          (pure_sepConj_intro_left ⟨hx2, rfl, hold_nz, by decide,
            by rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega,
            hbs_le, hold1, hold_le, hnew62, hcan⟩ Entails.rfl)) ?_
    refine wpOps_cons_call_erased _ _ _ _ 0 (ccId_gpr 4 1) [4, 9, 2, 0] _ env2 _ reallocV4 _
      ⟨rfl, rfl, rfl⟩ fun reRets => ?_
    rw [hreArgs]
    rcases reRets with _ | ⟨rr0, _ | _⟩
    · dsimp only [reallocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
    · cases rr0 with
      | int rrw newPtr => cases rrw with
        | w64 =>
          dsimp only [reallocV4]
          refine Entails.trans (by sep_perm : _ ⊢
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + rb.x3.toNat ≤ USER_VA_LIMIT ∧
              newPtr.toNat + rb.x3.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit outPtr 24 ∗
            (ptsTo newPtr .full bs ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (rb.x3.toNat - bs.length) ∗
              block newPtr rb.x3.toNat ∗ heapOut oldReq rb.x3.toNat)) ?_
          refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_al, hptr_va, hptr_64⟩ => ?_
          refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env2b hEnv2b => ?_
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
          refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
          subst hEnv2b; subst hEnv2
          have hptr_ne0 : (newPtr != 0#64) = true := bne_iff_ne.mpr hptr_nz
          simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt,
            envGetList, envGet, List.reverse, List.reverseAux, List.cons_append, List.nil_append,
            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
            List.map, Val.asBool, ↓reduceDIte, BitVec.zero_or, hptr_ne0, ↓reduceIte, hx0]
          refine finishGrowB7_block9_wp outPtr rb.x3 newPtr _ ?_
          refine Entails.trans ?_ (Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
          dsimp only [postV4]
          rw [bv64_ofNat_toNat_eq rb.x3]
          refine pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_va, hptr_64⟩ Entails.rfl
        | _ => dsimp only [reallocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
      | _ => dsimp only [reallocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
    · dsimp only [reallocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine sepOr_elim ?_ ?_ <;> exact Entails.rfl

/-! ## 2. Pool-Polymorphic `liballoc` 3-Arg `RawVecInner::do_reserve_and_handle` (`120` B) -/

/-- Pool-polymorphic initial-allocation (`oldCap = 0`) contract for `liballoc`'s 3-argument
    `u8`-specialized `RawVecInner::do_reserve_and_handle` (`120` B). -/
@[expose] def allocDoReserveFreshPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canAlloc : Nat → Nat → Prop)
    (selfPtr oldPtr : BitVec 64) (allocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + allocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      newCap ≤ 2 ^ 62 ∧
      canAlloc newCap 1⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    heapIn
  post := fun rb _rb' =>
    let newCap := Pure.rawVecGrowCap 0 (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ block newPtr newCap ∗
      heapOut newCap

#derive_abi_frames allocDoReserveFreshPoolSpec

/-- Pool-polymorphic growth (`1 ≤ oldCap`) contract for `liballoc`'s 3-argument
    `u8`-specialized `RawVecInner::do_reserve_and_handle` (`120` B). -/
@[expose] def allocDoReserveGrowPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canRealloc : Nat → Nat → Prop)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
    (reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 96 + reallocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldCap ∧
      newCap ≤ 2 ^ 62 ∧
      canRealloc newCap 1⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block oldPtr oldCap ∗
    heapIn
  post := fun rb _rb' =>
    let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗
      heapOut newCap

#derive_abi_frames allocDoReserveGrowPoolSpec

attribute [local simp]
  allocDoReserveFreshPoolSpec_frameX16 allocDoReserveFreshPoolSpec_frameX30
  allocDoReserveGrowPoolSpec_frameX16 allocDoReserveGrowPoolSpec_frameX30

private theorem rawVecGrowCap_eq_gen1 (oldCap req : Nat) :
    Pure.rawVecGrowCap oldCap req = Pure.rawVecGrowCapGen 1 oldCap req := by
  simp [Pure.rawVecGrowCap, Pure.rawVecGrowCapGen, Pure.MIN_NON_ZERO_CAP_U8,
    Pure.rawVecMinNonZeroCap]

private theorem v4_grow_cap_u8_eval {oldCap : Nat} {x1 x2 : BitVec 64}
    (hsum_lt : x1.toNat + x2.toNat < 2 ^ 64) (hdbl_lt : 2 * oldCap < 2 ^ 64) :
    let sum := x2 + x1
    let dbl := BitVec.ofNat 64 oldCap <<< 1#64
    let m1 := if dbl.ult sum then sum else dbl
    (if (8#64 : BitVec 64).ult m1 then m1 else 8#64) =
      BitVec.ofNat 64 (Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat)) := by
  have h := Pure.grow_cap_eval_u8 (oldCap := oldCap) (x1 := x1) (x2 := x2) hsum_lt hdbl_lt
  simpa [BitVec.ult, BitVec.lt_def, BitVec.shiftLeft_eq] using h

private theorem doReserveBa_wp_core
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {fgStackNeed : Nat}
    {fgSpec : BitVec 64 → ProofLib.V4.V4CallSpec SepProp}
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (extraPre : BitVec 64 → BitVec 64 → SepProp)
    (postOf : BitVec 64 → BitVec 64 → BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded AllocV4.doReserveBaAtom pl)
    (hven_fg : pl.veneerAt AllocV4.doReserveBaAtom.id 0x40 = none)
    (hfgFn : ∀ outPtr : BitVec 64,
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr AllocV4.finishGrowB7Atom.id)
        (ProofLib.Arm64.V4.V4CallSpec.toCallSpec
          (AtomSep.ABI.V2.CallSig.c 4 1 fgStackNeed .sysv) (fgSpec outPtr)))
    (hCapPre : ∀ (x1 x2 : BitVec 64),
      extraPre x1 x2 ⊢
        ⌜x1.toNat + x2.toNat < 2 ^ 64 ∧ 2 * oldCap < 2 ^ 64 ∧
          Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat) < 2 ^ 64⌝ ∗ extraPre x1 x2)
    (hFgPre : ∀ (ab0 x1 x2 : BitVec 64),
      ab0.toNat + 24 ≤ 2 ^ 64 →
      x1.toNat + x2.toNat < 2 ^ 64 →
      2 * oldCap < 2 ^ 64 →
      Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat) < 2 ^ 64 →
      (ptsToUninit ab0 24 ∗ extraPre x1 x2) ⊢
        (fgSpec ab0).pre
          [.int .w64 ab0, .int .w64 (BitVec.ofNat 64 oldCap), .int .w64 oldPtr,
           .int .w64 (BitVec.ofNat 64 (Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat)))])
    (hFgPost : ∀ (ab0 x1 x2 : BitVec 64) (rets : List ProofLib.V4.Val),
      Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat) < 2 ^ 64 →
      (fgSpec ab0).post
          [.int .w64 ab0, .int .w64 (BitVec.ofNat 64 oldCap), .int .w64 oldPtr,
           .int .w64 (BitVec.ofNat 64 (Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat)))] rets ⊢
        ∃ₛ newPtr : BitVec 64,
          ⌜rets = [.int .w64 newPtr]⌝ ∗
          ptsToU64 ab0 .full 0#64 ∗
          ptsToU64 (ab0 + 8#64) .full newPtr ∗
          ptsToU64 (ab0 + 16#64) .full
            (BitVec.ofNat 64 (Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat))) ∗
          postOf x1 x2 newPtr) :
    AbiCallOk onExit (pl.atomAddr AllocV4.doReserveBaAtom.id) ctx
      { stackNeed := 64 + fgStackNeed
        pre := fun rb =>
          ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          extraPre rb.x1 rb.x2
        post := fun rb _ =>
          let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
          ∃ₛ newPtr : BitVec 64,
            ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            postOf rb.x1 rb.x2 newPtr } := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.AllocV4 in
  intro rb cap hsp hcap
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        sym = 0 ∧ ccId = ccId_gpr 4 1 ∧ ∃ outPtr, spec = fgSpec outPtr
      callsInd := fun _ _ _ => False }
  have hLower := doReserveBa_lower_l2 (envCtx := envCtx) fgStackNeed hcode hven_fg
    (fun _ ⟨_, _, outPtr, hEq⟩ => hEq ▸ hfgFn outPtr)
  let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
  let newCapBv := BitVec.ofNat 64 newCap
  let postV4 : List Val → SepProp := fun rets =>
    match rets with
    | [] =>
        ∃ₛ newPtr : BitVec 64,
          ptsToU64 selfPtr .full newCapBv ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
          postOf rb.x1 rb.x2 newPtr
    | _ => ⌜False⌝
  obtain ⟨ab, hReach⟩ := hLower 0#64 rb cap postV4 postV4 hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hReach)
  · refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepImp_intro ?_
    dsimp only [allocaRes, allocaResAux, doReserveBa_l2, wpFnTerm]
    change ((⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
        ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ extraPre rb.x1 rb.x2) ∗
      (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp)) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } doReserveBa_l2 ab
        _ _ _ 0 [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2]
    refine Entails.trans
      (by sep_perm : _ ⊢
        ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
        ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗
        extraPre rb.x1 rb.x2 ∗ ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ ptsToUninit (ab 0) 24) ?_
    refine pure_sepConj_elim_left fun ⟨hx0, _⟩ => ?_
    refine pure_sepConj_elim_left fun hab0_bnd => ?_
    refine Entails.trans (sepConj_mono_left _ (hCapPre rb.x1 rb.x2)) ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜rb.x1.toNat + rb.x2.toNat < 2 ^ 64 ∧ 2 * oldCap < 2 ^ 64 ∧
        Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat) < 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
      ptsToUninit (ab 0) 24 ∗ extraPre rb.x1 rb.x2) ?_
    refine pure_sepConj_elim_left fun ⟨hsum_lt, hdbl_lt, hcap_lt⟩ => ?_
    -- Block 0
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env0 hEnv0 => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    subst hEnv0
    have hovf : decide (rb.x2.toNat + rb.x1.toNat ≥ 2 ^ 64) = false := by
      simp; omega
    simp only [evalPureOps, evalCorePureOp, evalBinOp, evalOvfPred, argAt, Val.asInt,
      envGetList, envGet, List.reverse, List.reverseAux, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.map, Val.asBool, ↓reduceDIte, hovf,
      Bool.false_eq_true, ↓reduceIte, hx0]
    -- Block 1: load oldCap, load oldPtr, compute newCap, call finish_grow, load tag, condBr
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
    refine wpOps_cons_load_erased _ _ _ _ .w64 1 _ _ _ _ selfPtr .full
      (leBytes64 (BitVec.ofNat 64 oldCap)) (by rfl) (by simp [leBytes64]) ?_
    have hdec1 : Val.decodeLE .w64 (leBytes64 (BitVec.ofNat 64 oldCap)) =
        .int .w64 (BitVec.ofNat 64 oldCap) := by simp [Val.decodeLE]
    rw [hdec1]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env1a hEnv1a => ?_
    refine Entails.trans
      (by sep_perm : _ ⊢ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
        (ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToUninit (ab 0) 24 ∗ extraPre rb.x1 rb.x2)) ?_
    refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env1a _ _ (selfPtr + 8#64) .full
      (leBytes64 oldPtr)
      (by subst hEnv1a; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
        List.reverse, List.reverseAux, List.getD, Val.as64]) (by simp [leBytes64]) ?_
    have hdec2 : Val.decodeLE .w64 (leBytes64 oldPtr) = .int .w64 oldPtr := by simp [Val.decodeLE]
    rw [hdec2]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env1b hEnv1b => ?_
    have hfgArgs :
        envGetList env1b [25, 31, 28, 2] =
          [.int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 oldCap), .int .w64 oldPtr, .int .w64 newCapBv] := by
      subst hEnv1b; subst hEnv1a
      simp only [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred,
        evalOvfPred, argAt, Val.asInt, Val.asBool, envGetList, envGet, List.reverse,
        List.reverseAux, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some, List.map, ↓reduceDIte, BitVec.zero_or]
      have h0 : BitVec.ofInt 64 0 = 0#64 := rfl
      have hsh : ((1#64 : BitVec 64).toNat % ProofLib.V4.W.w64.bits) = 1 := rfl
      have hsh2 : (BitVec.ofNat 64 oldCap <<< (1 : Nat)) = (BitVec.ofNat 64 oldCap <<< 1#64) := rfl
      rw [h0, BitVec.add_zero, hsh, hsh2]
      have hgrow := v4_grow_cap_u8_eval hsum_lt hdbl_lt
      dsimp only [newCapBv, newCap]
      rw [← hgrow]
      cases ((BitVec.ofNat 64 oldCap <<< 1#64).ult (rb.x2 + rb.x1)) <;>
        simp [Val.ty] <;>
        (cases (8#64 : BitVec 64).ult _ <;> simp)
    have hfg_pre_step := hFgPre (ab 0) rb.x1 rb.x2 hab0_bnd hsum_lt hdbl_lt hcap_lt
    refine Entails.trans (Q := (fgSpec (ab 0)).pre (envGetList env1b [25, 31, 28, 2]) ∗
        (ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr))
      (by
        rw [hfgArgs]
        have hpt1 : ptsTo (selfPtr + 8#64) .full (leBytes64 oldPtr) =
            ptsToU64 (selfPtr + 8#64) .full oldPtr := rfl
        rw [hpt1]
        refine Entails.trans
          (by sep_perm : _ ⊢ (ptsToUninit (ab 0) 24 ∗ extraPre rb.x1 rb.x2) ∗
            (ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr)) ?_
        exact sepConj_mono_left _ hfg_pre_step) ?_
    refine wpOps_cons_call_erased _ _ _ _ 0 (ccId_gpr 4 1) [25, 31, 28, 2] _ env1b _ (fgSpec (ab 0)) _
      ⟨rfl, rfl, ab 0, rfl⟩ fun fgRets => ?_
    rw [hfgArgs]
    refine Entails.trans (sepConj_mono_right _ (hFgPost (ab 0) rb.x1 rb.x2 fgRets hcap_lt)) ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_right _ _)) ?_
    refine sepExists_elim fun newPtr => ?_
    refine Entails.trans
      (by sep_perm : _ ⊢ ⌜fgRets = [.int .w64 newPtr]⌝ ∗
        (ptsToU64 (ab 0) .full 0#64 ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          ptsToU64 (ab 0 + 8#64) .full newPtr ∗
          ptsToU64 (ab 0 + 16#64) .full newCapBv ∗ postOf rb.x1 rb.x2 newPtr)) ?_
    refine pure_sepConj_elim_left fun hfgRetsEq => ?_
    subst hfgRetsEq
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env1c hEnv1c => ?_
    refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env1c _ _ (ab 0) .full (leBytes64 0#64)
      (by subst hEnv1c; simp [evalPureOps, evalCorePureOp, envGet, List.getD, Val.as64])
      (by simp [leBytes64]) ?_
    have hdec3 : Val.decodeLE .w64 (leBytes64 0#64) = .int .w64 0#64 := by simp [Val.decodeLE]
    rw [hdec3]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env1d hEnv1d => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    have hbrCond : (envGet env1d 0).asBool = false := by
      subst hEnv1d
      simp [evalPureOps, evalCorePureOp, evalCmpPred, argAt, Val.asInt, envGet, List.getD, Val.asBool]
    have hbrArgs : envGetList env1d [31, 7] = [.int .w64 selfPtr, .int .w64 newCapBv] := by
      subst hEnv1d; subst hEnv1c; subst hEnv1b; subst hEnv1a
      simp only [evalPureOps_step, evalPureOps_nil, evalCorePureOp, evalBinOp, evalCmpPred,
        evalOvfPred, argAt, Val.asInt, Val.asBool, envGetList, envGet, List.reverse,
        List.reverseAux, List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, List.map, ↓reduceDIte, BitVec.zero_or]
      have hsh : ((1#64 : BitVec 64).toNat % ProofLib.V4.W.w64.bits) = 1 := rfl
      have hsh2 : (BitVec.ofNat 64 oldCap <<< (1 : Nat)) = (BitVec.ofNat 64 oldCap <<< 1#64) := rfl
      rw [hsh, hsh2]
      have hgrow := v4_grow_cap_u8_eval hsum_lt hdbl_lt
      dsimp only [newCapBv, newCap]
      rw [← hgrow]
      cases ((BitVec.ofNat 64 oldCap <<< 1#64).ult (rb.x2 + rb.x1)) <;>
        simp [Val.ty] <;>
        (cases (8#64 : BitVec 64).ult _ <;> simp)
    simp only [hbrCond, Bool.false_eq_true, ↓reduceIte, hbrArgs]
    -- Block 2: load newPtr, store newCap & newPtr, ret []
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 2 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env2a hEnv2a => ?_
    refine Entails.trans
      (by sep_perm : _ ⊢ ptsToU64 (ab 0 + 8#64) .full newPtr ∗
        (ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          ptsToU64 (ab 0) .full 0#64 ∗
          ptsToU64 (ab 0 + 16#64) .full newCapBv ∗ postOf rb.x1 rb.x2 newPtr)) ?_
    refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env2a _ _ (ab 0 + 8#64) .full (leBytes64 newPtr)
      (by subst hEnv2a; simp [evalPureOps, evalCorePureOp, envGet, List.reverse, List.reverseAux,
        List.getD, Val.as64]) (by simp [leBytes64]) ?_
    have hdec4 : Val.decodeLE .w64 (leBytes64 newPtr) = .int .w64 newPtr := by simp [Val.decodeLE]
    rw [hdec4]
    refine Entails.trans
      (by sep_perm : _ ⊢ ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
        (ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full newPtr ∗
          ptsToU64 (ab 0 + 16#64) .full newCapBv ∗ postOf rb.x1 rb.x2 newPtr)) ?_
    refine wpOps_cons_store_full_erased _ _ _ _ .w64 3 2 _ _ _ _ selfPtr
      (leBytes64 (BitVec.ofNat 64 oldCap))
      (by subst hEnv2a; simp [evalPureOps, evalCorePureOp, envGet, List.reverse, List.reverseAux,
        List.getD, Val.as64]) (by simp [leBytes64]) ?_
    have hsv1 : Val.encodeLE .w64 (envGet (.int .w64 newPtr :: env2a) 2) = leBytes64 newCapBv := by
      subst hEnv2a; simp [evalPureOps, evalCorePureOp, envGet, List.reverse, List.reverseAux,
        List.getD, Val.encodeLE]
    rw [hsv1]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env2b hEnv2b => ?_
    refine Entails.trans
      (by sep_perm : _ ⊢ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
        (ptsToU64 selfPtr .full newCapBv ∗
          ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full newPtr ∗
          ptsToU64 (ab 0 + 16#64) .full newCapBv ∗ postOf rb.x1 rb.x2 newPtr)) ?_
    refine wpOps_cons_store_full_erased _ _ _ _ .w64 0 2 _ env2b _ _ (selfPtr + 8#64)
      (leBytes64 oldPtr)
      (by subst hEnv2b; subst hEnv2a; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt,
        Val.asInt, envGet, List.reverse, List.reverseAux, List.getD, Val.as64])
      (by simp [leBytes64]) ?_
    have hsv2 : Val.encodeLE .w64 (envGet env2b 2) = leBytes64 newPtr := by
      subst hEnv2b; subst hEnv2a; simp [evalPureOps, evalCorePureOp, envGet, List.reverse,
        List.reverseAux, List.getD, Val.encodeLE]
    rw [hsv2]
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    have hrecl := reclaim_out24 (ab 0) 0#64 newPtr newCapBv
    have hpt1 : ptsTo (selfPtr + 8#64) .full (leBytes64 newPtr) =
        ptsToU64 (selfPtr + 8#64) .full newPtr := rfl
    rw [hpt1]
    refine Entails.trans
      (by sep_perm : _ ⊢
        (ptsToU64 (ab 0) .full 0#64 ∗ ptsToU64 (ab 0 + 8#64) .full newPtr ∗
          ptsToU64 (ab 0 + 16#64) .full newCapBv) ∗
        (ptsToU64 selfPtr .full newCapBv ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
          postOf rb.x1 rb.x2 newPtr)) ?_
    refine Entails.trans (sepConj_mono_left _ hrecl) ?_
    refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
    refine sepConj_mono ?_ ?_
    · exact pure_sepConj_intro_left hab0_bnd (Entails.of_eq (sepConj_emp _).symm)
    · dsimp only [postV4, envGetList, List.map]
      exact sepExists_intro (fun p => ptsToU64 selfPtr .full newCapBv ∗
        ptsToU64 (selfPtr + 8#64) .full p ∗ postOf rb.x1 rb.x2 p) newPtr
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    refine sepOr_elim ?_ ?_ <;> exact Entails.rfl

/-- Pool-polymorphic verification of `liballoc`'s `RawVecInner::do_reserve_and_handle` (`120` B)
    on an empty `RawVecInner` (`oldCap = 0`). -/
theorem alloc_do_reserve_fresh_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : Nat → Nat → Prop) (selfPtr oldPtr : BitVec 64) (allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id
      0x40 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x54 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x60 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocPoolSpec heapIn heapOut block canAlloc allocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id)
      ctx (allocDoReserveFreshPoolSpec heapIn heapOut block canAlloc selfPtr oldPtr allocStackNeed) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.AllocV4 in
  let fgSpec : BitVec 64 → V4CallSpec SepProp := fun outPtr =>
    { cc := ccId_gpr 4 1
      pre := fun args =>
        match args with
        | [v0, v1, v2, v3] =>
          match v0, v1, v2, v3 with
          | .int .w64 x0, .int .w64 x1, .int .w64 _, .int .w64 x3 =>
            ⌜x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ x1 = 0#64 ∧
              1 ≤ x3.toNat ∧ x3.toNat ≤ 2 ^ 62 ∧ canAlloc x3.toNat 1⌝ ∗
            ptsToUninit outPtr 24 ∗ heapIn
          | _, _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [r0] =>
          match args, r0 with
          | [.int .w64 _, .int .w64 _, .int .w64 _, .int .w64 x3], .int .w64 newPtr =>
            let newReq := x3.toNat
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
            ptsToU64 outPtr .full 0#64 ∗
            ptsToU64 (outPtr + 8#64) .full newPtr ∗
            ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
            ptsToUninit newPtr newReq ∗ block newPtr newReq ∗ heapOut newReq
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝ }
  have hcore := doReserveBa_wp_core (fgStackNeed := 32 + allocStackNeed) (fgSpec := fgSpec)
    selfPtr oldPtr 0
    (fun x1 x2 =>
      let nc := Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat)
      ⌜nc ≤ 2 ^ 62 ∧ canAlloc nc 1⌝ ∗ heapIn)
    (fun x1 x2 newPtr =>
      let nc := Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat)
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + nc ≤ USER_VA_LIMIT ∧ newPtr.toNat + nc ≤ 2 ^ 64⌝ ∗
      ptsToUninit newPtr nc ∗ block newPtr nc ∗ heapOut nc)
    hcode hven_fg
    (fun outPtr =>
      fnSpecAt_of_abiCallOk_v4 (cc := cc4_1) (stackNeed := 32 + allocStackNeed)
        (callConvToCallSig?_cc4_1 (32 + allocStackNeed) .sysv) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (alloc_finish_grow_fresh_pool_atom_ok heapIn heapOut block canAlloc outPtr allocStackNeed
          hcode_fg hven_shim hven_alloc hshim halloc))
    (fun x1 x2 => by
      refine pure_sepConj_elim_left fun ⟨hreq62, hcan⟩ => ?_
      have hgen := rawVecGrowCap_eq_gen1 0 (x1.toNat + x2.toNat)
      have hsum : x1.toNat + x2.toNat < 2 ^ 64 :=
        Pure.req_sum_lt_pow64_of_growCap (elemSize := 1) (oldCap := 0) (by decide) (by omega)
      exact pure_sepConj_intro_left ⟨hsum, by decide, by omega⟩
        (pure_sepConj_intro_left ⟨hreq62, hcan⟩ Entails.rfl))
    (fun ab0 x1 x2 hab0 _ _ hcap_lt => by
      dsimp only [fgSpec]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat) ≤ 2 ^ 62 ∧
          canAlloc (Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat)) 1⌝ ∗
        ptsToUninit ab0 24 ∗ heapIn) ?_
      refine pure_sepConj_elim_left fun ⟨hreq62, hcan⟩ => ?_
      have hpos : 1 ≤ Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat) := by
        rw [rawVecGrowCap_eq_gen1]; exact Pure.rawVecGrowCapGen_pos 1 0 _
      have htn : (BitVec.ofNat 64 (Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat))).toNat =
          Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
      refine pure_sepConj_intro_left ?_ Entails.rfl
      rw [htn]; exact ⟨rfl, hab0, rfl, hpos, hreq62, hcan⟩)
    (fun ab0 x1 x2 rets hcap_lt => by
      have htn : (BitVec.ofNat 64 (Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat))).toNat =
          Pure.rawVecGrowCap 0 (x1.toNat + x2.toNat) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
      rcases rets with _ | ⟨r0, _ | _⟩
      · dsimp only [fgSpec]; exact false_elim _
      · cases r0 with
        | int rw newPtr => cases rw with
          | w64 =>
            dsimp only [fgSpec]
            rw [htn]
            refine Entails.trans ?_ (sepExists_intro _ newPtr)
            refine pure_sepConj_intro_left rfl ?_
            sep_perm
          | _ => dsimp only [fgSpec]; exact false_elim _
        | _ => dsimp only [fgSpec]; exact false_elim _
      · dsimp only [fgSpec]; exact false_elim _)
  refine AbiCallOk.conseq (by dsimp only [allocDoReserveFreshPoolSpec]; omega) (fun rb => ?_) (fun rb _ => ?_) hcore
  · dsimp only [allocDoReserveFreshPoolSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hself, h62, hcan⟩ => ?_
    refine pure_sepConj_intro_left ⟨hx0, hself⟩ ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    exact pure_sepConj_intro_left ⟨h62, hcan⟩ Entails.rfl
  · dsimp only [allocDoReserveFreshPoolSpec]
    refine sepExists_mono fun newPtr => ?_
    sep_perm

/-- Pool-polymorphic verification of `liballoc`'s `RawVecInner::do_reserve_and_handle` (`120` B)
    on a non-empty `RawVecInner` (`1 ≤ oldCap`). -/
theorem alloc_do_reserve_grow_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canRealloc : Nat → Nat → Nat → Prop) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id
      0x40 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x28 = none)
    (hrealloc : ∀ oldReq : Nat,
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
        (rustReallocPoolSpec heapIn (heapOut oldReq) block oldPtr bs oldReq
          (canRealloc oldReq) reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id)
      ctx (allocDoReserveGrowPoolSpec heapIn (heapOut oldCap) block
        (canRealloc oldCap) selfPtr oldPtr oldCap bs reallocStackNeed) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges VerifiedLibraries.RustStd.AllocV4 in
  let fgSpec : BitVec 64 → V4CallSpec SepProp := fun outPtr =>
    { cc := ccId_gpr 4 1
      pre := fun args =>
        match args with
        | [v0, v1, v2, v3] =>
          match v0, v1, v2, v3 with
          | .int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3 =>
            let oldReq := x1.toNat
            let newReq := x3.toNat
            ⌜x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ x1 ≠ 0#64 ∧
              x2 = oldPtr ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧
              oldReq ≤ newReq ∧ newReq ≤ 2 ^ 62 ∧ canRealloc oldReq newReq 1⌝ ∗
            ptsToUninit outPtr 24 ∗ ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            block oldPtr oldReq ∗ heapIn
          | _, _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [r0] =>
          match args, r0 with
          | [.int .w64 _, .int .w64 x1, .int .w64 _, .int .w64 x3], .int .w64 newPtr =>
            let oldReq := x1.toNat
            let newReq := x3.toNat
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
            ptsToU64 outPtr .full 0#64 ∗
            ptsToU64 (outPtr + 8#64) .full newPtr ∗
            ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newReq) ∗
            ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
            block newPtr newReq ∗ heapOut oldReq newReq
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝ }
  have hcore := doReserveBa_wp_core (fgStackNeed := 32 + reallocStackNeed) (fgSpec := fgSpec)
    selfPtr oldPtr oldCap
    (fun x1 x2 =>
      let nc := Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat)
      ⌜1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧ nc ≤ 2 ^ 62 ∧
        canRealloc oldCap nc 1⌝ ∗
      ptsTo oldPtr .full bs ∗
      ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
      block oldPtr oldCap ∗ heapIn)
    (fun x1 x2 newPtr =>
      let nc := Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat)
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + nc ≤ USER_VA_LIMIT ∧ newPtr.toNat + nc ≤ 2 ^ 64⌝ ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (nc - bs.length) ∗
      block newPtr nc ∗ heapOut oldCap nc)
    hcode hven_fg
    (fun outPtr =>
      fnSpecAt_of_abiCallOk_v4 (cc := cc4_1) (stackNeed := 32 + reallocStackNeed)
        (callConvToCallSig?_cc4_1 (32 + reallocStackNeed) .sysv) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
        (alloc_finish_grow_realloc_pool_atom_ok heapIn heapOut block canRealloc outPtr oldPtr bs
          reallocStackNeed hcode_fg hven_realloc hrealloc))
    (fun x1 x2 => by
      refine pure_sepConj_elim_left fun ⟨hold1, hnz, hbs, hreq62, hcan⟩ => ?_
      have hgen := rawVecGrowCap_eq_gen1 oldCap (x1.toNat + x2.toNat)
      have hsum : x1.toNat + x2.toNat < 2 ^ 64 :=
        Pure.req_sum_lt_pow64_of_growCap (elemSize := 1) (oldCap := oldCap) (by decide) (by omega)
      have hdbl : 2 * oldCap < 2 ^ 64 :=
        Pure.oldCap_dbl_lt_pow64_of_growCap (elemSize := 1) (oldCap := oldCap)
          (req := x1.toNat + x2.toNat) (by decide) (by omega)
      exact pure_sepConj_intro_left ⟨hsum, hdbl, by omega⟩
        (pure_sepConj_intro_left ⟨hold1, hnz, hbs, hreq62, hcan⟩ Entails.rfl))
    (fun ab0 x1 x2 hab0 _ hdbl hcap_lt => by
      dsimp only [fgSpec]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧
          Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat) ≤ 2 ^ 62 ∧
          canRealloc oldCap (Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat)) 1⌝ ∗
        ptsToUninit ab0 24 ∗ ptsTo oldPtr .full bs ∗
        ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
        block oldPtr oldCap ∗ heapIn) ?_
      refine pure_sepConj_elim_left fun ⟨hold1, hnz, hbs, hreq62, hcan⟩ => ?_
      have hold_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hcap_tn : (BitVec.ofNat 64 (Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat))).toNat =
          Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
      have hold_nz : BitVec.ofNat 64 oldCap ≠ 0#64 := fun h => by
        have hz : (BitVec.ofNat 64 oldCap).toNat = 0 := by rw [h]; rfl
        rw [hold_tn] at hz; omega
      have hold_le : oldCap ≤ Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat) := by
        rw [rawVecGrowCap_eq_gen1]; exact Nat.le_of_lt (Pure.rawVecGrowCapGen_gt_old 1 oldCap _)
      rw [hold_tn, hcap_tn]
      exact pure_sepConj_intro_left
        ⟨rfl, hab0, hold_nz, rfl, hnz, hbs, hold1, hold_le, hreq62, hcan⟩ Entails.rfl)
    (fun ab0 x1 x2 rets hcap_lt => by
      have hcap_tn : (BitVec.ofNat 64 (Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat))).toNat =
          Pure.rawVecGrowCap oldCap (x1.toNat + x2.toNat) := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap_lt]
      have hold_lt : oldCap < 2 ^ 64 := by
        have := Pure.rawVecGrowCapGen_gt_old 1 oldCap (x1.toNat + x2.toNat)
        rw [← rawVecGrowCap_eq_gen1] at this; omega
      have hold_tn : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt]
      rcases rets with _ | ⟨r0, _ | _⟩
      · dsimp only [fgSpec]; exact false_elim _
      · cases r0 with
        | int rw newPtr => cases rw with
          | w64 =>
            dsimp only [fgSpec]
            rw [hold_tn, hcap_tn]
            refine Entails.trans ?_ (sepExists_intro _ newPtr)
            refine pure_sepConj_intro_left rfl ?_
            sep_perm
          | _ => dsimp only [fgSpec]; exact false_elim _
        | _ => dsimp only [fgSpec]; exact false_elim _
      · dsimp only [fgSpec]; exact false_elim _)
  refine AbiCallOk.conseq (by dsimp only [allocDoReserveGrowPoolSpec]; omega) (fun rb => ?_) (fun rb _ => ?_) hcore
  · dsimp only [allocDoReserveGrowPoolSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hself, hold1, hnz, hbs, h62, hcan⟩ => ?_
    refine pure_sepConj_intro_left ⟨hx0, hself⟩ ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    exact pure_sepConj_intro_left ⟨hold1, hnz, hbs, h62, hcan⟩ Entails.rfl
  · dsimp only [allocDoReserveGrowPoolSpec]
    refine sepExists_mono fun newPtr => ?_
    sep_perm

/-! ## 3. Unified `RustRawVecAt` Pool Contract & `@[fn_spec]` Exports -/

/-- Unified pool-polymorphic 3-argument `RawVecInner::do_reserve_and_handle` (`u8`) contract over
    `RustRawVecAt ops.Block 1`, handling both `oldCap = 0` (fresh allocation) and `1 ≤ oldCap`
    (reallocation growth) uniformly for any `ops : RawVecPoolOps B onExit pl`. -/
@[expose] def allocDoReservePoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 96 + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧
      newCap ≤ maxReq ∧ newCap ≤ 2 ^ 62 ∧
      ops.CanGrow b 1 1 oldCap newCap⌝ ∗
    RustRawVecAt ops.Block 1 selfPtr oldCap oldPtr bs maxReq ∗
    ops.Heap b
  post := fun rb _rb' =>
    let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      RustRawVecAt ops.Block 1 selfPtr newCap newPtr bs maxReq ∗
      ops.Heap (ops.afterGrow b 1 oldCap newCap)

#derive_abi_frames allocDoReservePoolSpec

/-- Unified pool-polymorphic theorem for `liballoc`'s 3-arg `do_reserve_and_handle` (`120` B) over
    `RustRawVecAt ops.Block 1`, dispatching cleanly to fresh (`oldCap = 0`) vs realloc (`1 ≤ oldCap`). -/
theorem alloc_do_reserve_pool_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl)
    (hven_fg : pl.veneerAt
      rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id
      0x40 = none)
    (hven_realloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x28 = none)
    (hven_shim : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x54 = none)
    (hven_alloc : pl.veneerAt
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id 0x60 = none) :
    AbiCallOk onExit
      (pl.atomAddr
        rINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBaAtom.id)
      ctx (allocDoReservePoolSpec ops selfPtr oldPtr oldCap bs b maxReq) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [allocDoReservePoolSpec, RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow]
  refine reaches_pure_4th_alloc fun ⟨hx0, hmax, hreq62, hcan⟩ => ?_
  unfold RustRawVecAt
  refine Reaches.mono_pre
    (by sep_perm :
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp (96 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
        (⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          RustVecBufOwn ops.Block 1 oldCap oldPtr bs maxReq) ∗
        ops.Heap b ⊢
      ⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (96 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          RustVecBufOwn ops.Block 1 oldCap oldPtr bs maxReq ∗
          ops.Heap b)) ?_
  refine Reaches.pure_left fun ⟨hself_nz, hself_al, hself_bnd⟩ => ?_
  let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
  have hnew_pos : 0 < newCap := by
    dsimp only [newCap]; rw [rawVecGrowCap_eq_gen1]; exact Pure.rawVecGrowCapGen_pos 1 oldCap _
  by_cases hold_pos : 0 < oldCap
  · simp only [hold_pos, ↓reduceIte, Nat.one_mul] at hcan ⊢
    rw [RustVecBufOwn.pos_eq hold_pos]
    simp only [Nat.one_mul]
    refine Reaches.mono_pre
      (by sep_perm :
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp (96 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
          ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          (⌜bs.length ≤ oldCap ∧ oldCap ≤ maxReq ∧ oldPtr ≠ 0#64 ∧
            oldPtr.toNat < 2 ^ 63 ∧
            (0 < oldCap → oldPtr.toNat % 16 = 0 ∧
              oldPtr.toNat + oldCap ≤ USER_VA_LIMIT ∧
              oldPtr.toNat + oldCap ≤ 2 ^ 64)⌝ ∗
            ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
            ops.Block oldPtr oldCap) ∗
          ops.Heap b ⊢
        ⌜bs.length ≤ oldCap ∧ oldCap ≤ maxReq ∧ oldPtr ≠ 0#64 ∧
          oldPtr.toNat < 2 ^ 63 ∧
          (0 < oldCap → oldPtr.toNat % 16 = 0 ∧
            oldPtr.toNat + oldCap ≤ USER_VA_LIMIT ∧
            oldPtr.toNat + oldCap ≤ 2 ^ 64)⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (96 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
            ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
            ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
            ptsTo oldPtr .full bs ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
            ops.Block oldPtr oldCap ∗ ops.Heap b)) ?_
    refine Reaches.pure_left fun ⟨hbs_le, _, hold_nz, _, _⟩ => ?_
    have hcall := alloc_do_reserve_grow_pool_atom_ok (ops.Heap b)
      (fun oldReq newReq => ops.Heap (ops.afterRealloc b oldReq newReq))
      ops.Block (ops.CanRealloc b)
      selfPtr oldPtr oldCap bs ops.reallocStackNeed
      hcode hcode_fg hven_fg hven_realloc
      (fun oldReq => AbiCallOk.mono_ctx hops_ctx (ops.rust_realloc_ok oldPtr bs oldReq b))
      rb (96 + Nat.max ops.allocStackNeed ops.reallocStackNeed) hsp
      (Nat.add_le_add_left (Nat.le_max_right _ _) 96)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
    · dsimp only [allocDoReserveGrowPoolSpec]
      have hp : rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
          1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧
          newCap ≤ 2 ^ 62 ∧ ops.CanRealloc b oldCap newCap 1 :=
        ⟨hx0, hself_bnd, hold_pos, hold_nz, hbs_le, hreq62, hcan⟩
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hp Entails.rfl))))
      sep_perm
    · intro pc'
      dsimp only [allocDoReserveGrowPoolSpec]
      refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine sepExists_elim fun newPtr => ?_
      refine pure_sepConj_elim_left fun ⟨hnew_nz, hnew_al, hnew_va, hnew_bnd64⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      have hbs_le_new : bs.length ≤ newCap := by
        have hlt : oldCap < newCap := by
          dsimp only [newCap]; rw [rawVecGrowCap_eq_gen1]
          exact Pure.rawVecGrowCapGen_gt_old 1 oldCap _
        omega
      have hnew_lt63 : newPtr.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hnew_va
      rw [RustVecBufOwn.pos_eq hnew_pos]
      simp only [Nat.one_mul]
      refine Entails.trans
        (by sep_perm :
          ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
            ops.Block newPtr newCap ∗
            ops.Heap (ops.afterRealloc b oldCap newCap) ⊢
          (ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            (ptsTo newPtr .full bs ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
              ops.Block newPtr newCap)) ∗
            ops.Heap (ops.afterRealloc b oldCap newCap)) ?_
      refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨hself_nz, hself_al, hself_bnd⟩
        (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left
            ⟨hbs_le_new, hmax, hnew_nz, hnew_lt63, fun _ => ⟨hnew_al, hnew_va, hnew_bnd64⟩⟩
            Entails.rfl))))
  · obtain rfl : oldCap = 0 := by omega
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.one_mul] at hcan ⊢
    rw [RustVecBufOwn.zero_eq]
    refine Reaches.mono_pre
      (by sep_perm :
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp (96 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
          ptsToU64 selfPtr .full 0#64 ∗
          ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
          (⌜bs.length ≤ 0 ∧ 0 ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧
            (0 < 0 → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + 0 ≤ USER_VA_LIMIT ∧
              oldPtr.toNat + 0 ≤ 2 ^ 64)⌝ ∗ ⌜bs = []⌝) ∗
          ops.Heap b ⊢
        ⌜bs = []⌝ ∗
          (⌜bs.length ≤ 0 ∧ 0 ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧
            (0 < 0 → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + 0 ≤ USER_VA_LIMIT ∧
              oldPtr.toNat + 0 ≤ 2 ^ 64)⌝ ∗
            (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (96 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
              ptsToU64 selfPtr .full 0#64 ∗
              ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
              ops.Heap b))) ?_
    refine Reaches.pure_left fun hbs => Reaches.pure_left fun _ => ?_
    subst hbs
    have hcall := alloc_do_reserve_fresh_pool_atom_ok (ops.Heap b)
      (fun newReq => ops.Heap (ops.afterAlloc b newReq))
      ops.Block (ops.CanAlloc b)
      selfPtr oldPtr ops.allocStackNeed
      hcode hcode_fg hven_fg hven_shim hven_alloc
      (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
      (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b))
      rb (96 + Nat.max ops.allocStackNeed ops.reallocStackNeed) hsp
      (Nat.add_le_add_left (Nat.le_max_left _ _) 96)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
    · dsimp only [allocDoReserveFreshPoolSpec]
      have hp : rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
          newCap ≤ 2 ^ 62 ∧ ops.CanAlloc b newCap 1 :=
        ⟨hx0, hself_bnd, hreq62, hcan⟩
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left hp Entails.rfl))))
      sep_perm
    · intro pc'
      dsimp only [allocDoReserveFreshPoolSpec]
      refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine sepExists_elim fun newPtr => ?_
      refine pure_sepConj_elim_left fun ⟨hnew_nz, hnew_al, hnew_va, hnew_bnd64⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      have hnew_lt63 : newPtr.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hnew_va
      rw [RustVecBufOwn.pos_eq hnew_pos]
      simp only [Nat.one_mul, List.length_nil, Nat.sub_zero, ptsTo_nil, emp_sepConj, BitVec.add_zero]
      refine Entails.trans
        (by sep_perm :
          ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            ptsToUninit newPtr newCap ∗
            ops.Block newPtr newCap ∗
            ops.Heap (ops.afterAlloc b newCap) ⊢
          (ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
            ptsToU64 (selfPtr + 8#64) .full newPtr ∗
            (ptsToUninit newPtr newCap ∗
              ops.Block newPtr newCap)) ∗
            ops.Heap (ops.afterAlloc b newCap)) ?_
      refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨hself_nz, hself_al, hself_bnd⟩
        (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left
            ⟨Nat.zero_le _, hmax, hnew_nz, hnew_lt63, fun _ => ⟨hnew_al, hnew_va, hnew_bnd64⟩⟩
            Entails.rfl))))

#derive_fn_specs sym "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7_"
  from alloc_finish_grow_fresh_pool_atom_ok as alloc_finish_grow_fresh_pool_sym_ok

#derive_fn_specs sym "_RNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7_"
  from alloc_finish_grow_realloc_pool_atom_ok as alloc_finish_grow_realloc_pool_sym_ok

#derive_fn_specs sym "_RINvNvMs2_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB8_11RawVecInnerpE7reserve21do_reserve_and_handleNtNtBa_5alloc6GlobalEBa_"
  from alloc_do_reserve_pool_atom_ok as alloc_do_reserve_pool_sym_ok

end VerifiedLibraries.RustStd

end
