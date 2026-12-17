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
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShimsV4

/-!
# Rust Default Allocator Shims & Outlined Prologue Helpers (`VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims`)

Verifies 5 `RustStd` code atoms over the existential `MallocngIface`:
1. `_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc` (`__rdl_alloc`)
2. `_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc` (`__rdl_dealloc`)
3. `_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc` (`__rdl_realloc`)
4. `OUTLINED_FUNCTION_72` (compiler-outlined panic-location `adrp+add` helper)
5. `OUTLINED_FUNCTION_31` (compiler-outlined `OnceLock::initialize` -> `Once::call` tail-call shim)
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-! ## 1. `__rdl_alloc` -/

@[expose] def rdlAllocCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepProp :=
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl ∗ m.Ctx

instance instSepPersistentRdlAllocCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepPersistent (rdlAllocCtx pl m) := by
  unfold rdlAllocCtx
  infer_instance

/-- Non-OOM contract for `__rdl_alloc(size, align)` / `__rust_alloc(size, align)` on the
    `align ≤ 16 ∧ align ≤ size` fast path delegating to `malloc(size)`. -/
@[expose] def rdlAllocSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    let align := rb.x1.toNat
    ⌜1 ≤ req ∧
      req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      align ≤ 16 ∧
      align ≤ req ∧
      Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap (physAvail - Mallocng.Pure.mallocPhysCost req)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost req)

#derive_abi_frames rdlAllocSpec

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

theorem rdl_alloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id)
      (rdlAllocCtx pl m)
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.V4.Tactics VerifiedLibraries.RustStd.AllocV4 in
  have hm_ctx : rdlAllocCtx pl m ⊢ m.Ctx := sepConj_elim_right _ _
  have hcode : rdlAllocCtx pl m ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
    sepConj_elim_left _ _
  let mallocV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args =>
        match args with
        | [.int .w64 reqBv] =>
            let req := reqBv.toNat
            ⌜1 ≤ req ∧ req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
              Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
            m.Heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 reqBv], [.int .w64 ptr] =>
            let req := reqBv.toNat
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
            ptsToUninit ptr req ∗ m.Block ptr req ∗
            m.Heap (physAvail - Mallocng.Pure.mallocPhysCost req)
              (slotsAvail - Mallocng.Pure.mallocSlotsCost req)
        | _, _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec => sym = 0 ∧ ccId = ccId_gpr 1 1 ∧ spec = mallocV4
      callsInd := fun _ _ _ => False }
  have hMallocFn :
      rdlAllocCtx pl m ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "malloc")
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 1 m.mallocStackNeed .sysv) mallocV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := m.mallocStackNeed)
      (callConvToCallSig?_cc1_1 m.mallocStackNeed .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (m.malloc_ok_in_ctx hm_ctx physAvail slotsAvail)
  have hLower := rdlAlloc_lower_l2 (envCtx := envCtx) m.mallocStackNeed hcode hven
    (fun spec ⟨_, _, hEq⟩ => hEq ▸ hMallocFn)
  refine abiCallOk_of_v4_tpidrSplit (cc := cc2_1)
    (post := fun rb rets =>
      match rets with
      | [.int .w64 ptr] =>
          let req := rb.x0.toNat
          ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
            ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
          ptsToUninit ptr req ∗ m.Block ptr req ∗
          m.Heap (physAvail - Mallocng.Pure.mallocPhysCost req)
            (slotsAvail - Mallocng.Pure.mallocSlotsCost req)
      | _ => ⌜False⌝)
    (Nat.le_refl _)
    (fun rb => by
      dsimp only [rdlAllocSpec]
      refine Entails.trans (by sep_perm : _ ⊢ m.Heap physAvail slotsAvail ∗ _) ?_
      refine Entails.trans (exists_tpidrOwn_dup_frame (mallocng_heap_dup_tpidr m physAvail slotsAvail)) ?_
      exact sepExists_mono fun _ => by sep_perm)
    (fun _ _ _ => Entails.rfl)
    hLower
    (fun tp rb ab => ?_)
  dsimp only [rdlAllocSpec, allocaRes, rdlAlloc_l2, wpFnTerm]
  change ((⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
      Mallocng.Pure.mallocPhysCost rb.x0.toNat ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost rb.x0.toNat ≤ slotsAvail⌝ ∗
    m.Heap physAvail slotsAvail) ∗ emp) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } rdlAlloc_l2 ab _ _ _ 0
      [.int .w64 rb.x0, .int .w64 rb.x1]
  refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
  refine pure_sepConj_elim_left fun ⟨hreq1, hreqMax, halign16, halignReq, hphys, hslots⟩ => ?_
  have h16 : (16#64 : BitVec 64).ult rb.x1 = false := by
    rw [BitVec.ult]; simp; omega
  have hReq : rb.x0.ult rb.x1 = false := by
    rw [BitVec.ult]; simp; omega
  wp_erased_steps
  simp only [BitVec.zero_or]
  wp_erased_steps
  wp_erased_enter
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := mallocV4) (F := emp)
    ⟨rfl, rfl, rfl⟩ ?_ ?_
  · simp only [mallocV4, envGetList, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
      List.map, BitVec.zero_or]
    refine Entails.trans ?_ (Entails.of_eq (sepConj_emp _).symm)
    exact pure_sepConj_intro_left ⟨hreq1, hreqMax, hphys, hslots⟩ Entails.rfl
  · intro retVals
    rcases retVals with _ | ⟨v0, _ | _⟩
    · simp only [mallocV4, envGetList, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
        List.map]
      exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
    · cases v0 with
      | int w ptr =>
          cases w with
          | w64 =>
              simp only [mallocV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
                Option.getD_some, List.map, BitVec.zero_or]
              refine Entails.trans (sepConj_elim_left _ _) ?_
              refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _)
          | _ =>
              simp only [mallocV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
                Option.getD_some, List.map]
              exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
      | _ =>
          simp only [mallocV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
            Option.getD_some, List.map]
          exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
    · simp only [mallocV4, envGetList, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some,
        List.map]
      exact Entails.trans (sepConj_elim_left _ _) (false_elim _)

@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc"]
theorem rdl_alloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (hsym : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc" =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc")
      (rdlAllocCtx pl m)
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) := by
  rw [hsym]
  exact rdl_alloc_atom_ok m physAvail slotsAvail hven

/-! ## 2. `__rdl_dealloc` -/

@[expose] def rdlDeallocCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepProp :=
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl ∗ m.Ctx

instance instSepPersistentRdlDeallocCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepPersistent (rdlDeallocCtx pl m) := by
  unfold rdlDeallocCtx
  infer_instance

private theorem rdl_dealloc_v4_lift {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spec : AbiSpec)
    (preFn postFn : BitVec 64 → SepProp)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none)
    (hPreEq : ∀ rb : MachineRegs, spec.pre rb = preFn rb.x0)
    (hPostEq : ∀ rb rb' : MachineRegs, spec.post rb rb' = postFn rb.x0)
    (hPreSplit : ∀ x0 : BitVec 64, preFn x0 ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ preFn x0)
    (hFreeOk : AbiCallOk onExit (pl.symAddr "free") (rdlDeallocCtx pl m) spec) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
      (rdlDeallocCtx pl m) spec := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.V4.Tactics VerifiedLibraries.RustStd.AllocV4 in
  have hcode : rdlDeallocCtx pl m ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl :=
    sepConj_elim_left _ _
  let freeV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 0
      pre := fun args =>
        match args with
        | [.int .w64 ptr] => preFn ptr
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 ptr], [] => postFn ptr
        | _, _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId s => sym = 0 ∧ ccId = ccId_gpr 1 0 ∧ s = freeV4
      callsInd := fun _ _ _ => False }
  have hFreeFn :
      rdlDeallocCtx pl m ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "free")
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 0 spec.stackNeed .sysv) freeV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc1_0) (stackNeed := spec.stackNeed)
      (callConvToCallSig?_cc1_0 spec.stackNeed .sysv) (Nat.le_refl _)
      (fun rb => by rw [hPreEq rb]; exact Entails.rfl)
      (fun rb rb' => by rw [hPostEq rb rb']; exact Entails.rfl)
      hFreeOk
  have hLower := rdlDealloc_lower_l2 (envCtx := envCtx) spec.stackNeed hcode hven
    (fun s ⟨_, _, hEq⟩ => hEq ▸ hFreeFn)
  refine abiCallOk_of_v4_tpidrSplit (cc := cc1_0)
    (post := fun rb rets => match rets with | [] => postFn rb.x0 | _ => ⌜False⌝)
    (Nat.le_refl _)
    (fun rb => by rw [hPreEq rb]; exact hPreSplit rb.x0)
    (fun rb rb' _ => by rw [hPostEq rb rb']; exact Entails.rfl)
    hLower (fun tp rb ab => ?_)
  dsimp only [allocaRes, rdlDealloc_l2, wpFnTerm]
  change (spec.pre rb ∗ emp) ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } rdlDealloc_l2 ab _ _ _ 0 [.int .w64 rb.x0]
  refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
  wp_erased_enter
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := freeV4) (F := emp)
    ⟨rfl, rfl, rfl⟩ ?_ ?_
  · dsimp only [freeV4, envGetList, envGet, List.reverse, List.reverseAux, List.getD, List.map]
    rw [hPreEq rb]; exact Entails.of_eq (sepConj_emp _).symm
  · intro retVals
    cases retVals with
    | nil =>
        dsimp only [freeV4, envGetList, envGet, List.reverse, List.reverseAux, List.getD, List.map]
        refine Entails.trans (sepConj_elim_left _ _) ?_
        exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _)
    | cons _ _ =>
        dsimp only [freeV4, envGetList, envGet, List.reverse, List.reverseAux, List.getD, List.map]
        exact Entails.trans (sepConj_elim_left _ _) (false_elim _)

theorem rdl_dealloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (refund physAvail slotsAvail : Nat)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
      (rdlDeallocCtx pl m)
      (freeBudgetSpec m.Heap m.Block refund physAvail slotsAvail m.freeStackNeed) := by
  have hm_ctx : rdlDeallocCtx pl m ⊢ m.Ctx := sepConj_elim_right _ _
  refine rdl_dealloc_v4_lift m _
    (fun ptr =>
      m.Heap physAvail slotsAvail ∗
      ((⌜ptr = 0#64 ∧ refund = 0⌝) ∨ₛ
       (∃ₛ req, ⌜ptr ≠ 0#64 ∧ refund = Mallocng.Pure.freePhysRefund req⌝ ∗
         ptsToUninit ptr req ∗ m.Block ptr req)))
    (fun _ => m.Heap (physAvail + refund) slotsAvail)
    hven (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => exists_tpidrOwn_dup_frame (mallocng_heap_dup_tpidr m physAvail slotsAvail))
    (m.free_ok_in_ctx hm_ctx refund physAvail slotsAvail)

@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc"]
theorem rdl_dealloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (refund physAvail slotsAvail : Nat)
    (hsym : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc" =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc")
      (rdlDeallocCtx pl m)
      (freeBudgetSpec m.Heap m.Block refund physAvail slotsAvail m.freeStackNeed) := by
  rw [hsym]
  exact rdl_dealloc_atom_ok m refund physAvail slotsAvail hven

theorem rdl_dealloc_block_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hsym : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc" =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc")
      (rdlDeallocCtx pl m)
      (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed) := by
  rw [hsym]
  have hm_ctx : rdlDeallocCtx pl m ⊢ m.Ctx := sepConj_elim_right _ _
  refine rdl_dealloc_v4_lift m _
    (fun x0 => ⌜x0 = ptr ∧ ptr ≠ 0#64⌝ ∗ ptsToUninit ptr req ∗ m.Block ptr req ∗ m.Heap physAvail slotsAvail)
    (fun _ => m.Heap (physAvail + Mallocng.Pure.freePhysRefund req) slotsAvail)
    hven (fun _ => rfl) (fun _ _ => rfl)
    (fun _ => by
      refine Entails.trans (by sep_perm : _ ⊢ m.Heap physAvail slotsAvail ∗ _) ?_
      refine Entails.trans (exists_tpidrOwn_dup_frame (mallocng_heap_dup_tpidr m physAvail slotsAvail)) ?_
      exact sepExists_mono fun _ => by sep_perm)
    (m.free_block_ok_in_ctx hm_ctx ptr req physAvail slotsAvail)

/-! ## 3. `__rdl_realloc` -/

@[expose] def rdlReallocCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepProp :=
  CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl ∗ m.Ctx

instance instSepPersistentRdlReallocCtx {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepPersistent (rdlReallocCtx pl m) := by
  unfold rdlReallocCtx
  infer_instance

/-- Non-OOM growth contract for `__rdl_realloc(ptr, old_size, align, new_size)` /
    `__rust_realloc(ptr, old_size, align, new_size)` (`rb.x0 = ptr`, `rb.x2 = align`,
    `rb.x3 = new_size`) on the `align ≤ 16 ∧ align ≤ new_size` fast path delegating to
    `realloc(ptr, new_size)`. -/
@[expose] def rdlReallocGrowSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq : Nat)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let align := rb.x2.toNat
    let newReq := rb.x3.toNat
    ⌜rb.x0 = ptr ∧
      ptr ≠ 0#64 ∧
      align ≤ 16 ∧
      align ≤ newReq ∧
      bs.length ≤ oldReq ∧
      oldReq ≤ newReq ∧
      1 ≤ newReq ∧
      newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.reallocPhysCost newReq ≤ physAvail ∧
      Mallocng.Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    block ptr oldReq ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let newReq := rb.x3.toNat
    let newPtr := rb'.x0
    ⌜newPtr ≠ 0#64 ∧
      newPtr.toNat % 16 = 0 ∧
      newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧
      newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
    ptsTo newPtr .full bs ∗
    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
    block newPtr newReq ∗
    heap (physAvail - Mallocng.Pure.reallocPhysCost newReq + Mallocng.Pure.freePhysRefund oldReq)
      (slotsAvail - Mallocng.Pure.reallocSlotsCost newReq)

#derive_abi_frames rdlReallocGrowSpec

theorem rdl_realloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id)
      (rdlReallocCtx pl m)
      (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.V4.Tactics VerifiedLibraries.RustStd.AllocV4 in
  have hm_ctx : rdlReallocCtx pl m ⊢ m.Ctx := sepConj_elim_right _ _
  have hcode : rdlReallocCtx pl m ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl :=
    sepConj_elim_left _ _
  let reallocV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [.int .w64 p, .int .w64 newReqBv] =>
            let newReq := newReqBv.toNat
            ⌜p = ptr ∧ ptr ≠ 0#64 ∧
              bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
              1 ≤ newReq ∧ newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              Mallocng.Pure.reallocPhysCost newReq ≤ physAvail ∧
              Mallocng.Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
            ptsTo ptr .full bs ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            m.Block ptr oldReq ∗
            m.Heap physAvail slotsAvail
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 _, .int .w64 newReqBv], [.int .w64 newPtr] =>
            let newReq := newReqBv.toNat
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
            ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
            m.Block newPtr newReq ∗
            m.Heap (physAvail - Mallocng.Pure.reallocPhysCost newReq + Mallocng.Pure.freePhysRefund oldReq)
              (slotsAvail - Mallocng.Pure.reallocSlotsCost newReq)
        | _, _ => ⌜False⌝ }
  let rdlReallocV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 4 1
      pre := fun args =>
        match args with
        | [v0, v1, v2, v3] =>
          match v0, v1, v2, v3 with
          | .int .w64 p, .int .w64 _, .int .w64 alignBv, .int .w64 newReqBv =>
            let align := alignBv.toNat
            let newReq := newReqBv.toNat
            ⌜p = ptr ∧ ptr ≠ 0#64 ∧
              align ≤ 16 ∧ align ≤ newReq ∧
              bs.length ≤ oldReq ∧ oldReq ≤ newReq ∧
              1 ≤ newReq ∧ newReq ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              Mallocng.Pure.reallocPhysCost newReq ≤ physAvail ∧
              Mallocng.Pure.reallocSlotsCost newReq ≤ slotsAvail⌝ ∗
            ptsTo ptr .full bs ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
            m.Block ptr oldReq ∗
            m.Heap physAvail slotsAvail
          | _, _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 _, .int .w64 _, .int .w64 _, .int .w64 newReqBv], [.int .w64 newPtr] =>
            let newReq := newReqBv.toNat
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
            ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
            m.Block newPtr newReq ∗
            m.Heap (physAvail - Mallocng.Pure.reallocPhysCost newReq + Mallocng.Pure.freePhysRefund oldReq)
              (slotsAvail - Mallocng.Pure.reallocSlotsCost newReq)
        | _, _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec => sym = 0 ∧ ccId = ccId_gpr 2 1 ∧ spec = reallocV4
      callsInd := fun _ _ _ => False }
  have hReallocFn :
      rdlReallocCtx pl m ⊢
        AtomSep.ABI.V2.FnSpecAt onExit (pl.symAddr "realloc")
          (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 m.reallocStackNeed .sysv) reallocV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := m.reallocStackNeed)
      (callConvToCallSig?_cc2_1 m.reallocStackNeed .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
      (m.realloc_ok_in_ctx hm_ctx ptr bs oldReq physAvail slotsAvail)
  have hLower := rdlRealloc_lower_l2 (envCtx := envCtx) m.reallocStackNeed hcode hven
    (fun spec ⟨_, _, hEq⟩ => hEq ▸ hReallocFn)
  refine abiCallOk_of_v4_noTpidr (v4Spec := rdlReallocV4)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hLower (fun args ab => ?_)
  dsimp only [rdlReallocV4, allocaRes, rdlRealloc_l2, wpFnTerm]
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
                    refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
                    refine pure_sepConj_elim_left fun
                      ⟨hx0, hne, halign16, halignNew, hbsOld, holdNew, hnew1, hnewMax, hphys, hslots⟩ => ?_
                    have h16 : (16#64 : BitVec 64).ult x2 = false := by
                      rw [BitVec.ult]; simp; omega
                    have hReq : x3.ult x2 = false := by
                      rw [BitVec.ult]; simp; omega
                    wp_erased_steps
                    simp only [BitVec.zero_or]
                    wp_erased_steps
                    wp_erased_enter
                    wp_erased_pure
                    refine wpOps_nil_erased (A := arm64V4Arch) ?_
                    refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := reallocV4) (F := emp)
                      ⟨rfl, rfl, rfl⟩ ?_ ?_
                    · simp only [reallocV4, envGetList, envGet, List.getD,
                        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                        List.map, BitVec.zero_or]
                      refine Entails.trans ?_ (Entails.of_eq (sepConj_emp _).symm)
                      exact pure_sepConj_intro_left
                        ⟨hx0, hne, hbsOld, holdNew, hnew1, hnewMax, hphys, hslots⟩ Entails.rfl
                    · intro retVals
                      rcases retVals with _ | ⟨r0, _ | _⟩
                      · simp only [reallocV4, envGetList, envGet, List.getD,
                          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map]
                        exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
                      · cases r0 with
                        | int rw newPtr => cases rw with
                          | w64 =>
                            simp only [reallocV4, envGetList, envGet, List.getD,
                              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                              List.map, BitVec.zero_or]
                            refine Entails.trans (sepConj_elim_left _ _) ?_
                            exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _)
                          | _ =>
                            simp only [reallocV4, envGetList, envGet, List.getD,
                              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                              List.map]
                            exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
                        | _ =>
                          simp only [reallocV4, envGetList, envGet, List.getD,
                            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                            List.map]
                          exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
                      · simp only [reallocV4, envGetList, envGet, List.getD,
                          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map]
                        exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
                  | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
                | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
              | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
            | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
          | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
        | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
      | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
    | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)

@[fn_spec "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc"]
theorem rdl_realloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat)
    (hsym : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc" =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc")
      (rdlReallocCtx pl m)
      (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) := by
  rw [hsym]
  exact rdl_realloc_atom_ok m ptr bs oldReq physAvail slotsAvail hven

/-! ## 4. `OUTLINED_FUNCTION_72` -/

/-- Compiler-outlined helper `OUTLINED_FUNCTION_72`: loads the panic-location `.rodata` pointer
    `pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_5AtomId` into `x4` while preserving all
    other caller-saved general-purpose registers (`x0..x3`, `x5..x15`, `x17`, `x18`). -/
@[expose] def outlinedFunction72Spec (pl : LinkPlacement) : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' =>
    ⌜rb'.x0 = rb.x0 ∧
      rb'.x1 = rb.x1 ∧
      rb'.x2 = rb.x2 ∧
      rb'.x3 = rb.x3 ∧
      rb'.x4 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_5AtomId ∧
      rb'.x5 = rb.x5 ∧
      rb'.x6 = rb.x6 ∧
      rb'.x7 = rb.x7 ∧
      rb'.x8 = rb.x8 ∧
      rb'.x9 = rb.x9 ∧
      rb'.x10 = rb.x10 ∧
      rb'.x11 = rb.x11 ∧
      rb'.x12 = rb.x12 ∧
      rb'.x13 = rb.x13 ∧
      rb'.x14 = rb.x14 ∧
      rb'.x15 = rb.x15 ∧
      rb'.x17 = rb.x17 ∧
      rb'.x18 = rb.x18⌝

#derive_abi_frames outlinedFunction72Spec

theorem outlined_function_72_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr oUTLINED_FUNCTION_72Atom.id)
      (CodeAtomLoaded oUTLINED_FUNCTION_72Atom pl)
      (outlinedFunction72Spec pl) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges ProofLib.V4.Tactics VerifiedLibraries.RustStd.AllocV4 in
  let targetAddr := pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_5AtomId
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => targetAddr
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := 100
      pre := fun args =>
        ⌜∃ x0 x1 x2 x3 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x17 x18 : BitVec 64,
          args = [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
            .int .w64 x5, .int .w64 x6, .int .w64 x7, .int .w64 x8,
            .int .w64 x9, .int .w64 x10, .int .w64 x11, .int .w64 x12,
            .int .w64 x13, .int .w64 x14, .int .w64 x15, .int .w64 x17, .int .w64 x18]⌝
      post := fun args rets =>
        ⌜match args, rets with
         | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3,
            .int .w64 x5, .int .w64 x6, .int .w64 x7, .int .w64 x8,
            .int .w64 x9, .int .w64 x10, .int .w64 x11, .int .w64 x12,
            .int .w64 x13, .int .w64 x14, .int .w64 x15, .int .w64 x17, .int .w64 x18],
           [.int .w64 r0, .int .w64 r1, .int .w64 r2, .int .w64 r3, .int .w64 r4,
            .int .w64 r5, .int .w64 r6, .int .w64 r7, .int .w64 r8,
            .int .w64 r9, .int .w64 r10, .int .w64 r11, .int .w64 r12,
            .int .w64 r13, .int .w64 r14, .int .w64 r15, .int .w64 r17, .int .w64 r18] =>
             r0 = x0 ∧ r1 = x1 ∧ r2 = x2 ∧ r3 = x3 ∧ r4 = targetAddr ∧
             r5 = x5 ∧ r6 = x6 ∧ r7 = x7 ∧ r8 = x8 ∧ r9 = x9 ∧ r10 = x10 ∧
             r11 = x11 ∧ r12 = x12 ∧ r13 = x13 ∧ r14 = x14 ∧ r15 = x15 ∧
             r17 = x17 ∧ r18 = x18
         | _, _ => False⌝ }
  have hNoPre : ∀ args, SepNoTpidr (v4Spec.pre args) := fun _ => by dsimp [v4Spec]; infer_instance
  have hNoPost : ∀ args rets, SepNoTpidr (v4Spec.post args rets) := fun _ _ => by dsimp [v4Spec]; infer_instance
  have hLower := outlined72_lower_l2 (onExit := onExit) (envCtx := envCtx) Entails.rfl rfl
  refine @abiCallOk_of_v4_tpidr onExit _ _ _ envCtx ccOutlined72 0 .sysv outlined72_l2
    (outlinedFunction72Spec pl) v4Spec hNoPre hNoPost (Nat.le_refl _)
    (fun rb =>
      pure_intro ⟨rb.x0, rb.x1, rb.x2, rb.x3, rb.x5, rb.x6, rb.x7, rb.x8,
        rb.x9, rb.x10, rb.x11, rb.x12, rb.x13, rb.x14, rb.x15, rb.x17, rb.x18, rfl⟩)
    (fun _ _ => Entails.rfl)
    hLower (fun tp args ab => ?_)
  dsimp only [v4Spec, allocaRes, outlined72_l2, wpFnTerm]
  refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
  refine pure_elim fun ⟨x0, x1, x2, x3, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x17, x18, hArgs⟩ => ?_
  subst hArgs
  wp_erased_steps
  refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
  refine Entails.trans ?_ (bupd_intro _)
  refine sepConj_mono_right _ ?_
  exact pure_intro (by simp [envCtx, arm64V4Arch])

/-! ## 5. `OUTLINED_FUNCTION_31` -/

/-- General compositional contract for `OUTLINED_FUNCTION_31`, which materializes the 24-byte
    `OnceLock::initialize` closure environment `[sp .. sp + 24) := (x8, x9, x10)`, sets
    `x1 := 1#64` (`ignore_poisoning = true`) and `x2 := sp + 16#64`, and tail-jumps to
    `Once::call` under any `callSpec` whose precondition consumes the newly written 24-byte slot
    (or leaves it framed via `outlinedFunction31FrameSpec` below). -/
@[expose] def outlinedFunction31EnvSpec (stackNeed : Nat)
    (extraPre : MachineRegs → SepProp)
    (outPost : MachineRegs → MachineRegs → SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.sp.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.sp 24 ∗
    extraPre rb
  post := outPost

/-- Specialization of `OUTLINED_FUNCTION_31` when `callSpec` does not touch the 24-byte
    caller-stack closure slot `[sp .. sp + 24)` (e.g. `Once::call` on an already-`COMPLETE`
    `Once`). -/
@[expose] def outlinedFunction31FrameSpec (callSpec : AbiSpec) : AbiSpec where
  stackNeed := callSpec.stackNeed
  pre := fun rb =>
    ⌜rb.sp.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.sp 24 ∗
    callSpec.pre { rb with x1 := 1#64, x2 := rb.sp + 16#64 }
  post := fun rb rb' =>
    ptsToU64 rb.sp .full rb.x8 ∗
    ptsToU64 (rb.sp + 8#64) .full rb.x9 ∗
    ptsToU64 (rb.sp + 16#64) .full rb.x10 ∗
    callSpec.post { rb with x1 := 1#64, x2 := rb.sp + 16#64 } rb'

theorem outlined_function_31_frame_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_31Atom pl)
    (hven : pl.veneerAt oUTLINED_FUNCTION_31Atom.id 0x10 = none)
    (callSpec : AbiSpec)
    (hcall : AbiCallOk onExit
      (pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call")
      ctx callSpec) :
    AbiCallOk onExit (pl.atomAddr oUTLINED_FUNCTION_31Atom.id) ctx
      (outlinedFunction31FrameSpec callSpec) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [outlinedFunction31FrameSpec]
  have hpure_front :
      (ctx ∗
        regsOwn rb ∗
        StackBelow rb.sp callSpec.stackNeed ∗
        (⌜rb.sp.toNat + 24 ≤ 2 ^ 64⌝ ∗
          ptsToUninit rb.sp 24 ∗
          callSpec.pre { rb with x1 := 1#64, x2 := rb.sp + 16#64 })) =
      (⌜rb.sp.toNat + 24 ≤ 2 ^ 64⌝ ∗
        (ctx ∗
          regsOwn rb ∗
          StackBelow rb.sp callSpec.stackNeed ∗
          ptsToUninit rb.sp 24 ∗
          callSpec.pre { rb with x1 := 1#64, x2 := rb.sp + 16#64 })) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun hsp24 => ?_
  sym_steps
  sym_call hcall
  rw [ptsTo_append (by simp)]
  exact Entails.rfl

theorem outlined_function_31_env_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_31Atom pl)
    (hven : pl.veneerAt oUTLINED_FUNCTION_31Atom.id 0x10 = none)
    (callSpec : AbiSpec)
    {extraPre : MachineRegs → SepProp}
    {frameR : MachineRegs → SepProp}
    {outPost : MachineRegs → MachineRegs → SepProp}
    (hpre : ∀ rb : MachineRegs,
      (ptsToU64 rb.sp .full rb.x8 ∗
        ptsToU64 (rb.sp + 8#64) .full rb.x9 ∗
        ptsToU64 (rb.sp + 16#64) .full rb.x10 ∗
        extraPre rb) ⊢
      (callSpec.pre { rb with x1 := 1#64, x2 := rb.sp + 16#64 } ∗ frameR rb))
    (hpost : ∀ rb rb' : MachineRegs,
      CalleeSavedPreserved rb rb' →
      (callSpec.post { rb with x1 := 1#64, x2 := rb.sp + 16#64 } rb' ∗ frameR rb) ⊢
      outPost rb rb')
    (hcall : AbiCallOk onExit
      (pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call")
      ctx callSpec) :
    AbiCallOk onExit (pl.atomAddr oUTLINED_FUNCTION_31Atom.id) ctx
      (outlinedFunction31EnvSpec callSpec.stackNeed extraPre outPost) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [outlinedFunction31EnvSpec]
  have hpure_front :
      (ctx ∗
        regsOwn rb ∗
        StackBelow rb.sp callSpec.stackNeed ∗
        (⌜rb.sp.toNat + 24 ≤ 2 ^ 64⌝ ∗
          ptsToUninit rb.sp 24 ∗
          extraPre rb)) =
      (⌜rb.sp.toNat + 24 ≤ 2 ^ 64⌝ ∗
        (ctx ∗
          regsOwn rb ∗
          StackBelow rb.sp callSpec.stackNeed ∗
          ptsToUninit rb.sp 24 ∗
          extraPre rb)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun hsp24 => ?_
  sym_steps
  have hsimd_eq :
      ({ v0 := rb.simd.v0, v1 := rb.simd.v1, v2 := rb.simd.v2, v3 := rb.simd.v3
         v4 := rb.simd.v4, v5 := rb.simd.v5, v6 := rb.simd.v6, v7 := rb.simd.v7
         v8 := rb.simd.v8, v9 := rb.simd.v9, v10 := rb.simd.v10, v11 := rb.simd.v11
         v12 := rb.simd.v12, v13 := rb.simd.v13, v14 := rb.simd.v14, v15 := rb.simd.v15
         v16 := rb.simd.v16, v17 := rb.simd.v17, v18 := rb.simd.v18, v19 := rb.simd.v19
         v20 := rb.simd.v20, v21 := rb.simd.v21, v22 := rb.simd.v22, v23 := rb.simd.v23
         v24 := rb.simd.v24, v25 := rb.simd.v25, v26 := rb.simd.v26, v27 := rb.simd.v27
         v28 := rb.simd.v28, v29 := rb.simd.v29, v30 := rb.simd.v30, v31 := rb.simd.v31 } :
        SimdRegs) = rb.simd := by
    cases rb.simd; rfl
  have hrb_eq :
      ({ rb with
        x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)
        x2 := rb.sp + 16#64
        simd :=
          { v0 := rb.simd.v0, v1 := rb.simd.v1, v2 := rb.simd.v2, v3 := rb.simd.v3
            v4 := rb.simd.v4, v5 := rb.simd.v5, v6 := rb.simd.v6, v7 := rb.simd.v7
            v8 := rb.simd.v8, v9 := rb.simd.v9, v10 := rb.simd.v10, v11 := rb.simd.v11
            v12 := rb.simd.v12, v13 := rb.simd.v13, v14 := rb.simd.v14, v15 := rb.simd.v15
            v16 := rb.simd.v16, v17 := rb.simd.v17, v18 := rb.simd.v18, v19 := rb.simd.v19
            v20 := rb.simd.v20, v21 := rb.simd.v21, v22 := rb.simd.v22, v23 := rb.simd.v23
            v24 := rb.simd.v24, v25 := rb.simd.v25, v26 := rb.simd.v26, v27 := rb.simd.v27
            v28 := rb.simd.v28, v29 := rb.simd.v29, v30 := rb.simd.v30, v31 := rb.simd.v31 } } :
        MachineRegs) = { rb with x1 := 1#64, x2 := rb.sp + 16#64 } := by
    rw [hsimd_eq]; rfl
  rw [hrb_eq]
  have hsplit16 :
      ptsTo rb.sp .full (leBytes64 rb.x8 ++ leBytes64 rb.x9) =
        (ptsToU64 rb.sp .full rb.x8 ∗ ptsToU64 (rb.sp + 8#64) .full rb.x9) :=
    ptsTo_append (by simp)
  rw [hsplit16]
  have hu64_16 : ptsTo (rb.sp + 16#64) .full (leBytes64 rb.x10) = ptsToU64 (rb.sp + 16#64) .full rb.x10 := rfl
  rw [hu64_16]
  refine Reaches.mono_pre (P' :=
      (ctx ∗
        regsOwn { rb with x1 := 1#64, x2 := rb.sp + 16#64 } ∗
        StackBelow rb.sp callSpec.stackNeed) ∗
      (callSpec.pre { rb with x1 := 1#64, x2 := rb.sp + 16#64 } ∗ frameR rb)) ?_ ?_
  · refine Entails.trans (Entails.of_eq ?_) (sepConj_mono_right _ (hpre rb))
    change _ =
      (ctx ∗ regsOwn { rb with x1 := 1#64, x2 := rb.sp + 16#64 } ∗ StackBelow rb.sp callSpec.stackNeed) ∗
      (ptsToU64 rb.sp .full rb.x8 ∗ ptsToU64 (rb.sp + 8#64) .full rb.x9 ∗
        ptsToU64 (rb.sp + 16#64) .full rb.x10 ∗ extraPre rb)
    ac_rfl
  · sym_call hcall
    have hcs0 : CalleeSavedPreserved rb { rb with x1 := 1#64, x2 := rb.sp + 16#64 } := by
      constructor <;> rfl
    exact hpost rb rb_ret (CalleeSavedPreserved.trans hcs0 hcs)

end VerifiedLibraries.RustStd
end
