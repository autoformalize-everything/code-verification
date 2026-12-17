/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.HashbrownPool
public import VerifiedLibraries.RustStd.Proofs.Io.StdinInit
public import VerifiedLibraries.RustStd.Proofs.IfaceBase
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.StdinCoreV4
import VerifiedLibraries.RustStd.Proofs.Io.StdinCoreWpV4

/-!
# Step-Indexed `Stdin` Startup Pool Contracts (`VerifiedLibraries.RustStd.Proofs.Io.StdinPoolBase`)

Defines step-indexed `initHeap` allocator contracts (`mallocInitStepSpec`, `rdlAllocInitStepSpec`),
generic-heap `__rdl_realloc` growth (`rdl_realloc_grow_gen_sym_ok`), binary-crate allocator shim
forwarding (`RustStdAllocShimFwd`, `mkRustStdAllocShimFwd`), and cold-start
`std::io::stdio::stdin()` pool initialization (`stdinFirstPoolInitSpec`,
`stdin_first_pool_init_rust_sym_ok`, `stdin_first_pool_init_sym_ok`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

/-! ## 1. Step-Indexed `malloc` / `__rdl_alloc` & Generic-Heap `__rdl_realloc` -/

/-- Non-OOM AAPCS64 `malloc(req)` startup-step contract advancing `initHeap k` to `initHeap (k + 1)`. -/
def mallocInitStepSpec (initHeap : Nat → Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (k physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    ⌜1 ≤ req ∧
      req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    initHeap k physAvail slotsAvail
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    initHeap (k + 1) (physAvail - Mallocng.Pure.mallocPhysCost req)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost req)

#derive_abi_frames mallocInitStepSpec

/-- Non-OOM startup-step contract for `__rdl_alloc(size, align)` / `__rust_alloc(size, align)`
    on `align ≤ 16 ∧ align ≤ size`, advancing `initHeap k` to `initHeap (k + 1)`. -/
def rdlAllocInitStepSpec (initHeap : Nat → Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (k physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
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
    initHeap k physAvail slotsAvail
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    initHeap (k + 1) (physAvail - Mallocng.Pure.mallocPhysCost req)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost req)

#derive_abi_frames rdlAllocInitStepSpec

/-- Fixed-`(8192, 1)` contract for `___rust_alloc(STDIN_BUF_CAP, 1)` stepping an arbitrary heap
    resource `heapPre` to `heapPost` and returning a non-null 16-byte-aligned 8192-byte buffer
    owned by `m.Block`. -/
def rustAllocStdinBufSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (heapPre heapPost : SepProp)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0.toNat = Pure.STDIN_BUF_CAP ∧ rb.x1.toNat = 1⌝ ∗
    heapPre
  post := fun _ rb' =>
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + Pure.STDIN_BUF_CAP ≤ USER_VA_LIMIT ∧
      ptr.toNat + Pure.STDIN_BUF_CAP ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr Pure.STDIN_BUF_CAP ∗
    m.Block ptr Pure.STDIN_BUF_CAP ∗
    heapPost

#derive_abi_frames rustAllocStdinBufSpec

/-- Adapt any `AbiCallOk` contract into `rustAllocStdinBufSpec` when its pre/post agree on
    `(size = STDIN_BUF_CAP, align = 1)`. -/
theorem abiCallOk_of_rustAllocStdinBufSpec {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {pl : LinkPlacement} {ctx : SepProp}
    {m : MallocngIface onExit pl} {heapPre heapPost : SepProp} {stackNeed : Nat}
    {spec : AbiSpec}
    (hneed : spec.stackNeed ≤ stackNeed)
    (hpre : ∀ rb, rb.x0.toNat = Pure.STDIN_BUF_CAP → rb.x1.toNat = 1 → heapPre ⊢ spec.pre rb)
    (hpost : ∀ rb rb', rb.x0.toNat = Pure.STDIN_BUF_CAP → rb.x1.toNat = 1 →
      spec.post rb rb' ⊢ (rustAllocStdinBufSpec pl m heapPre heapPost stackNeed).post rb rb')
    (hok : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx (rustAllocStdinBufSpec pl m heapPre heapPost stackNeed) := by
  intro rb cap hsp hcap
  dsimp only [rustAllocStdinBufSpec]
  have hfront :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x0.toNat = Pure.STDIN_BUF_CAP ∧ rb.x1.toNat = 1⌝ ∗ heapPre)) =
      (⌜rb.x0.toNat = Pure.STDIN_BUF_CAP ∧ rb.x1.toNat = 1⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ heapPre)) := by ac_rfl
  rw [hfront]
  refine Reaches.pure_left fun ⟨hx0, hx1⟩ => ?_
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb hx0 hx1)))) ?_
  refine Reaches.mono_post (fun _ => ?_) (hok rb cap hsp (Nat.le_trans hneed hcap))
  refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb' hx0 hx1)))

attribute [local simp]
  mallocInitStepSpec_frameX16 mallocInitStepSpec_frameX30
  rdlAllocInitStepSpec_frameX16 rdlAllocInitStepSpec_frameX30
  rustAllocStdinBufSpec_frameX16 rustAllocStdinBufSpec_frameX30
  reallocGrowSpec_frameX16 reallocGrowSpec_frameX30
  rdlReallocGrowSpec_frameX16 rdlReallocGrowSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  outlinedFunction72Spec_frameX16 outlinedFunction72Spec_frameX30
  onceClosureSpec_frameX16 onceClosureSpec_frameX30
  onceCallIncompleteSpec_frameX16 onceCallIncompleteSpec_frameX30

theorem rdl_alloc_init_step_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (initHeap : Nat → Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (k physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none)
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocInitStepSpec initHeap block k physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id) ctx
      (rdlAllocInitStepSpec initHeap block k physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rdlAllocInitStepSpec]
  have hpure_front :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp allocStackNeed ∗
        (⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
          Mallocng.Pure.mallocPhysCost rb.x0.toNat ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost rb.x0.toNat ≤ slotsAvail⌝ ∗
        initHeap k physAvail slotsAvail)) =
      (⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
          Mallocng.Pure.mallocPhysCost rb.x0.toNat ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost rb.x0.toNat ≤ slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp allocStackNeed ∗
          initHeap k physAvail slotsAvail)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun ⟨hreq1, hreqMax, halign16, halignReq, hphys, hslots⟩ => ?_
  sym_steps
  sym_branch hbr
  · exfalso; simp [BitVec.lt_def] at hbr; omega
  · sym_steps
    sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps
      sym_call hmalloc

theorem rdl_alloc_init_step_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (initHeap : Nat → Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (k physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc" =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none)
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocInitStepSpec initHeap block k physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc") ctx
      (rdlAllocInitStepSpec initHeap block k physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  exact rdl_alloc_init_step_atom_ok initHeap block k physAvail slotsAvail allocStackNeed
    hcode hven hmalloc

theorem rdl_realloc_grow_gen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none)
    (hrealloc : AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSpec heap block ptr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id) ctx
      (rdlReallocGrowSpec heap block ptr bs oldReq physAvail slotsAvail
        (Nat.max 64 reallocStackNeed)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rdlReallocGrowSpec]
  have hpure_front :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (Nat.max 64 reallocStackNeed) ∗
        (⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat ∧
          bs.length ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧ 1 ≤ rb.x3.toNat ∧
          rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ physAvail ∧
          Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ slotsAvail⌝ ∗
        ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        block ptr oldReq ∗
        heap physAvail slotsAvail)) =
      (⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat ∧
          bs.length ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧ 1 ≤ rb.x3.toNat ∧
          rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ physAvail ∧
          Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (Nat.max 64 reallocStackNeed) ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          block ptr oldReq ∗
          heap physAvail slotsAvail)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left
    fun ⟨hx0, hne, halign16, halignNew, hbsOld, holdNew, hnew1, hnewMax, hphys, hslots⟩ => ?_
  subst hx0
  sym_stack_alloc 64
  sym_steps
  sym_branch hbr
  · exfalso; simp [BitVec.lt_def] at hbr; omega
  · sym_steps
    sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps
      sym_stack_free
      have hx19_restore :
          word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 rb.x20 ++ leBytes64 rb.x19) 0 16) 8 =
            rb.x19 := by
        simp [AtomSep.Pure.readSlice, List.take_of_length_le]
      have hx20_restore :
          word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 rb.x20 ++ leBytes64 rb.x19) 0 16) 0 =
            rb.x20 := by
        simp [AtomSep.Pure.readSlice, List.take_of_length_le]
      rw [hx19_restore, hx20_restore]
      have hpre_exact :
          rb.x0 ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧
            1 ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ physAvail ∧
            Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ slotsAvail :=
        ⟨hne, hbsOld, holdNew, hnew1, hnewMax, hphys, hslots⟩
      sym_call hrealloc

theorem rdl_realloc_grow_gen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc" =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none)
    (hrealloc : AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSpec heap block ptr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc") ctx
      (rdlReallocGrowSpec heap block ptr bs oldReq physAvail slotsAvail
        (Nat.max 64 reallocStackNeed)) := by
  rw [hsym]
  exact rdl_realloc_grow_gen_atom_ok heap block ptr bs oldReq physAvail slotsAvail reallocStackNeed
    hcode hven hrealloc

/-! ## 2. Binary-Crate `___rustc*` Allocator Shim Forwarding (`RustStdAllocShimFwd`) -/

/-- Spec-generic forwarding from binary-crate `___rustc` allocator shims (`__rust_alloc`,
    `__rust_realloc`, `__rust_no_alloc_shim_is_unstable_v2`) to `__rdl_alloc` / `__rdl_realloc`. -/
structure RustStdAllocShimFwd (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (extraCtx : SepProp) : Prop where
  no_alloc_shim_ok :
    AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      extraCtx rustNoAllocShimSpec
  rust_alloc_fwd :
    ∀ {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec},
      (ctx ⊢ extraCtx) →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc") ctx spec →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx spec
  rust_realloc_fwd :
    ∀ {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec},
      (ctx ⊢ extraCtx) →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc") ctx spec →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx spec

/-- Generic 1-instruction `.jump26` tail-call wrapper for a 4-byte `b targetSym` shim atom. -/
theorem alloc_shim_tail_jump26_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {shimSym targetSym : String}
    {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hsym : pl.symAddr shimSym = pl.atomAddr atom.id)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym targetSym false, addend := 0 })
    (hw0 : (word32OfBytesLE atom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32)
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hven : pl.veneerAt atom.id 0x0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr targetSym) ctx spec) :
    AbiCallOk onExit (pl.symAddr shimSym) ctx spec := by
  rw [hsym]
  have htgt : pl.callTarget atom.id 0 (.sym targetSym false) = pl.symAddr targetSym := by
    simp [LinkPlacement.callTarget, hven, LinkPlacement.targetBase]
  rw [← htgt] at hcallee
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hpc : pl.atomAddr atom.id = pl.atomAddr atom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc]
  exact step_atom_tail_jump26 hcode hrel (hkind := rfl) (hadd := rfl) (hndef := rfl)
    (hw0 := hw0) (halign_atom := halign) (hsp := hsp) (hcap := Nat.le_refl _) (hok := hcallee)

/-- Turnkey `RustStdAllocShimFwd` constructor from the binary crate's 3 `___rustc*` shim atoms. -/
theorem mkRustStdAllocShimFwd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {extraCtx : SepProp} [SepPersistent extraCtx]
    (allocShimAtom reallocShimAtom : CodeAtom)
    (hno_shim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      extraCtx rustNoAllocShimSpec)
    (hcode_alloc : extraCtx ⊢ CodeAtomLoaded allocShimAtom pl)
    (hcode_realloc : extraCtx ⊢ CodeAtomLoaded reallocShimAtom pl)
    (hsym_alloc : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" =
      pl.atomAddr allocShimAtom.id := by decide)
    (hrel_alloc : relocSiteAt allocShimAtom.relocs 0 =
      some { offset := 0, kind := .jump26,
             target := .sym "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc" false,
             addend := 0 } := by decide)
    (hw0_alloc : (word32OfBytesLE allocShimAtom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (hal_alloc : Nat.max allocShimAtom.align 4 % 4 = 0 := by decide)
    (hven_alloc : pl.veneerAt allocShimAtom.id 0x0 = none := by decide)
    (hsym_realloc : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" =
      pl.atomAddr reallocShimAtom.id := by decide)
    (hrel_realloc : relocSiteAt reallocShimAtom.relocs 0 =
      some { offset := 0, kind := .jump26,
             target := .sym "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc" false,
             addend := 0 } := by decide)
    (hw0_realloc : (word32OfBytesLE reallocShimAtom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (hal_realloc : Nat.max reallocShimAtom.align 4 % 4 = 0 := by decide)
    (hven_realloc : pl.veneerAt reallocShimAtom.id 0x0 = none := by decide) :
    RustStdAllocShimFwd onExit pl extraCtx where
  no_alloc_shim_ok := hno_shim
  rust_alloc_fwd hextra hrdl :=
    alloc_shim_tail_jump26_sym_ok (Entails.trans hextra hcode_alloc) hsym_alloc
      hrel_alloc hw0_alloc hal_alloc hven_alloc hrdl
  rust_realloc_fwd hextra hrdl :=
    alloc_shim_tail_jump26_sym_ok (Entails.trans hextra hcode_realloc) hsym_realloc
      hrel_realloc hw0_realloc hal_realloc hven_realloc hrdl

/-! ## 3. Cold-Start `std::io::stdio::stdin()` Pool Contract (`stdinFirstPoolInitSpec`) -/

/-- Cold-start `std::io::stdio::stdin()` contract stepping `initHeap 0` (`0` live allocations) to
    `initHeap 1` (`1` live allocation: the `8192`-byte `OnceLock<Stdin>` buffer). -/
def stdinFirstPoolInitSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 192 + allocStackNeed
  pre := fun _ =>
    ⌜stdinInstanceAddr pl ≠ 0#64 ∧
      Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    RWDataAtomInit stdinInstanceAtom pl ∗
    initHeap 0 physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 = stdinInstanceAddr pl⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinInstanceReady pl m ∗
    initHeap 1 (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP)

#derive_abi_frames stdinFirstPoolInitSpec

def stdinInitClosurePoolPre (pl : LinkPlacement)
    (initHeap : Nat → Nat → Nat → SepProp) (closurePtr slotPtr : BitVec 64)
    (physAvail slotsAvail : Nat) : SepProp :=
  let base := stdinInstanceAddr pl
  ⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
    slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
    base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48 ∧
    Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
    Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
  ptsToU64 closurePtr .full slotPtr ∗
  ptsToU64 slotPtr .full base ∗
  StdinPayloadZero pl ∗
  initHeap 0 physAvail slotsAvail

def stdinInitClosurePoolPost {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (closurePtr slotPtr : BitVec 64) (physAvail slotsAvail : Nat) : SepProp :=
  ptsToU64 closurePtr .full slotPtr ∗
  ptsToU64 slotPtr .full 0#64 ∗
  StdinPayloadReady pl m ∗
  initHeap 1 (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP)
    (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP)

def stdinInitClosureCustomPre (pl : LinkPlacement) (heapPre : SepProp)
    (closurePtr slotPtr : BitVec 64) : SepProp :=
  let base := stdinInstanceAddr pl
  ⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
    slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
    base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48⌝ ∗
  ptsToU64 closurePtr .full slotPtr ∗
  ptsToU64 slotPtr .full base ∗
  StdinPayloadZero pl ∗
  heapPre

def stdinInitClosureCustomPost {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (heapPost : SepProp)
    (closurePtr slotPtr : BitVec 64) : SepProp :=
  ptsToU64 closurePtr .full slotPtr ∗
  ptsToU64 slotPtr .full 0#64 ∗
  StdinPayloadReady pl m ∗
  heapPost

theorem stdin_init_closure_custom_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (heapPre heapPost : SepProp)
    (closurePtr slotPtr : BitVec 64) (allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stdinInitClosureAtom pl)
    (hven_shim : pl.veneerAt stdinInitClosureAtom.id 0x1c = none)
    (hven_alloc : pl.veneerAt stdinInitClosureAtom.id 0x28 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocStdinBufSpec pl m heapPre heapPost allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stdinInitClosureAtom.id) ctx
      (onceClosureSpec closurePtr (32 + allocStackNeed)
        (stdinInitClosureCustomPre pl heapPre closurePtr slotPtr)
        (stdinInitClosureCustomPost pl m heapPost closurePtr slotPtr)) := by
  let shimV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 0 0
    pre := fun _ => emp
    post := fun _ rv => ⌜rv = []⌝
  }
  let allocV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 2 1
    pre := fun args =>
      ⌜args = [.int .w64 8192#64, .int .w64 1#64]⌝ ∗
      heapPre
    post := fun _ rv =>
      ∃ₛ bufPtr : BitVec 64,
        ⌜rv = [.int .w64 bufPtr] ∧
          bufPtr ≠ 0#64 ∧
          bufPtr.toNat % 16 = 0 ∧
          bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ USER_VA_LIMIT ∧
          bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ 2 ^ 64⌝ ∗
        ptsToUninit bufPtr Pure.STDIN_BUF_CAP ∗
        m.Block bufPtr Pure.STDIN_BUF_CAP ∗
        heapPost
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun sym cc spec =>
      (sym = 0 ∧ cc = ccId_gpr 0 0 ∧ spec = shimV4) ∨
      (sym = 1 ∧ cc = ccId_gpr 2 1 ∧ spec = allocV4)
    callsInd := fun _ _ _ => False
  }
  have hLower := stdinInitClosure_lower_l2 (onExit := onExit) (envCtx := envCtx) allocStackNeed
    hcode hven_shim hven_alloc
    (fun spec hc => by
      rcases hc with ⟨_, _, rfl⟩ | ⟨h0, _, _⟩
      · refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc0_0) (stackNeed := 0) (flavor := .sysv)
          rfl (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => by
            change emp ⊢ ⌜([] : List Val) = []⌝; sep_cancel) hshim⟩
      · cases h0)
    (fun spec hc => by
      rcases hc with ⟨h0, _, _⟩ | ⟨_, _, rfl⟩
      · cases h0
      · refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := allocStackNeed)
          (flavor := .sysv) rfl (Nat.le_refl _)
          (fun rb => by
            change (⌜([.int .w64 rb.x0, .int .w64 rb.x1] : List Val) = [.int .w64 8192#64, .int .w64 1#64]⌝ ∗
              heapPre) ⊢ _
            refine pure_sepConj_elim_left fun hargs => ?_
            have h0 : rb.x0 = 8192#64 := by have h := congrArg (fun l => l[0]?) hargs; simpa using h
            have h1 : rb.x1 = 1#64 := by have h := congrArg (fun l => l[1]?) hargs; simpa using h
            dsimp only [rustAllocStdinBufSpec]; rw [h0, h1]
            exact pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl)
          (fun rb rb' => by
            change (rustAllocStdinBufSpec pl m heapPre heapPost allocStackNeed).post rb rb' ⊢
              allocV4.post [.int .w64 rb.x0, .int .w64 rb.x1] [.int .w64 rb'.x0]
            dsimp only [rustAllocStdinBufSpec, allocV4]
            refine pure_sepConj_elim_left fun ⟨hne, hal, hva, h64⟩ => ?_
            refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
            exact pure_sepConj_intro_left ⟨rfl, hne, hal, hva, h64⟩ Entails.rfl) halloc⟩)
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 1 0
    pre := fun args =>
      ⌜args = [.int .w64 closurePtr]⌝ ∗
      stdinInitClosureCustomPre pl heapPre closurePtr slotPtr
    post := fun _ _ => stdinInitClosureCustomPost pl m heapPost closurePtr slotPtr
  }
  refine abiCallOk_of_abiLowerSoundTermNoTpidr_conseq
    (v4Spec := v4Spec) (Nat.le_refl _)
    (fun rb => by
      change (onceClosureSpec closurePtr (32 + allocStackNeed)
          (stdinInitClosureCustomPre pl heapPre closurePtr slotPtr)
          (stdinInitClosureCustomPost pl m heapPost closurePtr slotPtr)).pre rb ⊢
        ⌜([.int .w64 rb.x0] : List Val) = [.int .w64 closurePtr]⌝ ∗
        stdinInitClosureCustomPre pl heapPre closurePtr slotPtr
      dsimp only [onceClosureSpec]
      refine pure_sepConj_elim_left fun hx0 => ?_
      exact pure_sepConj_intro_left (by rw [hx0]) Entails.rfl)
    (fun _ _ => Entails.rfl)
    hLower
    (fun args ab => by
      change ((⌜args = [.int .w64 closurePtr]⌝ ∗
          stdinInitClosureCustomPre pl heapPre closurePtr slotPtr) ∗ emp) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } stdinInitClosure_l2 ab
          (fun _ => |==> (emp ∗ stdinInitClosureCustomPost pl m heapPost closurePtr slotPtr))
          _ _ args
      dsimp only [stdinInitClosureCustomPre, StdinPayloadZero]
      refine Entails.trans (by sep_cancel :
        ((⌜args = [.int .w64 closurePtr]⌝ ∗
          (⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
            slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
            stdinInstanceAddr pl ≠ 0#64 ∧ (stdinInstanceAddr pl).toNat % 8 = 0 ∧
            (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48⌝ ∗
           ptsToU64 closurePtr .full slotPtr ∗ ptsToU64 slotPtr .full (stdinInstanceAddr pl) ∗
           (ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
            ptsToU8 (stdinInstanceAddr pl + 4#64) .full 0#8 ∗
            ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
            ptsTo (stdinInstanceAddr pl + 8#64) .full (List.replicate 16 0#8) ∗
            ptsTo (stdinInstanceAddr pl + 24#64) .full (List.replicate 16 0#8) ∗
            ptsToU8 (stdinInstanceAddr pl + 40#64) .full 0#8 ∗
            ptsTo (stdinInstanceAddr pl + 41#64) .full (List.replicate 7 0#8)) ∗
           heapPre)) ∗ emp) ⊢
        ⌜args = [.int .w64 closurePtr]⌝ ∗
        ⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
          slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
          stdinInstanceAddr pl ≠ 0#64 ∧ (stdinInstanceAddr pl).toNat % 8 = 0 ∧
          (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48⌝ ∗
        (ptsToU64 closurePtr .full slotPtr ∗ ptsToU64 slotPtr .full (stdinInstanceAddr pl) ∗
         ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
         ptsToU8 (stdinInstanceAddr pl + 4#64) .full 0#8 ∗
         ptsTo (stdinInstanceAddr pl + 8#64) .full (List.replicate 16 0#8) ∗
         ptsTo (stdinInstanceAddr pl + 24#64) .full (List.replicate 16 0#8) ∗
         ptsToU8 (stdinInstanceAddr pl + 40#64) .full 0#8 ∗
         heapPre ∗
         (ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
          ptsTo (stdinInstanceAddr pl + 41#64) .full (List.replicate 7 0#8)))) ?_
      refine pure_sepConj_elim_left fun hargs => pure_sepConj_elim_left
        fun ⟨_, _, _, _, hbase_ne, hbase_al, hbase_bnd⟩ => ?_
      subst hargs
      exact stdinInitClosure_wp envCtx { tlsBase := 0#64 } ab _
        closurePtr slotPtr (stdinInstanceAddr pl)
        heapPre heapPost m.Block
        (ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
         ptsTo (stdinInstanceAddr pl + 41#64) .full (List.replicate 7 0#8))
        shimV4 allocV4 _ _ hbase_ne
        (Or.inl ⟨rfl, rfl, rfl⟩)
        Entails.rfl
        (fun _ => Entails.rfl)
        (Or.inr ⟨rfl, rfl, rfl⟩)
        (pure_sepConj_intro_left rfl Entails.rfl)
        (fun _ => Entails.rfl)
        (fun bufPtr hbuf_ne hbuf_al hbuf_va hbuf_64 => by
          refine Entails.trans ?_ (bupd_intro _)
          dsimp only [stdinInitClosureCustomPost, StdinPayloadReady, Pure.STDIN_BUF_CAP]
          refine Entails.trans (by sep_cancel; exact ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64⟩)
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ bufPtr)))))))

private theorem rdlAllocInitStep_to_stdinBuf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (physAvail slotsAvail allocStackNeed : Nat)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap m.Block 0 physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (rustAllocStdinBufSpec pl m
        (⌜Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
          initHeap 0 physAvail slotsAvail)
        (initHeap 1 (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP))
        allocStackNeed) :=
  abiCallOk_of_rustAllocStdinBufSpec (Nat.le_refl _)
    (fun rb hx0 hx1 => by
      dsimp only [rdlAllocInitStepSpec]
      rw [hx0, hx1]
      refine pure_sepConj_elim_left fun ⟨hphys, hslots⟩ => ?_
      refine pure_sepConj_intro_left ?_ Entails.rfl
      exact ⟨by decide, by decide, by decide, by decide, hphys, hslots⟩)
    (fun rb rb' hx0 _ => by
      dsimp only [rdlAllocInitStepSpec, rustAllocStdinBufSpec]
      rw [hx0]; exact Entails.rfl)
    halloc

theorem stdin_init_closure_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (closurePtr slotPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stdinInitClosureAtom pl)
    (hven_shim : pl.veneerAt stdinInitClosureAtom.id 0x1c = none)
    (hven_alloc : pl.veneerAt stdinInitClosureAtom.id 0x28 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap m.Block 0 physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stdinInitClosureAtom.id) ctx
      (onceClosureSpec closurePtr (32 + allocStackNeed)
        (stdinInitClosurePoolPre pl initHeap closurePtr slotPtr physAvail slotsAvail)
        (stdinInitClosurePoolPost pl m initHeap closurePtr slotPtr physAvail slotsAvail)) := by
  have hgen := stdin_init_closure_custom_atom_ok m
    (⌜Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
      initHeap 0 physAvail slotsAvail)
    (initHeap 1 (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP))
    closurePtr slotPtr allocStackNeed hcode hven_shim hven_alloc hshim
    (rdlAllocInitStep_to_stdinBuf m initHeap physAvail slotsAvail allocStackNeed halloc)
  exact hgen.conseq (Nat.le_refl (32 + allocStackNeed))
    (fun rb => by
      dsimp only [onceClosureSpec, stdinInitClosurePoolPre, stdinInitClosureCustomPre]
      refine sepConj_mono_right _ ?_
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ?_
      refine pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7⟩ ?_
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨h8, h9⟩ Entails.rfl))))
      exact Entails.rfl)
    (fun _ _ => by
      dsimp only [onceClosureSpec, stdinInitClosurePoolPost, stdinInitClosureCustomPost]
      exact Entails.rfl)

def stdinInitializeIncompletePoolSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 176 + allocStackNeed
  pre := fun _ =>
    ⌜stdinInstanceAddr pl ≠ 0#64 ∧
      (stdinInstanceAddr pl).toNat % 8 = 0 ∧
      (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧
      Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinPayloadZero pl ∗
    ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
    ptsTo (stdinInstanceAddr pl + 52#64) .full (List.replicate 4 0#8) ∗
    initHeap 0 physAvail slotsAvail
  post := fun _ _ =>
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinInstanceReady pl m ∗
    initHeap 1 (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP)

#derive_abi_frames stdinInitializeIncompletePoolSpec

private def StdinVtabSlotPool (pl : LinkPlacement) : SepProp :=
  ptsToU64 (pl.atomAddr stdinInitVtableDataAtom.id + 0x20#64) .discarded
    (pl.atomAddr stdinInitClosureAtom.id)

private theorem sp_sub48_bounds_pool {sp : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (hbnd : 48 ≤ sp.toNat) :
    (sp - 48#64).toNat % 8 = 0 ∧
    (sp - 48#64).toNat + 24 ≤ 2 ^ 64 ∧
    (sp - 48#64 + 16#64).toNat % 8 = 0 ∧
    (sp - 48#64 + 16#64).toNat + 8 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 48#64).toNat = sp.toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ sp.toNat; omega)]; rfl
  have hadd16 : (sp - 48#64 + 16#64).toNat = sp.toNat - 32 := by
    rw [BitVec.toNat_add, hsub, Nat.mod_eq_of_lt (by change sp.toNat - 48 + 16 < 2 ^ 64; omega)]
    change sp.toNat - 48 + 16 = sp.toNat - 32; omega
  omega

private theorem reaches_pure_4th_pool {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by ac_rfl
  rw [h]; exact Reaches.pure_left hk

def stdinInitializeIncompleteCustomSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (heapPre heapPost : SepProp)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (allocStackNeed : Nat) : AbiSpec where
  stackNeed := 176 + allocStackNeed
  pre := fun _ =>
    ⌜stdinInstanceAddr pl ≠ 0#64 ∧
      (stdinInstanceAddr pl).toNat % 8 = 0 ∧
      (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinPayloadZero pl ∗
    ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
    ptsTo (stdinInstanceAddr pl + 52#64) .full (List.replicate 4 0#8) ∗
    heapPre
  post := fun _ _ =>
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinInstanceReady pl m ∗
    heapPost

#derive_abi_frames stdinInitializeIncompleteCustomSpec

theorem stdin_initialize_incomplete_custom_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (heapPre heapPost : SepProp)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stdinInitializeAtom pl)
    (hcode_clos : ctx ⊢ CodeAtomLoaded stdinInitClosureAtom pl)
    (hcode_out72 : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_72Atom pl)
    (hcode_out31 : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_31Atom pl)
    (hcode_once : ctx ⊢ CodeAtomLoaded
      rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl)
    (hcode_cas : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl)
    (hcode_swp : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl)
    (hvtab : ctx ⊢ RODataAtomLoaded stdinInitVtableDataAtom pl)
    (hsym_once :
      pl.symAddr "_RNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4call" =
        pl.atomAddr rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id)
    (hsym_cas : pl.symAddr "__aarch64_cas4_acq" = pl.atomAddr aarch64_cas4_acqAtom.id)
    (hsym_swp : pl.symAddr "__aarch64_swp4_rel" = pl.atomAddr aarch64_swp4_relAtom.id)
    (hven_out72 : pl.veneerAt stdinInitializeAtom.id 0x38 = none)
    (hven_out31 : pl.veneerAt stdinInitializeAtom.id 0x40 = none)
    (hven_out31_10 : pl.veneerAt oUTLINED_FUNCTION_31Atom.id 0x10 = none)
    (hven_clos_shim : pl.veneerAt stdinInitClosureAtom.id 0x1c = none)
    (hven_clos_alloc : pl.veneerAt stdinInitClosureAtom.id 0x28 = none)
    (hven_once_60 : pl.veneerAt
      rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x60 = none)
    (hven_once_1f4 : pl.veneerAt
      rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x1f4 = none)
    (hven_once_124 : pl.veneerAt
      rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom.id 0x124 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocStdinBufSpec pl m heapPre heapPost allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stdinInitializeAtom.id) ctx
      (stdinInitializeIncompleteCustomSpec pl m heapPre heapPost dqLse lseFlag allocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdinInitializeIncompleteCustomSpec]
  have hvtab_fn : ctx ⊢ StdinVtabSlotPool pl :=
    Entails.trans hvtab (stdin_vtable_fnPtr_pers pl)
  have hctx_dup : ctx ⊢ ctx ∗ StdinVtabSlotPool pl :=
    Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (sepConj_mono_right _ hvtab_fn)
  refine Reaches.mono_pre (P' :=
      ⌜stdinInstanceAddr pl ≠ 0#64 ∧
        (stdinInstanceAddr pl).toNat % 8 = 0 ∧
        (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (176 + allocStackNeed) ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdinVtabSlotPool pl ∗
        StdinPayloadZero pl ∗
        ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
        ptsTo (stdinInstanceAddr pl + 52#64) .full (List.replicate 4 0#8) ∗
        heapPre))
    (Entails.trans (sepConj_mono_left _ hctx_dup) (by sep_cancel)) ?_
  refine Reaches.pure_left fun ⟨hbase_ne, hbase_al, hbase_bnd⟩ => ?_
  have honce_al := stdinInstance_once_align hbase_al hbase_bnd
  sym_stack_alloc 48
  rw [show 176 + allocStackNeed - 48 = 128 + allocStackNeed by omega]
  have ⟨hspf_al, hspf_24, hcl_al, hcl_8⟩ := sp_sub48_bounds_pool hsp hsp_bound
  sym_steps 1
  rw [resolve_stdinInstance48 pl]
  sym_steps
  have hout72 := AbiCallOk.mono_ctx hcode_out72 (outlined_function_72_atom_ok onExit pl)
  sym_call hout72
  have hcs72 := ‹CalleeSavedPreserved _ rb_ret›
  have hrb72 : rb_ret = { rb_ret with sp := rb.sp - 48#64 } := by
    cases rb_ret; cases hcs72; subst_vars; rfl
  conv => arg 3; rw [hrb72]
  refine reaches_pure_4th_pool fun ⟨_, _, _, hx3_eq, _, _, _, _, hx8_eq, _, hx10_eq, _⟩ => ?_
  sym_steps
  rw [ptsToUninit_add (addr := rb.sp - 48#64) (m := 24) (n := 8) (by decide)]
  have hclos_ok := stdin_init_closure_custom_atom_ok m heapPre heapPost
    (rb.sp - 48#64 + 16#64) (rb.sp - 48#64) allocStackNeed
    hcode_clos hven_clos_shim hven_clos_alloc hshim halloc
  have honce_ok := once_call_incomplete_builtins_sym_ok
    (stdinInstanceAddr pl + 48#64) (rb.sp - 48#64 + 16#64)
    (pl.atomAddr stdinInitVtableDataAtom.id)
    (pl.atomAddr stdinInitClosureAtom.id) dqLse .discarded lseFlag (32 + allocStackNeed)
    (stdinInitClosureCustomPre pl heapPre (rb.sp - 48#64 + 16#64) (rb.sp - 48#64))
    (stdinInitClosureCustomPost pl m heapPost (rb.sp - 48#64 + 16#64) (rb.sp - 48#64))
    hsym_once hsym_cas hsym_swp hcode_once hcode_cas hcode_swp
    hven_once_60 hven_once_1f4 hven_once_124 hclos_ok
  let callSpec31 := onceCallIncompleteSpec (pl.symAddr "__aarch64_have_lse_atomics")
    (stdinInstanceAddr pl + 48#64) (rb.sp - 48#64 + 16#64)
    (pl.atomAddr stdinInitVtableDataAtom.id)
    (pl.atomAddr stdinInitClosureAtom.id) dqLse .discarded lseFlag (32 + allocStackNeed)
    (stdinInitClosureCustomPre pl heapPre (rb.sp - 48#64 + 16#64) (rb.sp - 48#64))
    (stdinInitClosureCustomPost pl m heapPost (rb.sp - 48#64 + 16#64) (rb.sp - 48#64))
  let extraPre31 : MachineRegs → SepProp := fun r =>
    ⌜r.sp = rb.sp - 48#64 ∧ r.x0 = stdinInstanceAddr pl + 48#64 ∧
      r.x3 = pl.atomAddr stdinInitVtableDataAtom.id ∧
      r.x8 = stdinInstanceAddr pl ∧ r.x10 = rb.sp - 48#64⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinVtabSlotPool pl ∗
    StdinPayloadZero pl ∗
    ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
    heapPre
  let outPost31 : MachineRegs → MachineRegs → SepProp := fun r _ =>
    ptsToU64 (rb.sp - 48#64) .full 0#64 ∗
    ptsToU64 (r.sp + 8#64) .full r.x9 ∗
    ptsToU64 (rb.sp - 48#64 + 16#64) .full (rb.sp - 48#64) ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinPayloadReady pl m ∗
    ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_COMPLETE ∗
    heapPost
  have hout31_ok := outlined_function_31_env_atom_ok hcode_out31 hven_out31_10 callSpec31
    (extraPre := extraPre31)
    (frameR := fun r => ptsToU64 (r.sp + 8#64) .full r.x9)
    (outPost := outPost31)
    (fun r => by
      dsimp only [extraPre31, callSpec31, StdinVtabSlotPool, onceCallIncompleteSpec,
        stdinInitClosureCustomPre]
      have hfront :
          (ptsToU64 r.sp .full r.x8 ∗
            ptsToU64 (r.sp + 8#64) .full r.x9 ∗
            ptsToU64 (r.sp + 16#64) .full r.x10 ∗
            (⌜r.sp = rb.sp - 48#64 ∧ r.x0 = stdinInstanceAddr pl + 48#64 ∧
              r.x3 = pl.atomAddr stdinInitVtableDataAtom.id ∧
              r.x8 = stdinInstanceAddr pl ∧ r.x10 = rb.sp - 48#64⌝ ∗
              ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
              ptsToU64 (pl.atomAddr stdinInitVtableDataAtom.id + 0x20#64) .discarded
                (pl.atomAddr stdinInitClosureAtom.id) ∗
              StdinPayloadZero pl ∗
              ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
              heapPre)) =
          (⌜r.sp = rb.sp - 48#64 ∧ r.x0 = stdinInstanceAddr pl + 48#64 ∧
              r.x3 = pl.atomAddr stdinInitVtableDataAtom.id ∧
              r.x8 = stdinInstanceAddr pl ∧ r.x10 = rb.sp - 48#64⌝ ∗
            (ptsToU64 r.sp .full r.x8 ∗
              ptsToU64 (r.sp + 8#64) .full r.x9 ∗
              ptsToU64 (r.sp + 16#64) .full r.x10 ∗
              ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
              ptsToU64 (pl.atomAddr stdinInitVtableDataAtom.id + 0x20#64) .discarded
                (pl.atomAddr stdinInitClosureAtom.id) ∗
              StdinPayloadZero pl ∗
              ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
              heapPre)) := by ac_rfl
      rw [hfront]
      apply pure_sepConj_elim_left; intro ⟨hrsp, hrx0, hrx3, hrx8, hrx10⟩
      rw [hrsp, hrx0, hrx3, hrx8, hrx10]
      sep_cancel
      exact ⟨hcl_al, hcl_8, hspf_al, by omega, hbase_ne, hbase_al, hbase_bnd⟩)
    (fun r r' _ => by
      dsimp only [outPost31, callSpec31, onceCallIncompleteSpec, stdinInitClosureCustomPost]
      sep_cancel)
    honce_ok
  have hout31_x16 : (outlinedFunction31EnvSpec callSpec31.stackNeed extraPre31 outPost31).FrameX16 :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hout31_x30 : (outlinedFunction31EnvSpec callSpec31.stackNeed extraPre31 outPost31).FrameX30 :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  dsimp only [extraPre31, outPost31, callSpec31, onceCallIncompleteSpec] at hout31_ok hout31_x16 hout31_x30
  sym_call hout31_ok
  sym_steps
  sym_stack_free
  rw [show 128 + allocStackNeed + 48 = 176 + allocStackNeed by omega]
  unfold StdinInstanceReady
  sym_ret

theorem stdin_initialize_incomplete_pool_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : RustStdPlacement pl)
    (hcode_rs : ctx ⊢ RustStdCodeCtx pl)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap m.Block 0 physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stdinInitializeAtom.id) ctx
      (stdinInitializeIncompletePoolSpec pl m initHeap dqLse lseFlag
        physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded stdinInitializeAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_clos : ctx ⊢ CodeAtomLoaded stdinInitClosureAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_out72 : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_72Atom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_out31 : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_31Atom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_once :
      ctx ⊢ CodeAtomLoaded
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl :=
    Entails.trans hcode_rs
      (by dsimp only [RustStdCodeCtx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
  have hcode_cas : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl :=
    Entails.trans hcode_rs
      (by dsimp only [RustStdCodeCtx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
  have hcode_swp : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl :=
    Entails.trans hcode_rs
      (by dsimp only [RustStdCodeCtx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
  have hvtab : ctx ⊢ RODataAtomLoaded stdinInitVtableDataAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hgen := stdin_initialize_incomplete_custom_atom_ok m
    (⌜Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
      initHeap 0 physAvail slotsAvail)
    (initHeap 1 (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP))
    dqLse lseFlag allocStackNeed
    hcode hcode_clos hcode_out72 hcode_out31 hcode_once hcode_cas hcode_swp hvtab
    hpl.sym_once_call hpl.sym_cas4_acq hpl.sym_swp4_rel
    hpl.ven_stdin_init_out72 hpl.ven_stdin_init_out31 hpl.ven_out31_10
    hpl.ven_stdin_clos_shim hpl.ven_stdin_clos_alloc
    hpl.ven_once_60 hpl.ven_once_1f4 hpl.ven_once_124
    hshim (rdlAllocInitStep_to_stdinBuf m initHeap physAvail slotsAvail allocStackNeed halloc)
  exact hgen.conseq (Nat.le_refl (176 + allocStackNeed))
    (fun _ => by
      dsimp only [stdinInitializeIncompletePoolSpec, stdinInitializeIncompleteCustomSpec]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ => ?_
      refine pure_sepConj_intro_left ⟨h1, h2, h3⟩ ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨h4, h5⟩ Entails.rfl)))))
    (fun _ _ => by
      dsimp only [stdinInitializeIncompletePoolSpec, stdinInitializeIncompleteCustomSpec]
      exact Entails.rfl)

def stdinFirstCustomInitSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (heapPre heapPost : SepProp)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (allocStackNeed : Nat) : AbiSpec where
  stackNeed := 192 + allocStackNeed
  pre := fun _ =>
    ⌜stdinInstanceAddr pl ≠ 0#64⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    RWDataAtomInit stdinInstanceAtom pl ∗
    heapPre
  post := fun _ rb' =>
    ⌜rb'.x0 = stdinInstanceAddr pl⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinInstanceReady pl m ∗
    heapPost

#derive_abi_frames stdinFirstCustomInitSpec

theorem stdin_first_custom_init_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (heapPre heapPost : SepProp)
    (dqLse : Dfrac) (lseFlag : BitVec 8) (allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stdinAtom pl)
    (hven_init : pl.veneerAt stdinAtom.id 0x24 = none)
    (hinit : AbiCallOk onExit (pl.atomAddr stdinInitializeAtom.id) ctx
      (stdinInitializeIncompleteCustomSpec pl m heapPre heapPost dqLse lseFlag allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stdinAtom.id) ctx
      (stdinFirstCustomInitSpec pl m heapPre heapPost dqLse lseFlag allocStackNeed) := by
  let initAbi := stdinInitializeIncompleteCustomSpec pl m heapPre heapPost dqLse lseFlag
    allocStackNeed
  let initV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 0 0
    pre := fun _ => initAbi.pre default
    post := fun _ rv => ⌜rv = []⌝ ∗ initAbi.post default default
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun s => if s == 1 then stdinInstanceAddr pl else 0#64
    calls := fun sym cc spec => sym = 0 ∧ cc = ccId_gpr 0 0 ∧ spec = initV4
    callsInd := fun _ _ _ => False
  }
  have hLower := stdin_lower_l2 (onExit := onExit) (envCtx := envCtx) (176 + allocStackNeed)
    hcode hven_init
    (by simp [envCtx, stdinInstanceAddr, stdinInstanceAtom,
      rNvNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin8INSTANCEAtom])
    (fun spec ⟨_, _, hsp⟩ => by
      subst hsp
      refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc0_0) (stackNeed := 176 + allocStackNeed)
        (flavor := .sysv) rfl (Nat.le_refl _) (fun _ => Entails.rfl)
        (fun _ _ => by
          change initAbi.post _ _ ⊢ ⌜([] : List Val) = []⌝ ∗ initAbi.post default default
          dsimp only [initAbi, stdinInitializeIncompleteCustomSpec]; sep_cancel) hinit⟩)
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 0 1
    pre := fun args =>
      ⌜args = []⌝ ∗
      (stdinFirstCustomInitSpec pl m heapPre heapPost dqLse lseFlag allocStackNeed).pre default
    post := fun _ rets =>
      ⌜rets = [.int .w64 (stdinInstanceAddr pl)]⌝ ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      StdinInstanceReady pl m ∗
      heapPost
  }
  refine abiCallOk_of_abiLowerSoundTermNoTpidr_conseq
    (v4Spec := v4Spec)
    (show 16 + (176 + allocStackNeed) ≤ 192 + allocStackNeed by omega)
    (fun _ => pure_sepConj_intro_left rfl Entails.rfl)
    (fun _ rb' => by
      change (⌜([.int .w64 rb'.x0] : List Val) = [.int .w64 (stdinInstanceAddr pl)]⌝ ∗ _) ⊢ _
      refine pure_sepConj_elim_left fun hr => ?_
      have hx0 : rb'.x0 = stdinInstanceAddr pl := by
        have h := congrArg (fun l => l[0]?) hr
        simpa using h
      dsimp only [stdinFirstCustomInitSpec]
      exact pure_sepConj_intro_left hx0 Entails.rfl)
    hLower
    (fun args ab => by
      change ((⌜args = []⌝ ∗
          (stdinFirstCustomInitSpec pl m heapPre heapPost dqLse lseFlag allocStackNeed).pre default) ∗ emp) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } stdin_l2 ab
          (fun rets => |==> (emp ∗
            (⌜rets = [.int .w64 (stdinInstanceAddr pl)]⌝ ∗
             ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
             StdinInstanceReady pl m ∗
             heapPost)))
          _ _ args
      refine Entails.trans (by sep_cancel :
        ((⌜args = []⌝ ∗
          (stdinFirstCustomInitSpec pl m heapPre heapPost dqLse lseFlag allocStackNeed).pre default) ∗ emp) ⊢
        ⌜args = []⌝ ∗
        (stdinFirstCustomInitSpec pl m heapPre heapPost dqLse lseFlag allocStackNeed).pre default) ?_
      refine pure_sepConj_elim_left fun hargs => ?_
      subst hargs
      dsimp only [stdinFirstCustomInitSpec]
      have hsplit := stdinInstance_rwInit_split pl
      dsimp only at hsplit
      let R_rest : SepProp :=
        ⌜stdinInstanceAddr pl ≠ 0#64⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        heapPre
      refine Entails.trans (by dsimp only [R_rest]; sep_cancel)
        (Entails.trans (sepConj_mono_left R_rest hsplit) ?_)
      refine Entails.trans (by dsimp only [R_rest]; sep_cancel :
        ((⌜(stdinInstanceAddr pl).toNat % 8 = 0 ∧ (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48⌝ ∗
          StdinPayloadZero pl ∗
          ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
          ptsTo (stdinInstanceAddr pl + 52#64) .full (List.replicate 4 0#8)) ∗ R_rest) ⊢
        ⌜(stdinInstanceAddr pl).toNat % 8 = 0 ∧ (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48⌝ ∗
        ⌜stdinInstanceAddr pl ≠ 0#64⌝ ∗
        (ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
          (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
           StdinPayloadZero pl ∗
           ptsTo (stdinInstanceAddr pl + 52#64) .full (List.replicate 4 0#8) ∗
           heapPre))) ?_
      refine pure_sepConj_elim_left fun ⟨hbase_al, hbase_bnd⟩ =>
        pure_sepConj_elim_left fun hbase_ne => ?_
      exact stdin_wp envCtx { tlsBase := 0#64 } ab _ (stdinInstanceAddr pl)
        initV4 _ (initAbi.post default default) _ _ rfl
        (stdinInstance_once_align hbase_al hbase_bnd)
        ⟨rfl, rfl, rfl⟩
        (by
          dsimp only [initV4, initAbi, stdinInitializeIncompleteCustomSpec]
          refine pure_sepConj_intro_left ⟨hbase_ne, hbase_al, hbase_bnd⟩ ?_
          sep_cancel)
        (fun _ => Entails.rfl)
        (by
          refine Entails.trans ?_ (bupd_intro _)
          dsimp only [initAbi, stdinInitializeIncompleteCustomSpec]
          sep_cancel))

/-- Cold-start `std::io::stdio::stdin()` pool initialization parameterized directly over
    `__rust_no_alloc_shim_is_unstable_v2` and `__rust_alloc` (`initHeap 0 → initHeap 1`). -/
theorem stdin_first_pool_init_rust_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : RustStdPlacement pl)
    (hcode_rs : ctx ⊢ RustStdCodeCtx pl)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap m.Block 0 physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr stdinSym) ctx
      (stdinFirstPoolInitSpec pl m initHeap dqLse lseFlag physAvail slotsAvail allocStackNeed) := by
  rw [hpl.sym_stdin]
  have hcode : ctx ⊢ CodeAtomLoaded stdinAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hinit_pool := stdin_initialize_incomplete_pool_atom_ok m initHeap dqLse lseFlag
    physAvail slotsAvail allocStackNeed hpl hcode_rs hshim halloc
  have hinit : AbiCallOk onExit (pl.atomAddr stdinInitializeAtom.id) ctx
      (stdinInitializeIncompleteCustomSpec pl m
        (⌜Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
          initHeap 0 physAvail slotsAvail)
        (initHeap 1 (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP)
          (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP))
        dqLse lseFlag allocStackNeed) :=
    hinit_pool.conseq (Nat.le_refl (176 + allocStackNeed))
      (fun _ => by
        dsimp only [stdinInitializeIncompleteCustomSpec, stdinInitializeIncompletePoolSpec]
        refine pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => ?_
        have hfront : ∀ {A B C D E : SepProp} {φ : Prop},
            (A ∗ B ∗ C ∗ D ∗ (⌜φ⌝ ∗ E)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E)) := fun {_ _ _ _ _ _} => by ac_rfl
        rw [hfront]
        refine pure_sepConj_elim_left fun ⟨h4, h5⟩ => ?_
        exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5⟩ Entails.rfl)
      (fun _ _ => by
        dsimp only [stdinInitializeIncompleteCustomSpec, stdinInitializeIncompletePoolSpec]
        exact Entails.rfl)
  have hgen := stdin_first_custom_init_atom_ok m
    (⌜Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
      initHeap 0 physAvail slotsAvail)
    (initHeap 1 (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP))
    dqLse lseFlag allocStackNeed hcode hpl.ven_stdin_init hinit
  exact hgen.conseq (Nat.le_refl (192 + allocStackNeed))
    (fun _ => by
      dsimp only [stdinFirstPoolInitSpec, stdinFirstCustomInitSpec]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => ?_
      refine pure_sepConj_intro_left h1 ?_
      exact sepConj_mono_right _ (sepConj_mono_right _
        (pure_sepConj_intro_left ⟨h2, h3⟩ Entails.rfl)))
    (fun _ _ => by
      dsimp only [stdinFirstPoolInitSpec, stdinFirstCustomInitSpec]
      exact Entails.rfl)

/-- Cold-start `std::io::stdio::stdin()` pool initialization stepping `initHeap 0` to `initHeap 1`
    directly from `mallocInitStepSpec` (`0 → 1`) and `RustStdAllocShimFwd`. -/
@[fn_spec "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin"]
theorem stdin_first_pool_init_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx extraCtx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : RustStdPlacement pl)
    (hcode_rs : ctx ⊢ RustStdCodeCtx pl)
    (hextra : ctx ⊢ extraCtx)
    (hfwd : RustStdAllocShimFwd onExit pl extraCtx)
    (halloc01 : ∀ pa sa : Nat,
      AbiCallOk onExit (pl.symAddr "malloc") ctx
        (mallocInitStepSpec initHeap m.Block 0 pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr stdinSym) ctx
      (stdinFirstPoolInitSpec pl m initHeap dqLse lseFlag physAvail slotsAvail allocStackNeed) := by
  have hrdl_code : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hrdl_ok := rdl_alloc_init_step_sym_ok initHeap m.Block 0 physAvail slotsAvail allocStackNeed
    hpl.sym_rdl_alloc hrdl_code hpl.ven_rdl_alloc (halloc01 physAvail slotsAvail)
  exact stdin_first_pool_init_rust_sym_ok m initHeap dqLse lseFlag
    physAvail slotsAvail allocStackNeed hpl hcode_rs
    (AbiCallOk.mono_ctx hextra hfwd.no_alloc_shim_ok)
    (hfwd.rust_alloc_fwd hextra hrdl_ok)

end VerifiedLibraries.RustStd

end
