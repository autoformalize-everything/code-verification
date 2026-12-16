/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.IfaceBase
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed

/-!
# Parametric Crate-Local Rust Allocator Shim Templates (`VerifiedLibraries.RustStd.Proofs.Alloc.AllocShimTemplates`)

Byte- and relocation-matched templates verifying the five `rustc`-generated global allocator
shim atoms (`___rust_alloc`, `___rust_dealloc`, `___rust_realloc`, `___rust_alloc_zeroed`, and
`___rust_no_alloc_shim_is_unstable_v2`) for any binary crate, plus the turnkey
`mkRustAllocShimDeps` builder wiring `MallocngIface` through `VerifiedLibraries.RustStd`'s
`___rdl_*` default allocator implementations into `RustStdAllocShimDeps`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

public section

/-! ## 1. Shape Predicates & 5-Atom Allocator Shim Bundle -/

/-- Shape-matching predicate for a 4-byte `b targetSym` `.jump26` tail-call shim atom. -/
structure RustAllocShimJumpAtomOk (targetSym : String) (atom : CodeAtom) : Prop where
  reloc_ok : relocSiteAt atom.relocs 0 =
    some { offset := 0, kind := .jump26, target := .sym targetSym false, addend := 0 } := by decide
  word0_ok : (word32OfBytesLE atom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide
  align_ok : Nat.max atom.align 4 % 4 = 0 := by decide

/-- Shape-matching predicate for a 4-byte `ret` (`0xd65f03c0`) no-op allocator marker shim atom. -/
structure RustNoAllocShimAtomOk (atom : CodeAtom) : Prop where
  len_ok : 4 ≤ atom.bytes.length := by decide
  reloc_ok : relocSiteAt atom.relocs 0 = none := by decide
  align_ok : Nat.max atom.align 4 % 4 = 0 := by decide
  word0_ok : word32OfBytesLE atom.bytes 0 = 0xd65f03c0#32 := by decide

/-- Bundle of the five `rustc`-generated binary-crate allocator shim `CodeAtom`s. -/
structure RustAllocShimAtoms where
  allocAtom : CodeAtom
  deallocAtom : CodeAtom
  reallocAtom : CodeAtom
  allocZeroedAtom : CodeAtom
  noAllocShimAtom : CodeAtom

/-- Combined byte/relocation shape predicate for all five allocator shim atoms. -/
structure RustAllocShimAtomsOk (atoms : RustAllocShimAtoms) : Prop where
  alloc_ok : RustAllocShimJumpAtomOk rdlAllocSym atoms.allocAtom := by exact {}
  dealloc_ok : RustAllocShimJumpAtomOk rdlDeallocSym atoms.deallocAtom := by exact {}
  realloc_ok : RustAllocShimJumpAtomOk rdlReallocSym atoms.reallocAtom := by exact {}
  alloc_zeroed_ok : RustAllocShimJumpAtomOk rdlAllocZeroedSym atoms.allocZeroedAtom := by exact {}
  no_alloc_shim_ok : RustNoAllocShimAtomOk atoms.noAllocShimAtom := by exact {}

/-- Static symbol-to-atom and non-veneer placement obligations for the five allocator shim atoms. -/
structure RustAllocShimPlacement (atoms : RustAllocShimAtoms) (pl : LinkPlacement) : Prop where
  sym_rust_alloc : pl.symAddr rustAllocSym = pl.atomAddr atoms.allocAtom.id := by decide
  sym_rust_dealloc : pl.symAddr rustDeallocSym = pl.atomAddr atoms.deallocAtom.id := by decide
  sym_rust_realloc : pl.symAddr rustReallocSym = pl.atomAddr atoms.reallocAtom.id := by decide
  sym_rust_alloc_zeroed :
    pl.symAddr rustAllocZeroedSym = pl.atomAddr atoms.allocZeroedAtom.id := by decide
  sym_rust_no_alloc_shim :
    pl.symAddr rustNoAllocShimSym = pl.atomAddr atoms.noAllocShimAtom.id := by decide
  ven_rust_alloc : pl.veneerAt atoms.allocAtom.id 0x0 = none := by decide
  ven_rust_dealloc : pl.veneerAt atoms.deallocAtom.id 0x0 = none := by decide
  ven_rust_realloc : pl.veneerAt atoms.reallocAtom.id 0x0 = none := by decide
  ven_rust_alloc_zeroed : pl.veneerAt atoms.allocZeroedAtom.id 0x0 = none := by decide

/-- Persistent code context bundling all five binary-crate allocator shim atoms. -/
@[expose] def RustAllocShimCtx (atoms : RustAllocShimAtoms) (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded atoms.allocAtom pl ∗
  CodeAtomLoaded atoms.deallocAtom pl ∗
  CodeAtomLoaded atoms.reallocAtom pl ∗
  CodeAtomLoaded atoms.allocZeroedAtom pl ∗
  CodeAtomLoaded atoms.noAllocShimAtom pl

instance instSepPersistentRustAllocShimCtx (atoms : RustAllocShimAtoms) (pl : LinkPlacement) :
    SepPersistent (RustAllocShimCtx atoms pl) := by
  unfold RustAllocShimCtx
  infer_instance

/-! ## 2. Parametric Byte-Matched Shim Lifting Templates -/

/-- Atom-addressed tail-jump template for any 4-byte `b targetSym` allocator shim atom. -/
theorem rust_alloc_shim_jump_template_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {targetSym : String}
    {spec : AbiSpec}
    (hok : RustAllocShimJumpAtomOk targetSym atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr targetSym) ctx spec) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec :=
  alloc_shim_tail_jump26_ok hcode hok.reloc_ok hok.word0_ok hok.align_ok hven hcallee

/-- Symbol-addressed tail-jump template for any 4-byte `b targetSym` allocator shim atom. -/
theorem rust_alloc_shim_jump_template_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {shimSym targetSym : String}
    {spec : AbiSpec}
    (hok : RustAllocShimJumpAtomOk targetSym atom)
    (hsym : pl.symAddr shimSym = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0x0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr targetSym) ctx spec) :
    AbiCallOk onExit (pl.symAddr shimSym) ctx spec :=
  rust_alloc_shim_tail_jump26_sym_ok hsym hcode hok.reloc_ok hok.word0_ok hok.align_ok hven hcallee

/-- Atom-addressed template for any 4-byte `ret` `___rust_no_alloc_shim_is_unstable_v2` atom. -/
theorem rust_no_alloc_shim_template_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hok : RustNoAllocShimAtomOk atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx rustNoAllocShimSpec :=
  rust_no_alloc_shim_atom_ok hcode hok.len_ok hok.reloc_ok hok.align_ok hok.word0_ok

/-- Symbol-addressed template for any 4-byte `ret` `___rust_no_alloc_shim_is_unstable_v2` atom. -/
theorem rust_no_alloc_shim_template_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hok : RustNoAllocShimAtomOk atom)
    (hsym : pl.symAddr rustNoAllocShimSym = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec :=
  rust_no_alloc_shim_sym_ok hsym hcode hok.len_ok hok.reloc_ok hok.align_ok hok.word0_ok

/-- Parametric tail-jump lifting for `___rust_alloc` over any `___rdl_alloc` contract. -/
theorem rust_alloc_parametric_template_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {spec : AbiSpec}
    (hok : RustAllocShimJumpAtomOk rdlAllocSym atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hsym : pl.symAddr rustAllocSym = pl.atomAddr atom.id)
    (hven : pl.veneerAt atom.id 0x0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr rdlAllocSym) ctx spec) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx spec :=
  rust_alloc_shim_jump_template_sym_ok hok hsym hcode hven hcallee

/-- Parametric tail-jump lifting for `___rust_dealloc` over any `___rdl_dealloc` contract. -/
theorem rust_dealloc_parametric_template_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {spec : AbiSpec}
    (hok : RustAllocShimJumpAtomOk rdlDeallocSym atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hsym : pl.symAddr rustDeallocSym = pl.atomAddr atom.id)
    (hven : pl.veneerAt atom.id 0x0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr rdlDeallocSym) ctx spec) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx spec :=
  rust_alloc_shim_jump_template_sym_ok hok hsym hcode hven hcallee

/-- Parametric tail-jump lifting for `___rust_realloc` over any `___rdl_realloc` contract. -/
theorem rust_realloc_parametric_template_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {spec : AbiSpec}
    (hok : RustAllocShimJumpAtomOk rdlReallocSym atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hsym : pl.symAddr rustReallocSym = pl.atomAddr atom.id)
    (hven : pl.veneerAt atom.id 0x0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr rdlReallocSym) ctx spec) :
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx spec :=
  rust_alloc_shim_jump_template_sym_ok hok hsym hcode hven hcallee

/-- Parametric tail-jump lifting for `___rust_alloc_zeroed` over any `___rdl_alloc_zeroed` spec. -/
theorem rust_alloc_zeroed_parametric_template_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {spec : AbiSpec}
    (hok : RustAllocShimJumpAtomOk rdlAllocZeroedSym atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hsym : pl.symAddr rustAllocZeroedSym = pl.atomAddr atom.id)
    (hven : pl.veneerAt atom.id 0x0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr rdlAllocZeroedSym) ctx spec) :
    AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx spec :=
  rust_alloc_shim_jump_template_sym_ok hok hsym hcode hven hcallee

/-! ## 3. `MallocngIface` Wiring & Turnkey `RustStdAllocShimDeps` Constructor -/

/-- `MallocngIface`-backed specialization of `___rust_alloc` for any shape-checked shim atom. -/
theorem rust_alloc_template_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (m : MallocngIface onExit pl) (physAvail slotsAvail : Nat)
    (hok : RustAllocShimJumpAtomOk rdlAllocSym atom)
    (hsym_shim : pl.symAddr rustAllocSym = pl.atomAddr atom.id)
    (hsym_rdl : pl.symAddr rdlAllocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id)
    (hshim : ctx ⊢ CodeAtomLoaded atom pl)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hm : ctx ⊢ m.Ctx)
    (hven_shim : pl.veneerAt atom.id 0x0 = none)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) :=
  rust_alloc_shim_ok m physAvail slotsAvail hsym_shim hsym_rdl hshim hrdl hm
    hok.reloc_ok hok.word0_ok hok.align_ok hven_shim hven_rdl

/-- `MallocngIface`-backed specialization of `___rust_dealloc` for any shape-checked shim atom. -/
theorem rust_dealloc_template_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (m : MallocngIface onExit pl) (refund physAvail slotsAvail : Nat)
    (hok : RustAllocShimJumpAtomOk rdlDeallocSym atom)
    (hsym_shim : pl.symAddr rustDeallocSym = pl.atomAddr atom.id)
    (hsym_rdl : pl.symAddr rdlDeallocSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
    (hshim : ctx ⊢ CodeAtomLoaded atom pl)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm : ctx ⊢ m.Ctx)
    (hven_shim : pl.veneerAt atom.id 0x0 = none)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBudgetSpec m.Heap m.Block refund physAvail slotsAvail m.freeStackNeed) :=
  rust_dealloc_shim_ok m refund physAvail slotsAvail hsym_shim hsym_rdl hshim hrdl hm
    hok.reloc_ok hok.word0_ok hok.align_ok hven_shim hven_rdl

/-- `MallocngIface`-backed block-deallocation specialization of `___rust_dealloc`. -/
theorem rust_dealloc_block_template_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hok : RustAllocShimJumpAtomOk rdlDeallocSym atom)
    (hsym_shim : pl.symAddr rustDeallocSym = pl.atomAddr atom.id)
    (hsym_rdl : pl.symAddr rdlDeallocSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id)
    (hshim : ctx ⊢ CodeAtomLoaded atom pl)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hm : ctx ⊢ m.Ctx)
    (hven_shim : pl.veneerAt atom.id 0x0 = none)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom.id 0x0 = none) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec m.Heap m.Block ptr req physAvail slotsAvail m.freeStackNeed) :=
  rust_dealloc_block_shim_ok m ptr req physAvail slotsAvail hsym_shim hsym_rdl hshim hrdl hm
    hok.reloc_ok hok.word0_ok hok.align_ok hven_shim hven_rdl

/-- `MallocngIface`-backed specialization of `___rust_realloc` for any shape-checked shim atom. -/
theorem rust_realloc_template_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (m : MallocngIface onExit pl) (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail : Nat)
    (hok : RustAllocShimJumpAtomOk rdlReallocSym atom)
    (hsym_shim : pl.symAddr rustReallocSym = pl.atomAddr atom.id)
    (hsym_rdl : pl.symAddr rdlReallocSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id)
    (hshim : ctx ⊢ CodeAtomLoaded atom pl)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    (hm : ctx ⊢ m.Ctx)
    (hven_shim : pl.veneerAt atom.id 0x0 = none)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none) :
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rdlReallocGrowSpec m.Heap m.Block ptr bs oldReq physAvail slotsAvail
        (Nat.max 64 m.reallocStackNeed)) :=
  rust_realloc_shim_ok m ptr bs oldReq physAvail slotsAvail hsym_shim hsym_rdl hshim hrdl hm
    hok.reloc_ok hok.word0_ok hok.align_ok hven_shim hven_rdl

/-- `callocNonOomSpec`-backed specialization of `___rust_alloc_zeroed` for any shape-checked shim. -/
theorem rust_alloc_zeroed_template_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (maxReq physAvail slotsAvail callocStack : Nat)
    (hok : RustAllocShimJumpAtomOk rdlAllocZeroedSym atom)
    (hsym_shim : pl.symAddr rustAllocZeroedSym = pl.atomAddr atom.id)
    (hsym_rdl : pl.symAddr rdlAllocZeroedSym =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id)
    (hshim : ctx ⊢ CodeAtomLoaded atom pl)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom pl)
    (hven_shim : pl.veneerAt atom.id 0x0 = none)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc18_rdl_alloc_zeroedAtom.id 0x38 = none)
    (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec heap block maxReq physAvail slotsAvail callocStack)) :
    AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack)) :=
  rust_alloc_zeroed_shim_ok heap block maxReq physAvail slotsAvail callocStack
    hsym_shim hsym_rdl hshim hrdl hok.reloc_ok hok.word0_ok hok.align_ok
    hven_shim hven_rdl hcalloc

/-- Construct `RustStdAllocShimDeps` for `mkRustStdIface` from any shape-checked crate-local
    `RustAllocShimAtoms`, `MallocngIface`, `RustStdPlacement pl`, and `RustAllocShimPlacement`. -/
def mkRustAllocShimDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {extraCtx : SepProp} [SepPersistent extraCtx]
    (atoms : RustAllocShimAtoms) (hok : RustAllocShimAtomsOk atoms)
    (m : MallocngIface onExit pl)
    (hpl_rs : RustStdPlacement pl) (hpl_shim : RustAllocShimPlacement atoms pl)
    (hshims_ctx : extraCtx ⊢ RustAllocShimCtx atoms pl)
    (hm_ctx : extraCtx ⊢ m.Ctx)
    (hrdl_alloc : extraCtx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hrdl_dealloc : extraCtx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_deallocAtom pl)
    (hrdl_realloc : extraCtx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl) :
    RustStdAllocShimDeps onExit pl extraCtx m where
  allocStackNeed := m.mallocStackNeed
  deallocStackNeed := m.freeStackNeed
  reallocStackNeed := Nat.max 64 m.reallocStackNeed
  no_alloc_shim_ok :=
    rust_no_alloc_shim_template_sym_ok hok.no_alloc_shim_ok hpl_shim.sym_rust_no_alloc_shim
      (Entails.trans hshims_ctx (by dsimp only [RustAllocShimCtx]; sep_cancel))
  rust_alloc_ok := fun physAvail slotsAvail =>
    rust_alloc_template_sym_ok m physAvail slotsAvail hok.alloc_ok
      hpl_shim.sym_rust_alloc hpl_rs.sym_rdl_alloc
      (Entails.trans hshims_ctx (by dsimp only [RustAllocShimCtx]; sep_cancel))
      hrdl_alloc hm_ctx hpl_shim.ven_rust_alloc hpl_rs.ven_rdl_alloc
  rust_dealloc_block_ok := fun ptr req physAvail slotsAvail =>
    rust_dealloc_block_template_sym_ok m ptr req physAvail slotsAvail hok.dealloc_ok
      hpl_shim.sym_rust_dealloc hpl_rs.sym_rdl_dealloc
      (Entails.trans hshims_ctx (by dsimp only [RustAllocShimCtx]; sep_cancel))
      hrdl_dealloc hm_ctx hpl_shim.ven_rust_dealloc hpl_rs.ven_rdl_dealloc
  rust_realloc_ok := fun ptr bs oldReq physAvail slotsAvail =>
    rust_realloc_template_sym_ok m ptr bs oldReq physAvail slotsAvail hok.realloc_ok
      hpl_shim.sym_rust_realloc hpl_rs.sym_rdl_realloc
      (Entails.trans hshims_ctx (by dsimp only [RustAllocShimCtx]; sep_cancel))
      hrdl_realloc hm_ctx hpl_shim.ven_rust_realloc hpl_rs.ven_rdl_realloc

end

end VerifiedLibraries.RustStd
