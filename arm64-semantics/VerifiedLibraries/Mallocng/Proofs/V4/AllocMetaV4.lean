/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.Mallocng.Generated.V4.AllocMetaV4
public import VerifiedLibraries.Mallocng.Proofs.Inv
public import VerifiedLibraries.Mallocng.Proofs.CcTable

import ProofLib.Core.V4.L2.Raise

/-!
# ProofLib V4 Certificates for `__malloc_alloc_meta` (`AllocMetaV4`)

Placement-generic lowering soundness (`allocMetaV4_lower_l2`) for `malloc_alloc_metaAtom`
(`190` insns, `37` blocks, `80`-byte stack frame with `8`-byte `localAlloca 0` at `sp + 0x48`,
`3` `SYS_BRK` syscalls, and `.call26` callees `memcpy`, `__mmap`, `mprotect`), assembling the
out-of-source generated Cert 1 and Cert 2 certificates from `Generated/V4/AllocMetaV4`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable

open AtomSep AtomSep.ObjLink ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4

public section

/-- Stack frame chunk layout of `malloc_alloc_metaAtom` (`80` bytes: `8` saved regs, `8`B pad,
    `8`B `localAlloca 0` at `entrySp - 8`). -/
@[expose] def allocMetaV4Chunks : List FrameChunk :=
  [.saved, .saved, .saved, .saved, .saved, .saved, .saved, .saved, .pad 8, .localAlloca 0 8]

/-- Live `.call26` callees of `malloc_alloc_metaAtom` (`memcpy`, `__mmap`, `mprotect`). -/
@[expose] def allocMetaV4Callees : List Arm64AtomCalleeDesc := [
  { sym := 0, target := .sym "memcpy" false, addend := 0, ccId := ccId3_1, stackNeed := 0, flavor := .sysv },
  { sym := 1, target := .sym "__mmap" false, addend := 0, ccId := ccId6_1, stackNeed := 64, flavor := .sysv },
  { sym := 2, target := .sym "mprotect" false, addend := 0, ccId := ccId3_1, stackNeed := 48, flavor := .sysv }
]

/-- Static data references of `malloc_alloc_metaAtom` (`__malloc_context`, `__libc`, `__libc + 48`). -/
@[expose] def allocMetaV4DataRefs : List Arm64DataRefDesc := [
  { sym := 10, target := .atom malloc_contextAtomId 0, addend := 0, symAddend := 0 },
  { sym := 11, target := .sym "__libc" false, addend := 0, symAddend := 0 },
  { sym := 11, target := .sym "__libc" false, addend := 48, symAddend := 48 }
]

end

private theorem allocMetaV4_call_reloc_offs :
    ∀ r ∈ malloc_alloc_metaAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset ∈ ([0xa0, 0x16c, 0x1f8, 0x230, 0x238] : List Nat) := by
  decide

private theorem allocMetaV4_veneers_loaded {pl : LinkPlacement} (hpl : MallocngPlacement pl) :
    emp ⊢ ABI.V2.AtomVeneersLoaded malloc_alloc_metaAtom pl := by
  refine ABI.V2.atomVeneersLoaded_of_relocs ?_
  intro r hr hk
  have hoff := allocMetaV4_call_reloc_offs r hr hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hoff
  rcases hoff with h | h | h | h | h <;> rw [h]
  · exact hpl.ven_am_memcpy
  · exact hpl.ven_am_mmap1
  · exact hpl.ven_am_mmap2
  · exact hpl.ven_am_mprotect
  · exact hpl.ven_am_errno

public section

/-- Placement-generic L2 lowering soundness theorem for `malloc_alloc_metaAtom`
    (`__malloc_alloc_meta`, `stackNeed := 144`), exposing `FrameChunksAbLayout 80 allocMetaV4Chunks`. -/
theorem allocMetaV4_lower_l2
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx)
    (hpl : MallocngPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded malloc_alloc_metaAtom pl)
    (hCalls : ∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : ABI.V2.CallSig) (spec : V4CallSpec SepProp),
      desc ∈ allocMetaV4Callees →
      mallocngCallConvs.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc desc.stackNeed desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ ABI.V2.FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec)))
    (hSymCtx : envCtx.symAddr 10 = pl.atomAddr malloc_contextAtomId)
    (hSymLibc : envCtx.symAddr 11 = pl.symAddr "__libc") :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr malloc_alloc_metaAtom.id)
      ctx envCtx cc0_1 144 .sysv (FrameChunksAbLayout 80 allocMetaV4Chunks) allocMetaV4L2 := by
  have hVen : ctx ⊢ ABI.V2.AtomVeneersLoaded malloc_alloc_metaAtom pl :=
    Entails.trans (affine_elim ctx) (allocMetaV4_veneers_loaded hpl)
  have hPres : ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc0_1.preservedLocs := by
    intro l hl; exact hl
  have hLowerL1 := arm64AtomBridge_abiLowerSoundTermTpidrWith
    onExit malloc_alloc_metaAtom pl ctx mallocngCallConvs cc0_1
    allocMetaV4Hints allocMetaV4L1 envCtx 64 (fun d => d.stackNeed)
    rfl hPres hCode hVen allocMetaV4_cert1
    (by decide)
    (fun desc calleeCc sig spec hd => hCalls desc calleeCc sig spec hd)
    (by
      intro desc hd
      change desc ∈ allocMetaV4DataRefs at hd
      simp only [allocMetaV4DataRefs, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl
      · simp [LinkPlacement.resolveTarget, hSymCtx]
      · simp [LinkPlacement.resolveTarget, hSymLibc]
      · simp [LinkPlacement.resolveTarget, hSymLibc])
  have hPersEmp : arm64V4Arch.logic.Persistent emp := by
    change SepPersistent emp; infer_instance
  have hRef : FnRefinesTerm arm64V4Arch .erased emp hPersEmp
      allocMetaV4L2 allocMetaV4L1 :=
    checkRaise_sound_term arm64V4Arch .erased emp hPersEmp allocMetaV4L1 allocMetaV4L2 .default
      (rodataCtxOk_nil arm64V4Arch emp) (rawTableConsistent_empty arm64V4Arch) allocMetaV4_cert2
  have hLowerL1' : Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr malloc_alloc_metaAtom.id)
      ctx envCtx cc0_1 144 .sysv (FrameChunksAbLayout 80 allocMetaV4Chunks) allocMetaV4L1 := hLowerL1
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (ctxRef := emp)
    (fnHi := allocMetaV4L2) (fnLo := allocMetaV4L1) rfl (affine_elim ctx) hRef hLowerL1'

end

end VerifiedLibraries.Mallocng
