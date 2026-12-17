/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Generated.V4.NontrivialFreeV4
public import VerifiedLibraries.Mallocng.Proofs.Inv
public import VerifiedLibraries.Mallocng.Proofs.CcTable
public import ProofLib.Arm64.V4.Upper

public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.V4

open VerifiedLibraries.Mallocng.CcTable

open Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2 ProofLib.V4 ProofLib.Arm64.V4

@[expose] def nfSelfSym : SymId := 0
@[expose] def nfCtxSym : SymId := 1
@[expose] def nfScSym : SymId := 2

abbrev nfFnBlocks0 : List V4Block := nontrivialFreeFn.blocks.take 18
abbrev nfFnBlocks1 : List V4Block := (nontrivialFreeFn.blocks.drop 18).take 18
abbrev nfFnBlocks2 : List V4Block := (nontrivialFreeFn.blocks.drop 36).take 22
abbrev nfFnBlocks3 : List V4Block := nontrivialFreeFn.blocks.drop 58

private theorem atomVeneersLoaded_nontrivial_free (pl : LinkPlacement) (ctx : SepProp) :
    ctx ⊢ AtomVeneersLoaded nontrivial_freeAtom pl := by
  have h1 : ctx ⊢ emp :=
    Entails.trans (by rw [sepConj_emp]; exact Entails.refl _) (sepConj_elim_right ctx emp)
  exact Entails.trans h1
    (atomVeneersLoaded_of_noCallRelocs (atom := nontrivial_freeAtom) (pl := pl) (by decide))

private theorem cc2_2_preserves_aapcs64 :
    ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ cc2_2.preservedLocs :=
  fun _ hl => hl

private theorem nontrivialFree_noTls : fnUsesTlsBase nontrivialFreeFn = false := by
  decide +kernel

theorem nontrivialFree_lower {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx} {maxCalleeStack : Nat}
    (hpl : MallocngPlacement pl)
    (hCode : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl)
    (hCtxAddr : envCtx.symAddr nfCtxSym = pl.atomAddr malloc_contextAtom.id)
    (hScAddr : envCtx.symAddr nfScSym = pl.atomAddr malloc_size_classesAtom.id)
    (hSelfCall : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc2_2 maxCalleeStack .sysv = some sig →
      envCtx.calls nfSelfSym ccId2_2 spec →
      ctx ⊢ FnSpecAt onExit (pl.atomAddr nontrivial_freeAtom.id)
        (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr nontrivial_freeAtom.id) ctx envCtx cc2_2
      (32 + maxCalleeStack) .sysv
      (FrameChunksAbLayout 32 nontrivialFreeHints.chunks) nontrivialFreeFn := by
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit nontrivial_freeAtom pl ctx
    mallocngCallConvs cc2_2 nontrivialFreeHints nontrivialFreeFn envCtx
    maxCalleeStack (fun _ => maxCalleeStack) rfl cc2_2_preserves_aapcs64 nontrivialFree_noTls hCode
    (atomVeneersLoaded_nontrivial_free pl ctx) nontrivialFree_check_ok
    (fun _ _ => Nat.le_refl _) ?_ ?_
  · intro desc calleeCc sig spec hmem hcc hsig hcall
    simp only [nontrivialFreeHints, List.mem_singleton] at hmem
    subst hmem
    have hcc_eq : calleeCc = cc2_2 := Option.some.inj (hcc.symm.trans rfl)
    subst hcc_eq
    have hid : ({ unit := "mallocng_free", idx := 3 } : AtomId) = nontrivial_freeAtom.id := rfl
    have hres : pl.resolveTarget (.atom { unit := "mallocng_free", idx := 3 } 0) 0 =
        pl.atomAddr nontrivial_freeAtom.id := by
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hid]; bv_omega
    rw [hres]
    exact ⟨by simp [LinkPlacement.isUndefWeakTarget], hSelfCall sig spec hsig hcall⟩
  · intro desc hmem
    simp only [nontrivialFreeHints, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · simp only [LinkPlacement.resolveTarget]
      change envCtx.symAddr nfCtxSym + 0#64 = pl.symAddr "__malloc_context" + 0#64
      rw [hCtxAddr, hpl.sym_malloc_context]
    · simp only [LinkPlacement.resolveTarget]
      change envCtx.symAddr nfCtxSym + BitVec.ofInt 64 848 = pl.symAddr "__malloc_context" + BitVec.ofInt 64 848
      rw [hCtxAddr, hpl.sym_malloc_context]
    · simp only [LinkPlacement.resolveTarget]
      change envCtx.symAddr nfScSym + 0#64 = pl.symAddr "__malloc_size_classes" + 0#64
      rw [hScAddr, hpl.sym_size_classes]

end VerifiedLibraries.Mallocng.V4

end
