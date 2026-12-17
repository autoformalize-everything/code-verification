/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.CcTable
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Generated.Io.UnixStdoutWriteAllV4

/-!
# V4 L1/L2 Lowering Certificate for `<unix::Stdout as Write>::write_all` (`Io.UnixStdoutWriteAllV4`)

Exports kernel-verified L2 IR (`unix_stdout_write_all_l2`) and placement-generic `NoTpidr`
lowering soundness (`unix_stdout_write_all_lower_l2`) using `gotRefs` for `OS_FUNCTIONS` and
live-only veneers.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Io.UnixStdoutWriteAllV4

open Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.RustStd

private theorem ctx_entails_emp (P : SepProp) : P ⊢ emp := by
  have h := sepConj_elim_right P emp
  rwa [sepConj_emp] at h

private theorem unix_stdout_write_all_live_reloc_offs :
    ∀ r ∈ rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      isLiveAtomOffset unix_stdout_write_all_hints r.offset →
      r.offset = 0x64 := by
  dsimp only [isLiveAtomOffset]
  decide

theorem unix_stdout_write_all_lower_l2
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx]
    (envCtx : Arm64EnvCtx) (maxCalleeStack writeStack : Nat)
    (hWriteLe : writeStack ≤ maxCalleeStack)
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom pl)
    (hGot : ctx ⊢ GotSlotFrozen pl
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
    (hven_write : pl.veneerAt
      rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id
      0x64 = none)
    (hCallWrite : ∀ spec, envCtx.calls 0 (ccId_gpr 3 1) spec →
      pl.isUndefWeakTarget (.sym "write" false) = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.symAddr "write")
        (V4CallSpec.toCallSpec (CallSig.c 3 1 writeStack .sysv) spec)))
    (hSym1 : envCtx.symAddr 1 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381AtomId)
    (hSym2 : envCtx.symAddr 2 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId)
    (hSym3 : envCtx.symAddr 3 = pl.gotSlot
      (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false)) :
    Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id)
      ctx envCtx cc2_1 (112 + maxCalleeStack) .sysv unix_stdout_write_all_l2 := by
  have hVen : ctx ⊢ AtomLiveVeneersLoaded
      rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom
      unix_stdout_write_all_hints pl :=
    Entails.trans (ctx_entails_emp ctx) (atomLiveVeneersLoaded_of_relocs (by
      intro r hr hkind hlive
      rw [unix_stdout_write_all_live_reloc_offs r hr hkind hlive]
      exact hven_write))
  let calleeStack : Arm64AtomCalleeDesc → Nat := fun _ => writeStack
  have hL1 := arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers onExit
    rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom
    pl ctx rustStdCallConvTable cc2_1 unix_stdout_write_all_hints unix_stdout_write_all_l1 envCtx
    maxCalleeStack calleeStack rfl (by intro l hl; exact hl) (by decide) hCode hVen
    unix_stdout_write_all_cert1
    (by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hWriteLe
      · cases hd)
    (by
      intro d calleeCc sig spec hd hcc hsig hcall
      rcases List.mem_cons.mp hd with rfl | hd
      · have hcc' : calleeCc = cc3_1 := Option.some.inj hcc.symm
        subst hcc'
        have hsig' : sig = CallSig.c 3 1 writeStack .sysv := Option.some.inj hsig.symm
        subst hsig'
        dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl]
        simp only [BitVec.add_zero]
        exact hCallWrite spec hcall
      · cases hd)
    (by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · dsimp only [LinkPlacement.resolveTarget]
        change envCtx.symAddr 1 + 0#64 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_381AtomId + 0#64 + 0#64
        rw [hSym1]; simp only [BitVec.add_zero]
      · rcases List.mem_cons.mp hd with rfl | hd
        · dsimp only [LinkPlacement.resolveTarget]
          change envCtx.symAddr 2 + 0#64 = pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId + 0#64 + 0#64
          rw [hSym2]; simp only [BitVec.add_zero]
        · cases hd)
    (hGotPairs := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · refine ⟨?_, hGot⟩
        change envCtx.symAddr 3 + 0#64 = pl.gotSlot _
        rw [hSym3, BitVec.add_zero]
      · cases hd)
  have hRef : FnRefinesTerm arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
      unix_stdout_write_all_l2 unix_stdout_write_all_l1 :=
    checkRaise_sound_term arm64V4Arch .erased emp
      (AtomSep.IPM.instIsPersistentEmp (L := arm64V4Arch.logic)).persistent
      unix_stdout_write_all_l1 unix_stdout_write_all_l2 L2Hints.default
      (by intro _ _ h; cases h) (by intro _ _ h; cases h) unix_stdout_write_all_cert2
  exact (Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (fnHi := unix_stdout_write_all_l2) (fnLo := unix_stdout_write_all_l1) rfl
    (ctx_entails_emp ctx) hRef hL1).forget

end VerifiedLibraries.RustStd.Io.UnixStdoutWriteAllV4
