/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.CcTable
public import VerifiedLibraries.Mallocng.Proofs.Inv
public import VerifiedLibraries.Mallocng.Generated.FreeDecomp
public import VerifiedLibraries.Mallocng.Generated.V4.LibcFreeV4
public import ProofLib.ABI.V2
public import ProofLib.Arm64.V4.Upper

import VerifiedLibraries.Mallocng.Proofs.ShallowHelpers
import ProofLib.Core.V4.Tactics
import ProofLib.Core.V4.L2.Raise
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 Shallow Certificates for `__libc_free` and `free` (`FreeV4`)

Placement-generic `Arm64AbiLowerSoundTermNoTpidrWith` lowering certificates assembling out-of-source
generated ProofLib V4 IR (`V4Fn`) and Cert 1+2 certificates for:
1. `freeAtom` (`free`, 1-instruction `b __libc_free` tail-call wrapper) + `free_wrap_v4_ok_withErrno`.
2. `libc_freeAtom` (`__libc_free`, 215 instructions / 60 blocks, shrink-wrapped 48-byte frame,
   19 `brk` dead blocks, standalone `ADRP`/`ADD`/`LDR` relocations, `DMB` + `LDAXR w` + `STLXR w`,
   5 direct callees), lowered through generated Cert 1 (`Generated/V4/LibcFreeV4`) + Cert 2.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open VerifiedLibraries.Mallocng.CcTable
open VerifiedLibraries.Mallocng.ShallowHelpers

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

public section

/-! ## 1. `SymId` Tables -/

@[expose] def lfSymMallocContext : SymId := 0
@[expose] def lfSymSizeClasses : SymId := 1
@[expose] def lfSymLibc : SymId := 2
@[expose] def lfSymMallocLock : SymId := 3

@[expose] def lfCallNontrivialFree : SymId := 10
@[expose] def lfCallUnlock : SymId := 11
@[expose] def lfCallErrno : SymId := 12
@[expose] def lfCallMunmap : SymId := 13
@[expose] def lfCallLock : SymId := 14

abbrev freeWrapCallLibcFree : SymId := 0
abbrev freeWrapCcLibcFree : CallConvId := 1

/-! ## 2. `freeAtom` (`free`) Generated V4 `NoTpidrWith` Lowering & Tail-Call Lift (`FreeDecomp`) -/

abbrev freeV4Fn : V4Fn := Generated.FreeDecomp.free_l2

/-- Placement-generic V4 `NoTpidrWith` lowering certificate for `freeAtom` (`0x0: b __libc_free`),
    parameterized by the callee's `stackNeed`. -/
theorem free_v4_lower {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (envCtx : Arm64EnvCtx) (stackNeed : Nat)
    (hCall : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1_0 stackNeed .sysv = some sig →
      envCtx.calls freeWrapCallLibcFree freeWrapCcLibcFree spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_free") (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr freeAtom.id) ctx envCtx
      cc1_0 stackNeed .sysv (FrameChunksAbLayout 0 []) freeV4Fn := by
  have hven : ctx ⊢ AtomVeneersLoaded freeAtom pl :=
    Entails.trans (by sep_frame : ctx ⊢ emp) (atomVeneersLoaded_of_relocs fun r hr _ => by
      have hoff : r.offset = 0x0 := by revert r hr; decide
      rw [hoff]; exact hpl.ven_free)
  have hLower := Generated.FreeDecomp.free_lowerSoundWith onExit pl ctx envCtx
    stackNeed (fun _ => stackNeed) hcode hven (fun _ _ => Nat.le_refl _)
    (fun desc calleeCc sig spec hmem hcc hsig hcall => by
      simp only [Generated.FreeDecomp.free_hints, List.mem_singleton] at hmem
      subst hmem
      have hcc_eq : calleeCc = cc1_0 := Option.some.inj (hcc.symm.trans rfl)
      subst hcc_eq
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using hCall sig spec hsig hcall)
  have hcc : Generated.FreeDecomp.free_cc = cc1_0 := rfl
  rw [hcc] at hLower
  simpa [Generated.FreeDecomp.free_hints, Nat.zero_add] using hLower

/-- ProofLib V4 Shallow tail-call lift across `freeAtom` (`0x0: b __libc_free`) for any `AbiSpec`
    whose precondition/postcondition depend only on `x0` (`_hPreSplit` kept for signature compat). -/
theorem free_wrap_v4_ok_withErrno {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {spec : AbiSpec} (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded freeAtom pl)
    (_hPreSplit : ∀ rb : MachineRegs,
      spec.pre rb ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ spec.pre rb)
    (hPreX0 : ∀ rb : MachineRegs,
      spec.pre (writeCallConvLocs {} cc1_0.argLocs (readCallConvArgs cc1_0 rb)) ⊢ spec.pre rb)
    (hPreBack : ∀ rb : MachineRegs,
      spec.pre rb ⊢ spec.pre (writeCallConvLocs {} cc1_0.argLocs (readCallConvArgs cc1_0 rb)))
    (hPostX0 : ∀ rb rb' : MachineRegs,
      spec.post rb rb' ⊢
        spec.post (writeCallConvLocs {} cc1_0.argLocs (readCallConvArgs cc1_0 rb))
                  (writeCallConvLocs {} cc1_0.retLocs (readCallConvRets cc1_0 rb')))
    (hPostBack : ∀ rb rb' : MachineRegs,
      spec.post (writeCallConvLocs {} cc1_0.argLocs (readCallConvArgs cc1_0 rb))
                (writeCallConvLocs {} cc1_0.retLocs (readCallConvRets cc1_0 rb')) ⊢
        spec.post rb rb')
    (hok : AbiCallOk onExit (pl.symAddr "__libc_free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "free") ctx spec := by
  let v4Spec : V4CallSpec SepProp := {
    cc := freeWrapCcLibcFree
    pre := fun args => spec.pre (writeCallConvLocs {} cc1_0.argLocs args)
    post := fun args rets =>
      spec.post (writeCallConvLocs {} cc1_0.argLocs args)
                (writeCallConvLocs {} cc1_0.retLocs rets)
  }
  have hFnSpec : ctx ⊢ FnSpecAt onExit (pl.symAddr "__libc_free")
      (V4CallSpec.toCallSpec (CallSig.c 1 0 spec.stackNeed .sysv) v4Spec) :=
    fnSpecAt_of_abiCallOk_v4_cc (callConvToCallSig?_cc1_0 spec.stackNeed) rfl
      (Nat.le_refl _) hPreX0 hPostX0 hok
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun sym ccId s => sym = freeWrapCallLibcFree ∧ ccId = freeWrapCcLibcFree ∧ s = v4Spec
    callsInd := fun _ _ _ => False
  }
  have hLower := free_v4_lower hpl hcode_wrap envCtx spec.stackNeed
    (fun sig s hsig ⟨_, _, hs⟩ => by
      subst hs
      have hsig_eq : sig = CallSig.c 1 0 spec.stackNeed .sysv := by
        rw [callConvToCallSig?_cc1_0] at hsig; exact Option.some.inj hsig.symm
      subst hsig_eq; exact hFnSpec)
  rw [hpl.sym_free]
  refine abiCallOk_of_v4_noTpidrWith_rb
    (post := fun rb rets => v4Spec.post (readCallConvArgs cc1_0 rb) rets)
    (Nat.le_refl _)
    (fun rb rb' _ => hPostBack rb rb')
    hLower ?_
  intro rb ab _hab
  change (spec.pre rb ∗ emp) ⊢ _
  refine Entails.trans (sepConj_elim_left _ _) ?_
  wp_erased_enter
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_tailCall_erased (A := arm64V4Arch) (F := emp) (spec := v4Spec) ⟨rfl, rfl, rfl⟩ ?_ ?_
  · change spec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc1_0 rb) ∗ emp
    exact Entails.trans (hPreBack rb) (Entails.of_eq (sepConj_emp _).symm)
  · intro rets
    change (v4Spec.post (readCallConvArgs cc1_0 rb) rets ∗ emp) ⊢
      |==> (emp ∗ v4Spec.post (readCallConvArgs cc1_0 rb) rets)
    exact Entails.trans (sepConj_elim_left _ _)
      (Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))

/-! ## 3. `libc_freeAtom` (`__libc_free`) V4 `NoTpidrWith` Lowering -/

private theorem libcFree_noTls : fnUsesTlsBase libcFreeV4L1 = false := by
  decide +kernel

/-- Placement-generic V4 L2 `NoTpidrWith` lowering certificate for `libc_freeAtom` (`__libc_free`,
    `stackNeed = 1680`). -/
theorem libc_free_v4_lower {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (envCtx : Arm64EnvCtx)
    (hSymCtx : envCtx.symAddr lfSymMallocContext = pl.atomAddr malloc_contextAtom.id)
    (hSymSc : envCtx.symAddr lfSymSizeClasses = pl.atomAddr malloc_size_classesAtom.id)
    (hSymLibc : envCtx.symAddr lfSymLibc = pl.symAddr "__libc")
    (hSymLock : envCtx.symAddr lfSymMallocLock = pl.atomAddr malloc_lockAtom.id)
    (hNf : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc2_2 1568 .sysv = some sig →
      envCtx.calls lfCallNontrivialFree ccId2_2 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "nontrivial_free") (V4CallSpec.toCallSpec sig spec))
    (hUnlock : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1_0 1632 .sysv = some sig →
      envCtx.calls lfCallUnlock ccId1_0 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__unlock") (V4CallSpec.toCallSpec sig spec))
    (hErrno : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc0_1 1632 .sysv = some sig →
      envCtx.calls lfCallErrno ccId0_1 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__errno_location") (V4CallSpec.toCallSpec sig spec))
    (hMunmap : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc2_1 1632 .sysv = some sig →
      envCtx.calls lfCallMunmap ccId2_1 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "munmap") (V4CallSpec.toCallSpec sig spec))
    (hLock : ∀ (sig : CallSig) (spec : V4CallSpec SepProp),
      callConvToCallSig? cc1_0 1632 .sysv = some sig →
      envCtx.calls lfCallLock ccId1_0 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__lock") (V4CallSpec.toCallSpec sig spec)) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr libc_freeAtom.id) ctx envCtx
      cc1_0 1680 .sysv
      (FrameChunksAbLayout 48 [.saved, .saved, .saved, .saved, .saved, .pad 8]) libcFreeV4Fn := by
  have hven : ctx ⊢ AtomVeneersLoaded libc_freeAtom pl :=
    Entails.trans (by sep_frame : ctx ⊢ emp) (atomVeneersLoaded_of_relocs fun r hr hkind => by
      have hoff : r.offset = 0x2c0 ∨ r.offset = 0x2d0 ∨ r.offset = 0x2d8 ∨
          r.offset = 0x2ec ∨ r.offset = 0x2fc := by
        revert r hr hkind; decide
      rcases hoff with h | h | h | h | h <;> rw [h]
      · exact hpl.ven_lf_nf
      · exact hpl.ven_lf_unlock
      · exact hpl.ven_lf_errno
      · exact hpl.ven_lf_munmap
      · exact hpl.ven_lf_lock)
  have hL1 : Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr libc_freeAtom.id) ctx envCtx
      cc1_0 1680 .sysv
      (FrameChunksAbLayout 48 [.saved, .saved, .saved, .saved, .saved, .pad 8]) libcFreeV4L1 := by
    simpa only [show libcFreeV4Hints.frameSize = 48 from rfl,
        show libcFreeV4Hints.chunks = [.saved, .saved, .saved, .saved, .saved, .pad 8] from rfl] using
      arm64AtomBridge_abiLowerSoundTermNoTpidrWith_noTls onExit libc_freeAtom pl ctx
        mallocngCallConvs cc1_0 libcFreeV4Hints libcFreeV4L1 envCtx
        1632 (fun d => d.stackNeed)
        rfl (fun _ hl => hl) libcFree_noTls hcode hven libcFreeV4_cert1
        (fun d hd => by
          simp only [libcFreeV4Hints, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl <;> decide)
        (fun desc calleeCc sig spec hmem hcc hsig hcall => by
          simp only [libcFreeV4Hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl | rfl <;> dsimp only at hcc hsig hcall ⊢
          · have hcc_eq : calleeCc = cc2_2 := by
              have : mallocngCallConvs.lookup 7 = some cc2_2 := rfl
              rw [this] at hcc; exact Option.some.inj hcc.symm
            subst hcc_eq; refine ⟨rfl, ?_⟩
            simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase,
              show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
            change ctx ⊢ FnSpecAt onExit (pl.atomAddr nontrivial_freeAtom.id) (V4CallSpec.toCallSpec sig spec)
            rw [← hpl.sym_nontrivial_free]
            exact hNf sig spec hsig hcall
          · have hcc_eq : calleeCc = cc1_0 := by
              have : mallocngCallConvs.lookup 2 = some cc1_0 := rfl
              rw [this] at hcc; exact Option.some.inj hcc.symm
            subst hcc_eq; refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget] using hUnlock sig spec hsig hcall
          · have hcc_eq : calleeCc = cc0_1 := by
              have : mallocngCallConvs.lookup 0 = some cc0_1 := rfl
              rw [this] at hcc; exact Option.some.inj hcc.symm
            subst hcc_eq; refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget, hpl.sym_errno_alias] using hErrno sig spec hsig hcall
          · have hcc_eq : calleeCc = cc2_1 := by
              have : mallocngCallConvs.lookup 3 = some cc2_1 := rfl
              rw [this] at hcc; exact Option.some.inj hcc.symm
            subst hcc_eq; refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget] using hMunmap sig spec hsig hcall
          · have hcc_eq : calleeCc = cc1_0 := by
              have : mallocngCallConvs.lookup 2 = some cc1_0 := rfl
              rw [this] at hcc; exact Option.some.inj hcc.symm
            subst hcc_eq; refine ⟨rfl, ?_⟩
            simpa [LinkPlacement.resolveTarget] using hLock sig spec hsig hcall)
        (fun desc hmem => by
          simp only [libcFreeV4Hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl <;> dsimp only
          · change envCtx.symAddr lfSymMallocContext + 0#64 = pl.resolveTarget (.sym "__malloc_context" false) 0
            simp [LinkPlacement.resolveTarget, hSymCtx, hpl.sym_malloc_context]
          · change envCtx.symAddr lfSymSizeClasses + 0#64 = pl.resolveTarget (.sym "__malloc_size_classes" false) 0
            simp [LinkPlacement.resolveTarget, hSymSc, hpl.sym_size_classes]
          · change envCtx.symAddr lfSymLibc + 0#64 = pl.resolveTarget (.sym "__libc" false) 0
            simp [LinkPlacement.resolveTarget, hSymLibc]
          · change envCtx.symAddr lfSymMallocLock + 0#64 = pl.resolveTarget (.sym "__malloc_lock" false) 0
            simp [LinkPlacement.resolveTarget, hSymLock, hpl.sym_malloc_lock])
  have hPersEmp : arm64V4Arch.logic.Persistent emp := by
    change SepPersistent emp; infer_instance
  have hRef : FnRefinesTerm arm64V4Arch .erased emp hPersEmp libcFreeV4Fn libcFreeV4L1 :=
    checkRaise_sound_term arm64V4Arch .erased emp hPersEmp
      libcFreeV4L1 libcFreeV4Fn L2Hints.default
      (by intro _ _ h; cases h) (by intro _ _ h; cases h) libcFreeV4_cert2
  exact Arm64AbiLowerSoundTermNoTpidrWith.of_refines
    (show libcFreeV4Fn.allocas = libcFreeV4L1.allocas from rfl)
    (by sep_frame : ctx ⊢ emp) hRef hL1

end

end VerifiedLibraries.Mallocng
