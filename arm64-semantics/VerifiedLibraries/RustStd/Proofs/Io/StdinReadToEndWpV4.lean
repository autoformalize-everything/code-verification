/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel
public import VerifiedLibraries.RustStd.Proofs.Io.StdinInit
public import VerifiedLibraries.RustStd.Proofs.Io.StdinReadToEndV4
public import VerifiedLibraries.RustStd.Proofs.Io.StdinCoreWpV4
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import ProofLib.Sep.Tactics

/-!
# ProofLib V4 Erased WP Proof for `<Stdin as Read>::read_to_end` (`StdinReadToEndWpV4`)

Polymorphic erased WP proof `stdinReadToEnd_wp` over `stdinReadToEnd_l2`, shared by both the
standard `StdinReadToEnd` contract and the step-indexed pool contract in `StdinPool`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

theorem stdinReadToEnd_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (selfPtr vecPtr base gotAddr panicAddr ret0 ret1 : BitVec 64)
    (dqSelf dqPanic : Dfrac)
    (casSpec brSpec swpSpec : V4CallSpec SepProp)
    (casPreRest casPostRest brPreRest brPostRest swpPreRest swpPostRest frame : SepProp)
    (post tailPost : List Val → SepProp)
    (hSym3 : envCtx.symAddr 3 = gotAddr)
    (hCasCall : envCtx.calls 0 (ccId_gpr 3 1) casSpec)
    (hCasPre : casPreRest ⊢ casSpec.pre [.int .w64 0#64, .int .w64 1#64, .int .w64 base])
    (hCasPost : ∀ rv, casSpec.post [.int .w64 0#64, .int .w64 1#64, .int .w64 base] rv ⊢
      ⌜rv = [.int .w64 0#64]⌝ ∗ casPostRest)
    (hBrCall : envCtx.calls 1 (ccId_gpr 2 2) brSpec)
    (hBrPre : (casPostRest ∗ brPreRest) ⊢
      brSpec.pre [.int .w64 (base + 8#64), .int .w64 vecPtr] ∗ swpPreRest)
    (hBrPost : ∀ rv, brSpec.post [.int .w64 (base + 8#64), .int .w64 vecPtr] rv ⊢
      ⌜rv = [.int .w64 ret0, .int .w64 ret1]⌝ ∗ brPostRest)
    (hSwpCall : envCtx.calls 2 (ccId_gpr 2 1) swpSpec)
    (hSwpPre : swpPreRest ⊢ swpSpec.pre [.int .w64 0#64, .int .w64 base])
    (hSwpPost : ∀ rv, swpSpec.post [.int .w64 0#64, .int .w64 base] rv ⊢
      ⌜rv = [.int .w64 1#64]⌝ ∗ swpPostRest)
    (hPost :
      (ptsToU64 selfPtr dqSelf base ∗
       ptsTo gotAddr .discarded (Arm64.Obj.bytesLE 8 panicAddr) ∗
       ptsToU64 panicAddr dqPanic 0#64 ∗
       ptsToU8 (base + 4#64) .full 0#8 ∗
       brPostRest ∗ swpPostRest ∗ frame) ⊢ post [.int .w64 ret0, .int .w64 ret1]) :
    (ptsToU64 selfPtr dqSelf base ∗
     ptsTo gotAddr .discarded (Arm64.Obj.bytesLE 8 panicAddr) ∗
     ptsToU64 panicAddr dqPanic 0#64 ∗
     ptsToU8 (base + 4#64) .full 0#8 ∗
     casPreRest ∗ brPreRest ∗ frame) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdinReadToEnd_l2 ab post tailPost onExit
      [.int .w64 selfPtr, .int .w64 vecPtr] := by
  unfold wpFnTerm
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 vecPtr, .int .w64 selfPtr] _
  -- Block 0: load base from selfPtr, call __aarch64_cas4_acq(0, 1, base)
  refine wpOps_load_at envCtx cfg ab onExit .w64 1 _ _ _ _ _ selfPtr dqSelf
    (leBytes64 base) (.int .w64 base) rfl rfl (decodeLE_leBytes64 base)
    (by sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  let F0 : SepProp :=
    ptsToU64 selfPtr dqSelf base ∗
    ptsTo gotAddr .discarded (Arm64.Obj.bytesLE 8 panicAddr) ∗
    ptsToU64 panicAddr dqPanic 0#64 ∗
    ptsToU8 (base + 4#64) .full 0#8 ∗
    brPreRest ∗ frame
  refine wpOps_call_at envCtx cfg ab onExit 0 16 [4, 2, 10] _ _ _ casSpec _ F0
    [.int .w64 0#64, .int .w64 1#64, .int .w64 base] (by simp [envGetList, envGet]) hCasCall
    (Entails.trans (by dsimp only [F0]; sep_cancel) (sepConj_mono_left F0 hCasPre)) ?_
  intro rvCas
  refine Entails.trans (sepConj_mono_right F0 (hCasPost rvCas)) ?_
  rw [sepConj_comm F0, sepConj_assoc]
  refine pure_sepConj_elim_left fun hrvCas => ?_
  subst hrvCas
  change _ ⊢ wpOps _ _ _ _ _ _ _ (.int .w64 0#64 :: _) _
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  simp only [BitVec.zero_or]
  -- Block 1: load panicAddr from GOT, load 0 from panicAddr
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 vecPtr, .int .w64 base] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 gotAddr)
    (by change Val.int .w64 (envCtx.symAddr 3 + BitVec.ofInt 64 0) = Val.int .w64 gotAddr
        rw [hSym3]; simp) ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ gotAddr .discarded
    (Arm64.Obj.bytesLE 8 panicAddr) (.int .w64 panicAddr) rfl
    (by rw [← AtomSep.Pure.leBytes64_eq_bytesLE]; rfl)
    (by rw [← AtomSep.Pure.leBytes64_eq_bytesLE]; exact decodeLE_leBytes64 panicAddr)
    (by dsimp only [F0]; sep_frame; exact Entails.rfl) ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ panicAddr dqPanic
    (leBytes64 0#64) (.int .w64 0#64) rfl rfl (decodeLE_leBytes64 0#64)
    (by sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  -- Block 2: load poison byte at base+4, call BufReader::read_to_end(base+8, vecPtr)
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 panicAddr, .int .w64 vecPtr, .int .w64 base] _
  wp_erased_pure
  refine wpOps_load_at envCtx cfg ab onExit .w8 0 _ _ _ _ _ (base + 4#64) .full
    [0#8] (.int .w8 0#8) rfl rfl (decodeLE_u8 0#8) (by sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  let F1Base : SepProp :=
    ptsToU64 selfPtr dqSelf base ∗
    ptsTo gotAddr .discarded (Arm64.Obj.bytesLE 8 panicAddr) ∗
    ptsToU64 panicAddr dqPanic 0#64 ∗
    ptsToU8 (base + 4#64) .full 0#8 ∗ frame
  let F1 : SepProp := swpPreRest ∗ F1Base
  refine wpOps_call_at envCtx cfg ab onExit 1 12 [2, 0] _ _ _ brSpec _ F1
    [.int .w64 (base + 8#64), .int .w64 vecPtr] (by simp [envGetList, envGet]) hBrCall
    (Entails.trans (by dsimp only [F1Base]; sep_cancel :
      _ ⊢ (casPostRest ∗ brPreRest) ∗ F1Base)
      (Entails.trans (sepConj_mono_left F1Base hBrPre) (by dsimp only [F1]; sep_cancel))) ?_
  intro rvBr
  refine Entails.trans (sepConj_mono_right F1 (hBrPost rvBr)) ?_
  rw [sepConj_comm F1, sepConj_assoc]
  refine pure_sepConj_elim_left fun hrvBr => ?_
  subst hrvBr
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  change _ ⊢ wpOps _ _ _ _ _ _ _ (.int .w64 ret1 :: .int .w64 ret0 :: _) _
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool]) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  simp only [BitVec.zero_or]
  -- Block 3: re-check panic_count == 0
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _
    [.int .w64 panicAddr, .int .w64 ret1, .int .w64 ret0, .int .w64 base] _
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ panicAddr dqPanic
    (leBytes64 0#64) (.int .w64 0#64) rfl rfl (decodeLE_leBytes64 0#64)
    (by dsimp only [F1, F1Base]; sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  -- Block 4: call __aarch64_swp4_rel(0, base), check rv == 2 (false since rv = 1)
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 ret1, .int .w64 ret0, .int .w64 base] _
  wp_erased_pure
  let F2 : SepProp := brPostRest ∗ F1Base
  refine wpOps_call_at envCtx cfg ab onExit 2 11 [2, 0] _ _ _ swpSpec _ F2
    [.int .w64 0#64, .int .w64 base] (by simp [envGetList, envGet]) hSwpCall
    (Entails.trans (by dsimp only [F2, F1Base]; sep_cancel) (sepConj_mono_left F2 hSwpPre)) ?_
  intro rvSwp
  refine Entails.trans (sepConj_mono_right F2 (hSwpPost rvSwp)) ?_
  rw [sepConj_comm F2, sepConj_assoc]
  refine pure_sepConj_elim_left fun hrvSwp => ?_
  subst hrvSwp
  change _ ⊢ wpOps _ _ _ _ _ _ _ (.int .w64 1#64 :: _) _
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  -- Block 5: return (ret0, ret1)
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 ret1, .int .w64 ret0] _
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  simp only [BitVec.zero_or]
  refine Entails.trans ?_ hPost
  dsimp only [F2, F1Base]
  sep_cancel

/-- Shared V4 `AbiCallOk` wrapper for `<Stdin as Read>::read_to_end`, parameterized over the
    `<BufReader<StdinRaw> as Read>::read_to_end` contract (`extraPre` → `extraPost`). Used by both
    `StdinReadToEnd.lean` (`m.Heap`) and `StdinPool.lean` (`initHeap 1 → initHeap 2`). -/
theorem stdinReadToEnd_v4_abi {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr vecPtr : BitVec 64)
    (dqSelf dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (brStackNeed : Nat) (lenVal : BitVec 64)
    (extraPre extraPost : SepProp)
    (hcode_sr : ctx ⊢ CodeAtomLoaded stdinReadToEndAtomV4 pl)
    (hgot_panic : ctx ⊢ GotSlotFrozen pl (.sym stdinReadToEndPanicSymV4 false))
    (hven_cas4 : pl.veneerAt stdinReadToEndAtomV4.id 0x28 = none)
    (hven_br : pl.veneerAt stdinReadToEndAtomV4.id 0x58 = none)
    (hven_swp4 : pl.veneerAt stdinReadToEndAtomV4.id 0x7c = none)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") ctx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hbr : ∀ bufPtr : BitVec 64,
      AbiCallOk onExit (pl.atomAddr stdinReadToEndBufReaderAtomIdV4) ctx
        { stackNeed := brStackNeed
          pre := fun rb =>
            ⌜rb.x0 = stdinInstanceAddr pl + 8#64 ∧ rb.x1 = vecPtr ∧
              (stdinInstanceAddr pl + 8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (stdinInstanceAddr pl + 8#64) .full bufPtr ∗
            ptsToU64 (stdinInstanceAddr pl + 24#64) .full 0#64 ∗
            ptsToU64 (stdinInstanceAddr pl + 32#64) .full 0#64 ∗
            extraPre
          post := fun _ rb' =>
            ⌜rb'.x0 = 0#64 ∧ rb'.x1 = lenVal⌝ ∗
            ptsToU64 (stdinInstanceAddr pl + 8#64) .full bufPtr ∗
            ptsToU64 (stdinInstanceAddr pl + 24#64) .full 0#64 ∗
            ptsToU64 (stdinInstanceAddr pl + 32#64) .full 0#64 ∗
            extraPost }) :
    AbiCallOk onExit (pl.atomAddr stdinReadToEndAtomV4.id) ctx
      { stackNeed := 64 + brStackNeed
        pre := fun rb =>
          ⌜rb.x0 = selfPtr ∧ rb.x1 = vecPtr⌝ ∗
          ptsToU64 selfPtr dqSelf (stdinInstanceAddr pl) ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU64 (pl.symAddr stdinReadToEndPanicSymV4) dqPanic 0#64 ∗
          StdinInstanceReady pl m ∗
          extraPre
        post := fun _ rb' =>
          ⌜rb'.x0 = 0#64 ∧ rb'.x1 = lenVal⌝ ∗
          ptsToU64 selfPtr dqSelf (stdinInstanceAddr pl) ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU64 (pl.symAddr stdinReadToEndPanicSymV4) dqPanic 0#64 ∗
          StdinInstanceReady pl m ∗
          extraPost } := by
  let base := stdinInstanceAddr pl
  let gotProp := GotSlotFrozen pl (.sym stdinReadToEndPanicSymV4 false)
  let casV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1
    pre := fun args =>
      let a2 := (args.getD 2 (.int .w64 0#64)).as64
      ⌜a2.toNat % 4 = 0⌝ ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 a2 .full 0#32
    post := fun args rv =>
      let a0 := (args.getD 0 (.int .w64 0#64)).as64
      let a1 := (args.getD 1 (.int .w64 0#64)).as64
      let a2 := (args.getD 2 (.int .w64 0#64)).as64
      ⌜rv = [.int .w64 0#64]⌝ ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 a2 .full (if (0#32 == a0.truncate 32) then a1.truncate 32 else 0#32)
  }
  let brV4 (bufPtr : BitVec 64) : V4CallSpec SepProp := {
    cc := ccId_gpr 2 2
    pre := fun args =>
      ⌜args = [.int .w64 (base + 8#64), .int .w64 vecPtr] ∧
        (base + 8#64).toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToU64 (base + 8#64) .full bufPtr ∗
      ptsToU64 (base + 24#64) .full 0#64 ∗
      ptsToU64 (base + 32#64) .full 0#64 ∗
      extraPre
    post := fun _ rv =>
      ⌜rv = [.int .w64 0#64, .int .w64 lenVal]⌝ ∗
      ptsToU64 (base + 8#64) .full bufPtr ∗
      ptsToU64 (base + 24#64) .full 0#64 ∗
      ptsToU64 (base + 32#64) .full 0#64 ∗
      extraPost
  }
  let swpV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 2 1
    pre := fun args =>
      let a1 := (args.getD 1 (.int .w64 0#64)).as64
      ⌜a1.toNat % 4 = 0⌝ ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 a1 .full 1#32
    post := fun args rv =>
      let a0 := (args.getD 0 (.int .w64 0#64)).as64
      let a1 := (args.getD 1 (.int .w64 0#64)).as64
      ⌜rv = [.int .w64 1#64]⌝ ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 a1 .full (a0.truncate 32)
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun s => if s == 3 then pl.gotSlot (.sym stdinReadToEndPanicSymV4 false) else 0#64
    calls := fun sym cc spec =>
      (sym = 0 ∧ cc = ccId_gpr 3 1 ∧ spec = casV4) ∨
      (∃ bufPtr, sym = 1 ∧ cc = ccId_gpr 2 2 ∧ spec = brV4 bufPtr) ∨
      (sym = 2 ∧ cc = ccId_gpr 2 1 ∧ spec = swpV4)
    callsInd := fun _ _ _ => False
  }
  have hLower := stdinReadToEnd_lower_l2 (onExit := onExit) (envCtx := envCtx) brStackNeed
    hcode_sr hven_cas4 hven_br hven_swp4
    ⟨by simp [envCtx], hgot_panic⟩
    (fun spec hc => by
      rcases hc with ⟨_, _, rfl⟩ | ⟨_, h0, _, _⟩ | ⟨h0, _, _⟩
      · refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0) (flavor := .sysv)
          rfl (Nat.le_refl _)
          (fun rb => by
            change casV4.pre [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] ⊢
              (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32).pre rb
            dsimp only [casV4, aarch64Cas4AcqSpec, List.getD, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.getD, Val.as64]
            exact Entails.rfl)
          (fun rb rb' => by
            change (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32).post rb rb' ⊢
              casV4.post [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0]
            dsimp only [aarch64Cas4AcqSpec, casV4, List.getD, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.getD, Val.as64]
            refine pure_sepConj_elim_left fun hr0 => ?_
            exact pure_sepConj_intro_left (by rw [hr0.1]; rfl) Entails.rfl) hcas4⟩
      · cases h0
      · cases h0)
    (fun spec hc => by
      rcases hc with ⟨h0, _, _⟩ | ⟨bufPtr, _, _, rfl⟩ | ⟨h0, _, _⟩
      · cases h0
      · refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc2_2) (stackNeed := brStackNeed)
          (flavor := .sysv) rfl (Nat.le_refl _)
          (fun rb => by
            change (brV4 bufPtr).pre [.int .w64 rb.x0, .int .w64 rb.x1] ⊢ _
            dsimp only [brV4]
            refine pure_sepConj_elim_left fun ⟨hargs, hb32⟩ => ?_
            have h0 : rb.x0 = base + 8#64 := by have h := congrArg (fun l => l[0]?) hargs; simpa using h
            have h1 : rb.x1 = vecPtr := by have h := congrArg (fun l => l[1]?) hargs; simpa using h
            exact pure_sepConj_intro_left ⟨h0, h1, hb32⟩ Entails.rfl)
          (fun rb rb' => by
            change _ ⊢ (brV4 bufPtr).post [.int .w64 rb.x0, .int .w64 rb.x1]
              [.int .w64 rb'.x0, .int .w64 rb'.x1]
            dsimp only [brV4]
            refine pure_sepConj_elim_left fun ⟨hr0, hr1⟩ => ?_
            exact pure_sepConj_intro_left (by rw [hr0, hr1]) Entails.rfl) (hbr bufPtr)⟩
      · cases h0)
    (fun spec hc => by
      rcases hc with ⟨h0, _, _⟩ | ⟨_, h0, _, _⟩ | ⟨_, _, rfl⟩
      · cases h0
      · cases h0
      · refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := 0) (flavor := .sysv)
          rfl (Nat.le_refl _)
          (fun rb => by
            change swpV4.pre [.int .w64 rb.x0, .int .w64 rb.x1] ⊢
              (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32).pre rb
            dsimp only [swpV4, aarch64Swp4RelSpec, List.getD, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.getD, Val.as64]
            exact Entails.rfl)
          (fun rb rb' => by
            change (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32).post rb rb' ⊢
              swpV4.post [.int .w64 rb.x0, .int .w64 rb.x1] [.int .w64 rb'.x0]
            dsimp only [aarch64Swp4RelSpec, swpV4, List.getD, List.getElem?_cons_succ,
              List.getElem?_cons_zero, Option.getD, Val.as64]
            refine pure_sepConj_elim_left fun hr0 => ?_
            exact pure_sepConj_intro_left (by rw [hr0.1]; rfl) Entails.rfl) hswp4⟩)
  let targetSpec : AbiSpec :=
    { stackNeed := 64 + brStackNeed
      pre := fun rb =>
        ⌜rb.x0 = selfPtr ∧ rb.x1 = vecPtr⌝ ∗
        ptsToU64 selfPtr dqSelf base ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 (pl.symAddr stdinReadToEndPanicSymV4) dqPanic 0#64 ∗
        StdinInstanceReady pl m ∗
        extraPre
      post := fun _ rb' =>
        ⌜rb'.x0 = 0#64 ∧ rb'.x1 = lenVal⌝ ∗
        ptsToU64 selfPtr dqSelf base ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 (pl.symAddr stdinReadToEndPanicSymV4) dqPanic 0#64 ∗
        StdinInstanceReady pl m ∗
        extraPost }
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 2 2
    pre := fun args =>
      ⌜args = [.int .w64 selfPtr, .int .w64 vecPtr]⌝ ∗
      gotProp ∗
      ptsToU64 selfPtr dqSelf base ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (pl.symAddr stdinReadToEndPanicSymV4) dqPanic 0#64 ∗
      StdinInstanceReady pl m ∗
      extraPre
    post := fun _ rets =>
      ⌜rets = [.int .w64 0#64, .int .w64 lenVal]⌝ ∗
      gotProp ∗
      ptsToU64 selfPtr dqSelf base ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (pl.symAddr stdinReadToEndPanicSymV4) dqPanic 0#64 ∗
      StdinInstanceReady pl m ∗
      extraPost
  }
  have hWithGot : AbiCallOk onExit (pl.atomAddr stdinReadToEndAtomV4.id) ctx
      (AbiSpec.withPersCtx gotProp targetSpec) := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidr_conseq
      (v4Spec := v4Spec) (Nat.le_refl _)
      (fun rb => by
        change (gotProp ∗ targetSpec.pre rb) ⊢ v4Spec.pre [.int .w64 rb.x0, .int .w64 rb.x1]
        dsimp only [targetSpec, v4Spec]
        rw [sepConj_comm gotProp, sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hx0, hx1⟩ => ?_
        refine pure_sepConj_intro_left (by rw [hx0, hx1]) ?_
        sep_cancel)
      (fun rb rb' => by
        change v4Spec.post [.int .w64 rb.x0, .int .w64 rb.x1] [.int .w64 rb'.x0, .int .w64 rb'.x1] ⊢
          targetSpec.post rb rb'
        dsimp only [v4Spec, targetSpec]
        refine pure_sepConj_elim_left fun hr => ?_
        have h0 : rb'.x0 = 0#64 := by have h := congrArg (fun l => l[0]?) hr; simpa using h
        have h1 : rb'.x1 = lenVal := by have h := congrArg (fun l => l[1]?) hr; simpa using h
        refine pure_sepConj_intro_left ⟨h0, h1⟩ ?_
        sep_cancel)
      hLower
      (fun args ab => by
        change (v4Spec.pre args ∗ emp) ⊢
          wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } stdinReadToEnd_l2 ab
            (fun rets => |==> (emp ∗ v4Spec.post args rets)) _ _ args
        dsimp only [v4Spec, gotProp, GotSlotFrozen, LinkPlacement.targetBase,
          StdinInstanceReady, StdinPayloadReady]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine sepExists_elim fun bufPtr => ?_
        refine Entails.trans (by sep_cancel :
          ((⌜args = [.int .w64 selfPtr, .int .w64 vecPtr]⌝ ∗
            ptsTo (pl.gotSlot (.sym stdinReadToEndPanicSymV4 false)) .discarded
              (Arm64.Obj.bytesLE 8 (pl.symAddr stdinReadToEndPanicSymV4)) ∗
            ptsToU64 selfPtr dqSelf base ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU64 (pl.symAddr stdinReadToEndPanicSymV4) dqPanic 0#64 ∗
            ((⌜base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48 ∧
                bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
                bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ USER_VA_LIMIT ∧
                bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ 2 ^ 64⌝ ∗
              ptsToU32 base .full 0#32 ∗ ptsToU8 (base + 4#64) .full 0#8 ∗
              ptsTo (base + 5#64) .full [0#8, 0#8, 0#8] ∗
              ptsToU64 (base + 8#64) .full bufPtr ∗ ptsToU64 (base + 16#64) .full 8192#64 ∗
              ptsToU64 (base + 24#64) .full 0#64 ∗ ptsToU64 (base + 32#64) .full 0#64 ∗
              ptsToU8 (base + 40#64) .full 0#8 ∗
              ptsTo (base + 41#64) .full (List.replicate 7 0#8) ∗
              ptsToUninit bufPtr Pure.STDIN_BUF_CAP ∗ m.Block bufPtr Pure.STDIN_BUF_CAP) ∗
             ptsToU32 (base + 48#64) .full Pure.ONCE_COMPLETE ∗
             ptsTo (base + 52#64) .full (List.replicate 4 0#8)) ∗
            extraPre) ∗ emp) ⊢
          ⌜args = [.int .w64 selfPtr, .int .w64 vecPtr]⌝ ∗
          ⌜base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48 ∧
            bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
            bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ USER_VA_LIMIT ∧
            bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ 2 ^ 64⌝ ∗
          (ptsToU64 selfPtr dqSelf base ∗
           ptsTo (pl.gotSlot (.sym stdinReadToEndPanicSymV4 false)) .discarded
             (Arm64.Obj.bytesLE 8 (pl.symAddr stdinReadToEndPanicSymV4)) ∗
           ptsToU64 (pl.symAddr stdinReadToEndPanicSymV4) dqPanic 0#64 ∗
           ptsToU8 (base + 4#64) .full 0#8 ∗
           (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU32 base .full 0#32) ∗
           (ptsToU64 (base + 8#64) .full bufPtr ∗
            ptsToU64 (base + 24#64) .full 0#64 ∗
            ptsToU64 (base + 32#64) .full 0#64 ∗
            extraPre) ∗
           (ptsTo (base + 5#64) .full [0#8, 0#8, 0#8] ∗
            ptsToU64 (base + 16#64) .full 8192#64 ∗
            ptsToU8 (base + 40#64) .full 0#8 ∗
            ptsTo (base + 41#64) .full (List.replicate 7 0#8) ∗
            ptsToUninit bufPtr Pure.STDIN_BUF_CAP ∗ m.Block bufPtr Pure.STDIN_BUF_CAP ∗
            ptsToU32 (base + 48#64) .full Pure.ONCE_COMPLETE ∗
            ptsTo (base + 52#64) .full (List.replicate 4 0#8)))) ?_
        refine pure_sepConj_elim_left fun hargs => pure_sepConj_elim_left
          fun ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64⟩ => ?_
        subst hargs
        have hbase_al4 : base.toNat % 4 = 0 := by omega
        have hbr32 : (base + 8#64).toNat + 32 ≤ 2 ^ 64 := by
          have h48 : (2 : Nat) ^ 48 < 2 ^ 64 := by decide
          have ha8 : (base + 8#64).toNat = base.toNat + 8 := by
            rw [BitVec.toNat_add]
            exact Nat.mod_eq_of_lt (by change base.toNat + 8 < 2 ^ 64; omega)
          omega
        exact stdinReadToEnd_wp envCtx { tlsBase := 0#64 } ab _ selfPtr vecPtr base
          (pl.gotSlot (.sym stdinReadToEndPanicSymV4 false)) (pl.symAddr stdinReadToEndPanicSymV4)
          0#64 lenVal dqSelf dqPanic casV4 (brV4 bufPtr) swpV4
          _ (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ ptsToU32 base .full 1#32)
          _ (ptsToU64 (base + 8#64) .full bufPtr ∗ ptsToU64 (base + 24#64) .full 0#64 ∗
             ptsToU64 (base + 32#64) .full 0#64 ∗ extraPost)
          (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ ptsToU32 base .full 1#32)
          (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ ptsToU32 base .full 0#32)
          _ _ _ (by simp [envCtx])
          (Or.inl ⟨rfl, rfl, rfl⟩)
          (by
            dsimp only [casV4, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD, Val.as64]
            exact pure_sepConj_intro_left hbase_al4 Entails.rfl)
          (fun _ => Entails.rfl)
          (Or.inr (Or.inl ⟨bufPtr, rfl, rfl, rfl⟩))
          (by
            dsimp only [brV4]
            sep_cancel)
          (fun _ => Entails.rfl)
          (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
          (by
            dsimp only [swpV4, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD, Val.as64]
            exact pure_sepConj_intro_left hbase_al4 Entails.rfl)
          (fun _ => Entails.rfl)
          (by
            refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_ (sepExists_intro _ bufPtr)
            sep_cancel))
  have hctx_got : ctx ⊢ ctx ∗ gotProp :=
    Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (sepConj_mono_right ctx hgot_panic)
  exact AbiCallOk.mono_ctx hctx_got (AbiCallOk.absorb_pers_ctx hWithGot)

end VerifiedLibraries.RustStd

end
