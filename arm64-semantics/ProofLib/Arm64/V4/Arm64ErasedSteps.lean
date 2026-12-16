/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import ProofLib.Arm64.V4.Arm64ErasedBridges
public import ProofLib.ABI.V2
public import ProofLib.Logic.World

import ProofLib.Core.V4.WP.Algebra
import ProofLib.Core.V4.Tactics.Call
import ProofLib.Arm64.V4.Arm64Raw
import ProofLib.Arm64.V4.Arm64RawSimd
import ProofLib.Pure.Bytes
import ProofLib.Sep.Focus
import ProofLib.Sep.Tactics

/-!
# Erased-Mode AArch64 V4 WP Stepping, Cert-1 Sharding, & ABI Bridges

Reusable erased-mode (`LeakModel.erased`) stepping library for `arm64V4Arch` weakest-precondition
proofs (`prooflib-arm64`, `Role::Proof`, `0 TCB`):

1. **Block & operation steppers**: `wpBlockTerm_step_erased`, `wpOps_nil_erased`,
   `wpOps_cons_pure_erased`, `splitPureOps` / `evalPureOps` / `wpOps_skipPure` (plus
   `with_reducible`-guarded `wp_pure_step` / `wp_pure_steps` macros), `wpOps_cons_undef_erased`,
   `wpOps_cons_assert_erased`, memory loads/stores (`wpOps_cons_load_erased`,
   `wpOps_cons_load_ro_erased`, `wpOps_cons_store_full_erased`, `wpOps_cons_store_uninit_erased`,
   `wpOps_cons_store_bupd_erased`, `wpOps_cons_store_slice_erased`), direct and indirect calls
   (`wpOps_cons_call_erased`, `wpOps_cons_callInd_erased`), atomic/exclusive memory operations
   (`wpOps_cons_loadAtm_erased`, `wpOps_cons_storeAtm_full_erased`,
   `wpOps_cons_storeAtm_uninit_erased`, `wpOps_cons_casAtm_erased`, `wpOps_cons_rmwAtm_erased`,
   `wpOps_cons_storeExcl_full_erased`, `wpOps_cons_storeExcl_uninit_erased`), and raw pure islands
   (`wpOps_cons_isaRaw_erased`, `umulh`, `smulh`, `fmov*`, `scalarToV128`, `v128ToScalar`).
2. **Terminator steppers**: `wpTerm_ret_erased`, `wpTerm_br_erased`, `wpTerm_condBr_erased`,
   `wpTerm_switch_arm_erased`, `wpTerm_switch_default_erased`, `wpTerm_tailCall_erased`,
   `wpTerm_tailCallInd_erased`, `wpTerm_unreachable_erased`.
3. **`tpidr`-threading ABI bridges** (building on `Arm64ErasedBridges`): `ctx`-supplied
   `tpidrOwn .discarded tp` bridges (`abiCallOk_of_abiLowerSoundTermTpidr_ctx`,
   `fnSpecAt_of_abiLowerSoundTermTpidr_ctx`), existential `tpidr` precondition bridges
   (`abiCallOk_of_abiLowerSoundTermTpidrWith_tpidrPre`,
   `abiCallOk_of_abiLowerSoundTermTpidr_tpidrPre`), and `AbiCallOk` consequence/adapter helpers.
-/

set_option autoImplicit false

namespace ProofLib.Arm64.V4.ErasedSteps

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Tactics

public section

/-! ## 1. `tpidr`-Threading ABI Bridges -/

/-- Direct `Arm64AbiLowerSoundTermTpidr → AbiCallOk` bridge when the persistent context `ctx`
    already supplies `tpidrOwn .discarded tp`, requiring zero `SepNoTpidr` instances on
    pre/postcondition resources. -/
theorem abiCallOk_of_abiLowerSoundTermTpidr_ctx
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {tp : BitVec 64} (hTp : ctx ⊢ tpidrOwn .discarded tp)
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec] at hcap ⊢
  obtain ⟨ab, hReach⟩ := hLower tp rb cap (spec.post (readCallConvArgs cc rb))
    (spec.post (readCallConvArgs cc rb)) hsp hcap
  have hCurried : spec.pre (readCallConvArgs cc rb) ⊢
      (allocaRes fn.allocas ab -∗
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post (readCallConvArgs cc rb) rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post (readCallConvArgs cc rb) rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :=
    sepImp_intro (hWp (readCallConvArgs cc rb) ab)
  have hCtxTp : ctx ⊢ (ctx ∗ tpidrOwn .discarded tp) :=
    Entails.trans (by rw [← pers_dup]; exact Entails.rfl) (sepConj_mono_right ctx hTp)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hReach)
  · refine Entails.trans (sepConj_mono_left _ hCtxTp) ?_
    refine Entails.trans (Q := ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        spec.pre (readCallConvArgs cc rb)) ∗ tpidrOwn .discarded tp)) (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ hCurried)))
  · intro pc'
    refine Entails.trans (sepConj_elim_left _ _) ?_
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    exact sepOr_elim (Entails.refl _) (Entails.refl _)

/-- Direct `Arm64AbiLowerSoundTermTpidr → FnSpecAt` bridge when the persistent context `ctx`
    already supplies `tpidrOwn .discarded tp`. -/
theorem fnSpecAt_of_abiLowerSoundTermTpidr_ctx
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {tp : BitVec 64} (hTp : ctx ⊢ tpidrOwn .discarded tp)
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav : sig.flavor = flavor := by
    unfold callConvToCallSig? at hSig
    cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;>
      cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
      simp [hA, hR, callConvToCallSigAux] at hSig
    subst hSig; rfl
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]
  exact abiCallOk_of_abiLowerSoundTermTpidr_ctx hTp hLower hWp

/-- Direct `Arm64AbiLowerSoundTermTpidrWith → AbiCallOk` bridge when `tpidrOwn .discarded tp` is
    passed existentially in `pre`, exposing the stack-alloca layout invariant `abPred ab`. -/
theorem abiCallOk_of_abiLowerSoundTermTpidrWith_tpidrPre
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecTpidrPre cc stackNeed spec) flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpecTpidrPre] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ∃ₛ tp : BitVec 64,
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)) ∗
      tpidrOwn .discarded tp)
    ?_ (Reaches.exists_left fun tp => ?_)
  · refine Entails.trans
      (Q := (∃ₛ tp : BitVec 64, tpidrOwn .discarded tp) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)))
      (by sep_perm) ?_
    refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
    exact sepExists_mono fun tp => by sep_perm
  · obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (spec.post (readCallConvArgs cc rb))
      (spec.post (readCallConvArgs cc rb)) hsp hcap
    have hCurried : spec.pre (readCallConvArgs cc rb) ⊢
        (allocaRes fn.allocas ab -∗
          wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post (readCallConvArgs cc rb) rets))
            (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post (readCallConvArgs cc rb) rets))
            (fun out _ => onExit out) (readCallConvArgs cc rb)) :=
      sepImp_intro (hWp tp (readCallConvArgs cc rb) ab hAb)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hReach)
    · exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ hCurried)))
    · intro pc'
      refine Entails.trans (sepConj_elim_left _ _) ?_
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      exact sepOr_elim (Entails.refl _) (Entails.refl _)

/-- Direct `Arm64AbiLowerSoundTermTpidr → AbiCallOk` bridge when `tpidrOwn .discarded tp` is
    passed existentially in `pre`. -/
theorem abiCallOk_of_abiLowerSoundTermTpidr_tpidrPre
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {spec : V4CallSpec SepProp}
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpecTpidrPre cc stackNeed spec) flavor := by
  have hLowerWith : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor
      (fun _ => True) fn := fun tp rb cap post tailPost hsp hcap => by
    obtain ⟨ab, hR⟩ := hLower tp rb cap post tailPost hsp hcap
    exact ⟨ab, trivial, hR⟩
  exact abiCallOk_of_abiLowerSoundTermTpidrWith_tpidrPre hLowerWith fun tp args ab _ =>
    hWp tp args ab

/-- Lift an `Arm64AbiLowerSoundTermTpidr` + `wpFnTerm` proof into an arbitrary `AbiSpec` whose
    pre/postcondition is adapted via `hPre`/`hPost` and carries `SepNoTpidr`. -/
theorem abiCallOk_of_abiLowerSoundTermTpidr_conseq
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (v4Spec.pre args)] [∀ args rets, SepNoTpidr (v4Spec.post args rets)]
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  AbiCallOk.conseq hStack hPre hPost (abiCallOk_of_abiLowerSoundTermTpidr hLower hWp)

/-- Lift an `Arm64AbiLowerSoundTermTpidrMod16` + `wpFnTerm` proof into an arbitrary `AbiSpec`,
    exposing `(ab s).toNat % 16 = mod16 s` to the WP proof. -/
theorem abiCallOk_of_abiLowerSoundTermTpidrMod16_conseq
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {mod16 : AllocaId → Nat} {fn : V4Fn} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (v4Spec.pre args)] [∀ args rets, SepNoTpidr (v4Spec.post args rets)]
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (∀ s : AllocaId, (ab s).toNat % 16 = mod16 s) →
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  AbiCallOk.conseq hStack hPre hPost (abiCallOk_of_abiLowerSoundTermTpidrMod16 hLower hWp)

/-- Lift a `tpidr`-free `Arm64AbiLowerSoundTermNoTpidr` + `wpFnTerm` proof into an arbitrary
    `AbiSpec` with ZERO `SepNoTpidr` instances required on `v4Spec` or `abiSpec`. -/
theorem abiCallOk_of_abiLowerSoundTermNoTpidr_conseq
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  AbiCallOk.conseq hStack hPre hPost (abiCallOk_of_abiLowerSoundTermNoTpidr hLower hWp)

/-- Lift a `tpidr`-free `Arm64AbiLowerSoundTermNoTpidrMod16` + `wpFnTerm` proof into an arbitrary
    `AbiSpec`, exposing `(ab s).toNat % 16 = mod16 s` with ZERO `SepNoTpidr` instances. -/
theorem abiCallOk_of_abiLowerSoundTermNoTpidrMod16_conseq
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {mod16 : AllocaId → Nat} {fn : V4Fn} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (∀ s : AllocaId, (ab s).toNat % 16 = mod16 s) →
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  AbiCallOk.conseq hStack hPre hPost (abiCallOk_of_abiLowerSoundTermNoTpidrMod16 hLower hWp)

/-- Lift a `tpidr`-free `Arm64AbiLowerSoundTermNoTpidrWith` + `wpFnTerm` proof into an arbitrary
    `AbiSpec`, exposing `abPred ab` with ZERO `SepNoTpidr` instances. -/
theorem abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {abiSpec : AbiSpec}
    {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      abPred ab →
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  AbiCallOk.conseq hStack hPre hPost (abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower hWp)

/-- Turn an `AbiCallOk` proof into a persistent `FnSpecAt` for a callee `V4CallSpec`. -/
theorem fnSpecAt_of_abiCallOk_v4 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {sig : CallSig}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, v4Spec.pre (readCallConvArgs cc rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs,
      abiSpec.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig v4Spec) := by
  have hFlav : sig.flavor = flavor := by
    unfold callConvToCallSig? at hSig
    cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;>
      cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
      simp [hA, hR, callConvToCallSigAux] at hSig
    subst hSig; rfl
  apply fnSpecAt_of_abiCallOk
  rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  change AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) sig.flavor
  rw [hFlav]
  exact AbiCallOk.conseq hStack hPre hPost hOk

/-! ## 2. Block, Pure-Op, & Pure-Prefix Stepping (`LeakModel.erased`) -/

/-- Unfold one basic block of `wpBlockTerm` in `.erased` mode. -/
theorem wpBlockTerm_step_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fn : V4Fn) (ab : AllocaId → BitVec 64) (post tailPost : List Val → SepProp)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (blkId : BlockId) (args : List Val) (blk : V4Block)
    (hBlk : fn.blocks[blkId]? = some blk) (P : SepProp)
    (hBody : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
      wpTerm arm64V4Arch .erased envCtx blkId
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env') :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args := by
  have hStep : P ⊢ wpBlockStep arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit
      (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit) blkId args := by
    change P ⊢ match fn.blocks[blkId]? with
      | none => ⌜False⌝
      | some b => emp ∗ wpOps arm64V4Arch .erased envCtx cfg ab onExit b.ops args.reverse fun env' =>
          wpTerm arm64V4Arch .erased envCtx blkId
            (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
            post tailPost b.term env'
    rw [hBlk]
    exact Entails.trans hBody (Entails.of_eq (emp_sepConj _).symm)
  exact Entails.trans hStep
    (wpBlockTerm_unfold arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit blkId args)

/-- Close `wpOps []` directly into its continuation. -/
theorem wpOps_nil_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (h : P ⊢ k env) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit [] env k := h

/-- Step a single `Op.pure` under `wpOps` in `.erased` mode. -/
theorem wpOps_cons_pure_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (op : CorePureOp) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp)
    (h : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (evalCorePureOp envCtx.symAddr ab cfg.tlsBase op (envGetList env argVars) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.pure op argVars :: rest) env k := by
  cases op with
  | bin bop w =>
    by_cases hDiv : bop.isDiv
    · change P ⊢ (if bop.isDiv then _ else _)
      simp only [hDiv, ↓reduceIte]
      exact Entails.trans h (Entails.of_eq (emp_sepConj _).symm)
    · change P ⊢ (if bop.isDiv then _ else _)
      simp only [hDiv, Bool.false_eq_true, ↓reduceIte]
      exact h
  | _ => exact h

/-- Split the maximal leading prefix of `Op.pure` instructions from `ops`. -/
@[expose] def splitPureOps : List Op → List (CorePureOp × List VarId) × List Op
  | .pure op args :: rest =>
      let (ps, tail) := splitPureOps rest
      ((op, args) :: ps, tail)
  | ops => ([], ops)

/-- Evaluate a list of pure operations sequentially in SSA environment `env`. -/
@[expose] def evalPureOps (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tlsBase : BitVec 64) : List (CorePureOp × List VarId) → List Val → List Val
  | [], env => env
  | (op, args) :: ps, env =>
      evalPureOps symAddr ab tlsBase ps
        (evalCorePureOp symAddr ab tlsBase op (envGetList env args) :: env)

/-- Base equation for `evalPureOps` on an empty list. -/
theorem evalPureOps_nil (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tlsBase : BitVec 64) (env : List Val) :
    evalPureOps symAddr ab tlsBase [] env = env := rfl

/-- Linear single-op unfolding equation for `evalPureOps`, letting callers step pure prefixes
    one operation at a time without exponential term blowup. -/
theorem evalPureOps_step (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tlsBase : BitVec 64) (op : CorePureOp) (args : List VarId)
    (ps : List (CorePureOp × List VarId)) (env : List Val) :
    evalPureOps symAddr ab tlsBase ((op, args) :: ps) env =
      evalPureOps symAddr ab tlsBase ps
        (evalCorePureOp symAddr ab tlsBase op (envGetList env args) :: env) := rfl

/-- Linear single-op rewrite step for `evalPureOps` with an explicit evaluated value `v`,
    enabling `O(N)` sequential stepping of long pure blocks. -/
theorem evalPureOps_step_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tlsBase : BitVec 64) (op : CorePureOp) (args : List VarId)
    (ps : List (CorePureOp × List VarId)) (env : List Val) (v : Val)
    (hv : evalCorePureOp symAddr ab tlsBase op (envGetList env args) = v) :
    evalPureOps symAddr ab tlsBase ((op, args) :: ps) env =
      evalPureOps symAddr ab tlsBase ps (v :: env) := by
  rw [evalPureOps_step, hv]

/-- Composition law for `evalPureOps` over list append (for chunking long pure prefixes). -/
theorem evalPureOps_append (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tlsBase : BitVec 64) (ps1 ps2 : List (CorePureOp × List VarId)) (env : List Val) :
    evalPureOps symAddr ab tlsBase (ps1 ++ ps2) env =
      evalPureOps symAddr ab tlsBase ps2 (evalPureOps symAddr ab tlsBase ps1 env) := by
  induction ps1 generalizing env with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨op, args⟩
      exact ih _

/-- Step the entire maximal leading `Op.pure` prefix of `ops` in O(1) proof-term size,
    evaluating the prefix via `evalPureOps` and binding the resulting environment `env'`. -/
theorem wpOps_skipPure {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops rest : List Op} {pures : List (CorePureOp × List VarId)} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hSplit : splitPureOps ops = (pures, rest))
    (hCont : ∀ env', env' = evalPureOps envCtx.symAddr ab cfg.tlsBase pures env →
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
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
          simp only [Prod.mk.injEq] at hSplit
          rcases hSplit with ⟨rfl, rfl⟩
          refine wpOps_cons_pure_erased envCtx cfg ab onExit pop args tl env k P ?_
          exact ih hTl (fun env' hEq => hCont env' hEq)
      | undef _ | assert _ | load _ _ | store _ _ _ | loadAtm _ _ _ | storeAtm _ _ _ _
      | rmwAtm _ _ _ _ _ | casAtm _ _ _ _ _ _ | storeExcl _ _ _ _ | call _ _ _
      | callInd _ _ _ | syscall _ _ | isaRaw _ _ =>
          simp only [splitPureOps, Prod.mk.injEq] at hSplit
          rcases hSplit with ⟨rfl, rfl⟩
          exact hCont env rfl

/-- Step the entire leading `Op.pure` prefix of `ops` directly into the reduced environment. -/
theorem wpOps_skipPure_direct {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops rest : List Op} {pures : List (CorePureOp × List VarId)} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hSplit : splitPureOps ops = (pures, rest))
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (evalPureOps envCtx.symAddr ab cfg.tlsBase pures env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit ops env k :=
  wpOps_skipPure hSplit fun _ hEq => hEq ▸ hCont

/-- Safe single-op `with_reducible`-guarded pure stepper that will never unfold non-`Op.pure`
    heads via defeq. -/
macro (priority := low) "wp_pure_step" : tactic =>
  `(tactic| with_reducible apply ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_pure_erased)

/-- Repeat `wp_pure_step` across any consecutive `Op.pure` prefix. -/
macro (priority := low) "wp_pure_steps" : tactic =>
  `(tactic| repeat (with_reducible apply ProofLib.Arm64.V4.ErasedSteps.wpOps_cons_pure_erased))

/-- Step a single `Op.undef ty` under `wpOps` in `.erased` mode. -/
theorem wpOps_cons_undef_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (ty : Ty) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (hRest : ∀ v : Val, v.ty = ty →
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.undef ty :: rest) env k := by
  change P ⊢ ∀ₛ v : Val, ⌜v.ty = ty⌝ -∗
    wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (v :: env) k
  refine sepForall_intro fun v => sepImp_intro ?_
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left (hRest v))

/-- Step a single `Op.assert condVar` under `wpOps` in `.erased` mode. -/
theorem wpOps_cons_assert_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (condVar : VarId) (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (hCond : (envGet env condVar).asBool = true)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.assert condVar :: rest) env k := by
  change P ⊢ ⌜(envGet env condVar).asBool = true⌝ ∗
    wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k
  exact pure_sepConj_intro_left hCond hRest

/-! ## 3. Memory Load & Store Stepping (`LeakModel.erased`) -/

/-- Step a single `Op.load` from a `ptsTo` slice (`bs.length = w.bytes`) in `.erased` mode. -/
theorem wpOps_cons_load_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr dq bs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo addr dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k := by
  have hIntro : (emp ∗ (ptsTo (envGet env addrVar).as64 dq bs ∗ P)) ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar) env
        (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :=
    wpOp_load_intro arm64V4Arch .erased envCtx cfg ab onExit w addrVar env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) dq bs hLen (P := P)
      (by rw [hAddr]; exact hRest)
  rw [hAddr, emp_sepConj] at hIntro
  exact hIntro

/-- Step a single `Op.load` from a read-only subslice at `base + off` of `ptsTo base dq fullBs`
    in `.erased` mode, automatically closing the slice back into `ptsTo base dq fullBs`. -/
theorem wpOps_cons_load_ro_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp)
    (base : BitVec 64) (dq : Dfrac) (fullBs : List (BitVec 8)) (off : Nat)
    (sliceBs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ fullBs.length)
    (hSlice : AtomSep.Pure.readSlice fullBs off w.bytes = sliceBs)
    (hRest : (ptsTo base dq fullBs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w sliceBs :: env) k) :
    (ptsTo base dq fullBs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load w addrVar :: rest) env k := by
  have hLen : sliceBs.length = w.bytes := by
    rw [← hSlice]
    exact AtomSep.Pure.readSlice_length hBnd
  have hFoc := ptsTo_focus_ro (base := base) (addr := base + BitVec.ofNat 64 off)
    (dq := dq) (fullBs := fullBs) (off := off) (len := w.bytes) rfl hBnd
  rw [hSlice] at hFoc
  let wand := ptsTo (base + BitVec.ofNat 64 off) dq sliceBs -∗ ptsTo base dq fullBs
  refine Entails.trans (sepConj_mono_left P hFoc) ?_
  refine Entails.trans (Q := ptsTo (base + BitVec.ofNat 64 off) dq sliceBs ∗ (wand ∗ P))
    (by sep_perm) ?_
  refine wpOps_cons_load_erased envCtx cfg ab onExit w addrVar rest env k (wand ∗ P)
    (base + BitVec.ofNat 64 off) dq sliceBs hAddr hLen ?_
  refine Entails.trans (Q := (wand ∗ ptsTo (base + BitVec.ofNat 64 off) dq sliceBs) ∗ P)
    (by sep_perm) ?_
  exact Entails.trans (sepConj_mono_left P (sepImp_elim (Entails.refl _))) hRest

/-- Step a single `Op.store` into an initialized `ptsTo addr .full oldBs` in `.erased` mode. -/
theorem wpOps_cons_store_full_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (addr : BitVec 64) (oldBs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : oldBs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full oldBs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k := by
  have hIntro : (emp ∗ (ptsTo (envGet env addrVar).as64 .full oldBs ∗ P)) ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar) env
        (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :=
    wpOp_store_intro_full arm64V4Arch .erased envCtx cfg ab onExit w addrVar valVar env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) oldBs hLen (P := P)
      (by rw [hAddr]; exact hRest)
  rw [hAddr, emp_sepConj] at hIntro
  exact hIntro

/-- Step a single `Op.store` into uninitialized `ptsToUninit addr w.bytes` in `.erased` mode. -/
theorem wpOps_cons_store_uninit_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (addr : BitVec 64)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRest : (P ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr w.bytes ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k := by
  have hIntro : (emp ∗ (ptsToUninit (envGet env addrVar).as64 w.bytes ∗ P)) ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar) env
        (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :=
    wpOp_store_intro_uninit arm64V4Arch .erased envCtx cfg ab onExit w addrVar valVar env
      (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) (P := P)
      (by rw [hAddr]; exact hRest)
  rw [hAddr, emp_sepConj] at hIntro
  exact hIntro

/-- Step a single `Op.store` in `.erased` mode when `P` can view-shift (`|==>`) into
    `ptsToUninit addr w.bytes ∗ Q` (e.g., overlapping initialized/uninitialized stack stores). -/
theorem wpOps_cons_store_bupd_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P Q : SepProp) (addr : BitVec 64)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hBupd : P ⊢ |==> (ptsToUninit addr w.bytes ∗ Q))
    (hRest : (Q ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k := by
  change P ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar) env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)
  rw [wpOp_store_erased_eq arm64V4Arch envCtx cfg ab onExit w addrVar valVar env]
  rw [hAddr]
  refine Entails.trans hBupd (bupd_mono ?_)
  exact sepConj_mono (sepOr_intro_left _ _) (sepImp_intro hRest)

/-- Step a single `Op.store` into an in-bounds subslice `[off, off + w.bytes)` of
    `ptsTo base .full fullBs` in `.erased` mode, automatically closing back into
    `ptsTo base .full (writeSlice fullBs off (Val.encodeLE w val))`. -/
theorem wpOps_cons_store_slice_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp)
    (base : BitVec 64) (fullBs : List (BitVec 8)) (off : Nat)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ fullBs.length)
    (hRest : (ptsTo base .full (AtomSep.Pure.writeSlice fullBs off
        (Val.encodeLE w (envGet env valVar))) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo base .full fullBs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addrVar valVar :: rest) env k := by
  have hFoc := ptsTo_focus_rw (base := base) (addr := base + BitVec.ofNat 64 off)
    (fullBs := fullBs) (off := off) (len := w.bytes) rfl hBnd
  have hOldLen : (AtomSep.Pure.readSlice fullBs off w.bytes).length = w.bytes :=
    AtomSep.Pure.readSlice_length hBnd
  have hNewLen : (Val.encodeLE w (envGet env valVar)).length = w.bytes :=
    Val.encodeLE_length w (envGet env valVar)
  let wand := ∀ₛ patch, ⌜patch.length = w.bytes⌝ -∗
    ptsTo (base + BitVec.ofNat 64 off) .full patch -∗
    ptsTo base .full (AtomSep.Pure.writeSlice fullBs off patch)
  refine Entails.trans (sepConj_mono_left P hFoc) ?_
  refine Entails.trans
    (Q := ptsTo (base + BitVec.ofNat 64 off) .full (AtomSep.Pure.readSlice fullBs off w.bytes) ∗
      (wand ∗ P)) (by sep_perm) ?_
  refine wpOps_cons_store_full_erased envCtx cfg ab onExit w addrVar valVar rest env k (wand ∗ P)
    (base + BitVec.ofNat 64 off) (AtomSep.Pure.readSlice fullBs off w.bytes) hAddr hOldLen ?_
  have hInst : wand ⊢ (ptsTo (base + BitVec.ofNat 64 off) .full
      (Val.encodeLE w (envGet env valVar)) -∗
      ptsTo base .full (AtomSep.Pure.writeSlice fullBs off
        (Val.encodeLE w (envGet env valVar)))) := by
    refine Entails.trans (sepForall_elim _ (Val.encodeLE w (envGet env valVar))) ?_
    refine Entails.trans (Q := (⌜(Val.encodeLE w (envGet env valVar)).length = w.bytes⌝ -∗ _) ∗
        ⌜(Val.encodeLE w (envGet env valVar)).length = w.bytes⌝)
      (Entails.trans (Entails.of_eq (sepConj_emp _).symm)
        (sepConj_mono_right _ (pure_intro hNewLen))) ?_
    exact sepImp_elim (Entails.refl _)
  refine Entails.trans
    (Q := (wand ∗ ptsTo (base + BitVec.ofNat 64 off) .full (Val.encodeLE w (envGet env valVar))) ∗ P)
    (by sep_perm) ?_
  refine Entails.trans (sepConj_mono_left P (Entails.trans (sepConj_mono_left _ hInst)
    (sepImp_elim (Entails.refl _)))) hRest

/-! ## 4. Direct & Indirect Call Stepping (`LeakModel.erased`) -/

/-- Step a single `Op.call` in `.erased` mode using `envCtx.calls`. -/
theorem wpOps_cons_call_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (spec : V4CallSpec SepProp) (P : SepProp)
    (hCall : envCtx.calls sym cc spec)
    (hRest : ∀ retVals : List Val,
      (P ∗ spec.post (envGetList env argVars) retVals) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.call sym cc argVars :: rest) env k :=
  wpOp_call_intro arm64V4Arch .erased envCtx cfg ab onExit sym cc argVars env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k) spec hCall hRest

/-- Step a single `Op.callInd` in `.erased` mode using `envCtx.callsInd`. -/
theorem wpOps_cons_callInd_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (tgtVar : VarId) (cc : CallConvId) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (tgt : BitVec 64) (spec : V4CallSpec SepProp) (P : SepProp)
    (hTgt : (envGet env tgtVar).as64 = tgt)
    (hCall : envCtx.callsInd tgt cc spec)
    (hRest : ∀ retVals : List Val,
      (P ∗ spec.post (envGetList env argVars) retVals) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.callInd tgtVar cc argVars :: rest) env k := by
  refine wpOps_callInd_erased_rule arm64V4Arch envCtx cfg ab onExit
    (hCall := by rw [hTgt]; exact hCall) (hPre := Entails.refl _) fun retVals => ?_
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hRest retVals)

/-! ## 5. Atomic & Exclusive Memory Stepping (`LeakModel.erased`) -/

/-- Step a single `Op.loadAtm` from a `ptsTo` slice (`bs.length = w.bytes`) in `.erased` mode. -/
theorem wpOps_cons_loadAtm_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (ord : AtomOrd) (addrVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr dq bs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo addr dq bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.loadAtm w ord addrVar :: rest) env k := by
  change (ptsTo addr dq bs ∗ P) ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit
    (.loadAtm w ord addrVar) env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)
  rw [wpOp_loadAtm_erased_eq arm64V4Arch envCtx cfg ab onExit w ord addrVar env]
  rw [hAddr]
  refine Entails.trans ?_ (sepExists_intro _ dq)
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine pure_sepConj_intro_left hLen ?_
  exact sepConj_mono_right _ (sepImp_intro hRest)

/-- Step a single `Op.storeAtm` into an initialized `ptsTo addr .full oldBs` in `.erased` mode. -/
theorem wpOps_cons_storeAtm_full_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (ord : AtomOrd) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (addr : BitVec 64) (oldBs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : oldBs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full oldBs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit
        (Op.storeAtm w ord addrVar valVar :: rest) env k := by
  change (ptsTo addr .full oldBs ∗ P) ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit
    (.storeAtm w ord addrVar valVar) env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)
  rw [wpOp_storeAtm_erased_eq arm64V4Arch envCtx cfg ab onExit w ord addrVar valVar env]
  rw [hAddr]
  refine Entails.trans ?_ (bupd_intro _)
  refine sepConj_mono ?_ (sepImp_intro hRest)
  refine Entails.trans ?_ (sepOr_intro_right _ _)
  refine Entails.trans ?_ (sepExists_intro _ oldBs)
  exact pure_sepConj_intro_left hLen (Entails.refl _)

/-- Step a single `Op.storeAtm` into uninitialized `ptsToUninit addr w.bytes` in `.erased` mode. -/
theorem wpOps_cons_storeAtm_uninit_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (ord : AtomOrd) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (addr : BitVec 64)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRest : (P ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit addr w.bytes ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit
        (Op.storeAtm w ord addrVar valVar :: rest) env k := by
  change (ptsToUninit addr w.bytes ∗ P) ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit
    (.storeAtm w ord addrVar valVar) env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)
  rw [wpOp_storeAtm_erased_eq arm64V4Arch envCtx cfg ab onExit w ord addrVar valVar env]
  rw [hAddr]
  refine Entails.trans ?_ (bupd_intro _)
  exact sepConj_mono (sepOr_intro_left _ _) (sepImp_intro hRest)

/-- Step a single `Op.casAtm` on an initialized `ptsTo addr .full bs` cell in `.erased` mode. -/
theorem wpOps_cons_casAtm_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (ordSucc ordFail : AtomOrd) (addrVar expVar desVar : VarId)
    (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (addr : BitVec 64) (bs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr .full
        (if decide (Val.decodeLE w bs = envGet env expVar) then
          Val.encodeLE w (envGet env desVar)
        else bs)) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo addr .full bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit
        (Op.casAtm w ordSucc ordFail addrVar expVar desVar :: rest) env k := by
  change (ptsTo addr .full bs ∗ P) ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit
    (.casAtm w ordSucc ordFail addrVar expVar desVar) env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)
  rw [wpOp_casAtm_erased_eq arm64V4Arch envCtx cfg ab onExit w ordSucc ordFail addrVar expVar desVar env]
  rw [hAddr]
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine pure_sepConj_intro_left hLen ?_
  exact sepConj_mono_right _ (sepImp_intro hRest)

/-- Step a single `Op.rmwAtm` on an initialized `ptsTo addr .full bs` cell in `.erased` mode. -/
theorem wpOps_cons_rmwAtm_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (rop : RmwOp) (w : MemW) (ord : AtomOrd) (addrVar valVar : VarId)
    (rest : List Op) (env : List Val) (k : List Val → SepProp) (P : SepProp)
    (addr : BitVec 64) (bs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hRest : (P ∗ ptsTo addr .full
        (Val.encodeLE w (evalRmwVal rop w (Val.decodeLE w bs) (envGet env valVar)))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    (ptsTo addr .full bs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit
        (Op.rmwAtm rop w ord addrVar valVar :: rest) env k := by
  change (ptsTo addr .full bs ∗ P) ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit
    (.rmwAtm rop w ord addrVar valVar) env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)
  rw [wpOp_rmwAtm_erased_eq arm64V4Arch envCtx cfg ab onExit rop w ord addrVar valVar env]
  rw [hAddr]
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine pure_sepConj_intro_left hLen ?_
  exact sepConj_mono_right _ (sepImp_intro hRest)

/-- Step a single `Op.storeExcl` on an initialized `ptsTo addr .full oldBs` cell in `.erased` mode,
    consuming one unit of `arm64V4Arch.exclFuel fuel` and branching on success vs. spurious failure. -/
theorem wpOps_cons_storeExcl_full_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (ord : AtomOrd) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (fuel : Nat) (addr : BitVec 64) (oldBs : List (BitVec 8))
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : oldBs.length = w.bytes)
    (hSucc : (P ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool true :: env) k)
    (hFail : 0 < fuel → (P ∗ arm64V4Arch.exclFuel (fuel - 1) ∗ ptsTo addr .full oldBs) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool false :: env) k) :
    (arm64V4Arch.exclFuel fuel ∗ ptsTo addr .full oldBs ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit
        (Op.storeExcl w ord addrVar valVar :: rest) env k := by
  have hIntro := wpOp_storeExcl_intro_init arm64V4Arch .erased envCtx cfg ab onExit
    w ord addrVar valVar env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)
    fuel oldBs hLen (P := P) (by rw [hAddr]; exact hSucc) (fun hPos => by rw [hAddr]; exact hFail hPos)
  rw [hAddr] at hIntro
  refine Entails.trans ?_ hIntro
  change (arm64V4Arch.exclFuel fuel ∗ ptsTo addr .full oldBs ∗ P) ⊢
    (arm64V4Arch.exclFuel fuel ∗ emp ∗ (ptsTo addr .full oldBs ∗ P))
  sep_perm

/-- Step a single `Op.storeExcl` on an uninitialized `ptsToUninit addr w.bytes` cell in `.erased`
    mode, consuming one unit of `arm64V4Arch.exclFuel fuel` and branching on success vs. failure. -/
theorem wpOps_cons_storeExcl_uninit_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : MemW) (ord : AtomOrd) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (fuel : Nat) (addr : BitVec 64)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hSucc : (P ∗ ptsTo addr .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool true :: env) k)
    (hFail : 0 < fuel → (P ∗ arm64V4Arch.exclFuel (fuel - 1) ∗ ptsToUninit addr w.bytes) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.bool false :: env) k) :
    (arm64V4Arch.exclFuel fuel ∗ ptsToUninit addr w.bytes ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit
        (Op.storeExcl w ord addrVar valVar :: rest) env k := by
  have hIntro := wpOp_storeExcl_intro_uninit arm64V4Arch .erased envCtx cfg ab onExit
    w ord addrVar valVar env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)
    fuel (P := P) (by rw [hAddr]; exact hSucc) (fun hPos => by rw [hAddr]; exact hFail hPos)
  rw [hAddr] at hIntro
  refine Entails.trans ?_ hIntro
  change (arm64V4Arch.exclFuel fuel ∗ ptsToUninit addr w.bytes ∗ P) ⊢
    (arm64V4Arch.exclFuel fuel ∗ emp ∗ (ptsToUninit addr w.bytes ∗ P))
  sep_perm

/-! ## 6. Pure Raw Island Stepping (`Op.isaRaw`, `LeakModel.erased`) -/

/-- Generic erased-mode stepper for any registered AArch64 `Op.isaRaw` island. -/
theorem wpOps_cons_isaRaw_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (id : RawId) (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
    (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp)
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hRest : ∀ outs : List Val,
      arm64RawRel cfg id (envGetList env argVars) outs →
      outs.length = retTys.length →
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (outs.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw id argVars :: rest) env k := by
  change P ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw id argVars) env
    (fun env' => wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env' k)
  rw [wpOp_isaRaw_erased_eq arm64V4Arch envCtx cfg ab onExit id eff timing retTys
    argVars env _ (by rw [arm64V4Arch_rawTable]; exact hTab)]
  refine sepForall_intro fun outs => sepImp_intro ?_
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) (pure_sepConj_elim_left fun ⟨hRel, hLen⟩ => ?_)
  rw [arm64V4Arch_rawRel] at hRel
  exact hRest outs hRel hLen

/-- Step a single `Op.isaRaw 9 [a, b]` (`SMULH`) in `.erased` mode. -/
theorem wpOps_cons_smulh_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (v1 v2 : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (vn vm : BitVec 64)
    (hIns : envGetList env [v1, v2] = [.int .w64 vn, .int .w64 vm])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (((vn.signExtend 128 * vm.signExtend 128) >>> 64).truncate 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 9 [v1, v2] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased envCtx cfg ab onExit 9 .pureDet .ditSafe [.int .w64]
    [v1, v2] rest env k P rfl fun outs hRel _ => ?_
  have hRel' := (arm64RawRel_smulh cfg (envGetList env [v1, v2]) outs).mp hRel
  rw [hIns] at hRel'
  rcases hRel' with ⟨a, b, hEq, hOut⟩
  injection hEq with hA hEq2; injection hEq2 with hB _
  cases hA; cases hB; subst hOut
  exact hRest

/-- Step a single `Op.isaRaw 10 [a, b]` (`UMULH`) in `.erased` mode. -/
theorem wpOps_cons_umulh_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (v1 v2 : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (vn vm : BitVec 64)
    (hIns : envGetList env [v1, v2] = [.int .w64 vn, .int .w64 vm])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (((vn.zeroExtend 128 * vm.zeroExtend 128) >>> 64).truncate 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 10 [v1, v2] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased envCtx cfg ab onExit 10 .pureDet .ditSafe [.int .w64]
    [v1, v2] rest env k P rfl fun outs hRel _ => ?_
  have hRel' := (arm64RawRel_umulh cfg (envGetList env [v1, v2]) outs).mp hRel
  rw [hIns] at hRel'
  rcases hRel' with ⟨a, b, hEq, hOut⟩
  injection hEq with hA hEq2; injection hEq2 with hB _
  cases hA; cases hB; subst hOut
  exact hRest

/-- Step a single `Op.isaRaw 0x110 [v]` (`fmov w, s`) in `.erased` mode. -/
theorem wpOps_cons_fmovWFromS_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (v : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (vn : BitVec 128)
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 ((vn.truncate 32).zeroExtend 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x110 [v] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased envCtx cfg ab onExit 0x110 .pureDet .varTime [.int .w64]
    [v] rest env k P rfl fun outs hRel _ => ?_
  have hSimd := (arm64RawRel_of_ge_0x100 cfg (by decide : 0x100 ≤ 0x110) _ outs).mp hRel
  have ⟨vn', hEq, hOut⟩ := (arm64RawSimdRel_fmovWFromS_iff _ outs).mp hSimd
  rw [hIns] at hEq
  injection hEq with hV; injection hV with hV; subst hV; subst hOut
  exact hRest

/-- Step a single `Op.isaRaw 0x111 [v]` (`fmov x, d`) in `.erased` mode. -/
theorem wpOps_cons_fmovXFromD_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (v : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (vn : BitVec 128)
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int .w64 (vn.truncate 64) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x111 [v] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased envCtx cfg ab onExit 0x111 .pureDet .varTime [.int .w64]
    [v] rest env k P rfl fun outs hRel _ => ?_
  have hSimd := (arm64RawRel_of_ge_0x100 cfg (by decide : 0x100 ≤ 0x111) _ outs).mp hRel
  have ⟨vn', hEq, hOut⟩ := (arm64RawSimdRel_fmovXFromD_iff _ outs).mp hSimd
  rw [hIns] at hEq
  injection hEq with hV; injection hV with hV; subst hV; subst hOut
  exact hRest

/-- Step a single `Op.isaRaw 0x113 [v]` (`fmov s, w`) in `.erased` mode. -/
theorem wpOps_cons_fmovSFromW_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (v : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (xn : BitVec 64)
    (hIns : envGetList env [v] = [.int .w64 xn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((xn.truncate 32).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x113 [v] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased envCtx cfg ab onExit 0x113 .pureDet .varTime [.v128]
    [v] rest env k P rfl fun outs hRel _ => ?_
  have hSimd := (arm64RawRel_of_ge_0x100 cfg (by decide : 0x100 ≤ 0x113) _ outs).mp hRel
  have ⟨xn', hEq, hOut⟩ := (arm64RawSimdRel_fmovSFromW_iff _ outs).mp hSimd
  rw [hIns] at hEq
  injection hEq with hV; cases hV; subst hOut
  exact hRest

/-- Step a single `Op.isaRaw 0x114 [v]` (`fmov d, x`) in `.erased` mode. -/
theorem wpOps_cons_fmovDFromX_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (v : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (xn : BitVec 64)
    (hIns : envGetList env [v] = [.int .w64 xn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (xn.zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x114 [v] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased envCtx cfg ab onExit 0x114 .pureDet .varTime [.v128]
    [v] rest env k P rfl fun outs hRel _ => ?_
  have hSimd := (arm64RawRel_of_ge_0x100 cfg (by decide : 0x100 ≤ 0x114) _ outs).mp hRel
  have ⟨xn', hEq, hOut⟩ := (arm64RawSimdRel_fmovDFromX_iff _ outs).mp hSimd
  rw [hIns] at hEq
  injection hEq with hV; cases hV; subst hOut
  exact hRest

/-- Step a single `Op.isaRaw (SimdRawKey.scalarToV128 w).toRawId [v]` (`0x100..0x103`) in
    `.erased` mode. -/
theorem wpOps_cons_scalarToV128_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : W) (v : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (x : BitVec w.bits)
    (hIns : envGetList env [v] = [.int w x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (x.zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.scalarToV128 w).toRawId [v] :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.scalarToV128 w).toRawId = some (.pureDet, .ditSafe, [.v128]) := by
    cases w <;> rfl
  have hGe : 0x100 ≤ (SimdRawKey.scalarToV128 w).toRawId := by
    cases w <;> decide
  refine wpOps_cons_isaRaw_erased envCtx cfg ab onExit (SimdRawKey.scalarToV128 w).toRawId
    .pureDet .ditSafe [.v128] [v] rest env k P hTab fun outs hRel _ => ?_
  have hSimd := (arm64RawRel_of_ge_0x100 cfg hGe _ outs).mp hRel
  have ⟨x', hEq, hOut⟩ := (arm64RawSimdRel_scalarToV128_iff w _ outs).mp hSimd
  rw [hIns] at hEq
  injection hEq with hV; cases hV; subst hOut
  exact hRest

/-- Step a single `Op.isaRaw 0x102 [v]` (`scalarToV128 .w32`) in `.erased` mode. -/
theorem wpOps_cons_scalar32ToV128_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (v : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (x : BitVec 32)
    (hIns : envGetList env [v] = [.int .w32 x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (x.zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x102 [v] :: rest) env k :=
  wpOps_cons_scalarToV128_erased envCtx cfg ab onExit .w32 v rest env k P x hIns hRest

/-- Step a single `Op.isaRaw 0x103 [v]` (`scalarToV128 .w64`) in `.erased` mode. -/
theorem wpOps_cons_scalar64ToV128_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (v : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (x : BitVec 64)
    (hIns : envGetList env [v] = [.int .w64 x])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 (x.zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 0x103 [v] :: rest) env k :=
  wpOps_cons_scalarToV128_erased envCtx cfg ab onExit .w64 v rest env k P x hIns hRest

/-- Step a single `Op.isaRaw (SimdRawKey.v128ToScalar w).toRawId [v]` (`0x104..0x107`) in
    `.erased` mode. -/
theorem wpOps_cons_v128ToScalar_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : W) (v : VarId) (rest : List Op) (env : List Val)
    (k : List Val → SepProp) (P : SepProp) (vn : BitVec 128)
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.int w (vn.truncate w.bits) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit
      (Op.isaRaw (SimdRawKey.v128ToScalar w).toRawId [v] :: rest) env k := by
  have hTab : arm64RawTable (SimdRawKey.v128ToScalar w).toRawId = some (.pureDet, .ditSafe, [.int w]) := by
    cases w <;> rfl
  have hGe : 0x100 ≤ (SimdRawKey.v128ToScalar w).toRawId := by
    cases w <;> decide
  refine wpOps_cons_isaRaw_erased envCtx cfg ab onExit (SimdRawKey.v128ToScalar w).toRawId
    .pureDet .ditSafe [.int w] [v] rest env k P hTab fun outs hRel _ => ?_
  have hSimd := (arm64RawRel_of_ge_0x100 cfg hGe _ outs).mp hRel
  have ⟨vn', hEq, hOut⟩ := (arm64RawSimdRel_v128ToScalar_iff w _ outs).mp hSimd
  rw [hIns] at hEq
  injection hEq with hV; injection hV with hV; subst hV; subst hOut
  exact hRest

/-! ## 7. Terminator Stepping (`wpTerm`, `LeakModel.erased`) -/

/-- Close `wpTerm` on `Term.ret`. -/
theorem wpTerm_ret_erased (envCtx : Arm64EnvCtx) (bid : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (retVars : List VarId) (env : List Val) (P : SepProp)
    (h : P ⊢ post (envGetList env retVars)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.ret retVars) env := h

/-- Close `wpTerm` on `Term.br`. -/
theorem wpTerm_br_erased (envCtx : Arm64EnvCtx) (bid : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (tgt : BlockId) (argVars : List VarId) (env : List Val) (P : SepProp)
    (h : P ⊢ jump tgt (envGetList env argVars)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost (Term.br tgt argVars) env := h

/-- Close `wpTerm` on `Term.condBr` in `.erased` mode. -/
theorem wpTerm_condBr_erased (envCtx : Arm64EnvCtx) (bid : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (cVar : VarId) (tId : BlockId) (tArgs : List VarId) (fId : BlockId) (fArgs : List VarId)
    (env : List Val) (P : SepProp)
    (h : P ⊢ if (envGet env cVar).asBool then jump tId (envGetList env tArgs)
             else jump fId (envGetList env fArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
      (Term.condBr cVar tId tArgs fId fArgs) env := by
  change P ⊢ emp ∗ (if (envGet env cVar).asBool then jump tId (envGetList env tArgs)
    else jump fId (envGetList env fArgs))
  exact Entails.trans h (Entails.of_eq (emp_sepConj _).symm)

/-- Close `wpTerm` on a matching `Term.switch` arm in `.erased` mode. -/
theorem wpTerm_switch_arm_erased (envCtx : Arm64EnvCtx) (bid : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (scrut : VarId) (arms : List (BlockId × List VarId))
    (defTgt : Option (BlockId × List VarId)) (env : List Val) (P : SepProp)
    (tgt : BlockId) (armArgs : List VarId)
    (hArm : arms[(envGet env scrut).asNat]? = some (tgt, armArgs))
    (h : P ⊢ jump tgt (envGetList env armArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
      (Term.switch scrut arms defTgt) env := by
  rw [wpTerm_switch_arm_erased_eq arm64V4Arch envCtx bid jump post tailPost scrut arms defTgt env
    tgt armArgs hArm]
  exact h

/-- Close `wpTerm` on the default branch of `Term.switch` in `.erased` mode. -/
theorem wpTerm_switch_default_erased (envCtx : Arm64EnvCtx) (bid : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (scrut : VarId) (arms : List (BlockId × List VarId))
    (defBlk : BlockId) (defArgs : List VarId) (env : List Val) (P : SepProp)
    (hNone : arms[(envGet env scrut).asNat]? = none)
    (h : P ⊢ jump defBlk (envGetList env defArgs)) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
      (Term.switch scrut arms (some (defBlk, defArgs))) env := by
  rw [wpTerm_switch_default_erased_eq arm64V4Arch envCtx bid jump post tailPost scrut arms defBlk
    defArgs env hNone]
  exact h

/-- Close `wpTerm` on a direct `Term.tailCall` in `.erased` mode using `envCtx.calls`. -/
theorem wpTerm_tailCall_erased (envCtx : Arm64EnvCtx) (bid : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (env : List Val)
    (spec : V4CallSpec SepProp) (P : SepProp)
    (hCall : envCtx.calls sym cc spec)
    (hPost : ∀ retVals : List Val,
      (P ∗ spec.post (envGetList env argVars) retVals) ⊢ tailPost retVals) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
        (Term.tailCall sym cc argVars) env := by
  change (spec.pre (envGetList env argVars) ∗ P) ⊢
    ∃ₛ s : V4CallSpec SepProp, ⌜envCtx.calls sym cc s⌝ ∗
      s.pre (envGetList env argVars) ∗
      (∀ₛ retVals : List Val, s.post (envGetList env argVars) retVals -∗ tailPost retVals)
  refine Entails.trans ?_ (sepExists_intro _ spec)
  refine pure_sepConj_intro_left hCall ?_
  exact sepConj_mono_right _ (sepForall_intro fun retVals => sepImp_intro (hPost retVals))

/-- Close `wpTerm` on an indirect `Term.tailCallInd` in `.erased` mode using `envCtx.callsInd`. -/
theorem wpTerm_tailCallInd_erased (envCtx : Arm64EnvCtx) (bid : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (tgtVar : VarId) (cc : CallConvId) (argVars : List VarId) (env : List Val)
    (tgt : BitVec 64) (spec : V4CallSpec SepProp) (P : SepProp)
    (hTgt : (envGet env tgtVar).as64 = tgt)
    (hCall : envCtx.callsInd tgt cc spec)
    (hPost : ∀ retVals : List Val,
      (P ∗ spec.post (envGetList env argVars) retVals) ⊢ tailPost retVals) :
    (spec.pre (envGetList env argVars) ∗ P) ⊢
      wpTerm arm64V4Arch .erased envCtx bid jump post tailPost
        (Term.tailCallInd tgtVar cc argVars) env := by
  rw [wpTerm_tailCallInd_erased_eq arm64V4Arch envCtx bid jump post tailPost tgtVar cc argVars env]
  rw [hTgt]
  refine Entails.trans ?_ (sepExists_intro _ spec)
  refine pure_sepConj_intro_left hCall ?_
  exact sepConj_mono_right _ (sepForall_intro fun retVals => sepImp_intro (hPost retVals))

/-- Close `wpTerm` on `Term.unreachable` from an absurd precondition `P ⊢ ⌜False⌝`. -/
theorem wpTerm_unreachable_erased (envCtx : Arm64EnvCtx) (bid : BlockId)
    (jump : BlockId → List Val → SepProp) (post tailPost : List Val → SepProp)
    (env : List Val) (P : SepProp) (hFalse : P ⊢ ⌜False⌝) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid jump post tailPost Term.unreachable env := hFalse

end -- public section

end ProofLib.Arm64.V4.ErasedSteps

namespace ProofLib.Arm64.V4

public section

export ErasedSteps (
  abiCallOk_of_abiLowerSoundTermTpidr_ctx
  fnSpecAt_of_abiLowerSoundTermTpidr_ctx
  abiCallOk_of_abiLowerSoundTermTpidrWith_tpidrPre
  abiCallOk_of_abiLowerSoundTermTpidr_tpidrPre
  abiCallOk_of_abiLowerSoundTermTpidr_conseq
  abiCallOk_of_abiLowerSoundTermTpidrMod16_conseq
  abiCallOk_of_abiLowerSoundTermNoTpidr_conseq
  abiCallOk_of_abiLowerSoundTermNoTpidrMod16_conseq
  abiCallOk_of_abiLowerSoundTermNoTpidrWith_conseq
  fnSpecAt_of_abiCallOk_v4
  wpBlockTerm_step_erased
  wpOps_nil_erased
  wpOps_cons_pure_erased
  splitPureOps
  evalPureOps
  evalPureOps_nil
  evalPureOps_step
  evalPureOps_step_eq
  evalPureOps_append
  wpOps_skipPure
  wpOps_skipPure_direct
  wpOps_cons_undef_erased
  wpOps_cons_assert_erased
  wpOps_cons_load_erased
  wpOps_cons_load_ro_erased
  wpOps_cons_store_full_erased
  wpOps_cons_store_uninit_erased
  wpOps_cons_store_bupd_erased
  wpOps_cons_store_slice_erased
  wpOps_cons_call_erased
  wpOps_cons_callInd_erased
  wpOps_cons_loadAtm_erased
  wpOps_cons_storeAtm_full_erased
  wpOps_cons_storeAtm_uninit_erased
  wpOps_cons_casAtm_erased
  wpOps_cons_rmwAtm_erased
  wpOps_cons_storeExcl_full_erased
  wpOps_cons_storeExcl_uninit_erased
  wpOps_cons_isaRaw_erased
  wpOps_cons_smulh_erased
  wpOps_cons_umulh_erased
  wpOps_cons_fmovWFromS_erased
  wpOps_cons_fmovXFromD_erased
  wpOps_cons_fmovSFromW_erased
  wpOps_cons_fmovDFromX_erased
  wpOps_cons_scalarToV128_erased
  wpOps_cons_scalar32ToV128_erased
  wpOps_cons_scalar64ToV128_erased
  wpOps_cons_v128ToScalar_erased
  wpTerm_ret_erased
  wpTerm_br_erased
  wpTerm_condBr_erased
  wpTerm_switch_arm_erased
  wpTerm_switch_default_erased
  wpTerm_tailCall_erased
  wpTerm_tailCallInd_erased
  wpTerm_unreachable_erased
)

end -- public section

end ProofLib.Arm64.V4
