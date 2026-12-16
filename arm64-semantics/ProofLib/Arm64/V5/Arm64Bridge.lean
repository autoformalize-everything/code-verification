/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5
public import ProofLib.Arm64.V4.Upper

import ProofLib.Sep.Tactics
import ProofLib.Effects.Hoare

/-!
# ProofLib V5 Consolidated AArch64 Bridge (`ProofLib.Arm64.V5.Arm64Bridge`)

- **Layer / Role**: Untrusted AArch64 verification bridge (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Architecture** — ONE consolidated AArch64 linking layer + ONE uniform `AbiCallOk` seam, with
  thin Tier-1 wrappers layered directly on top (zero duplicate Arm64 linking):
  1. **Section 1 — Tier 0 `MidProg` Linking (`NoTpidr` & `Tpidr` / `WithTpidr`)**:
     `instHasSyscallFrameArm64`, `machCallWp` / `machEnvCtx`, `Arm64ProgLinked`, `prog_link_sound`,
     `arm64NoTpidr_to_tpidr`, `Arm64ProgLinkedTpidr`, `prog_link_sound_tpidr`, and entry bridges
     `{abiCallOk,fnSpecAt}_of_wpProgCall[_noTpidr,_ctx,_tpidr,_tpidr_ctx,_withTpidr,_gpr]`.
  2. **Section 2 — Uniform `AbiCallOk` Escape-Hatch Seam**:
     `V4CallSpec.ofCallSpecExact`, `fnSpecAt_ofCallSpecExact`, `v4SpecExact`,
     `fnSpecAt_of_abiCallOk_seam`, `fnSpecAt_v4CallSpecRet1_seam`, `abiCallOk_seam_fnSpecAt`,
     `wpProgOps_call_ext_gpr{0,1}`, and `wpProgTerm_tailCall_ext_gpr1`.
  3. **Section 3 — Thin Tier-1 (`Mem2Reg` + `BufReaches` + `liftedCall`) Wrappers**:
     `arm64WpFuncM`, `arm64WpPromotedBlock`, `abiCallOk_of_funcIR_buf_*`,
     `fnSpecAt_of_funcIR_buf_*`, `abiCallOk_of_funcIR_promoted_*`, `fnSpecAt_of_funcIR_promoted_*`,
     `arm64WpFuncM_liftedCall_1[_some]`, `arm64WpFuncM_{call,tailCall}_seam`, and
     `arm64WpPromotedBlock_of_bufReaches`.
  4. **Section 4 — Single-Function `FnSpecAt` / `AbiCallOk` Export Helpers & External Callee Combinators**:
     `Arm64EnvCtx.withCall`, `abiCallOk_of_fnSpecAt_{exact,c}`, `fnSpecAt_of_abiCallOk_ofCallSpecExact`,
     `{abiCallOk,fnSpecAt}_of_singleMidFn_{noTpidr,tpidr}`, and `fnSpecAt_of_callSpec_funcIR_*`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.V5

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2 AtomSep.IPM
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open ProofLib.Core.V5

/-! ## 0. Shared Foundations (`allocaRes`, `HasSyscallFrame`, Certificate Adapters) -/

theorem midAllocaResAux_arm64_eq (idx : Nat) (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) :
    midAllocaResAux arm64V4Arch.logic idx allocas ab = allocaResAux idx allocas ab := by
  induction allocas generalizing idx with
  | nil => rfl
  | cons d rest ih =>
      show (⌜(ab idx).toNat + d.size ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab idx) d.size ∗
        midAllocaResAux arm64V4Arch.logic (idx + 1) rest ab) =
        (⌜(ab idx).toNat + d.size ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab idx) d.size ∗ allocaResAux (idx + 1) rest ab)
      rw [ih (idx + 1)]

@[simp] theorem midAllocaRes_arm64_eq (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) :
    midAllocaRes arm64V4Arch.logic allocas ab = allocaRes allocas ab := midAllocaResAux_arm64_eq 0 allocas ab

private theorem boundedAllocasAux_arm64_eq (idx : Nat) (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) :
    boundedAllocasAux arm64V4Arch.logic idx allocas ab = allocaResAux idx allocas ab := by
  induction allocas generalizing idx with
  | nil => rfl
  | cons d rest ih =>
      show (⌜(ab idx).toNat + d.size ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab idx) d.size ∗
        boundedAllocasAux arm64V4Arch.logic (idx + 1) rest ab) =
        (⌜(ab idx).toNat + d.size ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab idx) d.size ∗ allocaResAux (idx + 1) rest ab)
      rw [ih (idx + 1)]

@[simp] theorem boundedAllocas_eq_allocaRes (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) :
    boundedAllocas arm64V4Arch.logic allocas ab = allocaRes allocas ab := boundedAllocasAux_arm64_eq 0 allocas ab
@[simp] theorem interpBufMem_arm64_nil : interpBufMem arm64V4Arch.logic [] = emp := rfl
@[simp] theorem interpBufMem_arm64_init (a : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (rest : BufMem) :
    interpBufMem arm64V4Arch.logic (.init a dq bs :: rest) = (ptsTo a dq bs ∗ interpBufMem arm64V4Arch.logic rest) := rfl
@[simp] theorem interpBufMem_arm64_uninit (a : BitVec 64) (n : Nat) (rest : BufMem) :
    interpBufMem arm64V4Arch.logic (.uninit a n :: rest) = (ptsToUninit a n ∗ interpBufMem arm64V4Arch.logic rest) := rfl
@[simp] theorem outCellRes_arm64_none (a : BitVec 64) (w : MemW) :
    outCellRes arm64V4Arch.logic (a, w, none) = ptsToUninit a w.bytes := rfl
@[simp] theorem outCellRes_arm64_some (a : BitVec 64) (w : MemW) (v : Val) :
    outCellRes arm64V4Arch.logic (a, w, some v) = ptsTo a .full (Val.encodeLE w v) := rfl

theorem arm64WpSyscall_frame_l (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop) :
    SyscallFrameHyp arm64V4Arch lm cfg onExit := by
  intro R nr args k
  change (R ∗ arm64WpSyscall lm cfg onExit nr args k) ⊢ arm64WpSyscall lm cfg onExit nr args (fun r => R ∗ k r)
  unfold arm64WpSyscall
  cases hwl : arm64SyscallContract.whitelist nr with
  | none => rw [sepConj_comm]; exact pure_sepConj_elim_left False.elim
  | some sc =>
      refine sepForall_intro fun pc => sepForall_intro fun rb => sepForall_intro fun dq => sepForall_intro fun tr => ?_
      refine Entails.trans (sepConj_mono_right R (sepForall_elim _ pc)) ?_
      refine Entails.trans (sepConj_mono_right R (sepForall_elim _ rb)) ?_
      refine Entails.trans (sepConj_mono_right R (sepForall_elim _ dq)) ?_
      refine Entails.trans (sepConj_mono_right R (sepForall_elim _ tr)) (sepImp_intro ?_)
      rw [sepConj_comm]; refine pure_sepConj_elim_left fun hMatch => ?_
      have hMp1 : ∀ Q, (⌜pc.toNat % 4 = 0 ∧ arm64SyscallRegsMatch nr args rb⌝ -∗ Q) ⊢ Q :=
        fun Q => Entails.trans (pure_sepConj_intro_left hMatch (Entails.refl _)) (sepImp_mp_symm _ _)
      refine Entails.trans (sepConj_mono_right R (hMp1 _)) (sepImp_intro ?_)
      rw [sepConj_assoc]; refine Entails.trans (sepConj_mono_right R (sepImp_mp _ _)) ?_
      cases sc.isExiting with
      | true => dsimp only; rw [sepConj_comm]; exact ExecAtEff.frame_drop R (Entails.refl _)
      | false =>
          dsimp only; refine sepForall_intro fun onExit' => ?_
          refine Entails.trans (sepConj_mono_right R (sepForall_elim _ onExit')) (sepImp_intro ?_)
          rw [sepConj_comm]; refine pure_sepConj_elim_left fun hSub => ?_
          have hMp2 : ∀ Q, (⌜∀ o tr, onExit o tr → onExit' o tr⌝ -∗ Q) ⊢ Q :=
            fun Q => Entails.trans (pure_sepConj_intro_left hSub (Entails.refl _)) (sepImp_mp_symm _ _)
          refine Entails.trans (sepConj_mono_right R (hMp2 _)) ?_
          rw [sepConj_comm]; refine Entails.trans (AtomSep.Effects.wpAtEff_frame R) (AtomSep.Effects.wpAtEff_mono fun _ => ?_)
          rw [sepConj_comm, ← sepConj_assoc, sepConj_comm R _, sepConj_assoc]; refine sepConj_mono_right _ ?_
          rw [← sepConj_assoc, sepConj_comm R _, sepConj_assoc]; refine sepConj_mono_right _ ?_
          rw [← sepConj_assoc, sepConj_comm R _, sepConj_assoc]; refine sepConj_mono_right _ ?_
          rw [sepConj_comm, sepExists_sepConj_left]; refine sepExists_elim fun r => Entails.trans ?_ (sepExists_intro _ r)
          rw [sepExists_sepConj_left]; refine sepExists_elim fun tr' => Entails.trans ?_ (sepExists_intro _ tr')
          sep_perm

instance instHasSyscallFrameArm64 (lm : LeakModel) : HasSyscallFrame arm64V4Arch lm where
  frame_l := fun cfg onExit => arm64WpSyscall_frame_l lm cfg onExit

private theorem callConvToCallSig?_flavor {cc : CallConv Arm64Loc} {sn : Nat} {flavor : AbiFlavor}
    {sig : CallSig} (hSig : callConvToCallSig? cc sn flavor = some sig) : sig.flavor = flavor := by
  unfold callConvToCallSig? at hSig
  cases hA : cc.argLocs.mapM arm64LocToRegLoc? <;> cases hR : cc.retLocs.mapM arm64LocToRegLoc? <;>
    simp [hA, hR, callConvToCallSigAux] at hSig
  subst hSig; rfl

private theorem sepConj_sepExists_pull {α : Sort _} (P : SepProp) (Φ : α → SepProp) :
    (P ∗ ∃ₛ x, Φ x) ⊢ ∃ₛ x, P ∗ Φ x := by
  rw [sepConj_comm, sepExists_sepConj_left]; exact sepExists_mono fun _ => Entails.of_eq (sepConj_comm _ _)

private theorem fnSpecAt_of_toAbiSpec {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc} {sn : Nat} {flavor : AbiFlavor}
    {sig : CallSig} {spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc sn flavor = some sig)
    (hAbi : AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc sn spec) flavor) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) := by
  have hFlav := callConvToCallSig?_flavor hSig
  apply fnSpecAt_of_abiCallOk; rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig]
  dsimp only [V4CallSpec.toCallSpec]; rw [hFlav]; exact hAbi

section CertAdapters
variable {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
  {cc : CallConv Arm64Loc} {stackNeed sn₁ sn₂ : Nat} {flavor : AbiFlavor}
  {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}

theorem arm64NoTpidr_to_with (h : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor (fun _ => True) fn := fun tp rb cap p t hsp hcap => by
  obtain ⟨ab, hR⟩ := h tp rb cap p t hsp hcap; exact ⟨ab, trivial, hR⟩
theorem arm64NoTpidr_to_tpidr (h : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) :
    Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn := fun tp rb cap p t hsp hcap => by
  obtain ⟨ab, hR⟩ := h tp rb cap p t hsp hcap; exact ⟨ab, Reaches.frame (R := tpidrOwn .discarded tp) hR⟩
theorem arm64NoTpidrWith_to_tpidrWith (h : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn := h.to_tpidr
theorem arm64Tpidr_to_with (h : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn) :
    Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor (fun _ => True) fn := fun tp rb cap p t hsp hcap => by
  obtain ⟨ab, hR⟩ := h tp rb cap p t hsp hcap; exact ⟨ab, trivial, hR⟩
theorem arm64NoTpidrWith_mono_stackNeed (hle : sn₁ ≤ sn₂)
    (h : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc sn₁ flavor abPred fn) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc sn₂ flavor abPred fn :=
  fun tp rb cap p t hsp hcap => h tp rb cap p t hsp (Nat.le_trans hle hcap)
theorem arm64TpidrWith_mono_stackNeed (hle : sn₁ ≤ sn₂)
    (h : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc sn₁ flavor abPred fn) :
    Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc sn₂ flavor abPred fn :=
  fun tp rb cap p t hsp hcap => h tp rb cap p t hsp (Nat.le_trans hle hcap)
@[expose] def pullbackEnvCtx (envHi : Arm64EnvCtx) (symMap : SymId → SymId)
    (ccMap : CallConvId → CallConvId) (localConvs : CallConvTable Arm64Loc) : Arm64EnvCtx where
  symAddr s := envHi.symAddr (symMap s); calls s c spec := envHi.calls (symMap s) (ccMap c) spec
  callsInd tgt c spec := envHi.callsInd tgt (ccMap c) spec; callConvs := localConvs
theorem arm64NoTpidrWith_remapSyms {envHi : Arm64EnvCtx} {localConvs : CallConvTable Arm64Loc}
    (symMap : SymId → SymId) (ccMap : CallConvId → CallConvId)
    (h : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx (pullbackEnvCtx envHi symMap ccMap localConvs) cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envHi cc stackNeed flavor abPred (remapV4Fn symMap ccMap fn) := fun tp rb cap post tailPost hsp hcap => by
  obtain ⟨ab, hab, hReach⟩ := h tp rb cap post tailPost hsp hcap
  refine ⟨ab, hab, Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepImp_intro (Entails.trans (sepImp_mp _ _) ?_))))) hReach⟩
  exact wpFnTerm_remapSyms arm64V4Arch .erased symMap ccMap envHi (pullbackEnvCtx envHi symMap ccMap localConvs)
    { tlsBase := tp } fn ab _ _ (fun o _ => onExit o) (fun _ => rfl) (fun _ _ _ hC => hC) (fun _ _ _ hI => hI) (readCallConvArgs cc rb)
theorem arm64TpidrWith_remapSyms {envHi : Arm64EnvCtx} {localConvs : CallConvTable Arm64Loc}
    (symMap : SymId → SymId) (ccMap : CallConvId → CallConvId)
    (h : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx (pullbackEnvCtx envHi symMap ccMap localConvs) cc stackNeed flavor abPred fn) :
    Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envHi cc stackNeed flavor abPred (remapV4Fn symMap ccMap fn) := fun tp rb cap post tailPost hsp hcap => by
  obtain ⟨ab, hab, hReach⟩ := h tp rb cap post tailPost hsp hcap
  refine ⟨ab, hab, Reaches.mono_pre (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepImp_intro (Entails.trans (sepImp_mp _ _) ?_)))))) hReach⟩
  exact wpFnTerm_remapSyms arm64V4Arch .erased symMap ccMap envHi (pullbackEnvCtx envHi symMap ccMap localConvs)
    { tlsBase := tp } fn ab _ _ (fun o _ => onExit o) (fun _ => rfl) (fun _ _ _ hC => hC) (fun _ _ _ hI => hI) (readCallConvArgs cc rb)
end CertAdapters

/-! ## 1. Tier 0 `MidProg` Linking (`NoTpidr` & `Tpidr` / `WithTpidr`) -/

@[expose] def machCallWp (onExit : ProcessOutcome → Prop)
    (ctx : SepProp) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (flavor : AbiFlavor) : CallHandler SepProp :=
  fun sym ccId args k =>
    ∃ₛ P_pre : SepProp,
      ⌜∀ (cc : CallConv Arm64Loc) (sig : CallSig),
        ext.callConvs.lookup ccId = some cc → callConvToCallSig? cc (stackOf sym) flavor = some sig →
        ∀ (rb : MachineRegs) (cap : Nat),
          rb.sp.toNat % 16 = 0 → stackOf sym ≤ cap → readCallConvArgs cc rb = args →
          Reaches onExit (ext.symAddr sym) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_pre)
            (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb.sp cap ∗ k (readCallConvRets cc rb'))⌝ ∗
      P_pre

@[expose] def machEnvCtx (onExit : ProcessOutcome → Prop)
    (ctx : SepProp) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (flavor : AbiFlavor) : Arm64EnvCtx where
  symAddr := ext.symAddr
  calls sym ccId spec := ∀ args, spec.pre args ⊢ machCallWp onExit ctx ext stackOf flavor sym ccId args (spec.post args)
  callsInd := ext.callsInd
  callConvs := ext.callConvs

section MidProgLink
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp} {ext : Arm64EnvCtx}
  {stackOf : SymId → Nat} {flavor : AbiFlavor}

private theorem machCallWp_intro {sym : SymId} {ccId : CallConvId} {args : List Val}
    {k : List Val → SepProp} (P_pre : SepProp)
    (h : ∀ (cc : CallConv Arm64Loc) (sig : CallSig), ext.callConvs.lookup ccId = some cc →
      callConvToCallSig? cc (stackOf sym) flavor = some sig → ∀ (rb : MachineRegs) (cap : Nat),
      rb.sp.toNat % 16 = 0 → stackOf sym ≤ cap → readCallConvArgs cc rb = args →
      Reaches onExit (ext.symAddr sym) (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_pre)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ k (readCallConvRets cc rb'))) :
    P_pre ⊢ machCallWp onExit ctx ext stackOf flavor sym ccId args k := by
  unfold machCallWp; refine Entails.trans ?_ (sepExists_intro _ P_pre)
  exact pure_sepConj_intro_left h (Entails.refl P_pre)

private theorem reaches_of_machCallWp {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc}
    {sig : CallSig} {k : List Val → SepProp} {rb : MachineRegs} {cap : Nat}
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : stackOf sym ≤ cap) :
    Reaches onExit (ext.symAddr sym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ machCallWp onExit ctx ext stackOf flavor sym ccId (readCallConvArgs cc rb) k)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ k (readCallConvRets cc rb')) := by
  unfold machCallWp
  have hPull : ∀ (Φ : SepProp → Prop),
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ P_pre) ⊢
      (∃ₛ P_pre : SepProp, ⌜Φ P_pre⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_pre)) := fun Φ => by
    rw [← sepConj_assoc, ← sepConj_assoc, sepConj_comm _ (sepExists _), sepExists_sepConj_left]
    refine sepExists_elim fun P_pre => Entails.trans ?_ (sepExists_intro _ P_pre); sep_perm
  exact Reaches.mono_pre (hPull _) (Reaches.exists_left fun _ => Reaches.pure_left fun hR => hR cc sig hLookup hSig rb cap hsp hcap rfl)

private theorem machCallWp_bupd (sym : SymId) (ccId : CallConvId) (args : List Val) (k : List Val → SepProp) :
    |==> machCallWp onExit ctx ext stackOf flavor sym ccId args k ⊢ machCallWp onExit ctx ext stackOf flavor sym ccId args k :=
  machCallWp_intro _ fun cc sig hLookup hSig rb cap hsp hcap hArgs => by
    have hPush : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ |==> machCallWp onExit ctx ext stackOf flavor sym ccId args k) ⊢
        |==> (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ machCallWp onExit ctx ext stackOf flavor sym ccId args k) :=
      Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_right _ (AtomSep.bupd_frame_l _ _))
        (AtomSep.bupd_frame_l _ _))) (AtomSep.bupd_frame_l _ _)
    refine Reaches.bupd_left hPush ?_; rw [← hArgs]; exact reaches_of_machCallWp hLookup hSig hsp hcap

private theorem machCallWp_elim_uninit (sym : SymId) (ccId : CallConvId) (args : List Val)
    (k : List Val → SepProp) (addr : BitVec 64) (len : Nat) (R : SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ R) ⊢ machCallWp onExit ctx ext stackOf flavor sym ccId args k) :
    (ptsToUninit addr len ∗ R) ⊢ machCallWp onExit ctx ext stackOf flavor sym ccId args k :=
  machCallWp_intro (ptsToUninit addr len ∗ R) fun cc sig hLookup hSig rb cap hsp hcap hArgs => by
    refine Reaches.mono_pre (by sep_perm : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ptsToUninit addr len ∗ R)) ⊢
        (ptsToUninit addr len ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R))) ?_
    refine Reaches.materialize_uninit addr len fun bs hbs => ?_
    refine Reaches.mono_pre (by sep_perm : (ptsTo addr .full bs ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ R)) ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ptsTo addr .full bs ∗ R))) ?_
    refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (h bs hbs)))) ?_
    rw [← hArgs]; exact reaches_of_machCallWp hLookup hSig hsp hcap

theorem machEnvCtx_fnSpecAt [SepPersistent ctx] {sym : SymId} {ccId : CallConvId}
    {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hCall : (machEnvCtx onExit ctx ext stackOf flavor).calls sym ccId spec) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (by
    rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
    exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hCall _))))
      (reaches_of_machCallWp hLookup hSig hsp hcap))

private theorem ext_step_to_machCallWp [SepPersistent ctx] {sym : SymId} {ccId : CallConvId}
    {args : List Val} {k : List Val → SepProp} {spec : V4CallSpec SepProp}
    (hExtFn : ∀ (cc : CallConv Arm64Loc) (sig : CallSig),
      ext.callConvs.lookup ccId = some cc → callConvToCallSig? cc (stackOf sym) flavor = some sig →
      ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec)) :
    (spec.pre args ∗ ∀ₛ rets, spec.post args rets -∗ k rets) ⊢ machCallWp onExit ctx ext stackOf flavor sym ccId args k :=
  machCallWp_intro _ fun cc sig hLookup hSig rb cap hsp hcap hArgs => by
    have hAbi := abiCallOk_of_fnSpecAt (hExtFn cc sig hLookup hSig)
    have hFlav := callConvToCallSig?_flavor hSig
    rw [V4CallSpec.toCallSpec_toAbiSpec_eq hSig] at hAbi; dsimp only [V4CallSpec.toCallSpec] at hAbi
    rw [hFlav, AbiCallOk.def_iff] at hAbi
    have hReach := hAbi rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec] at hReach; rw [hArgs] at hReach
    refine Reaches.conseq (by sep_perm) (fun pc' => ?_) (Reaches.frame (R := ∀ₛ rets, spec.post args rets -∗ k rets) hReach)
    rw [sepConj_comm _ (sepForall _), ← sepConj_assoc, sepConj_comm (sepForall _) (pure _), sepConj_assoc]
    refine sepConj_mono_right _ ?_; rw [sepConj_comm (sepForall _), sepExists_sepConj_left]
    refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
    have hMp : (spec.post args (readCallConvRets cc rb') ∗ (∀ₛ rets, spec.post args rets -∗ k rets)) ⊢ k (readCallConvRets cc rb') :=
      Entails.trans (sepConj_mono_right _ (sepForall_elim _ (readCallConvRets cc rb'))) (sepImp_mp_symm _ _)
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hMp)))

private theorem midFn_preStep {tp : BitVec 64} {mf : MidFn} {cc : CallConv Arm64Loc} {rb : MachineRegs}
    {args : List Val} {k : List Val → SepProp} {ab : AllocaId → BitVec 64}
    (hab : mf.abPred ab) (hArgs : readCallConvArgs cc rb = args) :
    (∀ₛ ab' : AllocaId → BitVec 64, ⌜mf.abPred ab'⌝ -∗
      midAllocaRes arm64V4Arch.logic mf.fn.allocas ab' -∗
        wpFnTerm (midArch arm64V4Arch (machCallWp onExit ctx ext stackOf flavor)) .erased ext
          { tlsBase := tp } mf.fn ab'
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic mf.fn.allocas ab' ∗ k rets))
          (fun rets => |==> (midAllocaRes arm64V4Arch.logic mf.fn.allocas ab' ∗ k rets)) (fun o _ => onExit o) args) ⊢
    (allocaRes mf.fn.allocas ab -∗
      wpFnTerm arm64V4Arch .erased (machEnvCtx onExit ctx ext stackOf flavor) { tlsBase := tp } mf.fn ab
        (fun rets => |==> (allocaRes mf.fn.allocas ab ∗ k rets))
        (fun rets => |==> (allocaRes mf.fn.allocas ab ∗ k rets)) (fun o _ => onExit o) (readCallConvArgs cc rb)) := by
  refine Entails.trans (sepForall_elim _ ab) (Entails.trans (pure_sepConj_intro_left hab (Entails.refl _))
    (Entails.trans (sepImp_mp_symm _ _) ?_))
  rw [midAllocaRes_arm64_eq, hArgs]; refine sepImp_intro (Entails.trans (sepImp_mp _ _) ?_)
  exact wpFnTerm_midArch_to_env arm64V4Arch .erased (machCallWp onExit ctx ext stackOf flavor) ext
    (machEnvCtx onExit ctx ext stackOf flavor) { tlsBase := tp } mf.fn ab _ _ (fun o _ => onExit o)
    rfl (fun _ _ _ hSpec => hSpec) (fun _ _ _ hInd => hInd) args

end MidProgLink

/-- Whole-program machine linking hypothesis (`NoTpidr[With]` internal certificates). -/
structure Arm64ProgLinked (onExit : ProcessOutcome → Prop) (ctx : SepProp) [SepPersistent ctx]
    (P : MidProg) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (flavor : AbiFlavor := .sysv) : Prop where
  extSound :
    ∀ (sym : SymId) (ccId : CallConvId) (cc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      P.fns sym = none → ext.calls sym ccId spec → ext.callConvs.lookup ccId = some cc →
      callConvToCallSig? cc (stackOf sym) flavor = some sig →
      ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec)
  fnLower :
    ∀ (sym : SymId) (mf : MidFn) (cc : CallConv Arm64Loc) (envCtx : Arm64EnvCtx),
      P.fns sym = some mf → ext.callConvs.lookup mf.cc = some cc →
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
        envCtx.calls s cId spec → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig spec)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) flavor mf.abPred mf.fn

/-- Whole-program machine linking hypothesis accepting `Arm64AbiLowerSoundTermTpidrWith` certs. -/
structure Arm64ProgLinkedTpidr (onExit : ProcessOutcome → Prop) (ctx : SepProp) [SepPersistent ctx]
    (P : MidProg) (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (flavor : AbiFlavor := .sysv) : Prop where
  extSound :
    ∀ (sym : SymId) (ccId : CallConvId) (cc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      P.fns sym = none → ext.calls sym ccId spec → ext.callConvs.lookup ccId = some cc →
      callConvToCallSig? cc (stackOf sym) flavor = some sig →
      ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec)
  fnLower :
    ∀ (sym : SymId) (mf : MidFn) (cc : CallConv Arm64Loc) (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → P.fns sym = some mf → ext.callConvs.lookup mf.cc = some cc →
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
        envCtx.calls s cId spec → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig spec)) →
      Arm64AbiLowerSoundTermTpidrWith onExit (ext.symAddr sym) ctx' envCtx cc (stackOf sym) flavor mf.abPred mf.fn

section ProgLinkTheorems
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
  {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : SymId → Nat} {flavor : AbiFlavor}

theorem prog_link_sound (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor) :
    CallHandlerLe arm64V4Arch.logic
      (wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o))
      (machCallWp onExit ctx ext stackOf flavor) := by
  refine wpProgCall_ind arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o)
    (machCallWp onExit ctx ext stackOf flavor) fun sym ccId args k => ?_
  change wpProgCallStep arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o)
      (machCallWp onExit ctx ext stackOf flavor) sym ccId args k ⊢ machCallWp onExit ctx ext stackOf flavor sym ccId args k
  unfold wpProgCallStep
  refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWp_bupd sym ccId args k) (machCallWp_elim_uninit sym ccId args k)
  cases hF : P.fns sym with
  | none =>
      exact sepExists_elim fun spec => pure_sepConj_elim_left fun hExt =>
        ext_step_to_machCallWp fun cc sig hL hS => hLinked.extSound sym ccId cc sig spec hF hExt hL hS
  | some mf =>
      refine pure_sepConj_elim_left fun hCcEq => ?_; subst hCcEq
      refine machCallWp_intro _ fun cc sig hLookup _hSig rb cap hsp hcap hArgs => ?_
      obtain ⟨ab, hab, hReach⟩ := hLinked.fnLower sym mf cc (machEnvCtx onExit ctx ext stackOf flavor)
        hF hLookup rfl rfl rfl (fun _ _ _ _ _ hL hS hC => machEnvCtx_fnSpecAt hL hS hC) tp rb cap k k hsp hcap
      refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (midFn_preStep hab hArgs))))
        (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))) hReach
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (Entails.refl _) (Entails.refl _))))

theorem prog_link_sound_tpidr (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor) :
    CallHandlerLe arm64V4Arch.logic
      (wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o))
      (machCallWp onExit (ctx ∗ tpidrOwn .discarded tp) ext stackOf flavor) := by
  let ctxTp : SepProp := ctx ∗ tpidrOwn .discarded tp
  haveI : SepPersistent ctxTp := inferInstance
  have hCtxSub : ctxTp ⊢ ctx := sepConj_elim_left ctx (tpidrOwn .discarded tp)
  refine wpProgCall_ind arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o)
    (machCallWp onExit ctxTp ext stackOf flavor) fun sym ccId args k => ?_
  change wpProgCallStep arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o)
      (machCallWp onExit ctxTp ext stackOf flavor) sym ccId args k ⊢ machCallWp onExit ctxTp ext stackOf flavor sym ccId args k
  unfold wpProgCallStep
  refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWp_bupd sym ccId args k) (machCallWp_elim_uninit sym ccId args k)
  cases hF : P.fns sym with
  | none =>
      exact sepExists_elim fun spec => pure_sepConj_elim_left fun hExt =>
        ext_step_to_machCallWp fun cc sig hL hS => Entails.trans hCtxSub (hLinked.extSound sym ccId cc sig spec hF hExt hL hS)
  | some mf =>
      refine pure_sepConj_elim_left fun hCcEq => ?_; subst hCcEq
      refine machCallWp_intro _ fun cc sig hLookup _hSig rb cap hsp hcap hArgs => ?_
      obtain ⟨ab, hab, hReach⟩ := hLinked.fnLower sym mf cc ctxTp (machEnvCtx onExit ctxTp ext stackOf flavor)
        hCtxSub hF hLookup rfl rfl rfl (fun _ _ _ _ _ hL hS hC => machEnvCtx_fnSpecAt hL hS hC) tp rb cap k k hsp hcap
      have hDup : ctxTp ⊢ ctxTp ∗ tpidrOwn .discarded tp := by
        dsimp only [ctxTp]; exact Entails.trans (sepConj_mono_right ctx (Entails.of_eq (pers_dup _))) (by sep_perm)
      refine Reaches.conseq
        (Entails.trans (sepConj_mono hDup (sepConj_mono_right _ (sepConj_mono_right _ (midFn_preStep hab hArgs)))) (by sep_perm))
        (fun pc' => Entails.trans (sepConj_elim_left _ (tpidrOwn .discarded tp))
          (sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')))) hReach
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-! ### 1.1 Entry Bridges (`NoTpidr`, `Tpidr`, `Tpidr_ctx`, `WithTpidr`) -/

variable {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}

theorem abiCallOk_of_wpProgCall_ctx (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) (by sep_perm :
      ((ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ctx ∗ spec.pre (readCallConvArgs cc rb))))) ?_
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (hWp _) (prog_link_sound hLinked sym ccId _ _))))) ?_
  exact reaches_of_machCallWp hLookup hSig hsp hcap

theorem abiCallOk_of_wpProgCall (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, spec.pre args ⊢ wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor :=
  abiCallOk_of_wpProgCall_ctx hLinked hLookup hSig fun args => Entails.trans (sepConj_elim_right ctx _) (hWp args)
abbrev abiCallOk_of_wpProgCall_noTpidr := @abiCallOk_of_wpProgCall
theorem fnSpecAt_of_wpProgCall_ctx (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢ wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_wpProgCall_ctx hLinked hLookup hSig hWp)
theorem fnSpecAt_of_wpProgCall (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ args, spec.pre args ⊢ wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_wpProgCall hLinked hLookup hSig hWp)
abbrev fnSpecAt_of_wpProgCall_noTpidr := @fnSpecAt_of_wpProgCall
theorem abiCallOk_of_wpProgCall_tpidr_ctx [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  refine reaches_elim_tpidr_discarded fun tp => ?_
  have hReach : Reaches onExit (ext.symAddr sym)
      ((ctx ∗ tpidrOwn .discarded tp) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ctx ∗ spec.pre (readCallConvArgs cc rb)))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb')) :=
    Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (Entails.trans (hWp tp _) (prog_link_sound_tpidr hLinked sym ccId _ _)))))
      (reaches_of_machCallWp hLookup hSig hsp hcap)
  refine Reaches.mono_pre (Entails.trans (sepConj_mono (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx)))
    (Entails.of_eq (pers_dup (tpidrOwn .discarded tp)))) (by sep_perm)) (Reaches.frame (R := tpidrOwn .discarded tp) hReach)
theorem abiCallOk_of_wpProgCall_tpidr [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), spec.pre args ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor :=
  abiCallOk_of_wpProgCall_tpidr_ctx hLinked hLookup hSig fun tp args => Entails.trans (sepConj_elim_right ctx _) (hWp tp args)
theorem fnSpecAt_of_wpProgCall_tpidr_ctx [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_wpProgCall_tpidr_ctx hLinked hLookup hSig hWp)
theorem fnSpecAt_of_wpProgCall_tpidr [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), spec.pre args ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_wpProgCall_tpidr hLinked hLookup hSig hWp)
theorem abiCallOk_of_wpProgCall_withTpidr (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hPreTp : ∀ args, spec.pre args ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ spec.pre args)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  have hPull : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb)) ⊢
        ∃ₛ tp : BitVec 64, (ctx ∗ tpidrOwn .discarded tp) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (ctx ∗ spec.pre (readCallConvArgs cc rb)) := by
    refine Entails.trans (sepConj_mono (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right _ (sepConj_mono_right _ (hPreTp _)))) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_sepExists_pull _ _))) ?_
    exact Entails.trans (sepConj_mono_right _ (sepConj_sepExists_pull _ _))
      (Entails.trans (sepConj_sepExists_pull _ _) (sepExists_mono fun _ => by sep_perm))
  refine Reaches.mono_pre hPull (Reaches.exists_left fun tp => ?_)
  exact Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (Entails.trans (hWp tp _) (prog_link_sound_tpidr hLinked sym ccId _ _)))))
    (reaches_of_machCallWp hLookup hSig hsp hcap)
theorem fnSpecAt_of_wpProgCall_withTpidr (hLinked : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hPreTp : ∀ args, spec.pre args ⊢ ∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ spec.pre args)
    (hWp : ∀ (tp : BitVec 64) (args : List Val), (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_wpProgCall_withTpidr hLinked hLookup hSig hPreTp hWp)
end ProgLinkTheorems

/-! ## 2. Uniform `AbiCallOk` Escape-Hatch Seam -/

@[expose] def V4CallSpec.ofCallSpecExact (ccId : CallConvId) (nArgs nRets : Nat) (spec : CallSpec) : V4CallSpec SepProp :=
  mkV4GprSpec ccId nArgs nRets (fun xs => spec.pre (xs.map AbiVal.gpr)) (fun xs rs => spec.post (xs.map AbiVal.gpr) (rs.map AbiVal.gpr))

instance sepNoTpidr_ofCallSpecExact_pre (ccId : CallConvId) (nArgs nRets : Nat) (spec : CallSpec)
    [∀ xs, SepNoTpidr (spec.pre xs)] (args : List Val) : SepNoTpidr ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).pre args) :=
  sepNoTpidr_mkV4GprSpec_pre ccId nArgs nRets _ _ args
instance sepNoTpidr_ofCallSpecExact_post (ccId : CallConvId) (nArgs nRets : Nat) (spec : CallSpec)
    [∀ xs rs, SepNoTpidr (spec.post xs rs)] (args rets : List Val) : SepNoTpidr ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args rets) :=
  sepNoTpidr_mkV4GprSpec_post ccId nArgs nRets _ _ args rets

@[expose] def v4SpecExact (ccId : CallConvId) (expectedArgs : List Val)
    (preRes : SepProp) (postRes : List Val → SepProp) : V4CallSpec SepProp where
  cc := ccId; pre cArgs := ⌜cArgs = expectedArgs⌝ ∗ preRes; post _ cRets := postRes cRets

theorem matchGprList_0_elim {rets : List Val} {k : List (BitVec 64) → SepProp} :
    matchGprList 0 rets k ⊢ (⌜rets = []⌝ ∗ k []) := by
  cases rets with | nil => exact pure_sepConj_intro_left rfl (Entails.refl _) | cons _ _ => exact pure_elim False.elim

theorem matchGprList_1_elim {rets : List Val} {k : List (BitVec 64) → SepProp} :
    matchGprList 1 rets k ⊢ (∃ₛ r0 : BitVec 64, ⌜rets = [.int .w64 r0]⌝ ∗ k [r0]) := by
  cases rets with
  | nil => exact pure_elim False.elim
  | cons v rest => cases v with
    | int w x => cases w <;> try exact pure_elim False.elim
                 cases rest with
                 | nil => exact Entails.trans (pure_sepConj_intro_left rfl (Entails.refl _))
                            (sepExists_intro (fun r0 => ⌜[Val.int .w64 x] = [.int .w64 r0]⌝ ∗ k [r0]) x)
                 | cons _ _ => exact pure_elim False.elim
    | v128 _ | bool _ => exact pure_elim False.elim

theorem matchGprList_2_elim {rets : List Val} {k : List (BitVec 64) → SepProp} :
    matchGprList 2 rets k ⊢ (∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64, ⌜rets = [.int .w64 r0, .int .w64 r1]⌝ ∗ k [r0, r1]) := by
  cases rets with
  | nil => exact pure_elim False.elim
  | cons v0 rest => cases v0 with
    | int w0 x0 => cases w0 <;> try exact pure_elim False.elim
                   cases rest with
                   | nil => exact pure_elim False.elim
                   | cons v1 rest' => cases v1 with
                     | int w1 x1 => cases w1 <;> try exact pure_elim False.elim
                                    cases rest' with
                                    | nil => refine Entails.trans ?_ (sepExists_intro _ x0)
                                             refine Entails.trans ?_ (sepExists_intro _ x1)
                                             exact pure_sepConj_intro_left rfl (Entails.refl _)
                                    | cons _ _ => exact pure_elim False.elim
                     | v128 _ | bool _ => exact pure_elim False.elim
    | v128 _ | bool _ => exact pure_elim False.elim

private theorem matchGprList_map_int64 (xs : List (BitVec 64)) (k : List (BitVec 64) → SepProp) :
    matchGprList xs.length (xs.map (Val.int .w64)) k = k xs := by
  induction xs generalizing k with | nil => rfl | cons x rest ih => exact ih (fun vs => k (x :: vs))

@[expose] def aapcs64GprVals : Nat → MachineRegs → List (BitVec 64)
  | 0, _ => [] | 1, rb => [rb.x0] | 2, rb => [rb.x0, rb.x1] | 3, rb => [rb.x0, rb.x1, rb.x2]
  | 4, rb => [rb.x0, rb.x1, rb.x2, rb.x3] | 5, rb => [rb.x0, rb.x1, rb.x2, rb.x3, rb.x4]
  | 6, rb => [rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5] | 7, rb => [rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5, rb.x6]
  | _, rb => [rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5, rb.x6, rb.x7]

private theorem matchGprList_aapcs64GprVals (n : Nat) (hn : n ≤ 8) (rb : MachineRegs) (k : List (BitVec 64) → SepProp) :
    matchGprList n ((aapcs64GprLocs n).map (Arm64Loc.readMachineRegs rb)) k = k (aapcs64GprVals n rb) := by
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

private theorem readRegLoc_gprs_eq (n : Nat) (hn : n ≤ 8) (rb : MachineRegs) :
    (RegLoc.gprs n).map (fun r => r.read rb) = (aapcs64GprVals n rb).map AbiVal.gpr := by
  match n, hn with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

private theorem aapcs64_match_args (nArgs nRets : Nat) (hA : nArgs ≤ 8) (rb : MachineRegs) (k : List (BitVec 64) → SepProp) :
    matchGprList nArgs (readCallConvArgs (aapcs64CallConv nArgs nRets 0 0 false) rb) k = k (aapcs64GprVals nArgs rb) := by
  dsimp only [readCallConvArgs, aapcs64CallConv, mkArm64CallConv, aapcs64VecLocs, List.take_zero]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]; exact matchGprList_aapcs64GprVals nArgs hA rb k

private theorem aapcs64_match_rets (nArgs nRets : Nat) (hR : nRets ≤ 8) (rb : MachineRegs) (k : List (BitVec 64) → SepProp) :
    matchGprList nRets (readCallConvRets (aapcs64CallConv nArgs nRets 0 0 false) rb) k = k (aapcs64GprVals nRets rb) := by
  dsimp only [readCallConvRets, aapcs64CallConv, mkArm64CallConv, aapcs64VecLocs, List.take_zero]
  simp only [List.append_nil]; exact matchGprList_aapcs64GprVals nRets hR rb k

theorem abiCallOk_of_wpProgCall_gpr {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {nArgs nRets : Nat} {abiSpec : AbiSpec}
    (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : stackOf sym ≤ abiSpec.stackNeed)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb') ⊢ abiSpec.post rb rb')
    (hWp : ∀ xs : List (BitVec 64), xs.length = nArgs → (ctx ∗ preFn xs) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId
        (xs.map (Val.int .w64)) (fun rets => matchGprList nRets rets (postFn xs)))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit (ext.symAddr sym) ctx abiSpec flavor := by
  let v4Spec := mkV4GprSpec ccId nArgs nRets preFn postFn
  have hCore := abiCallOk_of_wpProgCall_ctx (spec := v4Spec) hLinked hLookup
    (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) flavor hA hR) fun args => by
    have hUnpack : ∀ (n : Nat) (vs : List Val) (acc : List (BitVec 64)),
        (∀ xs : List (BitVec 64), xs.length = acc.length + n → (ctx ∗ preFn xs) ⊢
          wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId
            (xs.map (Val.int .w64)) (fun rets => matchGprList nRets rets (postFn xs))) →
        (ctx ∗ matchGprList n vs (fun rest => preFn (acc ++ rest))) ⊢
          wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId
            (acc.map (Val.int .w64) ++ vs) (fun rets => matchGprList n vs (fun rest => matchGprList nRets rets (postFn (acc ++ rest)))) := by
      intro n; induction n with
      | zero => intro vs acc hBody; cases vs with
        | nil => simp only [matchGprList, List.append_nil]; exact hBody acc (by omega)
        | cons _ _ => dsimp only [matchGprList]; rw [sepConj_comm]; exact pure_sepConj_elim_left False.elim
      | succ n ih => intro vs acc hBody; cases vs with
        | nil => dsimp only [matchGprList]; rw [sepConj_comm]; exact pure_sepConj_elim_left False.elim
        | cons v tl => cases v with
          | int w x =>
              cases w <;> try (dsimp only [matchGprList]; rw [sepConj_comm]; exact pure_sepConj_elim_left False.elim)
              dsimp only [matchGprList]
              rw [show acc.map (Val.int .w64) ++ (.int .w64 x :: tl) = (acc ++ [x]).map (Val.int .w64) ++ tl by simp]
              have h1 : (fun rest => preFn (acc ++ x :: rest)) = (fun rest => preFn ((acc ++ [x]) ++ rest)) := by funext _; simp
              have h2 : (fun rets => matchGprList n tl (fun rest => matchGprList nRets rets (postFn (acc ++ x :: rest)))) =
                  (fun rets => matchGprList n tl (fun rest => matchGprList nRets rets (postFn ((acc ++ [x]) ++ rest)))) := by
                funext _; congr 1; funext _; simp
              rw [h1, h2]; exact ih tl (acc ++ [x]) (fun xs hLen => hBody xs (by simp at hLen ⊢; omega))
          | v128 _ | bool _ => dsimp only [matchGprList]; rw [sepConj_comm]; exact pure_sepConj_elim_left False.elim
    simpa [v4Spec, mkV4GprSpec] using hUnpack nArgs args [] (fun xs hLen => hWp xs (by simpa using hLen))
  rw [AbiCallOk.def_iff] at hCore ⊢; intro rb cap hsp hcap
  refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
      dsimp only [V4CallSpec.toAbiSpec, v4Spec, mkV4GprSpec]; rw [aapcs64_match_args nArgs nRets hA rb]; exact hPre rb))))
    (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => by
      refine Entails.trans ?_ (sepExists_intro _ rb')
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      dsimp only [V4CallSpec.toAbiSpec, v4Spec, mkV4GprSpec]
      rw [aapcs64_match_args nArgs nRets hA rb, aapcs64_match_rets nArgs nRets hR rb']; exact hPost rb rb'))
    (hCore rb cap hsp (Nat.le_trans hStack hcap))

theorem fnSpecAt_of_wpProgCall_gpr {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : SymId → Nat} {flavor : AbiFlavor}
    {sym : SymId} {ccId : CallConvId} {nArgs nRets : Nat}
    (hLinked : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hWp : ∀ xs : List (BitVec 64), xs.length = nArgs → (ctx ∗ preFn xs) ⊢
      wpProgCall arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) sym ccId
        (xs.map (Val.int .w64)) (fun rets => matchGprList nRets rets (postFn xs)))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym)
      (V4CallSpec.toCallSpec (CallSig.c nArgs nRets (stackOf sym) flavor) (mkV4GprSpec ccId nArgs nRets preFn postFn)) :=
  fnSpecAt_of_toAbiSpec (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) flavor hA hR)
    (abiCallOk_of_wpProgCall_gpr (abiSpec := V4CallSpec.toAbiSpec
      (aapcs64CallConv nArgs nRets 0 0 false) (stackOf sym) (mkV4GprSpec ccId nArgs nRets preFn postFn))
      hLinked hLookup (Nat.le_refl _) preFn postFn
      (fun rb => by dsimp only [V4CallSpec.toAbiSpec, mkV4GprSpec]; rw [aapcs64_match_args nArgs nRets hA rb]; exact Entails.refl _)
      (fun rb rb' => by dsimp only [V4CallSpec.toAbiSpec, mkV4GprSpec]; rw [aapcs64_match_args nArgs nRets hA rb, aapcs64_match_rets nArgs nRets hR rb']; exact Entails.refl _)
      hWp hA hR)

theorem abiCallOk_bupd_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor} (hok : AbiCallOk onExit entry ctx spec flavor) :
    AbiCallOk onExit entry ctx { spec with pre := fun rb => |==> spec.pre rb } flavor := by
  rw [AbiCallOk.def_iff] at hok ⊢; intro rb cap hsp hle
  refine Reaches.bupd_left (Q := ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) ?_ (hok rb cap hsp hle)
  exact Entails.trans (sepConj_mono_right ctx (Entails.trans (sepConj_mono_right (regsOwn rb)
    (AtomSep.bupd_frame_l (StackBelow rb.sp cap) (spec.pre rb))) (AtomSep.bupd_frame_l _ _))) (AtomSep.bupd_frame_l _ _)

section UniformSeam
variable {onExit : ProcessOutcome → Prop} {entry addr : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}

theorem fnSpecAt_ofCallSpecExact {ccId : CallConvId} {nArgs nRets sn stackNeed : Nat} {spec : CallSpec}
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor) (hStack : sn ≤ stackNeed)
    (hFn : ctx ⊢ FnSpecAt onExit addr spec) (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit addr
      (V4CallSpec.toCallSpec (CallSig.c nArgs nRets stackNeed flavor) (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec)) := by
  have hAbi : AbiCallOk onExit addr ctx spec.toAbiSpec flavor := by have h0 := abiCallOk_of_fnSpecAt hFn; rw [hSigEq] at h0; exact h0
  refine fnSpecAt_of_abiCallOk_v4 (cc := aapcs64CallConv nArgs nRets 0 0 false)
    (callConvToCallSig?_aapcs64C nArgs nRets stackNeed flavor hA hR)
    (by dsimp only [CallSpec.toAbiSpec]; rw [hSigEq]; exact hStack)
    (fun rb => by
      dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, CallSpec.toAbiSpec, CallSig.readArgs]
      rw [hSigEq, aapcs64_match_args nArgs nRets hA rb]; dsimp only [CallSig.c]; rw [readRegLoc_gprs_eq nArgs hA rb]; exact Entails.refl _)
    (fun rb rb' => by
      dsimp only [V4CallSpec.ofCallSpecExact, mkV4GprSpec, CallSpec.toAbiSpec, CallSig.readArgs, CallSig.readRets]
      rw [hSigEq, aapcs64_match_args nArgs nRets hA rb, aapcs64_match_rets nArgs nRets hR rb']
      dsimp only [CallSig.c]; rw [readRegLoc_gprs_eq nArgs hA rb, readRegLoc_gprs_eq nRets hR rb']; exact Entails.refl _) hAbi

theorem fnSpecAt_of_abiCallOk_seam {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, v4Spec.pre (readCallConvArgs cc rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      abiSpec.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig v4Spec) :=
  fnSpecAt_of_toAbiSpec hSig (by
    rw [AbiCallOk.def_iff] at hOk ⊢; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
    exact Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre rb))))
      (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' =>
        pure_sepConj_elim_left fun hcs => pure_sepConj_intro_left hcs (sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rb' hcs)))))
      (hOk rb cap hsp (Nat.le_trans hStack hcap)))

theorem abiCallOk_seam_fnSpecAt {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, v4Spec.pre (readCallConvArgs cc rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig v4Spec) :=
  fnSpecAt_of_abiCallOk_seam hSig hStack hPre (fun rb rb' _ => hPost rb rb') hOk

theorem fnSpecAt_v4CallSpecRet1_seam {ccId : CallConvId} {nArgs stackNeed : Nat} {abiSpec : AbiSpec}
    {pre : List (BitVec 64) → SepProp} {post : List (BitVec 64) → BitVec 64 → SepProp}
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, pre (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ post (aapcs64GprVals nArgs rb) rb'.x0)
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor) (hA : nArgs ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c nArgs 1 stackNeed flavor)
        (mkV4GprSpec ccId nArgs 1 pre (fun xs rs => match rs with | [r0] => post xs r0 | _ => ⌜False⌝))) :=
  fnSpecAt_of_abiCallOk_seam (cc := aapcs64CallConv nArgs 1 0 0 false)
    (callConvToCallSig?_aapcs64C nArgs 1 stackNeed flavor hA (by omega)) hStack
    (fun rb => by dsimp only [mkV4GprSpec]; rw [aapcs64_match_args nArgs 1 hA rb]; exact hPre rb)
    (fun rb rb' _ => by dsimp only [mkV4GprSpec]; rw [aapcs64_match_args nArgs 1 hA rb, aapcs64_match_rets nArgs 1 (by omega) rb']; exact hPost rb rb') hOk

theorem fnSpecAt_v4SpecExact_of_abiCallOk {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {ccId : CallConvId} {abi : AbiSpec} {expectedArgs : List Val} {preRes : SepProp} {postRes : List Val → SepProp}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) (hStack : abi.stackNeed ≤ stackNeed) (hOk : AbiCallOk onExit entry ctx abi flavor)
    (hPre : ∀ rb : MachineRegs, readCallConvArgs cc rb = expectedArgs → preRes ⊢ abi.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abi.post rb rb' ⊢ postRes (readCallConvRets cc rb')) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig (v4SpecExact ccId expectedArgs preRes postRes)) :=
  abiCallOk_seam_fnSpecAt hSig hStack (fun rb => pure_sepConj_elim_left fun hEq => hPre rb hEq) hPost hOk
theorem fnSpecAt_v4SpecExact_of_abiCallOk_bupd {cc : CallConv Arm64Loc} {stackNeed : Nat} {sig : CallSig}
    {ccId : CallConvId} {abi : AbiSpec} {expectedArgs : List Val} {preRes : SepProp} {postRes : List Val → SepProp}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig) (hStack : abi.stackNeed ≤ stackNeed) (hOk : AbiCallOk onExit entry ctx abi flavor)
    (hPre : ∀ rb : MachineRegs, readCallConvArgs cc rb = expectedArgs → preRes ⊢ abi.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abi.post rb rb' ⊢ postRes (readCallConvRets cc rb')) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec sig { v4SpecExact ccId expectedArgs preRes postRes with pre := fun cArgs => ⌜cArgs = expectedArgs⌝ ∗ (|==> preRes) }) :=
  abiCallOk_seam_fnSpecAt (abiSpec := { abi with pre := fun rb => |==> abi.pre rb }) hSig hStack
    (fun rb => pure_sepConj_elim_left fun hEq => AtomSep.bupd_mono (hPre rb hEq)) hPost (abiCallOk_bupd_pre hOk)
end UniformSeam

section ExtCalls
variable {onExit : ProcessOutcome → Prop} {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
  {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
  {env : List Val} {k : List Val → SepProp} {nArgs : Nat}
  {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
  {xs : List (BitVec 64)} {Pre F : SepProp}

/-- Concrete-`AtomSep` external `Op.call` stepper (zero `IpmLogic.Entails`/`sepConj` leakage). -/
theorem arm64WpProgOps_call_ext {spec : V4CallSpec SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc spec)
    (hPre : Pre ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hCont : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest (rets.reverse ++ env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  wpProgOps_call_ext (A := arm64V4Arch) (lm := .erased) hNone hExt hPre hCont

/-- Concrete-`AtomSep` `bupd`-precondition external `Op.call` stepper. -/
theorem arm64WpProgOps_call_ext_bupd {spec : V4CallSpec SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc spec)
    (hPre : Pre ⊢ |==> (spec.pre (envGetList env argVars) ∗ F))
    (hCont : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest (rets.reverse ++ env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k :=
  wpProgOps_call_ext_bupd (A := arm64V4Arch) (lm := .erased) hNone hExt hPre hCont

/-- Concrete-`AtomSep` external `Term.tailCall` stepper. -/
theorem arm64WpProgTerm_tailCall_ext {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {spec : V4CallSpec SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc spec)
    (hPre : Pre ⊢ spec.pre (envGetList env argVars) ∗ F)
    (hCont : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ F) ⊢ tailPost rets) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env :=
  wpProgTerm_tailCall_ext (A := arm64V4Arch) (lm := .erased) hNone hExt hPre hCont

/-- Concrete-`AtomSep` `bupd`-precondition external `Term.tailCall` stepper. -/
theorem arm64WpProgTerm_tailCall_ext_bupd {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {spec : V4CallSpec SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc spec)
    (hPre : Pre ⊢ |==> (spec.pre (envGetList env argVars) ∗ F))
    (hCont : ∀ rets : List Val, (spec.post (envGetList env argVars) rets ∗ F) ⊢ tailPost rets) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env :=
  wpProgTerm_tailCall_ext_bupd (A := arm64V4Arch) (lm := .erased) hNone hExt hPre hCont

theorem wpProgOps_call_ext_gpr1 (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 1 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ (preFn xs ∗ F))
    (hCont : ∀ r0 : BitVec 64, (postFn xs [r0] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 1 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_1_elim) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_; rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0

/-- Concrete-`AtomSep` `bupd`-precondition 1-GPR-return external call stepper. -/
theorem wpProgOps_call_ext_gpr1_bupd (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 1 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : ∀ r0 : BitVec 64, (postFn xs [r0] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 1 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_1_elim) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_; rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0

theorem wpProgOps_call_ext_gpr0 (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ (preFn xs ∗ F))
    (hCont : (postFn xs [] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 0 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_0_elim) ?_; rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont

/-- Concrete-`AtomSep` `bupd`-precondition void (0-GPR-return) external call stepper. -/
theorem wpProgOps_call_ext_gpr0_bupd (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : (postFn xs [] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 0 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_0_elim) ?_; rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont

theorem wpProgTerm_tailCall_ext_gpr1 {blkId : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 1 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ (preFn xs ∗ F))
    (hCont : ∀ r0 : BitVec 64, (postFn xs [r0] ∗ F) ⊢ tailPost [.int .w64 r0]) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env := by
  refine wpProgTerm_tailCall_ext (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 1 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_1_elim) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_; rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0

/-- Concrete-`AtomSep` `bupd`-precondition 1-GPR-return external tail-call stepper. -/
theorem wpProgTerm_tailCall_ext_gpr1_bupd {blkId : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 1 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : ∀ r0 : BitVec 64, (postFn xs [r0] ∗ F) ⊢ tailPost [.int .w64 r0]) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env := by
  refine wpProgTerm_tailCall_ext_bupd (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 1 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_1_elim) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_; rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0

/-- Concrete-`AtomSep` 2-GPR-return (`x0, x1`) external call stepper. -/
theorem wpProgOps_call_ext_gpr2 (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 2 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ (preFn xs ∗ F))
    (hCont : ∀ r0 r1 : BitVec 64, (postFn xs [r0, r1] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r1 :: .int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 2 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_2_elim) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r1 => ?_
    rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0 r1

/-- Concrete-`AtomSep` `bupd`-precondition 2-GPR-return (`x0, x1`) external call stepper. -/
theorem wpProgOps_call_ext_gpr2_bupd (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 2 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : ∀ r0 r1 : BitVec 64, (postFn xs [r0, r1] ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest (.int .w64 r1 :: .int .w64 r0 :: env) k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext_bupd (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 2 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_2_elim) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r1 => ?_
    rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0 r1

/-- Concrete-`AtomSep` 0-GPR-return external tail-call stepper. -/
theorem wpProgTerm_tailCall_ext_gpr0 {blkId : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ (preFn xs ∗ F))
    (hCont : (postFn xs [] ∗ F) ⊢ tailPost []) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env := by
  refine wpProgTerm_tailCall_ext (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 0 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_0_elim) ?_
    rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont

/-- Concrete-`AtomSep` `bupd`-precondition 0-GPR-return external tail-call stepper. -/
theorem wpProgTerm_tailCall_ext_gpr0_bupd {blkId : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 0 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : (postFn xs [] ∗ F) ⊢ tailPost []) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env := by
  refine wpProgTerm_tailCall_ext_bupd (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 0 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_0_elim) ?_
    rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont

/-- Concrete-`AtomSep` 2-GPR-return (`x0, x1`) external tail-call stepper. -/
theorem wpProgTerm_tailCall_ext_gpr2 {blkId : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 2 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ (preFn xs ∗ F))
    (hCont : ∀ r0 r1 : BitVec 64, (postFn xs [r0, r1] ∗ F) ⊢ tailPost [.int .w64 r0, .int .w64 r1]) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env := by
  refine wpProgTerm_tailCall_ext (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 2 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_2_elim) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r1 => ?_
    rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0 r1

/-- Concrete-`AtomSep` `bupd`-precondition 2-GPR-return (`x0, x1`) external tail-call stepper. -/
theorem wpProgTerm_tailCall_ext_gpr2_bupd {blkId : BlockId} {jump : BlockId → List Val → SepProp} {post tailPost : List Val → SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4GprSpec cc nArgs 2 preFn postFn))
    (hArgs : envGetList env argVars = xs.map (Val.int .w64)) (hLen : xs.length = nArgs) (hPre : Pre ⊢ |==> (preFn xs ∗ F))
    (hCont : ∀ r0 r1 : BitVec 64, (postFn xs [r0, r1] ∗ F) ⊢ tailPost [.int .w64 r0, .int .w64 r1]) :
    Pre ⊢ wpTerm (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext blkId jump post tailPost (.tailCall sym cc argVars) env := by
  refine wpProgTerm_tailCall_ext_bupd (A := arm64V4Arch) (lm := .erased) (F := F) (spec := mkV4GprSpec cc nArgs 2 preFn postFn) hNone hExt ?_ ?_
  · dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]; exact hPre
  · intro rets; dsimp only [mkV4GprSpec]; rw [hArgs, ← hLen, matchGprList_map_int64]
    refine Entails.trans (sepConj_mono_left F matchGprList_2_elim) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r0 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun r1 => ?_
    rw [sepConj_assoc]; exact pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont r0 r1
end ExtCalls

/-! ## 3. Thin Tier-1 (`Mem2Reg` + `BufReaches` + `liftedCall`) Wrappers -/

@[expose] def AllocaBounds (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) : Prop :=
  ∀ (i : Nat) (d : AllocaSlot), allocas[i]? = some d → (ab i).toNat + d.size ≤ 2 ^ 64
private theorem allocaResAux_extract_bounds : ∀ (idx : Nat) (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64),
    allocaResAux idx allocas ab ⊢ (⌜∀ (i : Nat) (d : AllocaSlot), allocas[i]? = some d → (ab (idx + i)).toNat + d.size ≤ 2 ^ 64⌝ ∗ allocaResAux idx allocas ab)
  | _, [], _ => pure_sepConj_intro_left (fun _ _ h => by simp at h) (Entails.refl _)
  | idx, d :: rest, ab => by
      simp only [allocaResAux]; refine pure_sepConj_elim_left fun h0 => ?_
      refine Entails.trans (sepConj_mono_right _ (allocaResAux_extract_bounds (idx + 1) rest ab)) ?_
      rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun hRest => ?_
      refine pure_sepConj_intro_left (fun i d' hi => ?_) (pure_sepConj_intro_left h0 (Entails.refl _))
      cases i with | zero => simp at hi; subst hi; simpa using h0 | succ i' => simp at hi; simpa [Nat.add_assoc, Nat.add_comm 1 i'] using hRest i' d' hi
theorem allocaRes_extract_bounds (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) :
    allocaRes allocas ab ⊢ (⌜AllocaBounds allocas ab⌝ ∗ allocaRes allocas ab) := by simpa [AllocaBounds, allocaRes] using allocaResAux_extract_bounds 0 allocas ab
private theorem with_allocaBounds {allocas : List AllocaSlot} {ab : AllocaId → BitVec 64} {P Q : SepProp}
    (h : AllocaBounds allocas ab → (P ∗ boundedAllocas arm64V4Arch.logic allocas ab) ⊢ Q) : (P ∗ boundedAllocas arm64V4Arch.logic allocas ab) ⊢ Q := by
  rw [boundedAllocas_eq_allocaRes]; refine Entails.trans (sepConj_mono_right P (allocaRes_extract_bounds allocas ab)) ?_
  rw [sepConj_left_comm]; refine pure_sepConj_elim_left fun hB => ?_; rw [← boundedAllocas_eq_allocaRes]; exact h hB
@[expose] def arm64WpFuncM (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (onExit : ProcessOutcome → Prop)
    {α : Type} (post : α → SepProp) (tailPost : List Val → SepProp) (m : FuncM α) : SepProp :=
  wpFuncM arm64V4Arch envCtx cfg (fun o _ => onExit o) post tailPost m
@[expose] def arm64WpPromotedBlock (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → Prop) (fn : V4Fn) (plan : Mem2RegPlan) (post tailPost : List Val → SepProp)
    (blkId : BlockId) (args : List Val) (regs : RegEnv) : SepProp :=
  wpPromotedBlock arm64V4Arch envCtx cfg ab (fun o _ => onExit o) fn plan post tailPost blkId args regs

section Tier1Rules
variable {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
  {α : Type} {fn : V4Fn} {plan : Mem2RegPlan} {Q : α → SepProp} {Qtail post tailPost : List Val → SepProp}
@[simp] theorem arm64WpFuncM_ret {a : α} : arm64WpFuncM envCtx cfg onExit Q Qtail (.ret a) = Q a := rfl
theorem arm64WpPromotedBlock_step (hValid : checkMem2Reg fn plan = true) {blkId : BlockId} {args : List Val} {regs : RegEnv} :
    arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit fn plan post tailPost nb nvs nrs
        | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic fn.allocas plan ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic fn.allocas plan ab ∗ tailPost vals))
      (evalPromotedBlockStep (promoteFn fn plan) envCtx.symAddr ab cfg.tlsBase blkId args regs) ⊢
    arm64WpPromotedBlock envCtx cfg ab onExit fn plan post tailPost blkId args regs :=
  wpPromotedBlock_step arm64V4Arch envCtx cfg ab (fun o _ => onExit o) (arm64WpSyscall_frame_l .erased cfg _) fn plan hValid post tailPost blkId args regs
theorem arm64WpPromotedBlock_loop_nat (loopBlk : BlockId) (Inv : Nat → List Val → RegEnv → SepProp)
    (hStep : ∀ n args regs, (∀ m < n, ∀ args' regs', Inv m args' regs' ⊢ arm64WpPromotedBlock envCtx cfg ab onExit fn plan post tailPost loopBlk args' regs') →
      Inv n args regs ⊢ arm64WpPromotedBlock envCtx cfg ab onExit fn plan post tailPost loopBlk args regs) :
    ∀ n args regs, Inv n args regs ⊢ arm64WpPromotedBlock envCtx cfg ab onExit fn plan post tailPost loopBlk args regs :=
  wpPromotedBlock_loop_nat arm64V4Arch envCtx cfg ab (fun o _ => onExit o) fn plan post tailPost loopBlk Inv hStep
theorem arm64WpPromotedBlock_of_bufReaches (hValid : checkMem2Reg fn plan = true)
    {Stop : StepOutcome → BufMem → Prop} {F : SepProp} {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (hReach : BufReaches (promoteFn fn plan) envCtx.symAddr ab cfg.tlsBase Stop b vs rs m)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit fn plan post tailPost nb nvs nrs)
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' → (interpBufMem arm64V4Arch.logic m' ∗ F) ⊢ |==> (planKeptRes arm64V4Arch.logic fn.allocas plan ab ∗ post vals)) :
    (interpBufMem arm64V4Arch.logic m ∗ F) ⊢ arm64WpPromotedBlock envCtx cfg ab onExit fn plan post tailPost b vs rs :=
  wpPromotedBlock_of_bufReaches arm64V4Arch envCtx cfg ab (fun o _ => onExit o) (arm64WpSyscall_frame_l .erased cfg _) fn plan hValid post tailPost Stop F hReach hJump hRet
theorem arm64WpFuncM_call {sym : SymId} {cc : CallConvId} {args : List Val} {k : List Val → FuncM α}
    (spec : V4CallSpec SepProp) {P F : SepProp} (hCall : envCtx.calls sym cc spec) (hPre : P ⊢ spec.pre args ∗ F)
    (hCont : ∀ rets, (F ∗ spec.post args rets) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (k rets)) : P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (.call sym cc args k) :=
  Entails.trans hPre (wpFuncM_call_intro arm64V4Arch envCtx cfg (fun o _ => onExit o) spec hCall hCont)
theorem arm64WpFuncM_call_bupd_pre {sym : SymId} {cc : CallConvId} {args : List Val} {k : List Val → FuncM α}
    (spec : V4CallSpec SepProp) {P F : SepProp}
    (hCall : envCtx.calls sym cc { spec with pre := fun vs => |==> spec.pre vs })
    (hPre : P ⊢ (|==> spec.pre args) ∗ F)
    (hCont : ∀ rets, (F ∗ spec.post args rets) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (k rets)) :
    P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (.call sym cc args k) :=
  wpFuncM_call_bupd_pre arm64V4Arch envCtx cfg (fun o _ => onExit o) spec hCall hPre hCont
/-- Concrete-`SepProp` Tier-1 external call rule under `progArch arm64V4Arch` accepting a `|==>`
    precondition (e.g., `ptsTo` → `|==> ptsToUninit` reclamation) without leaking `IpmLogic`. -/
theorem arm64WpFuncM_call_bupd {P_prog : MidProg} {sym : SymId} {cc : CallConvId} {args : List Val}
    {k : List Val → FuncM α} {spec : V4CallSpec SepProp} {Pre F : SepProp}
    (hNotIn : P_prog.fns sym = none) (hExt : envCtx.calls sym cc spec)
    (hPre : Pre ⊢ |==> (spec.pre args ∗ F))
    (hCont : ∀ rets, (spec.post args rets ∗ F) ⊢
      wpFuncM (progArch arm64V4Arch .erased P_prog envCtx cfg (fun o _ => onExit o))
        envCtx cfg (fun o _ => onExit o) Q Qtail (k rets)) :
    Pre ⊢ wpFuncM (progArch arm64V4Arch .erased P_prog envCtx cfg (fun o _ => onExit o))
      envCtx cfg (fun o _ => onExit o) Q Qtail (.call sym cc args k) :=
  wpFuncM_call_bupd (A := arm64V4Arch) (P := P_prog) (ext := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hNotIn hExt hPre hCont
theorem arm64WpFuncM_tailCall {sym : SymId} {cc : CallConvId} {args : List Val}
    (spec : V4CallSpec SepProp) {P F : SepProp} (hCall : envCtx.calls sym cc spec) (hPre : P ⊢ spec.pre args ∗ F)
    (hCont : ∀ rets, (F ∗ spec.post args rets) ⊢ Qtail rets) : P ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (.tailCall sym cc args) :=
  Entails.trans hPre (wpFuncM_tailCall_intro arm64V4Arch envCtx cfg (fun o _ => onExit o) spec hCall hCont)
abbrev arm64WpFuncM_call_seam := @arm64WpFuncM_call
abbrev arm64WpFuncM_tailCall_seam := @arm64WpFuncM_tailCall
theorem arm64WpFuncM_liftedCall_1 {sym : SymId} {cc : CallConvId} {args : List Val}
    {a : BitVec 64} {w : MemW} {ov : Option Val} {k : List Val → List (Option Val) → FuncM α}
    (spec : V4CallSpec SepProp) {Pre P F : SepProp} (hCall : envCtx.calls sym cc spec) (hSplit : Pre ⊢ P ∗ F)
    (hPre : (P ∗ outCellRes arm64V4Arch.logic (a, w, ov)) ⊢ spec.pre args)
    (hPost : ∀ rets, (F ∗ spec.post args rets) ⊢
      ∃ₛ nv : Option Val, ⌜match nv with | none => True | some v => v.ty = w.toTy⌝ ∗
        outCellRes arm64V4Arch.logic (a, w, nv) ∗ arm64WpFuncM envCtx cfg onExit Q Qtail (k rets [nv])) :
    Pre ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (.liftedCall sym cc args [(a, w, ov)] k) :=
  Entails.trans hSplit (wpFuncM_liftedCall_1_intro arm64V4Arch envCtx cfg (fun o _ => onExit o) spec hCall hPre hPost)
theorem arm64WpFuncM_liftedCall_1_some {sym : SymId} {cc : CallConvId} {args : List Val}
    {a : BitVec 64} {w : MemW} {ov : Option Val} {k : List Val → List (Option Val) → FuncM α}
    (spec : V4CallSpec SepProp) {Pre P F : SepProp} (hCall : envCtx.calls sym cc spec) (hSplit : Pre ⊢ P ∗ F)
    (hPre : (P ∗ outCellRes arm64V4Arch.logic (a, w, ov)) ⊢ spec.pre args)
    (hPost : ∀ rets, (F ∗ spec.post args rets) ⊢
      ∃ₛ v : Val, ⌜v.ty = w.toTy⌝ ∗ ptsTo a .full (Val.encodeLE w v) ∗ arm64WpFuncM envCtx cfg onExit Q Qtail (k rets [some v])) :
    Pre ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (.liftedCall sym cc args [(a, w, ov)] k) :=
  arm64WpFuncM_liftedCall_1 spec hCall hSplit hPre fun rets =>
    Entails.trans (hPost rets) (sepExists_elim fun v => sepExists_intro
      (fun nv => ⌜match nv with | none => True | some v => v.ty = w.toTy⌝ ∗
        outCellRes arm64V4Arch.logic (a, w, nv) ∗ arm64WpFuncM envCtx cfg onExit Q Qtail (k rets [nv])) (some v))

/-- Existential `BufReaches` witness connecting pure buffer execution to a `SepProp` postcondition. -/
abbrev BufWitness (pfn : PromotedFn) (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tp : BitVec 64) (entry : BlockId)
    (args : List Val) (init : RegEnv) (post : List Val → SepProp) : SepProp :=
  ∃ₛ (m₀ m₁ : BufMem) (F : SepProp) (rets : List Val),
    ⌜BufReaches pfn symAddr ab tp (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = m₁) entry args init m₀⌝ ∗
    interpBufMem arm64V4Arch.logic m₀ ∗ F ∗ ((interpBufMem arm64V4Arch.logic m₁ ∗ F) -∗ post rets)

theorem wpFnTerm_of_bufWitness (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    {args : List Val} {pre : SepProp}
    (hWit : pre ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab cfg.tlsBase fn.entry args (initRegs plan) post) :
    (pre ∗ allocaRes fn.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ tailPost rets)) (fun o _ => onExit o) args := by
  rw [← boundedAllocas_eq_allocaRes fn.allocas ab]
  refine Entails.trans (sepConj_mono_left _ hWit) ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun m₀ => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun m₁ => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun F => ?_
  rw [sepExists_sepConj_left]; refine sepExists_elim fun rets => ?_
  rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hReach => ?_
  refine wpFnTerm_of_bufReaches_noKept arm64V4Arch envCtx cfg ab (fun o _ => onExit o)
    (arm64WpSyscall_frame_l .erased cfg _) fn plan hValid hNil args rets m₀ m₁
    (F ∗ ((interpBufMem arm64V4Arch.logic m₁ ∗ F) -∗ post rets)) post tailPost hReach ?_
  change (interpBufMem arm64V4Arch.logic m₁ ∗ (F ∗ ((interpBufMem arm64V4Arch.logic m₁ ∗ F) -∗ post rets))) ⊢ post rets
  exact Entails.trans (by sep_perm : _ ⊢ (((interpBufMem arm64V4Arch.logic m₁ ∗ F) -∗ post rets) ∗ (interpBufMem arm64V4Arch.logic m₁ ∗ F)))
    (sepImp_elim (Entails.refl _))

theorem bufWitness_intro {pfn : PromotedFn} {symAddr : SymId → BitVec 64} {tp : BitVec 64}
    {entry : BlockId} {args rets : List Val} {init : RegEnv} {m₀ m₁ : BufMem} {F P : SepProp}
    (hReach : BufReaches pfn symAddr ab tp (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = m₁) entry args init m₀)
    (hPre : P ⊢ interpBufMem arm64V4Arch.logic m₀ ∗ F) (hPost : (interpBufMem arm64V4Arch.logic m₁ ∗ F) ⊢ post rets) :
    P ⊢ BufWitness pfn symAddr ab tp entry args init post := by
  refine Entails.trans ?_ (sepExists_intro _ m₀); refine Entails.trans ?_ (sepExists_intro _ m₁)
  refine Entails.trans ?_ (sepExists_intro _ F); refine Entails.trans ?_ (sepExists_intro _ rets)
  refine pure_sepConj_intro_left hReach (Entails.trans hPre ?_)
  have hWand : emp ⊢ ((interpBufMem arm64V4Arch.logic m₁ ∗ F) -∗ post rets) := sepImp_intro (by rw [emp_sepConj]; exact hPost)
  rw [show (interpBufMem arm64V4Arch.logic m₀ ∗ F) = (interpBufMem arm64V4Arch.logic m₀ ∗ F ∗ emp) by sep_perm]
  exact sepConj_mono_right _ (sepConj_mono_right _ hWand)

end Tier1Rules

section Tier1Entries
variable {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
  {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
  {sig : CallSig} {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn} {plan : Mem2RegPlan}

theorem abiCallOk_of_funcIR_buf_noTpidr (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    (hProof : ∀ args ab, spec.pre args ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab 0#64 fn.entry args (initRegs plan) (spec.post args)) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => wpFnTerm_of_bufWitness hValid hNil (hProof args ab)

/-- Tier-1 `BufReaches` `NoTpidr` export directly to an arbitrary target `AbiSpec` via consequence. -/
theorem abiCallOk_of_funcIR_buf_noTpidr_conseq {abiSpec : AbiSpec}
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (spec : V4CallSpec SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs, spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hProof : ∀ args ab, spec.pre args ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab 0#64 fn.entry args (initRegs plan) (spec.post args)) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hBase := abiCallOk_of_funcIR_buf_noTpidr hValid hNil hLower spec hProof
  rw [AbiCallOk.def_iff] at hBase ⊢
  intro rb cap hsp hcap
  exact Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPre rb))))
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPost rb rb')))))
    (hBase rb cap hsp (Nat.le_trans hStack hcap))
theorem abiCallOk_of_funcIR_buf_tpidr [SepPersistent ctx] (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hProof : ∀ tp args ab, spec.pre args ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab tp fn.entry args (initRegs plan) (spec.post args)) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundTermTpidr hLower fun tp args ab => wpFnTerm_of_bufWitness hValid hNil (hProof tp args ab)
theorem abiCallOk_of_funcIR_buf_tpidrWith_withTpidr [SepPersistent ctx] (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (tp : BitVec 64) (spec : V4CallSpec SepProp) (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hProof : ∀ args ab, abPred ab → (spec.pre args ∗ tpidrOwn .discarded tp) ⊢
      BufWitness (promoteFn fn plan) envCtx.symAddr ab tp fn.entry args (initRegs plan) (spec.post args)) :
    AbiCallOk onExit entry ctx
      { stackNeed, pre := fun rb => tpidrOwn .discarded tp ∗ spec.pre (readCallConvArgs cc rb),
        post := fun rb rb' => tpidrOwn .discarded tp ∗ spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') } flavor :=
  abiCallOk_of_abiLowerSoundTermTpidrWith_withTpidr tp spec hLower fun args ab hAb => by
    rw [show (spec.pre args ∗ tpidrOwn .discarded tp ∗ allocaRes fn.allocas ab) = ((spec.pre args ∗ tpidrOwn .discarded tp) ∗ allocaRes fn.allocas ab) by sep_perm]
    exact wpFnTerm_of_bufWitness hValid hNil (hProof args ab hAb)
theorem fnSpecAt_of_funcIR_buf_noTpidr [SepPersistent ctx] (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    (hProof : ∀ args ab, spec.pre args ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab 0#64 fn.entry args (initRegs plan) (spec.post args)) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_abiLowerSoundTermNoTpidr hSig hLower fun args ab => wpFnTerm_of_bufWitness hValid hNil (hProof args ab)
theorem fnSpecAt_of_funcIR_buf_tpidr [SepPersistent ctx] (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hProof : ∀ tp args ab, spec.pre args ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab tp fn.entry args (initRegs plan) (spec.post args)) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_abiLowerSoundTermTpidr hSig hLower fun tp args ab => wpFnTerm_of_bufWitness hValid hNil (hProof tp args ab)
theorem abiCallOk_of_funcIR_promoted_noTpidr (hValid : checkMem2Reg fn plan = true)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    (hProof : ∀ args ab, AllocaBounds fn.allocas ab → (spec.pre args ∗ planKeptRes arm64V4Arch.logic fn.allocas plan ab) ⊢
      arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit fn plan (spec.post args) (spec.post args) fn.entry args (initRegs plan)) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
    rw [← boundedAllocas_eq_allocaRes fn.allocas ab]
    exact with_allocaBounds fun hB => wpFnTerm_of_wpPromotedBlock arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun o _ => onExit o)
      fn plan hValid (spec.pre args) (spec.post args) (spec.post args) args (hProof args ab hB)
theorem fnSpecAt_of_funcIR_promoted_noTpidr [SepPersistent ctx] (hValid : checkMem2Reg fn plan = true)
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    (hProof : ∀ args ab, AllocaBounds fn.allocas ab → (spec.pre args ∗ planKeptRes arm64V4Arch.logic fn.allocas plan ab) ⊢
      arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit fn plan (spec.post args) (spec.post args) fn.entry args (initRegs plan)) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_funcIR_promoted_noTpidr hValid hLower spec hProof)
theorem abiCallOk_of_funcIR_promoted_noKept_noTpidr (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    (hProof : ∀ args ab, AllocaBounds fn.allocas ab →
      spec.pre args ⊢ arm64WpPromotedBlock envCtx { tlsBase := 0#64 } ab onExit fn plan (spec.post args) (spec.post args) fn.entry args (initRegs plan)) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
    rw [← boundedAllocas_eq_allocaRes fn.allocas ab]
    exact with_allocaBounds fun hB => wpFnTerm_of_wpPromotedBlock_noKept arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun o _ => onExit o)
      fn plan hValid hNil (spec.pre args) (spec.post args) (spec.post args) args (hProof args ab hB)
theorem abiCallOk_of_funcIR_promoted_noKept_tpidr [SepPersistent ctx] (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hProof : ∀ tp args ab, AllocaBounds fn.allocas ab →
      spec.pre args ⊢ arm64WpPromotedBlock envCtx { tlsBase := tp } ab onExit fn plan (spec.post args) (spec.post args) fn.entry args (initRegs plan)) :
    AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed spec) flavor :=
  abiCallOk_of_abiLowerSoundTermTpidr hLower fun tp args ab => by
    rw [← boundedAllocas_eq_allocaRes fn.allocas ab]
    exact with_allocaBounds fun hB => wpFnTerm_of_wpPromotedBlock_noKept arm64V4Arch envCtx { tlsBase := tp } ab (fun o _ => onExit o)
      fn plan hValid hNil (spec.pre args) (spec.post args) (spec.post args) args (hProof tp args ab hB)
theorem fnSpecAt_of_funcIR_promoted_noKept_tpidr [SepPersistent ctx] (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn) (spec : V4CallSpec SepProp)
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hProof : ∀ tp args ab, AllocaBounds fn.allocas ab →
      spec.pre args ⊢ arm64WpPromotedBlock envCtx { tlsBase := tp } ab onExit fn plan (spec.post args) (spec.post args) fn.entry args (initRegs plan)) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_funcIR_promoted_noKept_tpidr hValid hNil hLower spec hProof)
theorem abiCallOk_of_funcIR_promoted_noKept_tpidrWith_withTpidr [SepPersistent ctx] (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (tp : BitVec 64) (spec : V4CallSpec SepProp) (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hProof : ∀ args ab, abPred ab → AllocaBounds fn.allocas ab → (spec.pre args ∗ tpidrOwn .discarded tp) ⊢
      arm64WpPromotedBlock envCtx { tlsBase := tp } ab onExit fn plan (spec.post args) (spec.post args) fn.entry args (initRegs plan)) :
    AbiCallOk onExit entry ctx
      { stackNeed, pre := fun rb => tpidrOwn .discarded tp ∗ spec.pre (readCallConvArgs cc rb),
        post := fun rb rb' => tpidrOwn .discarded tp ∗ spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') } flavor :=
  abiCallOk_of_abiLowerSoundTermTpidrWith_withTpidr tp spec hLower fun args ab hAb => by
    rw [← boundedAllocas_eq_allocaRes fn.allocas ab]
    rw [show (spec.pre args ∗ tpidrOwn .discarded tp ∗ boundedAllocas arm64V4Arch.logic fn.allocas ab) =
      ((spec.pre args ∗ tpidrOwn .discarded tp) ∗ boundedAllocas arm64V4Arch.logic fn.allocas ab) by sep_perm]
    exact with_allocaBounds fun hB => wpFnTerm_of_wpPromotedBlock_noKept arm64V4Arch envCtx { tlsBase := tp } ab (fun o _ => onExit o)
      fn plan hValid hNil (spec.pre args ∗ tpidrOwn .discarded tp) (spec.post args) (spec.post args) args (hProof args ab hAb hB)
end Tier1Entries

/-! ## 4. Single-Function `FnSpecAt` / `AbiCallOk` Export Helpers & External Callee Combinators -/

/-- Extend an `Arm64EnvCtx` with one additional external callee contract (for chaining
    `FnSpecAt` / `AbiCallOk` callee hypotheses without manual `calls` lambdas). -/
@[expose] def Arm64EnvCtx.withCall (env : Arm64EnvCtx) (sym : SymId) (cc : CallConvId)
    (spec : V4CallSpec SepProp) : Arm64EnvCtx :=
  { env with calls := fun s c sp => (s = sym ∧ c = cc ∧ sp = spec) ∨ env.calls s c sp }

@[simp] theorem Arm64EnvCtx.withCall_self (env : Arm64EnvCtx) (sym : SymId) (cc : CallConvId)
    (spec : V4CallSpec SepProp) : (env.withCall sym cc spec).calls sym cc spec :=
  Or.inl ⟨rfl, rfl, rfl⟩

theorem Arm64EnvCtx.withCall_prev {env : Arm64EnvCtx} {sym s : SymId} {cc c : CallConvId}
    {spec sp : V4CallSpec SepProp} (h : env.calls s c sp) :
    (env.withCall sym cc spec).calls s c sp :=
  Or.inr h

section SingleFnExports
variable {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
  {flavor : AbiFlavor}

/-- 1-line paired `AbiCallOk` export from an already-proved `FnSpecAt` with C signature. -/
theorem abiCallOk_of_fnSpecAt_exact {nArgs nRets sn : Nat} {spec : CallSpec}
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor)
    (hFn : ctx ⊢ FnSpecAt onExit entry spec) :
    AbiCallOk onExit entry ctx spec.toAbiSpec flavor := by
  have h0 := abiCallOk_of_fnSpecAt hFn; rw [hSigEq] at h0; exact h0

/-- Export `AbiCallOk` for a custom `AbiSpec` from a proved `FnSpecAt` with C signature. -/
theorem abiCallOk_of_fnSpecAt_c {nArgs nRets sn : Nat} {spec : CallSpec} {abiSpec : AbiSpec}
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor) (hStack : sn ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ spec.pre ((aapcs64GprVals nArgs rb).map AbiVal.gpr))
    (hPost : ∀ rb rb' : MachineRegs,
      spec.post ((aapcs64GprVals nArgs rb).map AbiVal.gpr) ((aapcs64GprVals nRets rb').map AbiVal.gpr) ⊢
        abiSpec.post rb rb')
    (hFn : ctx ⊢ FnSpecAt onExit entry spec) (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hAbi := abiCallOk_of_fnSpecAt_exact hSigEq hFn
  rw [AbiCallOk.def_iff] at hAbi ⊢; intro rb cap hsp hcap
  refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
      dsimp only [CallSpec.toAbiSpec, CallSig.readArgs]; rw [hSigEq]; dsimp only [CallSig.c]
      rw [readRegLoc_gprs_eq nArgs hA rb]; exact hPre rb))))
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (by
        dsimp only [CallSpec.toAbiSpec, CallSig.readArgs, CallSig.readRets]; rw [hSigEq]; dsimp only [CallSig.c]
        rw [readRegLoc_gprs_eq nArgs hA rb, readRegLoc_gprs_eq nRets hR rb']; exact hPost rb rb')))))
    (hAbi rb cap hsp (Nat.le_trans (by dsimp only [CallSpec.toAbiSpec]; rw [hSigEq]; exact hStack) hcap))

/-- Convert a `V4CallSpec.ofCallSpecExact` `AbiCallOk` directly to `ctx ⊢ FnSpecAt onExit entry spec`. -/
theorem fnSpecAt_of_abiCallOk_ofCallSpecExact {ccId : CallConvId} {nArgs nRets sn stackNeed : Nat}
    {spec : CallSpec} (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor) (hStack : stackNeed ≤ sn)
    (hOk : AbiCallOk onExit entry ctx
      (V4CallSpec.toAbiSpec (aapcs64CallConv nArgs nRets 0 0 false) stackNeed
        (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec)) flavor)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry spec := by
  have hSpecAbi : AbiCallOk onExit entry ctx spec.toAbiSpec flavor := by
    rw [AbiCallOk.def_iff] at hOk ⊢; intro rb cap hsp hcap
    refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.ofCallSpecExact, mkV4GprSpec, CallSpec.toAbiSpec, CallSig.readArgs]
        rw [hSigEq, aapcs64_match_args nArgs nRets hA rb]; dsimp only [CallSig.c]
        rw [readRegLoc_gprs_eq nArgs hA rb]; exact Entails.refl _))))
      (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (by
          dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.ofCallSpecExact, mkV4GprSpec, CallSpec.toAbiSpec, CallSig.readArgs, CallSig.readRets]
          rw [hSigEq, aapcs64_match_args nArgs nRets hA rb, aapcs64_match_rets nArgs nRets hR rb']
          dsimp only [CallSig.c]; rw [readRegLoc_gprs_eq nArgs hA rb, readRegLoc_gprs_eq nRets hR rb']; exact Entails.refl _)))))
      (hOk rb cap hsp (Nat.le_trans hStack (by dsimp only [CallSpec.toAbiSpec] at hcap; rw [hSigEq] at hcap; exact hcap)))
  exact fnSpecAt_of_abiCallOk (by rw [hSigEq]; exact hSpecAbi)

/-- Single-function Tier-0 (`MidProg`) `Arm64ProgLinked` builder (`NoTpidr` cert + external callees `ext`). -/
theorem arm64ProgLinked_single {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {fn : V4Fn}
    (hExt : ∀ s cId c sig sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) flavor = some sig → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp))
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) flavor fn) :
    Arm64ProgLinked onExit ctx (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext stackOf flavor where
  extSound s cId c sig sp _ hCall hLk hSig := hExt s cId c sig sp hCall hLk hSig
  fnLower s mf c envCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hCc] at hC; cases hC; exact arm64NoTpidr_to_with (hLower envCtx hSym hInd hConv hEnv)
    · rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup

/-- 1-line single-function Tier-0 (`MidProg`) `AbiCallOk` export (`NoTpidr` cert + external callees `ext`). -/
theorem abiCallOk_of_singleMidFn_noTpidr {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) flavor = some sig' → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp))
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) flavor fn)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor :=
  abiCallOk_of_wpProgCall_noTpidr (arm64ProgLinked_single hExt hLookup hLower) hLookup hSig hWp

/-- 1-line single-function Tier-0 (`MidProg`) `AbiCallOk` export (`NoTpidr` cert + persistent `ctx` in WP). -/
theorem abiCallOk_of_singleMidFn_noTpidr_ctx {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) flavor = some sig' → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp))
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) flavor fn)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor :=
  abiCallOk_of_wpProgCall_ctx (arm64ProgLinked_single hExt hLookup hLower) hLookup hSig hWp

/-- 1-line single-function Tier-0 (`MidProg`) `FnSpecAt` export (`NoTpidr` cert + external callees `ext`). -/
theorem fnSpecAt_of_singleMidFn_noTpidr {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) flavor = some sig' → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp))
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) flavor fn)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_singleMidFn_noTpidr hExt hLookup hSig hLower hWp)

/-- 1-line single-function Tier-0 (`MidProg`) `FnSpecAt` export (`NoTpidr` cert + persistent `ctx` in WP). -/
theorem fnSpecAt_of_singleMidFn_noTpidr_ctx {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {fn : V4Fn}
    {spec : V4CallSpec SepProp}
    (hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) flavor = some sig' → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp))
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) flavor fn)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_singleMidFn_noTpidr_ctx hExt hLookup hSig hLower hWp)

/-- Single-function Tier-0 (`MidProg`) `Arm64ProgLinkedTpidr` builder for one function calling external callees `ext`. -/
theorem arm64ProgLinkedTpidr_single {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {fn : V4Fn}
    (hExt : ∀ s cId c sig sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) flavor = some sig → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp))
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hLower : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
        envCtx.calls s cId sp → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermTpidr onExit (ext.symAddr sym) ctx' envCtx cc (stackOf sym) flavor fn) :
    Arm64ProgLinkedTpidr onExit ctx (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext stackOf flavor where
  extSound s cId c sig sp _ hCall hLk hSig := hExt s cId c sig sp hCall hLk hSig
  fnLower s mf c ctx' _ envCtx hCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hCc] at hC; cases hC; exact arm64Tpidr_to_with (hLower ctx' envCtx hCtx hSym hInd hConv hEnv)
    · rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup

/-- 1-line single-function Tier-0 (`MidProg`) `AbiCallOk` export (with `Tpidr` cert + external callees `ext`). -/
theorem abiCallOk_of_singleMidFn_tpidr {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {fn : V4Fn}
    {spec : V4CallSpec SepProp} [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) flavor = some sig' → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp))
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hLower : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig' →
        envCtx.calls s cId sp → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermTpidr onExit (ext.symAddr sym) ctx' envCtx cc (stackOf sym) flavor fn)
    (hWp : ∀ tp args, spec.pre args ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf sym) spec) flavor :=
  abiCallOk_of_wpProgCall_tpidr (arm64ProgLinkedTpidr_single hExt hLookup hLower) hLookup hSig hWp

/-- 1-line single-function Tier-0 (`MidProg`) `FnSpecAt` export (with `Tpidr` cert + external callees `ext`). -/
theorem fnSpecAt_of_singleMidFn_tpidr {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {fn : V4Fn}
    {spec : V4CallSpec SepProp} [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hExt : ∀ s cId c sig' sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf s) flavor = some sig' → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp))
    (hLookup : ext.callConvs.lookup ccId = some cc) (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hLower : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig' →
        envCtx.calls s cId sp → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermTpidr onExit (ext.symAddr sym) ctx' envCtx cc (stackOf sym) flavor fn)
    (hWp : ∀ tp args, spec.pre args ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := tp } (fun o _ => onExit o) sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_singleMidFn_tpidr hExt hLookup hSig hLower hWp)

/-- 1-line single-function Tier-1 (`BufReaches`) export directly to any target V2 `CallSpec`. -/
theorem fnSpecAt_of_callSpec_funcIR_buf_tpidr {envCtx : Arm64EnvCtx} {ccId : CallConvId}
    {nArgs nRets sn stackNeed : Nat} {fn : V4Fn} {plan : Mem2RegPlan} {spec : CallSpec}
    [∀ xs, SepNoTpidr (spec.pre xs)] [∀ xs rs, SepNoTpidr (spec.post xs rs)]
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor) (hStack : stackNeed ≤ sn)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx (aapcs64CallConv nArgs nRets 0 0 false) stackNeed flavor fn)
    (hProof : ∀ tp args ab, (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).pre args ⊢
      BufWitness (promoteFn fn plan) envCtx.symAddr ab tp fn.entry args (initRegs plan)
        ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry spec :=
  fnSpecAt_of_abiCallOk_ofCallSpecExact hSigEq hStack
    (abiCallOk_of_funcIR_buf_tpidr hValid hNil hLower (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec) hProof) hA hR

/-- 1-line single-function Tier-1 (`Mem2Reg`, `plan.kept = []`, with external callees in `envCtx`)
    export directly to any target V2 `CallSpec`. -/
theorem fnSpecAt_of_callSpec_funcIR_promoted_noKept_tpidr {envCtx : Arm64EnvCtx} {ccId : CallConvId}
    {nArgs nRets sn stackNeed : Nat} {fn : V4Fn} {plan : Mem2RegPlan} {spec : CallSpec}
    [∀ xs, SepNoTpidr (spec.pre xs)] [∀ xs rs, SepNoTpidr (spec.post xs rs)]
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor) (hStack : stackNeed ≤ sn)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx (aapcs64CallConv nArgs nRets 0 0 false) stackNeed flavor fn)
    (hProof : ∀ tp args ab, AllocaBounds fn.allocas ab →
      (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).pre args ⊢
        arm64WpPromotedBlock envCtx { tlsBase := tp } ab onExit fn plan
          ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args)
          ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args)
          fn.entry args (initRegs plan))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry spec :=
  fnSpecAt_of_abiCallOk_ofCallSpecExact hSigEq hStack
    (abiCallOk_of_funcIR_promoted_noKept_tpidr hValid hNil hLower
      (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec) hProof) hA hR

end SingleFnExports

/-! ## 6. Depth-Indexed Machine Linking (`Arm64ProgLinkedDepth[Tpidr]`) for `frameSize > 0` Recursion -/

/-- Depth-indexed whole-program machine linking (`NoTpidrWith`): allows self-recursive and
    mutually-recursive internal functions with `frameSize > 0` via depth-indexed stack bounds
    `stackOf : Nat → SymId → Nat` (e.g. `stackOf d sym = baseStack + d * frameSize`). -/
structure Arm64ProgLinkedDepth (onExit : ProcessOutcome → Prop) (ctx : SepProp) [SepPersistent ctx]
    (P : MidProg) (ext : Arm64EnvCtx) (stackOf : Nat → SymId → Nat) (flavor : AbiFlavor := .sysv) : Prop where
  extSound :
    ∀ (d : Nat) (sym : SymId) (ccId : CallConvId) (cc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      P.fns sym = none → ext.calls sym ccId spec → ext.callConvs.lookup ccId = some cc →
      callConvToCallSig? cc (stackOf d sym) flavor = some sig →
      ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec)
  fnLower :
    ∀ (d : Nat) (sym : SymId) (mf : MidFn) (cc : CallConv Arm64Loc) (envCtx : Arm64EnvCtx),
      P.fns sym = some mf → ext.callConvs.lookup mf.cc = some cc →
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf d s) flavor = some sig →
        envCtx.calls s cId spec → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig spec)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx cc (stackOf (d + 1) sym) flavor mf.abPred mf.fn

/-- Depth-indexed whole-program machine linking accepting `Arm64AbiLowerSoundTermTpidrWith` certs. -/
structure Arm64ProgLinkedDepthTpidr (onExit : ProcessOutcome → Prop) (ctx : SepProp) [SepPersistent ctx]
    (P : MidProg) (ext : Arm64EnvCtx) (stackOf : Nat → SymId → Nat) (flavor : AbiFlavor := .sysv) : Prop where
  extSound :
    ∀ (d : Nat) (sym : SymId) (ccId : CallConvId) (cc : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
      P.fns sym = none → ext.calls sym ccId spec → ext.callConvs.lookup ccId = some cc →
      callConvToCallSig? cc (stackOf d sym) flavor = some sig →
      ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec)
  fnLower :
    ∀ (d : Nat) (sym : SymId) (mf : MidFn) (cc : CallConv Arm64Loc) (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → P.fns sym = some mf → ext.callConvs.lookup mf.cc = some cc →
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (spec : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf d s) flavor = some sig →
        envCtx.calls s cId spec → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig spec)) →
      Arm64AbiLowerSoundTermTpidrWith onExit (ext.symAddr sym) ctx' envCtx cc (stackOf (d + 1) sym) flavor mf.abPred mf.fn

section DepthLinkTheorems
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
  {P : MidProg} {ext : Arm64EnvCtx} {tp : BitVec 64} {stackOf : Nat → SymId → Nat} {flavor : AbiFlavor}

/-- Soundness of depth-indexed `wpProgCallN` into `machCallWp` at stack bound `stackOf d`. -/
theorem prog_link_depth_sound (hLinked : Arm64ProgLinkedDepth onExit ctx P ext stackOf flavor) :
    ∀ d : Nat, CallHandlerLe arm64V4Arch.logic
      (wpProgCallN arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) d)
      (machCallWp onExit ctx ext (stackOf d) flavor) := by
  intro d
  induction d with
  | zero =>
      intro sym ccId args k
      dsimp only [wpProgCallN]
      refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWp_bupd sym ccId args k) (machCallWp_elim_uninit sym ccId args k)
      cases hF : P.fns sym with
      | some _ => exact pure_elim False.elim
      | none =>
          exact sepExists_elim fun spec => pure_sepConj_elim_left fun hExt =>
            ext_step_to_machCallWp fun cc sig hL hS => hLinked.extSound 0 sym ccId cc sig spec hF hExt hL hS
  | succ d ih =>
      intro sym ccId args k
      refine Entails.trans (wpProgCallStep_mono arm64V4Arch .erased P ext { tlsBase := tp }
        (fun o _ => onExit o) ih (fun _ => Entails.refl _) sym ccId args) ?_
      unfold wpProgCallStep
      refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWp_bupd sym ccId args k) (machCallWp_elim_uninit sym ccId args k)
      cases hF : P.fns sym with
      | none =>
          exact sepExists_elim fun spec => pure_sepConj_elim_left fun hExt =>
            ext_step_to_machCallWp fun cc sig hL hS => hLinked.extSound (d + 1) sym ccId cc sig spec hF hExt hL hS
      | some mf =>
          refine pure_sepConj_elim_left fun hCcEq => ?_; subst hCcEq
          refine machCallWp_intro _ fun cc sig hLookup _hSig rb cap hsp hcap hArgs => ?_
          obtain ⟨ab, hab, hReach⟩ := hLinked.fnLower d sym mf cc (machEnvCtx onExit ctx ext (stackOf d) flavor)
            hF hLookup rfl rfl rfl (fun _ _ _ _ _ hL hS hC => machEnvCtx_fnSpecAt hL hS hC) tp rb cap k k hsp hcap
          refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (midFn_preStep hab hArgs))))
            (fun pc' => sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))) hReach
          exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Soundness of depth-indexed `wpProgCallN` with `Tpidr` certs into `machCallWp` at `stackOf d`. -/
theorem prog_link_depth_sound_tpidr (hLinked : Arm64ProgLinkedDepthTpidr onExit ctx P ext stackOf flavor) :
    ∀ d : Nat, CallHandlerLe arm64V4Arch.logic
      (wpProgCallN arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) d)
      (machCallWp onExit (ctx ∗ tpidrOwn .discarded tp) ext (stackOf d) flavor) := by
  let ctxTp : SepProp := ctx ∗ tpidrOwn .discarded tp
  haveI : SepPersistent ctxTp := inferInstance
  have hCtxSub : ctxTp ⊢ ctx := sepConj_elim_left ctx (tpidrOwn .discarded tp)
  intro d
  induction d with
  | zero =>
      intro sym ccId args k
      dsimp only [wpProgCallN]
      refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWp_bupd sym ccId args k) (machCallWp_elim_uninit sym ccId args k)
      cases hF : P.fns sym with
      | some _ => exact pure_elim False.elim
      | none =>
          exact sepExists_elim fun spec => pure_sepConj_elim_left fun hExt =>
            ext_step_to_machCallWp fun cc sig hL hS =>
              Entails.trans hCtxSub (hLinked.extSound 0 sym ccId cc sig spec hF hExt hL hS)
  | succ d ih =>
      intro sym ccId args k
      refine Entails.trans (wpProgCallStep_mono arm64V4Arch .erased P ext { tlsBase := tp }
        (fun o _ => onExit o) ih (fun _ => Entails.refl _) sym ccId args) ?_
      unfold wpProgCallStep
      refine uninitBupd_elim arm64V4Arch.logic ?_ (machCallWp_bupd sym ccId args k) (machCallWp_elim_uninit sym ccId args k)
      cases hF : P.fns sym with
      | none =>
          exact sepExists_elim fun spec => pure_sepConj_elim_left fun hExt =>
            ext_step_to_machCallWp fun cc sig hL hS =>
              Entails.trans hCtxSub (hLinked.extSound (d + 1) sym ccId cc sig spec hF hExt hL hS)
      | some mf =>
          refine pure_sepConj_elim_left fun hCcEq => ?_; subst hCcEq
          refine machCallWp_intro _ fun cc sig hLookup _hSig rb cap hsp hcap hArgs => ?_
          obtain ⟨ab, hab, hReach⟩ := hLinked.fnLower d sym mf cc ctxTp (machEnvCtx onExit ctxTp ext (stackOf d) flavor)
            hCtxSub hF hLookup rfl rfl rfl (fun _ _ _ _ _ hL hS hC => machEnvCtx_fnSpecAt hL hS hC) tp rb cap k k hsp hcap
          have hDup : ctxTp ⊢ ctxTp ∗ tpidrOwn .discarded tp := by
            dsimp only [ctxTp]; exact Entails.trans (sepConj_mono_right ctx (Entails.of_eq (pers_dup _))) (by sep_perm)
          refine Reaches.conseq
            (Entails.trans (sepConj_mono hDup (sepConj_mono_right _ (sepConj_mono_right _ (midFn_preStep hab hArgs)))) (by sep_perm))
            (fun pc' => Entails.trans (sepConj_elim_left _ (tpidrOwn .discarded tp))
              (sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')))) hReach
          exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (Entails.refl _) (Entails.refl _))))

/-- Export `AbiCallOk` at depth bound `maxD` (`stackNeed := stackOf maxD sym`) from a depth-indexed
    `wpProgCallN` proof (works for self-recursive functions with `frameSize > 0`). -/
theorem abiCallOk_of_wpProgCallN_ctx (hLinked : Arm64ProgLinkedDepth onExit ctx P ext stackOf flavor)
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}
    (maxD : Nat) (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf maxD sym) flavor = some sig)
    (hWp : ∀ args, (ctx ∗ spec.pre args) ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) maxD sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf maxD sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  have hDup : ctx ⊢ ctx ∗ ctx := Entails.of_eq (pers_dup ctx)
  have hMach := Entails.trans (hWp (readCallConvArgs cc rb))
    (prog_link_depth_sound (tp := tp) hLinked maxD sym ccId (readCallConvArgs cc rb) (spec.post (readCallConvArgs cc rb)))
  exact Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hDup)
      (Entails.trans (by sep_perm : (ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb) ⊢
          ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ctx ∗ spec.pre (readCallConvArgs cc rb)))
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hMach)))))
    (reaches_of_machCallWp hLookup hSig hsp hcap)

theorem abiCallOk_of_wpProgCallN_noTpidr (hLinked : Arm64ProgLinkedDepth onExit ctx P ext stackOf flavor)
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}
    (maxD : Nat) (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf maxD sym) flavor = some sig)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) maxD sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf maxD sym) spec) flavor :=
  abiCallOk_of_wpProgCallN_ctx hLinked maxD hLookup hSig fun args =>
    Entails.trans (sepConj_elim_right ctx _) (hWp args)

theorem fnSpecAt_of_wpProgCallN_noTpidr (hLinked : Arm64ProgLinkedDepth onExit ctx P ext stackOf flavor)
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}
    (maxD : Nat) (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf maxD sym) flavor = some sig)
    (hWp : ∀ args, spec.pre args ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := 0#64 } (fun o _ => onExit o) maxD sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_wpProgCallN_noTpidr hLinked maxD hLookup hSig hWp)

theorem abiCallOk_of_wpProgCallN_tpidr (hLinked : Arm64ProgLinkedDepthTpidr onExit ctx P ext stackOf flavor)
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}
    (maxD : Nat) [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf maxD sym) flavor = some sig)
    (hWp : ∀ tp args, spec.pre args ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) maxD sym ccId args (spec.post args)) :
    AbiCallOk onExit (ext.symAddr sym) ctx (V4CallSpec.toAbiSpec cc (stackOf maxD sym) spec) flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap; dsimp only [V4CallSpec.toAbiSpec]
  refine reaches_elim_tpidr_discarded fun tp => ?_
  have hReach : Reaches onExit (ext.symAddr sym)
      ((ctx ∗ tpidrOwn .discarded tp) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre (readCallConvArgs cc rb))
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb')) :=
    Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (Entails.trans (hWp tp _) (prog_link_depth_sound_tpidr (tp := tp) hLinked maxD sym ccId _ _)))))
      (reaches_of_machCallWp hLookup hSig hsp hcap)
  refine Reaches.mono_pre (Entails.trans (sepConj_mono_right _
    (Entails.of_eq (pers_dup (tpidrOwn .discarded tp)))) (by sep_perm)) (Reaches.frame (R := tpidrOwn .discarded tp) hReach)

theorem fnSpecAt_of_wpProgCallN_tpidr (hLinked : Arm64ProgLinkedDepthTpidr onExit ctx P ext stackOf flavor)
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig} {spec : V4CallSpec SepProp}
    (maxD : Nat) [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hLookup : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf maxD sym) flavor = some sig)
    (hWp : ∀ tp args, spec.pre args ⊢
      wpProgCallN arm64V4Arch .erased P ext { tlsBase := tp } (fun o _ => onExit o) maxD sym ccId args (spec.post args)) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_toAbiSpec hSig (abiCallOk_of_wpProgCallN_tpidr hLinked maxD hLookup hSig hWp)

/-- Single self-recursive function builder for `Arm64ProgLinkedDepth` (`NoTpidr`). -/
theorem arm64ProgLinkedDepth_single {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {fn : V4Fn}
    (hExt : ∀ d s cId c sig sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf d s) flavor = some sig → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp))
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hLower : ∀ (d : Nat) (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf d s) flavor = some sig →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr sym) ctx envCtx cc (stackOf (d + 1) sym) flavor fn) :
    Arm64ProgLinkedDepth onExit ctx (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext stackOf flavor where
  extSound d s cId c sig sp _ hCall hLk hSig := hExt d s cId c sig sp hCall hLk hSig
  fnLower d s mf c envCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hCc] at hC; cases hC; exact arm64NoTpidr_to_with (hLower d envCtx hSym hInd hConv hEnv)
    · rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup

/-- Single self-recursive function builder for `Arm64ProgLinkedDepthTpidr` (`Tpidr`). -/
theorem arm64ProgLinkedDepthTpidr_single {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {fn : V4Fn}
    (hExt : ∀ d s cId c sig sp, ext.calls s cId sp → ext.callConvs.lookup cId = some c →
      callConvToCallSig? c (stackOf d s) flavor = some sig → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp))
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hLower : ∀ (d : Nat) (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf d s) flavor = some sig →
        envCtx.calls s cId sp → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermTpidr onExit (ext.symAddr sym) ctx' envCtx cc (stackOf (d + 1) sym) flavor fn) :
    Arm64ProgLinkedDepthTpidr onExit ctx (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext stackOf flavor where
  extSound d s cId c sig sp _ hCall hLk hSig := hExt d s cId c sig sp hCall hLk hSig
  fnLower d s mf c ctx' _ envCtx hCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hCc] at hC; cases hC; exact arm64Tpidr_to_with (hLower d ctx' envCtx hCtx hSym hInd hConv hEnv)
    · rw [MidProg.lookup_add_ne _ _ hEq, MidProg.lookup_empty] at hLookup; cases hLookup

/-- Concrete-`AtomSep` inductive self-recursion combinator for `wpProgCallN` (preserves `⊢`). -/
theorem arm64_wpProgCallN_rec_gen {onExit : ProcessOutcome → Prop} {P : MidProg}
    {ext : Arm64EnvCtx} {cfg : Arm64CallCfg} {sym : SymId} {cc : CallConvId}
    (inv : Nat → List Val → SepProp) (post : Nat → List Val → List Val → SepProp)
    (hStep : ∀ (d : Nat) (args : List Val),
      (∀ d' args', d' < d →
        inv d' args' ⊢ wpProgCallN arm64V4Arch .erased P ext cfg (fun o _ => onExit o) d sym cc args' (post d' args')) →
      inv d args ⊢ wpProgCallN arm64V4Arch .erased P ext cfg (fun o _ => onExit o) (d + 1) sym cc args (post d args)) :
    ∀ (d : Nat) (args : List Val),
      inv d args ⊢ wpProgCallN arm64V4Arch .erased P ext cfg (fun o _ => onExit o) (d + 1) sym cc args (post d args) :=
  wpProgCallN_rec_gen (A := arm64V4Arch) (lm := .erased) inv post hStep

end DepthLinkTheorems

/-! ## 7. Complete `sret` (`x8` Out-Pointer) Combinators -/

/-- Build an AAPCS64 `sret` `V4CallSpec` (`aapcs64Sret nArgs` passes `[x0, ..., x(nArgs-1), x8]`,
    returning void `[]`), exposing `(sretPtr : BitVec 64)` and `(gprArgs : List (BitVec 64))`. -/
@[expose] def mkV4SretSpec (ccId : CallConvId) (nArgs : Nat)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp) : V4CallSpec SepProp :=
  mkV4GprSpec ccId (nArgs + 1) 0
    (fun xs => match xs.reverse with | sretPtr :: revArgs => preFn sretPtr revArgs.reverse | [] => ⌜False⌝)
    (fun xs _ => match xs.reverse with | sretPtr :: revArgs => postFn sretPtr revArgs.reverse | [] => ⌜False⌝)

/-- Convert any V2 `CallSpec` with `CallSig.sret nArgs` (`argLocs = .sret :: RegLoc.gprs nArgs`,
    `x8` first) into an AAPCS64 `aapcs64Sret nArgs` `V4CallSpec` (`x8` last), handling the
    `x8`-first ↔ `x8`-last rotation automatically. -/
@[expose] def V4CallSpec.ofCallSpecSret (ccId : CallConvId) (nArgs : Nat) (spec : CallSpec) :
    V4CallSpec SepProp :=
  mkV4SretSpec ccId nArgs
    (fun sretPtr xs => spec.pre (AbiVal.gpr sretPtr :: xs.map AbiVal.gpr))
    (fun sretPtr xs => spec.post (AbiVal.gpr sretPtr :: xs.map AbiVal.gpr) [])

instance sepNoTpidr_mkV4SretSpec_pre (ccId : CallConvId) (nArgs : Nat)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    [∀ s xs, SepNoTpidr (preFn s xs)] (args : List Val) :
    SepNoTpidr ((mkV4SretSpec ccId nArgs preFn postFn).pre args) := by
  dsimp only [mkV4SretSpec]
  haveI : ∀ xs : List (BitVec 64), SepNoTpidr (match xs.reverse with | sretPtr :: revArgs => preFn sretPtr revArgs.reverse | [] => ⌜False⌝) :=
    fun xs => by cases xs.reverse <;> infer_instance
  exact sepNoTpidr_mkV4GprSpec_pre ccId (nArgs + 1) 0 _ _ args

instance sepNoTpidr_mkV4SretSpec_post (ccId : CallConvId) (nArgs : Nat)
    (preFn postFn : BitVec 64 → List (BitVec 64) → SepProp)
    [∀ s xs, SepNoTpidr (postFn s xs)] (args rets : List Val) :
    SepNoTpidr ((mkV4SretSpec ccId nArgs preFn postFn).post args rets) :=
  @sepNoTpidr_mkV4GprSpec_post ccId (nArgs + 1) 0
    (fun xs => match xs.reverse with | sretPtr :: revArgs => preFn sretPtr revArgs.reverse | [] => ⌜False⌝)
    (fun xs _ => match xs.reverse with | sretPtr :: revArgs => postFn sretPtr revArgs.reverse | [] => ⌜False⌝)
    (fun xs _ => by cases xs.reverse <;> infer_instance) args rets

instance sepNoTpidr_ofCallSpecSret_pre (ccId : CallConvId) (nArgs : Nat) (spec : CallSpec)
    [∀ xs, SepNoTpidr (spec.pre xs)] (args : List Val) :
    SepNoTpidr ((V4CallSpec.ofCallSpecSret ccId nArgs spec).pre args) :=
  sepNoTpidr_mkV4SretSpec_pre ccId nArgs _ _ args

instance sepNoTpidr_ofCallSpecSret_post (ccId : CallConvId) (nArgs : Nat) (spec : CallSpec)
    [∀ xs rs, SepNoTpidr (spec.post xs rs)] (args rets : List Val) :
    SepNoTpidr ((V4CallSpec.ofCallSpecSret ccId nArgs spec).post args rets) :=
  sepNoTpidr_mkV4SretSpec_post ccId nArgs _ _ args rets

private theorem aapcs64Sret_match_args (nArgs : Nat) (hA : nArgs ≤ 8) (rb : MachineRegs)
    (k : List (BitVec 64) → SepProp) :
    matchGprList (nArgs + 1) (readCallConvArgs (aapcs64Sret nArgs) rb) k =
      k (aapcs64GprVals nArgs rb ++ [rb.x8]) := by
  dsimp only [readCallConvArgs, aapcs64Sret, aapcs64CallConv, mkArm64CallConv, aapcs64VecLocs, List.take_zero]
  simp only [↓reduceIte, List.append_nil, List.map_append, List.map_cons, List.map_nil]
  match nArgs, hA with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

private theorem aapcs64Sret_match_rets (nArgs : Nat) (rb : MachineRegs)
    (k : List (BitVec 64) → SepProp) :
    matchGprList 0 (readCallConvRets (aapcs64Sret nArgs) rb) k = k [] := rfl

section SretCombinators
variable {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
  {flavor : AbiFlavor}

/-- Adapt any `ctx ⊢ FnSpecAt onExit entry spec` (with `CallSig.sret nArgs`) directly to
    `V4CallSpec.ofCallSpecSret` for use in `Arm64EnvCtx` / `Arm64ProgLinked`. -/
theorem fnSpecAt_ofCallSpecSret {ccId : CallConvId} {nArgs sn stackNeed : Nat} {spec : CallSpec}
    (hSigEq : spec.sig = CallSig.sret nArgs sn flavor) (hStack : sn ≤ stackNeed)
    (hFn : ctx ⊢ FnSpecAt onExit entry spec) (hA : nArgs ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (aapcs64SretCallSig nArgs stackNeed flavor)
        (V4CallSpec.ofCallSpecSret ccId nArgs spec)) := by
  have hAbi := abiCallOk_of_fnSpecAt hFn; rw [hSigEq] at hAbi
  refine fnSpecAt_of_toAbiSpec (callConvToCallSig?_aapcs64Sret nArgs stackNeed flavor hA) ?_
  rw [AbiCallOk.def_iff] at hAbi ⊢; intro rb cap hsp hcap
  refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
      dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.ofCallSpecSret, mkV4SretSpec, mkV4GprSpec,
        CallSpec.toAbiSpec, CallSig.readArgs]
      rw [hSigEq, aapcs64Sret_match_args nArgs hA rb]
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.reverse_reverse, CallSig.sret, List.map_cons, RegLoc.read]
      rw [readRegLoc_gprs_eq nArgs hA rb]; exact Entails.refl _))))
    (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (by
        dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.ofCallSpecSret, mkV4SretSpec, mkV4GprSpec,
          CallSpec.toAbiSpec, CallSig.readArgs, CallSig.readRets]
        rw [hSigEq, aapcs64Sret_match_args nArgs hA rb, aapcs64Sret_match_rets nArgs rb']
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.reverse_reverse, CallSig.sret, List.map_cons, List.map_nil, RegLoc.read]
        rw [readRegLoc_gprs_eq nArgs hA rb]; exact Entails.refl _)))))
    (hAbi rb cap hsp (Nat.le_trans (by dsimp only [CallSpec.toAbiSpec]; rw [hSigEq]; exact hStack) hcap))

/-- Export `ctx ⊢ FnSpecAt onExit entry spec` (with `CallSig.sret nArgs`) from an `AbiCallOk`
    proven on `V4CallSpec.ofCallSpecSret`. -/
theorem fnSpecAt_of_abiCallOk_ofCallSpecSret {ccId : CallConvId} {nArgs sn stackNeed : Nat}
    {spec : CallSpec} (hSigEq : spec.sig = CallSig.sret nArgs sn flavor) (hStack : stackNeed ≤ sn)
    (hOk : AbiCallOk onExit entry ctx
      (V4CallSpec.toAbiSpec (aapcs64Sret nArgs) stackNeed
        (V4CallSpec.ofCallSpecSret ccId nArgs spec)) flavor)
    (hA : nArgs ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry spec := by
  have hSpecAbi : AbiCallOk onExit entry ctx spec.toAbiSpec flavor := by
    rw [AbiCallOk.def_iff] at hOk ⊢; intro rb cap hsp hcap
    refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (by
        dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.ofCallSpecSret, mkV4SretSpec, mkV4GprSpec,
          CallSpec.toAbiSpec, CallSig.readArgs]
        rw [hSigEq, aapcs64Sret_match_args nArgs hA rb]
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, List.reverse_reverse, CallSig.sret, List.map_cons, RegLoc.read]
        rw [readRegLoc_gprs_eq nArgs hA rb]; exact Entails.refl _))))
      (fun pc' => sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (by
          dsimp only [V4CallSpec.toAbiSpec, V4CallSpec.ofCallSpecSret, mkV4SretSpec, mkV4GprSpec,
            CallSpec.toAbiSpec, CallSig.readArgs, CallSig.readRets]
          rw [hSigEq, aapcs64Sret_match_args nArgs hA rb, aapcs64Sret_match_rets nArgs rb']
          simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, List.reverse_reverse, CallSig.sret, List.map_cons, List.map_nil, RegLoc.read]
          rw [readRegLoc_gprs_eq nArgs hA rb]; exact Entails.refl _)))))
      (hOk rb cap hsp (Nat.le_trans hStack (by dsimp only [CallSpec.toAbiSpec] at hcap; rw [hSigEq] at hcap; exact hcap)))
  exact fnSpecAt_of_abiCallOk (by rw [hSigEq]; exact hSpecAbi)

/-- Concrete-`AtomSep` external `sret` (`aapcs64Sret nArgs`) `Op.call` stepper. -/
theorem wpProgOps_call_ext_sret {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {nArgs : Nat}
    {preFn postFn : BitVec 64 → List (BitVec 64) → SepProp}
    {sretPtr : BitVec 64} {xs : List (BitVec 64)} {Pre F : SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4SretSpec cc nArgs preFn postFn))
    (hArgs : envGetList env argVars = (xs ++ [sretPtr]).map (Val.int .w64))
    (hLen : xs.length = nArgs) (hPre : Pre ⊢ (preFn sretPtr xs ∗ F))
    (hCont : (postFn sretPtr xs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr0 (F := F) hNone hExt hArgs (by simp [hLen]) ?_ ?_
  · simpa [List.reverse_append, List.reverse_reverse] using hPre
  · simpa [List.reverse_append, List.reverse_reverse] using hCont

/-- Concrete-`AtomSep` `bupd`-precondition external `sret` (`aapcs64Sret nArgs`) `Op.call` stepper. -/
theorem wpProgOps_call_ext_sret_bupd {P : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp} {nArgs : Nat}
    {preFn postFn : BitVec 64 → List (BitVec 64) → SepProp}
    {sretPtr : BitVec 64} {xs : List (BitVec 64)} {Pre F : SepProp}
    (hNone : P.fns sym = none) (hExt : ext.calls sym cc (mkV4SretSpec cc nArgs preFn postFn))
    (hArgs : envGetList env argVars = (xs ++ [sretPtr]).map (Val.int .w64))
    (hLen : xs.length = nArgs) (hPre : Pre ⊢ |==> (preFn sretPtr xs ∗ F))
    (hCont : (postFn sretPtr xs ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) rest env k) :
    Pre ⊢ wpOps (progArch arm64V4Arch .erased P ext cfg (fun o _ => onExit o)) .erased ext cfg ab (fun o _ => onExit o) (.call sym cc argVars :: rest) env k := by
  refine wpProgOps_call_ext_gpr0_bupd (F := F) hNone hExt hArgs (by simp [hLen]) ?_ ?_
  · simpa [List.reverse_append, List.reverse_reverse] using hPre
  · simpa [List.reverse_append, List.reverse_reverse] using hCont

end SretCombinators

/-! ## 8. Multi-Entrypoint `Arm64EnvCtx` / `Arm64ExtSound` / `Arm64ProgLinked` & `AbiCallOk` Builders -/

/-- External-call soundness obligation for `ext : Arm64EnvCtx` against `ctx` and `stackOf`. -/
@[expose] def Arm64ExtSound (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (ext : Arm64EnvCtx) (stackOf : SymId → Nat) (flavor : AbiFlavor := .sysv) : Prop :=
  ∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
    ext.calls s cId sp → ext.callConvs.lookup cId = some c →
    callConvToCallSig? c (stackOf s) flavor = some sig →
    ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)

section MultiEntrypointBuilders
variable {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
  {flavor : AbiFlavor}

omit [SepPersistent ctx] in
/-- Base case: `Arm64EnvCtx.empty` has no external calls, so `Arm64ExtSound` is trivial. -/
theorem arm64ExtSound_empty (symAddr : SymId → BitVec 64) (callConvs : CallConvTable Arm64Loc)
    (stackOf : SymId → Nat) :
    Arm64ExtSound onExit ctx (Arm64EnvCtx.empty symAddr callConvs) stackOf flavor :=
  fun _ _ _ _ _ h => False.elim h

omit [SepPersistent ctx] in
/-- Extend an `Arm64ExtSound` proof by one external callee `(sym, ccId, spec)`. -/
theorem arm64ExtSound_withCall {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {cc : CallConv Arm64Loc} {sig : CallSig}
    {spec : V4CallSpec SepProp}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup ccId = some cc)
    (hSig : callConvToCallSig? cc (stackOf sym) flavor = some sig)
    (hFn : ctx ⊢ FnSpecAt onExit (ext.symAddr sym) (V4CallSpec.toCallSpec sig spec)) :
    Arm64ExtSound onExit ctx (ext.withCall sym ccId spec) stackOf flavor := by
  intro s cId c sig' sp hCall hLk hSig'
  rcases hCall with ⟨rfl, rfl, rfl⟩ | hOld
  · change ext.callConvs.lookup cId = some c at hLk
    rw [hCc] at hLk; cases hLk
    rw [hSig] at hSig'; cases hSig'
    exact hFn
  · exact hPrev s cId c sig' sp hOld hLk hSig'

/-- Extend an `Arm64ExtSound` proof directly from a V2 `CallSpec` (`CallSig.c nArgs nRets`). -/
theorem arm64ExtSound_withCall_callSpec {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {nArgs nRets sn : Nat} {spec : CallSpec}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor)
    (hStack : sn ≤ stackOf sym)
    (hFn : ctx ⊢ FnSpecAt onExit (ext.symAddr sym) spec)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (ext.withCall sym ccId (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec)) stackOf flavor :=
  arm64ExtSound_withCall hPrev hCc (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) flavor hA hR)
    (fnSpecAt_ofCallSpecExact hSigEq hStack hFn hA hR)

/-- Extend an `Arm64ExtSound` proof directly from a V2 `sret` `CallSpec` (`CallSig.sret nArgs`). -/
theorem arm64ExtSound_withCall_sret {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {nArgs sn : Nat} {spec : CallSpec}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64Sret nArgs))
    (hSigEq : spec.sig = CallSig.sret nArgs sn flavor)
    (hStack : sn ≤ stackOf sym)
    (hFn : ctx ⊢ FnSpecAt onExit (ext.symAddr sym) spec)
    (hA : nArgs ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (ext.withCall sym ccId (V4CallSpec.ofCallSpecSret ccId nArgs spec)) stackOf flavor :=
  arm64ExtSound_withCall hPrev hCc (callConvToCallSig?_aapcs64Sret nArgs (stackOf sym) flavor hA)
    (fnSpecAt_ofCallSpecSret hSigEq hStack hFn hA)

/-- 1-line `AbiCallOk` → `FnSpecAt` bridge for GPR C functions without manual `readCallConvArgs`
    / `injection` unpacking. -/
theorem fnSpecAt_of_abiCallOk_gpr {entry : BitVec 64} {ccId : CallConvId} {nArgs nRets stackNeed : Nat}
    {abiSpec : AbiSpec} {preFn : List (BitVec 64) → SepProp}
    {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hStack : abiSpec.stackNeed ≤ stackNeed)
    (hPre : ∀ rb : MachineRegs, preFn (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hOk : AbiCallOk onExit entry ctx abiSpec flavor)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry
      (V4CallSpec.toCallSpec (CallSig.c nArgs nRets stackNeed flavor)
        (mkV4GprSpec ccId nArgs nRets preFn postFn)) :=
  abiCallOk_seam_fnSpecAt (callConvToCallSig?_aapcs64C nArgs nRets stackNeed flavor hA hR) hStack
    (fun rb => by dsimp only [mkV4GprSpec]; rw [aapcs64_match_args nArgs nRets hA rb]; exact hPre rb)
    (fun rb rb' => by
      dsimp only [mkV4GprSpec]; rw [aapcs64_match_args nArgs nRets hA rb, aapcs64_match_rets nArgs nRets hR rb']
      exact hPost rb rb')
    hOk

/-- Extend an `Arm64ExtSound` proof directly from a legacy V1/V2 `AbiCallOk` theorem (zero manual
    `readCallConvArgs` list projections). -/
theorem arm64ExtSound_withCall_abiCallOk_gpr {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {nArgs nRets : Nat} {abiSpec : AbiSpec}
    {preFn : List (BitVec 64) → SepProp} {postFn : List (BitVec 64) → List (BitVec 64) → SepProp}
    (hPrev : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hCc : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hStack : abiSpec.stackNeed ≤ stackOf sym)
    (hPre : ∀ rb : MachineRegs, preFn (aapcs64GprVals nArgs rb) ⊢ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, abiSpec.post rb rb' ⊢ postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb'))
    (hOk : AbiCallOk onExit (ext.symAddr sym) ctx abiSpec flavor)
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    Arm64ExtSound onExit ctx (ext.withCall sym ccId (mkV4GprSpec ccId nArgs nRets preFn postFn)) stackOf flavor :=
  arm64ExtSound_withCall hPrev hCc (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) flavor hA hR)
    (fnSpecAt_of_abiCallOk_gpr hStack hPre hPost hOk hA hR)

/-- Empty `MidProg` linking base case (`NoTpidr`). -/
theorem arm64ProgLinked_empty {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    (hExt : Arm64ExtSound onExit ctx ext stackOf flavor) :
    Arm64ProgLinked onExit ctx MidProg.empty ext stackOf flavor where
  extSound s cId c sig sp _ hCall hLk hSig := hExt s cId c sig sp hCall hLk hSig
  fnLower _ _ _ _ hLk := by rw [MidProg.lookup_empty] at hLk; cases hLk

/-- Incrementally add one internal function to `Arm64ProgLinked` (no manual `by_cases` dispatcher). -/
theorem arm64ProgLinked_add {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {mf : MidFn} {cc : CallConv Arm64Loc}
    (hPrev : Arm64ProgLinked onExit ctx P ext stackOf flavor)
    (hCc : ext.callConvs.lookup mf.cc = some cc)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermNoTpidrWith onExit (ext.symAddr sym) ctx envCtx cc (stackOf sym) flavor mf.abPred mf.fn) :
    Arm64ProgLinked onExit ctx (MidProg.add P sym mf) ext stackOf flavor where
  extSound s cId c sig sp hNone hCall hLk hSig := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hNone; cases hNone
    · rw [MidProg.lookup_add_ne _ _ hEq] at hNone
      exact hPrev.extSound s cId c sig sp hNone hCall hLk hSig
  fnLower s mf' c envCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hCc] at hC; cases hC; exact hLower envCtx hSym hInd hConv hEnv
    · rw [MidProg.lookup_add_ne _ _ hEq] at hLookup
      exact hPrev.fnLower s mf' c envCtx hLookup hC hSym hInd hConv hEnv

/-- Empty `MidProg` linking base case (`Tpidr`). -/
theorem arm64ProgLinkedTpidr_empty {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    (hExt : Arm64ExtSound onExit ctx ext stackOf flavor) :
    Arm64ProgLinkedTpidr onExit ctx MidProg.empty ext stackOf flavor where
  extSound s cId c sig sp _ hCall hLk hSig := hExt s cId c sig sp hCall hLk hSig
  fnLower _ _ _ _ _ _ _ hLk := by rw [MidProg.lookup_empty] at hLk; cases hLk

/-- Incrementally add one internal function to `Arm64ProgLinkedTpidr`. -/
theorem arm64ProgLinkedTpidr_add {P : MidProg} {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {mf : MidFn} {cc : CallConv Arm64Loc}
    (hPrev : Arm64ProgLinkedTpidr onExit ctx P ext stackOf flavor)
    (hCc : ext.callConvs.lookup mf.cc = some cc)
    (hLower : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig →
        envCtx.calls s cId sp → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig sp)) →
      Arm64AbiLowerSoundTermTpidrWith onExit (ext.symAddr sym) ctx' envCtx cc (stackOf sym) flavor mf.abPred mf.fn) :
    Arm64ProgLinkedTpidr onExit ctx (MidProg.add P sym mf) ext stackOf flavor where
  extSound s cId c sig sp hNone hCall hLk hSig := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hNone; cases hNone
    · rw [MidProg.lookup_add_ne _ _ hEq] at hNone
      exact hPrev.extSound s cId c sig sp hNone hCall hLk hSig
  fnLower s mf' c ctx' _ envCtx hCtx hLookup hC hSym hInd hConv hEnv := by
    by_cases hEq : s = sym
    · subst hEq; rw [MidProg.lookup_add_eq] at hLookup; cases hLookup
      rw [hCc] at hC; cases hC; exact hLower ctx' envCtx hCtx hSym hInd hConv hEnv
    · rw [MidProg.lookup_add_ne _ _ hEq] at hLookup
      exact hPrev.fnLower s mf' c ctx' envCtx hCtx hLookup hC hSym hInd hConv hEnv

/-- 1-line single-function Tier-1 (`BufReaches`, `NoTpidr`) export directly to any target V2 `CallSpec`. -/
theorem fnSpecAt_of_callSpec_funcIR_buf_noTpidr {entry : BitVec 64} {envCtx : Arm64EnvCtx} {ccId : CallConvId}
    {nArgs nRets sn stackNeed : Nat} {fn : V4Fn} {plan : Mem2RegPlan} {spec : CallSpec}
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor) (hStack : stackNeed ≤ sn)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx (aapcs64CallConv nArgs nRets 0 0 false) stackNeed flavor fn)
    (hProof : ∀ args ab, (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).pre args ⊢
      BufWitness (promoteFn fn plan) envCtx.symAddr ab 0#64 fn.entry args (initRegs plan)
        ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit entry spec :=
  fnSpecAt_of_abiCallOk_ofCallSpecExact hSigEq hStack
    (abiCallOk_of_funcIR_buf_noTpidr hValid hNil hLower (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec) hProof) hA hR

omit [SepPersistent ctx] in
/-- 1-line Tier-1 (`BufReaches`, `NoTpidr`) export directly to an `AbiSpec` using GPR lists
    (eliminating manual `readCallConvArgs` / `injection` unpacking). -/
theorem abiCallOk_of_funcIR_buf_noTpidr_gpr {entry : BitVec 64} {envCtx : Arm64EnvCtx}
    {nArgs nRets stackNeed : Nat} {fn : V4Fn} {plan : Mem2RegPlan} {abiSpec : AbiSpec}
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx (aapcs64CallConv nArgs nRets 0 0 false) stackNeed flavor fn)
    (preFn : List (BitVec 64) → SepProp) (postFn : List (BitVec 64) → List (BitVec 64) → SepProp)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ preFn (aapcs64GprVals nArgs rb))
    (hPost : ∀ rb rb' : MachineRegs, postFn (aapcs64GprVals nArgs rb) (aapcs64GprVals nRets rb') ⊢ abiSpec.post rb rb')
    (hProof : ∀ (xs : List (BitVec 64)) (ab : AllocaId → BitVec 64), xs.length = nArgs →
      preFn xs ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab 0#64 fn.entry (xs.map (Val.int .w64))
        (initRegs plan) (fun rets => matchGprList nRets rets (postFn xs)))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  let v4Spec := mkV4GprSpec 0 nArgs nRets preFn postFn
  refine abiCallOk_of_funcIR_buf_noTpidr_conseq hValid hNil hStack hLower v4Spec
    (fun rb => by dsimp only [v4Spec, mkV4GprSpec]; rw [aapcs64_match_args nArgs nRets hA rb]; exact hPre rb)
    (fun rb rb' => by
      dsimp only [v4Spec, mkV4GprSpec]; rw [aapcs64_match_args nArgs nRets hA rb, aapcs64_match_rets nArgs nRets hR rb']
      exact hPost rb rb')
    (fun args ab => ?_)
  have hUnpack : ∀ (n : Nat) (vs : List Val) (acc : List (BitVec 64)),
      (∀ xs : List (BitVec 64), xs.length = acc.length + n →
        preFn xs ⊢ BufWitness (promoteFn fn plan) envCtx.symAddr ab 0#64 fn.entry (xs.map (Val.int .w64))
          (initRegs plan) (fun rets => matchGprList nRets rets (postFn xs))) →
      matchGprList n vs (fun rest => preFn (acc ++ rest)) ⊢
        BufWitness (promoteFn fn plan) envCtx.symAddr ab 0#64 fn.entry (acc.map (Val.int .w64) ++ vs)
          (initRegs plan) (fun rets => matchGprList n vs (fun rest => matchGprList nRets rets (postFn (acc ++ rest)))) := by
    intro n; induction n with
    | zero => intro vs acc hB; cases vs with
      | nil => simp only [matchGprList, List.append_nil]; exact hB acc (by omega)
      | cons _ _ => exact pure_elim False.elim
    | succ n ih => intro vs acc hB; cases vs with
      | nil => exact pure_elim False.elim
      | cons v tl => cases v with
        | int w x =>
            cases w <;> try exact pure_elim False.elim
            dsimp only [matchGprList]
            rw [show acc.map (Val.int .w64) ++ (.int .w64 x :: tl) = (acc ++ [x]).map (Val.int .w64) ++ tl by simp]
            have h1 : (fun rest => preFn (acc ++ x :: rest)) = (fun rest => preFn ((acc ++ [x]) ++ rest)) := by funext _; simp
            have h2 : (fun rets => matchGprList n tl (fun rest => matchGprList nRets rets (postFn (acc ++ x :: rest)))) =
                (fun rets => matchGprList n tl (fun rest => matchGprList nRets rets (postFn ((acc ++ [x]) ++ rest)))) := by
              funext _; congr 1; funext _; simp
            rw [h1, h2]; exact ih tl (acc ++ [x]) (fun xs hL => hB xs (by simp at hL ⊢; omega))
        | v128 _ | bool _ => exact pure_elim False.elim
  simpa [v4Spec, mkV4GprSpec] using hUnpack nArgs args [] (fun xs hL => hProof xs ab (by simpa using hL))

/-- 1-line single-function Tier-0 (`MidProg`, `NoTpidr`) export directly to any target V2 `CallSpec`. -/
theorem fnSpecAt_of_callSpec_singleMidFn_noTpidr {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {nArgs nRets sn : Nat} {fn : V4Fn} {spec : CallSpec}
    (hExt : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor) (hStack : stackOf sym ≤ sn)
    (hLower : ∀ (envCtx : Arm64EnvCtx),
      envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig' →
        envCtx.calls s cId sp → ctx ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermNoTpidr onExit (ext.symAddr sym) ctx envCtx
        (aapcs64CallConv nArgs nRets 0 0 false) (stackOf sym) flavor fn)
    (hWp : ∀ args, (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).pre args ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := 0#64 } (fun o _ => onExit o) sym ccId args
        ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) spec :=
  fnSpecAt_of_abiCallOk_ofCallSpecExact hSigEq hStack
    (abiCallOk_of_singleMidFn_noTpidr hExt hLookup
      (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) flavor hA hR) hLower hWp) hA hR

/-- 1-line single-function Tier-0 (`MidProg`, `Tpidr`) export directly to any target V2 `CallSpec`. -/
theorem fnSpecAt_of_callSpec_singleMidFn_tpidr {ext : Arm64EnvCtx} {stackOf : SymId → Nat}
    {sym : SymId} {ccId : CallConvId} {nArgs nRets sn : Nat} {fn : V4Fn} {spec : CallSpec}
    [∀ xs, SepNoTpidr (spec.pre xs)] [∀ xs rs, SepNoTpidr (spec.post xs rs)]
    (hExt : Arm64ExtSound onExit ctx ext stackOf flavor)
    (hLookup : ext.callConvs.lookup ccId = some (aapcs64CallConv nArgs nRets 0 0 false))
    (hSigEq : spec.sig = CallSig.c nArgs nRets sn flavor) (hStack : stackOf sym ≤ sn)
    (hLower : ∀ (ctx' : SepProp) [SepPersistent ctx'] (envCtx : Arm64EnvCtx),
      (ctx' ⊢ ctx) → envCtx.symAddr = ext.symAddr → envCtx.callsInd = ext.callsInd → envCtx.callConvs = ext.callConvs →
      (∀ (s : SymId) (cId : CallConvId) (c : CallConv Arm64Loc) (sig' : CallSig) (sp : V4CallSpec SepProp),
        ext.callConvs.lookup cId = some c → callConvToCallSig? c (stackOf s) flavor = some sig' →
        envCtx.calls s cId sp → ctx' ⊢ FnSpecAt onExit (ext.symAddr s) (V4CallSpec.toCallSpec sig' sp)) →
      Arm64AbiLowerSoundTermTpidr onExit (ext.symAddr sym) ctx' envCtx
        (aapcs64CallConv nArgs nRets 0 0 false) (stackOf sym) flavor fn)
    (hWp : ∀ tp args, (V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).pre args ⊢
      wpProgCall arm64V4Arch .erased (MidProg.add MidProg.empty sym { fn, cc := ccId }) ext
        { tlsBase := tp } (fun o _ => onExit o) sym ccId args
        ((V4CallSpec.ofCallSpecExact ccId nArgs nRets spec).post args))
    (hA : nArgs ≤ 8 := by omega) (hR : nRets ≤ 8 := by omega) :
    ctx ⊢ FnSpecAt onExit (ext.symAddr sym) spec :=
  fnSpecAt_of_abiCallOk_ofCallSpecExact hSigEq hStack
    (abiCallOk_of_singleMidFn_tpidr hExt hLookup
      (callConvToCallSig?_aapcs64C nArgs nRets (stackOf sym) flavor hA hR) hLower hWp) hA hR

end MultiEntrypointBuilders

/-! ## Concrete `AtomSep.IPM` Modal Instances for AArch64 `MidProg` Goals -/

/-- Concrete `SepProp` `ElimBupd` instance for `wpProgCall arm64V4Arch` (for `ipm update`). -/
instance instElimBupdArm64WpProgCall (lm : LeakModel) (P : MidProg)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd (wpProgCall arm64V4Arch lm P ext cfg onExit sym cc args k) :=
  instElimBupdWpProgCall arm64V4Arch lm P ext cfg onExit sym cc args k

/-- Concrete `SepProp` `ElimUninit` instance for `wpProgCall arm64V4Arch` (for `ipm update` on `ptsToUninit`). -/
instance instElimUninitArm64WpProgCall (lm : LeakModel) (P : MidProg)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimUninit (wpProgCall arm64V4Arch lm P ext cfg onExit sym cc args k) :=
  instElimUninitWpProgCall arm64V4Arch lm P ext cfg onExit sym cc args k

/-- Concrete `SepProp` `ElimBupd` instance for `wpProgCallN arm64V4Arch`. -/
instance instElimBupdArm64WpProgCallN (lm : LeakModel) (P : MidProg)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat) (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd (wpProgCallN arm64V4Arch lm P ext cfg onExit d sym cc args k) :=
  instElimBupdWpProgCallN arm64V4Arch lm P ext cfg onExit d sym cc args k

/-- Concrete `SepProp` `ElimUninit` instance for `wpProgCallN arm64V4Arch`. -/
instance instElimUninitArm64WpProgCallN (lm : LeakModel) (P : MidProg)
    (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (d : Nat) (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimUninit (wpProgCallN arm64V4Arch lm P ext cfg onExit d sym cc args k) :=
  instElimUninitWpProgCallN arm64V4Arch lm P ext cfg onExit d sym cc args k

/-- Concrete `SepProp` `ElimBupd` instance for `wpOps` `.call` under `progArch arm64V4Arch`. -/
instance instElimBupdArm64WpOpsProgCall (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimBupd
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.call sym cc argVars :: rest) env k) :=
  instElimBupdWpOpsProgCall arm64V4Arch P ext cfg ab onExit sym cc argVars rest env k

/-- Concrete `SepProp` `ElimUninit` instance for `wpOps` `.call` under `progArch arm64V4Arch`. -/
instance instElimUninitArm64WpOpsProgCall (P : MidProg) (ext : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op)
    (env : List Val) (k : List Val → SepProp) :
    AtomSep.IPM.ElimUninit
      (wpOps (progArch arm64V4Arch .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.call sym cc argVars :: rest) env k) :=
  instElimUninitWpOpsProgCall arm64V4Arch P ext cfg ab onExit sym cc argVars rest env k

end ProofLib.Arm64.V5
