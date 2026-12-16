/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.MachineSemanticsCore
public import ProofLib.Core.Dfrac
public import AsmCore.Pure.Bytes
import ProofLib.Core.WorldCore
import ProofLib.Core.GenericModelCore
import ProofLib.Pure.Bytes

/-!
# ISA-Neutral Sealed OS-Portable Separation Logic & Reactive Safety (`ProofLib.Logic.GenericCore`)

- **Layer / Role**: Sealed public logic boundary (`ProofLib:Core`, zero ISA-specific and zero public
  `Iris` exports).
- **Purpose**: Wraps the ISA-neutral OS-parameterized machine camera and relational execution
  judgments (`ProofLib.Core.WorldCore`, `ProofLib.Core.GenericModelCore`, imported privately)
  behind an opaque proposition type `SepPropForCore W` (`private mk ::`), providing:
  1. Universal BI connectives, basic updates, and persistence for any `W : WorldModelFor Regs`.
  2. Universal ISA-neutral CPU assertions (`regsOwnForCore`, `tpidrOwnForCore`, `ptsToForCore`,
     `ptsToUninitForCore`, `codeAtForCore`, `StackBelowForCore`) alongside pluggable OS ownership
     (`osOwnForCore`).
  3. Sealed finite (`ReachesForCore`), partial (`ReachesOrRunsForeverForCore`), step-indexed
     (`SafeForHorizonForCore`), and reactive/non-terminating (`SafeForeverForCore`) judgments with
     unconditional lifting, coinductive loop safety (`SafeForeverForCore.coind_loop`), generic
     pure-CPU and OS-event 1-step rules, and end-to-end adequacy.
-/

set_option autoImplicit false

local stepindex Nat

namespace AtomSep

open AsmCore

/-! ## Private Iris Camera Construction Over `WorldModelFor Regs` -/

private def dfracToIrisCore : Dfrac → Iris.DFrac
  | .own q => .own ⟨q.val, q.pos⟩
  | .discarded => .discard

@[ext]
private structure DiscreteUCMRAWrap (U : DiscreteUCMRA) where
  val : U.Carrier

private instance (U : DiscreteUCMRA) : Inhabited (DiscreteUCMRAWrap U) := ⟨⟨U.unit⟩⟩
private instance (U : DiscreteUCMRA) : Iris.COFE (DiscreteUCMRAWrap U) :=
  Iris.COFE.ofDiscrete (DiscreteUCMRAWrap U)
private instance (U : DiscreteUCMRA) : Iris.OFE.Discrete (DiscreteUCMRAWrap U) := ⟨fun h => h⟩
private instance (U : DiscreteUCMRA) (x : DiscreteUCMRAWrap U) : Iris.OFE.DiscreteE x :=
  ⟨fun h => h⟩

private instance (U : DiscreteUCMRA) : Iris.CMRA (DiscreteUCMRAWrap U) :=
  Iris.CMRA.ofDiscreteTotal
    (fun x => ⟨U.core x.val⟩)
    (fun a b => ⟨U.op a.val b.val⟩)
    (fun x => U.Valid x.val)
    (fun x y z => DiscreteUCMRAWrap.ext (U.assoc x.val y.val z.val).symm)
    (fun x y => DiscreteUCMRAWrap.ext (U.comm x.val y.val))
    (fun x => DiscreteUCMRAWrap.ext (U.core_op x.val))
    (fun x => DiscreteUCMRAWrap.ext (U.core_idemp x.val))
    (fun x y hv => U.valid_op_l x.val y.val hv)
    (fun x y => by
      obtain ⟨c, hc⟩ := U.core_mono x.val (U.op x.val y.val) ⟨y.val, rfl⟩
      exact ⟨⟨c⟩, DiscreteUCMRAWrap.ext hc⟩)

private instance (U : DiscreteUCMRA) : Iris.ORA.Discrete (DiscreteUCMRAWrap U) where
  discrete_valid h := h

private instance (U : DiscreteUCMRA) : Iris.UCMRA (DiscreteUCMRAWrap U) := Iris.UORA.ofUCMRAData {
  unit := ⟨U.unit⟩
  unit_valid := U.unit_valid
  unit_left_id {x} := DiscreteUCMRAWrap.ext (U.unit_left_id x.val)
  pcore_unit := congrArg some (DiscreteUCMRAWrap.ext U.core_unit)
}

private def cpuRelViewCore {Regs V : Type} [VmMeta V] (c : CpuViewFor Regs V)
    (f : CpuFragFor Regs) : Prop :=
  CpuRelPropCore c.regs c.tpidrEl0 c.mem c.exclFails f

private def MachineViewRelForCore {Regs : Type} (W : WorldModelFor Regs) :
    Iris.ViewRel (DiscreteVal W.State) (MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR)) :=
  fun _ s f => W.stateInv s.val ∧ cpuRelViewCore (W.cpuOf s.val) f.cpu ∧ W.osRel s.val f.os.val

private instance instIsViewRelMachineForCore {Regs : Type} (W : WorldModelFor Regs) :
    Iris.IsViewRel (MachineViewRelForCore W) :=
  Iris.IsViewRel.ofMonoInc
    (mono := fun {_ a1 b1 _ a2 b2} hrel ha hb _ => by
      have ha_eq : a1 = a2 := ha
      subst ha_eq
      rcases hb with ⟨bf, hbf⟩
      have hbf_eq : b1 = b2 • bf := Iris.OFE.Discrete.discrete_0 (hbf.le (Nat.zero_le _))
      rw [hbf_eq] at hrel
      exact ⟨hrel.1, cpuRelPropCore_mono_left (f1 := b2.cpu) (f2 := bf.cpu) hrel.2.1,
        W.osRel_mono _ _ _ hrel.2.2⟩)
    (rel_validN := fun _ a b hrel =>
      MachineFragCore.validProp_of_cpu_os (cpuRelPropCore_valid hrel.2.1)
        (W.osRel_valid a.val b.os.val hrel.2.2))
    (rel_unit := fun _ => by
      obtain ⟨s0, hinv⟩ := W.stateInv_inhabited
      exact ⟨⟨s0⟩, hinv,
        cpuRelPropCore_unit (W.cpuOf s0).regs (W.cpuOf s0).tpidrEl0 (W.cpuOf s0).mem (W.cpuOf s0).exclFails,
        W.osRel_unit s0⟩)

private instance instIsViewRelDiscreteMachineForCore {Regs : Type} (W : WorldModelFor Regs) :
    Iris.IsViewRelDiscrete (MachineViewRelForCore W) where
  discrete _ _ _ h := h

private abbrev MachineURForCore {Regs : Type} (W : WorldModelFor Regs) : Type :=
  Iris.View (MachineViewRelForCore W)

private abbrev WorldURForCore {Regs : Type} (W : WorldModelFor Regs) : Type :=
  MachineURForCore W × GhostUR

private def StateInterpForCore {Regs : Type} (W : WorldModelFor Regs) (s : W.State) :
    Iris.UPred (WorldURForCore W) :=
  UPred.ownM (●V (DiscreteVal.mk s), Iris.UORA.unit)

private def machineFragWorldForCore {Regs : Type} (W : WorldModelFor Regs)
    (f : MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR)) : WorldURForCore W :=
  (◯V f, Iris.UORA.unit)

private def ownFragForCore {Regs : Type} (W : WorldModelFor Regs)
    (f : MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR)) : Iris.UPred (WorldURForCore W) :=
  UPred.ownM (machineFragWorldForCore W f)

private def ownCpuFragForCore {Regs : Type} (W : WorldModelFor Regs) (c : CpuFragFor Regs) :
    Iris.UPred (WorldURForCore W) :=
  ownFragForCore W (MachineFragCore.ofCpuOs c Iris.UORA.unit)

private def ownOsForCore {Regs : Type} (W : WorldModelFor Regs) (os : W.OsUR.Carrier) :
    Iris.UPred (WorldURForCore W) :=
  ownFragForCore W (MachineFragCore.ofCpuOs {} ⟨os⟩)

private theorem ownFragForCore_unit {Regs : Type} (W : WorldModelFor Regs) :
    ownFragForCore W Iris.UORA.unit = iprop(emp) := by
  unfold ownFragForCore machineFragWorldForCore
  have h : ((◯V (Iris.UORA.unit : MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR)),
      (Iris.UORA.unit : GhostUR)) : WorldURForCore W) = Iris.UORA.unit :=
    Prod.ext rfl rfl
  rw [h]
  exact UPred.ownM_unit'.to_eq.trans Iris.BI.true_emp.to_eq

private theorem ownFragForCore_op {Regs : Type} (W : WorldModelFor Regs)
    (f1 f2 : MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR)) :
    ownFragForCore W (f1 • f2) = iprop(ownFragForCore W f1 ∗ ownFragForCore W f2) := by
  unfold ownFragForCore machineFragWorldForCore
  have h : ((◯V (f1 • f2), (Iris.UORA.unit : GhostUR)) : WorldURForCore W) =
      ((◯V f1, (Iris.UORA.unit : GhostUR)) : WorldURForCore W) •
      ((◯V f2, (Iris.UORA.unit : GhostUR)) : WorldURForCore W) :=
    Prod.ext rfl (Iris.UORA.unit_left_id.symm)
  rw [h]
  exact (UPred.ownM_op _ _).to_eq

private theorem ownCpuFragForCore_op {Regs : Type} (W : WorldModelFor Regs)
    (c1 c2 : CpuFragFor Regs) :
    ownCpuFragForCore W (c1 • c2) = iprop(ownCpuFragForCore W c1 ∗ ownCpuFragForCore W c2) := by
  unfold ownCpuFragForCore
  have h : (MachineFragCore.ofCpuOs (c1 • c2) Iris.UORA.unit :
        MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR)) =
      (MachineFragCore.ofCpuOs c1 Iris.UORA.unit :
        MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR)) •
      (MachineFragCore.ofCpuOs c2 Iris.UORA.unit :
        MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR)) :=
    MachineFragCore.ext_cpu_os rfl (Iris.UORA.unit_left_id.symm)
  rw [h, ownFragForCore_op]

private theorem ownOsForCore_op {Regs : Type} (W : WorldModelFor Regs)
    (o1 o2 : W.OsUR.Carrier) :
    ownOsForCore W (W.OsUR.op o1 o2) = iprop(ownOsForCore W o1 ∗ ownOsForCore W o2) := by
  unfold ownOsForCore
  have h : (MachineFragCore.ofCpuOs {} ⟨W.OsUR.op o1 o2⟩ :
        MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR)) =
      (MachineFragCore.ofCpuOs {} ⟨o1⟩ :
        MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR)) •
      (MachineFragCore.ofCpuOs {} ⟨o2⟩ :
        MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR)) :=
    MachineFragCore.ext_cpu_os rfl rfl
  rw [h, ownFragForCore_op]

private theorem coreId_cpuFragCodeAtForCore {Regs : Type} (W : WorldModelFor Regs)
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    Iris.ORA.CoreId
      (machineFragWorldForCore W (MachineFragCore.ofCpuOs (cpuFragCodeAtFor addr bs) Iris.UORA.unit)) where
  core_id := by
    refine Iris.Prod.pcore_eq_some.mpr ⟨?_, Iris.UORA.pcore_unit⟩
    change some (Iris.View.mk none (MachineFragCore.coreVal
        (MachineFragCore.ofCpuOs (cpuFragCodeAtFor addr bs) Iris.UORA.unit)) : MachineURForCore W) =
      some (◯V (MachineFragCore.ofCpuOs (cpuFragCodeAtFor addr bs) Iris.UORA.unit))
    congr 1; congr 1
    refine MachineFragCore.ext_cpu_os ?_ (DiscreteUCMRAWrap.ext W.OsUR.core_unit)
    refine CpuFragFor.ext rfl rfl (funext fun _ => rfl) (funext fun a => ?_) rfl
    change Iris.ORA.core ((cpuFragCodeAtFor (Regs := Regs) addr bs).codeMem a) =
      (cpuFragCodeAtFor (Regs := Regs) addr bs).codeMem a
    cases (cpuFragCodeAtFor (Regs := Regs) addr bs).codeMem a <;> rfl

private theorem coreId_cpuFragPtsTo_discardForCore {Regs : Type} (W : WorldModelFor Regs)
    (addr : BitVec 64) (bs : List (BitVec 8)) :
    Iris.ORA.CoreId
      (machineFragWorldForCore W
        (MachineFragCore.ofCpuOs (cpuFragPtsToFor addr .discard bs) Iris.UORA.unit)) where
  core_id := by
    refine Iris.Prod.pcore_eq_some.mpr ⟨?_, Iris.UORA.pcore_unit⟩
    change some (Iris.View.mk none (MachineFragCore.coreVal
        (MachineFragCore.ofCpuOs (cpuFragPtsToFor addr .discard bs) Iris.UORA.unit)) : MachineURForCore W) =
      some (◯V (MachineFragCore.ofCpuOs (cpuFragPtsToFor addr .discard bs) Iris.UORA.unit))
    congr 1; congr 1
    refine MachineFragCore.ext_cpu_os ?_ (DiscreteUCMRAWrap.ext W.OsUR.core_unit)
    refine CpuFragFor.ext rfl rfl (funext fun a => ?_) (funext fun _ => rfl) rfl
    change Iris.ORA.core ((cpuFragPtsToFor (Regs := Regs) addr .discard bs).dataMem a) =
      (cpuFragPtsToFor (Regs := Regs) addr .discard bs).dataMem a
    simp only [cpuFragPtsToFor]
    split
    · split <;> rfl
    · split <;> rfl

private theorem coreId_cpuFragTpidr_discardForCore {Regs : Type} (W : WorldModelFor Regs)
    (tp : BitVec 64) :
    Iris.ORA.CoreId
      (machineFragWorldForCore W
        (MachineFragCore.ofCpuOs (cpuFragTpidrFor .discard tp) Iris.UORA.unit)) where
  core_id := by
    refine Iris.Prod.pcore_eq_some.mpr ⟨?_, Iris.UORA.pcore_unit⟩
    change some (Iris.View.mk none (MachineFragCore.coreVal
        (MachineFragCore.ofCpuOs (cpuFragTpidrFor .discard tp) Iris.UORA.unit)) : MachineURForCore W) =
      some (◯V (MachineFragCore.ofCpuOs (cpuFragTpidrFor .discard tp) Iris.UORA.unit))
    congr 1; congr 1
    refine MachineFragCore.ext_cpu_os ?_ (DiscreteUCMRAWrap.ext W.OsUR.core_unit)
    exact CpuFragFor.ext rfl rfl (funext fun _ => rfl) (funext fun _ => rfl) rfl

private theorem stateInterpForCore_ownFragForCore_rel {Regs : Type} (W : WorldModelFor Regs)
    (s : W.State) (f : MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR)) :
    iprop(StateInterpForCore W s ∗ ownFragForCore W f) ⊢
      ⌜W.stateInv s ∧ cpuRelViewCore (W.cpuOf s) f.cpu ∧ W.osRel s f.os.val⌝ := by
  have hcomb : iprop(StateInterpForCore W s ∗ ownFragForCore W f) =
      UPred.ownM ((Iris.ORA.op (●V (DiscreteVal.mk s) : MachineURForCore W) (◯V f),
        (Iris.UORA.unit : GhostUR)) : WorldURForCore W) := by
    unfold StateInterpForCore ownFragForCore machineFragWorldForCore
    rw [(UPred.ownM_op _ _).to_eq.symm]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  rw [hcomb]
  intro n x hx
  have hv0 : ✓{0} ((Iris.ORA.op (●V (DiscreteVal.mk s) : MachineURForCore W) (◯V f),
      (Iris.UORA.unit : GhostUR)) : WorldURForCore W) :=
    Iris.ORA.validN_of_ordN (hx.le (Nat.zero_le n))
      (Iris.ORA.validN_of_le (Nat.zero_le n) x.property)
  exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelForCore W) (n := 0)).mp hv0.1

private theorem stateInterpForCore_frame_update {Regs : Type} (W : WorldModelFor Regs)
    (s s' : W.State) (f f' : MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR))
    (hupd : ∀ bf : MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR),
      W.stateInv s →
      cpuRelViewCore (W.cpuOf s) (f.cpu • bf.cpu) →
      W.osRel s (W.OsUR.op f.os.val bf.os.val) →
      W.stateInv s' ∧
      cpuRelViewCore (W.cpuOf s') (f'.cpu • bf.cpu) ∧
      W.osRel s' (W.OsUR.op f'.os.val bf.os.val)) :
    iprop(StateInterpForCore W s ∗ ownFragForCore W f) ⊢
      |==> iprop(StateInterpForCore W s' ∗ ownFragForCore W f') := by
  have h1 : iprop(StateInterpForCore W s ∗ ownFragForCore W f) =
      UPred.ownM ((Iris.ORA.op (●V (DiscreteVal.mk s) : MachineURForCore W) (◯V f),
        (Iris.UORA.unit : GhostUR)) : WorldURForCore W) := by
    unfold StateInterpForCore ownFragForCore machineFragWorldForCore
    rw [(UPred.ownM_op _ _).to_eq.symm]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  have h2 : iprop(StateInterpForCore W s' ∗ ownFragForCore W f') =
      UPred.ownM ((Iris.ORA.op (●V (DiscreteVal.mk s') : MachineURForCore W) (◯V f'),
        (Iris.UORA.unit : GhostUR)) : WorldURForCore W) := by
    unfold StateInterpForCore ownFragForCore machineFragWorldForCore
    rw [(UPred.ownM_op _ _).to_eq.symm]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  rw [h1, h2]
  apply UPred.bupd_ownM_update
  refine Iris.Update.prod _ ?_ Iris.Update.id
  exact Iris.View.auth_one_op_frag_update (R := MachineViewRelForCore W) fun _ bf hr =>
    hupd bf hr.1 hr.2.1 hr.2.2

private theorem stateInterpForCore_cpu_update {Regs : Type} (W : WorldModelFor Regs)
    (s s' : W.State) (c c' : CpuFragFor Regs)
    (hinv : W.stateInv s → W.stateInv s')
    (hos : ∀ os, W.osRel s os → W.osRel s' os)
    (hcpu : ∀ bc : CpuFragFor Regs,
      cpuRelViewCore (W.cpuOf s) (c • bc) →
      cpuRelViewCore (W.cpuOf s') (c' • bc)) :
    iprop(StateInterpForCore W s ∗ ownCpuFragForCore W c) ⊢
      |==> iprop(StateInterpForCore W s' ∗ ownCpuFragForCore W c') := by
  refine stateInterpForCore_frame_update W s s'
    (MachineFragCore.ofCpuOs c Iris.UORA.unit) (MachineFragCore.ofCpuOs c' Iris.UORA.unit) ?_
  intro bf hinv_s hcpu_s hos_s
  refine ⟨hinv hinv_s, hcpu bf.cpu hcpu_s, ?_⟩
  change W.osRel s (W.OsUR.op W.OsUR.unit bf.os.val) at hos_s
  change W.osRel s' (W.OsUR.op W.OsUR.unit bf.os.val)
  rw [W.OsUR.unit_left_id] at hos_s ⊢
  exact hos bf.os.val hos_s

private theorem init_world_holds_core {Regs : Type} {W : WorldModelFor Regs} {s0 : W.State}
    {f0 : MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR)}
    (hinv : W.stateInv s0) (hcpu : cpuRelViewCore (W.cpuOf s0) f0.cpu)
    (hos : W.osRel s0 f0.os.val) :
    ∃ (w0 : WorldURForCore W) (hv : ✓{0} w0),
      iprop(StateInterpForCore W s0 ∗ ownFragForCore W f0) 0 ⟨w0, hv⟩ := by
  let m0 : MachineURForCore W := Iris.ORA.op (●V (DiscreteVal.mk s0) : MachineURForCore W) (◯V f0)
  let w0 : WorldURForCore W := (m0, Iris.UORA.unit)
  have hm0 : ✓{0} m0 :=
    (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelForCore W) (n := 0)).mpr ⟨hinv, hcpu, hos⟩
  have hv : ✓{0} w0 := ⟨hm0, Iris.UORA.unit_valid.validN⟩
  refine ⟨w0, hv, ?_⟩
  have hcomb : iprop(StateInterpForCore W s0 ∗ ownFragForCore W f0) = UPred.ownM w0 := by
    unfold StateInterpForCore ownFragForCore machineFragWorldForCore
    rw [(UPred.ownM_op _ _).to_eq.symm]
    exact congrArg UPred.ownM (Prod.ext rfl Iris.UORA.unit_left_id)
  rw [hcomb]
  exact Iris.ORA.ordN_refl _

private theorem add_one_add_ofNat64_core (a : BitVec 64) (n : Nat) :
    (a + 1#64) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.add_assoc, BitVec.add_comm (1#64)]
  change a + (BitVec.ofNat 64 n + BitVec.ofNat 64 1) = a + BitVec.ofNat 64 (n + 1)
  rw [← BitVec.ofNat_add]

private theorem concat_leBytes32_core (w : BitVec 32) :
    (AsmCore.leBytes32 w)[3] ++ (AsmCore.leBytes32 w)[2] ++
      (AsmCore.leBytes32 w)[1] ++ (AsmCore.leBytes32 w)[0] = w := by
  have h := AtomSep.Pure.word32OfBytesLE_leBytes32 w
  simpa [AsmCore.word32OfBytesLE, AsmCore.leBytes32] using h

private theorem cpuRelViewCore_codeAt_bytes {Regs V : Type} [VmMeta V]
    {c : CpuViewFor Regs V} {pc : BitVec 64} {codeBs : List (BitVec 8)}
    (hlen : codeBs.length ≤ 2 ^ 64)
    (hrel : cpuRelViewCore c (cpuFragCodeAtFor pc codeBs)) :
    ∀ (i : Nat) (hi : i < codeBs.length),
      c.mem.perm (pc + BitVec.ofNat 64 i) = some .rx ∧
      c.mem.read8 (pc + BitVec.ofNat 64 i) = codeBs[i]'hi := by
  intro i hi
  have hsub : ((pc + BitVec.ofNat 64 i) - pc).toNat = i := by
    rw [BitVec.add_comm pc, BitVec.add_sub_cancel]
    have hmod : i % 2 ^ 64 = i := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hlen)
    simpa [BitVec.toNat_ofNat] using hmod
  have hcode_at :
      (cpuFragCodeAtFor (Regs := Regs) pc codeBs).codeMem (pc + BitVec.ofNat 64 i) =
        some (Iris.toAgree ⟨codeBs[i]'hi⟩) := by
    simp only [cpuFragCodeAtFor, hlen, ↓reduceIte, hsub, hi, ↓reduceDIte]
  obtain ⟨b, hag, hperm, _, hread⟩ := hrel.2.2.2.1 _ _ hcode_at
  have hbeq : b = codeBs[i]'hi := by
    have hinj := Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hag)
    cases hinj; rfl
  exact ⟨hperm, hread.trans hbeq⟩

private theorem fetch32_of_code_bytes {V : Type} {mem : Mem V} {pc : BitVec 64} {word : BitVec 32}
    (hbyte : ∀ (i : Nat) (hi : i < (AsmCore.leBytes32 word).length),
      mem.perm (pc + BitVec.ofNat 64 i) = some .rx ∧
      mem.read8 (pc + BitVec.ofNat 64 i) = (AsmCore.leBytes32 word)[i]'hi) :
    mem.canExec pc 4 = true ∧ mem.read32 pc = word := by
  obtain ⟨hp0, hr0⟩ := hbyte 0 (by simp [AsmCore.leBytes32])
  obtain ⟨hp1, hr1⟩ := hbyte 1 (by simp [AsmCore.leBytes32])
  obtain ⟨hp2, hr2⟩ := hbyte 2 (by simp [AsmCore.leBytes32])
  obtain ⟨hp3, hr3⟩ := hbyte 3 (by simp [AsmCore.leBytes32])
  have ha0 : pc + BitVec.ofNat 64 0 = pc := BitVec.add_zero pc
  have ha1 : pc + BitVec.ofNat 64 1 = pc + 1#64 := rfl
  have ha2 : pc + BitVec.ofNat 64 2 = (pc + 1#64) + 1#64 := by
    rw [add_one_add_ofNat64_core pc 1]
  have ha3 : pc + BitVec.ofNat 64 3 = ((pc + 1#64) + 1#64) + 1#64 := by
    calc
      pc + BitVec.ofNat 64 3 = (pc + 1#64) + BitVec.ofNat 64 2 :=
        (add_one_add_ofNat64_core pc 2).symm
      _ = ((pc + 1#64) + 1#64) + 1#64 := (add_one_add_ofNat64_core (pc + 1#64) 1).symm
  have hcan : mem.canExec pc 4 = true := by
    simp only [Mem.canExec, Mem.allPerm]
    rw [ha0] at hp0; rw [ha1] at hp1; rw [ha2] at hp2; rw [ha3] at hp3
    simp [hp0, hp1, hp2, hp3, Perm.rx]
  have hread32 : mem.read32 pc = word := by
    simp only [Mem.read32]
    have hpc0 : pc + 0#64 = pc + BitVec.ofNat 64 0 := rfl
    have hpc1 : pc + 1#64 = pc + BitVec.ofNat 64 1 := rfl
    have hpc2 : pc + 2#64 = pc + BitVec.ofNat 64 2 := rfl
    have hpc3 : pc + 3#64 = pc + BitVec.ofNat 64 3 := rfl
    rw [hpc0, hr0, hpc1, hr1, hpc2, hr2, hpc3, hr3]
    exact concat_leBytes32_core word
  exact ⟨hcan, hread32⟩

private theorem cpuRelViewCore_codeAt_fetch32 {Regs V : Type} [VmMeta V]
    {c : CpuViewFor Regs V} {pc : BitVec 64} {word : BitVec 32}
    (hrel : cpuRelViewCore c (cpuFragCodeAtFor pc (AsmCore.leBytes32 word))) :
    c.mem.canExec pc 4 = true ∧ c.mem.read32 pc = word :=
  fetch32_of_code_bytes (cpuRelViewCore_codeAt_bytes (by simp [AsmCore.leBytes32]) hrel)

private theorem cpuRelViewCore_update_regs {Regs V : Type} [VmMeta V]
    {c : CpuViewFor Regs V} {nextPc : BitVec 64} {rb rb' : Regs} {bc : CpuFragFor Regs}
    (hrel : cpuRelViewCore c (cpuFragRegsFor rb • bc)) :
    cpuRelViewCore { c with pc := nextPc, regs := rb' } (cpuFragRegsFor rb' • bc) := by
  rcases hrel with ⟨hr, htp, hd, hc, hex⟩
  obtain ⟨hbc_none, _⟩ := exclOptRel_op_some_frame_none
    (show ExclOptRel (fun r => c.regs = r) ((cpuFragRegsFor rb).regs • bc.regs) from hr)
  refine ⟨?_, htp, hd, hc, hex⟩
  change ExclOptRel (fun r => rb' = r) (some (Iris.Excl.excl (DiscreteVal.mk rb')) • bc.regs)
  rw [hbc_none]
  exact rfl

private theorem cpuFragCodeAtFor_append {Regs : Type} (addr : BitVec 64)
    (bs1 bs2 : List (BitVec 8)) (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    (cpuFragCodeAtFor (Regs := Regs) addr (bs1 ++ bs2)) =
      cpuFragCodeAtFor addr bs1 • cpuFragCodeAtFor (addr + BitVec.ofNat 64 bs1.length) bs2 := by
  exact congrArg MachineFragCore.cpu (fragCodeAtCore_append (Regs := Regs) h)

public section

/-! ## 1. Sealed `SepPropForCore W` & BI Connectives -/

/-- ISA-neutral sealed separation-logic assertion over any pluggable `W : WorldModelFor Regs`
    (zero `Iris` exposed). -/
structure SepPropForCore {Regs : Type} (W : WorldModelFor Regs) where
  private mk ::
  private raw : Iris.UPred (WorldURForCore W)

/-- Entailment between `SepPropForCore W` assertions. -/
def EntailsForCore {Regs : Type} {W : WorldModelFor Regs} (P Q : SepPropForCore W) : Prop :=
  Iris.BI.BIBase.Entails P.raw Q.raw

/-- Propositional equality from mutual entailment. -/
theorem EntailsForCore.antisymm {Regs : Type} {W : WorldModelFor Regs} {P Q : SepPropForCore W}
    (h1 : EntailsForCore P Q) (h2 : EntailsForCore Q P) : P = Q := by
  cases P; cases Q
  exact congrArg SepPropForCore.mk (Iris.BI.BIBase.BiEntails.mk h1 h2).to_eq

theorem EntailsForCore.rfl {Regs : Type} {W : WorldModelFor Regs} {P : SepPropForCore W} :
    EntailsForCore P P :=
  Iris.BI.BIBase.Entails.refl P.raw

theorem EntailsForCore.trans {Regs : Type} {W : WorldModelFor Regs} {P Q R : SepPropForCore W}
    (h1 : EntailsForCore P Q) (h2 : EntailsForCore Q R) : EntailsForCore P R :=
  Iris.BI.BIBase.Entails.trans h1 h2

theorem EntailsForCore.of_eq {Regs : Type} {W : WorldModelFor Regs} {P Q : SepPropForCore W}
    (h : P = Q) : EntailsForCore P Q :=
  h ▸ EntailsForCore.rfl

/-- Empty spatial assertion `emp`. -/
def empForCore {Regs : Type} (W : WorldModelFor Regs) : SepPropForCore W :=
  ⟨Iris.BI.BIBase.emp⟩

/-- Pure assertion `⌜φ⌝`. -/
def pureForCore {Regs : Type} (W : WorldModelFor Regs) (φ : Prop) : SepPropForCore W :=
  ⟨Iris.BI.BIBase.pure φ⟩

/-- Separating conjunction `P ∗ Q`. -/
def sepConjForCore {Regs : Type} {W : WorldModelFor Regs} (P Q : SepPropForCore W) :
    SepPropForCore W :=
  ⟨Iris.BI.BIBase.sep P.raw Q.raw⟩

/-- Magic wand `P -∗ Q`. -/
def sepImpForCore {Regs : Type} {W : WorldModelFor Regs} (P Q : SepPropForCore W) :
    SepPropForCore W :=
  ⟨Iris.BI.BIBase.wand P.raw Q.raw⟩

/-- Intuitionistic conjunction `P ∧ Q`. -/
def sepAndForCore {Regs : Type} {W : WorldModelFor Regs} (P Q : SepPropForCore W) :
    SepPropForCore W :=
  ⟨Iris.BI.BIBase.and P.raw Q.raw⟩

/-- Intuitionistic disjunction `P ∨ Q`. -/
def sepOrForCore {Regs : Type} {W : WorldModelFor Regs} (P Q : SepPropForCore W) :
    SepPropForCore W :=
  ⟨Iris.BI.BIBase.or P.raw Q.raw⟩

/-- Existential quantification `∃ x, Φ x`. -/
def sepExistsForCore {Regs : Type} {W : WorldModelFor Regs} {α : Sort _}
    (Φ : α → SepPropForCore W) : SepPropForCore W :=
  ⟨Iris.BI.BIBase.exists (fun x => (Φ x).raw)⟩

/-- Universal quantification `∀ x, Φ x`. -/
def sepForallForCore {Regs : Type} {W : WorldModelFor Regs} {α : Sort _}
    (Φ : α → SepPropForCore W) : SepPropForCore W :=
  ⟨Iris.BI.BIBase.forall (fun x => (Φ x).raw)⟩

/-- Basic update modality `|==> P`. -/
def bupdForCore {Regs : Type} {W : WorldModelFor Regs} (P : SepPropForCore W) :
    SepPropForCore W :=
  ⟨Iris.BUpd.bupd P.raw⟩

/-- Persistence witness for a sealed `SepPropForCore W` assertion. -/
class SepPersistentForCore {Regs : Type} {W : WorldModelFor Regs} (P : SepPropForCore W) :
    Prop where
  private raw_pers : Iris.BI.Persistent P.raw

theorem sepConjForCore_comm {Regs : Type} {W : WorldModelFor Regs} (P Q : SepPropForCore W) :
    sepConjForCore P Q = sepConjForCore Q P :=
  EntailsForCore.antisymm Iris.BI.sep_symm Iris.BI.sep_symm

theorem sepConjForCore_assoc {Regs : Type} {W : WorldModelFor Regs}
    (P Q R : SepPropForCore W) :
    sepConjForCore (sepConjForCore P Q) R = sepConjForCore P (sepConjForCore Q R) :=
  EntailsForCore.antisymm Iris.BI.sep_assoc.mp Iris.BI.sep_assoc.mpr

theorem empForCore_sepConj {Regs : Type} {W : WorldModelFor Regs} (P : SepPropForCore W) :
    sepConjForCore (empForCore W) P = P :=
  EntailsForCore.antisymm Iris.BI.emp_sep.mp Iris.BI.emp_sep.mpr

theorem sepConj_empForCore {Regs : Type} {W : WorldModelFor Regs} (P : SepPropForCore W) :
    sepConjForCore P (empForCore W) = P :=
  EntailsForCore.antisymm Iris.BI.sep_emp.mp Iris.BI.sep_emp.mpr

theorem sepConjForCore_mono {Regs : Type} {W : WorldModelFor Regs}
    {P1 P2 Q1 Q2 : SepPropForCore W}
    (h1 : EntailsForCore P1 P2) (h2 : EntailsForCore Q1 Q2) :
    EntailsForCore (sepConjForCore P1 Q1) (sepConjForCore P2 Q2) :=
  Iris.BI.sep_mono h1 h2

theorem sepConjForCore_elim_left {Regs : Type} {W : WorldModelFor Regs}
    (P Q : SepPropForCore W) :
    EntailsForCore (sepConjForCore P Q) P :=
  Iris.BI.sep_elim_left

theorem sepConjForCore_elim_right {Regs : Type} {W : WorldModelFor Regs}
    (P Q : SepPropForCore W) :
    EntailsForCore (sepConjForCore P Q) Q :=
  Iris.BI.sep_elim_right

theorem pureForCore_sepConj_intro_left {Regs : Type} {W : WorldModelFor Regs}
    {φ : Prop} {P Q : SepPropForCore W}
    (hφ : φ) (h : EntailsForCore P Q) :
    EntailsForCore P (sepConjForCore (pureForCore W φ) Q) :=
  pure_sep_intro_l_gen hφ h

theorem pureForCore_sepConj_elim_left {Regs : Type} {W : WorldModelFor Regs}
    {φ : Prop} {P Q : SepPropForCore W}
    (h : φ → EntailsForCore P Q) :
    EntailsForCore (sepConjForCore (pureForCore W φ) P) Q :=
  pure_sep_elim_l_gen h

theorem sepExistsForCore_intro {Regs : Type} {W : WorldModelFor Regs} {α : Sort _}
    (Φ : α → SepPropForCore W) (x : α) :
    EntailsForCore (Φ x) (sepExistsForCore Φ) :=
  Iris.BI.exists_intro (Ψ := fun a => (Φ a).raw) x

theorem sepExistsForCore_elim {Regs : Type} {W : WorldModelFor Regs} {α : Sort _}
    {Φ : α → SepPropForCore W} {Q : SepPropForCore W}
    (h : ∀ x, EntailsForCore (Φ x) Q) :
    EntailsForCore (sepExistsForCore Φ) Q :=
  Iris.BI.exists_elim h

theorem sepExistsForCore_sepConj_left {Regs : Type} {W : WorldModelFor Regs} {α : Sort _}
    (Φ : α → SepPropForCore W) (Q : SepPropForCore W) :
    sepConjForCore (sepExistsForCore Φ) Q = sepExistsForCore (fun x => sepConjForCore (Φ x) Q) :=
  EntailsForCore.antisymm Iris.BI.sep_exists_right.mp Iris.BI.sep_exists_right.mpr

theorem sepImpForCore_intro {Regs : Type} {W : WorldModelFor Regs}
    {P Q R : SepPropForCore W}
    (h : EntailsForCore (sepConjForCore P Q) R) :
    EntailsForCore P (sepImpForCore Q R) :=
  Iris.BI.wand_intro h

theorem sepImpForCore_elim {Regs : Type} {W : WorldModelFor Regs}
    {P Q R : SepPropForCore W}
    (h : EntailsForCore P (sepImpForCore Q R)) :
    EntailsForCore (sepConjForCore P Q) R :=
  Iris.BI.wand_elim h

theorem bupdForCore_intro {Regs : Type} {W : WorldModelFor Regs} (P : SepPropForCore W) :
    EntailsForCore P (bupdForCore P) :=
  Iris.BIUpdate.intro

theorem bupdForCore_mono {Regs : Type} {W : WorldModelFor Regs}
    {P Q : SepPropForCore W} (h : EntailsForCore P Q) :
    EntailsForCore (bupdForCore P) (bupdForCore Q) :=
  Iris.BIUpdate.mono h

theorem bupdForCore_trans {Regs : Type} {W : WorldModelFor Regs} (P : SepPropForCore W) :
    EntailsForCore (bupdForCore (bupdForCore P)) (bupdForCore P) :=
  Iris.BIUpdate.trans

theorem bupdForCore_frame_right {Regs : Type} {W : WorldModelFor Regs}
    (P Q : SepPropForCore W) :
    EntailsForCore (sepConjForCore (bupdForCore P) Q) (bupdForCore (sepConjForCore P Q)) :=
  Iris.BIUpdate.frame_right

theorem persForCore_dup {Regs : Type} {W : WorldModelFor Regs} (P : SepPropForCore W)
    [hP : SepPersistentForCore P] :
    P = sepConjForCore P P :=
  letI := hP.raw_pers
  EntailsForCore.antisymm
    ((Iris.BI.and_intro (Iris.BI.persistent (P := P.raw)) .rfl).trans
      (Iris.BI.persistently_and_imp_sep.trans (Iris.BI.sep_mono_left Iris.BI.persistently_elim)))
    (Iris.BI.sep_elim_left)

instance instSepPersistentForCorePure {Regs : Type} {W : WorldModelFor Regs} {φ : Prop} :
    SepPersistentForCore (pureForCore W φ) := by
  refine ⟨?_⟩
  dsimp only [pureForCore]
  exact inferInstance

instance instSepPersistentForCoreEmp {Regs : Type} {W : WorldModelFor Regs} :
    SepPersistentForCore (empForCore W) := by
  refine ⟨?_⟩
  dsimp only [empForCore]
  exact inferInstance

instance instSepPersistentForCoreSepConj {Regs : Type} {W : WorldModelFor Regs}
    {P Q : SepPropForCore W} [hP : SepPersistentForCore P] [hQ : SepPersistentForCore Q] :
    SepPersistentForCore (sepConjForCore P Q) := by
  letI := hP.raw_pers
  letI := hQ.raw_pers
  refine ⟨?_⟩
  dsimp only [sepConjForCore]
  exact inferInstance

/-! ## 2. Universal ISA-Neutral CPU & Pluggable OS Resource Assertions -/

/-- Exclusive ownership of the architectural register bank (`rb : Regs`). -/
def regsOwnForCore {Regs : Type} (W : WorldModelFor Regs) (rb : Regs) : SepPropForCore W :=
  ⟨ownCpuFragForCore W (cpuFragRegsFor rb)⟩

/-- Fractional/persistent ownership of the thread-pointer register (`tpidrEl0`). -/
def tpidrOwnForCore {Regs : Type} (W : WorldModelFor Regs) (dq : Dfrac) (tp : BitVec 64) :
    SepPropForCore W :=
  ⟨ownCpuFragForCore W (cpuFragTpidrFor (dfracToIrisCore dq) tp)⟩

/-- Fractional/persistent ownership of initialized data bytes `[addr, addr + bs.length)`. -/
def ptsToForCore {Regs : Type} (W : WorldModelFor Regs) (addr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) : SepPropForCore W :=
  ⟨ownCpuFragForCore W (cpuFragPtsToFor addr (dfracToIrisCore dq) bs)⟩

/-- Exclusive ownership of uninitialized writable bytes `[addr, addr + len)`. -/
def ptsToUninitForCore {Regs : Type} (W : WorldModelFor Regs) (addr : BitVec 64) (len : Nat) :
    SepPropForCore W :=
  ⟨ownCpuFragForCore W (cpuFragPtsToUninitFor addr len)⟩

/-- Persistent ownership of frozen read-execute instruction bytes `[addr, addr + bs.length)`. -/
def codeAtForCore {Regs : Type} (W : WorldModelFor Regs) (addr : BitVec 64)
    (bs : List (BitVec 8)) : SepPropForCore W :=
  ⟨ownCpuFragForCore W (cpuFragCodeAtFor addr bs)⟩

/-- Pluggable OS resource ownership for any `os : W.OsUR.Carrier`. -/
def osOwnForCore {Regs : Type} (W : WorldModelFor Regs) (os : W.OsUR.Carrier) :
    SepPropForCore W :=
  ⟨ownOsForCore W os⟩

/-- Exclusive stack space of `n` uninitialized bytes immediately below `sp`. -/
def StackBelowForCore {Regs : Type} (W : WorldModelFor Regs) (sp : BitVec 64) (n : Nat) :
    SepPropForCore W :=
  sepConjForCore (pureForCore W (n ≤ sp.toNat))
    (ptsToUninitForCore W (sp - BitVec.ofNat 64 n) n)

instance instSepPersistentForCoreCodeAt {Regs : Type} {W : WorldModelFor Regs}
    {addr : BitVec 64} {bs : List (BitVec 8)} :
    SepPersistentForCore (codeAtForCore W addr bs) := by
  refine ⟨?_⟩
  haveI : Iris.ORA.CoreId
      (machineFragWorldForCore W
        (MachineFragCore.ofCpuOs (cpuFragCodeAtFor addr bs) Iris.UORA.unit)) :=
    coreId_cpuFragCodeAtForCore W addr bs
  dsimp only [codeAtForCore, ownCpuFragForCore, ownFragForCore]
  exact inferInstance

instance instSepPersistentForCorePtsToDiscarded {Regs : Type} {W : WorldModelFor Regs}
    {addr : BitVec 64} {bs : List (BitVec 8)} :
    SepPersistentForCore (ptsToForCore W addr .discarded bs) := by
  refine ⟨?_⟩
  haveI : Iris.ORA.CoreId
      (machineFragWorldForCore W
        (MachineFragCore.ofCpuOs (cpuFragPtsToFor addr .discard bs) Iris.UORA.unit)) :=
    coreId_cpuFragPtsTo_discardForCore W addr bs
  dsimp only [ptsToForCore, dfracToIrisCore, ownCpuFragForCore, ownFragForCore]
  exact inferInstance

instance instSepPersistentForCoreTpidrDiscarded {Regs : Type} {W : WorldModelFor Regs}
    {tp : BitVec 64} :
    SepPersistentForCore (tpidrOwnForCore W .discarded tp) := by
  refine ⟨?_⟩
  haveI : Iris.ORA.CoreId
      (machineFragWorldForCore W
        (MachineFragCore.ofCpuOs (cpuFragTpidrFor .discard tp) Iris.UORA.unit)) :=
    coreId_cpuFragTpidr_discardForCore W tp
  dsimp only [tpidrOwnForCore, dfracToIrisCore, ownCpuFragForCore, ownFragForCore]
  exact inferInstance

theorem osOwnForCore_op {Regs : Type} (W : WorldModelFor Regs) (o1 o2 : W.OsUR.Carrier) :
    osOwnForCore W (W.OsUR.op o1 o2) = sepConjForCore (osOwnForCore W o1) (osOwnForCore W o2) := by
  unfold osOwnForCore sepConjForCore
  exact congrArg SepPropForCore.mk (ownOsForCore_op W o1 o2)

theorem osOwnForCore_unit {Regs : Type} (W : WorldModelFor Regs) :
    osOwnForCore W W.OsUR.unit = empForCore W := by
  unfold osOwnForCore empForCore ownOsForCore
  have h : (MachineFragCore.ofCpuOs {} ⟨W.OsUR.unit⟩ :
        MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR)) = Iris.UORA.unit := rfl
  rw [h]
  exact congrArg SepPropForCore.mk (ownFragForCore_unit W)

theorem codeAtForCore_append {Regs : Type} (W : WorldModelFor Regs) (addr : BitVec 64)
    (bs1 bs2 : List (BitVec 8)) (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    codeAtForCore W addr (bs1 ++ bs2) =
      sepConjForCore (codeAtForCore W addr bs1)
        (codeAtForCore W (addr + BitVec.ofNat 64 bs1.length) bs2) := by
  have hcpu := cpuFragCodeAtFor_append (Regs := Regs) addr bs1 bs2 h
  unfold codeAtForCore sepConjForCore
  rw [hcpu]
  exact congrArg SepPropForCore.mk (ownCpuFragForCore_op W _ _)

theorem ptsToUninitForCore_zero {Regs : Type} (W : WorldModelFor Regs) (addr : BitVec 64) :
    ptsToUninitForCore W addr 0 = empForCore W := by
  have hcpu : (cpuFragPtsToUninitFor (Regs := Regs) addr 0) = {} :=
    CpuFragFor.ext rfl rfl (funext fun a => by simp [cpuFragPtsToUninitFor]) rfl rfl
  unfold ptsToUninitForCore empForCore ownCpuFragForCore
  rw [hcpu]
  exact congrArg SepPropForCore.mk (ownFragForCore_unit W)

theorem stackBelowForCore_zero {Regs : Type} (W : WorldModelFor Regs) (sp : BitVec 64) :
    StackBelowForCore W sp 0 = empForCore W := by
  unfold StackBelowForCore
  rw [ptsToUninitForCore_zero]
  exact EntailsForCore.antisymm
    (sepConjForCore_elim_right _ _)
    (pureForCore_sepConj_intro_left (Nat.zero_le _) EntailsForCore.rfl)

/-! ## 3. Sealed Execution Judgments (`ReachesForCore`, `ReachesOrRunsForeverForCore`,
    `SafeForHorizonForCore`, `SafeForeverForCore`) -/

/-- Sealed stopping reachability over any `MachineModelFor`. -/
def ReachesForCore {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    (M : MachineModelFor Regs Sem) (prefixOk : List M.Event → Prop)
    (onExit : M.Outcome → Prop) (pc : BitVec 64)
    (P : SepPropForCore M.world) (Q : BitVec 64 → SepPropForCore M.world) : Prop :=
  GenericReachesRawCore M (StateInterpForCore M.world) prefixOk onExit pc P.raw
    (fun pc' => (Q pc').raw)

/-- Sealed reactive/partial reachability over any `MachineModelFor`: either reaches `Q pc'` safely
    or runs forever maintaining `prefixOk` (and `onExit` on any terminating branch). -/
def ReachesOrRunsForeverForCore {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    (M : MachineModelFor Regs Sem) (prefixOk : List M.Event → Prop)
    (onExit : M.Outcome → Prop) (pc : BitVec 64)
    (P : SepPropForCore M.world) (Q : BitVec 64 → SepPropForCore M.world) : Prop :=
  GenericReachesOrRunsForeverRawCore M (StateInterpForCore M.world) prefixOk onExit pc P.raw
    (fun pc' => (Q pc').raw)

/-- Sealed step-indexed reactive safety for horizon `k : Nat`. -/
def SafeForHorizonForCore {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    (M : MachineModelFor Regs Sem) (prefixOk : List M.Event → Prop)
    (onExit : M.Outcome → Prop) (k : Nat) (pc : BitVec 64)
    (P : SepPropForCore M.world) : Prop :=
  Iris.BI.BIBase.Entails P.raw
    (GenericExecAtInfRawCore M (StateInterpForCore M.world) prefixOk onExit k pc)

/-- Sealed reactive/non-terminating all-horizons safety (`∀ k, SafeForHorizonForCore ... k pc P`). -/
def SafeForeverForCore {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    (M : MachineModelFor Regs Sem) (prefixOk : List M.Event → Prop)
    (onExit : M.Outcome → Prop) (pc : BitVec 64)
    (P : SepPropForCore M.world) : Prop :=
  GenericSafeForeverRawCore M (StateInterpForCore M.world) prefixOk onExit pc P.raw

theorem ReachesForCore.refl {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : SepPropForCore M.world} {Q : BitVec 64 → SepPropForCore M.world}
    (h : EntailsForCore P (Q pc)) :
    ReachesForCore M prefixOk onExit pc P Q :=
  GenericReachesRawCore.refl h

theorem ReachesForCore.conseq {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P P' : SepPropForCore M.world} {Q Q' : BitVec 64 → SepPropForCore M.world}
    (hpre : EntailsForCore P' P) (hpost : ∀ pc', EntailsForCore (Q pc') (Q' pc'))
    (h : ReachesForCore M prefixOk onExit pc P Q) :
    ReachesForCore M prefixOk onExit pc P' Q' :=
  GenericReachesRawCore.conseq hpre hpost h

theorem ReachesForCore.frame {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : SepPropForCore M.world} {Q : BitVec 64 → SepPropForCore M.world}
    (R : SepPropForCore M.world)
    (h : ReachesForCore M prefixOk onExit pc P Q) :
    ReachesForCore M prefixOk onExit pc (sepConjForCore P R)
      (fun pc' => sepConjForCore (Q pc') R) :=
  GenericReachesRawCore.frame R.raw h

theorem ReachesForCore.bind {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : SepPropForCore M.world} {Q R : BitVec 64 → SepPropForCore M.world}
    (h1 : ReachesForCore M prefixOk onExit pc P Q)
    (h2 : ∀ pc', ReachesForCore M prefixOk onExit pc' (Q pc') R) :
    ReachesForCore M prefixOk onExit pc P R :=
  GenericReachesRawCore.bind h1 h2

theorem ReachesForCore.bupd_pre {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : SepPropForCore M.world} {Q : BitVec 64 → SepPropForCore M.world}
    (h : ReachesForCore M prefixOk onExit pc P Q) :
    ReachesForCore M prefixOk onExit pc (bupdForCore P) Q :=
  GenericReachesRawCore.bupd_pre h

theorem ReachesForCore.exists_pre {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64} {α : Type}
    {P : α → SepPropForCore M.world} {Q : BitVec 64 → SepPropForCore M.world}
    (h : ∀ a, ReachesForCore M prefixOk onExit pc (P a) Q) :
    ReachesForCore M prefixOk onExit pc (sepExistsForCore P) Q :=
  GenericReachesRawCore.exists_pre h

theorem ReachesForCore.pure_pre {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64} {φ : Prop}
    {P : SepPropForCore M.world} {Q : BitVec 64 → SepPropForCore M.world}
    (h : φ → ReachesForCore M prefixOk onExit pc P Q) :
    ReachesForCore M prefixOk onExit pc (sepConjForCore (pureForCore M.world φ) P) Q :=
  GenericReachesRawCore.pure_pre h

/-- Unconditional lifting of stopping `ReachesForCore` into `ReachesOrRunsForeverForCore`. -/
theorem ReachesForCore.to_reachesOrRunsForever {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : SepPropForCore M.world} {Q : BitVec 64 → SepPropForCore M.world}
    (h : ReachesForCore M prefixOk onExit pc P Q) :
    ReachesOrRunsForeverForCore M prefixOk onExit pc P Q :=
  GenericReachesRawCore.to_reachesOrRunsForever h

theorem ReachesOrRunsForeverForCore.refl {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : SepPropForCore M.world} {Q : BitVec 64 → SepPropForCore M.world}
    (h : EntailsForCore P (Q pc)) :
    ReachesOrRunsForeverForCore M prefixOk onExit pc P Q :=
  GenericReachesOrRunsForeverRawCore.refl h

theorem ReachesOrRunsForeverForCore.conseq {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P P' : SepPropForCore M.world} {Q Q' : BitVec 64 → SepPropForCore M.world}
    (hpre : EntailsForCore P' P) (hpost : ∀ pc', EntailsForCore (Q pc') (Q' pc'))
    (h : ReachesOrRunsForeverForCore M prefixOk onExit pc P Q) :
    ReachesOrRunsForeverForCore M prefixOk onExit pc P' Q' :=
  GenericReachesOrRunsForeverRawCore.conseq hpre hpost h

theorem ReachesOrRunsForeverForCore.frame {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : SepPropForCore M.world} {Q : BitVec 64 → SepPropForCore M.world}
    (R : SepPropForCore M.world)
    (h : ReachesOrRunsForeverForCore M prefixOk onExit pc P Q) :
    ReachesOrRunsForeverForCore M prefixOk onExit pc (sepConjForCore P R)
      (fun pc' => sepConjForCore (Q pc') R) :=
  GenericReachesOrRunsForeverRawCore.frame R.raw h

theorem ReachesOrRunsForeverForCore.bind {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : SepPropForCore M.world} {Q R : BitVec 64 → SepPropForCore M.world}
    (h1 : ReachesOrRunsForeverForCore M prefixOk onExit pc P Q)
    (h2 : ∀ pc', ReachesOrRunsForeverForCore M prefixOk onExit pc' (Q pc') R) :
    ReachesOrRunsForeverForCore M prefixOk onExit pc P R :=
  GenericReachesOrRunsForeverRawCore.bind h1 h2

theorem ReachesOrRunsForeverForCore.bind_reaches {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : SepPropForCore M.world} {Q R : BitVec 64 → SepPropForCore M.world}
    (h1 : ReachesForCore M prefixOk onExit pc P Q)
    (h2 : ∀ pc', ReachesOrRunsForeverForCore M prefixOk onExit pc' (Q pc') R) :
    ReachesOrRunsForeverForCore M prefixOk onExit pc P R :=
  GenericReachesOrRunsForeverRawCore.bind_reaches h1 h2

theorem SafeForHorizonForCore.zero {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64} {P : SepPropForCore M.world} :
    SafeForHorizonForCore M prefixOk onExit 0 pc P :=
  GenericExecAtInfRawCore.zero

theorem SafeForHorizonForCore.anti_mono {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k1 k2 : Nat} {pc : BitVec 64} {P : SepPropForCore M.world}
    (hle : k1 ≤ k2) (h : SafeForHorizonForCore M prefixOk onExit k2 pc P) :
    SafeForHorizonForCore M prefixOk onExit k1 pc P :=
  Iris.BI.BIBase.Entails.trans h (GenericExecAtInfRawCore.anti_mono hle)

theorem SafeForHorizonForCore.conseq {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat} {pc : BitVec 64} {P P' : SepPropForCore M.world}
    (hpre : EntailsForCore P' P) (h : SafeForHorizonForCore M prefixOk onExit k pc P) :
    SafeForHorizonForCore M prefixOk onExit k pc P' :=
  Iris.BI.BIBase.Entails.trans hpre h

theorem SafeForHorizonForCore.exists_pre {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat} {pc : BitVec 64} {α : Type}
    {P : α → SepPropForCore M.world}
    (h : ∀ a, SafeForHorizonForCore M prefixOk onExit k pc (P a)) :
    SafeForHorizonForCore M prefixOk onExit k pc (sepExistsForCore P) :=
  Iris.BI.exists_elim h

theorem SafeForHorizonForCore.pure_pre {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat} {pc : BitVec 64} {φ : Prop}
    {P : SepPropForCore M.world}
    (h : φ → SafeForHorizonForCore M prefixOk onExit k pc P) :
    SafeForHorizonForCore M prefixOk onExit k pc (sepConjForCore (pureForCore M.world φ) P) :=
  pure_sep_elim_l_gen h

/-- Prepend any terminating `ReachesForCore` segment before a horizon-`k` continuation. -/
theorem SafeForHorizonForCore.prepend_reaches {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat} {pc : BitVec 64}
    {P : SepPropForCore M.world} {Q : BitVec 64 → SepPropForCore M.world}
    (h1 : ReachesForCore M prefixOk onExit pc P Q)
    (h2 : ∀ pc', SafeForHorizonForCore M prefixOk onExit k pc' (Q pc')) :
    SafeForHorizonForCore M prefixOk onExit k pc P := by
  have hcont : Iris.BI.BIBase.Entails (Iris.BI.BIBase.emp : Iris.UPred (WorldURForCore M.world))
      (Iris.BI.BIBase.forall fun pc' =>
        Iris.BI.BIBase.wand (Q pc').raw
          (GenericExecAtInfRawCore M (StateInterpForCore M.world) prefixOk onExit k pc')) :=
    Iris.BI.forall_intro fun pc' =>
      Iris.BI.wand_intro (Iris.BI.emp_sep.mp.trans (h2 pc'))
  exact Iris.BI.sep_emp.mpr.trans ((Iris.BI.sep_mono .rfl hcont).trans (h1.to_reachesOrRunsForever k))

theorem SafeForeverForCore.prepend_reaches {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc : BitVec 64}
    {P : SepPropForCore M.world} {Q : BitVec 64 → SepPropForCore M.world}
    (h1 : ReachesForCore M prefixOk onExit pc P Q)
    (h2 : ∀ pc', SafeForeverForCore M prefixOk onExit pc' (Q pc')) :
    SafeForeverForCore M prefixOk onExit pc P :=
  GenericSafeForeverRawCore.prepend_reaches h1 h2

/-- Sealed coinductive loop rule: if each iteration of `Inv a pc` takes at least one productive
    step (`k → k + 1`), then `SafeForeverForCore` holds for all horizons. -/
theorem SafeForeverForCore.coind_loop {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {α : Type}
    (Inv : α → BitVec 64 → SepPropForCore M.world)
    (hstep : ∀ k a pc,
      (∀ a' pc', SafeForHorizonForCore M prefixOk onExit k pc' (Inv a' pc')) →
      SafeForHorizonForCore M prefixOk onExit (k + 1) pc (Inv a pc)) :
    ∀ a pc, SafeForeverForCore M prefixOk onExit pc (Inv a pc) := by
  have hall : ∀ k a pc, SafeForHorizonForCore M prefixOk onExit k pc (Inv a pc) := by
    intro k
    induction k with
    | zero => intro a pc; exact SafeForHorizonForCore.zero
    | succ k ih => intro a pc; exact hstep k a pc ih
  intro a pc k
  exact hall k a pc

/-! ## 4. ISA-Neutral CPU & Pluggable OS Event Step Rules -/

private theorem step_code_pure_hyp_core {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc nextPc : BitVec 64}
    {codeBs : List (BitVec 8)} {rb rb' : Regs}
    (hlen : codeBs.length ≤ 2 ^ 64)
    (hstep : ∀ s : M.world.State,
      M.world.stateInv s →
      M.baseSem.isRunning s →
      (M.world.cpuOf s).pc = pc →
      (∀ (i : Nat) (hi : i < codeBs.length),
        (M.world.cpuOf s).mem.perm (pc + BitVec.ofNat 64 i) = some .rx ∧
        (M.world.cpuOf s).mem.read8 (pc + BitVec.ofNat 64 i) = codeBs[i]'hi) →
      (M.world.cpuOf s).regs = rb →
      (∃ s', M.baseSem.step s none s') ∧
      ∀ ev s', M.baseSem.step s ev s' →
        ev = none ∧
        M.baseSem.isRunning s' ∧
        M.world.stateInv s' ∧
        M.world.cpuOf s' = { M.world.cpuOf s with pc := nextPc, regs := rb' } ∧
        (∀ os, M.world.osRel s os → M.world.osRel s' os)) :
    ∀ (tr : List M.Event) (s : M.world.State),
      M.baseSem.isRunning s → (M.world.cpuOf s).pc = pc → prefixOk tr →
      iprop(StateInterpForCore M.world s ∗
        (ownCpuFragForCore M.world (cpuFragCodeAtFor pc codeBs) ∗
         ownCpuFragForCore M.world (cpuFragRegsFor rb))) ⊢
        |==> (⌜(∃ ev s', M.baseSem.step s ev s') ∧
              ∀ ev s', M.baseSem.step s ev s' →
                prefixOk (tr ++ ev.toList) ∧
                ((∃ out, M.baseSem.isTerminated s' out ∧ onExit out) ∨
                 (M.baseSem.isRunning s' ∧
                  ∃ npc, (M.world.cpuOf s').pc = npc))⌝ ∗
             (∀ ev s', ⌜M.baseSem.step s ev s' ∧ M.baseSem.isRunning s'⌝ -∗
                |==> iprop(StateInterpForCore M.world s' ∗
                  (⌜(M.world.cpuOf s').pc = nextPc⌝ ∗
                   ownCpuFragForCore M.world (cpuFragRegsFor rb'))))) := by
  intro tr s hrun hpc hpref
  rw [← ownCpuFragForCore_op]
  refine (assert_pure_l_gen (stateInterpForCore_ownFragForCore_rel M.world s _)).trans ?_
  refine pure_sep_elim_l_gen fun ⟨hinv, hcpu, _⟩ => ?_
  have hcode_rel : cpuRelViewCore (M.world.cpuOf s) (cpuFragCodeAtFor pc codeBs) :=
    cpuRelPropCore_mono_left hcpu
  have hregs_rel : cpuRelViewCore (M.world.cpuOf s) (cpuFragRegsFor rb) :=
    cpuRelPropCore_mono_left (by rwa [Iris.ORA.comm] at hcpu)
  have hbytes := cpuRelViewCore_codeAt_bytes hlen hcode_rel
  have hrb : (M.world.cpuOf s).regs = rb := hregs_rel.1
  obtain ⟨⟨s1, hs1⟩, hall⟩ := hstep s hinv hrun hpc hbytes hrb
  refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
  refine pure_sep_intro_l_gen ⟨⟨none, s1, hs1⟩, fun ev s' hs' => ?_⟩ ?_
  · obtain ⟨rfl, hrun', _, hcpu', _⟩ := hall ev s' hs'
    refine ⟨by simpa using hpref, Or.inr ⟨hrun', nextPc, by rw [hcpu']⟩⟩
  · refine Iris.BI.forall_intro fun ev => Iris.BI.forall_intro fun s' => Iris.BI.wand_intro ?_
    refine Iris.BI.sep_symm.trans (pure_sep_elim_l_gen fun ⟨hs', _⟩ => ?_)
    obtain ⟨_, _, hinv', hcpu', hos'⟩ := hall ev s' hs'
    have hdrop :
        iprop(StateInterpForCore M.world s ∗
          ownCpuFragForCore M.world (cpuFragCodeAtFor pc codeBs • cpuFragRegsFor rb)) ⊢
        iprop(StateInterpForCore M.world s ∗ ownCpuFragForCore M.world (cpuFragRegsFor rb)) := by
      rw [ownCpuFragForCore_op]
      exact Iris.BI.sep_mono .rfl sep_elim_r_gen
    refine hdrop.trans ?_
    have hupd := stateInterpForCore_cpu_update M.world s s'
      (cpuFragRegsFor rb) (cpuFragRegsFor rb')
      (fun _ => hinv') hos' (fun bc hbc => by rw [hcpu']; exact cpuRelViewCore_update_regs hbc)
    refine hupd.trans (Iris.BIUpdate.mono ?_)
    exact Iris.BI.sep_mono .rfl (pure_sep_intro_l_gen (by rw [hcpu']) .rfl)

/-- ISA-neutral pure instruction step for `ReachesForCore` over an arbitrary byte sequence
    `codeBs` at `pc`. -/
theorem ReachesForCore.step_code_pure {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc nextPc : BitVec 64}
    {codeBs : List (BitVec 8)} {rb rb' : Regs}
    {P : SepPropForCore M.world} {Q : BitVec 64 → SepPropForCore M.world}
    (hlen : codeBs.length ≤ 2 ^ 64)
    (hstep : ∀ s : M.world.State,
      M.world.stateInv s →
      M.baseSem.isRunning s →
      (M.world.cpuOf s).pc = pc →
      (∀ (i : Nat) (hi : i < codeBs.length),
        (M.world.cpuOf s).mem.perm (pc + BitVec.ofNat 64 i) = some .rx ∧
        (M.world.cpuOf s).mem.read8 (pc + BitVec.ofNat 64 i) = codeBs[i]'hi) →
      (M.world.cpuOf s).regs = rb →
      (∃ s', M.baseSem.step s none s') ∧
      ∀ ev s', M.baseSem.step s ev s' →
        ev = none ∧
        M.baseSem.isRunning s' ∧
        M.world.stateInv s' ∧
        M.world.cpuOf s' = { M.world.cpuOf s with pc := nextPc, regs := rb' } ∧
        (∀ os, M.world.osRel s os → M.world.osRel s' os))
    (hcont : ReachesForCore M prefixOk onExit nextPc
      (sepConjForCore (codeAtForCore M.world pc codeBs)
        (sepConjForCore (regsOwnForCore M.world rb') P)) Q) :
    ReachesForCore M prefixOk onExit pc
      (sepConjForCore (codeAtForCore M.world pc codeBs)
        (sepConjForCore (regsOwnForCore M.world rb) P)) Q := by
  intro onStop
  let C := (codeAtForCore M.world pc codeBs).raw
  have hdup : Iris.BI.BIBase.Entails C (Iris.BI.BIBase.sep C C) := by
    haveI : Iris.ORA.CoreId
        (machineFragWorldForCore M.world
          (MachineFragCore.ofCpuOs (cpuFragCodeAtFor pc codeBs) Iris.UORA.unit)) :=
      coreId_cpuFragCodeAtForCore M.world pc codeBs
    dsimp only [C, codeAtForCore, ownCpuFragForCore, ownFragForCore]
    exact (Iris.BI.and_intro (Iris.BI.persistent (P := UPred.ownM _)) .rfl).trans
      (Iris.BI.persistently_and_imp_sep.trans (Iris.BI.sep_mono_left Iris.BI.persistently_elim))
  have hraw := GenericExecAtRawCore.step_raw_event (M := M)
    (StateInterp := StateInterpForCore M.world)
    (prefixOk := prefixOk) (onExit := onExit) (onStop := onStop)
    (P := iprop(C ∗ ownCpuFragForCore M.world (cpuFragRegsFor rb)))
    (Q := fun npc => iprop(⌜npc = nextPc⌝ ∗ ownCpuFragForCore M.world (cpuFragRegsFor rb')))
    (step_code_pure_hyp_core hlen hstep)
  have h1 :
      iprop((C ∗ ownCpuFragForCore M.world (cpuFragRegsFor rb) ∗ P.raw) ∗
        (∀ pc', (Q pc').raw -∗
          GenericExecAtRawCore M (StateInterpForCore M.world) prefixOk onExit onStop pc')) ⊢
      iprop((C ∗ ownCpuFragForCore M.world (cpuFragRegsFor rb)) ∗
        (∀ npc, (⌜npc = nextPc⌝ ∗ ownCpuFragForCore M.world (cpuFragRegsFor rb')) -∗
          GenericExecAtRawCore M (StateInterpForCore M.world) prefixOk onExit onStop npc)) := by
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono hdup .rfl) .rfl).trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
    refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mpr .rfl).trans ?_
    refine (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_symm .rfl) .rfl).trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_assoc.mp .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine Iris.BI.sep_mono .rfl ?_
    refine Iris.BI.forall_intro fun npc => Iris.BI.wand_intro ?_
    refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_gen fun heq => ?_))
    subst heq
    have hpack :
        iprop(ownCpuFragForCore M.world (cpuFragRegsFor rb') ∗
          ((C ∗ P.raw) ∗
            (∀ pc', (Q pc').raw -∗
              GenericExecAtRawCore M (StateInterpForCore M.world) prefixOk onExit onStop pc'))) ⊢
        iprop((C ∗ ownCpuFragForCore M.world (cpuFragRegsFor rb') ∗ P.raw) ∗
          (∀ pc', (Q pc').raw -∗
            GenericExecAtRawCore M (StateInterpForCore M.world) prefixOk onExit onStop pc')) := by
      refine Iris.BI.sep_assoc.mpr.trans ?_
      refine Iris.BI.sep_mono ?_ .rfl
      refine Iris.BI.sep_symm.trans ?_
      refine Iris.BI.sep_assoc.mp.trans ?_
      exact Iris.BI.sep_mono .rfl Iris.BI.sep_symm
    exact hpack.trans (hcont onStop)
  exact h1.trans hraw

/-- ISA-neutral step-productive (`k → k + 1`) pure instruction step for `SafeForHorizonForCore`
    over an arbitrary byte sequence `codeBs` at `pc`. -/
theorem SafeForHorizonForCore.step_code_pure_succ {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat} {pc nextPc : BitVec 64}
    {codeBs : List (BitVec 8)} {rb rb' : Regs}
    {P : SepPropForCore M.world}
    (hlen : codeBs.length ≤ 2 ^ 64)
    (hstep : ∀ s : M.world.State,
      M.world.stateInv s →
      M.baseSem.isRunning s →
      (M.world.cpuOf s).pc = pc →
      (∀ (i : Nat) (hi : i < codeBs.length),
        (M.world.cpuOf s).mem.perm (pc + BitVec.ofNat 64 i) = some .rx ∧
        (M.world.cpuOf s).mem.read8 (pc + BitVec.ofNat 64 i) = codeBs[i]'hi) →
      (M.world.cpuOf s).regs = rb →
      (∃ s', M.baseSem.step s none s') ∧
      ∀ ev s', M.baseSem.step s ev s' →
        ev = none ∧
        M.baseSem.isRunning s' ∧
        M.world.stateInv s' ∧
        M.world.cpuOf s' = { M.world.cpuOf s with pc := nextPc, regs := rb' } ∧
        (∀ os, M.world.osRel s os → M.world.osRel s' os))
    (hcont : SafeForHorizonForCore M prefixOk onExit k nextPc
      (sepConjForCore (codeAtForCore M.world pc codeBs)
        (sepConjForCore (regsOwnForCore M.world rb') P))) :
    SafeForHorizonForCore M prefixOk onExit (k + 1) pc
      (sepConjForCore (codeAtForCore M.world pc codeBs)
        (sepConjForCore (regsOwnForCore M.world rb) P)) := by
  let C := (codeAtForCore M.world pc codeBs).raw
  have hdup : Iris.BI.BIBase.Entails C (Iris.BI.BIBase.sep C C) := by
    haveI : Iris.ORA.CoreId
        (machineFragWorldForCore M.world
          (MachineFragCore.ofCpuOs (cpuFragCodeAtFor pc codeBs) Iris.UORA.unit)) :=
      coreId_cpuFragCodeAtForCore M.world pc codeBs
    dsimp only [C, codeAtForCore, ownCpuFragForCore, ownFragForCore]
    exact (Iris.BI.and_intro (Iris.BI.persistent (P := UPred.ownM _)) .rfl).trans
      (Iris.BI.persistently_and_imp_sep.trans (Iris.BI.sep_mono_left Iris.BI.persistently_elim))
  have hraw := GenericExecAtInfRawCore.step_raw_event_succ (M := M)
    (StateInterp := StateInterpForCore M.world)
    (prefixOk := prefixOk) (onExit := onExit) (k := k)
    (P := iprop(C ∗ ownCpuFragForCore M.world (cpuFragRegsFor rb)))
    (Q := fun npc => iprop(⌜npc = nextPc⌝ ∗ ownCpuFragForCore M.world (cpuFragRegsFor rb')))
    (step_code_pure_hyp_core hlen hstep)
  have h1 :
      iprop(C ∗ ownCpuFragForCore M.world (cpuFragRegsFor rb) ∗ P.raw) ⊢
      iprop((C ∗ ownCpuFragForCore M.world (cpuFragRegsFor rb)) ∗
        (∀ npc, (⌜npc = nextPc⌝ ∗ ownCpuFragForCore M.world (cpuFragRegsFor rb')) -∗
          GenericExecAtInfRawCore M (StateInterpForCore M.world) prefixOk onExit k npc)) := by
    refine (Iris.BI.sep_mono hdup .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono .rfl ?_).trans Iris.BI.sep_assoc.mpr
    refine Iris.BI.sep_assoc.mpr.trans ?_
    refine (Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine Iris.BI.sep_mono .rfl ?_
    refine Iris.BI.forall_intro fun npc => Iris.BI.wand_intro ?_
    refine Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_gen fun heq => ?_))
    subst heq
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans ?_
    exact hcont
  exact h1.trans hraw

/-- Specialization of `ReachesForCore.step_code_pure` for 32-bit fixed-width instructions
    (`AsmCore.leBytes32 word`), handing `canExec pc 4 = true` and `read32 pc = word` to `hstep`. -/
theorem ReachesForCore.step_code32_pure {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {pc nextPc : BitVec 64}
    {word : BitVec 32} {rb rb' : Regs}
    {P : SepPropForCore M.world} {Q : BitVec 64 → SepPropForCore M.world}
    (hstep : ∀ s : M.world.State,
      M.world.stateInv s →
      M.baseSem.isRunning s →
      (M.world.cpuOf s).pc = pc →
      (M.world.cpuOf s).mem.canExec pc 4 = true →
      (M.world.cpuOf s).mem.read32 pc = word →
      (M.world.cpuOf s).regs = rb →
      (∃ s', M.baseSem.step s none s') ∧
      ∀ ev s', M.baseSem.step s ev s' →
        ev = none ∧
        M.baseSem.isRunning s' ∧
        M.world.stateInv s' ∧
        M.world.cpuOf s' = { M.world.cpuOf s with pc := nextPc, regs := rb' } ∧
        (∀ os, M.world.osRel s os → M.world.osRel s' os))
    (hcont : ReachesForCore M prefixOk onExit nextPc
      (sepConjForCore (codeAtForCore M.world pc (AsmCore.leBytes32 word))
        (sepConjForCore (regsOwnForCore M.world rb') P)) Q) :
    ReachesForCore M prefixOk onExit pc
      (sepConjForCore (codeAtForCore M.world pc (AsmCore.leBytes32 word))
        (sepConjForCore (regsOwnForCore M.world rb) P)) Q := by
  refine ReachesForCore.step_code_pure (by simp [AsmCore.leBytes32]) (fun s hinv hrun hpc hbytes hrb => ?_) hcont
  obtain ⟨hcan, hread32⟩ := fetch32_of_code_bytes hbytes
  exact hstep s hinv hrun hpc hcan hread32 hrb

/-- Specialization of `SafeForHorizonForCore.step_code_pure_succ` for 32-bit fixed-width
    instructions (`AsmCore.leBytes32 word`). -/
theorem SafeForHorizonForCore.step_code32_pure_succ {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat} {pc nextPc : BitVec 64}
    {word : BitVec 32} {rb rb' : Regs}
    {P : SepPropForCore M.world}
    (hstep : ∀ s : M.world.State,
      M.world.stateInv s →
      M.baseSem.isRunning s →
      (M.world.cpuOf s).pc = pc →
      (M.world.cpuOf s).mem.canExec pc 4 = true →
      (M.world.cpuOf s).mem.read32 pc = word →
      (M.world.cpuOf s).regs = rb →
      (∃ s', M.baseSem.step s none s') ∧
      ∀ ev s', M.baseSem.step s ev s' →
        ev = none ∧
        M.baseSem.isRunning s' ∧
        M.world.stateInv s' ∧
        M.world.cpuOf s' = { M.world.cpuOf s with pc := nextPc, regs := rb' } ∧
        (∀ os, M.world.osRel s os → M.world.osRel s' os))
    (hcont : SafeForHorizonForCore M prefixOk onExit k nextPc
      (sepConjForCore (codeAtForCore M.world pc (AsmCore.leBytes32 word))
        (sepConjForCore (regsOwnForCore M.world rb') P))) :
    SafeForHorizonForCore M prefixOk onExit (k + 1) pc
      (sepConjForCore (codeAtForCore M.world pc (AsmCore.leBytes32 word))
        (sepConjForCore (regsOwnForCore M.world rb) P)) := by
  refine SafeForHorizonForCore.step_code_pure_succ (by simp [AsmCore.leBytes32])
    (fun s hinv hrun hpc hbytes hrb => ?_) hcont
  obtain ⟨hcan, hread32⟩ := fetch32_of_code_bytes hbytes
  exact hstep s hinv hrun hpc hcan hread32 hrb

/-- Pluggable OS / MMIO / hypercall / interrupt 1-step transition rule for `SafeForHorizonForCore`
    (`k → k + 1`), updating `(rb, os) ↦ (rb', os')` while framing all untouched `CpuFragFor`
    and `M.world.OsUR` resources and checking `prefixOk (tr ++ ev.toList)` across all
    non-deterministic successors `M.baseSem.step s ev s'`. -/
theorem SafeForHorizonForCore.step_os_event_succ {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat} {pc : BitVec 64}
    {rb : Regs} {os : M.world.OsUR.Carrier}
    {P : SepPropForCore M.world}
    {Q : BitVec 64 → Regs → M.world.OsUR.Carrier → Prop}
    (hstep : ∀ (tr : List M.Event) (s : M.world.State),
      M.world.stateInv s →
      M.baseSem.isRunning s →
      (M.world.cpuOf s).pc = pc →
      (M.world.cpuOf s).regs = rb →
      M.world.osRel s os →
      prefixOk tr →
      (∃ ev s', M.baseSem.step s ev s') ∧
      ∀ ev s', M.baseSem.step s ev s' →
        prefixOk (tr ++ ev.toList) ∧
        ((∃ out, M.baseSem.isTerminated s' out ∧ onExit out) ∨
         (M.baseSem.isRunning s' ∧
          M.world.stateInv s' ∧
          (M.world.cpuOf s').mem = (M.world.cpuOf s).mem ∧
          (M.world.cpuOf s').tpidrEl0 = (M.world.cpuOf s).tpidrEl0 ∧
          (M.world.cpuOf s').exclFails = (M.world.cpuOf s).exclFails ∧
          ∃ os', Q (M.world.cpuOf s').pc (M.world.cpuOf s').regs os' ∧
            ∀ bos, M.world.osRel s (M.world.OsUR.op os bos) →
                   M.world.osRel s' (M.world.OsUR.op os' bos))))
    (hcont : ∀ pc' rb' os', Q pc' rb' os' →
      SafeForHorizonForCore M prefixOk onExit k pc'
        (sepConjForCore (regsOwnForCore M.world rb') (sepConjForCore (osOwnForCore M.world os') P))) :
    SafeForHorizonForCore M prefixOk onExit (k + 1) pc
      (sepConjForCore (regsOwnForCore M.world rb) (sepConjForCore (osOwnForCore M.world os) P)) := by
  let Qraw : BitVec 64 → Iris.UPred (WorldURForCore M.world) := fun pc' =>
    Iris.BI.BIBase.exists fun rb' => Iris.BI.BIBase.exists fun os' =>
      Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (Q pc' rb' os'))
        (Iris.BI.BIBase.sep (ownCpuFragForCore M.world (cpuFragRegsFor rb'))
          (ownOsForCore M.world os'))
  have hraw_step : ∀ (tr : List M.Event) (s : M.world.State),
      M.baseSem.isRunning s → (M.world.cpuOf s).pc = pc → prefixOk tr →
      Iris.BI.BIBase.Entails
        (Iris.BI.BIBase.sep (StateInterpForCore M.world s)
          (Iris.BI.BIBase.sep (ownCpuFragForCore M.world (cpuFragRegsFor rb))
            (ownOsForCore M.world os)))
        (Iris.BUpd.bupd (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.pure
            ((∃ ev s', M.baseSem.step s ev s') ∧
              ∀ ev s', M.baseSem.step s ev s' →
                prefixOk (tr ++ ev.toList) ∧
                ((∃ out, M.baseSem.isTerminated s' out ∧ onExit out) ∨
                 (M.baseSem.isRunning s' ∧ ∃ nextPc, (M.world.cpuOf s').pc = nextPc))))
          (Iris.BI.BIBase.forall fun ev => Iris.BI.BIBase.forall fun s' =>
            Iris.BI.BIBase.wand
              (Iris.BI.BIBase.pure (M.baseSem.step s ev s' ∧ M.baseSem.isRunning s'))
              (Iris.BUpd.bupd (Iris.BI.BIBase.sep (StateInterpForCore M.world s')
                (Qraw (M.world.cpuOf s').pc)))))) := by
    intro tr s hrun hpc hpref
    have hcomb :
        Iris.BI.BIBase.sep (ownCpuFragForCore M.world (cpuFragRegsFor rb))
          (ownOsForCore M.world os) =
        ownFragForCore M.world (MachineFragCore.ofCpuOs (cpuFragRegsFor rb) ⟨os⟩) := by
      unfold ownCpuFragForCore ownOsForCore
      rw [← ownFragForCore_op]
      congr 1
      exact MachineFragCore.ext_cpu_os
        (by change cpuFragRegsFor rb • ({} : CpuFragFor Regs) = cpuFragRegsFor rb
            exact Iris.ORA.comm.trans Iris.UORA.unit_left_id)
        (by change (Iris.UORA.unit : DiscreteUCMRAWrap M.world.OsUR) •
              DiscreteUCMRAWrap.mk os = DiscreteUCMRAWrap.mk os
            exact Iris.UORA.unit_left_id)
    rw [hcomb]
    refine (assert_pure_l_gen (stateInterpForCore_ownFragForCore_rel M.world s _)).trans ?_
    refine pure_sep_elim_l_gen fun ⟨hinv, hcpu, hos⟩ => ?_
    have hrb : (M.world.cpuOf s).regs = rb := hcpu.1
    obtain ⟨hprog, hall⟩ := hstep tr s hinv hrun hpc hrb hos hpref
    have hprog_all : (∃ ev s', M.baseSem.step s ev s') ∧
        ∀ ev s', M.baseSem.step s ev s' →
          prefixOk (tr ++ ev.toList) ∧
          ((∃ out, M.baseSem.isTerminated s' out ∧ onExit out) ∨
           (M.baseSem.isRunning s' ∧ ∃ nextPc, (M.world.cpuOf s').pc = nextPc)) := by
      refine ⟨hprog, fun ev s' hs' => ?_⟩
      obtain ⟨hpref', hcase⟩ := hall ev s' hs'
      refine ⟨hpref', ?_⟩
      rcases hcase with hex | ⟨hrun', _⟩
      · exact Or.inl hex
      · exact Or.inr ⟨hrun', (M.world.cpuOf s').pc, rfl⟩
    refine (pure_sep_intro_l_gen hprog_all ?_).trans Iris.BIUpdate.intro
    refine Iris.BI.forall_intro fun ev => Iris.BI.forall_intro fun s' => Iris.BI.wand_intro ?_
    refine Iris.BI.sep_symm.trans (pure_sep_elim_l_gen fun ⟨hs', hrun'⟩ => ?_)
    obtain ⟨_, hcase⟩ := hall ev s' hs'
    rcases hcase with ⟨out, hterm, _⟩ | ⟨_, hinv', hmem', htp', hexcl', os', hq', hos_upd⟩
    · exact False.elim (M.baseSem.running_not_terminated _ _ hrun' hterm)
    · have hupd := stateInterpForCore_frame_update M.world s s'
        (MachineFragCore.ofCpuOs (cpuFragRegsFor rb) ⟨os⟩)
        (MachineFragCore.ofCpuOs (cpuFragRegsFor (M.world.cpuOf s').regs) ⟨os'⟩)
        (fun bf _ hcpu_bf hos_bf => by
          refine ⟨hinv', ?_, hos_upd bf.os.val hos_bf⟩
          rcases hcpu_bf with ⟨hr, htp_bf, hd, hc, hex⟩
          obtain ⟨hbc_none, _⟩ := exclOptRel_op_some_frame_none
            (show ExclOptRel (fun r => (M.world.cpuOf s).regs = r)
              ((cpuFragRegsFor rb).regs • bf.cpu.regs) from hr)
          refine ⟨?_, by rw [htp']; exact htp_bf, by rw [hmem']; exact hd,
                  by rw [hmem']; exact hc, by rw [hexcl']; exact hex⟩
          change ExclOptRel (fun r => (M.world.cpuOf s').regs = r)
            (some (Iris.Excl.excl ⟨(M.world.cpuOf s').regs⟩) • bf.cpu.regs)
          rw [hbc_none]; rfl)
      refine hupd.trans (Iris.BIUpdate.mono ?_)
      refine Iris.BI.sep_mono .rfl ?_
      have hsplit :
          ownFragForCore M.world
            (MachineFragCore.ofCpuOs (cpuFragRegsFor (M.world.cpuOf s').regs) ⟨os'⟩) =
          Iris.BI.BIBase.sep (ownCpuFragForCore M.world (cpuFragRegsFor (M.world.cpuOf s').regs))
            (ownOsForCore M.world os') := by
        unfold ownCpuFragForCore ownOsForCore
        rw [← ownFragForCore_op]
        congr 1
        exact MachineFragCore.ext_cpu_os
          (by change cpuFragRegsFor (M.world.cpuOf s').regs =
                cpuFragRegsFor (M.world.cpuOf s').regs • ({} : CpuFragFor Regs)
              exact (Iris.ORA.comm.trans Iris.UORA.unit_left_id).symm)
          (by change (DiscreteUCMRAWrap.mk os' : DiscreteUCMRAWrap M.world.OsUR) =
                (Iris.UORA.unit : DiscreteUCMRAWrap M.world.OsUR) • DiscreteUCMRAWrap.mk os'
              exact Iris.UORA.unit_left_id.symm)
      rw [hsplit]
      refine (pure_sep_intro_l_gen hq' .rfl).trans ?_
      refine (Iris.BI.exists_intro (Ψ := fun os'' =>
        Iris.BI.BIBase.sep
          (Iris.BI.BIBase.pure (Q (M.world.cpuOf s').pc (M.world.cpuOf s').regs os''))
          (Iris.BI.BIBase.sep (ownCpuFragForCore M.world (cpuFragRegsFor (M.world.cpuOf s').regs))
            (ownOsForCore M.world os''))) os').trans ?_
      exact Iris.BI.exists_intro (Ψ := fun rb'' => Iris.BI.BIBase.exists fun os'' =>
        Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (Q (M.world.cpuOf s').pc rb'' os''))
          (Iris.BI.BIBase.sep (ownCpuFragForCore M.world (cpuFragRegsFor rb''))
            (ownOsForCore M.world os''))) (M.world.cpuOf s').regs
  have hcont_raw :
      Iris.BI.BIBase.Entails P.raw
        (Iris.BI.BIBase.forall fun nextPc =>
          Iris.BI.BIBase.wand (Qraw nextPc)
            (GenericExecAtInfRawCore M (StateInterpForCore M.world) prefixOk onExit k nextPc)) := by
    refine Iris.BI.forall_intro fun nextPc => Iris.BI.wand_intro ?_
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_exists_right.mp.trans (Iris.BI.exists_elim fun rb' => ?_)
    refine Iris.BI.sep_exists_right.mp.trans (Iris.BI.exists_elim fun os' => ?_)
    refine Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_gen fun hq => ?_)
    exact Iris.BI.sep_assoc.mp.trans (hcont nextPc rb' os' hq)
  exact (Iris.BI.sep_assoc.mpr.trans (Iris.BI.sep_mono .rfl hcont_raw)).trans
    (GenericExecAtInfRawCore.step_raw_event_succ hraw_step)

/-- Code-bearing OS / MMIO / syscall / hypercall 1-step transition rule for
    `SafeForHorizonForCore` (`k → k + 1`): carries `codeAtForCore pc (leBytes32 word)` in the
    precondition, hands `canExec pc 4 = true` and `read32 pc = word` to `hstep`, and preserves
    `codeAtForCore` into the continuation `hcont`. -/
theorem SafeForHorizonForCore.step_code_os_event_succ {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {k : Nat} {pc : BitVec 64} {word : BitVec 32}
    {rb : Regs} {os : M.world.OsUR.Carrier}
    {P : SepPropForCore M.world}
    {Q : BitVec 64 → Regs → M.world.OsUR.Carrier → Prop}
    (hstep : ∀ (tr : List M.Event) (s : M.world.State),
      M.world.stateInv s →
      M.baseSem.isRunning s →
      (M.world.cpuOf s).pc = pc →
      (M.world.cpuOf s).mem.canExec pc 4 = true →
      (M.world.cpuOf s).mem.read32 pc = word →
      (M.world.cpuOf s).regs = rb →
      M.world.osRel s os →
      prefixOk tr →
      (∃ ev s', M.baseSem.step s ev s') ∧
      ∀ ev s', M.baseSem.step s ev s' →
        prefixOk (tr ++ ev.toList) ∧
        ((∃ out, M.baseSem.isTerminated s' out ∧ onExit out) ∨
         (M.baseSem.isRunning s' ∧
          M.world.stateInv s' ∧
          (M.world.cpuOf s').mem = (M.world.cpuOf s).mem ∧
          (M.world.cpuOf s').tpidrEl0 = (M.world.cpuOf s).tpidrEl0 ∧
          (M.world.cpuOf s').exclFails = (M.world.cpuOf s).exclFails ∧
          ∃ os', Q (M.world.cpuOf s').pc (M.world.cpuOf s').regs os' ∧
            ∀ bos, M.world.osRel s (M.world.OsUR.op os bos) →
                   M.world.osRel s' (M.world.OsUR.op os' bos))))
    (hcont : ∀ pc' rb' os', Q pc' rb' os' →
      SafeForHorizonForCore M prefixOk onExit k pc'
        (sepConjForCore (codeAtForCore M.world pc (AsmCore.leBytes32 word))
          (sepConjForCore (regsOwnForCore M.world rb')
            (sepConjForCore (osOwnForCore M.world os') P)))) :
    SafeForHorizonForCore M prefixOk onExit (k + 1) pc
      (sepConjForCore (codeAtForCore M.world pc (AsmCore.leBytes32 word))
        (sepConjForCore (regsOwnForCore M.world rb)
          (sepConjForCore (osOwnForCore M.world os) P))) := by
  let Qraw : BitVec 64 → Iris.UPred (WorldURForCore M.world) := fun pc' =>
    Iris.BI.BIBase.exists fun rb' => Iris.BI.BIBase.exists fun os' =>
      Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (Q pc' rb' os'))
        (Iris.BI.BIBase.sep (ownCpuFragForCore M.world (cpuFragCodeAtFor pc (AsmCore.leBytes32 word)))
          (Iris.BI.BIBase.sep (ownCpuFragForCore M.world (cpuFragRegsFor rb'))
            (ownOsForCore M.world os')))
  let fIn : MachineFragCore Regs (DiscreteUCMRAWrap M.world.OsUR) :=
    MachineFragCore.ofCpuOs (cpuFragCodeAtFor pc (AsmCore.leBytes32 word) • cpuFragRegsFor rb) ⟨os⟩
  have hcomb_in :
      Iris.BI.BIBase.sep (ownCpuFragForCore M.world (cpuFragCodeAtFor pc (AsmCore.leBytes32 word)))
        (Iris.BI.BIBase.sep (ownCpuFragForCore M.world (cpuFragRegsFor rb))
          (ownOsForCore M.world os)) =
      ownFragForCore M.world fIn := by
    unfold ownCpuFragForCore ownOsForCore
    rw [← ownFragForCore_op, ← ownFragForCore_op]
    congr 1
    exact MachineFragCore.ext_cpu_os
      (by change cpuFragCodeAtFor pc (AsmCore.leBytes32 word) •
            (cpuFragRegsFor rb • ({} : CpuFragFor Regs)) =
            cpuFragCodeAtFor pc (AsmCore.leBytes32 word) • cpuFragRegsFor rb
          rw [show ({} : CpuFragFor Regs) = Iris.UORA.unit from rfl,
              Iris.ORA.comm (x := cpuFragRegsFor rb), Iris.UORA.unit_left_id])
      (by change (Iris.UORA.unit : DiscreteUCMRAWrap M.world.OsUR) •
            ((Iris.UORA.unit : DiscreteUCMRAWrap M.world.OsUR) • DiscreteUCMRAWrap.mk os) =
              DiscreteUCMRAWrap.mk os
          rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id])
  have hraw_step : ∀ (tr : List M.Event) (s : M.world.State),
      M.baseSem.isRunning s → (M.world.cpuOf s).pc = pc → prefixOk tr →
      Iris.BI.BIBase.Entails
        (Iris.BI.BIBase.sep (StateInterpForCore M.world s) (ownFragForCore M.world fIn))
        (Iris.BUpd.bupd (Iris.BI.BIBase.sep
          (Iris.BI.BIBase.pure
            ((∃ ev s', M.baseSem.step s ev s') ∧
              ∀ ev s', M.baseSem.step s ev s' →
                prefixOk (tr ++ ev.toList) ∧
                ((∃ out, M.baseSem.isTerminated s' out ∧ onExit out) ∨
                 (M.baseSem.isRunning s' ∧ ∃ nextPc, (M.world.cpuOf s').pc = nextPc))))
          (Iris.BI.BIBase.forall fun ev => Iris.BI.BIBase.forall fun s' =>
            Iris.BI.BIBase.wand
              (Iris.BI.BIBase.pure (M.baseSem.step s ev s' ∧ M.baseSem.isRunning s'))
              (Iris.BUpd.bupd (Iris.BI.BIBase.sep (StateInterpForCore M.world s')
                (Qraw (M.world.cpuOf s').pc)))))) := by
    intro tr s hrun hpc hpref
    refine (assert_pure_l_gen (stateInterpForCore_ownFragForCore_rel M.world s fIn)).trans ?_
    refine pure_sep_elim_l_gen fun ⟨hinv, hcpu, hos⟩ => ?_
    have hcode_rel : cpuRelViewCore (M.world.cpuOf s) (cpuFragCodeAtFor pc (AsmCore.leBytes32 word)) :=
      cpuRelPropCore_mono_left hcpu
    obtain ⟨hcan, hread⟩ := cpuRelViewCore_codeAt_fetch32 hcode_rel
    have hregs_rel : cpuRelViewCore (M.world.cpuOf s) (cpuFragRegsFor rb) := by
      have hcpu0 : cpuRelViewCore (M.world.cpuOf s)
          (cpuFragCodeAtFor pc (AsmCore.leBytes32 word) • cpuFragRegsFor rb) := hcpu
      have hcpu' : cpuRelViewCore (M.world.cpuOf s)
          (cpuFragRegsFor rb • cpuFragCodeAtFor pc (AsmCore.leBytes32 word)) := by
        rwa [Iris.ORA.comm] at hcpu0
      exact cpuRelPropCore_mono_left hcpu'
    have hrb : (M.world.cpuOf s).regs = rb := hregs_rel.1
    obtain ⟨hprog, hall⟩ := hstep tr s hinv hrun hpc hcan hread hrb hos hpref
    have hprog_all : (∃ ev s', M.baseSem.step s ev s') ∧
        ∀ ev s', M.baseSem.step s ev s' →
          prefixOk (tr ++ ev.toList) ∧
          ((∃ out, M.baseSem.isTerminated s' out ∧ onExit out) ∨
           (M.baseSem.isRunning s' ∧ ∃ nextPc, (M.world.cpuOf s').pc = nextPc)) := by
      refine ⟨hprog, fun ev s' hs' => ?_⟩
      obtain ⟨hpref', hcase⟩ := hall ev s' hs'
      refine ⟨hpref', ?_⟩
      rcases hcase with hex | ⟨hrun', _⟩
      · exact Or.inl hex
      · exact Or.inr ⟨hrun', (M.world.cpuOf s').pc, rfl⟩
    refine (pure_sep_intro_l_gen hprog_all ?_).trans Iris.BIUpdate.intro
    refine Iris.BI.forall_intro fun ev => Iris.BI.forall_intro fun s' => Iris.BI.wand_intro ?_
    refine Iris.BI.sep_symm.trans (pure_sep_elim_l_gen fun ⟨hs', hrun'⟩ => ?_)
    obtain ⟨_, hcase⟩ := hall ev s' hs'
    rcases hcase with ⟨out, hterm, _⟩ | ⟨_, hinv', hmem', htp', hexcl', os', hq', hos_upd⟩
    · exact False.elim (M.baseSem.running_not_terminated _ _ hrun' hterm)
    · let fOut : MachineFragCore Regs (DiscreteUCMRAWrap M.world.OsUR) :=
        MachineFragCore.ofCpuOs
          (cpuFragCodeAtFor pc (AsmCore.leBytes32 word) • cpuFragRegsFor (M.world.cpuOf s').regs)
          ⟨os'⟩
      have hupd := stateInterpForCore_frame_update M.world s s' fIn fOut
        (fun bf _ hcpu_bf hos_bf => by
          refine ⟨hinv', ?_, hos_upd bf.os.val hos_bf⟩
          rcases hcpu_bf with ⟨hr, htp_bf, hd, hc, hex⟩
          have hr' : ExclOptRel (fun r => (M.world.cpuOf s).regs = r)
              ((cpuFragRegsFor rb).regs • bf.cpu.regs) := by
            change ExclOptRel (fun r => (M.world.cpuOf s).regs = r)
              ((none • (cpuFragRegsFor rb).regs) • bf.cpu.regs) at hr
            exact hr
          obtain ⟨hbc_none, _⟩ := exclOptRel_op_some_frame_none hr'
          refine ⟨?_, by rw [htp']; exact htp_bf, by rw [hmem']; exact hd,
                  by rw [hmem']; exact hc, by rw [hexcl']; exact hex⟩
          change ExclOptRel (fun r => (M.world.cpuOf s').regs = r)
            (((none : Option (Iris.Excl (DiscreteVal Regs))) •
              some (Iris.Excl.excl ⟨(M.world.cpuOf s').regs⟩)) • bf.cpu.regs)
          rw [hbc_none]; rfl)
      refine hupd.trans (Iris.BIUpdate.mono ?_)
      refine Iris.BI.sep_mono .rfl ?_
      have hsplit :
          ownFragForCore M.world fOut =
          Iris.BI.BIBase.sep
            (ownCpuFragForCore M.world (cpuFragCodeAtFor pc (AsmCore.leBytes32 word)))
            (Iris.BI.BIBase.sep
              (ownCpuFragForCore M.world (cpuFragRegsFor (M.world.cpuOf s').regs))
              (ownOsForCore M.world os')) := by
        unfold ownCpuFragForCore ownOsForCore
        rw [← ownFragForCore_op, ← ownFragForCore_op]
        congr 1
        exact MachineFragCore.ext_cpu_os
          (by change cpuFragCodeAtFor pc (AsmCore.leBytes32 word) •
                cpuFragRegsFor (M.world.cpuOf s').regs =
                cpuFragCodeAtFor pc (AsmCore.leBytes32 word) •
                  (cpuFragRegsFor (M.world.cpuOf s').regs • ({} : CpuFragFor Regs))
              rw [show ({} : CpuFragFor Regs) = Iris.UORA.unit from rfl,
                  Iris.ORA.comm (x := cpuFragRegsFor (M.world.cpuOf s').regs),
                  Iris.UORA.unit_left_id])
          (by change (DiscreteUCMRAWrap.mk os' : DiscreteUCMRAWrap M.world.OsUR) =
                (Iris.UORA.unit : DiscreteUCMRAWrap M.world.OsUR) •
                  ((Iris.UORA.unit : DiscreteUCMRAWrap M.world.OsUR) • DiscreteUCMRAWrap.mk os')
              rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id])
      rw [hsplit]
      refine (pure_sep_intro_l_gen hq' .rfl).trans ?_
      refine (Iris.BI.exists_intro (Ψ := fun os'' =>
        Iris.BI.BIBase.sep
          (Iris.BI.BIBase.pure (Q (M.world.cpuOf s').pc (M.world.cpuOf s').regs os''))
          (Iris.BI.BIBase.sep
            (ownCpuFragForCore M.world (cpuFragCodeAtFor pc (AsmCore.leBytes32 word)))
            (Iris.BI.BIBase.sep
              (ownCpuFragForCore M.world (cpuFragRegsFor (M.world.cpuOf s').regs))
              (ownOsForCore M.world os'')))) os').trans ?_
      exact Iris.BI.exists_intro (Ψ := fun rb'' => Iris.BI.BIBase.exists fun os'' =>
        Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (Q (M.world.cpuOf s').pc rb'' os''))
          (Iris.BI.BIBase.sep
            (ownCpuFragForCore M.world (cpuFragCodeAtFor pc (AsmCore.leBytes32 word)))
            (Iris.BI.BIBase.sep (ownCpuFragForCore M.world (cpuFragRegsFor rb''))
              (ownOsForCore M.world os'')))) (M.world.cpuOf s').regs
  have hcont_raw :
      Iris.BI.BIBase.Entails P.raw
        (Iris.BI.BIBase.forall fun nextPc =>
          Iris.BI.BIBase.wand (Qraw nextPc)
            (GenericExecAtInfRawCore M (StateInterpForCore M.world) prefixOk onExit k nextPc)) := by
    refine Iris.BI.forall_intro fun nextPc => Iris.BI.wand_intro ?_
    refine Iris.BI.sep_symm.trans ?_
    refine Iris.BI.sep_exists_right.mp.trans (Iris.BI.exists_elim fun rb' => ?_)
    refine Iris.BI.sep_exists_right.mp.trans (Iris.BI.exists_elim fun os' => ?_)
    refine Iris.BI.sep_assoc.mp.trans (pure_sep_elim_l_gen fun hq => ?_)
    refine Iris.BI.sep_assoc.mp.trans ?_
    refine (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mp).trans ?_
    exact hcont nextPc rb' os' hq
  have hpre_raw :
      Iris.BI.BIBase.Entails
        (sepConjForCore (codeAtForCore M.world pc (AsmCore.leBytes32 word))
          (sepConjForCore (regsOwnForCore M.world rb)
            (sepConjForCore (osOwnForCore M.world os) P))).raw
        (Iris.BI.BIBase.sep (ownFragForCore M.world fIn) P.raw) := by
    change Iris.BI.BIBase.Entails
      (Iris.BI.BIBase.sep (ownCpuFragForCore M.world (cpuFragCodeAtFor pc (AsmCore.leBytes32 word)))
        (Iris.BI.BIBase.sep (ownCpuFragForCore M.world (cpuFragRegsFor rb))
          (Iris.BI.BIBase.sep (ownOsForCore M.world os) P.raw)))
      (Iris.BI.BIBase.sep (ownFragForCore M.world fIn) P.raw)
    rw [← hcomb_in]
    exact (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr
  exact (hpre_raw.trans (Iris.BI.sep_mono .rfl hcont_raw)).trans
    (GenericExecAtInfRawCore.step_raw_event_succ hraw_step)

/-! ## 5. End-to-End ISA-Neutral Adequacy Theorems -/

private theorem init_cpu_os_holds_core {Regs : Type} {W : WorldModelFor Regs}
    {s0 : W.State} {rb0 : Regs} {codeAddr : BitVec 64} {codeBytes : List (BitVec 8)}
    {os0 : W.OsUR.Carrier}
    (hinv : W.stateInv s0)
    (hrb : (W.cpuOf s0).regs = rb0)
    (hcode_len : codeBytes.length ≤ 2 ^ 64)
    (hcode : ∀ (i : Nat) (hi : i < codeBytes.length),
      (W.cpuOf s0).mem.perm (codeAddr + BitVec.ofNat 64 i) = some .rx ∧
      (W.cpuOf s0).mem.metaReadable (codeAddr + BitVec.ofNat 64 i) = true ∧
      (W.cpuOf s0).mem.read8 (codeAddr + BitVec.ofNat 64 i) = codeBytes[i]'hi)
    (hos : W.osRel s0 os0) :
    ∃ (w0 : WorldURForCore W) (hv : ✓{0} w0),
      iprop(StateInterpForCore W s0 ∗
        (sepConjForCore (codeAtForCore W codeAddr codeBytes)
          (sepConjForCore (regsOwnForCore W rb0) (osOwnForCore W os0))).raw) 0 ⟨w0, hv⟩ := by
  let f0 : MachineFragCore Regs (DiscreteUCMRAWrap W.OsUR) :=
    MachineFragCore.ofCpuOs (cpuFragCodeAtFor codeAddr codeBytes • cpuFragRegsFor rb0) ⟨os0⟩
  have hcpu : cpuRelViewCore (W.cpuOf s0) f0.cpu := by
    refine ⟨hrb, trivial, (fun _ _ h => nomatch h), ?_, (fun _ h => nomatch h)⟩
    intro a ag hag
    have hag' : (cpuFragCodeAtFor (Regs := Regs) codeAddr codeBytes).codeMem a = some ag := by
      change (cpuFragCodeAtFor (Regs := Regs) codeAddr codeBytes).codeMem a • none = some ag at hag
      exact (Iris.ORA.comm.trans Iris.UORA.unit_left_id).symm.trans hag
    simp only [cpuFragCodeAtFor, hcode_len, ↓reduceIte] at hag'
    split at hag'
    · rename_i hIdx
      injection hag' with hag_eq
      have ha_eq : codeAddr + BitVec.ofNat 64 (a - codeAddr).toNat = a := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm codeAddr, BitVec.sub_add_cancel]
      obtain ⟨hperm, hnlf, hr8⟩ := hcode (a - codeAddr).toNat hIdx
      rw [ha_eq] at hperm hnlf hr8
      exact ⟨codeBytes[(a - codeAddr).toNat]'hIdx, hag_eq.symm, hperm, hnlf, hr8⟩
    · cases hag'
  have hf0_eq :
      ownFragForCore W f0 =
        (sepConjForCore (codeAtForCore W codeAddr codeBytes)
          (sepConjForCore (regsOwnForCore W rb0) (osOwnForCore W os0))).raw := by
    unfold sepConjForCore codeAtForCore regsOwnForCore osOwnForCore ownCpuFragForCore ownOsForCore
    rw [← ownFragForCore_op, ← ownFragForCore_op]
    congr 1
    exact MachineFragCore.ext_cpu_os
      (by change cpuFragCodeAtFor codeAddr codeBytes • cpuFragRegsFor rb0 =
            cpuFragCodeAtFor codeAddr codeBytes • (cpuFragRegsFor rb0 • ({} : CpuFragFor Regs))
          rw [show ({} : CpuFragFor Regs) = Iris.UORA.unit from rfl,
              Iris.ORA.comm (x := cpuFragRegsFor rb0), Iris.UORA.unit_left_id])
      (by change (DiscreteUCMRAWrap.mk os0 : DiscreteUCMRAWrap W.OsUR) =
            Iris.UORA.unit • (Iris.UORA.unit • DiscreteUCMRAWrap.mk os0)
          rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id])
  rw [← hf0_eq]
  exact init_world_holds_core hinv hcpu hos

/-- End-to-end adequacy of `ReachesForCore` from an initial `(rb0, code, os0)` configuration. -/
theorem ReachesForCore.adequate_cpu_os {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {tr0 : List M.Event} {s0 : M.world.State}
    {pc0 : BitVec 64} {rb0 : Regs} {codeAddr : BitVec 64} {codeBytes : List (BitVec 8)}
    {os0 : M.world.OsUR.Carrier} {P : SepPropForCore M.world}
    (hrun : M.baseSem.isRunning s0)
    (hpc : (M.world.cpuOf s0).pc = pc0)
    (hpref : prefixOk tr0)
    (hinv : M.world.stateInv s0)
    (hrb : (M.world.cpuOf s0).regs = rb0)
    (hcode_len : codeBytes.length ≤ 2 ^ 64)
    (hcode : ∀ (i : Nat) (hi : i < codeBytes.length),
      (M.world.cpuOf s0).mem.perm (codeAddr + BitVec.ofNat 64 i) = some .rx ∧
      (M.world.cpuOf s0).mem.metaReadable (codeAddr + BitVec.ofNat 64 i) = true ∧
      (M.world.cpuOf s0).mem.read8 (codeAddr + BitVec.ofNat 64 i) = codeBytes[i]'hi)
    (hos : M.world.osRel s0 os0)
    (hpre : EntailsForCore
      (sepConjForCore (codeAtForCore M.world codeAddr codeBytes)
        (sepConjForCore (regsOwnForCore M.world rb0) (osOwnForCore M.world os0))) P)
    (hreach : ReachesForCore M prefixOk onExit pc0 P (fun _ => pureForCore M.world False)) :
    SafeRunUntil M prefixOk onExit (fun _ _ => False) tr0 s0 := by
  have hreach_false :
      GenericReachesRawCore M (StateInterpForCore M.world) prefixOk onExit pc0 P.raw
        (fun _ => Iris.BI.BIBase.pure False) :=
    GenericReachesRawCore.conseq .rfl (fun _ => Iris.BI.pure_elim' False.elim) hreach
  exact GenericReachesRawCore.adequate hrun hpc hpref
    (init_cpu_os_holds_core hinv hrb hcode_len hcode hos) hpre hreach_false

/-- End-to-end adequacy of `SafeForeverForCore` to `SafeForeverState`. -/
theorem SafeForeverForCore.adequate_cpu_os {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {tr0 : List M.Event} {s0 : M.world.State}
    {pc0 : BitVec 64} {rb0 : Regs} {codeAddr : BitVec 64} {codeBytes : List (BitVec 8)}
    {os0 : M.world.OsUR.Carrier} {P : SepPropForCore M.world}
    (hrun : M.baseSem.isRunning s0)
    (hpc : (M.world.cpuOf s0).pc = pc0)
    (hpref : prefixOk tr0)
    (hinv : M.world.stateInv s0)
    (hrb : (M.world.cpuOf s0).regs = rb0)
    (hcode_len : codeBytes.length ≤ 2 ^ 64)
    (hcode : ∀ (i : Nat) (hi : i < codeBytes.length),
      (M.world.cpuOf s0).mem.perm (codeAddr + BitVec.ofNat 64 i) = some .rx ∧
      (M.world.cpuOf s0).mem.metaReadable (codeAddr + BitVec.ofNat 64 i) = true ∧
      (M.world.cpuOf s0).mem.read8 (codeAddr + BitVec.ofNat 64 i) = codeBytes[i]'hi)
    (hos : M.world.osRel s0 os0)
    (hpre : EntailsForCore
      (sepConjForCore (codeAtForCore M.world codeAddr codeBytes)
        (sepConjForCore (regsOwnForCore M.world rb0) (osOwnForCore M.world os0))) P)
    (hsafe : SafeForeverForCore M prefixOk onExit pc0 P) :
    SafeForeverState M prefixOk onExit tr0 s0 :=
  GenericSafeForeverRawCore.adequate hrun hpc hpref
    (init_cpu_os_holds_core hinv hrb hcode_len hcode hos) hpre hsafe

/-- End-to-end reachability adequacy of `SafeForeverForCore` from an initial `(rb0, code, os0)`
    state: every state reachable from `(tr0, s0)` preserves `prefixOk` and never faults or gets
    stuck. -/
theorem SafeForeverForCore.adequate_reachable_cpu_os {Regs : Type}
    {Sem : WorldModelFor Regs → Type → Type → Type} [HasMachineSemanticsFor Regs Sem]
    {M : MachineModelFor Regs Sem} {prefixOk : List M.Event → Prop}
    {onExit : M.Outcome → Prop} {tr0 tr' : List M.Event} {s0 s' : M.world.State}
    {pc0 : BitVec 64} {rb0 : Regs} {codeAddr : BitVec 64} {codeBytes : List (BitVec 8)}
    {os0 : M.world.OsUR.Carrier} {P : SepPropForCore M.world}
    (hrun : M.baseSem.isRunning s0)
    (hpc : (M.world.cpuOf s0).pc = pc0)
    (hpref : prefixOk tr0)
    (hinv : M.world.stateInv s0)
    (hrb : (M.world.cpuOf s0).regs = rb0)
    (hcode_len : codeBytes.length ≤ 2 ^ 64)
    (hcode : ∀ (i : Nat) (hi : i < codeBytes.length),
      (M.world.cpuOf s0).mem.perm (codeAddr + BitVec.ofNat 64 i) = some .rx ∧
      (M.world.cpuOf s0).mem.metaReadable (codeAddr + BitVec.ofNat 64 i) = true ∧
      (M.world.cpuOf s0).mem.read8 (codeAddr + BitVec.ofNat 64 i) = codeBytes[i]'hi)
    (hos : M.world.osRel s0 os0)
    (hpre : EntailsForCore
      (sepConjForCore (codeAtForCore M.world codeAddr codeBytes)
        (sepConjForCore (regsOwnForCore M.world rb0) (osOwnForCore M.world os0))) P)
    (hsafe : SafeForeverForCore M prefixOk onExit pc0 P)
    (hreach : Reachable M tr0 s0 tr' s') :
    prefixOk tr' ∧
      ((∃ out, M.baseSem.isTerminated s' out ∧ onExit out) ∨
       (M.baseSem.isRunning s' ∧ ∃ ev s'', M.baseSem.step s' ev s'')) :=
  GenericSafeForeverRawCore.adequate_reachable hrun hpc hpref
    (init_cpu_os_holds_core hinv hrb hcode_len hcode hos) hpre hsafe hreach

end

end AtomSep
