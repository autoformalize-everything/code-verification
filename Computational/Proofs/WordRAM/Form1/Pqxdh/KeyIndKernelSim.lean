/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.Link  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqMFTable

/-!
# Canonicalized `KeyInd` & `Auth` Kernel Simulation Bridges (`KeyIndKernelSim`)
-/

public section

set_option autoImplicit false

open scoped ReductionDsl
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcrKeyInd1KeyKindAtomicProg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (fgKeyInd1KeyGapDhKindAtomicProgH
  sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH (aeadCpa1KeyKindProgH
  prfCk1KeyKindProgH prfHmac1KeyKindProgH prfMsgKeys1KeyKindProgH shcrAuth1KeyKindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH
  a1s2KindProgH)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireBridge wireSpec)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (redOps2B)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup simulateQ_liftImpl)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA queryA wireSpecA)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD)
open Computational.Proofs.WordRAM.Form1.PqPrimAnsBg (primBg)
open Computational.Proofs.WordRAM.Form1.PqTagCapSig (sigBg)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange CanonWidths
  canonAuthPrimC_pqMFOpB canonAuthPrimR canonAuthPrimR2 canonAuthSigDdhR canonPrfHmacR
  canonPrfMkR mapQueryRed2 pqAuthPrimW_bridgeCompat pqAuthPrimWireSecW
  pqAuthSigDdhW_bridgeCompat pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (gdhKH_toAuth_inRange
  reSampR_canonAuthSigDdhR_eval sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 KernelSim1Aux KernelSim2
  WireCompat keyIndPrimAnsPred keyIndSigDdhAnsPred pqBaseSampFn pqBaseSampFn_deq
  runEqD_pqSigDdhToAuthR runEqD_reSampR runEqD_wire_of_kernelSim1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedBounded
  clampFixedBounded_gdh clampFixedBounded_sig clampIn1 clampIn1_eval clampIn2
  pqSigDdhToAuthR_clampIn1 redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (GdhInHonest SigInHonest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec pqPrimToAuthC pqPrimToAuthR2
  pqSigDdhToAuthC pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (layEnc_length_le_wordCodec
  pqAuthPrimAnsBridge pqAuthSigDdhAnsBridge)
open MainSecurity (BitCodec OracleRAMTransducer TransducerWireSpec TwoStageRAMTransducer
  TwoStageWireSpec)
open MainSecurity.RAMBound (unifAssocBridge unifBridge)
open ReductionDsl (Comp CostedReduction GameCodec Iface TwoStageCostedReduction Ty
  pqAtomicOps pqAtomicSig pqPrimIface pqSigAndDdhIface)
open SignalPqxdh (BoundedAdv Bytes KeyIndAdversary PrimBaseSpec QueryBudget Setup keyIndSpec
  primSpec sigAndDdhSpec)
open SignalPqxdh.Costed (pqAuthPrimIface pqAuthSigAndDdhIface sigAndDdhOracle)
open SignalPqxdh.Security.RAM (gdhWire keyIndGame sigWire)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim

open scoped ENNReal
open OracleComp OracleSpec
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcrKeyInd1KeyKindAtomicProg)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH
  (fgKeyInd1KeyGapDhKindAtomicProgH sigKeyInd1KeyKindAtomicProgH)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreKArmsH
  (aeadCpa1KeyKindProgH prfCk1KeyKindProgH prfHmac1KeyKindProgH prfMsgKeys1KeyKindProgH shcrAuth1KeyKindProgH)
open SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH (a1g2KindProgH a1s2KindProgH)

/-! ## 1. `implA` Answer-Predicate Monotonicity & Native `KeyInd` Answer Predicates -/

@[expose] def mapImplA {ι : Type} {T : OracleSpec ι} (J : Iface pqAtomicSig T)
    {A₁ A₂ : AnsPred J} (h : ∀ g x y, A₂ g x y → A₁ g x y) :
    QueryImpl (unifSpec + wireSpecA J A₁) (OracleComp (unifSpec + wireSpecA J A₂))
  | .inl u => (query (spec := unifSpec + wireSpecA J A₂) (.inl u) :
      OracleComp (unifSpec + wireSpecA J A₂) (unifSpec.Range u))
  | .inr ⟨g, x⟩ =>
      (fun z : {y : (J.cod g).denote // A₂ g x y} =>
        (⟨z.1, h g x z.1 z.2⟩ : {y : (J.cod g).denote // A₁ g x y})) <$> queryA J A₂ g x

theorem mapImplA_comp_implA {ι : Type} {T : OracleSpec ι} (J : Iface pqAtomicSig T)
    {A₁ A₂ : AnsPred J} (h : ∀ g x y, A₂ g x y → A₁ g x y) :
    mapImplA J h ∘ₛ implA J A₁ = implA J A₂ := by
  funext q
  rcases q with u | ⟨g, x⟩
  · simp [QueryImpl.apply_compose, implA, mapImplA]
  · have hq : simulateQ (mapImplA J h) (queryA J A₁ g x) = mapImplA J h (.inr ⟨g, x⟩) :=
      simulateQ_spec_query (impl := mapImplA J h) (Sum.inr ⟨g, x⟩)
    change simulateQ (mapImplA J h) (Subtype.val <$> queryA J A₁ g x) = Subtype.val <$> queryA J A₂ g x
    rw [simulateQ_map, hq]
    exact Functor.map_map ..

private theorem support_simulateQ_subset {ι₁ ι₂ : Type} {spec₁ : OracleSpec ι₁}
    {spec₂ : OracleSpec ι₂} (impl : QueryImpl spec₁ (OracleComp spec₂)) {α : Type} {P : α → Prop}
    (mx : OracleComp spec₁ α) :
    (∀ a ∈ support mx, P a) → ∀ a ∈ support (simulateQ impl mx), P a := by
  induction mx using OracleComp.inductionOn with
  | pure _ =>
    intro hP z hz
    exact (by simpa using hz : z = _) ▸ hP _ (by simp)
  | query_bind q _ ih =>
    intro hP z hz
    rw [simulateQ_query_bind, mem_support_bind_iff] at hz
    obtain ⟨u, _, hzu⟩ := hz
    exact ih u (fun w hw => hP w (by rw [mem_support_bind_iff]; exact ⟨u, by simp; trivial, hw⟩)) z hzu

private theorem coup_liftImpl_mapImplA {ι : Type} {T : OracleSpec ι} (J : Iface pqAtomicSig T)
    {A₁ A₂ : AnsPred J} (h : ∀ g x y, A₂ g x y → A₁ g x y) {α β : Type} {R : α → β → Prop}
    {X : OracleComp (unifSpec + wireSpec J) α} {Y : OracleComp (unifSpec + wireSpec J) β}
    (hC : Coup R (simulateQ (Compile.Simulation.liftImpl (implA J A₁)) X)
      (simulateQ (Compile.Simulation.liftImpl (implA J A₁)) Y)) :
    Coup R (simulateQ (Compile.Simulation.liftImpl (implA J A₂)) X)
      (simulateQ (Compile.Simulation.liftImpl (implA J A₂)) Y) := by
  obtain ⟨K, hK1, hK2, hKR⟩ := hC
  simp only [simulateQ_liftImpl] at hK1 hK2 ⊢
  have hProj : ∀ {γ : Type} (f : α × β → γ) (Z : OracleComp (unifSpec + wireSpec J) γ),
      f <$> K = OptionT.lift (simulateQ (implA J A₁) Z) →
      f <$> OptionT.mk (simulateQ (mapImplA J h) K.run) = OptionT.lift (simulateQ (implA J A₂) Z) := fun f Z hK => by
    apply OptionT.ext
    have h1 := congrArg (fun z : OptionT _ _ => simulateQ (mapImplA J h) z.run) hK
    simp only [OptionT.run_mk, OptionT.run_map, OptionT.run_lift, simulateQ_map] at h1 ⊢
    rw [h1, simulateQ_bind, ← QueryImpl.simulateQ_compose, mapImplA_comp_implA J h]
    simp only [simulateQ_pure]
  refine ⟨OptionT.mk (simulateQ (mapImplA J h) K.run), hProj Prod.fst X hK1, hProj Prod.snd Y hK2,
    fun p hp => support_simulateQ_subset (P := fun | none => True | some q => R q.1 q.2)
      (mapImplA J h) K.run (fun | none, _ => trivial | some q, ho => hKR q ho) (some p) hp⟩

theorem kernelSim1_mono_ans {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG} {W : OracleSpec.{0, 0} ιW}
    {T : OracleSpec.{0, 0} ιT} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B : WireSec W T I) (f : SampFn I) {A₁ A₂ : AnsPred I}
    (h : ∀ g x y, A₂ g x y → A₁ g x y) {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G W T rIn.denote Unit Bool out.denote) (R : OracleRAMTransducer)
    (w qFuel : ℕ) (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim1 B f A₁ Rd wire R w qFuel oa x) :
    KernelSim1 B f A₂ Rd wire R w qFuel oa x :=
  letI := (B.reSamp f).domCodec
  letI := (B.reSamp f).pairCodec
  by
    unfold KernelSim1 KernelSim1Aux at hSim ⊢
    rw [← mapImplA_comp_implA (reSampI I f) h, QueryImpl.simulateQ_compose,
      QueryImpl.simulateQ_compose, hSim]

theorem kernelSim2_mono_ans {ιG ιW ιT : Type} {G : OracleSpec.{0, 0} ιG} {W : OracleSpec.{0, 0} ιW}
    {T : OracleSpec.{0, 0} ιT} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {I : Iface pqAtomicSig T} (B : WireSec W T I) (f : SampFn I) {A₁ A₂ : AnsPred I}
    (h : ∀ g x y, A₂ g x y → A₁ g x y)
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps I G Cd rIn .unit .bool ch rIn2 out)
    (YOK : rIn2.denote → Prop)
    (wire : TwoStageWireSpec G W W T rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    (R : TwoStageRAMTransducer) (w qFuel : ℕ) (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim2 B f A₁ Rd YOK wire R w qFuel oa x) :
    KernelSim2 B f A₂ Rd YOK wire R w qFuel oa x :=
  letI := (B.reSamp f).domCodec
  letI := (B.reSamp f).pairCodec
  by
    obtain ⟨RelMid, hK₁, hK₂⟩ := hSim
    refine ⟨RelMid, coup_liftImpl_mapImplA (reSampI I f) h hK₁, fun mid m hRel y hy => ?_⟩
    rw [← mapImplA_comp_implA (reSampI I f) h, QueryImpl.simulateQ_compose,
      QueryImpl.simulateQ_compose, hK₂ mid m hRel y hy]

@[expose] def keyIndNativePrimAns (cap : ℕ) : AnsPred pqAuthPrimIface
  | .inl t, x, y => pqAuthPrimAnsBridge.nativeAnsA cap (.inl t) x y
  | .inr _, _, _ => True

@[expose] def keyIndNativeSigDdhAns (cap : ℕ) : AnsPred pqAuthSigAndDdhIface
  | .inl (.inl t), x, y => pqAuthSigDdhAnsBridge.nativeAnsA cap (.inl (.inl t)) x y
  | .inl (.inr _), _, _ => True
  | .inr c, x, y => pqAuthSigDdhAnsBridge.nativeAnsA cap (.inr c) x y

theorem keyIndNativePrimAns_of_ansPred {w nAns cap : ℕ} (hw : 0 < w) (hwc : w ≤ cap)
    (hnc : nAns ≤ cap) {g : pqAuthPrimIface.Tag} {x : (pqAuthPrimIface.dom g).denote}
    {y : (pqAuthPrimIface.cod g).denote} (hy : keyIndPrimAnsPred w nAns g x y) :
    keyIndNativePrimAns cap g x y := by
  rcases g with t | _
  · exact (layEnc_length_le_wordCodec hw _ (pqAuthPrimAnsBridge.noNat (.inl t)) y).trans
      (hy.trans (by cases t <;> simp only [primBg] <;> omega))
  · trivial

theorem keyIndNativeSigDdhAns_of_ansPred {w nAns cap : ℕ} (hw : 0 < w) (hwc : w ≤ cap)
    (hnc : nAns ≤ cap) {g : pqAuthSigAndDdhIface.Tag} {x : (pqAuthSigAndDdhIface.dom g).denote}
    {y : (pqAuthSigAndDdhIface.cod g).denote} (hy : keyIndSigDdhAnsPred w nAns g x y) :
    keyIndNativeSigDdhAns cap g x y := by
  rcases g with (t | _) | (m | ⟨⟩)
  · exact (layEnc_length_le_wordCodec hw _ (pqAuthSigDdhAnsBridge.noNat (.inl (.inl t))) y).trans
      (hy.trans (by cases t <;> simp only [sigBg] <;> omega))
  · trivial
  · exact (layEnc_length_le_wordCodec hw _ (pqAuthSigDdhAnsBridge.noNat (.inr (.inl m))) y).trans
      (hy.trans hnc)
  · exact (layEnc_length_le_wordCodec hw _ (pqAuthSigDdhAnsBridge.noNat (.inr (.inr ()))) y).trans
      (hy.trans hwc)

/-! ## 2. Wire Compat, Op Preservation, & Canonical Reductions -/

theorem pqAuthPrim_tight_wireCompat :
    WireCompat (pqAuthPrimWireSecW tightWidths) (unifBridge primSpec) :=
  pqAuthPrimW_bridgeCompat tightWidths
theorem pqAuthSigDdh_tight_wireCompat :
    WireCompat (pqAuthSigDdhWireSecW tightWidths) (unifAssocBridge primSpec sigAndDdhSpec) :=
  pqAuthSigDdhW_bridgeCompat tightWidths

theorem compOpsB_pqPrimToAuthC (p : pqAtomicOps.Op → Bool) {Γ t}
    (c : Comp pqAtomicOps pqPrimIface Γ t) : compOpsB p (pqPrimToAuthC c) = compOpsB p c := by
  induction c <;> simp_all [pqPrimToAuthC, compOpsB]

theorem compOpsB_pqSigDdhToAuthC (p : pqAtomicOps.Op → Bool) {Γ t}
    (c : Comp pqAtomicOps pqSigAndDdhIface Γ t) : compOpsB p (pqSigDdhToAuthC c) = compOpsB p c := by
  induction c with
  | query g _ => rcases g with _ | (_ | ⟨⟩) <;> rfl
  | _ => simp_all [pqSigDdhToAuthC, compOpsB]

private theorem compOpsB_reSampC' {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (p : pqAtomicOps.Op → Bool) {Γ t} (c : Comp pqAtomicOps I Γ t) :
    compOpsB p (reSampC f c) = compOpsB p c := by
  induction c <;> simp_all [reSampC, compOpsB] <;> rfl

theorem redOpsB_reSampR {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (p : pqAtomicOps.Op → Bool) {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out} (R : CostedReduction pqAtomicOps I G Cd rIn aIn aOut out) :
    redOpsB p (reSampR f R) = redOpsB p R := by
  simp [redOpsB, reSampR, compOpsB_reSampC']

theorem redOps2B_reSampR2 {ι κ : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (p : pqAtomicOps.Op → Bool) {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut ch rIn2 out} (R : TwoStageCostedReduction pqAtomicOps I G Cd rIn aIn aOut ch rIn2 out) :
    redOps2B p (reSampR2 f R) = redOps2B p R := by
  simp [redOps2B, reSampR2, compOpsB_reSampC']

section RedOps
variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}

theorem redOps2B_canonAuthPrimR2 (W : CanonWidths)
    (R : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    redOps2B pqMFOpB (canonAuthPrimR2 W R) = redOps2B pqMFOpB R := by
  have h := fun {Γ t} c => canonAuthPrimC_pqMFOpB (Γ := Γ) (t := t) W c
  simp only [redOps2B, canonAuthPrimR2, mapQueryRed2]
  exact congrArg₂ (· && ·) (h _) (congrArg₂ (· && ·) (h _) (congrArg₂ (· && ·) (h _)
    (congrArg₂ (· && ·) (h _) (congrArg₂ (· && ·) (h _) (h _)))))

theorem redOpsB_pqSigDdhToAuthR (R : CostedReduction pqAtomicOps pqSigAndDdhIface G Cd rIn aIn aOut out) :
    redOpsB pqMFOpB (pqSigDdhToAuthR R) = redOpsB pqMFOpB R := by
  simp [redOpsB, pqSigDdhToAuthR, compOpsB_pqSigDdhToAuthC]

theorem redOps2B_pqPrimToAuthR2 (R : TwoStageCostedReduction pqAtomicOps pqPrimIface G Cd rIn aIn aOut ch rIn2 out) :
    redOps2B pqMFOpB (pqPrimToAuthR2 R) = redOps2B pqMFOpB R := by
  simp [redOps2B, pqPrimToAuthR2, compOpsB_pqPrimToAuthC]
end RedOps

section CanonReds
variable (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w)
@[expose] def canonKiSigR := reSampR (pqBaseSampFn w hw)
  (canonAuthSigDdhR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
@[expose] def canonKiGdhR := reSampR (pqBaseSampFn w hw)
  (canonAuthSigDdhR tightWidths (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
@[expose] def canonKiShcrR2 := reSampR2 (pqBaseSampFn w hw)
  (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (shcrKeyInd1KeyKindAtomicProg S b)))
@[expose] def canonAuSigR :=
  reSampR (pqBaseSampFn w hw) (canonAuthSigDdhR tightWidths (clampIn1 (a1s2KindProgH S b)))
@[expose] def canonAuGdhR :=
  reSampR (pqBaseSampFn w hw) (canonAuthSigDdhR tightWidths (clampIn1 (a1g2KindProgH S b)))
@[expose] def canonAuShcrR2 :=
  reSampR2 (pqBaseSampFn w hw) (canonAuthPrimR2 tightWidths (clampIn2 (shcrAuth1KeyKindProgH S b)))
@[expose] def canonAuCkR :=
  reSampR (pqBaseSampFn w hw) (canonAuthPrimR tightWidths (clampIn1 (prfCk1KeyKindProgH S b)))
@[expose] def canonAuMkR :=
  reSampR (pqBaseSampFn w hw) (canonPrfMkR tightWidths (prfMsgKeys1KeyKindProgH S b))
@[expose] def canonAuCpaR2 :=
  reSampR2 (pqBaseSampFn w hw) (canonAuthPrimR2 tightWidths (aeadCpa1KeyKindProgH S b))
@[expose] def canonAuHmR :=
  reSampR (pqBaseSampFn w hw) (canonPrfHmacR tightWidths (prfHmac1KeyKindProgH S b))
end CanonReds

/-! ## 3. Canonical `KeyInd` Arm `RunEqD` Bridges -/

private theorem keyIndArm_runEqD_canon {S : Setup} {rIn out}
    {Cd : GameCodec pqAtomicSig (keyIndSpec S)} {w nAns cap qFuel : ℕ}
    (hw : 0 < w) (hwc : w ≤ cap) (hnc : nAns ≤ cap)
    (P0 : CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) Cd rIn .unit .bool out)
    (wire : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec)
      (PrimBaseSpec + sigAndDdhOracle.spec) rIn.denote Unit Bool out.denote)
    (hw_br : wire.bridge = unifAssocBridge primSpec sigAndDdhSpec)
    (R : OracleRAMTransducer) (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (x : rIn.denote)
    (hInR : Compile.CompileSimOn.RedQueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthR P0))
    (hClamp : clampFixedBounded rIn x)
    (hK0 : KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
      (keyIndNativeSigDdhAns cap) (canonAuthSigDdhR tightWidths (pqSigDdhToAuthR (clampIn1 P0)))
      wire R w qFuel oa x) :
    let Js := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)
    RunEqD (fun _ chal s => CoinUnif (fun m => Js.fwdU m) chal ∧
        ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge Js) (keyIndSigDdhAnsPred w nAns) Inv ∧ Inv s)
      (R.eval w MainSecurity.RAMMacros.none wire (fun _ => oa) x qFuel) (P0.eval (fun _ => oa) x) := by
  intro Js
  let fs := pqBaseSampFn w hw; let WS := pqAuthSigDdhWireSecW tightWidths
  let R0 := pqSigDdhToAuthR (clampIn1 P0); let Rd := canonAuthSigDdhR tightWidths R0
  let Good₁ : ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun _ chal s =>
    CoinUnif (fun m => Js.fwdU m) chal ∧
      ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge Js) (keyIndSigDdhAnsPred w nAns) Inv ∧ Inv s
  have hWire0 : RunEqD Good₁ (R.eval w MainSecurity.RAMMacros.none wire (fun _ => oa) x qFuel)
      ((reSampR fs Rd).eval (fun _ => oa) x) :=
    runEqD_wire_of_kernelSim1 WS pqAuthSigDdh_tight_wireCompat fs (keyIndSigDdhAnsPred w nAns) Rd wire hw_br
      R w qFuel oa x (kernelSim1_mono_ans WS fs (fun _ _ _ => keyIndNativeSigDdhAns_of_ansPred hw hwc hnc)
        Rd wire R w qFuel oa x hK0) (Good := Good₁) (fun _ _ _ hg => hg.2)
  rw [reSampR_canonAuthSigDdhR_eval tightWidths fs R0
    (by dsimp only [R0]; rw [pqSigDdhToAuthR_clampIn1]; exact redQueriesIn_clampIn1 _ _ hInR)] at hWire0
  have h0 := (runEqD_reSampR fs (pqBaseSampFn_deq w hw) R0 oa x (Good := Good₁) (fun _ _ _ hg => hg.1)).trans
    (runEqD_pqSigDdhToAuthR (clampIn1 P0) oa x)
  rw [clampIn1_eval _ _ hClamp] at h0
  exact hWire0.trans h0

section ArmRunEq

variable {S : Setup} {b : QueryBudget} {w nAns cap : ℕ} (hw : 0 < w) (hwc : w ≤ cap)
  (hnc : nAns ≤ cap) {R : OracleRAMTransducer} {A : BoundedAdv (KeyIndAdversary S) b}
include hwc hnc

theorem keyIndSig_runEqD_canon {pk : Bytes} (hpkLen : SigInHonest pk)
    (hSigK : KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
      (keyIndNativeSigDdhAns cap)
      (canonAuthSigDdhR tightWidths (pqSigDdhToAuthR (clampIn1 (sigKeyInd1KeyKindAtomicProgH S b))))
      (sigWire (keyIndGame S)) R w b.q_total A.1.run pk) :
    let Js := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)
    RunEqD (fun _ chal s => CoinUnif (fun m => Js.fwdU m) chal ∧
        ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge Js) (keyIndSigDdhAnsPred w nAns) Inv ∧ Inv s)
      (R.eval w MainSecurity.RAMMacros.none (sigWire (keyIndGame S)) (fun _ => A.1.run) pk b.q_total)
      ((sigKeyInd1KeyKindAtomicProgH S b).eval (fun _ => A.1.run) pk) :=
  keyIndArm_runEqD_canon hw hwc hnc (sigKeyInd1KeyKindAtomicProgH S b) (sigWire (keyIndGame S))
    rfl R A.1.run pk (sigKH_toAuth_inRange S b) (clampFixedBounded_sig hpkLen) hSigK

theorem keyIndGdh_runEqD_canon {U V : Bytes} (hUVLen : GdhInHonest (U, V))
    (hGdhK : KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw)
      (keyIndNativeSigDdhAns cap)
      (canonAuthSigDdhR tightWidths (pqSigDdhToAuthR (clampIn1 (fgKeyInd1KeyGapDhKindAtomicProgH S b))))
      (gdhWire (keyIndGame S)) R w b.q_total A.1.run (U, V)) :
    let Js := reSampI pqAuthSigAndDdhIface (pqBaseSampFn w hw)
    RunEqD (fun _ chal s => CoinUnif (fun m => Js.fwdU m) chal ∧
        ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge Js) (keyIndSigDdhAnsPred w nAns) Inv ∧ Inv s)
      (R.eval w MainSecurity.RAMMacros.none (gdhWire (keyIndGame S)) (fun _ => A.1.run) (U, V) b.q_total)
      ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval (fun _ => A.1.run) (U, V)) :=
  keyIndArm_runEqD_canon hw hwc hnc (fgKeyInd1KeyGapDhKindAtomicProgH S b) (gdhWire (keyIndGame S))
    rfl R A.1.run (U, V) (gdhKH_toAuth_inRange S b) (clampFixedBounded_gdh (uv := (U, V)) hUVLen) hGdhK

end ArmRunEq

end Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim
