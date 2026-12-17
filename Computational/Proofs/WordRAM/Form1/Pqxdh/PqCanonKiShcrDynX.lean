/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompXBCongrA
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.KindFuelSim2
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer

/-! # Query-Conditioned `PhaseOKG` Congruence & 2-Stage Kernel Coupling (`PqCanonKiShcrDynX`) -/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (shcrKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBCongrA (ansGuard_run_congr
  wireEval_gsupp_congr)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries PhaseOKG
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp guardRun numRegs wireEval
  wireEvalA wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore (isGameKindB
  kernelSim2_withKindFuels2_coupKR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimR2 pqAuthPrimWireSecW
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonGsuppTransfer (CompSim LeafOK
  gsupp_coins_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativePrimAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim2 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (guardedQueriesWithin_of_compOK_eq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndHeadlineFuels
  canonKeyIndHeadlineReds canonKeyIndHeadlineReds_of_ge64)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves (KiPrimInlTag
  compQFit_of_queriesIn keyIndNativePrimAns_iff_nativeAnsA kiShcr_hw0 queriesIn_canonKiPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (canonKiShcrHNatRC2Of
  keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (keyIndNIO)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthR2)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot stepFuel)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty pqAtomicOps pqAtomicSig pqKeyIndCodec)
open SignalPqxdh (Bytes QueryBudget Setup keyIndSpec)
open SignalPqxdh.Security (keyIndKindCounts)
open SignalPqxdh.Security.RAM (keyIndGame shcrWire)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMSnapshot stepFuel)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty pqAtomicOps pqAtomicSig
  pqKeyIndCodec)
open _root_.SignalPqxdh (Bytes QueryBudget Setup keyIndSpec)
open _root_.SignalPqxdh.Security (keyIndKindCounts)
open _root_.SignalPqxdh.Security.RAM (keyIndGame shcrWire)
open SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (shcrKeyInd1KeyKindAtomicProgH)
open Compile.CompXBCongrA (ansGuard_run_congr wireEval_gsupp_congr)
export AutoPqCanonMiscCore (isGameKindB kernelSim2_withKindFuels2_coupKR)

private theorem compSim_self_in {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} {U : I.Tag → Prop} {L : ∀ {Γ t}, Comp O I Γ t → Comp O I Γ t → Prop}
    (hs : ∀ {Γ} s (e : Expr O Γ (I.smp.sDom s)), L (.sample s e) (.sample s e))
    (hq : ∀ {Γ} g (e : Expr O Γ (I.dom g)), U g → L (.query g e) (.query g e)) :
    ∀ {Γ t} (c : Comp O I Γ t), QueriesIn U c → CompSim L c c
  | _, _, .ret e, _ => .ret e | _, _, .sample s e, _ => .leaf (hs s e) | _, _, .query g e, hU => .leaf (hq g e hU)
  | _, _, .bind c k, hU => .bind (compSim_self_in hs hq c hU.1) (compSim_self_in hs hq k hU.2)
  | _, _, .ite b c d, hU => .ite b (compSim_self_in hs hq c hU.1) (compSim_self_in hs hq d hU.2)
  | _, _, .caseOpt e n s, hU => .caseOpt e (compSim_self_in hs hq n hU.1) (compSim_self_in hs hq s hU.2)
  | _, _, .caseSum e l r, hU => .caseSum e (compSim_self_in hs hq l hU.1) (compSim_self_in hs hq r hU.2)
  | _, _, .iter n e b, hU => .iter n e (compSim_self_in hs hq b hU)
  | _, _, .findM K l p, hU => .findM K l (compSim_self_in hs hq p hU)
  | _, _, .anyM K l p, hU => .anyM K l (compSim_self_in hs hq p hU)
  | _, _, .mapM K l g, hU => .mapM K l (compSim_self_in hs hq g hU)
  | _, _, .consumeFirstM K l p mk, hU => .consumeFirstM K l mk (compSim_self_in hs hq p hU)
  | _, _, .foldM K l z g, hU => .foldM K l z (compSim_self_in hs hq g hU)

private theorem compFitsW_imp_queriesIn {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} {w : ℕ} {enc : (b : S_sig.Base) → S_sig.den b → List Bool}
    {U : I.Tag → Prop} {A₁ A₂ : AnsPred I} (hA : ∀ g, U g → ∀ x y, A₁ g x y ↔ A₂ g x y)
    {Γ : List (Ty S_sig)} {t : Ty S_sig} (cm : Comp O I Γ t) (hU : QueriesIn U cm) (ρ : Env Γ) :
    compFitsW w enc A₁ cm ρ → compFitsW w enc A₂ cm ρ :=
  (compSim_self_in (L := LeafOK w enc A₁ A₂)
    (fun _ _ => ⟨fun _ _ h => (gsupp_coins_eq A₁ _).symm ▸ (gsupp_coins_eq A₂ _).subset h, fun _ => id⟩)
    (fun g e hg => ⟨fun ρ' => (wireEval_gsupp_congr A₁ A₂ hA (.query g e) hg ρ').symm.subset,
      by rintro ρ' ⟨h1, h2⟩; exact ⟨h1, fun y hy => h2 y ((hA g hg (e.eval ρ') y).mpr hy)⟩⟩) cm hU).leafOK.2 ρ

private theorem phaseOKG_congr_queriesIn {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : ℕ} {M : RAMMacros} {enc : (b : S_sig.Base) → S_sig.den b → List Bool}
    {U : I.Tag → Prop} {A₁ A₂ : AnsPred I} (hA : ∀ g, U g → ∀ x y, A₁ g x y ↔ A₂ g x y)
    {p : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {bs : List Bool}
    {Γ : List (Ty S_sig)} {t : Ty S_sig} {cm : Comp O I Γ t} (hU : QueriesIn U cm)
    {ρ : Env Γ} {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : PhaseOKG w M enc A₁ p fuel snap bs cm ρ m Rel) :
    PhaseOKG w M enc A₂ p fuel snap bs cm ρ m Rel := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    hload, hP, hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  refine ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    hload, hP, hpre, compFitsW_imp_queriesIn hA cm hU ρ hfits, fun ρ' hb' => ?_, hS, hhalt, hF,
    fun v c' hpc hFD hv => hsuf v c' hpc hFD ((wireEval_gsupp_congr A₁ A₂ hA cm hU ρ).symm.subset hv)⟩
  obtain ⟨F, hEq₁, hJ₁⟩ := hok ρ' hb'
  have hGQ := wireEval_queriesWithin A₁ (fun g _ => U g) (fun _ => 1) (fun _ => 0) cm ρ'
    (compQFit_of_queriesIn A₁ cm hU ρ')
  have hAA : ∀ g (x : (I.dom g).denote), U g → ∀ y, A₁ g x y ↔ A₂ g x y := fun g _ hg => hA g hg _
  refine ⟨F, fun c => ?_, hJ₁.mono
    (fun _ hc => ⟨hc.1, compFitsW_imp_queriesIn (fun g hg x y => (hA g hg x y).symm) cm hU ρ' hc.2⟩)
    (fun _ _ _ _ hd => ⟨hd.1, (wireEval_gsupp_congr A₁ A₂ hA cm hU ρ').subset hd.2⟩) le_rfl⟩
  have hWF := guardedQueriesWithin_of_compOK_eq (hEq₁ c) hGQ
  dsimp only [guardRun, wireEvalA] at hEq₁ ⊢
  rw [← ansGuard_run_congr A₁ A₂ (fun g _ => U g) hAA (fun _ => 1) (F c) _ hWF,
    ← ansGuard_run_congr A₁ A₂ (fun g _ => U g) hAA (fun _ => 1) (wireEval cm ρ') _ hGQ]
  exact hEq₁ c

abbrev kiShcrT (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (hw0 : 0 < w) (n : ℕ) :=
  arm2T 35 w (pqEMF w) (pqECNatAuthPrim w hw0 keyIndAnsCap) (canonKiShcrHR2 S b w hw0)
    (canonKiShcrHNatRC2Of S b hw n (canonKeyIndHeadlineFuels S b n))
    (canonKeyIndHeadlineFuels S b n).shcrKsPre (canonKeyIndHeadlineFuels S b n).shcrKsPost

abbrev kiShcrPh {w : ℕ} (hw0 : 0 < w) (p : RAMProgram numRegs) (fuel : ℕ)
    (snap : RAMSnapshot numRegs) (bs : List Bool) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ t) (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) : Prop :=
  @PhaseOKG _ _ _ _ (kiPrJ w hw0) (kiPrWS w hw0).domCodec (kiPrWS w hw0).pairCodec
    w MainSecurity.RAMMacros.none sEnc (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) p fuel snap bs _ _ cm ρ _ m Rel

abbrev kiShcrGs {w : ℕ} (hw0 : 0 < w) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ t) (ρ : Env Γ) : Set t.denote :=
  gsupp (kiPrJ w hw0) (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (wireEval cm ρ)

abbrev kiShcrRd (S : Setup) (b : QueryBudget) {w : ℕ} (hw0 : 0 < w) := canonKiShcrHR2 S b w hw0
abbrev kiShcrW (S : Setup) := shcrWire (keyIndGame S)
abbrev kiUpd (rem : Fin 2 → ℕ) (kk : Fin 2) := Function.update rem kk (rem kk - 1)
abbrev kiQArg (S : Setup) (t : (keyIndSpec S).Domain) := (pqKeyIndCodec S).qenc t

abbrev kiIn2 (S : Setup) (n : ℕ) (x₂ : Bytes × Bytes) : Prop :=
  ((kiShcrW S).cIn₂.encode x₂).length ≤ keyIndNIO n

structure KiShcrStrongPhasesQAt (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (hw0 : 0 < w) (n nQ : ℕ) where
  Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → (kiShcrRd S b hw0).σ.denote → Prop
  Reach₁ : ℕ → (Fin 2 → ℕ) → (kiShcrRd S b hw0).σ.denote → Prop
  InvD : Bool → RAMSnapshot numRegs → (kiShcrRd S b hw0).σ.denote → Prop
  ReachD : Bool → (kiShcrRd S b hw0).σ.denote → Prop
  InvP : (Fin 2 → ℕ) → (keyIndSpec S).Domain → RAMSnapshot numRegs →
    (kiShcrRd S b hw0).π.denote → (kiShcrRd S b hw0).σ.denote → Prop
  ReachP : (Fin 2 → ℕ) → (keyIndSpec S).Domain →
    (kiShcrRd S b hw0).π.denote → (kiShcrRd S b hw0).σ.denote → Prop
  Inv₂ : Bytes × Bytes → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → (kiShcrRd S b hw0).σ.denote → Prop
  Reach₂ : Bytes × Bytes → ℕ → (Fin 2 → ℕ) → (kiShcrRd S b hw0).σ.denote → Prop
  init : ∀ x, ((kiShcrW S).cIn₁.encode x).length ≤ keyIndNIO n →
    let T := kiShcrT S b hw hw0 n
    kiShcrPh hw0 T.initP T.tInit (MainSecurity.RAMSnapshot.empty numRegs) ((kiShcrW S).cIn₁.encode x)
      (kiShcrRd S b hw0).init (.cons x .nil) id
      (fun p q => (kiShcrW S).cAIn.decodeOut p.1 = q.1 ∧ Inv₁ b.q_total (keyIndKindCounts b) p.2 q.2)
  reachInit : ∀ x, ((kiShcrW S).cIn₁.encode x).length ≤ keyIndNIO n →
    ∀ v ∈ kiShcrGs hw0 (kiShcrRd S b hw0).init (.cons x .nil), Reach₁ b.q_total (keyIndKindCounts b) v.2
  cd : ∀ k rem snap s, Inv₁ k rem snap s → Reach₁ k rem s → ∀ c : Bool,
    let T := kiShcrT S b hw hw0 n
    kiShcrPh hw0 T.chDoneP T.tCD snap ((kiShcrW S).cAOut.encode c)
      (kiShcrRd S b hw0).chDone (.cons s (.cons c .nil)) id
      (fun p (c' : Bytes) => (kiShcrW S).cCh.decodeOut p.1 = c' ∧ InvD c p.2 s)
  reachCD : ∀ k rem s (c : Bool), Reach₁ k rem s →
    ∀ v ∈ kiShcrGs hw0 (kiShcrRd S b hw0).chDone (.cons s (.cons c .nil)), ReachD c s
  done : ∀ c snap s, InvD c snap s → ReachD c s → ∀ x₂, kiIn2 S n x₂ →
    let T := kiShcrT S b hw hw0 n
    kiShcrPh hw0 T.finishP T.tFin snap ((kiShcrW S).cAOut.encode c ++ (kiShcrW S).cIn₂.encode x₂)
      (kiShcrRd S b hw0).finish (.cons s (.cons c (.cons x₂ .nil))) id (fun p (o : Bytes) => (kiShcrW S).cOut.decodeOut p.1 = o)
  pre : ∀ k rem snap s t (kk : Fin 2), (keyIndGame S).kind t = kk.val → 0 < rem kk →
    ((keyIndGame S).encQ t).length ≤ nQ → Inv₁ (k + 1) rem snap s → Reach₁ (k + 1) rem s →
    let T := kiShcrT S b hw hw0 n
    kiShcrPh hw0 T.handlePreP (stepFuel w T.tPre T.tPreK (keyIndGame S) t)
      snap ((keyIndGame S).encQ t) (kiShcrRd S b hw0).handlePre (.cons s (.cons (kiQArg S t) .nil)) id
      (PreRel (kiShcrRd S b hw0) t (keyIndGame S) (kiShcrW S).cCh (Inv₁ k (kiUpd rem kk)) (InvP (kiUpd rem kk) t))
  reachPre : ∀ k rem s t (kk : Fin 2), (keyIndGame S).kind t = kk.val → 0 < rem kk →
    ((keyIndGame S).encQ t).length ≤ nQ → Reach₁ (k + 1) rem s →
    ∀ v ∈ kiShcrGs hw0 (kiShcrRd S b hw0).handlePre (.cons s (.cons (kiQArg S t) .nil)),
      match v with | .inl (_, s') => Reach₁ k (kiUpd rem kk) s' | .inr (_, pv, s') => ReachP (kiUpd rem kk) t pv s'
  res : ∀ rem t snap pv s, InvP rem t snap pv s → ReachP rem t pv s → ∀ x₂, kiIn2 S n x₂ →
    let T := kiShcrT S b hw hw0 n
    kiShcrPh hw0 T.resumeP T.tRes snap ((kiShcrW S).cIn₂.encode x₂)
      (kiShcrRd S b hw0).resume (.cons s (.cons pv (.cons x₂ .nil))) (fun p => ((pqKeyIndCodec S).rdec t p.1, p.2))
      (fun p q => (keyIndGame S).decR t p.1 = q.1 ∧ Inv₂ x₂ b.q_total rem p.2 q.2)
  reachRes : ∀ rem t pv s, ReachP rem t pv s → ∀ x₂, kiIn2 S n x₂ →
    ∀ v ∈ kiShcrGs hw0 (kiShcrRd S b hw0).resume (.cons s (.cons pv (.cons x₂ .nil))), Reach₂ x₂ b.q_total rem v.2
  postFin : ∀ x₂ k rem snap s, Inv₂ x₂ k rem snap s → Reach₂ x₂ k rem s → ∀ c : Bool,
    let T := kiShcrT S b hw hw0 n
    kiShcrPh hw0 T.finishP T.tFin snap ((kiShcrW S).cAOut.encode c ++ (kiShcrW S).cIn₂.encode x₂)
      (kiShcrRd S b hw0).finish (.cons s (.cons c (.cons x₂ .nil))) id (fun p (o : Bytes) => (kiShcrW S).cOut.decodeOut p.1 = o)
  post : ∀ x₂ k rem snap s t (kk : Fin 2), (keyIndGame S).kind t = kk.val → 0 < rem kk →
    ((keyIndGame S).encQ t).length ≤ nQ → Inv₂ x₂ (k + 1) rem snap s → Reach₂ x₂ (k + 1) rem s →
    let T := kiShcrT S b hw hw0 n
    kiShcrPh hw0 T.handlePostP (stepFuel w T.tPost T.tPostK (keyIndGame S) t)
      snap ((keyIndGame S).encQ t) (kiShcrRd S b hw0).handlePost (.cons s (.cons (kiQArg S t) .nil))
      (fun p => ((pqKeyIndCodec S).rdec t p.1, p.2))
      (fun p q => (keyIndGame S).decR t p.1 = q.1 ∧ Inv₂ x₂ k (kiUpd rem kk) p.2 q.2)
  reachPost : ∀ x₂ k rem s t (kk : Fin 2), (keyIndGame S).kind t = kk.val → 0 < rem kk →
    ((keyIndGame S).encQ t).length ≤ nQ → Reach₂ x₂ (k + 1) rem s →
    ∀ v ∈ kiShcrGs hw0 (kiShcrRd S b hw0).handlePost (.cons s (.cons (kiQArg S t) .nil)),
      Reach₂ x₂ k (kiUpd rem kk) v.2

abbrev KiShcrStrongPhasesQ (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n nQ : ℕ) :=
  KiShcrStrongPhasesQAt S b hw (kiShcr_hw0 hw) n nQ

attribute [local irreducible] shcrKeyInd1KeyKindAtomicProgH canonKeyIndHeadlineFuels canonKiShcrHNatRC2Of

theorem KiShcrStrongPhasesQ.toKernelSim2At {S : Setup} {b : QueryBudget} {w : ℕ}
    {hw : 64 ≤ w} (hw0 : 0 < w) {n nQ : ℕ} (P : KiShcrStrongPhasesQ S b hw n nQ)
    {x₁ : Bytes × Bytes} (hx₁ : ((shcrWire (keyIndGame S)).cIn₁.encode x₁).length ≤ keyIndNIO n)
    {oa : OracleComp (unifSpec + keyIndSpec S) Bool}
    (hFit : AllGameQueries (fun t => ((keyIndGame S).encQ t).length ≤ nQ) oa)
    (hrem0 : ∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB (keyIndGame S) kk) (keyIndKindCounts b kk)) :
    KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0) (keyIndNativePrimAns keyIndAnsCap)
      (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 (clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b))))
      (fun y => ((shcrWire (keyIndGame S)).cIn₂.encode y).length ≤ keyIndNIO n)
      (shcrWire (keyIndGame S)) (canonKeyIndHeadlineReds S b w n).shcr w b.q_total oa x₁ := by
  let hw1 := kiShcr_hw0 hw
  cases Subsingleton.elim hw0 hw1
  rw [canonKeyIndHeadlineReds_of_ge64 S b hw n]
  let R0 := clampIn2 (shcrKeyInd1KeyKindAtomicProgH S b)
  let _ := (kiPrWS w hw1).domCodec
  let _ := (kiPrWS w hw1).pairCodec
  have hQ := fun {Γ u} (c : Comp pqAtomicOps _ Γ u) => queriesIn_canonKiPrim tightWidths (pqBaseSampFn w hw1) c
  have hPh := fun {p fuel snap bs Γ t} {cm : Comp pqAtomicOps (kiPrJ w hw1) Γ t} {ρ β m Rel}
      (hU : QueriesIn (KiPrimInlTag tightWidths) cm) (h : kiShcrPh hw1 p fuel snap bs cm ρ (β := β) m Rel) =>
    phaseOKG_congr_queriesIn (I := kiPrJ w hw1) (fun _ hg x y => (keyIndNativePrimAns_iff_nativeAnsA hg x y).symm) hU h
  have hgs := fun {Γ u} {cm : Comp pqAtomicOps (kiPrJ w hw1) Γ u} {ρ : Env Γ} {v : u.denote}
      (hU : QueriesIn (KiPrimInlTag tightWidths) cm) (hv : v ∈ gsupp (kiPrJ w hw1) (keyIndNativePrimAns keyIndAnsCap) (wireEval cm ρ)) =>
    (wireEval_gsupp_congr (I := kiPrJ w hw1) (U := KiPrimInlTag tightWidths) (keyIndNativePrimAns keyIndAnsCap)
      (pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap) (fun _ hg => keyIndNativePrimAns_iff_nativeAnsA hg) cm hU ρ) ▸ hv
  exact kernelSim2_withKindFuels2_coupKR
    (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw1) (keyIndNativePrimAns keyIndAnsCap)
    (canonAuthPrimR2 tightWidths (pqPrimToAuthR2 R0)) (kiShcrRd S b hw1) rfl
    (fun y => ((kiShcrW S).cIn₂.encode y).length ≤ keyIndNIO n) (kiShcrW S) (n := nQ)
    (keyIndKindCounts b) (pqEMF w) (pqECNatAuthPrim w hw1 keyIndAnsCap)
    (canonKiShcrHNatRC2Of S b hw n (canonKeyIndHeadlineFuels S b n))
    (canonKeyIndHeadlineFuels S b n).shcrKsPre (canonKeyIndHeadlineFuels S b n).shcrKsPost
    (fun t => (SignalPqxdh.Security.keyIndQueryKind t).isLt)
    P.Inv₁ P.Reach₁ P.InvD P.ReachD P.InvP P.ReachP P.Inv₂ P.Reach₂ oa x₁
    (hPh (hQ _) (P.init x₁ hx₁))
    (fun v hv => P.reachInit x₁ hx₁ v (hgs (hQ _) hv))
    (fun k r sn s t kk hk hr hq hI hR => hPh (hQ _) (P.pre k r sn s t kk hk hr hq hI hR))
    (fun k r s t kk hk hr hq hR v hv => by
      have h' := P.reachPre k r s t kk hk hr hq hR v (hgs (hQ _) hv)
      rcases v with ⟨_, _⟩ | ⟨_, _, _⟩ <;> exact h')
    (fun k r sn s bb hI hR => hPh (hQ _) (P.cd k r sn s hI hR bb))
    (fun k r s bb hR v hv => P.reachCD k r s bb hR v (hgs (hQ _) hv))
    (fun bb sn s hI hR y hy => hPh (hQ _) (P.done bb sn s hI hR y hy))
    (fun r t sn pv s hI hR y hy => hPh (hQ _) (P.res r t sn pv s hI hR y hy))
    (fun r t pv s hR y hy v hv => P.reachRes r t pv s hR y hy v (hgs (hQ _) hv))
    (fun y k r sn s t kk hk hr hq hI hR => hPh (hQ _) (P.post y k r sn s t kk hk hr hq hI hR))
    (fun y k r s t kk hk hr hq hR v hv => P.reachPost y k r s t kk hk hr hq hR v (hgs (hQ _) hv))
    (fun y k r sn s hI hR bb => hPh (hQ _) (P.postFin y k r sn s hI hR bb))
    hFit hrem0

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrDynX
