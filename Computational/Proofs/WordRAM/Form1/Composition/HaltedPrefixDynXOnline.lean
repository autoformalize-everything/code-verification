/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedInit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem  -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.DH.X25519Group
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.PrefixRedHalted
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeDynXKiStart
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeDynXLocalSm
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import ProofLib.Solvers

/-!
# Online `exactX` Assembly & `PrefixTrackAInv` Reachability Bridge (`HaltedPrefixDynXOnline`, #67)

Untrusted, proofs only (`Computational/Proofs/`, `std3` axioms, zero option raises).
Exports `prefix_XF_reach2_trackAInv_le`, `guarded_XS1_online_trackA_le`, and `guarded_XS2_online_trackA_le`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXOnline

open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMWidthOK RAMWordWindow)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open CryptoVerification.E2E (bhE2ECostBudgetByKindN bhE2ECostBudgetMin bhQueryKind
  e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind
  modelWireMin)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig TwoStageCostedReduction Ty Var atomicE2EOps
  atomicPureOps atomicSig e2eSessionTargetIface prefixCtxT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixKiStepHaltedC)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeDynXKiStart (dynX_prefixHandlePost_ctl_le
  dynX_prefixHandlePost_extSm_le dynX_prefixHandlePre_ctl_le dynX_prefixKiStepHaltedC_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeDynXLocalSm (dynX_haltedStepLocalSmC_reach1_le
  dynX_haltedStepLocalSmC_reach2_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compFullEMFInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl e2eTargetGameCodecSat_qenc_inr haltedPurePrefixRed2Sat
  haltedPurePrefixRed2Sat_queriesIn_active)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPhaseWrappers (two_pow_28_le_sessionIOBound)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds (PrefixTrackAInv
  dynX_liftPureRed2_handlePost dynX_liftPureRed2_handlePre exactX_le_dynX_tight
  liftE_eq_ret_of_qFree prefix_XF_trackAInv_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (Bundle32OkProp
  guardPurePrefixRed2 haltedPurePrefixRed2Guarded qEncBundle32OkPureE qEncBundle32OkPureE_eval
  qEncBundle32OkPureE_exprExtra_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSat (PrefixReach1Inv
  PrefixReach2Inv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem (PrefixCanonicalPreInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  e2eSessionTargetIfaceR prefixSampCode)

/-! ## §1. `PrefixTrackAInv` Reachability Bridge & `Rp.finish` (`cXF = 2000`) Closer -/

theorem prefix_XF_reach2_trackAInv_le {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (hS : SetupFits32 S) (hnMin : modelWireMin ≤ n)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ) :
    let hw0 := hwPos hWin; let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k
    ∀ m s bOut (y : Bool), m ≤ qTot →
      PrefixReach2Inv S ℓ nIO b qStart qTot (PrefixTrackAInv S ℓ b qStart) m s →
      exactX qcs.A E EC Rp.finish (.cons s (.cons bOut (.cons y .nil))) ≤
        2000 * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
          (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) :=
  fun _ s bOut y _ hs =>
    (prefix_XF_trackAInv_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hnMin b qStart _ _ k s hs.2 bOut y).1

/-! ## §2. Generic Dispatch Combinators & Guarded `+ 39` Lift -/

section DispatchHelpers
variable {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} {hw0 : 0 < w} (MP : ModelPrimArgs ℓ Pt)
  {A0 : AnsPred (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _))}
  {W0 : SiteD (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _))}

local notation "CP" Γ:arg u:arg =>
  Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (e2eSessionTargetIface ℓ Pt) Γ u

private abbrev liftRS {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)} (C : CP Γ u) :=
  liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (reSampC (e2eSessionReSampFn ℓ Pt w hw0) C)

private theorem dynX_liftRS_comp_eq {Γ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)}
    {C₁ C₂ : CP Γ u} (h : C₁ = C₂) (ρ : Env Γ) {B : ℕ}
    (hB : dynX A0 W0 (liftRS MP C₂) ρ ≤ B) : dynX A0 W0 (liftRS MP C₁) ρ ≤ B := h ▸ hB

private theorem dynX_liftRS_caseSum_inl {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ u : Ty (atomicSig ℓ Pt)}
    (v : Var Γ (.sum t₁ t₂)) (L : CP (t₁ :: Γ) u) (R : CP (t₂ :: Γ) u)
    (ρ : Env Γ) (x : t₁.denote) (hv : ρ.get v = .inl x) {B : ℕ}
    (hL : dynX A0 W0 (liftRS MP L) (.cons x ρ) ≤ B) :
    dynX A0 W0 (liftRS MP (.caseSum (.var v) L R)) ρ ≤ B := by
  change dynX A0 W0 (.caseSum (.var v) (liftRS MP L) (liftRS MP R)) ρ ≤ B
  dsimp only [dynX, exprWork, Expr.eval]; rw [hv]; simpa only [Sum.elim_inl, Nat.zero_add] using hL

private theorem dynX_liftRS_caseSum_inr {Γ : List (Ty (atomicSig ℓ Pt))} {t₁ t₂ u : Ty (atomicSig ℓ Pt)}
    (v : Var Γ (.sum t₁ t₂)) (L : CP (t₁ :: Γ) u) (R : CP (t₂ :: Γ) u)
    (ρ : Env Γ) (y : t₂.denote) (hv : ρ.get v = .inr y) {B : ℕ}
    (hR : dynX A0 W0 (liftRS MP R) (.cons y ρ) ≤ B) :
    dynX A0 W0 (liftRS MP (.caseSum (.var v) L R)) ρ ≤ B := by
  change dynX A0 W0 (.caseSum (.var v) (liftRS MP L) (liftRS MP R)) ρ ≤ B
  dsimp only [dynX, exprWork, Expr.eval]; rw [hv]; simpa only [Sum.elim_inr, Nat.zero_add] using hR

private theorem dynX_liftRS_bind_ret0 {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (C : CP Γ a) (e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (a :: Γ) b)
    (ρ : Env Γ) (hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) e = true)
    (hwk : ∀ x, exprWork W0.f e (.cons x ρ) = 0) :
    dynX A0 W0 (liftRS MP (.bind C (.ret e))) ρ ≤ dynX A0 W0 (liftRS MP C) ρ := by
  change dynX A0 W0 (.bind (liftRS MP C) (liftE _ _ _ _ e)) ρ ≤ _
  rw [liftE_eq_ret_of_qFree _ _ _ _ e hqf]
  dsimp only [dynX]; rw [← Nat.add_zero (dynX A0 W0 _ ρ)]
  exact Nat.add_le_add_left (csSup_le' (by rintro _ ⟨x, _, rfl⟩; exact le_of_eq (hwk x))) _

private theorem dynX_liftRS_ite_eqN {Γ : List (Ty (atomicSig ℓ Pt))} {τ u : Ty (atomicSig ℓ Pt)} (m : ℕ)
    (T F : CP (.prod .nat τ :: Γ) u) (ρ : Env (.prod .nat τ :: Γ)) {B : ℕ}
    (hT : dynX A0 W0 (liftRS MP T) ρ ≤ B) (hF : dynX A0 W0 (liftRS MP F) ρ ≤ B) :
    dynX A0 W0 (liftRS MP (.ite (.eqN (.fst .v0) (.nat m)) T F)) ρ ≤ B := by
  change dynX A0 W0 (.ite (.eqN (.fst .v0) (.nat m)) (liftRS MP T) (liftRS MP F)) ρ ≤ B
  refine (le_of_eq (Nat.zero_add _)).trans ?_; split_ifs <;> assumption

end DispatchHelpers

private theorem guardPurePrefixRed2_exactX_le_add39 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hWin : RAMWordWindow w)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (A : AnsPred I) (EC : ExtCodeC (atomicPureOps ℓ Pt) I)
    (Rp : TwoStageCostedReduction (atomicPureOps ℓ Pt) I (BhG S ℓ) (e2eTargetGameCodecSat S ℓ Pt w)
      .unit .unit .bool (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)
    (s : Rp.σ.denote) (t : (BhG S ℓ).Domain) :
    let E := compFullEMFInst ℓ Pt w hWin; let Cd := e2eTargetGameCodecSat S ℓ Pt w
    let Rp' := guardPurePrefixRed2 S ℓ w Rp
    exactX A E EC Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ≤
        (if Bundle32OkProp t then exactX A E EC Rp.handlePre (.cons s (.cons (Cd.qenc t) .nil)) else 0) + 39 ∧
      exactX A E EC Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ≤
        (if Bundle32OkProp t then exactX A E EC Rp.handlePost (.cons s (.cons (Cd.qenc t) .nil)) else 0) + 39 := by
  intro E Cd Rp'
  let ρ0 : Env [Rp.σ, (e2eTargetGameCodec S ℓ Pt).Q] := .cons s (.cons (Cd.qenc t) .nil)
  have hgX : exprExtra E (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)) ρ0 ≤ 39 :=
    qEncBundle32OkPureE_exprExtra_le (Pt := Pt) S ℓ w hWin ρ0
  have hev := qEncBundle32OkPureE_eval (Pt := Pt) S ℓ w (σ := Rp.σ) s t
  constructor <;> (
    change exprExtra E (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)) ρ0 +
      (if (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).eval ρ0 = true then _ else 0) ≤
      (if Bundle32OkProp t then _ else 0) + 39
    rw [hev]; by_cases hb : Bundle32OkProp t <;>
      simp only [hb, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;>
      [exact (Nat.add_comm _ _).le.trans (Nat.add_le_add_left hgX _); bound_solve])

private theorem guarded_lift_486 {ℓ qep n M xGuard xSat : ℕ} {P : Prop} [Decidable P]
    (hLift : xGuard ≤ (if P then xSat else 0) + 39)
    (hSat : P → xSat ≤ 22000 * M + 485 * (sessionIOBound ℓ qep n + 1)) :
    xGuard ≤ 22000 * M + 486 * (sessionIOBound ℓ qep n + 1) := by
  have hn := two_pow_28_le_sessionIOBound ℓ qep n
  by_cases h : P
  · have hs := hSat h; simp only [h, ↓reduceIte] at hLift; bound_solve
  · simp only [h, ↓reduceIte] at hLift; bound_solve

/-! ## §3. Unconditional Guarded Stage-1 & Stage-2 Online `exactX` Closers -/

section OnlineTrackA
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [BitCodec Pt] [Inhabited Pt]
  (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
  (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
  (hS : SetupFits32 S) (hℓ : ℓ < 10 ^ 6)
  (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) (k : ℕ)
  (hW : RAMWidthOK w (2 * (modelRAMTime S ℓ qep b qStart qs (sessionIOBound ℓ qep n) +
    modelRAMTimeByKind S ℓ qep b qStart qs (sessionIOBound ℓ qep n))) (sessionIOBound ℓ qep n))

include hS hℓ hW

theorem guarded_XS1_online_trackA_le :
    let hw0 := hwPos hWin; let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w; let R_pre := PrefixCanonicalPreInv S ℓ b qStart k (Pt := Pt)
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
      PrefixReach1Inv S ℓ nIO b qStart qTot (PrefixTrackAInv S ℓ b qStart) R_pre (m + 1) s →
      exactX qcs.A E EC Rp'.handlePre (.cons s (.cons (Cd.qenc t) .nil)) ≤
        22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 486 * (nIO + 1) := by
  intro hw0 nIO qDR qInst qTot qcs E EC Rp' R_orig Cd R_pre m t s ht _ hm hs
  refine guarded_lift_486 (guardPurePrefixRed2_exactX_le_add39 S ℓ w hWin qcs.A EC
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k) s t).1 fun hb32 => ?_
  refine (exactX_le_dynX_tight qep w n MP hWin hLaw hPtW hP hSpqr _
    (haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w hw0 b qStart qDR qInst k).handlePre _).trans
    ((dynX_liftPureRed2_handlePre S ℓ w MP hw0 qcs R_orig _).le.trans ?_)
  have hMM : min R_orig.handlePre.cost R_orig.handlePost.cost ≤ max R_orig.handlePre.cost R_orig.handlePost.cost :=
    (Nat.min_le_left _ _).trans (Nat.le_max_left _ _)
  let b_on := onlineClampedBudget b; let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
  have hPreDef : R_orig.handlePre = .caseSum .v1
    (.caseSum .v0 (.bind (prefixKiStepHaltedC subs0 b_on .v2 .v0) (.ret (.inl .v0)))
      (.bind (subs0.localStartHaltedC b_on qStart true .v2 .v0)
        (.bind (subs0.promoteSlotKC nInst (.nat (min k nInst)) (.fst .v0) (.fst (.snd .v0)))
          (.caseSum .v0 (.ret (.inl (.pair (.inl (.inr (.fst .v0))) (.pair (.snd .v0) (.snd (.snd .v2))))))
            (.ret (.inr (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) (.snd (.snd .v2)))))))))))
    (.bind (subs0.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))
      (.ret (.inl (.pair (.inr (.fst .v0)) (.snd .v0))))) := rfl
  refine dynX_liftRS_comp_eq MP hPreDef _ ?_
  rcases t with (kq | cq) | ⟨i, sq⟩
  · have hq := e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl kq)
    change dynX _ _ _ (.cons s (.cons (Cd.qenc _) .nil)) ≤ _; rw [hq]
    refine dynX_liftRS_caseSum_inl MP (.succ .zero) _ _ _ _ rfl (dynX_liftRS_caseSum_inl MP .zero _ _ _ _ rfl
      ((dynX_liftRS_bind_ret0 MP _ _ _ rfl fun _ => rfl).trans
        ((dynX_prefixKiStepHaltedC_le S ℓ MP qep w n hS hWin hLaw hPtW hP hSpqr b qStart qDR qInst k
          s hs.2.1 kq ht hb32 _ rfl rfl).trans (Nat.add_le_add (Nat.mul_le_mul_left 22000 hMM) (by bound_solve)))))
  · rcases cq with ⟨sid⟩
    have hq := e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inr (.startDR sid))
    change dynX _ _ _ (.cons s (.cons (Cd.qenc _) .nil)) ≤ _; rw [hq]
    refine dynX_liftRS_caseSum_inl MP (.succ .zero) _ _ _ _ rfl (dynX_liftRS_caseSum_inr MP .zero _ _ _ _ rfl
      ((dynX_prefixHandlePre_ctl_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS b qStart qDR qInst k s hs.2.1 sid).trans
        (Nat.add_le_add (Nat.mul_le_mul_left 22000 hMM) (by bound_solve))))
  · have hq := e2eTargetGameCodecSat_qenc_inr S ℓ Pt w i sq
    change dynX _ _ _ (.cons s (.cons (Cd.qenc _) .nil)) ≤ _; rw [hq]
    refine dynX_liftRS_caseSum_inr MP (.succ .zero) _ _ _ _ rfl
      ((dynX_liftRS_bind_ret0 MP _ _ _ rfl fun _ => rfl).trans
        (dynX_haltedStepLocalSmC_reach1_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ b qStart qs k hW m i sq s ht hm hs))

theorem guarded_XS2_online_trackA_le :
    let hw0 := hwPos hWin; let nIO := sessionIOBound ℓ qep n
    let qDR := ∑ i ∈ Finset.range qStart, qs i; let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w hw0) qcs.qc
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k
    let Cd := e2eTargetGameCodecSat S ℓ Pt w
    ∀ m t s, (BitCodec.encode t).length ≤ nIO → bhQueryKind t = 0 → m < qTot →
      PrefixReach2Inv S ℓ nIO b qStart qTot (PrefixTrackAInv S ℓ b qStart) (m + 1) s →
      exactX qcs.A E EC Rp'.handlePost (.cons s (.cons (Cd.qenc t) .nil)) ≤
        22000 * max R_orig.handlePre.cost R_orig.handlePost.cost + 486 * (nIO + 1) := by
  intro hw0 nIO qDR qInst qTot qcs E EC Rp' R_orig Cd m t s ht _ hm hs
  refine guarded_lift_486 (guardPurePrefixRed2_exactX_le_add39 S ℓ w hWin qcs.A EC
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k) s t).2 fun hb32 => ?_
  refine (exactX_le_dynX_tight qep w n MP hWin hLaw hPtW hP hSpqr _
    (haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w hw0 b qStart qDR qInst k).handlePost _).trans
    ((dynX_liftPureRed2_handlePost S ℓ w MP hw0 qcs R_orig _).le.trans ?_)
  have hMM : min R_orig.handlePre.cost R_orig.handlePost.cost ≤ max R_orig.handlePre.cost R_orig.handlePost.cost :=
    (Nat.min_le_left _ _).trans (Nat.le_max_left _ _)
  let b_on := onlineClampedBudget b; let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
  have hPostDef : R_orig.handlePost = .caseSum .v1
    (.caseSum .v0 (prefixKiStepHaltedC subs0 b_on .v2 .v0)
      (.bind (subs0.localStartHaltedC b_on qStart false .v2 .v0) (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
    (.ite (.eqN (.fst .v0) (.nat (min k nInst)))
      (.bind (subs0.extSmStepC b_on qStart (.nat (min k nInst)) (.fst .v1) (.snd .v0))
        (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
      (.bind (subs0.haltedStepLocalSmC b_on qStart qInst qep .v1 (.fst .v0) (.snd .v0))
        (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))) := rfl
  refine dynX_liftRS_comp_eq MP hPostDef _ ?_
  rcases t with (kq | cq) | ⟨i, sq⟩
  · have hq := e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl kq)
    change dynX _ _ _ (.cons s (.cons (Cd.qenc _) .nil)) ≤ _; rw [hq]
    refine dynX_liftRS_caseSum_inl MP (.succ .zero) _ _ _ _ rfl (dynX_liftRS_caseSum_inl MP .zero _ _ _ _ rfl
      ((dynX_prefixKiStepHaltedC_le S ℓ MP qep w n hS hWin hLaw hPtW hP hSpqr b qStart qDR qInst k
        s hs.2 kq ht hb32 _ rfl rfl).trans (Nat.add_le_add (Nat.mul_le_mul_left 22000 hMM) (by bound_solve))))
  · rcases cq with ⟨sid⟩
    have hq := e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inr (.startDR sid))
    change dynX _ _ _ (.cons s (.cons (Cd.qenc _) .nil)) ≤ _; rw [hq]
    refine dynX_liftRS_caseSum_inl MP (.succ .zero) _ _ _ _ rfl (dynX_liftRS_caseSum_inr MP .zero _ _ _ _ rfl
      ((dynX_prefixHandlePost_ctl_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS b qStart qDR qInst k s hs.2 sid).trans
        (Nat.add_le_add (Nat.mul_le_mul_left 22000 hMM) (by bound_solve))))
  · have hq := e2eTargetGameCodecSat_qenc_inr S ℓ Pt w i sq
    change dynX _ _ _ (.cons s (.cons (Cd.qenc _) .nil)) ≤ _; rw [hq]
    refine dynX_liftRS_caseSum_inr MP (.succ .zero) _ _ _ _ rfl
      (dynX_liftRS_ite_eqN MP (min k nInst) _ _ _
        ((dynX_prefixHandlePost_extSm_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS b qStart qDR qInst k
          i (min i (2 ^ (w - 2))) s hs.2 sq ht).trans (Nat.add_le_add (Nat.mul_le_mul_left 22000 hMM) (by bound_solve)))
        ((dynX_liftRS_bind_ret0 MP _ _ _ rfl fun _ => rfl).trans
          (dynX_haltedStepLocalSmC_reach2_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr hS hℓ b qStart qs k hW m i sq s ht hm hs)))

end OnlineTrackA

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXOnline
