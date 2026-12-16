/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.CompositionHaltedReds  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PqxdhSimTypes  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PrefixRedHalted  -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind  -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.CompRegimePrefixSupp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst1  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.Inst2  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSim
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.HaltedStartSessionSim
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

/-!
# Unified Stage-1 & Stage-2 Closed Semantic/Answer Package (`HaltedPrefixPreClosed`)

Consolidates session-start / slot-promotion `PSuppNF` triples (`localStartHaltedClampedC`,
`promoteSlotKC`), closed Stage-1 `handlePre` (`handlePre_closed_sem_and_ansPost`), and closed
Stage-2 `handlePost` (`prefixKiPostArm_kiRespLen`, `prefixStartPostArm_kiRespLen`,
`handlePost_closed_reach2Sem`, `handlePost_closed_honest_ans`) at `R_st := PrefixKiRespLenInv`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed

open scoped BigOperators
open _root_.MainSecurity (BitCodec RAMWordWindow ShortAnsAt)
open _root_.SignalPqxdh (KeyIndQuery QueryBudget Setup keyIndSpec)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (BHDRCtlQuery bhTargetGameSpec e2eTargetGameCodec)
open CryptoVerification.E2E.Costed (BV256 FinT e2eOps e2eSig keyIndRT)
open CryptoVerification.E2E.Costed renaming sidT → e2eSidT, e2eSessionTargetIface → e2eSessIface
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG)
open _root_.ReductionDsl (Comp Env Expr TwoStageCostedReduction Ty Var atomicE2EOps atomicPureOps
  atomicSig e2eSessionTargetIface keyIndQT keyIndQenc liftRen prefixCtxT sidT sidV smQenc smQT smRT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (prefixSubprogramsHalted redsHalted)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSim (haltedStepLocalSmGenC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy extSmStepHaltedC
  localStartBodyClampedC localStartHaltedClampedC sessHTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (lift1Comp liftSessionComp)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux renaming liftE2EExpr → liftE2EAux
open Computational.Proofs.E2E.Dsl.HaltedStartSessionSim (liftE2EExpr)
open Computational.Proofs.E2E.Dsl.M3Interfaces (drvSetStE e2eDrvStateTy)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (e2eKeyIndStateTy stepAIface)
open Computational.Proofs.E2E.Dsl.PrefixRedHalted (prefixKiStepHaltedC)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (onlineClampedBudget)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (finishStartSpkC)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (finishStartSpkGenE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy renComp
  renExpr wk1Comp)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftC liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (eq_of_mem_gsupp_retW)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Form1.Composition.AbstractBridge (BhAnsWordWFSat bhAnsBudgetTight)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
  (mem_gsupp_caseOpt_none mem_gsupp_caseOpt_some mem_gsupp_of_comp_eq)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (compKindAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindCore (GsTransWF KindGsInv)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindFsSem (FinishSpkBodyPostShp
  finishStartSpkGen_sem mem_take_snoc snocTrack_sem)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimeKindSupp (KESuppNF KSuppNF)
open Computational.Proofs.WordRAM.Form1.Composition.CompRegimePrefixSupp (PrefixKiRespLenInv
  PrefixListClamps PromoteSlotKPost haltedStepLocalSmGenC_insts_len_le
  localStartHaltedClampedC_pres_keyLen_and_clamps localStartHaltedClampedC_pres_kiRespLen
  prefixKiStepHaltedC_prefixSem_anyA promoteSlotKHaltedC_prefixSem)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedKindStepWalk (KO stOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixAnsOK (bhAns_of_prefixHandleAnsPost
  prefixHandleAnsPost_guard_dflt prefixQTot)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedSim (Bundle32OkProp
  haltedPurePrefixRed2Guarded qEncBundle32OkPureE qEncBundle32OkPureE_eval)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSem (CSuppNF PSuppNF
  gsupp_liftPureRed2_handlePre gsupp_liftPureRed2_phases lowerPrefixOpC lowerPrefixOpC_bind
  lowerPrefixOpC_caseOpt_of_qFree lowerPrefixOpC_caseSum_of_qFree lowerPrefixOpC_ite_of_qFree
  lowerPrefixOpC_ret_of_qFree prefixOpIface)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSplit (PrefixHandleAnsPost
  PrefixKeyLenInv PrefixReach1 PrefixReach1Sem PrefixReach2 PrefixReach2Sem PrefixReachPSem
  PrefixStateSem ghostSnapWFW_mono prefixAnsShpFs prefixReach1_iff prefixReach2_iff
  prefixStateSem_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSmSem (ExtSmDrvPost MPrimGuardOn
  PESuppNF PrefixSessHonestAns eval_mem_pesupp_of_qFree extSmDrvPost_preserves
  extSmStepHaltedC_drvPost extSmStepHaltedC_honest_resp haltedStepLocalSm_prefixSmSem
  pSuppNF_of_kSuppNF_sameKeySessNoQ pesupp_of_qFree pesupp_pair psupp_bind psupp_caseOpt_any)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn prefixLiftIface)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.FsSim2Base (AnsPred.inl)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW)

private abbrev PfxSig (S : Setup) (ℓ : ℕ) (Pt : Type) := PrefixExecSigmaTy S ℓ Pt
private abbrev Cd0 (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] := e2eTargetGameCodec S ℓ Pt
private abbrev CdS (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :=
  e2eTargetGameCodecSat S ℓ Pt w
private abbrev RTbl (ℓ : ℕ) (Pt : Type) (MP : ModelPrimArgs ℓ Pt) := modelRawTbl ℓ Pt (SessG ℓ) MP
private abbrev ev0 {S₀ : _root_.ReductionDsl.Sig} {Γ : List (Ty S₀)} {a : Ty S₀}
    (ρ : Env (a :: Γ)) : a.denote := ρ.get .zero
private abbrev ev1 {S₀ : _root_.ReductionDsl.Sig} {Γ : List (Ty S₀)} {a b : Ty S₀}
    (ρ : Env (a :: b :: Γ)) : b.denote := ρ.get (.succ .zero)
private abbrev ev2 {S₀ : _root_.ReductionDsl.Sig} {Γ : List (Ty S₀)} {a b c : Ty S₀}
    (ρ : Env (a :: b :: c :: Γ)) : c.denote := ρ.get (.succ (.succ .zero))

/-! ## §1. Start/Promote Helpers & `pSuppNF_renComp_liftRet_of_kESuppNF` -/

section StartHelpers

private theorem liftE2EExpr_eq {ℓ : ℕ} {Pt : Type} {P : _root_.SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    ∀ {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
      (e : Expr (e2eOps ℓ P C K decT encT) Γ t),
      liftE2EAux (Pt := Pt) e = liftE2EExpr (Pt := Pt) e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => rfl
  | _, _, .some a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .len a
  | _, _, .not a | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .tconst a => by
      simp only [liftE2EAux, liftE2EExpr, liftE2EExpr_eq a]
  | _, _, .pair a b | _, _, .cons a b | _, _, .appendL _ a b | _, _, .take a b | _, _, .and a b
  | _, _, .eqN a b | _, _, .lt a b | _, _, .add a b | _, _, .sub a b | _, _, .letE a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b => by
      simp only [liftE2EAux, liftE2EExpr, liftE2EExpr_eq a, liftE2EExpr_eq b]
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      simp only [liftE2EAux, liftE2EExpr, liftE2EExpr_eq a, liftE2EExpr_eq b, liftE2EExpr_eq c]
  | _, _, .op o a => by
      dsimp only [liftE2EAux, liftE2EExpr]; rw [liftE2EExpr_eq a]
      rcases o with o | cc | c <;> [cases o <;> rfl; cases cc <;> rfl; cases c <;> rfl]

private theorem finishStartSpkGenIdxFull_sem {S : Setup} {ℓ w cap : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} (hWin : RAMWordWindow w) (qS nP nB nO nS : ℕ)
    {Γ : List (Ty (e2eSig ℓ))} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (bModeE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (.opt .bool))
    (σE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ (e2eDrvStateTy S ℓ))
    (argsE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ
      (.prod (e2eSidT S) (.prod keyIndRT (.prod keyIndRT BV256))))
    (hq : qFree (modelRawTbl ℓ Pt (keyIndSpec S) MP)
      (liftE2EExpr (Pt := Pt) (.pair (.pair bModeE σE) argsE)) = true) :
    KESuppNF S ℓ MP w (hwPos hWin) (compKindAnsPred S ℓ Pt MP w (hwPos hWin) cap) P
      (liftE2EExpr (Pt := Pt) (finishStartSpkGenE qS nP nB nO nS bModeE σE argsE))
      (fun ρ y =>
        (y.1 = none → y.2 = (liftE2EExpr (Pt := Pt) σE).eval ρ) ∧
        (∀ i : ℕ, y.1 = some i →
          i = ((liftE2EExpr (Pt := Pt) σE).eval ρ).2.2.2.1.length ∧
          y.2.2.2.2.1.length ≤ ((liftE2EExpr (Pt := Pt) σE).eval ρ).2.2.2.1.length + 1)) := by
  let argE := liftE2EExpr (Pt := Pt) (Expr.pair (Expr.pair bModeE σE) argsE)
  refine KESuppNF.letE (Ra := fun ρ p => p = argE.eval ρ)
    (KESuppNF.of_qFree hq fun _ _ => rfl) ?_
  refine KESuppNF.caseOpt (Re := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
  · refine KESuppNF.of_qFree rfl fun ρ hP => ?_
    match ρ, hP with
    | .cons p ρ', ⟨⟨_, hRa⟩, _⟩ =>
      change p = argE.eval ρ' at hRa; subst hRa
      exact ⟨fun _ => rfl, fun i hi => nomatch (show (none : Option ℕ) = some i from hi)⟩
  · refine KESuppNF.caseOpt (Re := fun _ _ => True) (fun _ _ _ _ => trivial) ?_ ?_
    · refine KESuppNF.of_qFree rfl fun ρ hP => ?_
      match ρ, hP with
      | .cons _ (.cons p ρ'), ⟨⟨⟨_, hRa⟩, _⟩, _⟩ =>
        change p = argE.eval ρ' at hRa; subst hRa
        exact ⟨fun _ => rfl, fun i hi => nomatch (show (none : Option ℕ) = some i from hi)⟩
    · refine KESuppNF.of_qFree rfl fun ρ hP => ?_
      match ρ, hP with
      | .cons s (.cons _ (.cons p ρ')), ⟨⟨⟨_, hRa⟩, _⟩, _⟩ =>
        change p = argE.eval ρ' at hRa; subst hRa
        refine ⟨fun hn => (nomatch (show (some _ : Option ℕ) = none from hn)), fun i hi => ?_⟩
        cases hi; refine ⟨rfl, ?_⟩
        change (List.take (qS + 1)
            (((liftE2EExpr (Pt := Pt) σE).eval ρ').2.2.2.1 ++ [s.1])).length ≤ _
        simpa only [List.length_append, List.length_singleton, envTl_cons] using
          List.length_take_le' (qS + 1)
            (((liftE2EExpr (Pt := Pt) σE).eval ρ').2.2.2.1 ++ [s.1])

private theorem pesupp_caseOpt {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr (KO ℓ MP) Γ (.opt a))
    {en : Expr (KO ℓ MP) Γ t} {es : Expr (KO ℓ MP) (a :: Γ) t}
    {Re : Env Γ → Option a.denote → Prop} {R : Env Γ → t.denote → Prop}
    (he : PESuppNF ℓ Pt MP w hw0 A P e Re)
    (hn : PESuppNF ℓ Pt MP w hw0 A (fun ρ => P ρ ∧ Re ρ none) en R)
    (hs : PESuppNF ℓ Pt MP w hw0 A (fun ρ' => P (envTl ρ') ∧ Re (envTl ρ') (some (envHd ρ'))) es
      (fun ρ' y => R (envTl ρ') y)) :
    PESuppNF ℓ Pt MP w hw0 A P (.caseOpt e en es) R := by
  by_cases hq : qFree (RTbl ℓ Pt MP) (.caseOpt e en es) = true
  · obtain ⟨hqe_n, hqs⟩ := Bool.and_eq_true_iff.1 hq
    obtain ⟨hqe, hqn⟩ := Bool.and_eq_true_iff.1 hqe_n
    refine pesupp_of_qFree hq fun ρ hP => ?_
    have hRe := he ρ hP _ (eval_mem_pesupp_of_qFree A e hqe ρ); dsimp only [Expr.eval]
    rcases hEv : e.eval ρ with _ | x <;> rw [hEv] at hRe
    · exact hn ρ ⟨hP, hRe⟩ _ (eval_mem_pesupp_of_qFree A en hqn ρ)
    · exact hs (.cons x ρ) ⟨hP, hRe⟩ _ (eval_mem_pesupp_of_qFree A es hqs (.cons x ρ))
  · intro ρ hP y hy
    have hlow : lowerPrefixOpC ℓ Pt MP w hw0 (.ret (.caseOpt e en es)) =
        .bind (lowerPrefixOpC ℓ Pt MP w hw0 (.ret e))
          (.caseOpt (.var .zero) (lowerPrefixOpC ℓ Pt MP w hw0 (.ret en)).wk1
            ((lowerPrefixOpC ℓ Pt MP w hw0 (.ret es)).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      dsimp only [lowerPrefixOpC, reSampC, liftC, liftE, guardQ]
      simp only [Bool.eq_false_iff.2 hq, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨optVal, hopt, hy1⟩ := mem_gsupp_bind (mem_gsupp_of_comp_eq hlow hy)
    have hRe := he ρ hP optVal hopt
    rcases optVal with _ | x
    · exact hn ρ ⟨hP, hRe⟩ y (mem_gsupp_caseOpt_none hy1)
    · exact hs (.cons x ρ) ⟨hP, hRe⟩ y (mem_gsupp_caseOpt_some hy1)

private theorem psupp_ite_of_qFree {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (b : Expr (KO ℓ MP) Γ .bool)
    {c d : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t}
    {R : Env Γ → t.denote → Prop}
    (hq : qFree (RTbl ℓ Pt MP) b = true)
    (hc : PSuppNF ℓ Pt MP w hw0 A (fun ρ => P ρ ∧ b.eval ρ = true) c R)
    (hd : PSuppNF ℓ Pt MP w hw0 A (fun ρ => P ρ ∧ b.eval ρ = false) d R) :
    PSuppNF ℓ Pt MP w hw0 A P (.ite b c d) R := fun ρ hP y hy =>
  CSuppNF.ite hc hd ρ hP y
    (mem_gsupp_of_comp_eq (lowerPrefixOpC_ite_of_qFree ℓ Pt MP w hw0 b c d hq) hy)

private theorem psupp_caseSum_of_qFree {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {MP : ModelPrimArgs ℓ Pt} {w : ℕ} {hw0 : 0 < w}
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)}
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {R : Env Γ → t.denote → Prop}
    (e : Expr (KO ℓ MP) Γ (.sum a b)) (hq : qFree (RTbl ℓ Pt MP) e = true)
    {l : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (a :: Γ) t}
    {r : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (b :: Γ) t}
    (hl : PSuppNF ℓ Pt MP w hw0 A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inl (envHd ρ')) l
      (fun ρ' y => R (envTl ρ') y))
    (hr : PSuppNF ℓ Pt MP w hw0 A (fun ρ' => P (envTl ρ') ∧ e.eval (envTl ρ') = .inr (envHd ρ')) r
      (fun ρ' y => R (envTl ρ') y)) :
    PSuppNF ℓ Pt MP w hw0 A P (.caseSum e l r) R := by
  unfold PSuppNF; rw [lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w hw0 e l r hq]
  exact CSuppNF.caseSum hl hr

theorem pSuppNF_renComp_liftRet_of_kESuppNF {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w capK : ℕ) (hw0 : 0 < w) (MP : ModelPrimArgs ℓ Pt)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w hw0)} (hMPrim : MPrimGuardOn A)
    {Γ₁ : List (Ty (e2eSig ℓ))} {Γ₂ : List (Ty (atomicSig ℓ Pt))} {t : Ty (e2eSig ℓ)}
    (f : ∀ {u}, Var (liftCtx (Pt := Pt) Γ₁) u → Var Γ₂ u)
    (e : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₁ t)
    (P : Env (liftCtx (Pt := Pt) Γ₁) → Prop) {P' : Env Γ₂ → Prop}
    (R : Env (liftCtx (Pt := Pt) Γ₁) → (liftTy (Pt := Pt) t).denote → Prop)
    {R' : Env Γ₂ → (liftTy (Pt := Pt) t).denote → Prop}
    (he : KESuppNF S ℓ MP w hw0 (compKindAnsPred S ℓ Pt MP w hw0 capK) P
      (liftE2EExpr (Pt := Pt) e) R)
    (hpull : ∀ ρ', P' ρ' → ∃ ρ, P ρ ∧
      (∀ ⦃u⦄ (v : Var (liftCtx (Pt := Pt) Γ₁) u), ρ'.get (f v) = ρ.get v) ∧
      ∀ y, R ρ y → R' ρ' y) :
    PSuppNF ℓ Pt MP w hw0 A P'
      (renComp f (liftSessionComp (Pt := Pt) (Comp.ret (I := stepAIface ℓ (e2eSessIface ℓ)) e))) R' := by
  let eLift := liftE2EAux (Pt := Pt) e
  have heK : KSuppNF S ℓ MP w hw0 (compKindAnsPred S ℓ Pt MP w hw0 capK) P (.ret eLift) R := by
    change KESuppNF S ℓ MP w hw0 (compKindAnsPred S ℓ Pt MP w hw0 capK) P eLift R
    dsimp only [eLift]; rw [liftE2EExpr_eq]; exact he
  have hRenK := KSuppNF.renComp f (c := .ret eLift) heK hpull
  exact pSuppNF_of_kSuppNF_sameKeySessNoQ (S := S) capK hMPrim (.ret (renExpr f eLift)) hRenK

end StartHelpers

/-! ## §2. `localStartHaltedClampedC` & `promoteSlotKC` Semantic Closers -/

section LocalStartAndPromote

private def LocalStartDrvOutPost (S : Setup) (ℓ : ℕ) {Pt : Type} (nInst_on : ℕ)
    (d0 : (drvTy S ℓ Pt).denote) (idx? : Option ℕ) (d' : (drvTy S ℓ Pt).denote) : Prop :=
  (d'.2.2.2.1 = d0.2.2.2.1 ∨
    ∃ x, d'.2.2.2.1 = List.take (nInst_on + 1) (d0.2.2.2.1 ++ [x]) ∧
      ∀ gs ∈ x.2.2.2.2.2, GhostSnapWFW 0 gs.1.1 ∧ GhostSnapWFW 0 gs.1.2 ∧ GsTransWF ℓ gs) ∧
  (idx? = none → d'.2.2.2.1 = d0.2.2.2.1) ∧
  (∀ idx, idx? = some idx →
    idx = d0.2.2.2.1.length ∧ d'.2.2.2.1.length ≤ d0.2.2.2.1.length + 1)

private theorem localStartDrvOutPost_of_gen {S : Setup} {ℓ : ℕ} {Pt : Type} (nInst_on : ℕ)
    (d0 σ_mid d' : (drvTy S ℓ Pt).denote) (idx? : Option ℕ)
    (hInstEq : σ_mid.2.2.2.1 = d0.2.2.2.1)
    (hShp : FinishSpkBodyPostShp S ℓ Pt 0 nInst_on σ_mid d')
    (hIdx : (idx? = none → d' = σ_mid) ∧
      (∀ idx, idx? = some idx →
        idx = σ_mid.2.2.2.1.length ∧ d'.2.2.2.1.length ≤ σ_mid.2.2.2.1.length + 1)) :
    LocalStartDrvOutPost S ℓ nInst_on d0 idx? d' := by
  refine ⟨?_, fun hn => (congrArg (fun z => z.2.2.2.1) (hIdx.1 hn)).trans hInstEq, fun idx hi => ?_⟩
  · rcases hShp with rfl | ⟨x, _, rfl, -, -, hx⟩
    · exact Or.inl hInstEq
    · refine Or.inr ⟨x, by rw [hInstEq], fun gs hgs => ?_⟩
      obtain ⟨hg1, hg2, htail⟩ := hx gs hgs
      refine ⟨hg1, hg2, fun r hr => ?_⟩
      have h0 : gs.2.2.2.2.2.2.1 = [] := by change (gs.2.2).2.2.2.2.1 = []; rw [htail]
      rw [h0] at hr; exact absurd hr List.not_mem_nil
  · obtain ⟨h1, h2⟩ := hIdx.2 idx hi; rw [hInstEq] at h1 h2; exact ⟨h1, h2⟩

theorem localStartHaltedClampedC_prefixSem {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    {b b_on : QueryBudget} (hbOn : b_on.q_total ≤ min b.q_on b.q_total)
    (qStart : ℕ) (bm : Bool) {u u' : ℕ} (hu : u ≤ u')
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))))
    (sidE : Expr (KO ℓ MP) Γ (sidT (ℓ := ℓ) (Pt := Pt) S))
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true)
    (hqfSid : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sidE = true)
    {P : Env Γ → Prop}
    (hSem : ∀ ρ, P ρ → PrefixStateSem S ℓ b qStart u (σHE.eval ρ))
    (hGs : ∀ ρ, P ρ → KindGsInv S ℓ (σHE.eval ρ)) :
    PSuppNF ℓ Pt MP w (hwPos hWin) A P (localStartHaltedClampedC b_on qStart bm σHE sidE)
      (fun ρ y =>
        PrefixStateSem S ℓ b qStart u' y.2 ∧ KindGsInv S ℓ y.2 ∧
        (y.1 = none → y.2.1.2.2.2.1 = (σHE.eval ρ).1.2.2.2.1) ∧
        (∀ idx, y.1 = some idx →
          idx = (σHE.eval ρ).1.2.2.2.1.length ∧
          y.2.1.2.2.2.1.length ≤ (σHE.eval ρ).1.2.2.2.1.length + 1) ∧
        ((σHE.eval ρ).1.2.2.2.1.length ≤ 2 ^ 32 + u' →
          PrefixHandleAnsPost ℓ u' (.inl (.inr y.1)))) := by
  let hw0 := hwPos hWin
  let nInst := min qStart (min (min b.q_on b.q_total) S.N_send_tot)
  let nInst_on := min qStart (min b_on.q_total S.N_send_tot)
  let nSpk_on := min b_on.q_total S.N_spk_tot
  have hnInst_le : nInst_on ≤ nInst := min_le_min_left qStart (min_le_min_right S.N_send_tot hbOn)
  have hCore : PSuppNF ℓ Pt MP w hw0 A P (localStartHaltedClampedC b_on qStart bm σHE sidE)
      (fun ρ y => LocalStartDrvOutPost S ℓ nInst_on (σHE.eval ρ).1 y.1 y.2.1 ∧
        (y.2.2 = (σHE.eval ρ).2 ∨
          ∃ sh : (sessHTy ℓ Pt).denote,
            y.2.2 = List.take (nInst_on + 1) ((σHE.eval ρ).2 ++ [sh]) ∧
            (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = [])) := by
    have hqfPair : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair σHE sidE) = true := by
      simp only [qFree, hqfS, hqfSid, Bool.and_self]
    let τp0 : Ty (atomicSig ℓ Pt) :=
      .prod (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt))) (sidT (ℓ := ℓ) (Pt := Pt) S)
    let τout : Ty (atomicSig ℓ Pt) :=
      liftTy (Pt := Pt) (.prod (.prod (.opt .nat) (e2eDrvStateTy S ℓ)) (.opt BV256))
    unfold localStartHaltedClampedC
    refine psupp_bind (a := τp0) (Ra := fun ρ p0 => p0.1 = σHE.eval ρ)
      (pesupp_of_qFree hqfPair fun _ _ => rfl) ?_
    refine psupp_bind (Γ := τp0 :: Γ) (a := τout)
      (Ra := fun ρ1 rBody => LocalStartDrvOutPost S ℓ nInst_on (envHd ρ1).1.1 rBody.1.1 rBody.1.2)
      ?_ ?_
    · unfold lift1Comp wk1Comp localStartBodyClampedC
      refine psupp_bind (Γ := τp0 :: Γ)
        (a := liftTy (Pt := Pt) (.prod (e2eDrvStateTy S ℓ) (e2eSidT S)))
        (Ra := fun ρ1 argVal => argVal.1 = (envHd ρ1).1.1)
        (pesupp_of_qFree rfl fun ρ1 _ => by rcases ρ1 with _ | ⟨_, _⟩; rfl) ?_
      change PSuppNF ℓ Pt MP w hw0 A _ (.caseOpt _ _ _) _
      refine psupp_caseOpt_any _ (fun _ _ _ _ => trivial) ?_ ?_
      · change PSuppNF ℓ Pt MP w hw0 A _ (.ret _) _
        refine pesupp_of_qFree rfl fun ρ2 h => ?_
        rcases ρ2 with _ | ⟨argVal, ρ1⟩; have harg : argVal.1 = (envHd ρ1).1.1 := h.1.2
        change LocalStartDrvOutPost S ℓ nInst_on (envHd ρ1).1.1 none argVal.1
        rw [harg]; exact ⟨Or.inl rfl, fun _ => rfl, fun _ hi => nomatch hi⟩
      · change PSuppNF ℓ Pt MP w hw0 A _ (.bind _ _) _
        refine psupp_bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
        change PSuppNF ℓ Pt MP w hw0 A _ (.ite _ _ _) _
        refine psupp_ite_of_qFree _ rfl ?_ ?_
        · change PSuppNF ℓ Pt MP w hw0 A _ (.bind _ _) _
          refine psupp_bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
          change PSuppNF ℓ Pt MP w hw0 A _ (.bind _ _) _
          refine psupp_bind (Ra := fun _ _ => True) (fun _ _ _ _ => trivial) ?_
          change PSuppNF ℓ Pt MP w hw0 A _ (.bind _ _) _
          let τ0 : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) (e2eSidT S)
          let τuj : Ty (e2eSig ℓ) :=
            .prod (FinT S.N_id) (FinT S.N_recv)
          let τr : Ty (e2eSig ℓ) := .prod keyIndRT (e2eKeyIndStateTy ℓ S)
          let Γ_fin0 : List (Ty (e2eSig ℓ)) := [BV256, τr, τr, τuj, τ0]
          let σMidE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ_fin0
              (e2eDrvStateTy S ℓ) :=
            drvSetStE (.fst (.var (.succ (.succ (.succ (.succ .zero)))))) (.snd (.var (.succ .zero)))
          let argsFinE : Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ_fin0
              (.prod (e2eSidT S) (.prod keyIndRT (.prod keyIndRT BV256))) :=
            .pair (.snd (.var (.succ (.succ (.succ (.succ .zero))))))
              (.pair (.fst (.var (.succ (.succ .zero)))) (.pair (.fst (.var (.succ .zero))) (.var .zero)))
          refine psupp_bind (Γ := liftCtx (Pt := Pt) Γ_fin0 ++ τp0 :: Γ)
            (a := liftTy (Pt := Pt) (.prod (.opt .nat) (e2eDrvStateTy S ℓ)))
            (Ra := fun ρ6 rFin =>
              LocalStartDrvOutPost S ℓ nInst_on
                (envHd (envTl (envTl (envTl (envTl (envTl ρ6)))))).1.1 rFin.1 rFin.2) ?_ ?_
          · unfold finishStartSpkC
            refine pSuppNF_renComp_liftRet_of_kESuppNF S ℓ w (2 ^ 17) hw0 MP hMPrim
              (Γ₁ := Γ_fin0) (t := .prod (.opt .nat) (e2eDrvStateTy S ℓ)) _ _ (fun _ => True)
              (fun ρs rFin =>
                LocalStartDrvOutPost S ℓ nInst_on (ρs.get (.succ (.succ (.succ (.succ .zero))))).1
                  rFin.1 rFin.2) ?_ fun ρ6 hp => ?_
            · refine KESuppNF.conseq
                (KESuppNF.and
                  (finishStartSpkGen_sem (S := S) (MP := MP) (cap := 2 ^ 17) (Γ := Γ_fin0) hWin
                    (epMax := 0) (Nat.zero_le _) nInst_on b_on.q_total nSpk_on b_on.q_total
                    b_on.q_total (.some (.bool bm)) σMidE argsFinE rfl)
                  (finishStartSpkGenIdxFull_sem (S := S) (MP := MP) (cap := 2 ^ 17) (Γ := Γ_fin0)
                    hWin nInst_on b_on.q_total nSpk_on b_on.q_total b_on.q_total
                    (.some (.bool bm)) σMidE argsFinE rfl))
                (fun _ _ => trivial) fun ρs rFin _ ⟨hShp, hIdx⟩ =>
                  localStartDrvOutPost_of_gen nInst_on (ρs.get (.succ (.succ (.succ (.succ .zero))))).1
                    ((liftE2EExpr (Pt := Pt)
                      σMidE).eval ρs) rFin.2 rFin.1 rfl hShp hIdx
            · rcases ρ6 with _ | ⟨ac, _ | ⟨r2, _ | ⟨r1, _ | ⟨uj, _ | ⟨argVal, ρ1⟩⟩⟩⟩⟩
              simp only [envHd_cons, envTl_cons] at hp ⊢
              have harg : argVal.1 = (envHd ρ1).1.1 := hp.1.1.1.1.1.2
              refine ⟨.cons ac (.cons r2 (.cons r1 (.cons uj (.cons argVal .nil)))), trivial,
                fun _ v => ?_, fun rFin hr => ?_⟩
              · rcases v with _ | (_ | (_ | (_ | (_ | v)))) <;> first | rfl | exact nomatch v
              · change LocalStartDrvOutPost S ℓ nInst_on argVal.1 rFin.1 rFin.2 at hr
                rw [harg] at hr; exact hr
          · change PSuppNF ℓ Pt MP w hw0 A _ (.ret _) _
            refine (pesupp_pair
              (pesupp_of_qFree (R := fun ρ7 x => x = envHd ρ7) rfl
                fun ρ7 _ => by rcases ρ7 with _ | ⟨_, _⟩; rfl)
              (fun _ _ _ _ => trivial)).conseq (fun _ h => h) fun ρ7 y hp ⟨hx, _⟩ => ?_
            rcases ρ7 with _ | ⟨rFin, ρ6⟩; simp only [envHd_cons, envTl_cons] at hp hx ⊢
            rw [hx]; exact hp.2
        · change PSuppNF ℓ Pt MP w hw0 A _ (.ret _) _
          refine pesupp_of_qFree rfl fun ρ4 h => ?_
          rcases ρ4 with _ | ⟨r1, _ | ⟨uj, _ | ⟨argVal, ρ1⟩⟩⟩
          have harg : argVal.1 = (envHd ρ1).1.1 := h.1.1.1.2
          change LocalStartDrvOutPost S ℓ nInst_on (envHd ρ1).1.1 none
            (argVal.1.1, argVal.1.2.1, argVal.1.2.2.1, argVal.1.2.2.2.1, argVal.1.2.2.2.2.1,
              r1.2, argVal.1.2.2.2.2.2.2)
          rw [harg]; exact ⟨Or.inl rfl, fun _ => rfl, fun _ hi => nomatch hi⟩
    · let Rss : Env (τout :: τp0 :: Γ) → List (sessHTy ℓ Pt).denote → Prop := fun ρ2 ss' =>
        ss' = (envHd (envTl ρ2)).1.2 ∨ ∃ sh : (sessHTy ℓ Pt).denote,
          ss' = List.take (nInst_on + 1) ((envHd (envTl ρ2)).1.2 ++ [sh]) ∧
          (sh.1.2.2.1.1.length ≤ 2 ^ 17 ∧ sh.1.2.2.1.2.length ≤ 2 ^ 17) ∧ sh.2 = []
      refine (pesupp_pair
        (pesupp_of_qFree (Γ := τout :: τp0 :: Γ) (R := fun ρ2 i => i = (envHd ρ2).1.1) rfl
          fun ρ2 _ => by rcases ρ2 with _ | ⟨_, _⟩; rfl)
        (pesupp_pair
          (pesupp_of_qFree (Γ := τout :: τp0 :: Γ) (R := fun ρ2 d => d = (envHd ρ2).1.2) rfl
            fun ρ2 _ => by rcases ρ2 with _ | ⟨_, _⟩; rfl)
          (pesupp_caseOpt (Γ := τout :: τp0 :: Γ) (R := Rss) _ (fun _ _ _ _ => trivial)
            (pesupp_of_qFree rfl fun ρ2 _ => by
              rcases ρ2 with _ | ⟨_, _ | ⟨_, _⟩⟩; simp only [Rss, envHd_cons, envTl_cons]
              exact Or.inl rfl)
            (pesupp_caseOpt (Γ := .nat :: τout :: τp0 :: Γ)
              (R := fun ρ3 ss' => Rss (envTl ρ3) ss') _ (fun _ _ _ _ => trivial)
              (pesupp_of_qFree rfl fun ρ3 _ => by
                rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
                simp only [Rss, envHd_cons, envTl_cons]; exact Or.inl rfl)
              (pSuppNF_of_kSuppNF_sameKeySessNoQ (2 ^ 17) hMPrim (.ret _)
                (KESuppNF.conseq
                  (snocTrack_sem (S := S) (MP := MP) (cap := 2 ^ 17) hWin nInst_on
                    (.snd (.fst (.var (.succ (.succ (.succ .zero)))))) rfl (.var .zero))
                  (fun _ _ => trivial) fun ρ4 l _ hl => by
                    rcases ρ4 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
                    simp only [Rss, envHd_cons, envTl_cons]; exact Or.inr hl)))))).conseq
        (fun _ h => h) fun ρ2 y hp ⟨hi, hd, hss⟩ => ?_
      rcases ρ2 with _ | ⟨rBody, _ | ⟨p0, ρ⟩⟩
      simp only [Rss, envHd_cons, envTl_cons] at hp hi hd hss ⊢
      obtain ⟨⟨_, hp0⟩, hrBody⟩ := hp; rw [hi, hd, ← hp0]; exact ⟨hrBody, hss⟩
  intro ρ hP y hy; obtain ⟨hDrv, hSs⟩ := hCore ρ hP y hy
  obtain ⟨hKL_pres, hCl_pres⟩ := localStartHaltedClampedC_pres_keyLen_and_clamps S ℓ MP w hw0
    b_on qStart bm nInst hnInst_le A σHE sidE ρ hqfS y hy
  have hSem0 := hSem ρ hP; have hGs0 := hGs ρ hP
  refine ⟨⟨hKL_pres hSem0.1, ?_, hCl_pres hSem0.2.2.1, ?_⟩, ?_, hDrv.2.1, hDrv.2.2, fun hLen => ?_⟩
  · intro inst hinst gs hgs
    rcases hDrv.1 with hEq | ⟨x, hTake, hx⟩
    · rw [hEq] at hinst
      exact ⟨ghostSnapWFW_mono hu (hSem0.2.1 inst hinst gs hgs).1,
        ghostSnapWFW_mono hu (hSem0.2.1 inst hinst gs hgs).2⟩
    · rw [hTake] at hinst; rcases mem_take_snoc hinst with hinst0 | rfl
      · exact ⟨ghostSnapWFW_mono hu (hSem0.2.1 inst hinst0 gs hgs).1,
          ghostSnapWFW_mono hu (hSem0.2.1 inst hinst0 gs hgs).2⟩
      · exact ⟨ghostSnapWFW_mono (Nat.zero_le u') (hx gs hgs).1,
          ghostSnapWFW_mono (Nat.zero_le u') (hx gs hgs).2.1⟩
  · intro sh hsh
    rcases hSs with hEq | ⟨sh0, hTake, hv1, hwires⟩
    · rw [hEq] at hsh; exact hSem0.2.2.2 sh hsh
    · rw [hTake] at hsh; rcases mem_take_snoc hsh with hsh0 | rfl
      · exact hSem0.2.2.2 sh hsh0
      · exact ⟨hv1, fun e he => by rw [hwires] at he; cases he⟩
  · intro inst hinst gs hgs
    rcases hDrv.1 with hEq | ⟨x, hTake, hx⟩
    · rw [hEq] at hinst; exact hGs0 inst hinst gs hgs
    · rw [hTake] at hinst; rcases mem_take_snoc hinst with hinst0 | rfl
      · exact hGs0 inst hinst0 gs hgs
      · exact (hx gs hgs).2.2
  · rcases y with ⟨_ | idx, _⟩; trivial
    dsimp only [PrefixHandleAnsPost, prefixAnsShpFs, Sat]; exact (hDrv.2.2 idx rfl).1 ▸ hLen

private theorem promoteSlotKPost_pres_state {S : Setup} {ℓ : ℕ} {Pt : Type}
    {b : QueryBudget} {qStart u u' : ℕ} (hu : u ≤ u')
    {k : ℕ} {idx? : Option ℕ} {d d' : (drvTy S ℓ Pt).denote}
    {ss : List (sessHTy ℓ Pt).denote}
    {ctx : (prefixCtxT (ℓ := ℓ) (Pt := Pt)).denote} {idx' : Option ℕ}
    (hSem : PrefixStateSem S ℓ b qStart u (d, ss)) (hGs : KindGsInv S ℓ (d, ss))
    (hPost : PromoteSlotKPost S ℓ k idx? d (.inr (ctx, (idx', d')))) :
    PrefixStateSem S ℓ b qStart u' (d', ss) ∧ KindGsInv S ℓ (d', ss) ∧
      d'.2.2.2.2.2.1 = d.2.2.2.2.2.1 := by
  obtain ⟨-, -, hStEq, hMetaEq, hInstLen, hInstMem⟩ := hPost
  refine ⟨⟨hStEq.symm ▸ hSem.1, fun inst hinst gs hgs => ?_,
      ⟨hInstLen.trans hSem.2.2.1.1, hMetaEq.symm ▸ hSem.2.2.1.2.1, hSem.2.2.1.2.2⟩,
      hSem.2.2.2⟩,
    fun inst hinst gs hgs => ?_, hStEq⟩
  · rcases hInstMem inst hinst with hOld | hNone
    · exact ⟨ghostSnapWFW_mono hu (hSem.2.1 inst hOld gs hgs).1,
        ghostSnapWFW_mono hu (hSem.2.1 inst hOld gs hgs).2⟩
    · rw [hNone] at hgs; cases hgs
  · rcases hInstMem inst hinst with hOld | hNone
    · exact hGs inst hOld gs hgs
    · rw [hNone] at hgs; cases hgs

theorem promoteSlotKC_clamped_prefixSem {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hw0 : 0 < w) (MP : ModelPrimArgs ℓ Pt)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (qStart nInst : ℕ) {Γ : List (Ty (atomicSig ℓ Pt))}
    (kE : Expr (KO ℓ MP) Γ .nat) (idxOptE : Expr (KO ℓ MP) Γ (.opt .nat))
    (σE : Expr (KO ℓ MP) Γ (drvTy S ℓ Pt))
    (hqfK : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) kE = true)
    (hqfI : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) idxOptE = true)
    (hqfS : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σE = true)
    {P : Env Γ → Prop} :
    PSuppNF ℓ Pt MP w hw0 A P
      ((prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
        qStart).promoteSlotKC nInst kE idxOptE σE)
      (fun ρ out =>
        match out with
        | .inl (idx', d') =>
            idx' = idxOptE.eval ρ ∧ d' = σE.eval ρ ∧
            (kE.eval ρ < nInst → d'.2.2.2.1.length ≤ kE.eval ρ)
        | .inr (ctx, (idx', d')) =>
            kE.eval ρ < nInst ∧
            PromoteSlotKPost S ℓ (kE.eval ρ) (idxOptE.eval ρ) (σE.eval ρ)
              (.inr (ctx, (idx', d')))) := by
  have hqfArg : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (.pair kE (.pair idxOptE σE)) = true := by
    simp only [qFree, hqfK, hqfI, hqfS, Bool.and_self]
  dsimp only [prefixSubprogramsHalted]
  refine psupp_bind (a := .prod .nat (.prod (.opt .nat) (drvTy S ℓ Pt)))
    (Ra := fun ρ p => p = (kE.eval ρ, (idxOptE.eval ρ, σE.eval ρ)))
    (pesupp_of_qFree hqfArg fun _ _ => rfl) ?_
  refine psupp_ite_of_qFree (.lt (.fst .v0) (.nat nInst)) rfl ?_ ?_
  · refine (promoteSlotKHaltedC_prefixSem S ℓ w hw0 MP A nInst
      (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)) rfl rfl rfl).conseq
      (fun _ _ => trivial) fun ρ1 y ⟨⟨_, hpEq⟩, hb⟩ hPost => ?_
    rcases ρ1 with _ | ⟨⟨k0, idx0, d0⟩, ρ⟩; simp only [envHd_cons, envTl_cons] at hpEq ⊢
    injection hpEq with hkEq hRest; injection hRest with hIdxEq hdEq; subst hkEq hIdxEq hdEq
    dsimp only [Expr.eval, Expr.v0, Env.get] at hPost
    rcases y with ⟨idx', d'⟩ | ⟨ctx, idx', d'⟩
    · exact ⟨hPost.1, hPost.2.1, fun _ => hPost.2.1 ▸ hPost.2.2⟩
    · exact ⟨decide_eq_true_eq.mp hb, hPost⟩
  · refine pesupp_of_qFree rfl fun ρ1 ⟨⟨_, hpEq⟩, hb⟩ => ?_
    rcases ρ1 with _ | ⟨⟨k0, idx0, d0⟩, ρ⟩; simp only [envHd_cons, envTl_cons] at hpEq ⊢
    injection hpEq with hkEq hRest; injection hRest with hIdxEq hdEq; subst hkEq hIdxEq hdEq
    dsimp only [Expr.eval, Expr.v0, Env.get]
    exact ⟨rfl, rfl, fun h => absurd h (decide_eq_false_iff_not.mp hb)⟩

end LocalStartAndPromote

/-! ## §3. Stage-1 Closed `handlePre` (`handlePre_closed_sem_and_ansPost`) & `qStart` Bound -/

section Stage1Closed

/-- `qStart ≤ 2 ^ 32 + (prefixQTot b qStart qs + 1)` unconditionally. -/
theorem qStart_le_two_pow_32_add_prefixQTot_succ (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) :
    qStart ≤ 2 ^ 32 + (prefixQTot b qStart qs + 1) := by
  change qStart ≤ 2 ^ 32 + ((b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 1)
  omega

@[expose] def PrefixPreInstLen {S : Setup} {ℓ : ℕ} {Pt : Type} (k nInst : ℕ)
    (s : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  k < nInst → s.1.2.2.2.1.length ≤ k

@[expose] def PrefixHandlePreSemOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hw0 : 0 < w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w hw0))
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop) : Prop :=
  let nInst := min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)
  let J := prefixLiftIface ℓ Pt MP w hw0
  let Cd := e2eTargetGameCodecSat S ℓ Pt w
  let cPre : Comp (atomicPureOps ℓ Pt) J [PrefixExecSigmaTy S ℓ Pt, Cd.Q]
      (.sum (.prod Cd.R (PrefixExecSigmaTy S ℓ Pt))
        (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PrefixExecSigmaTy S ℓ Pt)))) :=
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePre
  ∀ (m : ℕ), m < qTot →
    ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain),
      PrefixReach1 S ℓ nIO b qStart qTot (m + 1) s → KindGsInv S ℓ s →
      PrefixPreInstLen k nInst s → R_st s.1.2.2.2.2.2.1 →
      (BitCodec.encode t).length ≤ nIO →
      ∀ res ∈ gsupp J A (wireEval cPre (.cons s (.cons (Cd.qenc t) .nil))),
        match res with
        | .inl (r, s') =>
          PrefixReach1Sem S ℓ b qStart qTot m s' ∧ KindGsInv S ℓ s' ∧
          PrefixPreInstLen k nInst s' ∧ R_st s'.1.2.2.2.2.2.1 ∧
          PrefixHandleAnsPost ℓ (qTot - m) r
        | .inr (_, (pv, s')) =>
          PrefixReachPSem S ℓ b qStart qTot t pv s' ∧ KindGsInv S ℓ s' ∧ R_st s'.1.2.2.2.2.2.1

private abbrev PreOutT (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] : Ty (atomicSig ℓ Pt) :=
  .sum (.prod (Cd0 S ℓ Pt).R (PfxSig S ℓ Pt))
    (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PfxSig S ℓ Pt)))

private abbrev PreOutTSat (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    Ty (atomicSig ℓ Pt) :=
  .sum (.prod (CdS S ℓ Pt w).R (PfxSig S ℓ Pt))
    (.prod (prefixCtxT (ℓ := ℓ) (Pt := Pt)) (.prod (.opt .nat) (PfxSig S ℓ Pt)))

private abbrev PostOutTSat (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    Ty (atomicSig ℓ Pt) :=
  .prod (CdS S ℓ Pt w).R (PfxSig S ℓ Pt)

private theorem qenc_ctl_eq {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ w : ℕ)
    (cq : BHDRCtlQuery S) : ∃ sv, (CdS S ℓ Pt w).qenc (.inl (.inr cq)) = .inl (.inr sv) :=
  ⟨_, rfl⟩

private theorem qenc_sm_eq {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ w : ℕ)
    (i : ℕ) (sq : (SessG ℓ).Domain) :
    ∃ sm, (CdS S ℓ Pt w).qenc (.inr ⟨i, sq⟩) = .inr sm := by
  rcases sq with (((_ | _) | _) | _) | _ <;> exact ⟨_, rfl⟩

private abbrev PreResPost {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ : ℕ)
    (b : QueryBudget) (qStart k qTot m : ℕ) (t : (BhG S ℓ).Domain)
    (res : (PreOutT S ℓ Pt).denote) : Prop :=
  let nInst := min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)
  match res with
  | .inl (r, s') =>
    PrefixReach1Sem S ℓ b qStart qTot m s' ∧ KindGsInv S ℓ s' ∧
    PrefixPreInstLen k nInst s' ∧ PrefixKiRespLenInv s'.1.2.2.2.2.2.1 ∧
    PrefixHandleAnsPost ℓ (qTot - m) r
  | .inr (_, (pv, s')) =>
    PrefixReachPSem S ℓ b qStart qTot t pv s' ∧ KindGsInv S ℓ s' ∧
    PrefixKiRespLenInv s'.1.2.2.2.2.2.1

private theorem handlePre_ctl_closed {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ nIO w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (b : QueryBudget) (qStart qTot k m : ℕ) (hm : m < qTot) (ctl : BHDRCtlQuery S)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PfxSig S ℓ Pt)) (sidE : Expr (KO ℓ MP) Γ (sidT (ℓ := ℓ) (Pt := Pt) S))
    (hqfS : qFree (RTbl ℓ Pt MP) σHE = true) (hqfSid : qFree (RTbl ℓ Pt MP) sidE = true)
    {P : Env Γ → Prop}
    (hR1 : ∀ ρ, P ρ → PrefixReach1 S ℓ nIO b qStart qTot (m + 1) (σHE.eval ρ))
    (hGs : ∀ ρ, P ρ → KindGsInv S ℓ (σHE.eval ρ))
    (hLen : ∀ ρ, P ρ →
      PrefixPreInstLen k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) (σHE.eval ρ))
    (hKi : ∀ ρ, P ρ → PrefixKiRespLenInv (σHE.eval ρ).1.2.2.2.2.2.1) :
    PSuppNF ℓ Pt MP w (hwPos hWin) A P
      (.bind (localStartHaltedClampedC (onlineClampedBudget b) qStart true σHE sidE)
        (.bind ((prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart).promoteSlotKC
            (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))
            (.nat (min k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot))))
            (.fst .v0) (.fst (.snd .v0)))
          (.caseSum .v0
            (.ret (.inl (.pair (.inl (.inr (.fst .v0))) (.pair (.snd .v0) (.snd (.snd .v2))))))
            (.ret (.inr (.pair (.fst .v0)
              (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) (.snd (.snd .v2))))))))))
      (fun _ res => PreResPost S ℓ b qStart k qTot m (.inl (.inr ctl)) res) := by
  let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let hw0 := hwPos hWin
  have hu : qTot - (m + 1) ≤ qTot - m := Nat.sub_le_sub_left (Nat.le_succ m) qTot
  refine psupp_bind (Ra := fun ρ (y : (Ty.prod (.opt .nat) (PfxSig S ℓ Pt)).denote) =>
      (PrefixStateSem S ℓ b qStart (qTot - m) y.2 ∧ KindGsInv S ℓ y.2 ∧
        (y.1 = none → y.2.1.2.2.2.1 = (σHE.eval ρ).1.2.2.2.1) ∧
        (∀ idx, y.1 = some idx →
          idx = (σHE.eval ρ).1.2.2.2.1.length ∧
          y.2.1.2.2.2.1.length ≤ (σHE.eval ρ).1.2.2.2.1.length + 1) ∧
        ((σHE.eval ρ).1.2.2.2.1.length ≤ 2 ^ 32 + (qTot - m) →
          PrefixHandleAnsPost ℓ (qTot - m) (.inl (.inr y.1)))) ∧
      PrefixKiRespLenInv y.2.1.2.2.2.2.2.1)
    (fun ρ hp y hy =>
      ⟨localStartHaltedClampedC_prefixSem S ℓ w MP hWin hMPrim le_rfl qStart true hu σHE sidE
          hqfS hqfSid (fun ρ' hp' => ((prefixReach1_iff S ℓ nIO b qStart qTot (m + 1) _).1 (hR1 ρ' hp')).2.2)
          hGs ρ hp y hy,
       localStartHaltedClampedC_pres_kiRespLen S ℓ MP w hw0 b_on qStart true A σHE sidE hqfS hKi
          ρ hp y hy⟩) ?_
  refine psupp_bind
    (promoteSlotKC_clamped_prefixSem S ℓ w hw0 MP A qStart nInst (.nat (min k nInst))
      (.fst .v0) (.fst (.snd .v0)) rfl rfl rfl) ?_
  refine psupp_caseSum_of_qFree .v0 rfl ?_ ?_
  · refine pesupp_of_qFree rfl fun ρ3 h => ?_
    rcases ρ3 with _ | ⟨⟨idx', d'⟩, _ | ⟨vProm, _ | ⟨yStart, ρ⟩⟩⟩
    obtain ⟨⟨⟨hP, ⟨hSem1, hGs1, _, _, hAns1⟩, hKi1⟩, hProm⟩, hSum⟩ := h
    simp only [envHd_cons, envTl_cons] at hP hSem1 hGs1 hAns1 hKi1 hProm hSum ⊢
    change vProm = .inl (idx', d') at hSum; subst hSum
    obtain ⟨hIdxEq, hdEq, hPreMin⟩ := hProm; subst hIdxEq hdEq
    have hInstLen0 : (σHE.eval ρ).1.2.2.2.1.length ≤ qTot - (m + 1) :=
      ((prefixReach1_iff S ℓ nIO b qStart qTot (m + 1) _).1 (hR1 ρ hP)).1.1.2.2.2.1.1
    refine ⟨⟨Nat.le_of_lt hm, hSem1⟩, hGs1, fun hk => ?_, hKi1, hAns1 (by omega)⟩
    have hmin : min k nInst = k := Nat.min_eq_left (Nat.le_of_lt hk)
    have hle := hPreMin (by rw [hmin]; exact hk); rw [hmin] at hle; exact hle
  · refine pesupp_of_qFree rfl fun ρ3 h => ?_
    rcases ρ3 with _ | ⟨⟨ctx, idx', d'⟩, _ | ⟨vProm, _ | ⟨yStart, ρ⟩⟩⟩
    obtain ⟨⟨⟨hP, ⟨hSem1, hGs1, _, hSome1, _⟩, hKi1⟩, hProm⟩, hSum⟩ := h
    simp only [envHd_cons, envTl_cons] at hP hSem1 hGs1 hSome1 hKi1 hProm hSum ⊢
    change vProm = .inr (ctx, (idx', d')) at hSum; subst hSum
    obtain ⟨hltMin, hPost⟩ := hProm
    have hlt : min k nInst < nInst := hltMin
    have hk : k < nInst := by omega
    obtain ⟨hSemP, hGsP, hStEq⟩ := promoteSlotKPost_pres_state (u' := qTot + 1) (by omega) hSem1 hGs1 hPost
    refine ⟨⟨⟨ctl, rfl⟩, fun idx hidx => ?_, hSemP⟩, hGsP, show PrefixKiRespLenInv _ from hStEq.symm ▸ hKi1⟩
    rw [hPost.1] at hidx
    exact (hSome1 idx hidx).1 ▸ Nat.lt_of_le_of_lt (hLen ρ hP hk) hk

private theorem handlePre_closed_for {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (b : QueryBudget) (qStart k qTot : ℕ)
    (gE : Expr (atomicPureOps ℓ Pt) [PfxSig S ℓ Pt, (CdS S ℓ Pt w).Q] .bool)
    (cPre0 : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PfxSig S ℓ Pt, (CdS S ℓ Pt w).Q] (PreOutTSat S ℓ Pt w))
    (cKi0 : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [keyIndQT (ℓ := ℓ) (Pt := Pt) S,
        .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
        PfxSig S ℓ Pt, (Cd0 S ℓ Pt).Q] (.prod (Cd0 S ℓ Pt).R (PfxSig S ℓ Pt)))
    (cCtl : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [sidT (ℓ := ℓ) (Pt := Pt) S,
        .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
        PfxSig S ℓ Pt, (Cd0 S ℓ Pt).Q] (PreOutT S ℓ Pt))
    (cSm0 : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), PfxSig S ℓ Pt, (Cd0 S ℓ Pt).Q]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) ReductionDsl.GhostStT) (PfxSig S ℓ Pt)))
    (cPre : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PfxSig S ℓ Pt, (CdS S ℓ Pt w).Q] (PreOutTSat S ℓ Pt w))
    (hcPre : cPre = .ite gE cPre0 (.ret (.inl (.pair (.inl (.inl (.inl .unit))) (.var .zero)))))
    (hgEval : ∀ s t, gE.eval (.cons s (.cons ((CdS S ℓ Pt w).qenc t) .nil)) =
      decide (Bundle32OkProp (S := S) (ℓ := ℓ) t))
    (hGsupp : ∀ ρ, gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A (wireEval cPre0 ρ) =
      gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
          (.caseSum .v1 (.caseSum .v0 (.bind cKi0 (.ret (.inl .v0))) cCtl)
            (.bind cSm0 (.ret (.inl (.pair (.inr (.fst .v0)) (.snd .v0))))))) ρ))
    (hKiArm : ∀ m, m < qTot →
      PSuppNF ℓ Pt MP w (hwPos hWin) A
        (fun ρ => PrefixStateSem S ℓ b qStart (qTot - (m + 1)) (ev2 ρ) ∧
          PrefixKiRespLenInv (ev2 ρ).1.2.2.2.2.2.1 ∧ KindGsInv S ℓ (ev2 ρ))
        cKi0
        (fun ρ rs =>
          (rs.2.1.2.2.2.1 = (ev2 ρ).1.2.2.2.1 ∧ rs.2.2 = (ev2 ρ).2) ∧
          (PrefixStateSem S ℓ b qStart (qTot - m) rs.2 ∧
            PrefixKiRespLenInv rs.2.1.2.2.2.2.2.1 ∧ KindGsInv S ℓ rs.2) ∧
          PrefixHandleAnsPost ℓ (qTot - m) rs.1))
    (hCtlArm : ∀ m, m < qTot → ∀ cq : BHDRCtlQuery S,
      PSuppNF ℓ Pt MP w (hwPos hWin) A
        (fun ρ => PrefixReach1 S ℓ nIO b qStart qTot (m + 1) (ev2 ρ) ∧ KindGsInv S ℓ (ev2 ρ) ∧
          PrefixPreInstLen k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) (ev2 ρ) ∧
          PrefixKiRespLenInv (ev2 ρ).1.2.2.2.2.2.1)
        cCtl (fun _ res => PreResPost S ℓ b qStart k qTot m (.inl (.inr cq)) res))
    (hSmSem : ∀ m, m < qTot →
      PSuppNF ℓ Pt MP w (hwPos hWin) A
        (fun ρ => PrefixStateSem S ℓ b qStart (qTot - (m + 1)) (ev1 ρ) ∧ KindGsInv S ℓ (ev1 ρ))
        cSm0
        (fun ρ y => PrefixStateSem S ℓ b qStart (qTot - m) y.2 ∧ KindGsInv S ℓ y.2 ∧
          PrefixHandleAnsPost ℓ (qTot - m) (.inr y.1) ∧
          y.2.1.2.2.2.2.2 = (ev1 ρ).1.2.2.2.2.2))
    (hSmLen : PSuppNF ℓ Pt MP w (hwPos hWin) A (fun _ => True) cSm0
        (fun ρ y => y.2.1.2.2.2.1.length ≤ (ev1 ρ).1.2.2.2.1.length)) :
    ∀ m, m < qTot → ∀ (s : (PfxSig S ℓ Pt).denote) (t : (BhG S ℓ).Domain),
      PrefixReach1 S ℓ nIO b qStart qTot (m + 1) s → KindGsInv S ℓ s →
      PrefixPreInstLen k (min qStart (min (onlineClampedBudget b).q_total S.N_send_tot)) s →
      PrefixKiRespLenInv s.1.2.2.2.2.2.1 → (BitCodec.encode t).length ≤ nIO →
      ∀ res ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A
        (wireEval cPre (.cons s (.cons ((CdS S ℓ Pt w).qenc t) .nil))),
        PreResPost S ℓ b qStart k qTot m t res := by
  intro m hm s t hs hGs hPreLen hKi _ res hres; subst hcPre
  dsimp only [wireEval] at hres; rw [hgEval s t] at hres
  by_cases hb : Bundle32OkProp t
  · simp only [decide_eq_true hb, ↓reduceIte] at hres
    rw [hGsupp, lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) .v1 _ _ rfl,
      lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) .v0 _ _ rfl] at hres
    have hSem1 := ((prefixReach1_iff S ℓ nIO b qStart qTot (m + 1) s).1 hs).2
    rcases t with (kq | cq) | ⟨i, sq⟩
    · let ρk : Env [keyIndQT (ℓ := ℓ) (Pt := Pt) S,
          .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
          PfxSig S ℓ Pt, (Cd0 S ℓ Pt).Q] :=
        .cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
          (.cons s (.cons (.inl (.inl (keyIndQenc kq))) .nil)))
      obtain ⟨rs0, hrs0, hret⟩ := mem_gsupp_bind
        (oa := wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) cKi0) ρk) hres
      obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hret
      obtain ⟨⟨hInstEq, -⟩, ⟨hStateSem, hKi', hGs'⟩, hAns⟩ :=
        hKiArm m hm ρk ⟨hSem1.2, hKi, hGs⟩ rs0 hrs0
      exact ⟨⟨Nat.le_of_lt hm, hStateSem⟩, hGs', fun hk => hInstEq ▸ hPreLen hk, hKi', hAns⟩
    · obtain ⟨sv, hsv⟩ := qenc_ctl_eq (Pt := Pt) S ℓ w cq; rw [hsv] at hres
      exact hCtlArm m hm cq
        (.cons sv (.cons (.inr sv) (.cons s (.cons (.inl (.inr sv)) .nil))))
        ⟨hs, hGs, hPreLen, hKi⟩ res hres
    · obtain ⟨sm, hsm⟩ := qenc_sm_eq (Pt := Pt) S ℓ w i sq; rw [hsm] at hres
      let ρs : Env [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), PfxSig S ℓ Pt, (Cd0 S ℓ Pt).Q] :=
        .cons sm (.cons s (.cons (.inr sm) .nil))
      obtain ⟨y, hy, hret⟩ := mem_gsupp_bind
        (oa := wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) cSm0) ρs) hres
      obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hret
      obtain ⟨hStateNext, hGsNext, hAnsNext, hTailEq⟩ := hSmSem m hm ρs ⟨hSem1.2, hGs⟩ y hy
      have hLenLe := hSmLen ρs trivial y hy
      have hStEq : y.2.1.2.2.2.2.2.1 = s.1.2.2.2.2.2.1 := congrArg Prod.fst hTailEq
      exact ⟨⟨Nat.le_of_lt hm, hStateNext⟩, hGsNext, fun hk => hLenLe.trans (hPreLen hk),
        show PrefixKiRespLenInv _ from hStEq.symm ▸ hKi, hAnsNext⟩
  · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte] at hres
    obtain rfl := mem_gsupp_pure hres
    exact ⟨((prefixReach1_iff S ℓ nIO b qStart qTot (m + 1) s).1 hs).2.mono (Nat.le_succ m),
      hGs, hPreLen, hKi, prefixHandleAnsPost_guard_dflt ℓ (qTot - m)⟩

private theorem liftC_reSamp_eq {Pt : Type} [BitCodec Pt]
    (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w : ℕ) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) Γ t)
    (A0 : AnsPred (prefixOpIface ℓ Pt MP w hw0)) (ρ : Env Γ) :
    let I_rs := reSampI (e2eSessionTargetIface ℓ Pt) (e2eSessionReSampFn ℓ Pt w hw0)
    gsupp (withOpQ I_rs (modelE ℓ Pt (SessG ℓ)) (RTbl ℓ Pt MP) (noStbl I_rs)) A0
      (wireEval (liftC I_rs (modelE ℓ Pt (SessG ℓ)) (RTbl ℓ Pt MP) (noStbl I_rs)
        (reSampC (e2eSessionReSampFn ℓ Pt w hw0) c)) ρ) =
    gsupp (prefixOpIface ℓ Pt MP w hw0) A0
      (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c) ρ) := rfl

/-- Closed Stage-1 `Rp'.handlePre` semantic & answer closer (zero arm hypotheses). -/
theorem handlePre_closed_sem_and_ansPost {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ) (hu144 : qTot ≤ 2 ^ 144) :
    PrefixHandlePreSemOK S ℓ MP qep w nIO (hwPos hWin) A b qStart qDR qInst k qTot
      (PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt)) := by
  let hw0 := hwPos hWin; let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  let R0_sat := withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)
  let Γ0 := [PfxSig S ℓ Pt, (Cd0 S ℓ Pt).Q]
  let KQ := keyIndQT (ℓ := ℓ) (Pt := Pt) S; let SID := sidT (ℓ := ℓ) (Pt := Pt) S
  let SMQ : Ty (atomicSig ℓ Pt) := .prod .nat (smQT (ℓ := ℓ) (Pt := Pt))
  let cKi0 := prefixKiStepHaltedC subs0 b_on (Γ := KQ :: .sum KQ SID :: Γ0) .v2 .v0
  let cCtl : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt) (SID :: .sum KQ SID :: Γ0) (PreOutT S ℓ Pt) :=
    .bind (localStartHaltedClampedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) b_on qStart true .v2 .v0)
      (.bind (subs0.promoteSlotKC nInst (.nat (min k nInst)) (.fst .v0) (.fst (.snd .v0)))
        (.caseSum .v0
          (.ret (.inl (.pair (.inl (.inr (.fst .v0))) (.pair (.snd .v0) (.snd (.snd .v2))))))
          (.ret (.inr (.pair (.fst .v0)
            (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) (.snd (.snd .v2)))))))))
  let cSm0 := haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
    b_on qStart qInst qep (Γ := SMQ :: Γ0) .v1 (.fst .v0) (.snd .v0)
  have hPreEq : R_orig.handlePre =
      .caseSum .v1 (.caseSum .v0 (.bind cKi0 (.ret (.inl .v0))) cCtl)
        (.bind cSm0 (.ret (.inl (.pair (.inr (.fst .v0)) (.snd .v0))))) := rfl
  let cPre : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PfxSig S ℓ Pt, (CdS S ℓ Pt w).Q] (PreOutTSat S ℓ Pt w) :=
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePre
  intro m hm s t hR1 hGs hPreLen hKi ht res hres
  have h := handlePre_closed_for S ℓ MP w nIO hWin b qStart k qTot
    (qEncBundle32OkPureE S ℓ Pt (σ := PfxSig S ℓ Pt))
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k).handlePre
    cKi0 cCtl cSm0 cPre rfl
    (fun s t => qEncBundle32OkPureE_eval (Pt := Pt) S ℓ w (σ := PfxSig S ℓ Pt) s t)
    (fun ρ =>
      ((gsupp_liftPureRed2_handlePre (W := SessG ℓ) MP R0_sat A ρ).trans
        (liftC_reSamp_eq ℓ MP w hw0 R_orig.handlePre (AnsPred.inl A) ρ)).trans
        (congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c) ρ)) hPreEq))
    (fun m hm =>
      prefixKiStepHaltedC_prefixSem_anyA S ℓ MP w hw0 A (b := b) (qStart := qStart)
        (u := qTot - (m + 1)) (u' := qTot - m) (Nat.sub_le_sub_left (Nat.le_succ m) qTot)
        b_on .v2 .v0 rfl (fun _ h => h))
    (fun m hm cq =>
      handlePre_ctl_closed S ℓ nIO w MP hWin hMPrim b qStart qTot k m hm cq
        (Γ := SID :: .sum KQ SID :: Γ0) .v2 .v0 rfl rfl
        (P := fun ρ => PrefixReach1 S ℓ nIO b qStart qTot (m + 1) (ev2 ρ) ∧ KindGsInv S ℓ (ev2 ρ) ∧
          PrefixPreInstLen k nInst (ev2 ρ) ∧ PrefixKiRespLenInv (ev2 ρ).1.2.2.2.2.2.1)
        (fun _ h => h.1) (fun _ h => h.2.1) (fun _ h => h.2.2.1) (fun _ h => h.2.2.2))
    (fun m hm => by
      have hu_add : qTot - (m + 1) + 1 = qTot - m := by omega
      have h1 := haltedStepLocalSm_prefixSmSem S ℓ MP qep w hWin hMPrim b qStart qInst
        (qTot - (m + 1)) (by omega) (Γ := SMQ :: Γ0) .v1 (.fst .v0) (.snd .v0) rfl rfl rfl
        (P := fun ρ' => PrefixStateSem S ℓ b qStart (qTot - (m + 1)) (ev1 ρ') ∧ KindGsInv S ℓ (ev1 ρ'))
        (fun _ h => h.1) (fun _ h => h.2)
      rwa [hu_add] at h1)
    (haltedStepLocalSmGenC_insts_len_le S ℓ MP w hw0 A b_on qStart qInst qep
      (Γ := SMQ :: Γ0) .v1 (.fst .v0) (.snd .v0) rfl rfl rfl (fun _ => True))
    m hm s t hR1 hGs hPreLen hKi ht res hres
  rcases res with ⟨r, s'⟩ | ⟨_, pv, s'⟩ <;> exact h

end Stage1Closed

/-! ## §4. Stage-2 Closed `handlePost` Arms & Reach/Answer Closers -/

section Stage2Closed

@[expose] def PrefixKiPostArm {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (b : QueryBudget) (qStart qTot : ℕ)
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop) : Prop :=
  MPrimGuardOn A → ∀ m, m < qTot →
  ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt))
    (kqE : Expr (KO ℓ MP) Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S)),
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true →
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) kqE = true →
  ∀ kq : KeyIndQuery S,
    PSuppNF ℓ Pt MP w (hwPos hWin) A
      (fun ρ => kqE.eval ρ = keyIndQenc kq ∧ Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)) ∧
        (BitCodec.encode (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO ∧
        PrefixReach2 S ℓ nIO b qStart qTot (m + 1) (σHE.eval ρ) ∧ KindGsInv S ℓ (σHE.eval ρ) ∧
        R_st (σHE.eval ρ).1.2.2.2.2.2.1)
      (prefixKiStepHaltedC
        (prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart)
        (onlineClampedBudget b) σHE kqE)
      (fun _ rs => PrefixReach2Sem S ℓ b qStart qTot m rs.2 ∧ KindGsInv S ℓ rs.2 ∧
        R_st rs.2.1.2.2.2.2.2.1 ∧
        PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) rs.1)

@[expose] def PrefixStartPostArm {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (b : QueryBudget) (qStart qTot : ℕ)
    (R_st : (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)).denote → Prop) : Prop :=
  MPrimGuardOn A → ∀ m, m < qTot →
  ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
    (σHE : Expr (KO ℓ MP) Γ (PrefixExecSigmaTy S ℓ Pt))
    (sidE : Expr (KO ℓ MP) Γ (sidT (ℓ := ℓ) (Pt := Pt) S)),
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) σHE = true →
    qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) sidE = true →
    PSuppNF ℓ Pt MP w (hwPos hWin) A
      (fun ρ => PrefixReach2 S ℓ nIO b qStart qTot (m + 1) (σHE.eval ρ) ∧
        KindGsInv S ℓ (σHE.eval ρ) ∧ R_st (σHE.eval ρ).1.2.2.2.2.2.1)
      (localStartHaltedClampedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
        (decT := MP.sp.decT) (encT := MP.sp.encT) (onlineClampedBudget b) qStart false σHE sidE)
      (fun _ y => PrefixReach2Sem S ℓ b qStart qTot m y.2 ∧ KindGsInv S ℓ y.2 ∧
        R_st y.2.1.2.2.2.2.2.1 ∧
        PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) (.inl (.inr y.1)))

theorem prefixKiPostArm_kiRespLen {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (b : QueryBudget) (qStart qTot : ℕ) :
    PrefixKiPostArm S ℓ MP w nIO hWin A b qStart qTot
      (PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt)) := by
  intro _ m hm Γ σHE kqE hqS _ kq ρ hp y hy
  have hK := prefixKiStepHaltedC_prefixSem_anyA S ℓ MP w (hwPos hWin) A (b := b) (qStart := qStart)
    (u := qTot + 1 + (qTot - (m + 1))) (u' := qTot + 1 + (qTot - m)) (by omega) _ σHE kqE hqS
    (P := fun ρ' => ρ' = ρ) (fun ρ' hρ' => by
      subst hρ'
      exact ⟨((prefixReach2_iff S ℓ nIO b qStart qTot (m + 1) _).1 hp.2.2.2.1).2.2,
        hp.2.2.2.2.2, hp.2.2.2.2.1⟩) ρ rfl y hy
  exact ⟨⟨Nat.le_of_lt hm, hK.2.1.1⟩, hK.2.1.2.2, hK.2.1.2.1, hK.2.2⟩

theorem prefixStartPostArm_kiRespLen {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (b : QueryBudget) (qStart qTot : ℕ) :
    PrefixStartPostArm S ℓ MP w nIO hWin A b qStart qTot
      (PrefixKiRespLenInv (S := S) (ℓ := ℓ) (Pt := Pt)) := by
  intro hMPrim m hm Γ σHE sidE hqS hqSid ρ hp y hy
  have hR2 := (prefixReach2_iff S ℓ nIO b qStart qTot (m + 1) _).1 hp.1
  have hSt := localStartHaltedClampedC_prefixSem S ℓ w MP hWin hMPrim le_rfl qStart false
    (u := qTot + 1 + (qTot - (m + 1))) (u' := qTot + 1 + (qTot - m)) (by omega)
    σHE sidE hqS hqSid (P := fun ρ' => ρ' = ρ)
    (fun ρ' hρ' => by subst hρ'; exact hR2.2.2) (fun ρ' hρ' => by subst hρ'; exact hp.2.1)
    ρ rfl y hy
  have hKi := localStartHaltedClampedC_pres_kiRespLen S ℓ MP w (hwPos hWin)
    (onlineClampedBudget b) qStart false A σHE sidE hqS (P := fun ρ' => ρ' = ρ)
    (fun ρ' hρ' => by subst hρ'; exact hp.2.2) ρ rfl y hy
  have hInstLen : (σHE.eval ρ).1.2.2.2.1.length ≤ qTot + 1 + (qTot - (m + 1)) := hR2.1.1.2.2.2.1.1
  exact ⟨⟨Nat.le_of_lt hm, hSt.1⟩, hSt.2.1, hKi, hSt.2.2.2.2 (by omega)⟩

private abbrev PostLoopOK {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qTot : ℕ)
    (A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin)))
    (cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PfxSig S ℓ Pt, (CdS S ℓ Pt w).Q] (PostOutTSat S ℓ Pt w)) : Prop :=
  ∀ m, m < qTot → ∀ (s : (PfxSig S ℓ Pt).denote) (t : (BhG S ℓ).Domain),
    PrefixReach2 S ℓ nIO b qStart qTot (m + 1) s → KindGsInv S ℓ s →
    PrefixKiRespLenInv s.1.2.2.2.2.2.1 → (BitCodec.encode t).length ≤ nIO →
    ∀ rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A
      (wireEval cPost (.cons s (.cons ((CdS S ℓ Pt w).qenc t) .nil))),
      PrefixReach2Sem S ℓ b qStart qTot m rs.2 ∧ KindGsInv S ℓ rs.2 ∧
      PrefixKiRespLenInv rs.2.1.2.2.2.2.2.1 ∧
      (PrefixSessHonestAns A → 2 * qTot + 4 < 2 ^ (w - 32) →
        ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t ((CdS S ℓ Pt w).rdec t rs.1) ∧
        BhAnsWordWFSat w S ℓ t ((CdS S ℓ Pt w).rdec t rs.1))

private theorem handlePost_closed_for {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qTot kCut : ℕ)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))}
    (gE : Expr (atomicPureOps ℓ Pt) [PfxSig S ℓ Pt, (CdS S ℓ Pt w).Q] .bool)
    (cPost0 : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PfxSig S ℓ Pt, (CdS S ℓ Pt w).Q] (PostOutTSat S ℓ Pt w))
    (cKi : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [keyIndQT (ℓ := ℓ) (Pt := Pt) S,
        .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
        PfxSig S ℓ Pt, (Cd0 S ℓ Pt).Q] (.prod (Cd0 S ℓ Pt).R (PfxSig S ℓ Pt)))
    (cStart : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [sidT (ℓ := ℓ) (Pt := Pt) S,
        .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
        PfxSig S ℓ Pt, (Cd0 S ℓ Pt).Q] (.prod (.opt .nat) (PfxSig S ℓ Pt)))
    (cExt : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), PfxSig S ℓ Pt, (Cd0 S ℓ Pt).Q]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) ReductionDsl.GhostStT) (drvTy S ℓ Pt)))
    (cLoc : Comp (KO ℓ MP) (e2eSessionTargetIface ℓ Pt)
      [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), PfxSig S ℓ Pt, (Cd0 S ℓ Pt).Q]
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) ReductionDsl.GhostStT) (PfxSig S ℓ Pt)))
    (cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
      [PfxSig S ℓ Pt, (CdS S ℓ Pt w).Q] (PostOutTSat S ℓ Pt w))
    (hcPost : cPost = .ite gE cPost0 (.ret (.pair (.inl (.inl (.inl .unit))) (.var .zero))))
    (hgEval : ∀ s t, gE.eval (.cons s (.cons ((CdS S ℓ Pt w).qenc t) .nil)) =
      decide (Bundle32OkProp (S := S) (ℓ := ℓ) t))
    (hGsupp : ∀ ρ, gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A (wireEval cPost0 ρ) =
      gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
        (wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
          (.caseSum .v1
            (.caseSum .v0 cKi (.bind cStart (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
            (.ite (.eqN (.fst .v0) (.nat kCut))
              (.bind cExt (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
              (.bind cLoc (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))))) ρ))
    (hKiArm : ∀ m, m < qTot → ∀ kq : KeyIndQuery S,
      PSuppNF ℓ Pt MP w (hwPos hWin) A
        (fun ρ => ev0 ρ = keyIndQenc kq ∧ Bundle32OkProp (S := S) (ℓ := ℓ) (.inl (.inl kq)) ∧
          (BitCodec.encode (Sum.inl (Sum.inl kq) : (BhG S ℓ).Domain)).length ≤ nIO ∧
          PrefixReach2 S ℓ nIO b qStart qTot (m + 1) (ev2 ρ) ∧ KindGsInv S ℓ (ev2 ρ) ∧
          PrefixKiRespLenInv (ev2 ρ).1.2.2.2.2.2.1)
        cKi
        (fun _ rs => PrefixReach2Sem S ℓ b qStart qTot m rs.2 ∧ KindGsInv S ℓ rs.2 ∧
          PrefixKiRespLenInv rs.2.1.2.2.2.2.2.1 ∧
          PrefixHandleAnsPost ℓ (qTot + 1 + (qTot - m)) rs.1))
    (hStartArm : ∀ m, m < qTot →
      PSuppNF ℓ Pt MP w (hwPos hWin) A
        (fun ρ => PrefixReach2 S ℓ nIO b qStart qTot (m + 1) (ev2 ρ) ∧ KindGsInv S ℓ (ev2 ρ) ∧
          PrefixKiRespLenInv (ev2 ρ).1.2.2.2.2.2.1)
        cStart
        (fun _ y => PrefixReach2Sem S ℓ b qStart qTot m y.2 ∧ KindGsInv S ℓ y.2 ∧
          PrefixKiRespLenInv y.2.1.2.2.2.2.2.1 ∧
          PrefixHandleAnsPost ℓ (qTot + 1 + (qTot - m)) (.inl (.inr y.1))))
    (hExtDrv : PSuppNF ℓ Pt MP w (hwPos hWin) A (fun _ => True) cExt
      (fun ρ y => ExtSmDrvPost (ev1 ρ).1 y.2))
    (hExtHon : PrefixSessHonestAns A → ∀ (t : (BhG S ℓ).Domain),
      PSuppNF ℓ Pt MP w (hwPos hWin) A (fun _ => True) cExt
        (fun _ y => ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t ((CdS S ℓ Pt w).rdec t (.inr y.1)) ∧
          BhAnsWordWFSat w S ℓ t ((CdS S ℓ Pt w).rdec t (.inr y.1))))
    (hLocArm : ∀ m, m < qTot →
      PSuppNF ℓ Pt MP w (hwPos hWin) A
        (fun ρ => PrefixStateSem S ℓ b qStart (qTot + 1 + (qTot - (m + 1))) (ev1 ρ) ∧
          KindGsInv S ℓ (ev1 ρ))
        cLoc
        (fun ρ y => PrefixStateSem S ℓ b qStart (qTot + 1 + (qTot - m)) y.2 ∧ KindGsInv S ℓ y.2 ∧
          PrefixHandleAnsPost ℓ (qTot + 1 + (qTot - m)) (.inr y.1) ∧
          y.2.1.2.2.2.2.2 = (ev1 ρ).1.2.2.2.2.2)) :
    PostLoopOK S ℓ MP w nIO hWin b qStart qTot A cPost := by
  intro m hm s t hR2 hGs hKi hLen rs hrs; subst hcPost
  have hSem := ((prefixReach2_iff S ℓ nIO b qStart qTot (m + 1) s).1 hR2).2.2
  have hAns : ∀ r, PrefixHandleAnsPost ℓ (Pt := Pt) (qTot + 1 + (qTot - m)) r →
      2 * qTot + 4 < 2 ^ (w - 32) →
      ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t ((CdS S ℓ Pt w).rdec t r) ∧
      BhAnsWordWFSat w S ℓ t ((CdS S ℓ Pt w).rdec t r) :=
    fun r hr hW => bhAns_of_prefixHandleAnsPost S ℓ w _ hWin (by omega) t r hr
  dsimp only [wireEval] at hrs; rw [hgEval s t] at hrs
  by_cases hb : Bundle32OkProp t
  · simp only [decide_eq_true hb, ↓reduceIte] at hrs
    rw [hGsupp, lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) .v1 _ _ rfl,
      lowerPrefixOpC_caseSum_of_qFree ℓ Pt MP w (hwPos hWin) .v0 _ _ rfl,
      lowerPrefixOpC_ite_of_qFree ℓ Pt MP w (hwPos hWin) (.eqN (.fst .v0) (.nat kCut)) _ _ rfl] at hrs
    rcases t with (kq | cq) | ⟨i, sq⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hKiArm m hm kq
        (.cons (keyIndQenc kq) (.cons (.inl (keyIndQenc kq))
          (.cons s (.cons (.inl (.inl (keyIndQenc kq))) .nil))))
        ⟨rfl, hb, hLen, hR2, hGs, hKi⟩ rs hrs
      exact ⟨h1, h2, h3, fun _ hW => hAns _ h4 hW⟩
    · obtain ⟨sv, hsv⟩ := qenc_ctl_eq (Pt := Pt) S ℓ w cq; rw [hsv] at hrs
      let ρc : Env [sidT (ℓ := ℓ) (Pt := Pt) S,
          .sum (keyIndQT (ℓ := ℓ) (Pt := Pt) S) (sidT (ℓ := ℓ) (Pt := Pt) S),
          PfxSig S ℓ Pt, (Cd0 S ℓ Pt).Q] :=
        .cons sv (.cons (.inr sv) (.cons s (.cons (.inl (.inr sv)) .nil)))
      obtain ⟨y, hy, hv⟩ := mem_gsupp_bind
        (oa := wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) cStart) ρc) hrs
      obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hv
      obtain ⟨h1, h2, h3, h4⟩ := hStartArm m hm ρc ⟨hR2, hGs, hKi⟩ y hy
      exact ⟨h1, h2, h3, fun _ hW => hAns _ h4 hW⟩
    · obtain ⟨sm, hsm⟩ := qenc_sm_eq (Pt := Pt) S ℓ w i sq; rw [hsm] at hrs
      let ρs : Env [.prod .nat (smQT (ℓ := ℓ) (Pt := Pt)), PfxSig S ℓ Pt, (Cd0 S ℓ Pt).Q] :=
        .cons sm (.cons s (.cons (.inr sm) .nil))
      have hp : rs ∈ gsupp (prefixOpIface ℓ Pt MP w (hwPos hWin)) (AnsPred.inl A)
          (wireEval (Comp.ite (.eqN (.fst .v0) (.nat kCut))
            (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
              (.bind cExt (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2))))))
            (lowerPrefixOpC ℓ Pt MP w (hwPos hWin)
              (.bind cLoc (.ret (.pair (.inr (.fst .v0)) (.snd .v0)))))) ρs) := hrs
      dsimp only [wireEval] at hp; split at hp
      · obtain ⟨y, hy, hv⟩ := mem_gsupp_bind
          (oa := wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) cExt) ρs) hp
        obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hv
        have hPost : ExtSmDrvPost s.1 y.2 := hExtDrv ρs trivial y hy
        have hPres := extSmDrvPost_preserves (nIO := nIO) (b := b) (qStart := qStart)
          (u := qTot + 1 + (qTot - (m + 1))) (u' := qTot + 1 + (qTot - m)) (by omega) hPost
        have hdrv : y.2.2.2.2.2.2.1 = s.1.2.2.2.2.2.1 := congrArg Prod.fst hPost.2.2.2.2.1
        exact ⟨⟨by omega, hPres.1 hSem⟩, hPres.2.1 hGs,
          show PrefixKiRespLenInv _ from hdrv.symm ▸ hKi, fun hHon _ => hExtHon hHon _ ρs trivial y hy⟩
      · obtain ⟨y, hy, hv⟩ := mem_gsupp_bind
          (oa := wireEval (lowerPrefixOpC ℓ Pt MP w (hwPos hWin) cLoc) ρs) hp
        obtain rfl := eq_of_mem_gsupp_retW (AnsPred.inl A) hv
        obtain ⟨hL1, hL2, hL3, hL4⟩ := hLocArm m hm ρs ⟨hSem, hGs⟩ y hy
        have hdrv : y.2.1.2.2.2.2.2.1 = s.1.2.2.2.2.2.1 := congrArg Prod.fst hL4
        exact ⟨⟨by omega, hL1⟩, hL2, show PrefixKiRespLenInv _ from hdrv.symm ▸ hKi,
          fun _ hW => hAns _ hL3 hW⟩
  · simp only [decide_eq_false hb, Bool.false_eq_true, ↓reduceIte] at hrs
    obtain rfl := mem_gsupp_pure hrs
    exact ⟨⟨by omega, prefixStateSem_mono (by omega) hSem⟩, hGs, hKi,
      fun _ hW => hAns _ (prefixHandleAnsPost_guard_dflt ℓ _) hW⟩

private theorem handlePost_closed_core {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ) (hu144 : 2 * qTot + 2 ≤ 2 ^ 144)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A) :
    PostLoopOK S ℓ MP w nIO hWin b qStart qTot A
      (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).handlePost := by
  let hw0 := hwPos hWin; let b_on := onlineClampedBudget b
  let nInst := min qStart (min b_on.q_total S.N_send_tot)
  let subs0 := prefixSubprogramsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT qStart
  let R_orig := (redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
    b qStart qDR qInst).prefixRed k
  let R0_sat := withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R_orig)
  let Γ0 := [PfxSig S ℓ Pt, (Cd0 S ℓ Pt).Q]
  let KQ := keyIndQT (ℓ := ℓ) (Pt := Pt) S; let SID := sidT (ℓ := ℓ) (Pt := Pt) S
  let SMQ : Ty (atomicSig ℓ Pt) := .prod .nat (smQT (ℓ := ℓ) (Pt := Pt))
  let cKi := prefixKiStepHaltedC subs0 b_on (Γ := KQ :: .sum KQ SID :: Γ0) .v2 .v0
  let cStart := localStartHaltedClampedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) b_on qStart false (Γ := SID :: .sum KQ SID :: Γ0) .v2 .v0
  let cExt := extSmStepHaltedC (S := S) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
    (decT := MP.sp.decT) (encT := MP.sp.encT) b_on nInst (Γ := SMQ :: Γ0)
    (.nat (min k nInst)) (.fst .v1) (.snd .v0)
  let cLoc := haltedStepLocalSmGenC (stOps ℓ MP) (e2eSessionTargetIface ℓ Pt) rfl
    b_on qStart qInst qep (Γ := SMQ :: Γ0) .v1 (.fst .v0) (.snd .v0)
  have hPostEq : R_orig.handlePost =
      .caseSum .v1
        (.caseSum .v0 cKi (.bind cStart (.ret (.pair (.inl (.inr (.fst .v0))) (.snd .v0)))))
        (.ite (.eqN (.fst .v0) (.nat (min k nInst)))
          (.bind cExt (.ret (.pair (.inr (.fst .v0)) (.pair (.snd .v0) (.snd .v2)))))
          (.bind cLoc (.ret (.pair (.inr (.fst .v0)) (.snd .v0))))) := rfl
  let cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0)
      [PfxSig S ℓ Pt, (CdS S ℓ Pt w).Q] (PostOutTSat S ℓ Pt w) :=
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).handlePost
  exact handlePost_closed_for S ℓ MP w nIO hWin b qStart qTot (min k nInst)
    (qEncBundle32OkPureE S ℓ Pt (σ := PfxSig S ℓ Pt))
    (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k).handlePost
    cKi cStart cExt cLoc cPost rfl
    (fun s t => qEncBundle32OkPureE_eval (Pt := Pt) S ℓ w (σ := PfxSig S ℓ Pt) s t)
    (fun ρ =>
      (((gsupp_liftPureRed2_phases (W := SessG ℓ) MP R0_sat A).2.2.2.2.1 ρ).trans
        (liftC_reSamp_eq ℓ MP w hw0 R_orig.handlePost (AnsPred.inl A) ρ)).trans
        (congrArg (fun c => gsupp (prefixOpIface ℓ Pt MP w hw0) (AnsPred.inl A)
          (wireEval (lowerPrefixOpC ℓ Pt MP w hw0 c) ρ)) hPostEq))
    (fun m hm kq => prefixKiPostArm_kiRespLen S ℓ MP w nIO hWin A b qStart qTot hMPrim m hm .v2 .v0 rfl rfl kq)
    (fun m hm => prefixStartPostArm_kiRespLen S ℓ MP w nIO hWin A b qStart qTot hMPrim m hm .v2 .v0 rfl rfl)
    (extSmStepHaltedC_drvPost A b_on nInst _ _ _ rfl rfl rfl)
    (fun hHon t => extSmStepHaltedC_honest_resp S ℓ w MP hWin hHon t b_on nInst _ _ _ rfl rfl rfl)
    (fun m hm => by
      have hu_add : qTot + 1 + (qTot - (m + 1)) + 1 = qTot + 1 + (qTot - m) := by omega
      have hLoc' := haltedStepLocalSm_prefixSmSem S ℓ MP qep w hWin hMPrim b qStart qInst
        (qTot + 1 + (qTot - (m + 1))) (by omega) (Γ := SMQ :: Γ0)
        .v1 (.fst .v0) (.snd .v0) rfl rfl rfl
        (P := fun ρ => PrefixStateSem S ℓ b qStart (qTot + 1 + (qTot - (m + 1))) (ev1 ρ) ∧
          KindGsInv S ℓ (ev1 ρ))
        (fun _ h => h.1) (fun _ h => h.2)
      rwa [hu_add] at hLoc')

theorem handlePost_closed_reach2Sem {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ) (hu144 : 2 * qTot + 2 ≤ 2 ^ 144)
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A) :
    let cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
        [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
        (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)) :=
      (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).handlePost
    ∀ m, m < qTot → ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain),
      PrefixReach2 S ℓ nIO b qStart qTot (m + 1) s → KindGsInv S ℓ s →
      PrefixKiRespLenInv s.1.2.2.2.2.2.1 →
      (BitCodec.encode t).length ≤ nIO →
      ∀ rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A
        (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
        PrefixReach2Sem S ℓ b qStart qTot m rs.2 ∧ KindGsInv S ℓ rs.2 ∧
          PrefixKiRespLenInv rs.2.1.2.2.2.2.2.1 :=
  fun m hm s t hR2 hGs hKi hLen rs hrs =>
    let h := handlePost_closed_core S ℓ MP qep w nIO hWin b qStart qDR qInst k qTot hu144 hMPrim
      m hm s t hR2 hGs hKi hLen rs hrs
    ⟨h.1, h.2.1, h.2.2.1⟩

theorem handlePost_closed_honest_ans {Pt : Type} [BitCodec Pt] [Inhabited Pt] [Zero Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ) (hWin : RAMWordWindow w)
    (b : QueryBudget) (qStart qDR qInst k qTot : ℕ)
    (hu144 : 2 * qTot + 2 ≤ 2 ^ 144) (huW : 2 * qTot + 4 < 2 ^ (w - 32))
    {A : AnsPred (prefixLiftIface ℓ Pt MP w (hwPos hWin))} (hMPrim : MPrimGuardOn A)
    (hHon : PrefixSessHonestAns A) :
    let cPost : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin))
        [PrefixExecSigmaTy S ℓ Pt, (e2eTargetGameCodecSat S ℓ Pt w).Q]
        (.prod (e2eTargetGameCodecSat S ℓ Pt w).R (PrefixExecSigmaTy S ℓ Pt)) :=
      (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).handlePost
    ∀ m, m < qTot → ∀ (s : (PrefixExecSigmaTy S ℓ Pt).denote) (t : (BhG S ℓ).Domain),
      PrefixReach2 S ℓ nIO b qStart qTot (m + 1) s → KindGsInv S ℓ s →
      PrefixKiRespLenInv s.1.2.2.2.2.2.1 →
      (BitCodec.encode t).length ≤ nIO →
      ∀ rs ∈ gsupp (prefixLiftIface ℓ Pt MP w (hwPos hWin)) A
        (wireEval cPost (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil))),
        ShortAnsAt (BhG S ℓ) (bhAnsBudgetTight S ℓ) t
            ((e2eTargetGameCodecSat S ℓ Pt w).rdec t rs.1) ∧
          BhAnsWordWFSat w S ℓ t ((e2eTargetGameCodecSat S ℓ Pt w).rdec t rs.1) :=
  fun m hm s t hR2 hGs hKi hLen rs hrs =>
    (handlePost_closed_core S ℓ MP qep w nIO hWin b qStart qDR qInst k qTot hu144 hMPrim
      m hm s t hR2 hGs hKi hLen rs hrs).2.2.2 hHon huW

end Stage2Closed

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPreClosed
