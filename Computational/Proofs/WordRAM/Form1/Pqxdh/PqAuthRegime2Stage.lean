/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`PqAuthRegimePhase`, `AuPrimShortY`, `PqAuthRegimePrim` in signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePhase
-- proof-setup: allow-public-import (`MidRelKR`, `isGameKindB` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore
-- proof-setup: allow-public-import (`PreOut`, `arm2T` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2
-- proof-setup: allow-public-import (`Arm2ChainHonest`, `Arm2QueryCap` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
-- proof-setup: allow-public-import (`kiPrJ`, `kiPrWS` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves
-- proof-setup: allow-public-import (`pqCanonQFix`, `pqCanonQKind` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
-- proof-setup: allow-public-import (`authRdec`, `projVal`, `authRT` in exported signatures)
public import Computational.Proofs.SignalPqxdh.AtomicLift
-- proof-setup: allow-public-import (`CompOkAt`, `checkWp1`, `compQPred`, `AuthKindFuels`, `dispatchAuthQ` in signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms
-- proof-setup: allow-public-import (`GsuppFiniteAll` in `auPrim_gsuppFinite` signature)
public import Computational.Proofs.WordRAM.Compile.GsuppFiniteA
-- proof-setup: allow-public-import (`natHandlePC`, `natPrePC` in phase-congruence signatures)
public import Computational.Proofs.WordRAM.Native.PqPhaseCodec
-- proof-setup: allow-public-import (`pqCanonFB`, `pqCanonHB`, `NatInvAt`, `GenOKCFHT`, `NSerIT` in RAM phase helpers)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
-- proof-setup: allow-public-import (`exactX` in `prim_reSamp_dom_short` signature)
public import Computational.Proofs.WordRAM.Compile.CompXBExact
-- proof-setup: allow-public-import (`CompOps` in `prim_reSamp_dom_short` signature)
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
-- proof-setup: allow-public-import (`ndesSlopeTD` in `mkRamResPair` signature)
public import Computational.Proofs.WordRAM.Native.DesSlope
import Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
import Computational.Proofs.WordRAM.Compile.CompileCodec2
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Touched.NativePhase
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase
import Computational.Proofs.WordRAM.Native.PqPhaseCodecAt
import ProofLib.Solvers

/-!
# Parameterized 2-Stage `pqAuthPrimIface` Closer (`PqAuthRegime2Stage`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Shared across BOTH 2-stage `Auth` arms (`Auth.shcr` and `Auth.cpa`):
1. `(k, rem)`-indexed 2-stage `GuardedQueriesWithin` walkers;
2. `Auth2StagePack` and `Auth2StageHonestPack`;
3. Generic end-to-end closers (`kernelSim2Q`, `queryCap`, `chainHonest`) and RAM phase builders.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegime2Stage

open Classical
open OracleComp OracleSpec
open _root_.MainSecurity (AllGameQueriesFit BitCodec GameWireCodec RAMCfg RAMMacros RAMSnapshot
  ShortAnsAt TwoStageRAMTransducer TwoStageWireSpec WireCodec ramRunPhase restrictAnsAt stepFuel)
open _root_.ReductionDsl (Comp Env GameCodec Iface Mid Ops Sig TwoStageCostedReduction Ty
  pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthQuery PrimBaseSpec QueryBudget Setup authSpec primQueryBudget primSpec)
open _root_.SignalPqxdh.Costed (AuthPTag authCodec pqAuthPrimIface)
open _root_.SignalPqxdh.LegacyCosted (authRT authRdec)
open _root_.SignalPqxdh.Security (authKindCounts authPrimIfacePrimQueryWeight
  samplerZeroQueryWeight)
open _root_.SignalPqxdh.Security.RAM (authGame)
open Computational.Proofs.SignalPqxdh.AtomicLift (projVal)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries GuardedQueriesWithin PhaseOKG
  WireQueriesWithin compQFit run_simulateQ_ansGuard_inl)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ansGuard gsupp numRegs wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel wireEval1 wireEval2 wireRun1 wireRun1_inl
  wireRun1_inr_succ wireRun1_inr_zero wireRun1_pure wireRunFuel wireRunFuel_inl wireRunFuel_inr_succ
  wireRunFuel_inr_zero wireRunFuel_pure)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (AuthDomShort)
open Computational.Proofs.WordRAM.Form1.RestrictSupport (supportWhere)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscCore (MidRelKR allGameQueries_mono'
  isGameKindB isQueryBoundP_step_rem kernelSim2Q_withKindFuels2_coupKR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (pqAuthPrimWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (KernelSim2Q
  wireEval_queriesWithin_zero)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim2 pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePhase (AuPrimShortY ImplAnsOK
  evalRAMPhase_honest_of_phaseOKG_short_wireIso guardedQueriesWithin_of_compQFit_le
  guardedQueriesWithin_of_shortAnd implAnsOK_of_shortQ
  ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out res2_prim_queryCaps_along
  support_simulateQ_subset_gsupp_and supportWhere_sub_gsupp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (AuthPTagDomQ HonestPrimAnsR
  RespFitR authGame_kind_lt_two authPTagDomQ_to_domShort authPTagDomQ_to_nativeAns
  encode_rdec_le_of_respFitR gsupp_mono_ans pqPrimReSampAns pqPrimShortReSampAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArmHoles2 (arm2T)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (Arm2ChainHonest Arm2QueryCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (Arm2HonestLeaves Arm2PhaseLeaves
  arm2ChainHonest_of_leaves canonSpace primAnsHonest_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthPrimCapG nativeAnsAG
  pqECNatAuthPrimG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded PrimAnsHonest
  UnboundedAuthSide authNIO isGameKind isQueryBoundP_mono_pred pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)

/-! ## §1. `(k, rem)`-Indexed 2-Stage `GuardedQueriesWithin` Walkers -/

private theorem isQueryBoundP_inl_step {κ α : Type} {G : OracleSpec κ}
    (game : GameWireCodec G) (u : unifSpec.Domain)
    (mx : unifSpec.Range u → OracleComp (unifSpec + G) α) (rem : Fin 2 → ℕ)
    (hrem : ∀ kk : Fin 2, IsQueryBoundP (liftM ((unifSpec + G).query (.inl u)) >>= mx)
      (isGameKindB game kk) (rem kk)) :
    ∀ v (kk : Fin 2), IsQueryBoundP (mx v) (isGameKindB game kk) (rem kk) := by
  intro v kk; have hkk := hrem kk; rw [isQueryBoundP_query_bind_iff] at hkk
  simpa [isGameKindB] using hkk.2 v

private theorem gsupp_map_some {ι : Type} {T : OracleSpec ι} {J : Iface pqAtomicSig T}
    {A : AnsPred J} {α β : Type} {f : α → β} {m : OracleComp (unifSpec + wireSpec J) α} {r : β}
    (hr : r ∈ gsupp J A (f <$> m)) : ∃ v ∈ gsupp J A m, f v = r := by
  simp only [gsupp, Set.mem_ofPred_eq, simulateQ_map, OptionT.run_map, support_map] at hr
  obtain ⟨o, ho, heq⟩ := hr; rcases o with _ | v
  · simp at heq
  · simp only [Option.map_some, Option.some.injEq] at heq; exact ⟨v, ho, heq⟩

private theorem wireInl_gq_gsupp {ι : Type} {T : OracleSpec ι} {J : Iface pqAtomicSig T}
    {A : AnsPred J} {Q : ∀ g : J.Tag, (J.dom g).denote → Prop} {α : Type}
    (u : unifSpec.Domain) (f : unifSpec.Range u → OracleComp (unifSpec + wireSpec J) α)
    {P : α → Prop}
    (h : ∀ v, GuardedQueriesWithin J A Q (fun _ => 0) 0 (f v) ∧
      ∀ m ∈ gsupp J A (f v), P m) :
    GuardedQueriesWithin J A Q (fun _ => 0) 0
        (liftM ((unifSpec + wireSpec J).query (.inl u)) >>= f) ∧
      (∀ m ∈ gsupp J A (liftM ((unifSpec + wireSpec J).query (.inl u)) >>= f), P m) := by
  refine ⟨?_, ?_⟩
  · unfold GuardedQueriesWithin
    rw [run_simulateQ_ansGuard_inl]
    simp only [WireQueriesWithin, construct_query_bind]
    exact fun v => (h v).1
  · intro m hm
    simp only [gsupp, Set.mem_ofPred_eq] at hm
    rw [run_simulateQ_ansGuard_inl, mem_support_bind_iff] at hm
    obtain ⟨v, -, hmv⟩ := hm; exact (h v).2 m hmv

theorem wireRun1_rem_queriesWithin {O : Ops pqAtomicSig} {ι : Type}
    {T : OracleSpec ι} {J : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (game : GameWireCodec G) (hkind_lt : ∀ t : G.Domain, game.kind t < 2)
    (A : AnsPred J) (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (R : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out)
    (Reach1 : (Fin 2 → ℕ) → R.σ.denote → Prop)
    (ReachP : (Fin 2 → ℕ) → R.π.denote → R.σ.denote → Prop) (nQ : ℕ)
    (hPre : ∀ rem s t (kk : Fin 2), game.kind t = kk.val → 0 < rem kk →
      (game.encQ t).length ≤ nQ → Reach1 rem s →
      GuardedQueriesWithin J A Q (fun _ => 0) 0
          (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ v ∈ gsupp J A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
          Sum.elim (fun p => Reach1 (Function.update rem kk (rem kk - 1)) p.2)
            (fun p => ReachP (Function.update rem kk (rem kk - 1)) p.2.1 p.2.2) v))
    (dflt : Bool) (oa : OracleComp (unifSpec + G) Bool) :
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (s : R.σ.denote), Reach1 rem s →
      AllGameQueries (fun t => (game.encQ t).length ≤ nQ) oa →
      (∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB game kk) (rem kk)) →
      GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireRun1 R dflt oa k s) ∧
      (∀ m ∈ gsupp J A (wireRun1 R dflt oa k s),
        match m with
        | .done _ s' => ∃ rem', Reach1 rem' s'
        | .paused _ _ pv s' cont =>
            ∃ rem', ReachP rem' pv s' ∧
              (∀ ans, AllGameQueries (fun t₂ => (game.encQ t₂).length ≤ nQ) (cont ans)) ∧
              (∀ ans (kk : Fin 2), IsQueryBoundP (cont ans) (isGameKindB game kk) (rem' kk))) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
      intro k rem s hR _ _; rw [wireRun1_pure]
      exact ⟨GuardedQueriesWithin.pure 0 _, fun m hm => by cases mem_gsupp_pure hm; exact ⟨rem, hR⟩⟩
  | query_bind q mx ih =>
      intro k rem s hR hFit hrem
      simp only [AllGameQueries, construct_query_bind] at hFit
      rcases q with u | t
      · rw [wireRun1_inl]
        have hrem' := isQueryBoundP_inl_step game u mx rem hrem
        exact wireInl_gq_gsupp u (fun x => wireRun1 R dflt (mx x) k s)
          fun v => ih v k rem s hR (hFit v) (hrem' v)
      · cases k with
        | zero =>
            rw [wireRun1_inr_zero]
            exact ⟨GuardedQueriesWithin.pure 0 _, fun m hm => by
              cases mem_gsupp_pure hm; exact ⟨rem, hR⟩⟩
        | succ k =>
            obtain ⟨htLen, hFitK⟩ := hFit
            let kk : Fin 2 := ⟨game.kind t, hkind_lt t⟩
            obtain ⟨hrPos, hrem'⟩ := isQueryBoundP_step_rem game hkind_lt t mx rem hrem
            obtain ⟨hq0, hg⟩ := hPre rem s t kk rfl hrPos htLen hR
            rw [wireRun1_inr_succ]
            refine ⟨GuardedQueriesWithin.bind hq0 (n₂ := 0) fun o ho => ?_, fun m hm => ?_⟩
            · have hgo := hg o ho
              rcases o with ⟨v, s'⟩ | ⟨_, _, _⟩
              · exact (ih (Cd.rdec t v) k _ s' hgo (hFitK _) (hrem' _)).1
              · exact GuardedQueriesWithin.pure 0 _
            · obtain ⟨o, ho, hmo⟩ := mem_gsupp_bind hm
              have hgo := hg o ho
              rcases o with ⟨v, s'⟩ | ⟨_, pv, s'⟩
              · exact (ih (Cd.rdec t v) k _ s' hgo (hFitK _) (hrem' _)).2 m hmo
              · cases mem_gsupp_pure hmo
                exact ⟨Function.update rem kk (rem kk - 1), hgo, hFitK, hrem'⟩

theorem wireEval1_rem_queriesWithin {O : Ops pqAtomicSig} {ι : Type}
    {T : OracleSpec ι} {J : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (game : GameWireCodec G) (hkind_lt : ∀ t : G.Domain, game.kind t < 2)
    (A : AnsPred J) (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (R : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out)
    (Reach1 : (Fin 2 → ℕ) → R.σ.denote → Prop)
    (ReachP : (Fin 2 → ℕ) → R.π.denote → R.σ.denote → Prop)
    (q₁ nQ : ℕ) (counts : Fin 2 → ℕ) (x₁ : rIn.denote)
    (hInit : GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireEval R.init (.cons x₁ .nil)) ∧
      ∀ p ∈ gsupp J A (wireEval R.init (.cons x₁ .nil)), Reach1 counts p.2)
    (hPre : ∀ rem s t (kk : Fin 2), game.kind t = kk.val → 0 < rem kk →
      (game.encQ t).length ≤ nQ → Reach1 rem s →
      GuardedQueriesWithin J A Q (fun _ => 0) 0
          (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ v ∈ gsupp J A (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
          Sum.elim (fun p => Reach1 (Function.update rem kk (rem kk - 1)) p.2)
            (fun p => ReachP (Function.update rem kk (rem kk - 1)) p.2.1 p.2.2) v))
    (hCD : ∀ rem s bOut, Reach1 rem s →
      GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireEval R.chDone (.cons s (.cons bOut .nil))))
    (dflt : Bool) (oa : OracleComp (unifSpec + G) Bool)
    (hFit : AllGameQueries (fun t => (game.encQ t).length ≤ nQ) oa)
    (hrem0 : ∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB game kk) (counts kk)) :
    GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireEval1 R (fun _ => oa) x₁ q₁ dflt) ∧
    (∀ cm ∈ gsupp J A (wireEval1 R (fun _ => oa) x₁ q₁ dflt),
      match cm.2 with
      | .done _ s' => ∃ rem', Reach1 rem' s'
      | .paused _ _ pv s' cont =>
          ∃ rem', ReachP rem' pv s' ∧
            (∀ ans, AllGameQueries (fun t₂ => (game.encQ t₂).length ≤ nQ) (cont ans)) ∧
            (∀ ans (kk : Fin 2), IsQueryBoundP (cont ans) (isGameKindB game kk) (rem' kk))) := by
  have hLoop := fun p hp => wireRun1_rem_queriesWithin game hkind_lt A Q R Reach1 ReachP nQ hPre
    dflt oa q₁ counts p.2 (hInit.2 p hp) hFit hrem0
  unfold wireEval1
  refine ⟨GuardedQueriesWithin.bind hInit.1 (n₂ := 0) fun p hp => ?_, fun cm hcm => ?_⟩
  · refine GuardedQueriesWithin.bind (hLoop p hp).1 (n₂ := 0) fun m hm => ?_
    have hMR := (hLoop p hp).2 m hm
    rcases m with ⟨bOut, s'⟩ | ⟨_, _, _, _, _⟩
    · obtain ⟨rem', hR'⟩ := hMR
      exact GuardedQueriesWithin.bind (hCD rem' s' bOut hR') (n₂ := 0) fun _ _ =>
        GuardedQueriesWithin.pure 0 _
    · exact GuardedQueriesWithin.pure 0 _
  · obtain ⟨p, hp, hm1⟩ := mem_gsupp_bind hcm
    obtain ⟨m, hm, hcd⟩ := mem_gsupp_bind hm1
    have hMR := (hLoop p hp).2 m hm
    rcases m with ⟨bOut, s'⟩ | ⟨t, c, pv, s', cont⟩
    · obtain ⟨chOut, _, hpure⟩ := mem_gsupp_bind hcd; cases mem_gsupp_pure hpure; exact hMR
    · cases mem_gsupp_pure hcd; exact hMR

theorem wireRunFuel_rem_queriesWithin {O : Ops pqAtomicSig} {ι : Type}
    {T : OracleSpec ι} {J : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {σ : Ty pqAtomicSig}
    (game : GameWireCodec G) (hkind_lt : ∀ t : G.Domain, game.kind t < 2)
    (A : AnsPred J) (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (h : Comp O J [σ, Cd.Q] (.prod Cd.R σ))
    (Reach2 : (Fin 2 → ℕ) → σ.denote → Prop) (nQ : ℕ)
    (hPost : ∀ rem s t (kk : Fin 2), game.kind t = kk.val → 0 < rem kk →
      (game.encQ t).length ≤ nQ → Reach2 rem s →
      GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireEval h (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ v ∈ gsupp J A (wireEval h (.cons s (.cons (Cd.qenc t) .nil))),
          Reach2 (Function.update rem kk (rem kk - 1)) v.2))
    (dflt : Bool) (oa : OracleComp (unifSpec + G) Bool) :
    ∀ (k : ℕ) (rem : Fin 2 → ℕ) (s : σ.denote), Reach2 rem s →
      AllGameQueries (fun t => (game.encQ t).length ≤ nQ) oa →
      (∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB game kk) (rem kk)) →
      GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireRunFuel h dflt oa k s) ∧
      (∀ p ∈ gsupp J A (wireRunFuel h dflt oa k s), ∃ rem', Reach2 rem' p.2) := by
  induction oa using OracleComp.inductionOn with
  | pure _ =>
      intro _ rem s hR _ _; rw [wireRunFuel_pure]
      exact ⟨GuardedQueriesWithin.pure 0 _, fun p hp => by cases mem_gsupp_pure hp; exact ⟨rem, hR⟩⟩
  | query_bind q mx ih =>
      intro k rem s hR hFit hrem
      simp only [AllGameQueries, construct_query_bind] at hFit
      rcases q with u | t
      · rw [wireRunFuel_inl]
        have hrem' := isQueryBoundP_inl_step game u mx rem hrem
        exact wireInl_gq_gsupp u (fun x => wireRunFuel h dflt (mx x) k s)
          fun v => ih v k rem s hR (hFit v) (hrem' v)
      · cases k with
        | zero =>
            rw [wireRunFuel_inr_zero]
            exact ⟨GuardedQueriesWithin.pure 0 _, fun p hp => by
              cases mem_gsupp_pure hp; exact ⟨rem, hR⟩⟩
        | succ k =>
            obtain ⟨htLen, hFitK⟩ := hFit
            let kk : Fin 2 := ⟨game.kind t, hkind_lt t⟩
            obtain ⟨hrPos, hrem'⟩ := isQueryBoundP_step_rem game hkind_lt t mx rem hrem
            obtain ⟨hq0, hg⟩ := hPost rem s t kk rfl hrPos htLen hR
            rw [wireRunFuel_inr_succ]
            refine ⟨GuardedQueriesWithin.bind (GuardedQueriesWithin.map _ hq0) (n₂ := 0) fun r hr => ?_,
              fun p hp => ?_⟩
            · obtain ⟨v, ho, rfl⟩ := gsupp_map_some hr
              exact (ih _ k _ v.2 (hg v ho) (hFitK _) (hrem' _)).1
            · obtain ⟨r, hr, hpr⟩ := mem_gsupp_bind hp
              obtain ⟨v, ho, rfl⟩ := gsupp_map_some hr
              exact (ih _ k _ v.2 (hg v ho) (hFitK _) (hrem' _)).2 p hpr

theorem wireEval2_rem_queriesWithin {O : Ops pqAtomicSig} {ι : Type}
    {T : OracleSpec ι} {J : Iface pqAtomicSig T} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn ch rIn2 out : Ty pqAtomicSig}
    (game : GameWireCodec G) (hkind_lt : ∀ t : G.Domain, game.kind t < 2)
    (A : AnsPred J) (Q : ∀ g : J.Tag, (J.dom g).denote → Prop)
    (R : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out)
    (Reach2 : (Fin 2 → ℕ) → R.σ.denote → Prop)
    (ReachP : (Fin 2 → ℕ) → R.π.denote → R.σ.denote → Prop)
    (q₂ nQ : ℕ) (y : rIn2.denote) (dflt : Bool)
    (hRes : ∀ rem pv s, ReachP rem pv s →
      GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))) ∧
      ∀ v ∈ gsupp J A (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 rem v.2)
    (hPost : ∀ rem s t (kk : Fin 2), game.kind t = kk.val → 0 < rem kk →
      (game.encQ t).length ≤ nQ → Reach2 rem s →
      GuardedQueriesWithin J A Q (fun _ => 0) 0
          (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))) ∧
        (∀ v ∈ gsupp J A (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))),
          Reach2 (Function.update rem kk (rem kk - 1)) v.2))
    (hFin : ∀ rem s bOut, Reach2 rem s → GuardedQueriesWithin J A Q (fun _ => 0) 0
      (wireEval R.finish (.cons s (.cons bOut (.cons y .nil)))))
    (m : Mid G Bool R.π.denote R.σ.denote ch.denote)
    (hm : match m with
      | .done _ s => ∃ rem, Reach2 rem s
      | .paused _ _ pv s cont =>
          ∃ rem, ReachP rem pv s ∧
            (∀ ans, AllGameQueries (fun t₂ => (game.encQ t₂).length ≤ nQ) (cont ans)) ∧
            (∀ ans (kk : Fin 2), IsQueryBoundP (cont ans) (isGameKindB game kk) (rem kk))) :
    GuardedQueriesWithin J A Q (fun _ => 0) 0 (wireEval2 R m y q₂ dflt) := by
  rcases m with ⟨bOut, s⟩ | ⟨t, _, pv, s, cont⟩
  · obtain ⟨rem, hR⟩ := hm; simp only [wireEval2, pure_bind]; exact hFin rem s bOut hR
  · obtain ⟨rem, hRP, hFitK, hremK⟩ := hm
    obtain ⟨hqRes, hrRes⟩ := hRes rem pv s hRP
    simp only [wireEval2]
    refine GuardedQueriesWithin.bind (GuardedQueriesWithin.map _ hqRes) (n₂ := 0) fun r hr => ?_
    obtain ⟨v, ho, rfl⟩ := gsupp_map_some hr
    have hqPost := wireRunFuel_rem_queriesWithin game hkind_lt A Q R.handlePost Reach2 nQ hPost
      dflt (cont (Cd.rdec t v.1)) q₂ rem v.2 (hrRes v ho) (hFitK _) (hremK _)
    exact GuardedQueriesWithin.bind hqPost.1 (n₂ := 0) fun q hq =>
      let ⟨rem', hR'⟩ := hqPost.2 q hq; hFin rem' q.2 q.1 hR'

/-! ## §2. Unified `Auth2StagePack` & `Auth2StageHonestPack` -/

/-- `0 < w` from `UnboundedAuthSide`. -/
theorem hw0OfSide {S : Setup} {b : QueryBudget} {w n : ℕ} (hs : UnboundedAuthSide S b w n) : 0 < w := by
  have := hs.1.1; bound_solve

/-- Transparent `PhaseOKG` shorthand on `kiPrJ w hw0` at `pqPrimReSampAns w hw0`. -/
abbrev auPhaseOKG {w : ℕ} (hw0 : 0 < w) {Γ τ} {α : Type}
    (prog : _root_.MainSecurity.RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs)
    (inB : List Bool) (cm : Comp pqAtomicOps (kiPrJ w hw0) Γ τ) (ρ : Env Γ) (f : τ.denote → α)
    (P : List Bool × RAMSnapshot numRegs → α → Prop) : Prop :=
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc (pqPrimReSampAns w hw0) prog fuel snap inB cm ρ f P

/-- Transparent `supportWhere (wireAnsPred (pqPrimReSampAns w hw0)) (ramRunPhase ...)` shorthand. -/
abbrev auRamSupp {w : ℕ} (hw0 : 0 < w)
    (prog : _root_.MainSecurity.RAMProgram numRegs) (fuel : ℕ) (snap : RAMSnapshot numRegs)
    (inB : List Bool) : Set (Option (List Bool × RAMCfg numRegs)) :=
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  supportWhere (wireAnsPred (pqPrimReSampAns w hw0))
    (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none prog fuel snap inB)

/-- Complete worst-case per-phase bundle for a 2-stage `pqAuthPrimIface` `Auth` reduction
(`Auth.shcr` or `Auth.cpa`). -/
structure Auth2StagePack (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd0 : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      rIn .unit .bool ch rIn2 out)
    (wire : TwoStageWireSpec (authSpec S) primSpec primSpec PrimBaseSpec
      rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    (rc : RedCode2) (ksPre ksPost : List ℕ) (chOK : ch.denote → Prop) where
  hGame : wire.game = authGame S
  hAIn : ∀ outBits, ∃ a tail, wire.cAIn.decode outBits = some (a, tail)
  Inv₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd0.σ.denote → Prop
  Reach₁ : (Fin 2 → ℕ) → Rd0.σ.denote → Prop
  InvD : Bool → RAMSnapshot numRegs → Rd0.σ.denote → Prop
  InvP : (Fin 2 → ℕ) → AuthQuery S → RAMSnapshot numRegs → Rd0.π.denote → Rd0.σ.denote → Prop
  ReachP : (Fin 2 → ℕ) → Rd0.π.denote → Rd0.σ.denote → Prop
  Inv₂ : rIn2.denote → ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Rd0.σ.denote → Prop
  Reach₂ : (Fin 2 → ℕ) → Rd0.σ.denote → Prop
  reach1_to_reach2 : ∀ rem s, Reach₁ rem s → Reach₂ rem s
  qInit : (reSampR2 (pqBaseSampFn w (hw0OfSide hs)) Rd0).init.queries (fun _ => 1) (fun _ => 0) ≤
    pqCanonQFix S b (b.q_ro + b.q_roRoot)
  qCD : (reSampR2 (pqBaseSampFn w (hw0OfSide hs)) Rd0).chDone.queries (fun _ => 1) (fun _ => 0) ≤
    pqCanonQFix S b (b.q_ro + b.q_roRoot)
  qRes : (reSampR2 (pqBaseSampFn w (hw0OfSide hs)) Rd0).resume.queries (fun _ => 1) (fun _ => 0) ≤
    pqCanonQFix S b (b.q_ro + b.q_roRoot)
  qFin : (reSampR2 (pqBaseSampFn w (hw0OfSide hs)) Rd0).finish.queries (fun _ => 1) (fun _ => 0) ≤
    pqCanonQFix S b (b.q_ro + b.q_roRoot)
  qPre0 : (reSampR2 (pqBaseSampFn w (hw0OfSide hs)) Rd0).handlePre.queries (fun _ => 1) (fun _ => 0) ≤
    pqCanonQKind S b (b.q_ro + b.q_roRoot) 0
  qPost0 : (reSampR2 (pqBaseSampFn w (hw0OfSide hs)) Rd0).handlePost.queries (fun _ => 1) (fun _ => 0) ≤
    pqCanonQKind S b (b.q_ro + b.q_roRoot) 0
  qPre1 :
    let hw0 := hw0OfSide hs; let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    ∀ s (t : AuthQuery S), (authGame S).kind t = 1 →
      GuardedQueriesWithin (kiPrJ w hw0)
        (fun g x y => AuPrimShortY g x y ∧ pqPrimReSampAns w hw0 g x y)
        AuthPTagDomQ (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
        (wireEval Rd'.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)))
  qPost1 :
    let hw0 := hw0OfSide hs; let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    ∀ s (t : AuthQuery S), (authGame S).kind t = 1 →
      GuardedQueriesWithin (kiPrJ w hw0)
        (fun g x y => AuPrimShortY g x y ∧ pqPrimReSampAns w hw0 g x y)
        AuthPTagDomQ (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) 1)
        (wireEval Rd'.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil)))
  totalQ :
    let hw0 := hw0OfSide hs
    (reSampR2 (pqBaseSampFn w hw0) Rd0).totalQueries (I := kiPrJ w hw0)
      authPrimIfacePrimQueryWeight samplerZeroQueryWeight b.q_total ≤ primQueryBudget S b
  dslInit :
    let hw0 := hw0OfSide hs; let J := kiPrJ w hw0
    let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0; let Ans := pqPrimReSampAns w hw0
    ∀ x₁ : rIn.denote, (wire.cIn₁.encode x₁).length ≤ authNIO n →
      compQFit (I := J) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) Rd'.init (.cons x₁ .nil) ∧
      compQFit (I := J) (pqPrimShortReSampAns w hw0) AuthPTagDomQ Rd'.init (.cons x₁ .nil) ∧
      (∀ v ∈ gsupp J Ans (wireEval Rd'.init (.cons x₁ .nil)), Reach₁ (authKindCounts b) v.2)
  dslCD :
    let hw0 := hw0OfSide hs; let J := kiPrJ w hw0
    let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0; let Ans := pqPrimReSampAns w hw0
    ∀ rem s (c₀ : Bool), Reach₁ rem s →
      compQFit (I := J) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) Rd'.chDone
        (.cons s (.cons c₀ .nil)) ∧
      compQFit (I := J) (pqPrimShortReSampAns w hw0) AuthPTagDomQ Rd'.chDone
        (.cons s (.cons c₀ .nil))
  dslPre :
    let hw0 := hw0OfSide hs; let J := kiPrJ w hw0
    let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0; let Ans := pqPrimReSampAns w hw0
    ∀ rem s (t : AuthQuery S) (kk : Fin 2),
      wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n → Reach₁ rem s →
      compQFit (I := J) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) Rd'.handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
      compQFit (I := J) (pqPrimShortReSampAns w hw0) AuthPTagDomQ Rd'.handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
      (∀ v ∈ gsupp J Ans (wireEval Rd'.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Sum.elim (fun u => Reach₁ (Function.update rem kk (rem kk - 1)) u.2)
          (fun u => ReachP (Function.update rem kk (rem kk - 1)) u.2.1 u.2.2) v)
  dslRes :
    let hw0 := hw0OfSide hs; let J := kiPrJ w hw0
    let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0; let Ans := pqPrimReSampAns w hw0
    ∀ rem pv s, ReachP rem pv s → ∀ y : rIn2.denote, (wire.cIn₂.encode y).length ≤ authNIO n →
      compQFit (I := J) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) Rd'.resume
        (.cons s (.cons pv (.cons y .nil))) ∧
      compQFit (I := J) (pqPrimShortReSampAns w hw0) AuthPTagDomQ Rd'.resume
        (.cons s (.cons pv (.cons y .nil))) ∧
      (∀ v ∈ gsupp J Ans (wireEval Rd'.resume (.cons s (.cons pv (.cons y .nil)))), Reach₂ rem v.2)
  dslPost :
    let hw0 := hw0OfSide hs; let J := kiPrJ w hw0
    let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0; let Ans := pqPrimReSampAns w hw0
    ∀ rem s (t : AuthQuery S) (kk : Fin 2),
      wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n → Reach₂ rem s →
      compQFit (I := J) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) Rd'.handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
      compQFit (I := J) (pqPrimShortReSampAns w hw0) AuthPTagDomQ Rd'.handlePost
        (.cons s (.cons ((authCodec S).qenc t) .nil)) ∧
      (∀ v ∈ gsupp J Ans (wireEval Rd'.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Reach₂ (Function.update rem kk (rem kk - 1)) v.2)
  dslFin :
    let hw0 := hw0OfSide hs; let J := kiPrJ w hw0
    let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0; let Ans := pqPrimReSampAns w hw0
    ∀ rem s (c₀ : Bool), Reach₂ rem s → ∀ y : rIn2.denote, (wire.cIn₂.encode y).length ≤ authNIO n →
      compQFit (I := J) Ans (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) Rd'.finish
        (.cons s (.cons c₀ (.cons y .nil))) ∧
      compQFit (I := J) (pqPrimShortReSampAns w hw0) AuthPTagDomQ Rd'.finish
        (.cons s (.cons c₀ (.cons y .nil)))
  ramInit :
    let hw0 := hw0OfSide hs; let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    let TR := arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd' rc ksPre ksPost
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    ∀ x₁ : rIn.denote, (wire.cIn₁.encode x₁).length ≤ authNIO n →
      auPhaseOKG hw0 TR.initP TR.tInit (RAMSnapshot.empty numRegs) (wire.cIn₁.encode x₁)
        Rd'.init (.cons x₁ .nil) id
        (fun p r => wire.cAIn.decodeOut p.1 = r.1 ∧ Inv₁ b.q_total (authKindCounts b) p.2 r.2) ∧
      (∀ {outB c}, some (outB, c) ∈ auRamSupp hw0 TR.initP TR.tInit (RAMSnapshot.empty numRegs)
        (wire.cIn₁.encode x₁) → ∀ a ∈ c.touched, a < Sp)
  ramCD :
    let hw0 := hw0OfSide hs; let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    let TR := arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd' rc ksPre ksPost
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    ∀ k rem snap s (c₀ : Bool), Inv₁ k rem snap s → Reach₁ rem s →
      auPhaseOKG hw0 TR.chDoneP TR.tCD snap (wire.cAOut.encode c₀) Rd'.chDone
        (.cons s (.cons c₀ .nil)) id (fun p chV => wire.cCh.decodeOut p.1 = chV ∧ InvD c₀ p.2 s) ∧
      ((∀ a ∈ snap.touched, a < Sp) →
        ∀ {outB c}, some (outB, c) ∈ auRamSupp hw0 TR.chDoneP TR.tCD snap (wire.cAOut.encode c₀) →
          (∀ a ∈ c.touched, a < Sp) ∧ ∃ chV tail, wire.cCh.decode outB = some (chV, tail) ∧ chOK chV)
  ramDone :
    let hw0 := hw0OfSide hs; let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    let TR := arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd' rc ksPre ksPost
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    ∀ c₀ snap s rem, InvD c₀ snap s → Reach₂ rem s →
      ∀ y : rIn2.denote, (wire.cIn₂.encode y).length ≤ authNIO n →
      auPhaseOKG hw0 TR.finishP TR.tFin snap (wire.cAOut.encode c₀ ++ wire.cIn₂.encode y)
        Rd'.finish (.cons s (.cons c₀ (.cons y .nil))) id (fun p o => wire.cOut.decodeOut p.1 = o) ∧
      ((∀ a ∈ snap.touched, a < Sp) →
        ∀ {outB c}, some (outB, c) ∈ auRamSupp hw0 TR.finishP TR.tFin snap
          (wire.cAOut.encode c₀ ++ wire.cIn₂.encode y) →
          (∀ a ∈ c.touched, a < Sp) ∧ ∃ o' tail, wire.cOut.decode outB = some (o', tail))
  ramPre :
    let hw0 := hw0OfSide hs; let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    let TR := arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd' rc ksPre ksPost
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    ∀ k rem snap s (t : AuthQuery S) (kk : Fin 2),
      wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
      Inv₁ (k + 1) rem snap s → Reach₁ rem s →
      auPhaseOKG hw0 TR.handlePreP (stepFuel w TR.tPre TR.tPreK wire.game t) snap
        (wire.game.encQ t) Rd'.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) id
        (PreRel Rd' t wire.game wire.cCh (Inv₁ k (Function.update rem kk (rem kk - 1)))
          (InvP (Function.update rem kk (rem kk - 1)) t)) ∧
      ((∀ a ∈ snap.touched, a < Sp) →
        ∀ {outB c}, some (outB, c) ∈ auRamSupp hw0 TR.handlePreP
          (stepFuel w TR.tPre TR.tPreK wire.game t) snap (wire.game.encQ t) →
          (∀ a ∈ c.touched, a < Sp) ∧
          match outB with
          | true :: chBits => ∃ chV tail, wire.cCh.decode chBits = some (chV, tail) ∧ chOK chV
          | false :: respBits => respBits = BitCodec.encode (wire.game.decR t respBits)
          | [] => False)
  ramRes :
    let hw0 := hw0OfSide hs; let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    let TR := arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd' rc ksPre ksPost
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    ∀ rem t snap pv s, InvP rem t snap pv s → ReachP rem pv s →
      ∀ y : rIn2.denote, (wire.cIn₂.encode y).length ≤ authNIO n →
      auPhaseOKG hw0 TR.resumeP TR.tRes snap (wire.cIn₂.encode y)
        Rd'.resume (.cons s (.cons pv (.cons y .nil))) (fun p => ((authCodec S).rdec t p.1, p.2))
        (fun p r => wire.game.decR t p.1 = r.1 ∧ Inv₂ y b.q_total rem p.2 r.2) ∧
      ((∀ a ∈ snap.touched, a < Sp) →
        ∀ {outB c}, some (outB, c) ∈ auRamSupp hw0 TR.resumeP TR.tRes snap (wire.cIn₂.encode y) →
          (∀ a ∈ c.touched, a < Sp) ∧ outB = BitCodec.encode (wire.game.decR t outB))
  ramPostFin :
    let hw0 := hw0OfSide hs; let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    let TR := arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd' rc ksPre ksPost
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    ∀ y k rem snap s, Inv₂ y k rem snap s → Reach₂ rem s →
      (wire.cIn₂.encode y).length ≤ authNIO n → ∀ c₀ : Bool,
      auPhaseOKG hw0 TR.finishP TR.tFin snap (wire.cAOut.encode c₀ ++ wire.cIn₂.encode y)
        Rd'.finish (.cons s (.cons c₀ (.cons y .nil))) id (fun p o => wire.cOut.decodeOut p.1 = o) ∧
      ((∀ a ∈ snap.touched, a < Sp) →
        ∀ {outB c}, some (outB, c) ∈ auRamSupp hw0 TR.finishP TR.tFin snap
          (wire.cAOut.encode c₀ ++ wire.cIn₂.encode y) →
          (∀ a ∈ c.touched, a < Sp) ∧ ∃ o' tail, wire.cOut.decode outB = some (o', tail))
  ramPost :
    let hw0 := hw0OfSide hs; let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    let TR := arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd' rc ksPre ksPost
    let Sp := canonSpace S b (b.q_ro + b.q_roRoot) (authNIO n)
    ∀ y k rem snap s (t : AuthQuery S) (kk : Fin 2),
      wire.game.kind t = kk.val → 0 < rem kk → (wire.game.encQ t).length ≤ n →
      Inv₂ y (k + 1) rem snap s → Reach₂ rem s → (wire.cIn₂.encode y).length ≤ authNIO n →
      auPhaseOKG hw0 TR.handlePostP (stepFuel w TR.tPost TR.tPostK wire.game t) snap
        (wire.game.encQ t) Rd'.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))
        (fun p => ((authCodec S).rdec t p.1, p.2))
        (fun p r => wire.game.decR t p.1 = r.1 ∧
          Inv₂ y k (Function.update rem kk (rem kk - 1)) p.2 r.2) ∧
      ((∀ a ∈ snap.touched, a < Sp) →
        ∀ {outB c}, some (outB, c) ∈ auRamSupp hw0 TR.handlePostP
          (stepFuel w TR.tPost TR.tPostK wire.game t) snap (wire.game.encQ t) →
          (∀ a ∈ c.touched, a < Sp) ∧ outB = BitCodec.encode (wire.game.decR t outB))

/-- Honest-run per-phase invariants for a 2-stage `pqAuthPrimIface` `Auth` reduction. -/
structure Auth2StageHonestPack (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    {rIn ch rIn2 out : Ty pqAtomicSig}
    (Rd0 : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
      rIn .unit .bool ch rIn2 out)
    (wire : TwoStageWireSpec (authSpec S) primSpec primSpec PrimBaseSpec
      rIn.denote ch.denote rIn2.denote Unit Bool out.denote)
    (chOK : ch.denote → Prop) (honestIn₁ : rIn.denote → Prop)
    (honestIn₂ : ch.denote → rIn2.denote → Prop) where
  HSt : (Fin 2 → ℕ) → Rd0.σ.denote → Prop
  HSt₂ : (Fin 2 → ℕ) → Rd0.σ.denote → Prop
  HPause : (Fin 2 → ℕ) → ch.denote → AuthQuery S → Rd0.π.denote → Rd0.σ.denote → Prop
  hIn₁_fit : ∀ x₁, honestIn₁ x₁ → (wire.cIn₁.encode x₁).length ≤ authNIO n
  hIn₂_fit : ∀ c y, chOK c → honestIn₂ c y → (wire.cIn₂.encode y).length ≤ authNIO n
  hInit :
    let hw0 := hw0OfSide hs; let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    ∀ x₁, honestIn₁ x₁ →
      ∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR (wireEval Rd'.init (.cons x₁ .nil)),
        HSt (authKindCounts b) v.2
  hPre :
    let hw0 := hw0OfSide hs; let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    ∀ rem s (t : AuthQuery S) (kk : Fin 2), (authGame S).kind t = kk.val → 0 < rem kk →
      HSt rem s → ((authGame S).encQ t).length ≤ n →
      ∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR
        (wireEval Rd'.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))),
        Sum.elim (fun u => RespFitR t (authRdec (projVal authRT u.1)) ∧
            HSt (Function.update rem kk (rem kk - 1)) u.2)
          (fun u => chOK u.1 ∧ HPause (Function.update rem kk (rem kk - 1)) u.1 t u.2.1 u.2.2) v
  hRes :
    let hw0 := hw0OfSide hs; let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    ∀ rem c t pv s, chOK c → HPause rem c t pv s → ∀ y, honestIn₂ c y →
      ∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR (wireEval Rd'.resume (.cons s (.cons pv (.cons y .nil)))),
        RespFitR t (authRdec (projVal authRT v.1)) ∧ HSt₂ rem v.2
  hPost :
    let hw0 := hw0OfSide hs; let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    ∀ rem s (t : AuthQuery S) (kk : Fin 2), (authGame S).kind t = kk.val → 0 < rem kk →
      HSt₂ rem s → ((authGame S).encQ t).length ≤ n →
      ∀ v ∈ gsupp (kiPrJ w hw0) HonestPrimAnsR
        (wireEval Rd'.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))),
        RespFitR t (authRdec (projVal authRT v.1)) ∧ HSt₂ (Function.update rem kk (rem kk - 1)) v.2

/-! ## §3. End-to-End `KernelSim2Q`, `Arm2QueryCap`, & `Arm2ChainHonest` Closers -/

section Closers

variable {S : Setup} {b : QueryBudget} {w n : ℕ} {hs : UnboundedAuthSide S b w n}
  {rIn ch rIn2 out : Ty pqAtomicSig}
  {Rd0 : TwoStageCostedReduction pqAtomicOps pqAuthPrimIface (authSpec S) (authCodec S)
    rIn .unit .bool ch rIn2 out}
  {wire : TwoStageWireSpec (authSpec S) primSpec primSpec PrimBaseSpec
    rIn.denote ch.denote rIn2.denote Unit Bool out.denote}
  {rc : RedCode2} {ksPre ksPost : List ℕ} {chOK : ch.denote → Prop}

private theorem shortAns_to_ans {w : ℕ} (hw0 : 0 < w) :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    ∀ g x y, AuthPTagDomQ g x →
      ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y →
      pqPrimReSampAns w hw0 g x y :=
  letI := (kiPrWS w hw0).domCodec
  letI := (kiPrWS w hw0).pairCodec
  fun g x y hD hS => authPTagDomQ_to_nativeAns g x y hD hS

private theorem hPre_gq (P : Auth2StagePack S b hs Rd0 wire rc ksPre ksPost chOK)
    (rem : Fin 2 → ℕ) (s : Rd0.σ.denote) (t : AuthQuery S) (kk : Fin 2)
    (hk : wire.game.kind t = kk.val) (hrem : 0 < rem kk) (hq : (wire.game.encQ t).length ≤ n)
    (hR : P.Reach₁ rem s) :
    let hw0 := hw0OfSide hs; let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    GuardedQueriesWithin (kiPrJ w hw0)
      (fun g x y => AuPrimShortY g x y ∧ pqPrimReSampAns w hw0 g x y)
      AuthPTagDomQ (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk)
      (wireEval Rd'.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  fin_cases kk
  · exact guardedQueriesWithin_of_compQFit_le _ _ _ _ P.qPre0 (P.dslPre rem s t 0 hk hrem hq hR).2.1
  · exact P.qPre1 s t (by rwa [← P.hGame])

private theorem hPost_gq (P : Auth2StagePack S b hs Rd0 wire rc ksPre ksPost chOK)
    (rem : Fin 2 → ℕ) (s : Rd0.σ.denote) (t : AuthQuery S) (kk : Fin 2)
    (hk : wire.game.kind t = kk.val) (hrem : 0 < rem kk) (hq : (wire.game.encQ t).length ≤ n)
    (hR : P.Reach₂ rem s) :
    let hw0 := hw0OfSide hs; let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    GuardedQueriesWithin (kiPrJ w hw0)
      (fun g x y => AuPrimShortY g x y ∧ pqPrimReSampAns w hw0 g x y)
      AuthPTagDomQ (fun _ => 1) (pqCanonQKind S b (b.q_ro + b.q_roRoot) kk)
      (wireEval Rd'.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  fin_cases kk
  · exact guardedQueriesWithin_of_compQFit_le _ _ _ _ P.qPost0 (P.dslPost rem s t 0 hk hrem hq hR).2.1
  · exact P.qPost1 s t (by rwa [← P.hGame])

set_option linter.style.haveILetI false in
/-- **Generic `KernelSim2Q` closer** at `AuthDomShort (2 ^ 17)^3` for any `Auth2StagePack`. -/
theorem Auth2StagePack.kernelSim2Q (P : Auth2StagePack S b hs Rd0 wire rc ksPre ksPost chOK)
    {YOK : rIn2.denote → Prop} (hY : ∀ y, YOK y → (wire.cIn₂.encode y).length ≤ authNIO n)
    {x₁ : rIn.denote} (hx₁ : (wire.cIn₁.encode x₁).length ≤ authNIO n)
    {oa : OracleComp (unifSpec + authSpec S) Bool}
    (hFit : AllGameQueries (fun t => (wire.game.encQ t).length ≤ n) oa)
    (hKinds : ∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB wire.game kk) (authKindCounts b kk)) :
    let hw0 := hw0OfSide hs
    let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    KernelSim2Q (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0)
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap))
      (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) Rd0 YOK wire
      (arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd' rc ksPre ksPost)
      w b.q_total oa x₁ := by
  let hw0 := hw0OfSide hs; let J := kiPrJ w hw0
  let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0; let Ans := pqPrimReSampAns w hw0
  let QDom := AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  have hlt : ∀ t : AuthQuery S, wire.game.kind t < 2 := fun t => by
    rw [P.hGame]; exact authGame_kind_lt_two S t
  have hToDom := fun {Γ t} (cm : Comp pqAtomicOps J Γ t) (ρ : Env Γ)
      (hq : compQFit (I := J) Ans QDom cm ρ) => wireEval_queriesWithin_zero Ans QDom cm ρ hq
  have hQW1 : GuardedQueriesWithin J Ans QDom (fun _ => 0) 0
      (wireEval1 Rd' (fun _ => oa) x₁ b.q_total wire.cAOut.defaultVal) :=
    (wireEval1_rem_queriesWithin wire.game hlt Ans QDom Rd' P.Reach₁ P.ReachP b.q_total n
      (authKindCounts b) x₁
      ⟨hToDom _ _ (P.dslInit x₁ hx₁).1, (P.dslInit x₁ hx₁).2.2⟩
      (fun rem s t kk hk hr hq hR =>
        ⟨hToDom _ _ (P.dslPre rem s t kk hk hr hq hR).1, (P.dslPre rem s t kk hk hr hq hR).2.2⟩)
      (fun rem s c₀ hR => hToDom _ _ (P.dslCD rem s c₀ hR).1)
      wire.cAOut.defaultVal oa hFit hKinds).1
  exact kernelSim2Q_withKindFuels2_coupKR
    (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0)
    (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)) QDom Rd0 Rd' rfl YOK wire
    (authKindCounts b) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) rc ksPre ksPost hlt
    P.Inv₁ (fun _ => P.Reach₁) P.InvD (fun _ s => ∃ rem, P.Reach₂ rem s)
    P.InvP (fun rem _ => P.ReachP rem) P.Inv₂ (fun y _ rem s => P.Reach₂ rem s ∧ YOK y) oa x₁
    (P.ramInit x₁ hx₁).1 (P.dslInit x₁ hx₁).2.2
    (fun k rem snap s t kk hk hr hq hI hR => (P.ramPre k rem snap s t kk hk hr hq hI hR).1)
    (fun _ rem s t kk hk hr hq hR => (P.dslPre rem s t kk hk hr hq hR).2.2)
    (fun k rem snap s c₀ hI hR => (P.ramCD k rem snap s c₀ hI hR).1)
    (fun _ rem s _ hR _ _ => ⟨rem, P.reach1_to_reach2 rem s hR⟩)
    (fun c₀ snap s hI ⟨rem, hR⟩ y hy => (P.ramDone c₀ snap s rem hI hR y (hY y hy)).1)
    (fun rem t snap pv s hI hR y hy => (P.ramRes rem t snap pv s hI hR y (hY y hy)).1)
    (fun rem _ pv s hR y hy v hv => ⟨(P.dslRes rem pv s hR y (hY y hy)).2.2 v hv, hy⟩)
    (fun y k rem snap s t kk hk hr hq hI hR =>
      (P.ramPost y k rem snap s t kk hk hr hq hI hR.1 (hY y hR.2)).1)
    (fun y _ rem s t kk hk hr hq hR v hv => ⟨(P.dslPost rem s t kk hk hr hq hR.1).2.2 v hv, hR.2⟩)
    (fun y k rem snap s hI hR c₀ => (P.ramPostFin y k rem snap s hI hR.1 (hY y hR.2) c₀).1)
    hFit hKinds hQW1
    (fun mid m hm y hy => by
      refine wireEval2_rem_queriesWithin wire.game hlt Ans QDom Rd' P.Reach₂ P.ReachP b.q_total n
        y wire.cAOut.defaultVal
        (fun rem pv s hR => ⟨hToDom _ _ (P.dslRes rem pv s hR y (hY y hy)).1,
          (P.dslRes rem pv s hR y (hY y hy)).2.2⟩)
        (fun rem s t kk hk hr hq hR =>
          ⟨hToDom _ _ (P.dslPost rem s t kk hk hr hq hR).1, (P.dslPost rem s t kk hk hr hq hR).2.2⟩)
        (fun rem s c₀ hR => hToDom _ _ (P.dslFin rem s c₀ hR y (hY y hy)).1) m ?_
      rcases mid with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rcases m with ⟨_, _⟩ | ⟨_, _, _, _, _⟩
      · exact hm.2.2
      · cases hm
      · cases hm
      · obtain ⟨rfl, hk, _, _, ⟨_, hRP⟩, hFK, hRK⟩ := hm
        obtain rfl := eq_of_heq hk; exact ⟨_, hRP, hFK, hRK⟩)

set_option linter.style.haveILetI false in
/-- **Generic `Arm2QueryCap` closer** at `primQueryBudget S b` for any `Auth2StagePack`. -/
theorem Auth2StagePack.queryCap (P : Auth2StagePack S b hs Rd0 wire rc ksPre ksPost chOK)
    (advOK : OracleComp (unifSpec + authSpec S) Bool → Prop := fun _ => True) :
    let hw0 := hw0OfSide hs
    let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    Arm2QueryCap b w n (authNIO n) (authKindCounts b) (primQueryBudget S b) wire
      (arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd' rc ksPre ksPost) advOK := by
  let hw0 := hw0OfSide hs; let J := kiPrJ w hw0
  let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0; let Ans := pqPrimReSampAns w hw0
  letI := (kiPrWS w hw0).domCodec; letI := (kiPrWS w hw0).pairCodec
  let e := (kiPrWS w hw0).wireIso
  let ShortY : AnsPred J := fun g x y => ShortAnsAt (wireSpec J) (pqPrimAnsBudget ∘ e.toQ) ⟨g, x⟩ y
  let AnsS : AnsPred J := fun g x y => ShortY g x y ∧ Ans g x y
  let impl := restrictAnsAt (spec := primSpec) pqPrimAnsBudget ∘ₛ e.impl
  have hlt : ∀ t : AuthQuery S, wire.game.kind t < 2 := fun t => by
    rw [P.hGame]; exact authGame_kind_lt_two S t
  have hImplShort : ∀ g x y, y ∈ support (impl (.inr ⟨g, x⟩)) → ShortY g x y := by
    intro g x y hy
    change y ∈ support (simulateQ (restrictAnsAt (spec := primSpec) pqPrimAnsBudget)
      (e.impl (.inr ⟨g, x⟩))) at hy
    have hE : e.impl (.inr ⟨g, x⟩) =
        e.ansBack ⟨g, x⟩ <$> (liftM ((unifSpec + primSpec).query (.inr (e.toQ ⟨g, x⟩))) :
          OracleComp (unifSpec + primSpec) (primSpec.Range (e.toQ ⟨g, x⟩))) := rfl
    rw [hE, simulateQ_map, simulateQ_spec_query, support_map] at hy
    obtain ⟨a, ha, rfl⟩ := hy; dsimp only [restrictAnsAt] at ha
    rw [support_map] at ha; obtain ⟨⟨a', ha'⟩, _, rfl⟩ := ha
    exact (shortAnsAt_wireIso_iff e pqPrimAnsBudget ⟨g, x⟩ a').mp ha'
  have hQA := shortAns_to_ans hw0
  have hToGQ := fun {Γ t} (cm : Comp pqAtomicOps J Γ t) (ρ : Env Γ)
      (hq : compQFit (I := J) (pqPrimShortReSampAns w hw0) AuthPTagDomQ cm ρ) =>
    wireEval_queriesWithin_zero AnsS AuthPTagDomQ cm ρ hq
  refine ⟨fun x₁ x₂ hx₁ hx₂ oa hAdv _ => ?_⟩
  obtain ⟨hqOa, hKinds0, hFit0⟩ := hAdv
  have hFit : AllGameQueries (fun t => (wire.game.encQ t).length ≤ n) oa :=
    allGameQueries_mono' (fun t h => by rw [P.hGame]; exact h) oa hFit0
  have hKinds : ∀ kk : Fin 2, IsQueryBoundP oa (isGameKindB wire.game kk) (authKindCounts b kk) :=
    fun kk => isQueryBoundP_mono_pred oa (fun q hq => by
      rcases q with _ | t
      · cases hq
      · simp only [isGameKindB, isGameKind, decide_eq_true_eq] at hq ⊢; exact hq) (hKinds0 kk)
  obtain ⟨RelMid, hC, _, h2⟩ := P.kernelSim2Q
    (YOK := fun y => (wire.cIn₂.encode y).length ≤ authNIO n) (fun _ hy => hy) hx₁ hFit hKinds
  have hSim : KernelSim2 (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0)
      (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)) Rd0
      (fun y => (wire.cIn₂.encode y).length ≤ authNIO n) wire
      (arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd' rc ksPre ksPost)
      w b.q_total oa x₁ := ⟨RelMid, hC, fun mid m hm y hy => (h2 mid m hm y hy).2⟩
  have hEv1 := wireEval1_rem_queriesWithin wire.game hlt AnsS AuthPTagDomQ Rd' P.Reach₁ P.ReachP
    b.q_total n (authKindCounts b) x₁
    ⟨hToGQ _ _ (P.dslInit x₁ hx₁).2.1,
     fun p hp => (P.dslInit x₁ hx₁).2.2 p (gsupp_mono_ans (fun _ _ _ h => h.2) _ hp)⟩
    (fun rem s t kk hk hr hq hR =>
      ⟨hToGQ _ _ (P.dslPre rem s t kk hk hr hq hR).2.1,
       fun v hv => (P.dslPre rem s t kk hk hr hq hR).2.2 v
         (gsupp_mono_ans (fun _ _ _ h => h.2) _ hv)⟩)
    (fun rem s c₀ hR => hToGQ _ _ (P.dslCD rem s c₀ hR).2)
    wire.cAOut.defaultVal oa hFit hKinds
  have hOK₁ : ImplAnsOK J impl Ans (wireEval1 Rd' (fun _ => oa) x₁ b.q_total wire.cAOut.defaultVal) :=
    implAnsOK_of_shortQ J impl ShortY Ans AuthPTagDomQ hImplShort hQA _
      (guardedQueriesWithin_of_shortAnd (I₁ := J) ShortY Ans AuthPTagDomQ hQA _ hEv1.1)
  have hOK₂ : ∀ cm ∈ support (simulateQ impl
      (wireEval1 Rd' (fun _ => oa) x₁ b.q_total wire.cAOut.defaultVal)),
      ImplAnsOK J impl Ans (wireEval2 Rd' cm.2 x₂ b.q_total wire.cAOut.defaultVal) := by
    intro cm hcm
    have hcmG := support_simulateQ_subset_gsupp_and J impl ShortY Ans AuthPTagDomQ
      hImplShort hQA _ hEv1.1 hcm
    have hEv2 := wireEval2_rem_queriesWithin wire.game hlt AnsS AuthPTagDomQ Rd' P.Reach₂ P.ReachP
      b.q_total n x₂ wire.cAOut.defaultVal
      (fun rem pv s hR => ⟨hToGQ _ _ (P.dslRes rem pv s hR x₂ hx₂).2.1,
        fun v hv => (P.dslRes rem pv s hR x₂ hx₂).2.2 v
          (gsupp_mono_ans (fun _ _ _ h => h.2) _ hv)⟩)
      (fun rem s t kk hk hr hq hR =>
        ⟨hToGQ _ _ (P.dslPost rem s t kk hk hr hq hR).2.1,
         fun v hv => (P.dslPost rem s t kk hk hr hq hR).2.2 v
           (gsupp_mono_ans (fun _ _ _ h => h.2) _ hv)⟩)
      (fun rem s c₀ hR => hToGQ _ _ (P.dslFin rem s c₀ hR x₂ hx₂).2) cm.2 (by
        have hM := hEv1.2 cm hcmG
        cases hcm2 : cm.2 with
        | done _ s' => rw [hcm2] at hM; obtain ⟨rem', hR'⟩ := hM; exact ⟨rem', P.reach1_to_reach2 rem' s' hR'⟩
        | paused _ _ _ _ _ => rw [hcm2] at hM; exact hM)
    exact implAnsOK_of_shortQ J impl ShortY Ans AuthPTagDomQ hImplShort hQA _
      (guardedQueriesWithin_of_shortAnd (I₁ := J) ShortY Ans AuthPTagDomQ hQA _ hEv2)
  exact res2_prim_queryCaps_along (YOK := fun y => (wire.cIn₂.encode y).length ≤ authNIO n)
    (pqAuthPrimWireSecW tightWidths) (pqBaseSampFn w hw0)
    (nativeAnsAG pqAuthPrimAnsBridge (auAuthPrimCapG authAnsCap)) Rd0 wire
    (arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd' rc ksPre ksPost)
    w b.q_total (primQueryBudget S b) P.totalQ oa hqOa x₁ x₂ hx₂ hSim hOK₁ hOK₂

set_option linter.style.haveILetI false in
/-- **Generic `Arm2ChainHonest` closer** from `Auth2StagePack` + `Auth2StageHonestPack`. -/
theorem Auth2StagePack.chainHonest (P : Auth2StagePack S b hs Rd0 wire rc ksPre ksPost chOK)
    {honestIn₁ : rIn.denote → Prop} {honestIn₂ : ch.denote → rIn2.denote → Prop}
    (H : Auth2StageHonestPack S b hs Rd0 wire chOK honestIn₁ honestIn₂) :
    let hw0 := hw0OfSide hs
    let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0
    Arm2ChainHonest S b w n (authNIO n) (b.q_ro + b.q_roRoot) (authKindCounts b)
      honestIn₁ honestIn₂ wire
      (arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd' rc ksPre ksPost) chOK := by
  let hw0 := hw0OfSide hs; let J := kiPrJ w hw0
  let Rd' := reSampR2 (pqBaseSampFn w hw0) Rd0; let Ans := pqPrimReSampAns w hw0
  let q_off := b.q_ro + b.q_roRoot; let Sp := canonSpace S b q_off (authNIO n)
  letI : BitCodec (wireSpec J).Domain := (kiPrWS w hw0).domCodec
  letI : BitCodec (Σ g : J.Tag, (J.dom g).denote) := (kiPrWS w hw0).domCodec
  letI : BitCodec (Σ q : (wireSpec J).Domain, (wireSpec J).Range q) := (kiPrWS w hw0).pairCodec
  letI : BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q) :=
    (kiPrWS w hw0).pairCodec
  let e := (kiPrWS w hw0).wireIso
  let AnsS : AnsPred J := fun g x y =>
    ShortAnsAt (wireSpec J) (pqPrimAnsBudget ∘ e.toQ) ⟨g, x⟩ y ∧ Ans g x y
  have hToGQ := fun {Γ t Q_cap} (cm : Comp pqAtomicOps J Γ t) (ρ : Env Γ)
      (hle : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q_cap)
      (hq : compQFit (I := J) (pqPrimShortReSampAns w hw0) AuthPTagDomQ cm ρ) =>
    guardedQueriesWithin_of_compQFit_le AnsS AuthPTagDomQ cm ρ hle hq
  have hHonSub := fun {α : Type} (oa : OracleComp (unifSpec + wireSpec J) α) =>
    supportWhere_sub_gsupp (I₁ := J) HonestPrimAnsR oa
  have mkPhase := fun {Γ τ α} prog fuel snap inB (cm : Comp pqAtomicOps J Γ τ) (ρ : Env Γ)
      (f : τ.denote → α) Rel OutOk Post Q_cap =>
    ramPhaseHaltsAt_of_phaseOKG_short_wireIso_out e w RAMMacros.none sEnc Ans AuthPTagDomQ
      prog fuel Q_cap Sp pqPrimAnsBudget snap inB cm ρ f Rel OutOk Post
  have mkHon := fun {Γ τ α} prog fuel snap inB (cm : Comp pqAtomicOps J Γ τ) (ρ : Env Γ)
      (f : τ.denote → α) Rel Post Q_cap =>
    evalRAMPhase_honest_of_phaseOKG_short_wireIso e w RAMMacros.none sEnc Ans AuthPTagDomQ
      prog fuel Q_cap pqPrimAnsBudget PrimAnsHonest snap inB cm ρ f Rel Post
  have hPhase : Arm2PhaseLeaves S b w n (authNIO n) q_off (authKindCounts b)
      (pqCanonQFix S b q_off) (pqCanonQFix S b q_off) (pqCanonQFix S b q_off)
      (pqCanonQFix S b q_off) (pqCanonQKind S b q_off) (pqCanonQKind S b q_off)
      wire (arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd' rc ksPre ksPost)
      chOK :=
    { Good₁ := fun k rem snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧ ∃ s, P.Inv₁ k rem snap s ∧ P.Reach₁ rem s
      Done := fun c₀ snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧ ∃ rem s, P.InvD c₀ snap s ∧ P.Reach₂ rem s
      Paused := fun rem t snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧ ∃ pv s, P.InvP rem t snap pv s ∧ P.ReachP rem pv s
      Good₂ := fun x₂ k rem snap =>
        (∀ a ∈ snap.touched, a < Sp) ∧ (wire.cIn₂.encode x₂).length ≤ authNIO n ∧
          ∃ s, P.Inv₂ x₂ k rem snap s ∧ P.Reach₂ rem s
      init := fun x₁ hx₁ =>
        mkPhase _ _ _ _ Rd'.init (.cons x₁ .nil) id _ (fun _ => True) _ (pqCanonQFix S b q_off)
          (P.ramInit x₁ hx₁).1 (shortAns_to_ans hw0) (hToGQ _ _ P.qInit (P.dslInit x₁ hx₁).2.1)
          (fun ho => ⟨(P.ramInit x₁ hx₁).2 ho, trivial⟩)
          (fun out _ v ht _ _ hvg hrel =>
            ⟨ht, P.hAIn out, ht, v.2, hrel.2, (P.dslInit x₁ hx₁).2.2 v hvg⟩)
      chDone := fun k rem snap ⟨hT, s, hI, hR⟩ c₀ _ =>
        mkPhase _ _ _ _ Rd'.chDone (.cons s (.cons c₀ .nil)) id _
          (fun out => ∃ chV tail, wire.cCh.decode out = some (chV, tail) ∧ chOK chV) _
          (pqCanonQFix S b q_off) (P.ramCD k rem snap s c₀ hI hR).1 (shortAns_to_ans hw0)
          (hToGQ _ _ P.qCD (P.dslCD rem s c₀ hR).2)
          (fun ho => (P.ramCD k rem snap s c₀ hI hR).2 hT ho)
          (fun _ _ _ ht hx _ _ hrel => ⟨ht, hx, ht, rem, s, hrel.2, P.reach1_to_reach2 rem s hR⟩)
      done := fun c₀ snap ⟨hT, rem, s, hI, hR⟩ x₂ hx₂ =>
        mkPhase _ _ _ _ Rd'.finish (.cons s (.cons c₀ (.cons x₂ .nil))) id _
          (fun out => ∃ o' tail, wire.cOut.decode out = some (o', tail)) _ (pqCanonQFix S b q_off)
          (P.ramDone c₀ snap s rem hI hR x₂ hx₂).1 (shortAns_to_ans hw0)
          (hToGQ _ _ P.qFin (P.dslFin rem s c₀ hR x₂ hx₂).2)
          (fun ho => (P.ramDone c₀ snap s rem hI hR x₂ hx₂).2 hT ho)
          (fun _ _ _ ht hx _ _ _ => ⟨ht, hx⟩)
      pre := fun k rem snap ⟨hT, s, hI, hR⟩ t kk hk hrem hq =>
        mkPhase _ _ _ _ Rd'.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
          (fun out => match out with
            | true :: chBits => ∃ chV tail, wire.cCh.decode chBits = some (chV, tail) ∧ chOK chV
            | false :: respBits => respBits = BitCodec.encode (wire.game.decR t respBits)
            | [] => False) _ (pqCanonQKind S b q_off kk)
          (P.ramPre k rem snap s t kk hk hrem hq hI hR).1 (shortAns_to_ans hw0)
          (hPre_gq P rem s t kk hk hrem hq hR)
          (fun ho => (P.ramPre k rem snap s t kk hk hrem hq hI hR).2 hT ho)
          (fun out _ v ht hx _ hvg hrel => by
            have hreach := (P.dslPre rem s t kk hk hrem hq hR).2.2 v hvg
            refine ⟨ht, ?_⟩
            rcases v with ⟨_, s'⟩ | ⟨_, pv, s'⟩
            · obtain ⟨resp, hout, -, hinv⟩ := hrel
              have hout' : out = false :: resp := hout; subst hout'
              exact ⟨hx, ht, s', hinv, hreach⟩
            · obtain ⟨chBits, hout, -, hinv⟩ := hrel
              have hout' : out = true :: chBits := hout; subst hout'
              exact ⟨hx, ht, pv, s', hinv, hreach⟩)
      res := fun rem t snap ⟨hT, pv, s, hI, hR⟩ x₂ hx₂ =>
        mkPhase _ _ _ _ Rd'.resume (.cons s (.cons pv (.cons x₂ .nil)))
          (fun p => ((authCodec S).rdec t p.1, p.2)) _
          (fun out => out = BitCodec.encode (wire.game.decR t out)) _ (pqCanonQFix S b q_off)
          (P.ramRes rem t snap pv s hI hR x₂ hx₂).1 (shortAns_to_ans hw0)
          (hToGQ _ _ P.qRes (P.dslRes rem pv s hR x₂ hx₂).2.1)
          (fun ho => (P.ramRes rem t snap pv s hI hR x₂ hx₂).2 hT ho)
          (fun _ _ v ht hx _ hvg hrel =>
            ⟨ht, hx, ht, hx₂, v.2, hrel.2, (P.dslRes rem pv s hR x₂ hx₂).2.2 v hvg⟩)
      postFin := fun x₂ k rem snap ⟨hT, hx₂, s, hI, hR⟩ c₀ _ =>
        mkPhase _ _ _ _ Rd'.finish (.cons s (.cons c₀ (.cons x₂ .nil))) id _
          (fun out => ∃ o' tail, wire.cOut.decode out = some (o', tail)) _ (pqCanonQFix S b q_off)
          (P.ramPostFin x₂ k rem snap s hI hR hx₂ c₀).1 (shortAns_to_ans hw0)
          (hToGQ _ _ P.qFin (P.dslFin rem s c₀ hR x₂ hx₂).2)
          (fun ho => (P.ramPostFin x₂ k rem snap s hI hR hx₂ c₀).2 hT ho)
          (fun _ _ _ ht hx _ _ _ => ⟨ht, hx⟩)
      postStep := fun x₂ k rem snap ⟨hT, hx₂, s, hI, hR⟩ t kk hk hrem hq =>
        mkPhase _ _ _ _ Rd'.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))
          (fun p => ((authCodec S).rdec t p.1, p.2)) _
          (fun out => out = BitCodec.encode (wire.game.decR t out)) _ (pqCanonQKind S b q_off kk)
          (P.ramPost x₂ k rem snap s t kk hk hrem hq hI hR hx₂).1 (shortAns_to_ans hw0)
          (hPost_gq P rem s t kk hk hrem hq hR)
          (fun ho => (P.ramPost x₂ k rem snap s t kk hk hrem hq hI hR hx₂).2 hT ho)
          (fun _ _ v ht hx _ hvg hrel =>
            ⟨ht, hx, ht, hx₂, v.2, hrel.2, (P.dslPost rem s t kk hk hrem hq hR).2.2 v hvg⟩) }
  let H₁ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Prop := fun k rem snap =>
    (∀ a ∈ snap.touched, a < Sp) ∧ ∃ s, P.Inv₁ k rem snap s ∧ P.Reach₁ rem s ∧ H.HSt rem s
  let HP : (Fin 2 → ℕ) → ch.denote → AuthQuery S → RAMSnapshot numRegs → Prop :=
    fun rem chV t snap =>
      (∀ a ∈ snap.touched, a < Sp) ∧ chOK chV ∧ (wire.game.encQ t).length ≤ n ∧
        ∃ pv s, P.InvP rem t snap pv s ∧ P.ReachP rem pv s ∧ H.HPause rem chV t pv s
  let H₂ : ℕ → (Fin 2 → ℕ) → RAMSnapshot numRegs → Prop := fun k rem snap =>
    (∀ a ∈ snap.touched, a < Sp) ∧
      ∃ x₂, (wire.cIn₂.encode x₂).length ≤ authNIO n ∧
        ∃ s, P.Inv₂ x₂ k rem snap s ∧ P.Reach₂ rem s ∧ H.HSt₂ rem s
  have hHon : Arm2HonestLeaves b w n (authKindCounts b) honestIn₁ honestIn₂ wire
      (arm2T 35 w (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) Rd' rc ksPre ksPost) chOK :=
    { H₁ := H₁
      HP := HP
      H₂ := H₂
      init := fun x₁ hx₁ =>
        mkHon _ _ _ _ Rd'.init (.cons x₁ .nil) id _ (fun _ s' => H₁ b.q_total (authKindCounts b) s')
          (pqCanonQFix S b q_off) (P.ramInit x₁ (H.hIn₁_fit x₁ hx₁)).1 primAnsHonest_shortAnsAt
          (shortAns_to_ans hw0) (hToGQ _ _ P.qInit (P.dslInit x₁ (H.hIn₁_fit x₁ hx₁)).2.1)
          (fun _ _ v ho hvW hvg hrel =>
            ⟨(P.ramInit x₁ (H.hIn₁_fit x₁ hx₁)).2 ho, v.2, hrel.2,
              (P.dslInit x₁ (H.hIn₁_fit x₁ hx₁)).2.2 v hvg, H.hInit x₁ hx₁ v (hHonSub _ hvW)⟩)
      chDone := fun k rem snap ⟨hT, s, hI, hR, _⟩ c₀ _ =>
        mkHon _ _ _ _ Rd'.chDone (.cons s (.cons c₀ .nil)) id _
          (fun out _ => chOK (wire.cCh.decodeOut out)) (pqCanonQFix S b q_off)
          (P.ramCD k rem snap s c₀ hI hR).1 primAnsHonest_shortAnsAt (shortAns_to_ans hw0)
          (hToGQ _ _ P.qCD (P.dslCD rem s c₀ hR).2)
          (fun _ _ _ ho _ _ _ => by
            obtain ⟨_, chV, tail, hd, hok⟩ := (P.ramCD k rem snap s c₀ hI hR).2 hT ho
            simpa [WireCodec.decodeOut, hd] using hok)
      pre := fun k rem snap ⟨hT, s, hI, hR, hH⟩ t kk hk hrem hq =>
        mkHon _ _ _ _ Rd'.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) id _
          (fun out s' => match out with
            | true :: chBits => chOK (wire.cCh.decodeOut chBits) ∧
                HP (Function.update rem kk (rem kk - 1)) (wire.cCh.decodeOut chBits) t s'
            | false :: respBits => respBits = BitCodec.encode (wire.game.decR t respBits) ∧
                respBits.length ≤ n ∧ H₁ k (Function.update rem kk (rem kk - 1)) s'
            | [] => False) (pqCanonQKind S b q_off kk)
          (P.ramPre k rem snap s t kk hk hrem hq hI hR).1 primAnsHonest_shortAnsAt
          (shortAns_to_ans hw0) (hPre_gq P rem s t kk hk hrem hq hR)
          (fun out _ v ho hvW hvg hrel => by
            obtain ⟨ht, hx⟩ := (P.ramPre k rem snap s t kk hk hrem hq hI hR).2 hT ho
            have hreach := (P.dslPre rem s t kk hk hrem hq hR).2.2 v hvg
            have hhon := H.hPre rem s t kk (by rwa [← P.hGame]) hrem hH (by rwa [← P.hGame]) v
              (hHonSub _ hvW)
            rcases v with ⟨r, s'⟩ | ⟨chV, pv, s'⟩
            · obtain ⟨resp, hout, hdec, hinv⟩ := hrel
              have hout' : out = false :: resp := hout; subst hout'
              have hlen : resp.length ≤ n := by
                rw [hx, hdec]
                exact encode_rdec_le_of_respFitR hs.2.1 t (by rwa [← P.hGame]) r hhon.1
              exact ⟨hx, hlen, ht, s', hinv, hreach, hhon.2⟩
            · obtain ⟨chBits, hout, hdec, hinv⟩ := hrel
              have hout' : out = true :: chBits := hout; subst hout'
              have hch' : chOK (wire.cCh.decodeOut chBits) := by rw [hdec]; exact hhon.1
              exact ⟨hch', ht, hch', hq, pv, s', hinv, hreach, by rw [hdec]; exact hhon.2⟩)
      res := fun rem chV t snap ⟨hT, hch, hq, pv, s, hI, hR, hH⟩ x₂ hx₂ =>
        mkHon _ _ _ _ Rd'.resume (.cons s (.cons pv (.cons x₂ .nil)))
          (fun p => ((authCodec S).rdec t p.1, p.2)) _
          (fun out s' => out = BitCodec.encode (wire.game.decR t out) ∧ out.length ≤ n ∧
            H₂ b.q_total rem s') (pqCanonQFix S b q_off)
          (P.ramRes rem t snap pv s hI hR x₂ (H.hIn₂_fit chV x₂ hch hx₂)).1
          primAnsHonest_shortAnsAt (shortAns_to_ans hw0)
          (hToGQ _ _ P.qRes (P.dslRes rem pv s hR x₂ (H.hIn₂_fit chV x₂ hch hx₂)).2.1)
          (fun out _ v ho hvW hvg hrel => by
            obtain ⟨ht, hx⟩ := (P.ramRes rem t snap pv s hI hR x₂ (H.hIn₂_fit chV x₂ hch hx₂)).2 hT ho
            have hhon := H.hRes rem chV t pv s hch hH x₂ hx₂ v (hHonSub _ hvW)
            have hlen : out.length ≤ n := by
              rw [hx, hrel.1]
              exact encode_rdec_le_of_respFitR hs.2.1 t (by rwa [← P.hGame]) v.1 hhon.1
            exact ⟨hx, hlen, ht, x₂, H.hIn₂_fit chV x₂ hch hx₂, v.2, hrel.2,
              (P.dslRes rem pv s hR x₂ (H.hIn₂_fit chV x₂ hch hx₂)).2.2 v hvg, hhon.2⟩)
      postStep := fun k rem snap ⟨hT, x₂, hx₂, s, hI, hR, hH⟩ t kk hk hrem hq =>
        mkHon _ _ _ _ Rd'.handlePost (.cons s (.cons ((authCodec S).qenc t) .nil))
          (fun p => ((authCodec S).rdec t p.1, p.2)) _
          (fun out s' => out = BitCodec.encode (wire.game.decR t out) ∧ out.length ≤ n ∧
            H₂ k (Function.update rem kk (rem kk - 1)) s') (pqCanonQKind S b q_off kk)
          (P.ramPost x₂ k rem snap s t kk hk hrem hq hI hR hx₂).1 primAnsHonest_shortAnsAt
          (shortAns_to_ans hw0) (hPost_gq P rem s t kk hk hrem hq hR)
          (fun out _ v ho hvW hvg hrel => by
            obtain ⟨ht, hx⟩ := (P.ramPost x₂ k rem snap s t kk hk hrem hq hI hR hx₂).2 hT ho
            have hhon := H.hPost rem s t kk (by rwa [← P.hGame]) hrem hH (by rwa [← P.hGame]) v
              (hHonSub _ hvW)
            have hlen : out.length ≤ n := by
              rw [hx, hrel.1]
              exact encode_rdec_le_of_respFitR hs.2.1 t (by rwa [← P.hGame]) v.1 hhon.1
            exact ⟨hx, hlen, ht, x₂, hx₂, v.2, hrel.2,
              (P.dslPost rem s t kk hk hrem hq hR).2.2 v hvg, hhon.2⟩) }
  exact arm2ChainHonest_of_leaves hPhase hHon

end Closers

/-! ## §4. Shared 2-Stage Proof Utilities, Cert Lifters, & RAM Phase Builders -/

section Shared2StageHelpers

open _root_.MainSecurity (Fits RAMProgram packBits wordsFor)
open _root_.ReductionDsl (Expr PB Var bits)
open _root_.SignalPqxdh (Bytes)
open _root_.SignalPqxdh.Security (authQueryKind)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels
  authQueryAtomicTy authRecvQAtomicTy authRespAtomicTy authSendQAtomicTy dispatchAuthQ
  roBothAvlTy roListAtomicTy roRootListAtomicTy syncRoBothC)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthM5KBase (authM5AtomicTy
  syncM5ShadowRespC)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (pullEnv pullEnv_get
  wireEval_renameM)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq compileComp)
open Computational.Proofs.WordRAM.Compile.CompileCodec2 (desSerOKG_of_V)
open Computational.Proofs.WordRAM.Compile.CompileRed (compilePhase phaseProg)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (InOK LayoutOK regLen)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.Touched.Native (NSerIT)
open Computational.Proofs.WordRAM.Compile.Touched.NativePhase (authRSer_t)
open Computational.Proofs.WordRAM.Compile.Touched.RunOrHalt (GenOKCFHT)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (DispatchesToS costAtS costAtS_eq_of_dispatchesToS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (pqAuthPrim_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (canonAuthPrimC mapQueryComp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (compQFit_true
  phaseOKG_q_where_halts_queries)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeArms (CompOkAt SyncInTy
  authPTagInRangeB b32 canonDomCast checkHon1 checkHon2 checkShort checkWp1 checkWp2 checkWpM
  compLitsLeBI compNatLitsOk_of_leBI compOkAt_bind compOkAt_canonAuthPrimC_dom
  compOkAt_compRename_eq compOkAt_mono compOkAt_of_checkHon1 compOkAt_of_checkHon2
  compOkAt_of_checkShort compOkAt_of_checkWp1 compOkAt_of_checkWp2 compOkAt_of_checkWpM
  compOkAt_reSamp_transport compOkAt_ret compQFit_canonAuthPrimC_reSamp_short
  compQFit_compRename_eq compQFit_of_noQueriesB compQPred fuelTagRaw fuelTagRaw_le n0N nNext o1
  renHead roBothAvlShpW snap_touched_lt_max syncBodyC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp (CompNatLitsOk compLoopCaps
  evalCompR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag REnv RShp pqBaseAbs)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (CapsOk RegimeCtx TagsSmall
  regimeCtx_of_unboundedAuthSide_step)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimePrim (AuthAtomicSmpOk AuthPTagDomSmall
  bMaxM pqPrimHooksDom pqPrimHooksDom_sound_plus pqPrimHooksHonest pqPrimHooksHonest_sound
  pqPrimHooksShort pqPrimHooksShort_sound pqPrimHonestSiteD pqPrimRawAns pqPrimRawSiteDPlus
  pqPrimShortRawAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase (phaseOKG_rel_mono preRel_mono)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (authNIO_ge_n)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (natPost_phaseOKG_and_touched_at
  natPre_phaseOKG_and_touched_at natRes_phaseOKG_and_touched_at phaseOKG_of_genOKCF pqCanonFB
  pqCanonHB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPTagCapG)
open Computational.Proofs.WordRAM.Native.Des (LayW)
open Computational.Proofs.WordRAM.Native.DesSlope (NoListLay ndesSlopeTD)
open Computational.Proofs.WordRAM.Native.Layout (Lay LayOK layEnc)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_authQ natHandlePC natPrePC natResPC)
open Computational.Proofs.WordRAM.Native.PqPhaseCodecAt (NatInvAt NatWidthAt natDesSerOK_preV_at)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsAuth authGame_decR_encode
  authQLay authQLay_noList authQ_layEnc authQ_layOK authQ_valFitsW_of_fits authRSer authRSer_bits)
open Computational.Proofs.WordRAM.Native.SerI (NSerI)

theorem imp_comp {P Q R : Prop} (g : Q → R) (f : P → Q) : P → R := fun h => g (f h)

theorem and_imp_intro {P Q R : Prop} (h1 : P → Q) (h2 : P → R) : P → Q ∧ R :=
  fun hp => ⟨h1 hp, h2 hp⟩

theorem gsupp_pure_imp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {α : Type} {x : α} {P : α → Prop} (h : P x) :
    ∀ v ∈ gsupp I A (pure x), P v :=
  fun _ hv => by cases mem_gsupp_pure hv; exact h

theorem imp_gsupp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {α : Type} {m : OracleComp (unifSpec + wireSpec I) α}
    {P Q : α → Prop} (h : ∀ x ∈ gsupp I A m, P x) (hpq : ∀ x, P x → Q x) :
    ∀ x ∈ gsupp I A m, Q x :=
  fun x hx => hpq x (h x hx)

theorem gsupp_and {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {α : Type} {m : OracleComp (unifSpec + wireSpec I) α}
    {P Q : α → Prop} (h1 : ∀ x ∈ gsupp I A m, P x) (h2 : ∀ x ∈ gsupp I A m, Q x) :
    ∀ x ∈ gsupp I A m, P x ∧ Q x :=
  fun x hx => ⟨h1 x hx, h2 x hx⟩

theorem fin2_eq_one_of_ne_zero {kk : Fin 2} (h : kk ≠ 0) : kk = 1 := by
  fin_cases kk
  · exact (h rfl).elim
  · rfl

theorem authGame_kind_eq {S : Setup} (t : AuthQuery S) :
    (authGame S).kind t = authQueryKind t := rfl

@[expose] def kStep (b : QueryBudget) (rem : Fin 2 → ℕ) : ℕ :=
  (authKindCounts b 0 - rem 0) + (authKindCounts b 1 - rem 1)

theorem kStep_le_two_q (b : QueryBudget) (rem : Fin 2 → ℕ) :
    kStep b rem ≤ 2 * b.q_total := by
  have h0 : authKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
  have h1 : authKindCounts b 1 ≤ b.q_total := Nat.min_le_right _ _
  unfold kStep; bound_solve

theorem kStep_upd (b : QueryBudget) (rem : Fin 2 → ℕ) (kk : Fin 2)
    (hrem : 0 < rem kk) (hr0 : rem 0 ≤ authKindCounts b 0) (hr1 : rem 1 ≤ authKindCounts b 1) :
    Function.update rem kk (rem kk - 1) 0 ≤ authKindCounts b 0 ∧
    Function.update rem kk (rem kk - 1) 1 ≤ authKindCounts b 1 ∧
    kStep b (Function.update rem kk (rem kk - 1)) = kStep b rem + 1 ∧
    (kk = 0 → 1 ≤ authKindCounts b 0 ∧
      Function.update rem kk (rem kk - 1) 0 < authKindCounts b 0 ∧
      authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0 = authKindCounts b 0 - rem 0 + 1 ∧
      authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1 = authKindCounts b 1 - rem 1) ∧
    (kk = 1 →
      authKindCounts b 0 - Function.update rem kk (rem kk - 1) 0 = authKindCounts b 0 - rem 0 ∧
      authKindCounts b 1 - Function.update rem kk (rem kk - 1) 1 = authKindCounts b 1 - rem 1 + 1) := by
  by_cases hkk : kk = 0
  · subst hkk
    have e0 : Function.update rem 0 (rem 0 - 1) 0 = rem 0 - 1 := Function.update_self _ _ _
    have e1 : Function.update rem 0 (rem 0 - 1) 1 = rem 1 := Function.update_of_ne (by decide) _ _
    exact ⟨by rw [e0]; bound_solve, by rw [e1]; exact hr1,
      by dsimp only [kStep]; rw [e0, e1]; bound_solve,
      fun _ => ⟨by bound_solve, by rw [e0]; bound_solve, by rw [e0]; bound_solve, by rw [e1]⟩,
      fun h => nomatch h⟩
  · obtain rfl := fin2_eq_one_of_ne_zero hkk
    have e0 : Function.update rem 1 (rem 1 - 1) 0 = rem 0 := Function.update_of_ne (by decide) _ _
    have e1 : Function.update rem 1 (rem 1 - 1) 1 = rem 1 - 1 := Function.update_self _ _ _
    exact ⟨by rw [e0]; exact hr0, by rw [e1]; bound_solve,
      by dsimp only [kStep]; rw [e0, e1]; bound_solve,
      (fun h => absurd h (by decide)), fun _ => ⟨by rw [e0], by rw [e1]; bound_solve⟩⟩

theorem q_total_pos_of_rem {b : QueryBudget} {rem : Fin 2 → ℕ} {kk : Fin 2}
    (hrem : 0 < rem kk) (hr0 : rem 0 ≤ authKindCounts b 0) (hr1 : rem 1 ≤ authKindCounts b 1) :
    1 ≤ b.q_total := by
  have h0 : authKindCounts b 0 ≤ b.q_total := Nat.min_le_right _ _
  have h1 : authKindCounts b 1 ≤ b.q_total := Nat.min_le_right _ _
  by_cases hkk : kk = 0
  · subst hkk; bound_solve
  · obtain rfl := fin2_eq_one_of_ne_zero hkk; bound_solve

@[expose] def authN0 (b : QueryBudget) (k : ℕ) : ℕ :=
  max (2 ^ 32) (b.q_total + 2 ^ 20) + 1560 * k

theorem authN0_ge32 (b : QueryBudget) (k : ℕ) : 2 ^ 32 ≤ authN0 b k := by
  unfold authN0; bound_solve
theorem authN0_succ (b : QueryBudget) (k : ℕ) : authN0 b k + 1560 = authN0 b (k + 1) := by
  unfold authN0; bound_solve
theorem authN0_mono_succ (b : QueryBudget) (k : ℕ) : authN0 b k ≤ authN0 b (k + 1) := by
  unfold authN0; bound_solve

theorem auth_ctx {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {M k : ℕ} (hM : M ≤ 2 ^ 17) (hk : k ≤ 2 * b.q_total + 2) :
    RegimeCtx w M (authN0 b k) (AuthKindFuels.ofBudget S b) :=
  regimeCtx_of_unboundedAuthSide_step hs (hM.trans (by decide)) (hk.trans (by bound_solve))

theorem valFitsW_of_sat_rshp {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) {t : Ty pqAtomicSig} {s : RShp t}
    (hCap : RShp.capsOk t s = true) {v : t.denote}
    (hv : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t s) v) :
    ValFitsW w sEnc t v :=
  Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.valFitsW_of_sat pqBaseAbs w t
    (RShp.toAbsVal M 0 N0 t s) v
    (RShp.toAbsVal_caps hCtx.hw64 hCtx.hM (Nat.zero_le _) hCtx.hGlob t s hCap) hv

theorem auth_q_fit {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {t : AuthQuery S}
    (hq : ((authGame S).encQ t).length ≤ n) :
    ValFitsW w sEnc (authCodec S).Q ((authCodec S).qenc t) :=
  authQ_valFitsW_of_fits hs.2.2.2.1 hs.1.1 t
    (lt_of_le_of_lt (hq.trans hs.2.2.1)
      (lt_of_lt_of_le (by decide : 2 ^ 20 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hs.1.1)))

theorem authDomShort_canon (t : AuthPTag) (x : t.dom.denote)
    (h : AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) t x) :
    AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) (CanonComp.canonAuthPTag tightWidths t)
      (canonDomCast tightWidths t x) := by
  rcases t with t | t
  · cases t <;> trivial
  · cases t with
    | spqrInitSend _ _ | spqrInitRecv _ _ | aeadEnc _ _ _ | aeadDec _ _ _ => exact h
    | _ => trivial

theorem sat_rshp_le {w M N0 : ℕ} {t : Ty pqAtomicSig} {s1 s2 : RShp t} {v : t.denote}
    (hle : RShp.le t s1 s2 = true) (hv : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t s1) v) :
    AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t s2) v :=
  AbsVal.sat_mono pqBaseAbs w t _ _ v (RShp.toAbsVal_le t s1 s2 hle) hv

theorem sat_rshp_mono_noM {w M1 M2 a b : ℕ} {t : Ty pqAtomicSig} {s : RShp t} {v : t.denote}
    (hnoM : RShp.noM t s = true) (h : a ≤ b)
    (hv : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M1 0 a t s) v) :
    AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M2 0 b t s) v := by
  rw [RShp.toAbsVal_noM (M1 := M1) (M2 := M2) t s hnoM] at hv
  exact AbsVal.sat_mono pqBaseAbs w t _ _ v (RShp.toAbsVal_mono_N0 h t s) hv

theorem sat_rshp_step {w M1 M2 a b : ℕ} {t : Ty pqAtomicSig} {sNext s0 : RShp t} {v : t.denote}
    (hSh : RShp.leShift 1560 t sNext s0 = true) (hnoM : RShp.noM t s0 = true) (h : a + 1560 ≤ b)
    (hv : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M1 0 a t sNext) v) :
    AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M2 0 b t s0) v :=
  sat_rshp_mono_noM hnoM h
    (AbsVal.sat_mono pqBaseAbs w t _ _ v (RShp.toAbsVal_leShift (k := 1560) t sNext s0 hSh) hv)

theorem sat_rshp_step_sameM {w M a b : ℕ} {t : Ty pqAtomicSig} {sNext s0 : RShp t} {v : t.denote}
    (hSh : RShp.leShift 1560 t sNext s0 = true) (h : a + 1560 ≤ b)
    (hv : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 a t sNext) v) :
    AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 b t s0) v :=
  AbsVal.sat_mono pqBaseAbs w t _ _ v (RShp.toAbsVal_mono_N0 h t s0)
    (AbsVal.sat_mono pqBaseAbs w t _ _ v (RShp.toAbsVal_leShift (k := 1560) t sNext s0 hSh) hv)

theorem sat_rshp_to_next_noM {w M1 M2 N0 : ℕ} {t : Ty pqAtomicSig} {s1 s2 : RShp t} {v : t.denote}
    (hnoM : RShp.noM t s1 = true) (hle : RShp.le t s1 s2 = true)
    (hv : AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M1 0 N0 t s1) v) :
    AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M2 0 N0 t s2) v := by
  rw [RShp.toAbsVal_noM (M1 := M1) (M2 := M2) t s1 hnoM] at hv
  exact sat_rshp_le hle hv

@[expose] def o4 : FuelTag := FuelTag.kOn 4 0

inductive CapPat where
  | tag (tg : FuelTag)
  | minOnNdh
  | minOnNdh4
  deriving DecidableEq

@[expose] def CapPat.eval (S : Setup) (F : AuthKindFuels) : CapPat → ℕ
  | .tag tg => fuelTagRaw F tg
  | .minOnNdh => min F.K_on S.N_dh
  | .minOnNdh4 => 4 * min F.K_on S.N_dh

@[expose] def CapPat.toTag : CapPat → FuelTag
  | .tag tg => tg
  | .minOnNdh => o1
  | .minOnNdh4 => o4

theorem capsOk_of_patEq {S : Setup} {F : AuthKindFuels} {ks : List ℕ}
    {ps : List CapPat} {ts : List FuelTag}
    (hk : ks = ps.map (CapPat.eval S F)) (ht : ts = ps.map CapPat.toTag) :
    CapsOk F ks ts := by
  subst hk; subst ht
  induction ps with
  | nil => trivial
  | cons p pl ih =>
      refine ⟨?_, ih⟩
      cases p with
      | tag tg => exact fuelTagRaw_le F tg
      | minOnNdh => exact (Nat.min_le_left _ _).trans (fuelTagRaw_le F o1)
      | minOnNdh4 => exact (Nat.mul_le_mul_left 4 (Nat.min_le_left _ _)).trans (fuelTagRaw_le F o4)

@[expose] def fuelTagSmallB : FuelTag → Bool
  | .kOn 1 0 | .kOn 4 0 | .kOn 1 1 | .kRo 1 0 | .kCap | .const 1 => true
  | _ => false

theorem tagsSmall_of_smallB {N0 : ℕ} (hN : 4 ≤ N0) :
    ∀ ts : List FuelTag, ts.all fuelTagSmallB = true → TagsSmall N0 ts
  | [], _ => trivial
  | tg :: rest, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      refine ⟨?_, tagsSmall_of_smallB hN rest h.2⟩
      unfold fuelTagSmallB at h; split at h
      all_goals try cases h.1
      all_goals (simp only [FuelTag.small]; try bound_solve; try trivial)

theorem compNatLitsOk_prim_of_leBI {N0 : ℕ} (hN : 4096 ≤ N0)
    {Γ t} (c : Comp pqAtomicOps pqAuthPrimIface Γ t)
    (h : compLitsLeBI pqAuthPrimIface rfl 4096 c = true) :
    CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) c :=
  compNatLitsOk_of_leBI pqAuthPrimIface rfl hN c h

theorem cert_prim_dom1 {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqAuthPrimIface Γ t}
    {outS : RShp t} {c0 c1 c2 c3 : ℕ}
    (hCert : checkWp1 outS c0 c1 c2 c3 (evalCompR pqAuthPrimIface pqPrimHooksDom true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqAuthPrimIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {P : t.denote → Prop} {cap : ℕ}
    (hP : ∀ y, AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) y → P y)
    (hW : c0 + c1 * F.K_on + c2 * F.K_ro + c3 * (2 * bits F.K_cap + 2) ≤ cap) :
    CompOkAt pqAuthPrimIface w pqPrimRawAns
      (fun g x => AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ AuthPTagDomSmall g x)
      (pqPrimRawSiteDPlus w) c ρ P cap :=
  compOkAt_of_checkWp1 pqAuthPrimIface rfl hCtx (pqPrimHooksDom_sound_plus hCtx.hw192 hM)
    hCert hCaps hSm hLits ρ hF hρ hP hW

theorem cert_prim_dom2 {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508)
    {Γ t1 t2} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqAuthPrimIface Γ (.prod t1 t2)}
    {out1 : RShp t1} {out2 : RShp t2} {c0 c1 c2 c3 : ℕ}
    (hCert : checkWp2 out1 out2 c0 c1 c2 c3 (evalCompR pqAuthPrimIface pqPrimHooksDom true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqAuthPrimIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {cap : ℕ} (hW : c0 + c1 * F.K_on + c2 * F.K_ro + c3 * (2 * bits F.K_cap + 2) ≤ cap) :
    CompOkAt pqAuthPrimIface w pqPrimRawAns
      (fun g x => AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ AuthPTagDomSmall g x)
      (pqPrimRawSiteDPlus w) c ρ
      (fun y => AbsVal.Sat pqBaseAbs w t1 (RShp.toAbsVal M 0 N0 t1 out1) y.1 ∧
        AbsVal.Sat pqBaseAbs w t2 (RShp.toAbsVal M 0 N0 t2 out2) y.2) cap :=
  compOkAt_of_checkWp2 pqAuthPrimIface rfl hCtx (pqPrimHooksDom_sound_plus hCtx.hw192 hM)
    hCert hCaps hSm hLits ρ hF hρ (fun _ h1 h2 => ⟨h1, h2⟩) hW

theorem cert_prim_domM {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqAuthPrimIface Γ t}
    {outS : RShp t} {c0 cM c1 c2 c3 : ℕ}
    (hCert : checkWpM outS c0 cM c1 c2 c3 (evalCompR pqAuthPrimIface pqPrimHooksDom true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqAuthPrimIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ)
    {P : t.denote → Prop} {cap : ℕ}
    (hP : ∀ y, AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) y → P y)
    (hW : c0 + cM * M + c1 * F.K_on + c2 * F.K_ro + c3 * (2 * bits F.K_cap + 2) ≤ cap) :
    CompOkAt pqAuthPrimIface w pqPrimRawAns
      (fun g x => AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ AuthPTagDomSmall g x)
      (pqPrimRawSiteDPlus w) c ρ P cap :=
  compOkAt_of_checkWpM pqAuthPrimIface rfl hCtx (pqPrimHooksDom_sound_plus hCtx.hw192 hM)
    hCert hCaps hSm hLits ρ hF hρ hP hW

theorem cert_prim_short {w M N0 : ℕ} {F : AuthKindFuels}
    (hCtx : RegimeCtx w M N0 F) (hM : M ≤ 116508)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqAuthPrimIface Γ t}
    (hCert : checkShort (evalCompR pqAuthPrimIface pqPrimHooksShort true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqAuthPrimIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    compQFit pqPrimShortRawAns AuthPTagDomQ c ρ :=
  (compOkAt_of_checkShort pqAuthPrimIface rfl hCtx (pqPrimHooksShort_sound hM)
    hCert hCaps hSm hLits ρ hF hρ).choose_spec.2.2.1

theorem cert_prim_hon1 {w M N0 : ℕ} {F : AuthKindFuels} (hCtx : RegimeCtx w M N0 F)
    {Γ t} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqAuthPrimIface Γ t}
    {outS : RShp t}
    (hCert : checkHon1 outS (evalCompR pqAuthPrimIface pqPrimHooksHonest true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqAuthPrimIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    ∃ cap, CompOkAt pqAuthPrimIface w HonestPrimAnsR (fun _ _ => True) (pqPrimHonestSiteD w) c ρ
      (fun y => AbsVal.Sat pqBaseAbs w t (RShp.toAbsVal M 0 N0 t outS) y) cap :=
  compOkAt_of_checkHon1 pqAuthPrimIface rfl hCtx pqPrimHooksHonest_sound
    hCert hCaps hSm hLits ρ hF hρ fun _ h => h

theorem cert_prim_hon2 {w M N0 : ℕ} {F : AuthKindFuels} (hCtx : RegimeCtx w M N0 F)
    {Γ t1 t2} {ts : List FuelTag} {ε : REnv Γ} {c : Comp pqAtomicOps pqAuthPrimIface Γ (.prod t1 t2)}
    {out1 : RShp t1} {out2 : RShp t2}
    (hCert : checkHon2 out1 out2 (evalCompR pqAuthPrimIface pqPrimHooksHonest true ts ε c) = true)
    (hCaps : CapsOk F (compLoopCaps pqAuthPrimIface c) ts) (hSm : TagsSmall N0 ts)
    (hLits : CompNatLitsOk pqAuthPrimIface N0 (AuthAtomicSmpOk N0) c)
    (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ) (hρ : AbsEnv.Sat pqBaseAbs w (ε.toAbsEnv M 0 N0) ρ) :
    ∃ cap, CompOkAt pqAuthPrimIface w HonestPrimAnsR (fun _ _ => True) (pqPrimHonestSiteD w) c ρ
      (fun y => AbsVal.Sat pqBaseAbs w t1 (RShp.toAbsVal M 0 N0 t1 out1) y.1 ∧
        AbsVal.Sat pqBaseAbs w t2 (RShp.toAbsVal M 0 N0 t2 out2) y.2) cap :=
  compOkAt_of_checkHon2 pqAuthPrimIface rfl hCtx pqPrimHooksHonest_sound
    hCert hCaps hSm hLits ρ hF hρ fun _ h1 h2 => ⟨h1, h2⟩

private theorem gsupp_dispatch_inl {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {out : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {v : Var Γ (.sum a b)} {cl : Comp pqAtomicOps I (a :: Γ) out}
    {cr : Comp pqAtomicOps I (b :: Γ) out} {ρ : Env Γ} {x : a.denote} {P : out.denote → Prop}
    (hx : ρ.get v = .inl x) (h : ∀ y ∈ gsupp I A (wireEval cl (.cons x ρ)), P y) :
    ∀ y ∈ gsupp I A (wireEval (.caseSum (.var v) cl cr) ρ), P y :=
  fun y hy => h y (by simpa [wireEval, Expr.eval, hx] using hy)

private theorem gsupp_dispatch_inr {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {out : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {a b : Ty pqAtomicSig}
    {v : Var Γ (.sum a b)} {cl : Comp pqAtomicOps I (a :: Γ) out}
    {cr : Comp pqAtomicOps I (b :: Γ) out} {ρ : Env Γ} {x : b.denote} {P : out.denote → Prop}
    (hx : ρ.get v = .inr x) (h : ∀ y ∈ gsupp I A (wireEval cr (.cons x ρ)), P y) :
    ∀ y ∈ gsupp I A (wireEval (.caseSum (.var v) cl cr) ρ), P y :=
  fun y hy => h y (by simpa [wireEval, Expr.eval, hx] using hy)

private theorem gsupp_dispatch_ren {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {out : Ty pqAtomicSig} {Γ Δ : List (Ty pqAtomicSig)}
    (ξ : ∀ {t}, Var Γ t → Var Δ t) {c : Comp pqAtomicOps I Γ out}
    {ρ : Env Δ} {ρ' : Env Γ} {P : out.denote → Prop}
    (heq : pullEnv ρ (fun ⦃a⦄ => ξ (t := a)) = ρ')
    (hc : ∀ y ∈ gsupp I A (wireEval c ρ'), P y) :
    ∀ y ∈ gsupp I A (wireEval (compRename ξ c) ρ), P y := by
  intro y hy
  rw [PqAuthRegimeArms.compRename_eq_renameM,
    wireEval_renameM _ _ _ _ (fun _ v => (pullEnv_get ρ (fun ⦃a⦄ => ξ (t := a)) v).symm),
    heq] at hy
  exact hc y hy

section IrredGsuppDispatch
attribute [local irreducible] wireEval gsupp

theorem gsupp_dispatchAuthQ {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {S : Setup} {sTy out : Ty pqAtomicSig}
    (a0 a1 : Comp pqAtomicOps I (.nat :: [sTy, authQueryAtomicTy]) out)
    (a2 : Comp pqAtomicOps I (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out)
    (a3 : Comp pqAtomicOps I (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out)
    (a4 a5 : Comp pqAtomicOps I (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (a6 a7 : Comp pqAtomicOps I (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out)
    (a8 : Comp pqAtomicOps I (PB 192 :: [sTy, authQueryAtomicTy]) out)
    (a9 : Comp pqAtomicOps I (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out)
    (a10 : Comp pqAtomicOps I (.unit :: [sTy, authQueryAtomicTy]) out)
    (a11 : Comp pqAtomicOps I (PB 32 :: [sTy, authQueryAtomicTy]) out)
    (st : sTy.denote) (q : AuthQuery S) (P : out.denote → Prop)
    (h0 : ∀ u, q = .initPrin u → ∀ y ∈ gsupp I A (wireEval a0 (.cons u.val (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h1 : ∀ u, q = .corruptIK u → ∀ y ∈ gsupp I A (wireEval a1 (.cons u.val (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h2 : ∀ u j, q = .genSPK u j → ∀ y ∈ gsupp I A (wireEval a2 (.cons (u.val, j.val) (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h3 : ∀ u j o, q = .genOPK u j o → ∀ y ∈ gsupp I A (wireEval a3 (.cons (u.val, (j.val, o.val)) (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h4 : ∀ u i bu m0 m1, q = .sendOPK u i bu m0 m1 →
      ∀ y ∈ gsupp I A (wireEval a4 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h5 : ∀ u i bu m0 m1, q = .sendNoOPK u i bu m0 m1 →
      ∀ y ∈ gsupp I A (wireEval a5 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h6 : ∀ k j o msg, q = .recvOPK k j o msg →
      ∀ y ∈ gsupp I A (wireEval a6 (.cons (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h7 : ∀ k j l msg, q = .recvNoOPK k j l msg →
      ∀ y ∈ gsupp I A (wireEval a7 (.cons (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h8 : ∀ sec, q = .roQuery sec → ∀ y ∈ gsupp I A (wireEval a8 (.cons sec (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h9 : ∀ rk dh, q = .roRootQuery rk dh → ∀ y ∈ gsupp I A (wireEval a9 (.cons (rk, dh) (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h10 : q = .revealDhSecrets → ∀ y ∈ gsupp I A (wireEval a10 (.cons () (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h11 : ∀ sk, q = .registerKey sk → ∀ y ∈ gsupp I A (wireEval a11 (.cons sk (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y) :
    ∀ y ∈ gsupp I A (wireEval (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
      (.cons st (.cons ((authCodec S).qenc q) .nil))), P y := by
  dsimp only [dispatchAuthQ]
  cases q with
  | initPrin u => exact gsupp_dispatch_inl rfl (h0 u rfl)
  | corruptIK u => exact gsupp_dispatch_inr rfl (gsupp_dispatch_inl rfl (gsupp_dispatch_ren _ rfl (h1 u rfl)))
  | genSPK u j =>
      iterate 2 refine gsupp_dispatch_inr rfl ?_
      exact gsupp_dispatch_inl rfl (gsupp_dispatch_ren _ rfl (h2 u j rfl))
  | genOPK u j o =>
      iterate 3 refine gsupp_dispatch_inr rfl ?_
      exact gsupp_dispatch_inl rfl (gsupp_dispatch_ren _ rfl (h3 u j o rfl))
  | sendOPK u i bu m0 m1 =>
      iterate 4 refine gsupp_dispatch_inr rfl ?_
      exact gsupp_dispatch_inl rfl (gsupp_dispatch_ren _ rfl (h4 u i bu m0 m1 rfl))
  | sendNoOPK u i bu m0 m1 =>
      iterate 5 refine gsupp_dispatch_inr rfl ?_
      exact gsupp_dispatch_inl rfl (gsupp_dispatch_ren _ rfl (h5 u i bu m0 m1 rfl))
  | recvOPK k j o msg =>
      iterate 6 refine gsupp_dispatch_inr rfl ?_
      exact gsupp_dispatch_inl rfl (gsupp_dispatch_ren _ rfl (h6 k j o msg rfl))
  | recvNoOPK k j l msg =>
      iterate 7 refine gsupp_dispatch_inr rfl ?_
      exact gsupp_dispatch_inl rfl (gsupp_dispatch_ren _ rfl (h7 k j l msg rfl))
  | roQuery sec =>
      iterate 8 refine gsupp_dispatch_inr rfl ?_
      exact gsupp_dispatch_inl rfl (gsupp_dispatch_ren _ rfl (h8 sec rfl))
  | roRootQuery rk dh =>
      iterate 9 refine gsupp_dispatch_inr rfl ?_
      exact gsupp_dispatch_inl rfl (gsupp_dispatch_ren _ rfl (h9 rk dh rfl))
  | revealDhSecrets =>
      iterate 10 refine gsupp_dispatch_inr rfl ?_
      exact gsupp_dispatch_inl rfl (gsupp_dispatch_ren _ rfl (h10 rfl))
  | registerKey sk =>
      iterate 10 refine gsupp_dispatch_inr rfl ?_
      exact gsupp_dispatch_inr rfl (gsupp_dispatch_ren _ rfl (h11 sk rfl))

end IrredGsuppDispatch

theorem comp_queries_zero_of_noQueriesB {ι : Type} {T : OracleSpec ι}
    {I : Iface pqAtomicSig T} :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), compQPred (fun _ => false) c = true →
      c.queries (fun _ => 1) (fun _ => 0) = 0
  | _, _, .ret _, _ | _, _, .sample _ _, _ => rfl
  | _, _, .query _ _, h => nomatch h
  | _, _, .bind c k, h => by
      simp only [compQPred, Bool.and_eq_true] at h
      simp [Comp.queries, comp_queries_zero_of_noQueriesB c h.1, comp_queries_zero_of_noQueriesB k h.2]
  | _, _, .ite _ c d, h | _, _, .caseOpt _ c d, h | _, _, .caseSum _ c d, h => by
      simp only [compQPred, Bool.and_eq_true] at h
      simp [Comp.queries, comp_queries_zero_of_noQueriesB c h.1, comp_queries_zero_of_noQueriesB d h.2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h
  | _, _, .mapM _ _ b, h | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      simp [Comp.queries, comp_queries_zero_of_noQueriesB b h]

theorem prim_kind1_guarded {S : Setup} {w : ℕ} (hw0 : 0 < w) {sTy outTy : Ty pqAtomicSig}
    (raw : Comp pqAtomicOps pqAuthPrimIface [sTy, (authCodec S).Q] outTy)
    (a0 a1 a2 a3 a4 a5 a6 a7 armRo armRoRoot a10 a11)
    (hDisp : raw = dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 armRo armRoRoot a10 a11)
    (hnRo : compQPred (fun _ => false) armRo = true)
    (hnRt : compQPred (fun _ => false) armRoRoot = true)
    (A : AnsPred (kiPrJ w hw0)) (Q : ∀ g : AuthPTag, g.dom.denote → Prop) (Q_cap : ℕ)
    (s : sTy.denote) (t : AuthQuery S) (hk : (authGame S).kind t = 1) :
    GuardedQueriesWithin (kiPrJ w hw0) A Q (fun _ => 1) Q_cap
      (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths raw))
        (.cons s (.cons ((authCodec S).qenc t) .nil))) := by
  subst hDisp
  have hQ0 : ∀ {Γ' τ'} (c : Comp pqAtomicOps pqAuthPrimIface Γ' τ')
      (hc : compQPred (fun _ => false) c = true) (ρ : Env Γ'),
      GuardedQueriesWithin (kiPrJ w hw0) A Q (fun _ => 1) Q_cap
        (wireEval (reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c)) ρ) := fun c hc ρ => by
    have hEq : canonAuthPrimC tightWidths c = c :=
      PqAuthRegimeArms.mapQueryComp_eq_self_of_noQueriesB _ c hc
    rw [hEq]
    have hNoQ : compQPred (fun _ => false) (reSampC (pqBaseSampFn w hw0) c) = true := by
      clear hEq ρ; induction c with
      | ret _ | sample _ _ => rfl
      | query _ _ => nomatch hc
      | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
          simp only [compQPred, Bool.and_eq_true] at hc; simp [reSampC, compQPred, ih1 hc.1, ih2 hc.2]
      | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
      | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc
    exact guardedQueriesWithin_of_compQFit_le A Q _ _
      ((comp_queries_zero_of_noQueriesB _ hNoQ).trans_le (Nat.zero_le _))
      (compQFit_of_noQueriesB _ hNoQ ρ)
  cases t with
  | roQuery sec =>
      dsimp only [dispatchAuthQ, canonAuthPrimC, mapQueryComp, reSampC, wireEval,
        authCodec, SignalPqxdh.LegacyCosted.authQenc, Expr.eval, Env.get, Expr.v0]
      exact hQ0 _ ((PqAuthRegimeArms.compQPred_compRename _ _ _).trans hnRo) _
  | roRootQuery rk dh =>
      dsimp only [dispatchAuthQ, canonAuthPrimC, mapQueryComp, reSampC, wireEval,
        authCodec, SignalPqxdh.LegacyCosted.authQenc, Expr.eval, Env.get, Expr.v0]
      exact hQ0 _ ((PqAuthRegimeArms.compQPred_compRename _ _ _).trans hnRt) _
  | _ => cases hk

theorem prim_dispatch_canonPrim_costAtS_off {S : Setup} {sTy r : Ty pqAtomicSig}
    (st : sTy.denote) (t : AuthQuery S) (h1 : authQueryKind t = 1)
    (a0 a1 : Comp pqAtomicOps pqAuthPrimIface [.nat, sTy, (authCodec S).Q] r)
    (a2 : Comp pqAtomicOps pqAuthPrimIface [.prod .nat .nat, sTy, (authCodec S).Q] r)
    (a3 : Comp pqAtomicOps pqAuthPrimIface [.prod .nat (.prod .nat .nat), sTy, (authCodec S).Q] r)
    (a4 a5 : Comp pqAtomicOps pqAuthPrimIface [authSendQAtomicTy, sTy, (authCodec S).Q] r)
    (a6 a7 : Comp pqAtomicOps pqAuthPrimIface [authRecvQAtomicTy, sTy, (authCodec S).Q] r)
    (a8 : Comp pqAtomicOps pqAuthPrimIface [PB 192, sTy, (authCodec S).Q] r)
    (a9 : Comp pqAtomicOps pqAuthPrimIface [.prod (PB 32) (PB 32), sTy, (authCodec S).Q] r)
    (a10 : Comp pqAtomicOps pqAuthPrimIface [.unit, sTy, (authCodec S).Q] r)
    (a11 : Comp pqAtomicOps pqAuthPrimIface [PB 32, sTy, (authCodec S).Q] r)
    (h8 : compQPred (fun _ => false) a8 = true) (h9 : compQPred (fun _ => false) a9 = true) :
    let ρ : Env [sTy, (authCodec S).Q] := .cons st (.cons ((authCodec S).qenc t) .nil)
    costAtS (canonAuthPrimC tightWidths (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)) ρ =
      costAtS (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ := by
  intro ρ
  cases t with
  | roQuery sec =>
      have hDc : DispatchesToS (canonAuthPrimC tightWidths (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)) ρ _ _ _ :=
        .caseSum_inr rfl <| .caseSum_inr rfl <| .caseSum_inr rfl <| .caseSum_inr rfl <|
        .caseSum_inr rfl <| .caseSum_inr rfl <| .caseSum_inr rfl <| .caseSum_inr rfl <|
        .caseSum_inl rfl (.refl _ _)
      have hDr : DispatchesToS (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ _ _ _ :=
        .caseSum_inr rfl <| .caseSum_inr rfl <| .caseSum_inr rfl <| .caseSum_inr rfl <|
        .caseSum_inr rfl <| .caseSum_inr rfl <| .caseSum_inr rfl <| .caseSum_inr rfl <|
        .caseSum_inl rfl (.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hDc, costAtS_eq_of_dispatchesToS hDr]; congr 1
      exact congrArg (fun c => costAtS c _)
        (PqAuthRegimeArms.mapQueryComp_eq_self_of_noQueriesB _ _
          ((PqAuthRegimeArms.compQPred_compRename _ _ _).trans h8))
  | roRootQuery rk dh =>
      have hDc : DispatchesToS (canonAuthPrimC tightWidths (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)) ρ _ _ _ :=
        .caseSum_inr rfl <| .caseSum_inr rfl <| .caseSum_inr rfl <| .caseSum_inr rfl <|
        .caseSum_inr rfl <| .caseSum_inr rfl <| .caseSum_inr rfl <| .caseSum_inr rfl <|
        .caseSum_inr rfl <| .caseSum_inl rfl (.refl _ _)
      have hDr : DispatchesToS (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ρ _ _ _ :=
        .caseSum_inr rfl <| .caseSum_inr rfl <| .caseSum_inr rfl <| .caseSum_inr rfl <|
        .caseSum_inr rfl <| .caseSum_inr rfl <| .caseSum_inr rfl <| .caseSum_inr rfl <|
        .caseSum_inr rfl <| .caseSum_inl rfl (.refl _ _)
      rw [costAtS_eq_of_dispatchesToS hDc, costAtS_eq_of_dispatchesToS hDr]; congr 1
      exact congrArg (fun c => costAtS c _)
        (PqAuthRegimeArms.mapQueryComp_eq_self_of_noQueriesB _ _
          ((PqAuthRegimeArms.compQPred_compRename _ _ _).trans h9))
  | _ => cases h1

theorem auPrim_gsuppFinite {w : ℕ} (hw0 : 0 < w) :
    GsuppFiniteAll (kiPrJ w hw0) (pqPrimReSampAns w hw0) := fun oa =>
  (pqAuthPrim_gsuppFiniteAll (pqBaseSampFn w hw0) (max authAnsCap (2 ^ 18)) oa).subset
    fun _ hx => gsupp_mono_ans (I₁ := kiPrJ w hw0) (fun g _ _ hy => hy.trans (by
      rcases g with g | g <;> cases g <;> dsimp only [auAuthPrimCapG, auPTagCapG] <;> bound_solve)) oa hx

theorem compReq_auCapG_eq (w : ℕ) (hw0 : 0 < w) (m cap : ℕ) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cm : Comp pqAtomicOps (reSampI pqAuthPrimIface (pqBaseSampFn w hw0)) Γ t),
      compReq (pqAuthEMF w) (pqECNatAuthPrimG w hw0 m) cm =
        compReq (pqAuthEMF w) (pqECNatAuthPrim w hw0 cap) cm
  | _, _, .ret _ | _, _, .sample _ _ | _, _, .query _ _ => rfl
  | _, _, .bind c k => by simp only [compReq, compReq_auCapG_eq w hw0 m cap c, compReq_auCapG_eq w hw0 m cap k]
  | _, _, .ite _ c d | _, _, .caseOpt _ c d | _, _, .caseSum _ c d => by
      simp only [compReq, compReq_auCapG_eq w hw0 m cap c, compReq_auCapG_eq w hw0 m cap d]; rfl
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => by
      simp only [compReq, compReq_auCapG_eq w hw0 m cap b]; rfl

theorem au2Stage_inOK {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {bs : List Bool} (hbs : bs.length ≤ authNIO n + 1) :
    InOK w (pqCanonHB w (authNIO n)) bs := by
  have hw0 := hw0OfSide hs; have hw64 := hs.1.1; have hn20 : n ≤ 2 ^ 20 := hs.2.2.1
  have h22 : 2 ^ 22 < 2 ^ w := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hw64)
  refine ⟨by unfold Fits authNIO at *; omega, ?_⟩
  rw [packBits_length hw0]
  have hwf : wordsFor w bs.length ≤ wordsFor w (authNIO n) + 1 := by
    unfold wordsFor; simp only [Nat.ne_of_gt hw0, ↓reduceIte]
    have hdiv : (bs.length + w - 1) / w ≤ ((authNIO n + w - 1) + w) / w :=
      Nat.div_le_div_right (by bound_solve)
    rw [Nat.add_div_right _ hw0] at hdiv; exact hdiv
  dsimp only [pqCanonHB, pqCanonFB]; bound_solve

theorem phaseOKG_congr_prog {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    [BitCodec (wireSpec I).Domain] [BitCodec ((q : (wireSpec I).Domain) × (wireSpec I).Range q)]
    {w : ℕ} {A : AnsPred I} {Γ τ} {ρ : Env Γ} {cm : Comp pqAtomicOps I Γ τ}
    {α : Type} {f : τ.denote → α} {P : List Bool × RAMSnapshot numRegs → α → Prop}
    {p₁ p₂ : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs} {inB : List Bool}
    (hp : p₁ = p₂) (h : PhaseOKG (I := I) w RAMMacros.none sEnc A p₁ fuel snap inB cm ρ f P) :
    PhaseOKG (I := I) w RAMMacros.none sEnc A p₂ fuel snap inB cm ρ f P :=
  hp ▸ h

theorem phaseOKG_out_elim_imp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    [BitCodec (wireSpec I).Domain] [BitCodec ((q : (wireSpec I).Domain) × (wireSpec I).Range q)]
    {w : ℕ} {A : AnsPred I} {Γ τ} {ρ : Env Γ} {cm : Comp pqAtomicOps I Γ τ}
    {α : Type} {f : τ.denote → α} {P : List Bool × RAMSnapshot numRegs → α → Prop}
    {prog : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs}
    {inB outB : List Bool} {c : RAMCfg numRegs} {Q : Prop}
    (hOK : PhaseOKG (I := I) w RAMMacros.none sEnc A prog fuel snap inB cm ρ f P)
    (k : ∀ v, v ∈ gsupp I A (wireEval cm ρ) → P (outB, ⟨c.data, c.touched⟩) (f v) → Q) :
    some (outB, c) ∈ supportWhere (wireAnsPred A)
      (ramRunPhase (spec := wireSpec I) w RAMMacros.none prog fuel snap inB) → Q := fun ho => by
  obtain ⟨out', c', hsome, _, _, v, _, hv, hrel⟩ :=
    phaseOKG_q_where_halts_queries w RAMMacros.none sEnc A (fun _ _ => True) _ _ snap _
      cm ρ f _ hOK (compQFit_true A cm ρ) _ (fun _ _ _ _ hy => hy) _ ho
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsome)
  exact k v hv hrel

private theorem mkRamRespPair {S : Setup} {w Sp : ℕ} (hw0 : 0 < w)
    [BitCodec (wireSpec (kiPrJ w hw0)).Domain]
    [BitCodec ((q : (wireSpec (kiPrJ w hw0)).Domain) × (wireSpec (kiPrJ w hw0)).Range q)]
    {Γ : List (Ty pqAtomicSig)} {sTy : Ty pqAtomicSig}
    {prog : RAMProgram numRegs} {fuel : ℕ} {snap : RAMSnapshot numRegs}
    {inB : List Bool} {cm : Comp pqAtomicOps (kiPrJ w hw0) Γ (.prod authRespAtomicTy sTy)}
    {ρ : Env Γ} {t : AuthQuery S} {InvOut : RAMSnapshot numRegs → sTy.denote → Prop}
    (hAt : ∀ (B : ℕ) (_ : Sp ≤ B) {β : Type} (rd : authRespAtomicTy.denote → β) (dec : List Bool → β),
      (∀ r, NoDhSecretsAuth r → dec (BitCodec.encode ((authCodec S).rdec t r)) = rd r) →
      (∀ a ∈ snap.touched, a < B) →
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc (pqPrimReSampAns w hw0) prog fuel snap inB
        cm ρ (fun p => (rd p.1, p.2)) (fun p r => dec p.1 = r.1 ∧ InvOut p.2 r.2) ∧
      (∀ {outB c}, some (outB, c) ∈ supportWhere (wireAnsPred (pqPrimReSampAns w hw0))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none prog fuel snap inB) →
        ∀ a ∈ c.touched, a < B)) :
    PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc (pqPrimReSampAns w hw0) prog fuel snap inB
      cm ρ (fun p => ((authCodec S).rdec t p.1, p.2))
      (fun p r => (authGame S).decR t p.1 = r.1 ∧ InvOut p.2 r.2) ∧
    (∀ (_ : ∀ a ∈ snap.touched, a < Sp) {outB c},
      some (outB, c) ∈ supportWhere (wireAnsPred (pqPrimReSampAns w hw0))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none prog fuel snap inB) →
      (∀ a ∈ c.touched, a < Sp) ∧ outB = BitCodec.encode ((authGame S).decR t outB)) :=
  ⟨(hAt (max Sp (snap.touched.sup id + 1)) (Nat.le_max_left _ _)
      ((authCodec S).rdec t) ((authGame S).decR t) (fun _ _ => authGame_decR_encode S t _)
      (snap_touched_lt_max Sp snap)).1,
   fun hT {outB c} =>
    let hS := hAt Sp le_rfl (fun r => BitCodec.encode ((authCodec S).rdec t r)) id (fun _ _ => rfl) hT
    and_imp_intro hS.2 (phaseOKG_out_elim_imp hS.1 fun v _ hrel => by
      have heq : outB = BitCodec.encode ((authCodec S).rdec t v.1) := hrel.1
      rw [heq]; exact (congrArg BitCodec.encode (authGame_decR_encode S t _)).symm)⟩

theorem compOkAt_post_mono {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {Γ τ} {c : Comp pqAtomicOps I Γ τ} {ρ : Env Γ}
    {P₁ P₂ : τ.denote → Prop} {cap : ℕ}
    (h : CompOkAt I w A Q W c ρ P₁ cap) (himp : ∀ v, P₁ v → P₂ v) :
    CompOkAt I w A Q W c ρ P₂ cap :=
  ⟨h.1, fun v => imp_comp (himp v) (h.2.1 v), h.2.2⟩

theorem compOkAt_wrapInl {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {Γ : List (Ty pqAtomicSig)} {out₁ out₂ : Ty pqAtomicSig}
    {m : Comp pqAtomicOps I Γ out₁} {ρ : Env Γ} {P : out₁.denote → Prop}
    {P₂ : out₂.denote → Prop} {cap : ℕ}
    (hm : CompOkAt I w A Q W m ρ P cap) (hF : EnvFitsW w sEnc ρ) :
    CompOkAt I w A Q W (.bind m (.ret (.inl .v0))) ρ (Sum.elim P P₂) cap := by
  have h := PqAuthRegimeArms.compOkAt_bind (w1 := cap) (w2 := 0) hF hm fun _ _ hu =>
    PqAuthRegimeArms.compOkAt_ret (e := .inl .v0) (P := Sum.elim P P₂) trivial hu (by rfl)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.trans (Nat.add_zero _).le⟩

theorem gsupp_bind_ret_inl {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Γ : List (Ty pqAtomicSig)} {out₁ out₂ : Ty pqAtomicSig}
    {m : Comp pqAtomicOps I Γ out₁} {ρ : Env Γ}
    {P : out₁.denote → Prop} {P₂ : out₂.denote → Prop}
    (hm : ∀ u ∈ gsupp I A (wireEval m ρ), P u) :
    ∀ v ∈ gsupp I A (wireEval (.bind m (.ret (.inl .v0))) ρ), Sum.elim P P₂ v := fun v hv => by
  obtain ⟨u, hu, hvu⟩ := mem_gsupp_bind hv; cases mem_gsupp_pure hvu; exact hm u hu

theorem dispatchAuthQ_prePost_domShort {S : Setup} {w : ℕ}
    {A As : AnsPred pqAuthPrimIface}
    {Q Qs : ∀ g : pqAuthPrimIface.Tag, (pqAuthPrimIface.dom g).denote → Prop}
    {W : SiteD pqAtomicOps pqAuthPrimIface} {sTy out₁ out₂ : Ty pqAtomicSig}
    (a0 a1 : Comp pqAtomicOps pqAuthPrimIface (.nat :: [sTy, authQueryAtomicTy]) out₁)
    (a2 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out₁)
    (a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out₁)
    (a4 a5 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out₁)
    (b4 b5 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) (.sum out₁ out₂))
    (a6 a7 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out₁)
    (a8 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: [sTy, authQueryAtomicTy]) out₁)
    (a9 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out₁)
    (a10 : Comp pqAtomicOps pqAuthPrimIface (.unit :: [sTy, authQueryAtomicTy]) out₁)
    (b10 : Comp pqAtomicOps pqAuthPrimIface (.unit :: [sTy, authQueryAtomicTy]) (.sum out₁ out₂))
    (a11 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: [sTy, authQueryAtomicTy]) out₁)
    (st : sTy.denote) (q : AuthQuery S) (hF : EnvFitsW w sEnc (.cons st (.cons ((authCodec S).qenc q) .nil)))
    (P : out₁.denote → Prop) (P₂ : out₂.denote → Prop) (cap : ℕ)
    (h0 : ∀ u, q = .initPrin u →
      CompOkAt pqAuthPrimIface w A Q W a0 (.cons u.val (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap ∧
      compQFit As Qs a0 (.cons u.val (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h1 : ∀ u, q = .corruptIK u →
      CompOkAt pqAuthPrimIface w A Q W a1 (.cons u.val (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap ∧
      compQFit As Qs a1 (.cons u.val (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h2 : ∀ u j, q = .genSPK u j →
      CompOkAt pqAuthPrimIface w A Q W a2 (.cons (u.val, j.val) (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap ∧
      compQFit As Qs a2 (.cons (u.val, j.val) (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h3 : ∀ u j o, q = .genOPK u j o →
      CompOkAt pqAuthPrimIface w A Q W a3 (.cons (u.val, (j.val, o.val)) (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap ∧
      compQFit As Qs a3 (.cons (u.val, (j.val, o.val)) (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h4 : ∀ u i bu m0 m1, q = .sendOPK u i bu m0 m1 →
      (CompOkAt pqAuthPrimIface w A Q W a4 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap ∧
       compQFit As Qs a4 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons st (.cons ((authCodec S).qenc q) .nil)))) ∧
      (CompOkAt pqAuthPrimIface w A Q W b4 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons st (.cons ((authCodec S).qenc q) .nil))) (Sum.elim P P₂) cap ∧
       compQFit As Qs b4 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons st (.cons ((authCodec S).qenc q) .nil)))))
    (h5 : ∀ u i bu m0 m1, q = .sendNoOPK u i bu m0 m1 →
      (CompOkAt pqAuthPrimIface w A Q W a5 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap ∧
       compQFit As Qs a5 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons st (.cons ((authCodec S).qenc q) .nil)))) ∧
      (CompOkAt pqAuthPrimIface w A Q W b5 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons st (.cons ((authCodec S).qenc q) .nil))) (Sum.elim P P₂) cap ∧
       compQFit As Qs b5 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons st (.cons ((authCodec S).qenc q) .nil)))))
    (h6 : ∀ k j o msg, q = .recvOPK k j o msg →
      CompOkAt pqAuthPrimIface w A Q W a6 (.cons (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap ∧
      compQFit As Qs a6 (.cons (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h7 : ∀ k j l msg, q = .recvNoOPK k j l msg →
      CompOkAt pqAuthPrimIface w A Q W a7 (.cons (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap ∧
      compQFit As Qs a7 (.cons (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h8 : ∀ sec, q = .roQuery sec →
      CompOkAt pqAuthPrimIface w A Q W a8 (.cons sec (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap ∧
      compQFit As Qs a8 (.cons sec (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h9 : ∀ rk dh, q = .roRootQuery rk dh →
      CompOkAt pqAuthPrimIface w A Q W a9 (.cons (rk, dh) (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap ∧
      compQFit As Qs a9 (.cons (rk, dh) (.cons st (.cons ((authCodec S).qenc q) .nil))))
    (h10 : q = .revealDhSecrets →
      (CompOkAt pqAuthPrimIface w A Q W a10 (.cons () (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap ∧
       compQFit As Qs a10 (.cons () (.cons st (.cons ((authCodec S).qenc q) .nil)))) ∧
      (CompOkAt pqAuthPrimIface w A Q W b10 (.cons () (.cons st (.cons ((authCodec S).qenc q) .nil))) (Sum.elim P P₂) cap ∧
       compQFit As Qs b10 (.cons () (.cons st (.cons ((authCodec S).qenc q) .nil)))))
    (h11 : ∀ sk, q = .registerKey sk →
      CompOkAt pqAuthPrimIface w A Q W a11 (.cons sk (.cons st (.cons ((authCodec S).qenc q) .nil))) P cap ∧
      compQFit As Qs a11 (.cons sk (.cons st (.cons ((authCodec S).qenc q) .nil)))) :
    (CompOkAt pqAuthPrimIface w A Q W (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
        (.cons st (.cons ((authCodec S).qenc q) .nil)) P cap ∧
      compQFit As Qs (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
        (.cons st (.cons ((authCodec S).qenc q) .nil))) ∧
    (CompOkAt pqAuthPrimIface w A Q W
        (dispatchAuthQ (.var (.succ .zero)) (.bind a0 (.ret (.inl .v0))) (.bind a1 (.ret (.inl .v0)))
          (.bind a2 (.ret (.inl .v0))) (.bind a3 (.ret (.inl .v0))) b4 b5
          (.bind a6 (.ret (.inl .v0))) (.bind a7 (.ret (.inl .v0))) (.bind a8 (.ret (.inl .v0)))
          (.bind a9 (.ret (.inl .v0))) b10 (.bind a11 (.ret (.inl .v0))))
        (.cons st (.cons ((authCodec S).qenc q) .nil)) (Sum.elim P P₂) cap ∧
      compQFit As Qs
        (dispatchAuthQ (.var (.succ .zero)) (.bind a0 (.ret (.inl .v0))) (.bind a1 (.ret (.inl .v0)))
          (.bind a2 (.ret (.inl .v0))) (.bind a3 (.ret (.inl .v0))) b4 b5
          (.bind a6 (.ret (.inl .v0))) (.bind a7 (.ret (.inl .v0))) (.bind a8 (.ret (.inl .v0)))
          (.bind a9 (.ret (.inl .v0))) b10 (.bind a11 (.ret (.inl .v0))))
        (.cons st (.cons ((authCodec S).qenc q) .nil))) :=
  ⟨⟨PqAuthRegimeArms.compOkAt_dispatchAuthQ _ _ _ _ _ _ _ _ _ _ _ _ st q P cap
      (fun u h => (h0 u h).1) (fun u h => (h1 u h).1) (fun u j h => (h2 u j h).1)
      (fun u j o h => (h3 u j o h).1) (fun u i bu m0 m1 h => (h4 u i bu m0 m1 h).1.1)
      (fun u i bu m0 m1 h => (h5 u i bu m0 m1 h).1.1) (fun k j o m h => (h6 k j o m h).1)
      (fun k j l m h => (h7 k j l m h).1) (fun s h => (h8 s h).1) (fun r d h => (h9 r d h).1)
      (fun h => (h10 h).1.1) (fun sk h => (h11 sk h).1),
    PqAuthRegimeArms.compQFit_dispatchAuthQ _ _ _ _ _ _ _ _ _ _ _ _ st q
      (fun u h => (h0 u h).2) (fun u h => (h1 u h).2) (fun u j h => (h2 u j h).2)
      (fun u j o h => (h3 u j o h).2) (fun u i bu m0 m1 h => (h4 u i bu m0 m1 h).1.2)
      (fun u i bu m0 m1 h => (h5 u i bu m0 m1 h).1.2) (fun k j o m h => (h6 k j o m h).2)
      (fun k j l m h => (h7 k j l m h).2) (fun s h => (h8 s h).2) (fun r d h => (h9 r d h).2)
      (fun h => (h10 h).1.2) (fun sk h => (h11 sk h).2)⟩,
   ⟨PqAuthRegimeArms.compOkAt_dispatchAuthQ (.bind a0 (.ret (.inl .v0))) (.bind a1 (.ret (.inl .v0)))
      (.bind a2 (.ret (.inl .v0))) (.bind a3 (.ret (.inl .v0))) b4 b5 (.bind a6 (.ret (.inl .v0)))
      (.bind a7 (.ret (.inl .v0))) (.bind a8 (.ret (.inl .v0))) (.bind a9 (.ret (.inl .v0))) b10
      (.bind a11 (.ret (.inl .v0))) st q (Sum.elim P P₂) cap
      (fun u h => by subst h; exact compOkAt_wrapInl (h0 u rfl).1 ⟨hF.2.1, hF⟩)
      (fun u h => by subst h; exact compOkAt_wrapInl (h1 u rfl).1 ⟨hF.2.1, hF⟩)
      (fun u j h => by subst h; exact compOkAt_wrapInl (h2 u j rfl).1 ⟨hF.2.1, hF⟩)
      (fun u j o h => by subst h; exact compOkAt_wrapInl (h3 u j o rfl).1 ⟨hF.2.1, hF⟩)
      (fun u i bu m0 m1 h => (h4 u i bu m0 m1 h).2.1)
      (fun u i bu m0 m1 h => (h5 u i bu m0 m1 h).2.1)
      (fun k j o m h => by subst h; exact compOkAt_wrapInl (h6 k j o m rfl).1 ⟨hF.2.1, hF⟩)
      (fun k j l m h => by subst h; exact compOkAt_wrapInl (h7 k j l m rfl).1 ⟨hF.2.1, hF⟩)
      (fun s h => by subst h; exact compOkAt_wrapInl (h8 s rfl).1 ⟨hF.2.1, hF⟩)
      (fun r d h => by subst h; exact compOkAt_wrapInl (h9 r d rfl).1 ⟨hF.2.1, hF⟩)
      (fun h => (h10 h).2.1)
      (fun sk h => by subst h; exact compOkAt_wrapInl (h11 sk rfl).1 ⟨hF.2.1, hF⟩),
    PqAuthRegimeArms.compQFit_dispatchAuthQ _ _ _ _ _ _ _ _ _ _ _ _ st q
      (fun u h => ⟨(h0 u h).2, fun _ _ => trivial⟩) (fun u h => ⟨(h1 u h).2, fun _ _ => trivial⟩)
      (fun u j h => ⟨(h2 u j h).2, fun _ _ => trivial⟩) (fun u j o h => ⟨(h3 u j o h).2, fun _ _ => trivial⟩)
      (fun u i bu m0 m1 h => (h4 u i bu m0 m1 h).2.2) (fun u i bu m0 m1 h => (h5 u i bu m0 m1 h).2.2)
      (fun k j o m h => ⟨(h6 k j o m h).2, fun _ _ => trivial⟩)
      (fun k j l m h => ⟨(h7 k j l m h).2, fun _ _ => trivial⟩)
      (fun s h => ⟨(h8 s h).2, fun _ _ => trivial⟩) (fun r d h => ⟨(h9 r d h).2, fun _ _ => trivial⟩)
      (fun h => (h10 h).2.2) (fun sk h => ⟨(h11 sk h).2, fun _ _ => trivial⟩)⟩⟩

theorem gsupp_dispatchAuthQ_prePost {S : Setup} {A : AnsPred pqAuthPrimIface}
    {sTy out₁ out₂ : Ty pqAtomicSig}
    (a0 a1 : Comp pqAtomicOps pqAuthPrimIface (.nat :: [sTy, authQueryAtomicTy]) out₁)
    (a2 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat .nat :: [sTy, authQueryAtomicTy]) out₁)
    (a3 : Comp pqAtomicOps pqAuthPrimIface (.prod .nat (.prod .nat .nat) :: [sTy, authQueryAtomicTy]) out₁)
    (a4 a5 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) out₁)
    (b4 b5 : Comp pqAtomicOps pqAuthPrimIface (authSendQAtomicTy :: [sTy, authQueryAtomicTy]) (.sum out₁ out₂))
    (a6 a7 : Comp pqAtomicOps pqAuthPrimIface (authRecvQAtomicTy :: [sTy, authQueryAtomicTy]) out₁)
    (a8 : Comp pqAtomicOps pqAuthPrimIface (PB 192 :: [sTy, authQueryAtomicTy]) out₁)
    (a9 : Comp pqAtomicOps pqAuthPrimIface (.prod (PB 32) (PB 32) :: [sTy, authQueryAtomicTy]) out₁)
    (a10 : Comp pqAtomicOps pqAuthPrimIface (.unit :: [sTy, authQueryAtomicTy]) out₁)
    (b10 : Comp pqAtomicOps pqAuthPrimIface (.unit :: [sTy, authQueryAtomicTy]) (.sum out₁ out₂))
    (a11 : Comp pqAtomicOps pqAuthPrimIface (PB 32 :: [sTy, authQueryAtomicTy]) out₁)
    (st : sTy.denote) (q : AuthQuery S) (P : out₁.denote → Prop) (P₂ : out₂.denote → Prop)
    (h0 : ∀ u, q = .initPrin u → ∀ y ∈ gsupp pqAuthPrimIface A (wireEval a0 (.cons u.val (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h1 : ∀ u, q = .corruptIK u → ∀ y ∈ gsupp pqAuthPrimIface A (wireEval a1 (.cons u.val (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h2 : ∀ u j, q = .genSPK u j → ∀ y ∈ gsupp pqAuthPrimIface A (wireEval a2 (.cons (u.val, j.val) (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h3 : ∀ u j o, q = .genOPK u j o → ∀ y ∈ gsupp pqAuthPrimIface A (wireEval a3 (.cons (u.val, (j.val, o.val)) (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h4 : ∀ u i bu m0 m1, q = .sendOPK u i bu m0 m1 →
      (∀ y ∈ gsupp pqAuthPrimIface A (wireEval a4 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y) ∧
      (∀ y ∈ gsupp pqAuthPrimIface A (wireEval b4 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons st (.cons ((authCodec S).qenc q) .nil)))), Sum.elim P P₂ y))
    (h5 : ∀ u i bu m0 m1, q = .sendNoOPK u i bu m0 m1 →
      (∀ y ∈ gsupp pqAuthPrimIface A (wireEval a5 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y) ∧
      (∀ y ∈ gsupp pqAuthPrimIface A (wireEval b5 (.cons (u.val, (i.val, (_root_.ReductionDsl.bundleV bu, (m0, m1)))) (.cons st (.cons ((authCodec S).qenc q) .nil)))), Sum.elim P P₂ y))
    (h6 : ∀ k j o msg, q = .recvOPK k j o msg →
      ∀ y ∈ gsupp pqAuthPrimIface A (wireEval a6 (.cons (k.val, (j.val, (o.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h7 : ∀ k j l msg, q = .recvNoOPK k j l msg →
      ∀ y ∈ gsupp pqAuthPrimIface A (wireEval a7 (.cons (k.val, (j.val, (l.val, _root_.SignalPqxdh.Costed.preKeyMsgV msg))) (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h8 : ∀ sec, q = .roQuery sec → ∀ y ∈ gsupp pqAuthPrimIface A (wireEval a8 (.cons sec (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h9 : ∀ rk dh, q = .roRootQuery rk dh → ∀ y ∈ gsupp pqAuthPrimIface A (wireEval a9 (.cons (rk, dh) (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y)
    (h10 : q = .revealDhSecrets →
      (∀ y ∈ gsupp pqAuthPrimIface A (wireEval a10 (.cons () (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y) ∧
      (∀ y ∈ gsupp pqAuthPrimIface A (wireEval b10 (.cons () (.cons st (.cons ((authCodec S).qenc q) .nil)))), Sum.elim P P₂ y))
    (h11 : ∀ sk, q = .registerKey sk → ∀ y ∈ gsupp pqAuthPrimIface A (wireEval a11 (.cons sk (.cons st (.cons ((authCodec S).qenc q) .nil)))), P y) :
    (∀ y ∈ gsupp pqAuthPrimIface A (wireEval (dispatchAuthQ (.var (.succ .zero)) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
        (.cons st (.cons ((authCodec S).qenc q) .nil))), P y) ∧
    (∀ y ∈ gsupp pqAuthPrimIface A (wireEval
        (dispatchAuthQ (.var (.succ .zero)) (.bind a0 (.ret (.inl .v0))) (.bind a1 (.ret (.inl .v0)))
          (.bind a2 (.ret (.inl .v0))) (.bind a3 (.ret (.inl .v0))) b4 b5
          (.bind a6 (.ret (.inl .v0))) (.bind a7 (.ret (.inl .v0))) (.bind a8 (.ret (.inl .v0)))
          (.bind a9 (.ret (.inl .v0))) b10 (.bind a11 (.ret (.inl .v0))))
        (.cons st (.cons ((authCodec S).qenc q) .nil))), Sum.elim P P₂ y) :=
  ⟨gsupp_dispatchAuthQ _ _ _ _ _ _ _ _ _ _ _ _ st q P
      h0 h1 h2 h3 (fun u i bu m0 m1 h => (h4 u i bu m0 m1 h).1)
      (fun u i bu m0 m1 h => (h5 u i bu m0 m1 h).1) h6 h7 h8 h9 (fun h => (h10 h).1) h11,
   gsupp_dispatchAuthQ (.bind a0 (.ret (.inl .v0))) (.bind a1 (.ret (.inl .v0)))
      (.bind a2 (.ret (.inl .v0))) (.bind a3 (.ret (.inl .v0))) b4 b5 (.bind a6 (.ret (.inl .v0)))
      (.bind a7 (.ret (.inl .v0))) (.bind a8 (.ret (.inl .v0))) (.bind a9 (.ret (.inl .v0))) b10
      (.bind a11 (.ret (.inl .v0))) st q (Sum.elim P P₂)
      (fun u h => gsupp_bind_ret_inl (h0 u h)) (fun u h => gsupp_bind_ret_inl (h1 u h))
      (fun u j h => gsupp_bind_ret_inl (h2 u j h)) (fun u j o h => gsupp_bind_ret_inl (h3 u j o h))
      (fun u i bu m0 m1 h => (h4 u i bu m0 m1 h).2) (fun u i bu m0 m1 h => (h5 u i bu m0 m1 h).2)
      (fun k j o m h => gsupp_bind_ret_inl (h6 k j o m h))
      (fun k j l m h => gsupp_bind_ret_inl (h7 k j l m h))
      (fun s h => gsupp_bind_ret_inl (h8 s h)) (fun r d h => gsupp_bind_ret_inl (h9 r d h))
      (fun h => (h10 h).2) (fun sk h => gsupp_bind_ret_inl (h11 sk h))⟩

theorem compOkAt_syncRoBoth {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w M N0 kCap cap : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I}
    (hBody : ∀ z : SyncInTy.denote, ValFitsW w sEnc SyncInTy z →
      AbsVal.Sat pqBaseAbs w SyncInTy (RShp.toAbsVal M 0 N0 SyncInTy
        ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N))) z →
      CompOkAt I w A Q W (syncBodyC (I := I) kCap) (.cons z .nil)
        (fun rb => AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (roBothAvlShpW nNext)) rb) cap)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (ro1E : Expr pqAtomicOps Γ roListAtomicTy) (ro2E : Expr pqAtomicOps Γ roRootListAtomicTy)
    (avlE : Expr pqAtomicOps Γ roBothAvlTy)
    (hF1 : exprFitsW w sEnc ro1E ρ) (hF2 : exprFitsW w sEnc ro2E ρ) (hF3 : exprFitsW w sEnc avlE ρ)
    (hX1 : exprWork W.f ro1E ρ = 0) (hX2 : exprWork W.f ro2E ρ = 0) (hX3 : exprWork W.f avlE ρ = 0)
    (hRo1 : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (nNext, (bMaxM, (b32, (b32, b32))))) (ro1E.eval ρ))
    (hRo2 : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (nNext, ((bMaxM, bMaxM), (b32, b32)))) (ro2E.eval ρ))
    (hAvl : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (roBothAvlShpW n0N)) (avlE.eval ρ)) :
    CompOkAt I w A Q W (syncRoBothC (I := I) kCap ro1E ro2E avlE) ρ
      (fun rb => AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (roBothAvlShpW nNext)) rb) cap := by
  have hPairW : exprWork W.f (.pair ro1E (.pair ro2E avlE)) ρ = 0 := by
    dsimp only [exprWork]; rw [hX1, hX2, hX3]
  unfold syncRoBothC
  refine compOkAt_mono (cap := 0 + cap) ?_ (fun _ h => h) (by bound_solve)
  refine compOkAt_bind hF
    (compOkAt_ret (P := fun z => z = (ro1E.eval ρ, (ro2E.eval ρ, avlE.eval ρ)))
      ⟨hF1, hF2, hF3⟩ rfl hPairW.le) fun z hz hzeq =>
    compOkAt_compRename_eq (renHead (Γ := Γ)) (by krfl) (hBody z hz (hzeq.symm ▸ ⟨hRo1, hRo2, hAvl⟩))

theorem compOkAt_syncM5ShadowResp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {w M N0 kCap cap : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I}
    (hBody : ∀ z : SyncInTy.denote, ValFitsW w sEnc SyncInTy z →
      AbsVal.Sat pqBaseAbs w SyncInTy (RShp.toAbsVal M 0 N0 SyncInTy
        ((nNext, (bMaxM, (b32, (b32, b32)))),
          ((nNext, ((bMaxM, bMaxM), (b32, b32))), roBothAvlShpW n0N))) z →
      CompOkAt I w A Q W (syncBodyC (I := I) kCap) (.cons z .nil)
        (fun rb => AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (roBothAvlShpW nNext)) rb) cap)
    {Γ : List (Ty pqAtomicSig)} (ρ : Env Γ) (hF : EnvFitsW w sEnc ρ)
    (rmE : Expr pqAtomicOps Γ (.prod authRespAtomicTy authM5AtomicTy))
    (avlE : Expr pqAtomicOps Γ roBothAvlTy)
    (hF1 : exprFitsW w sEnc rmE ρ) (hF2 : exprFitsW w sEnc avlE ρ)
    (hX1 : exprWork W.f rmE ρ = 0) (hX2 : exprWork W.f avlE ρ = 0)
    (hRo1 : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (nNext, (bMaxM, (b32, (b32, b32)))))
      (rmE.eval ρ).2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hRo2 : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (nNext, ((bMaxM, bMaxM), (b32, b32))))
      (rmE.eval ρ).2.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (hAvl : AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (roBothAvlShpW n0N)) (avlE.eval ρ)) :
    CompOkAt I w A Q W (syncM5ShadowRespC (I := I) kCap rmE avlE) ρ
      (fun p => p.1 = (rmE.eval ρ).1 ∧ p.2.1 = (rmE.eval ρ).2 ∧
        AbsVal.Sat pqBaseAbs w _ (RShp.toAbsVal M 0 N0 _ (roBothAvlShpW nNext)) p.2.2) cap := by
  have hPairV : ValFitsW w sEnc (.prod (.prod authRespAtomicTy authM5AtomicTy) roBothAvlTy)
      (rmE.eval ρ, avlE.eval ρ) :=
    ⟨exprFitsW_val w sEnc rmE ρ hF hF1, exprFitsW_val w sEnc avlE ρ hF hF2⟩
  have hPairW : exprWork W.f (.pair rmE avlE) ρ = 0 := by dsimp only [exprWork]; rw [hX1, hX2]
  unfold syncM5ShadowRespC
  refine compOkAt_mono (cap := 0 + (cap + 0)) ?_ (fun _ h => h) (by bound_solve)
  refine compOkAt_bind hF
    (compOkAt_ret (P := fun v => v = (rmE.eval ρ, avlE.eval ρ)) ⟨hF1, hF2⟩ rfl hPairW.le)
    fun _ _ heq => by
      subst heq
      refine compOkAt_bind ⟨hPairV, hF⟩ ?_ fun _ _ hrb =>
        compOkAt_ret ⟨trivial, trivial, trivial⟩ ⟨rfl, rfl, hrb⟩ (by rfl)
      refine compOkAt_syncRoBoth hBody (.cons (t := .prod (.prod authRespAtomicTy authM5AtomicTy) roBothAvlTy)
          (rmE.eval ρ, avlE.eval ρ) ρ) ⟨hPairV, hF⟩ _ _ _
        ?_ ?_ trivial rfl rfl rfl hRo1 hRo2 hAvl <;> (repeat first | exact trivial | constructor)

theorem compQFit_syncRoBoth {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} (kCap : ℕ)
    (hNoQ : compQPred (fun _ => false) (syncBodyC (I := I) kCap) = true)
    {Γ : List (Ty pqAtomicSig)} (ro1E ro2E avlE) (ρ : Env Γ) :
    compQFit A Q (syncRoBothC (I := I) kCap ro1E ro2E avlE) ρ := by
  unfold syncRoBothC
  exact ⟨trivial, fun _ _ => compQFit_compRename_eq (renHead (Γ := Γ)) rfl
    (compQFit_of_noQueriesB _ hNoQ _)⟩

theorem compQFit_syncM5ShadowResp {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} (kCap : ℕ)
    (hNoQ : compQPred (fun _ => false) (syncBodyC (I := I) kCap) = true)
    {Γ : List (Ty pqAtomicSig)} (rmE avlE) (ρ : Env Γ) :
    compQFit A Q (syncM5ShadowRespC (I := I) kCap rmE avlE) ρ :=
  ⟨trivial, fun _ _ => ⟨compQFit_syncRoBoth kCap hNoQ _ _ _ _, fun _ _ => trivial⟩⟩

theorem prim_reSamp_dom_short {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n) {Γ τ}
    (c : Comp pqAtomicOps pqAuthPrimIface Γ τ) (ρ : Env Γ) {P : τ.denote → Prop} {cap : ℕ}
    (hInR : compQPred (authPTagInRangeB tightWidths) c = true)
    (hOps : CompOps (fun o => pqAuthMFOpB o = true) (canonAuthPrimC tightWidths c))
    (hF : EnvFitsW w sEnc ρ)
    (hRaw : CompOkAt pqAuthPrimIface w pqPrimRawAns
      (fun g x => AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17) g x ∧ AuthPTagDomSmall g x)
      (pqPrimRawSiteDPlus w) c ρ P cap)
    (hShort : compQFit pqPrimShortRawAns AuthPTagDomQ c ρ) :
    let hw0 := hw0OfSide hs; let cc := reSampC (pqBaseSampFn w hw0) (canonAuthPrimC tightWidths c)
    compFitsW w sEnc (pqPrimReSampAns w hw0) cc ρ ∧
    (∀ v ∈ gsupp (kiPrJ w hw0) (pqPrimReSampAns w hw0) (wireEval cc ρ), P v) ∧
    compQFit (pqPrimReSampAns w hw0) (AuthDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17)) cc ρ ∧
    compQFit (pqPrimShortReSampAns w hw0) AuthPTagDomQ cc ρ ∧
    exactX (pqPrimReSampAns w hw0) (pqAuthEMF w) (pqECNatAuthPrimG w hw0 authAnsCap) cc ρ ≤ cap :=
  let hw0 := hw0OfSide hs
  let hT := compOkAt_reSamp_transport hw0 _ hOps
    (compOkAt_canonAuthPrimC_dom hs.1.1 hs.1.2 authDomShort_canon c hInR hF hRaw)
  ⟨hT.1, hT.2.1, hT.2.2.1, compQFit_canonAuthPrimC_reSamp_short hw0 c hInR hShort, hT.2.2.2⟩

theorem mkRamPrePair {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    [BitCodec (wireSpec (kiPrJ w (hw0OfSide hs))).Domain]
    [BitCodec ((q : (wireSpec (kiPrJ w (hw0OfSide hs))).Domain) ×
      (wireSpec (kiPrJ w (hw0OfSide hs))).Range q)]
    {rIn aIn aOut ch rIn2 out : Ty pqAtomicSig}
    (Rd : TwoStageCostedReduction pqAtomicOps (kiPrJ w (hw0OfSide hs)) (authSpec S) (authCodec S)
      rIn aIn aOut ch rIn2 out)
    (cCh : WireCodec ch.denote) (chOK : ch.denote → Prop)
    (Sp hpCur hpNext Hm xMax tB tD tS tSMax fuel : ℕ)
    (hB : Hm + tS ≤ Sp) (hW : NatWidthAt w Hm tS)
    (hL : LayoutOK (pqCanonFB w (authNIO n)) (pqCanonHB w (authNIO n)) 3
      (compReq (pqAuthEMF w) (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) Rd.handlePre))
    (chSer : NSerI w sEnc regLen ch [true]) (hchSer : NSerIT chSer)
    (strictDec : List Bool → ch.denote)
    (hg : GenOKCFHT (wireAnsPred (pqPrimReSampAns w (hw0OfSide hs))) w RAMMacros.none sEnc
      (pqPrimReSampAns w (hw0OfSide hs))
      (compileComp w (pqAuthEMF w) (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) Rd.handlePre)
      (compLen (pqAuthEMF w) (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) Rd.handlePre)
      (compReq (pqAuthEMF w) (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) Rd.handlePre)
      (fun ρ => 35 * costAtS Rd.handlePre ρ + exactX (pqPrimReSampAns w (hw0OfSide hs))
        (pqAuthEMF w) (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) Rd.handlePre ρ) Rd.handlePre)
    (t : AuthQuery S) (s : Rd.σ.denote) (snap : RAMSnapshot numRegs)
    (hq : ((authGame S).encQ t).length ≤ n)
    (hN : NatInvAt w sEnc (pqCanonHB w (authNIO n)) hpCur Hm Rd.σ snap s)
    (hΔ : hpCur + (tD + tB + 2) ≤ hpNext) (hHm : hpNext ≤ Hm)
    (Pser : (Ty.sum (authCodec S).R ch).denote → Prop)
    (hPGL : ∀ r s', .inl (r, s') ∈ gsupp (kiPrJ w (hw0OfSide hs)) (pqPrimReSampAns w (hw0OfSide hs))
      (wireEval Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))) → Pser (.inl r))
    (hPGR : ∀ c pv s', .inr (c, pv, s') ∈ gsupp (kiPrJ w (hw0OfSide hs))
      (pqPrimReSampAns w (hw0OfSide hs))
      (wireEval Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))) → Pser (.inr c))
    (hNoDh : ∀ r, Pser (.inl r) → NoDhSecretsAuth r)
    (htSL : ∀ r, Pser (.inl r) → 30 + (authRSer w [true]).time r ≤ tS)
    (htSR : ∀ c, Pser (.inr c) → 30 + chSer.time c ≤ tS)
    (hChOut : ∀ c, Pser (.inr c) → cCh.decodeOut (chSer.bits c) = c)
    (hChStrict : ∀ c, Pser (.inr c) → strictDec (chSer.bits c) = c)
    (hChDec : ∀ c chBits, Pser (.inr c) → strictDec chBits = c →
      ∃ chV tail, cCh.decode chBits = some (chV, tail) ∧ chOK chV)
    (htD : ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ tD)
    (hExB : 35 * costAtS Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) +
      exactX (pqPrimReSampAns w (hw0OfSide hs)) (pqAuthEMF w)
        (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) Rd.handlePre
        (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤ tB)
    (hFuel : (tD + 5) + tB + (15 + (2 + 2 * tS)) + 1 ≤ fuel)
    (hFits : compFitsW w sEnc (pqPrimReSampAns w (hw0OfSide hs)) Rd.handlePre
      (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (Inv₁' : RAMSnapshot numRegs → Rd.σ.denote → Prop)
    (InvP' : RAMSnapshot numRegs → Rd.π.denote → Rd.σ.denote → Prop)
    (hM1 : ∀ sn s', NatInvAt w sEnc (pqCanonHB w (authNIO n)) hpNext Hm Rd.σ sn s' → Inv₁' sn s')
    (hMP : ∀ sn pv s', NatInvAt w sEnc (pqCanonHB w (authNIO n)) hpNext Hm (.prod Rd.π Rd.σ)
      sn (pv, s') → InvP' sn pv s') :
    let hw0 := hw0OfSide hs; let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let prog := compilePhase w (pqAuthEMF w) EC (natPrePC hw0 (pqCanonFB w (authNIO n))
      (compReq (pqAuthEMF w) EC Rd.handlePre) xMax (compLen (pqAuthEMF w) EC Rd.handlePre)
      tD tSMax authQLay (layW_authQ hs.1.1) (authRSer w [true]) chSer 3) Rd.handlePre
    PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc (pqPrimReSampAns w hw0) prog fuel snap
      ((authGame S).encQ t) Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) id
      (PreRel Rd t (authGame S) cCh Inv₁' InvP') ∧
    (∀ (_ : ∀ a ∈ snap.touched, a < Sp) {outB c},
      some (outB, c) ∈ supportWhere (wireAnsPred (pqPrimReSampAns w hw0))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none prog fuel snap
          ((authGame S).encQ t)) →
      (∀ a ∈ c.touched, a < Sp) ∧
      match outB with
      | true :: chBits => ∃ chV tail, cCh.decode chBits = some (chV, tail) ∧ chOK chV
      | false :: respBits => respBits = BitCodec.encode ((authGame S).decR t respBits)
      | [] => False) := by
  intro hw0 EC prog
  let FB := pqCanonFB w (authNIO n); let HB := pqCanonHB w (authNIO n)
  let E := pqAuthEMF w; let A := pqPrimReSampAns w hw0
  have hIn := au2Stage_inOK hs (hq.trans ((authNIO_ge_n n).trans (Nat.le_succ _)))
  have hqFit := authQ_valFitsW_of_fits hs.2.2.2.1 hs.1.1 t hIn.1
  have hPreAll : ∀ (B : ℕ) (_ : Sp ≤ B) (_ : ∀ a ∈ snap.touched, a < B),
      PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc A prog fuel snap ((authGame S).encQ t)
        Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) id
        (PreRel Rd t (authGame S) cCh Inv₁' InvP') ∧
      (∀ {outB c}, some (outB, c) ∈ supportWhere (wireAnsPred A)
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none prog fuel snap
          ((authGame S).encQ t)) → ∀ a ∈ c.touched, a < B) := fun B hSpB hTch => by
    have hboth := natPre_phaseOKG_and_touched_at (B := B) hw0 RAMMacros.none sEnc A E EC Rd
      (authGame S) cCh FB HB 3 (compReq E EC Rd.handlePre) hpCur hpNext hpNext Hm xMax tB tD tS
      fuel (hB.trans hSpB) authQLay (layW_authQ hs.1.1) authQLay_noList (authRSer w [true])
      (authRSer_t w [true]) chSer hchSer hg le_rfl Pser hPGL hPGR hW hL hΔ hHm hΔ hHm htSL htSR
      (fun r hr => by rw [authRSer_bits w [true] t (hNoDh r hr)]; exact authGame_decR_encode S t _)
      hChOut snap hTch hN hIn (authQ_layEnc S t) (authQ_layOK S t) hqFit htD hExB hFuel hFits
    exact ⟨phaseOKG_rel_mono (preRel_mono Rd t (authGame S) cCh hM1 hMP) hboth.1, hboth.2⟩
  refine ⟨(hPreAll (max Sp (snap.touched.sup id + 1)) (Nat.le_max_left _ _)
    (snap_touched_lt_max Sp snap)).1, fun hT {outB _} => ?_⟩
  let pc := natPrePC hw0 FB (compReq E EC Rd.handlePre) xMax (compLen E EC Rd.handlePre) tD tS
    authQLay (layW_authQ hs.1.1) (authRSer w [true]) chSer 3
  have hdsV := natDesSerOK_preV_at (I := kiPrJ w hw0) (π := Rd.π) hw0 RAMMacros.none sEnc FB HB 3
    (compReq E EC Rd.handlePre) hpCur hpNext hpNext Hm xMax (compLen E EC Rd.handlePre) tB tD tS
    authQLay (layW_authQ hs.1.1) authQLay_noList (authRSer w [true]) chSer
    (compileComp w E EC Rd.handlePre pc.offs pc.dst pc.pre.length) (hg.toGenOKCF.1 _ _ _)
    (fun r => BitCodec.encode ((authCodec S).rdec t r)) id strictDec Pser
    (fun v => v ∈ gsupp (kiPrJ w hw0) A
      (wireEval Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil))))
    hPGL hPGR hW hL hΔ hHm hΔ hHm htSL htSR (fun r hr => authRSer_bits w [true] t (hNoDh r hr))
    hChStrict snap s hN ((authGame S).encQ t) hIn (authQ_layEnc S t) (authQ_layOK S t) hqFit htD
  have hOK : PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc A prog fuel snap
      ((authGame S).encQ t) Rd.handlePre (.cons s (.cons ((authCodec S).qenc t) .nil)) id _ :=
    phaseOKG_of_genOKCF hg.toGenOKCF pc le_rfl snap ((authGame S).encQ t)
      (.cons s (.cons ((authCodec S).qenc t) .nil)) hExB hFuel id _
      (desSerOKG_of_V (I := kiPrJ w hw0) (O := pqAtomicOps) (A := A) (cm := Rd.handlePre) hdsV) hFits
  refine and_imp_intro (hPreAll Sp le_rfl hT).2 (phaseOKG_out_elim_imp hOK fun v => ?_)
  rcases v with ⟨r, _⟩ | ⟨ch', pv, s'⟩
  · exact fun _ ⟨resp, hEq, hresp, _⟩ => by
      have hEq' : outB = false :: resp := hEq; subst hEq'
      rw [show resp = BitCodec.encode ((authCodec S).rdec t r) from hresp]
      exact (congrArg BitCodec.encode (authGame_decR_encode S t _)).symm
  · exact imp_comp (fun hp ⟨chBits, hEq, hch, _⟩ => by
      have hEq' : outB = true :: chBits := hEq; subst hEq'
      exact hChDec ch' chBits hp hch) (hPGR ch' pv s')

theorem mkRamPostPair {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    [BitCodec (wireSpec (kiPrJ w (hw0OfSide hs))).Domain]
    [BitCodec ((q : (wireSpec (kiPrJ w (hw0OfSide hs))).Domain) ×
      (wireSpec (kiPrJ w (hw0OfSide hs))).Range q)]
    {sTy : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiPrJ w (hw0OfSide hs)) [sTy, (authCodec S).Q]
      (.prod (authCodec S).R sTy))
    (Sp hpCur hpNext Hm xMax tB tD tS tSMax fuel : ℕ)
    (hB : Hm + tS ≤ Sp) (hW : NatWidthAt w Hm tS)
    (hL : LayoutOK (pqCanonFB w (authNIO n)) (pqCanonHB w (authNIO n)) 3
      (compReq (pqAuthEMF w) (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) cm))
    (hg : GenOKCFHT (wireAnsPred (pqPrimReSampAns w (hw0OfSide hs))) w RAMMacros.none sEnc
      (pqPrimReSampAns w (hw0OfSide hs))
      (compileComp w (pqAuthEMF w) (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) cm)
      (compLen (pqAuthEMF w) (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) cm)
      (compReq (pqAuthEMF w) (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) cm)
      (fun ρ => 35 * costAtS cm ρ + exactX (pqPrimReSampAns w (hw0OfSide hs)) (pqAuthEMF w)
        (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) cm ρ) cm)
    (t : AuthQuery S) (s : sTy.denote) (snap : RAMSnapshot numRegs)
    (hq : ((authGame S).encQ t).length ≤ n)
    (hN : NatInvAt w sEnc (pqCanonHB w (authNIO n)) hpCur Hm sTy snap s)
    (hΔ : hpCur + (tD + tB) ≤ hpNext) (hHm : hpNext ≤ Hm)
    (Pser : (authCodec S).R.denote → Prop)
    (hPG : ∀ v ∈ gsupp (kiPrJ w (hw0OfSide hs)) (pqPrimReSampAns w (hw0OfSide hs))
      (wireEval cm (.cons s (.cons ((authCodec S).qenc t) .nil))), Pser v.1)
    (hNoDh : ∀ r, Pser r → NoDhSecretsAuth r)
    (htS : ∀ r, Pser r → 5 + (authRSer w []).time r + 5 ≤ tS)
    (htD : ndesSlopeTD authQLay w ((authGame S).encQ t).length ≤ tD)
    (hExB : 35 * costAtS cm (.cons s (.cons ((authCodec S).qenc t) .nil)) +
      exactX (pqPrimReSampAns w (hw0OfSide hs)) (pqAuthEMF w)
        (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) cm
        (.cons s (.cons ((authCodec S).qenc t) .nil)) ≤ tB)
    (hFuel : (tD + 5) + tB + (7 + (2 + 2 * tS)) + 1 ≤ fuel)
    (hFits : compFitsW w sEnc (pqPrimReSampAns w (hw0OfSide hs)) cm
      (.cons s (.cons ((authCodec S).qenc t) .nil)))
    (InvOut : RAMSnapshot numRegs → sTy.denote → Prop)
    (hM : ∀ sn s', NatInvAt w sEnc (pqCanonHB w (authNIO n)) hpNext Hm sTy sn s' → InvOut sn s') :
    let hw0 := hw0OfSide hs; let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let prog := compilePhase w (pqAuthEMF w) EC (natHandlePC hw0 (pqCanonFB w (authNIO n))
      (compReq (pqAuthEMF w) EC cm) xMax (compLen (pqAuthEMF w) EC cm) tD tSMax authQLay
      (layW_authQ hs.1.1) (authRSer w []) 3) cm
    PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc (pqPrimReSampAns w hw0) prog fuel snap
      ((authGame S).encQ t) cm (.cons s (.cons ((authCodec S).qenc t) .nil))
      (fun p => ((authCodec S).rdec t p.1, p.2))
      (fun p r => (authGame S).decR t p.1 = r.1 ∧ InvOut p.2 r.2) ∧
    (∀ (_ : ∀ a ∈ snap.touched, a < Sp) {outB c},
      some (outB, c) ∈ supportWhere (wireAnsPred (pqPrimReSampAns w hw0))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none prog fuel snap
          ((authGame S).encQ t)) →
      (∀ a ∈ c.touched, a < Sp) ∧ outB = BitCodec.encode ((authGame S).decR t outB)) := by
  intro hw0 EC prog
  have hIn := au2Stage_inOK hs (hq.trans ((authNIO_ge_n n).trans (Nat.le_succ _)))
  have hqFit := authQ_valFitsW_of_fits hs.2.2.2.1 hs.1.1 t hIn.1
  refine mkRamRespPair hw0 fun B hSpB {_} rd dec hOut hTch => ?_
  have hpost := natPost_phaseOKG_and_touched_at (B := B) hw0 RAMMacros.none sEnc
    (pqPrimReSampAns w hw0) (pqAuthEMF w) EC (pqCanonFB w (authNIO n)) (pqCanonHB w (authNIO n)) 3
    (compReq (pqAuthEMF w) EC cm) hpCur hpNext Hm xMax tB tD tS fuel (hB.trans hSpB) authQLay
    (layW_authQ hs.1.1) authQLay_noList (authRSer w []) (authRSer_t w []) cm hg le_rfl rd dec
    Pser hPG hW hL hΔ hHm htS
    (fun r hr => by rw [authRSer_bits w [] t (hNoDh r hr)]; exact hOut r (hNoDh r hr))
    snap hTch hN ((authGame S).encQ t) hIn (authQ_layEnc S t) (authQ_layOK S t) hqFit htD hExB
    hFuel hFits
  exact ⟨phaseOKG_rel_mono (fun _ _ h => ⟨h.1, hM _ _ h.2⟩) hpost.1, hpost.2⟩

theorem mkRamResPair {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hs : UnboundedAuthSide S b w n)
    [BitCodec (wireSpec (kiPrJ w (hw0OfSide hs))).Domain]
    [BitCodec ((q : (wireSpec (kiPrJ w (hw0OfSide hs))).Domain) ×
      (wireSpec (kiPrJ w (hw0OfSide hs))).Range q)]
    {sTy pTy in2Ty : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (kiPrJ w (hw0OfSide hs)) [sTy, pTy, in2Ty]
      (.prod (authCodec S).R sTy))
    (cIn2 : WireCodec in2Ty.denote) (Sp hpCur hpNext Hm xMax tD tS fuel : ℕ)
    (hB : Hm + tS ≤ Sp) (hW : NatWidthAt w Hm tS)
    (hL : LayoutOK (pqCanonFB w (authNIO n)) (pqCanonHB w (authNIO n)) 3
      (compReq (pqAuthEMF w) (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) cm))
    (L2 : Lay in2Ty) (hL2 : LayW w L2) (hn2 : NoListLay L2 = true)
    (hg : GenOKCFHT (wireAnsPred (pqPrimReSampAns w (hw0OfSide hs))) w RAMMacros.none sEnc
      (pqPrimReSampAns w (hw0OfSide hs))
      (compileComp w (pqAuthEMF w) (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) cm)
      (compLen (pqAuthEMF w) (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) cm)
      (compReq (pqAuthEMF w) (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) cm)
      (fun ρ => 35 * cm.cost + exactX (pqPrimReSampAns w (hw0OfSide hs)) (pqAuthEMF w)
        (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) cm ρ) cm)
    (t : AuthQuery S) (pv : pTy.denote) (s : sTy.denote) (y : in2Ty.denote)
    (snap : RAMSnapshot numRegs) (hy : (cIn2.encode y).length ≤ authNIO n)
    (hN : NatInvAt w sEnc (pqCanonHB w (authNIO n)) hpCur Hm (.prod pTy sTy) snap (pv, s))
    (hΔ : hpCur + (tD + (35 * cm.cost + xMax)) ≤ hpNext) (hHm : hpNext ≤ Hm)
    (hPG : ∀ v ∈ gsupp (kiPrJ w (hw0OfSide hs)) (pqPrimReSampAns w (hw0OfSide hs))
      (wireEval cm (.cons s (.cons pv (.cons y .nil)))),
      NoDhSecretsAuth v.1 ∧ (BitCodec.encode ((authCodec S).rdec t v.1)).length ≤ 36000000)
    (htS : ∀ r, NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤ 36000000 →
      5 + (authRSer w []).time r + 5 ≤ tS)
    (hEnc : cIn2.encode y = layEnc sEnc L2 y) (hOK : LayOK sEnc L2 y)
    (hFy : ValFitsW w sEnc in2Ty y) (htD : ndesSlopeTD L2 w (cIn2.encode y).length ≤ tD)
    (hEx : exactX (pqPrimReSampAns w (hw0OfSide hs)) (pqAuthEMF w)
      (pqECNatAuthPrimG w (hw0OfSide hs) authAnsCap) cm
      (.cons s (.cons pv (.cons y .nil))) ≤ xMax)
    (hFuel :
      let hw0 := hw0OfSide hs; let EC := pqECNatAuthPrimG w hw0 authAnsCap
      let pc := natResPC hw0 (pqCanonFB w (authNIO n)) (compReq (pqAuthEMF w) EC cm) xMax
        (compLen (pqAuthEMF w) EC cm) tD tS L2 hL2 (authRSer w []) 3
      pc.tPre + (35 * cm.cost + xMax) + pc.tSuf + 1 ≤ fuel)
    (hFits : compFitsW w sEnc (pqPrimReSampAns w (hw0OfSide hs)) cm
      (.cons s (.cons pv (.cons y .nil))))
    (InvOut : RAMSnapshot numRegs → sTy.denote → Prop)
    (hM : ∀ sn s', NatInvAt w sEnc (pqCanonHB w (authNIO n)) hpNext Hm sTy sn s' → InvOut sn s') :
    let hw0 := hw0OfSide hs; let EC := pqECNatAuthPrimG w hw0 authAnsCap
    let prog := compilePhase w (pqAuthEMF w) EC (natResPC hw0 (pqCanonFB w (authNIO n))
      (compReq (pqAuthEMF w) EC cm) xMax (compLen (pqAuthEMF w) EC cm) tD tS L2 hL2
      (authRSer w []) 3) cm
    PhaseOKG (I := kiPrJ w hw0) w RAMMacros.none sEnc (pqPrimReSampAns w hw0) prog fuel snap
      (cIn2.encode y) cm (.cons s (.cons pv (.cons y .nil)))
      (fun p => ((authCodec S).rdec t p.1, p.2))
      (fun p r => (authGame S).decR t p.1 = r.1 ∧ InvOut p.2 r.2) ∧
    (∀ (_ : ∀ a ∈ snap.touched, a < Sp) {outB c},
      some (outB, c) ∈ supportWhere (wireAnsPred (pqPrimReSampAns w hw0))
        (ramRunPhase (spec := wireSpec (kiPrJ w hw0)) w RAMMacros.none prog fuel snap
          (cIn2.encode y)) →
      (∀ a ∈ c.touched, a < Sp) ∧ outB = BitCodec.encode ((authGame S).decR t outB)) := by
  intro hw0 EC prog
  refine mkRamRespPair hw0 fun B hSpB {_} rd dec hOut hTch => ?_
  have hres := natRes_phaseOKG_and_touched_at (B := B) hw0 RAMMacros.none sEnc
    (pqPrimReSampAns w hw0) (pqAuthEMF w) EC (pqCanonFB w (authNIO n)) (pqCanonHB w (authNIO n)) 3
    (compReq (pqAuthEMF w) EC cm) hpCur hpNext Hm xMax (35 * cm.cost + xMax) tD tS fuel
    (hB.trans hSpB) L2 hL2 hn2 (authRSer w []) (authRSer_t w []) cm hg le_rfl rd dec
    (fun r => NoDhSecretsAuth r ∧ (BitCodec.encode ((authCodec S).rdec t r)).length ≤ 36000000)
    hPG hW hL (by decide) hΔ hHm htS
    (fun r hr => by rw [authRSer_bits w [] t hr.1]; exact hOut r hr.1)
    snap hTch hN _ (au2Stage_inOK hs (hy.trans (Nat.le_succ _))) hEnc hOK hFy htD
    (Nat.add_le_add_left hEx _) hFuel hFits
  exact ⟨phaseOKG_rel_mono (fun _ _ h => ⟨h.1, hM _ _ h.2⟩) hres.1, hres.2⟩

end Shared2StageHelpers

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegime2Stage
