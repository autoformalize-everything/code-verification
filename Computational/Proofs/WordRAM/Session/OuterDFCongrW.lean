/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped  -- proof-setup: allow-public-import SessRedParams/compileSessAdv/compileFig8Adv/SessAdvUnliftSimHoles/OuterDFRedParams appear in public congruence theorems
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import OuterDFCongrW/SessionFamilyParams/compileSessionReds appear in outerDF_slice_congrW_clamped
public import Computational.Proofs.WordRAM.Session.MapsCongr  -- proof-setup: allow-public-import AdvEq/AdvEqW/ImplWFit/WFits/Classes appear in public signatures
import Computational.Proofs.WordRAM.Form1.AdvTransfer
import Computational.Proofs.WordRAM.Form1.ModelRunSim
import Computational.Proofs.WordRAM.ProofLibBridge

/-!
# Generic 1-stage `AdvEqW` congruence for `compileSessAdv` and `compileFig8Adv` (`OuterDFCongrW`)

**Not trusted.** Proves `WF`-indexed distributional congruence (`MapsCongr.AdvEqW`) for any
1-stage word-RAM reduction compiled through `Fig8Compile.compileSessAdv` or `compileFig8Adv`,
powering both `MapsCongr.SessCongrW` (`challSimDF`, `B_cka*`, `B_prng*`, `B_fs*`) and
`MapsCongr.Fig8CongrW` (`challSim`, `privRedB`, `redCKA*`, `redPRNG*`, `redFS*`) at word size
`w = 64`:

1. **`guardAdv` and `probeBad` (§1)**:
   * `guardAdv d Q_in oa fuel` truncates `oa : OracleComp (unifSpec + G) α` to `pure d` whenever
     `fuel = 0` or a game query `.inr t` violates `Q_in t`, satisfying `IsQueryBoundP · fuel` and
     `AllGameQueries Q_in ·` unconditionally, and coinciding syntactically with `oa` whenever `oa`
     already satisfies both bounds (`guardAdv_eq_self`).
   * `probeBad Q_in oa fuel` runs identically to `guardAdv` up to the first `¬ Q_in t` query while
     `fuel > 0`, returning `true` there and `false` otherwise (`IsQueryBoundP · fuel` and
     `AllGameQueries Q_in ·` unconditionally; `false`-supported on valid `oa`).
2. **`DslRedWFit` and pure-DSL `dslLoopImpl` congruence (§2)**:
   * When `R.init` and `R.impl` (`handlerImpl R.handle`) emit `WF_G` answers along `≤ qF` valid
     `Q_in` queries against any `ImplWFit WF_W` target challenger (`DslRedWFit`), `AdvEqW WF_G X X'`
     applied to a single stateful `G`-challenger `dslLoopImpl` yields **both**
     `AdvEqW WF_W (R.eval (fun _ => guardAdv false Q_in X qF) ()) (R.eval (fun _ => X') ())` **and**
     zero probability (`(true, _) ∉ support`) of `probeBad Q_in X qF` outputting `true` against `R`.
3. **RAM-side `runRAMHandleLoop` agreement & `compileSessAdv_congrW` / `compileFig8Adv_congrW` (§3)**:
   * Transfers `false`-only support of `probeBad Q_in X qF` from `R` to `T_re`'s
     `initP >>= runRAMHandleLoop` via `phaseOK_coup` + `phaseOKG_coup` + `run_eq_of_implA_q` +
     `simulateQ_capQ_eq_of_simBound` + `eval_reSampR`, concluding syntactic equality of
     `runAdv … X` and `runAdv … (guardAdv false Q_in X qF)` under `chal`, and chaining
     `runAdv X = runAdv Y =_W R(Y) =_W R(X') =_W runAdv X'`.
4. **`OuterDFCongrWHoles` & `outerDF_congrW_clamped` (§4)**:
   * Bundles all 10 `OuterDF` fields of `MapsCongr.SessCongrW` on `v1SessionRedsHaltedClamped` with
     zero `hcost` or `qOut` obligations.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes Fig8AdvDF SessAdv SessionCostedReductions ratchetCostBudgetN
  sessionCostedReductionsBounded v1SessionRedsHaltedClamped v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.RAM (CkaG Fig8DFG FsG PrngG SessPrimArgs advCls advDflt advWire gameOf
  runAdv)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec GameWireCodec OracleRAMTransducer RAMMacros RAMProgram RAMSnapshot
  RAMWordWindow TransducerWireSpec WireCodec capDec evalRAMPhase runRAMHandleLoop stepFuel)
open ReductionDsl (AtomicBaseUnif Comp CostedReduction Expr GameCodec Iface Ops Sig Ty
  atomicBaseSamplers atomicFig8Ops atomicSessionOps atomicSig handlerImpl unifSamplers)
open SessionPrim (SessPrimQuery sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij simulateQ_liftRed_eval)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInSInvQ
  GuardedQueriesWithin PhaseOKG RedHolesRB answersInSInvQ_comp_wireBridge
  compileRedB phaseOKG_coup phaseOKG_of_genOKC run_eq_of_implA_q wireEval_queriesWithin
  wireHandlerImpl_reach_and_queries_qIn)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred numRegs wireBridge wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS eval_reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup liftImpl optionT_lift_inj
  runRAMHandleLoop_inl runRAMHandleLoop_inr simulateQ_liftImpl simulateQ_wireHandlerImpl
  stepFuel_nil_of wireHandlerImpl)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Compile.WireBridge (wireBridge_sound)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (capChalS run_simulateQ_capQ)
open Computational.Proofs.WordRAM.Form1.ModelRunSim (SimBound cntSim isQueryBoundP_bind_congr_of_imp
  isQueryBoundP_of_bind_mem_support run_simulateQ_cntSim_query_bind simBound_of_isQueryBoundP
  simulateQ_capQ_eq_of_simBound wQ)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps)
open Computational.Proofs.WordRAM.Session.Fig8Compile (CoinPathSub OuterDFRedParams SessRedParams
  ansOK_sessPt_simAdv coinPathSub_simAdv_reSampR compileFig8Adv compileOuterDF compileRedB_reSampR
  compileSessAdv deqS_simAdv_of_deqS fig8ToSessOps fig8ToSessOps_totalCost
  inlOpsC_eval inlOpsRed liftSessBaseRed liftSessBaseRed_eval ptStbl reSampEC
  runAdv_sessBaseCompileB_advEqW sessBaseIface sessPtWireBij sessReSampFn sessReSampWireBij
  sessReSamp_bridgeCompat withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (outerDFQOutBounds_of_bounded)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (OuterDFUnliftSimHoles
  SessAdvUnliftSimHoles compileSessAdv_runAdv_unlift reSamp_liftSessBase_prim_queryBound_unlift)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaTarget_fwdU ckaWireBij fig8SmDFWireBij
  fig8SmDF_fwdU fsaeadHeaderWireBij fsaeadHeader_fwdU prngTarget_fwdU prngWireBij)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (compileJ_eval_wire)
open Computational.Proofs.WordRAM.Session.LinkInst (SessionFamilyParams compileSessionReds
  pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (OuterDFCongrW)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW Classes ImplWFit WFits advCoin
  advEqW_true_iff)

namespace Computational.Proofs.WordRAM.Session.OuterDFCongrW

/-! ## 1. Query-and-fuel filter `guardAdv` and bad-query detector `probeBad` -/

section GuardProbe

private theorem uniformFin_bind_const {β : Type} (u : ℕ) (y : β) :
    (($[0..u] : ProbComp (Fin (u + 1))) >>= fun _ => (pure y : ProbComp β)) =ᵈ (pure y : ProbComp β) := by
  let : MeasurableSpace β := ⊤
  exact evalDistEq_iff_evalDist_eq.mpr (OracleComp.evalDist_bind_const _ _)

open Classical in
/-- Generic query-and-fuel filter on `OracleComp (unifSpec + G) α`: maps pure returns via
`onPure`, truncates to `onZero` at `fuel = 0`, and truncates to `onBad` on a query violating `Q_in`. -/
noncomputable abbrev filterAdv {κ α β : Type} {G : OracleSpec κ}
    (onPure : α → β) (onZero onBad : β) (Q_in : G.Domain → Prop)
    (oa : OracleComp (unifSpec + G) α) : ℕ → OracleComp (unifSpec + G) β :=
  OracleComp.construct (C := fun _ => ℕ → OracleComp (unifSpec + G) β)
    (fun a _ => pure (onPure a)) (fun q _ rec fuel =>
      match q with
      | .inl u => (query (spec := unifSpec + G) (.inl u) :
          OracleComp (unifSpec + G) (unifSpec.Range u)) >>= fun v => rec v fuel
      | .inr t => match fuel with
        | 0 => pure onZero
        | fuel' + 1 =>
            if Q_in t then (query (spec := unifSpec + G) (.inr t) :
              OracleComp (unifSpec + G) (G.Range t)) >>= fun y => rec y fuel'
            else pure onBad)
    oa

open Classical in
/-- Truncate `oa` to `pure d` whenever `fuel = 0` or a game query `.inr t` violates `Q_in t`. -/
@[expose] noncomputable def guardAdv {κ α : Type} {G : OracleSpec κ}
    (d : α) (Q_in : G.Domain → Prop) (oa : OracleComp (unifSpec + G) α) :
    ℕ → OracleComp (unifSpec + G) α :=
  filterAdv id d d Q_in oa

open Classical in
/-- Detect whether `oa` issues a game query `.inr t` violating `Q_in t` while `fuel > 0`
(or reaches `fuel = 0` on a game query when `onZero = true`), stopping immediately before any
invalid query. -/
@[expose] noncomputable def probeBadG {κ α : Type} {G : OracleSpec κ}
    (onZero : Bool) (Q_in : G.Domain → Prop) (oa : OracleComp (unifSpec + G) α) :
    ℕ → OracleComp (unifSpec + G) Bool :=
  filterAdv (fun _ => false) onZero true Q_in oa

/-- RAM-loop bad-query detector (`onZero = false`, since `runRAMHandleLoop` halts at `fuel = 0`). -/
noncomputable abbrev probeBad {κ α : Type} {G : OracleSpec κ}
    (Q_in : G.Domain → Prop) (oa : OracleComp (unifSpec + G) α) : ℕ → OracleComp (unifSpec + G) Bool :=
  probeBadG false Q_in oa

open Classical in
private theorem filterAdv_inl {κ α β : Type} {G : OracleSpec κ}
    (onPure : α → β) (onZero onBad : β) (Q_in : G.Domain → Prop) (u : ℕ)
    (k : (unifSpec + G).Range (.inl u) → OracleComp (unifSpec + G) α) (fuel : ℕ) :
    filterAdv onPure onZero onBad Q_in (liftM ((unifSpec + G).query (.inl u)) >>= k) fuel =
      ((query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) (unifSpec.Range u)) >>=
        fun v => filterAdv onPure onZero onBad Q_in (k v) fuel) := by
  dsimp only [filterAdv]; rw [construct_query_bind]

open Classical in
private theorem filterAdv_inr_succ {κ α β : Type} {G : OracleSpec κ}
    (onPure : α → β) (onZero onBad : β) (Q_in : G.Domain → Prop) (t : G.Domain)
    (k : (unifSpec + G).Range (.inr t) → OracleComp (unifSpec + G) α) (fuel' : ℕ) :
    filterAdv onPure onZero onBad Q_in (liftM ((unifSpec + G).query (.inr t)) >>= k) (fuel' + 1) =
      if Q_in t then
        (query (spec := unifSpec + G) (.inr t) : OracleComp (unifSpec + G) (G.Range t)) >>=
          fun y => filterAdv onPure onZero onBad Q_in (k y) fuel'
      else pure onBad := by
  dsimp only [filterAdv]; rw [construct_query_bind]

open Classical in
private theorem isQueryBoundP_filterAdv {κ α β : Type} {G : OracleSpec κ}
    (onPure : α → β) (onZero onBad : β) (Q_in : G.Domain → Prop) (oa : OracleComp (unifSpec + G) α) :
    ∀ fuel : ℕ, IsQueryBoundP (filterAdv onPure onZero onBad Q_in oa fuel) (fun q => q.isRight = true) fuel := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; simp [filterAdv]
  | query_bind q _ ih =>
    intro fuel; rcases q with u | t
    · rw [filterAdv_inl]
      change IsQueryBoundP (liftM ((unifSpec + G).query (.inl u)) >>= _) _ fuel
      rw [isQueryBoundP_query_bind_iff]; exact ⟨by simp, fun v => by simpa using ih v fuel⟩
    · cases fuel with
      | zero => simp [filterAdv]
      | succ fuel' =>
        rw [filterAdv_inr_succ]; split_ifs with hQt
        · change IsQueryBoundP (liftM ((unifSpec + G).query (.inr t)) >>= _) _ (fuel' + 1)
          rw [isQueryBoundP_query_bind_iff]; exact ⟨by simp, fun y => by simpa using ih y fuel'⟩
        · simp

open Classical in
private theorem allGameQueries_filterAdv {κ α β : Type} {G : OracleSpec κ}
    (onPure : α → β) (onZero onBad : β) (Q_in : G.Domain → Prop) (oa : OracleComp (unifSpec + G) α) :
    ∀ fuel : ℕ, AllGameQueries Q_in (filterAdv onPure onZero onBad Q_in oa fuel) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; simp [filterAdv, AllGameQueries]
  | query_bind q _ ih =>
    intro fuel; rcases q with u | t
    · rw [filterAdv_inl]
      change AllGameQueries Q_in (liftM ((unifSpec + G).query (.inl u)) >>= _)
      simp only [AllGameQueries, construct_query_bind]; exact fun v => ih v fuel
    · cases fuel with
      | zero => simp [filterAdv, AllGameQueries]
      | succ fuel' =>
        rw [filterAdv_inr_succ]; split_ifs with hQt
        · change AllGameQueries Q_in (liftM ((unifSpec + G).query (.inr t)) >>= _)
          simp only [AllGameQueries, construct_query_bind]; exact ⟨hQt, fun y => ih y fuel'⟩
        · simp [AllGameQueries]

open Classical in
theorem isQueryBoundP_guardAdv {κ α : Type} {G : OracleSpec κ}
    (d : α) (Q_in : G.Domain → Prop) (oa : OracleComp (unifSpec + G) α) :
    ∀ fuel : ℕ, IsQueryBoundP (guardAdv d Q_in oa fuel) (fun q => q.isRight = true) fuel :=
  isQueryBoundP_filterAdv id d d Q_in oa

open Classical in
theorem allGameQueries_guardAdv {κ α : Type} {G : OracleSpec κ}
    (d : α) (Q_in : G.Domain → Prop) (oa : OracleComp (unifSpec + G) α) :
    ∀ fuel : ℕ, AllGameQueries Q_in (guardAdv d Q_in oa fuel) :=
  allGameQueries_filterAdv id d d Q_in oa

open Classical in
theorem isQueryBoundP_probeBadG {κ α : Type} {G : OracleSpec κ}
    (onZero : Bool) (Q_in : G.Domain → Prop) (oa : OracleComp (unifSpec + G) α) :
    ∀ fuel : ℕ, IsQueryBoundP (probeBadG onZero Q_in oa fuel) (fun q => q.isRight = true) fuel :=
  isQueryBoundP_filterAdv (fun _ => false) onZero true Q_in oa

theorem isQueryBoundP_probeBad {κ α : Type} {G : OracleSpec κ}
    (Q_in : G.Domain → Prop) (oa : OracleComp (unifSpec + G) α) :
    ∀ fuel : ℕ, IsQueryBoundP (probeBad Q_in oa fuel) (fun q => q.isRight = true) fuel :=
  isQueryBoundP_probeBadG false Q_in oa

open Classical in
theorem allGameQueries_probeBadG {κ α : Type} {G : OracleSpec κ}
    (onZero : Bool) (Q_in : G.Domain → Prop) (oa : OracleComp (unifSpec + G) α) :
    ∀ fuel : ℕ, AllGameQueries Q_in (probeBadG onZero Q_in oa fuel) :=
  allGameQueries_filterAdv (fun _ => false) onZero true Q_in oa

theorem allGameQueries_probeBad {κ α : Type} {G : OracleSpec κ}
    (Q_in : G.Domain → Prop) (oa : OracleComp (unifSpec + G) α) :
    ∀ fuel : ℕ, AllGameQueries Q_in (probeBad Q_in oa fuel) :=
  allGameQueries_probeBadG false Q_in oa

open Classical in
theorem guardAdv_eq_self {κ α : Type} {G : OracleSpec κ}
    (d : α) {Q_in : G.Domain → Prop} {oa : OracleComp (unifSpec + G) α} {fuel : ℕ}
    (hb : IsQueryBoundP oa (fun q => q.isRight = true) fuel) (hG : AllGameQueries Q_in oa) :
    guardAdv d Q_in oa fuel = oa := by
  induction oa using OracleComp.inductionOn generalizing fuel with
  | pure _ => simp [guardAdv]
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hb
    simp only [AllGameQueries, construct_query_bind] at hG
    rcases q with u | t
    · rw [guardAdv, filterAdv_inl]; exact bind_congr fun v => ih v (by simpa using hb.2 v) (hG v)
    · obtain ⟨fuel', rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by simp at hb; omega⟩
      rw [guardAdv, filterAdv_inr_succ]; simp only [hG.1, ↓reduceIte]
      exact bind_congr fun y => ih y (by simpa using hb.2 y) (hG.2 y)

open Classical in
theorem probeBadG_support_false {κ α σ : Type} {G : OracleSpec κ}
    (onZero : Bool) {Q_in : G.Domain → Prop} {oa : OracleComp (unifSpec + G) α} {fuel : ℕ}
    (hb : IsQueryBoundP oa (fun q => q.isRight = true) fuel) (hG : AllGameQueries Q_in oa)
    (step : QueryImpl (unifSpec + G) (StateT σ ProbComp)) (s : σ)
    {p : Bool × σ} (hp : p ∈ support ((simulateQ step (probeBadG onZero Q_in oa fuel)).run s)) : p.1 = false := by
  induction oa using OracleComp.inductionOn generalizing fuel s p with
  | pure _ => rcases p with ⟨_, _⟩; supp_solve [probeBadG, filterAdv, construct_pure]
  | query_bind q mx ih =>
    rw [isQueryBoundP_query_bind_iff] at hb; simp only [AllGameQueries, construct_query_bind] at hG
    rcases q with u | t
    · rw [probeBadG, filterAdv_inl] at hp; supp_norm
      rename_i v s' _ hp'; exact ih v (by simpa using hb.2 v) (hG v) s' hp'
    · obtain ⟨fuel', rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by simp at hb; omega⟩
      rw [probeBadG, filterAdv_inr_succ] at hp; simp only [hG.1, ↓reduceIte] at hp; supp_norm
      rename_i _ hG' v s' _ hp'; exact ih v (by simpa using hb.2 v) (hG' v) s' hp'

theorem allGameQueries_mono {κ α : Type} {G : OracleSpec κ} {P Q : G.Domain → Prop} (h : ∀ t, P t → Q t)
    {oa : OracleComp (unifSpec + G) α} (hp : AllGameQueries P oa) : AllGameQueries Q oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllGameQueries]
  | query_bind q _ ih =>
    simp only [AllGameQueries, construct_query_bind] at hp ⊢
    rcases q with u | t
    · exact fun v => ih v (hp v)
    · exact ⟨h t hp.1, fun y => ih y (hp.2 y)⟩

theorem allGameQueries_and {κ α : Type} {G : OracleSpec κ}
    {P Q : G.Domain → Prop} {oa : OracleComp (unifSpec + G) α}
    (hp : AllGameQueries P oa) (hq : AllGameQueries Q oa) : AllGameQueries (fun t => P t ∧ Q t) oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [AllGameQueries]
  | query_bind q _ ih =>
    simp only [AllGameQueries, construct_query_bind] at hp hq ⊢
    rcases q with u | t
    · exact fun v => ih v (hp v) (hq v)
    · exact ⟨⟨hp.1, hq.1⟩, fun y => ih y (hp.2 y) (hq.2 y)⟩

end GuardProbe

/-! ## 2. Pure-DSL `DslRedWFit` and stateful `dslLoopImpl` congruence -/

section DslCongr

/-- Semantic answer-fit invariant of a 1-stage `CostedReduction` `R` under `ImplWFit WF_W`:
along up to `qF` valid game queries (`Q_in`), `R.init` and `R.impl` (`handlerImpl R.handle`)
only ever reply to the source adversary with answers in `WF_G` (and `default` lies in `WF_G`). -/
structure DslRedWFit {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ}
    [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)} {Cd : GameCodec S G}
    (WF_W : ∀ t : W.Domain, W.Range t → Prop) (WF_G : ∀ t : G.Domain, G.Range t → Prop)
    (Q_in : G.Domain → Prop) (qF : ℕ) (R : CostedReduction O I G Cd .unit .unit .bool .bool) : Prop where
  default_fit : ∀ t : G.Domain, WF_G t default
  step_fit :
    ∀ {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop},
      ImplWFit WF_W impl Inv →
      ∃ InvR : ℕ → R.σ.denote → σ → Prop,
        (∀ k u sR s q, InvR k sR s → Inv s →
          q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl u)))).run s) →
            InvR k sR q.2) ∧
        (∀ s₀, Inv s₀ → ∀ p ∈ support ((simulateQ impl (R.init.eval (.cons () .nil))).run s₀),
            InvR qF p.1.2 p.2 ∧ Inv p.2) ∧
        (∀ k, k < qF → ∀ t, Q_in t → ∀ sR s, InvR (k + 1) sR s → Inv s →
          ∀ q ∈ support ((simulateQ impl ((R.impl (.inr t)).run sR)).run s),
            WF_G t q.1.1 ∧ InvR k q.1.2 q.2 ∧ Inv q.2)

/-- Convenient constructor for `DslRedWFit` when the reduction invariant `InvR : ℕ → R.σ.denote → Prop`
depends only on `(k, sR)` (coin preservation follows automatically from `hFit.coin_inv`). -/
theorem DslRedWFit.of_stateInv {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)} {Cd : GameCodec S G}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ} {R : CostedReduction O I G Cd .unit .unit .bool .bool}
    (hdflt : ∀ t : G.Domain, WF_G t default) (InvR : ℕ → R.σ.denote → Prop)
    (hInit : ∀ {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop},
      ImplWFit WF_W impl Inv → ∀ s₀, Inv s₀ →
        ∀ p ∈ support ((simulateQ impl (R.init.eval (.cons () .nil))).run s₀),
          InvR qF p.1.2 ∧ Inv p.2)
    (hStep : ∀ {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop},
      ImplWFit WF_W impl Inv →
        ∀ k, k < qF → ∀ t, Q_in t → ∀ sR s, InvR (k + 1) sR → Inv s →
          ∀ q ∈ support ((simulateQ impl ((R.impl (.inr t)).run sR)).run s),
            WF_G t q.1.1 ∧ InvR k q.1.2 ∧ Inv q.2) :
    DslRedWFit WF_W WF_G Q_in qF R where
  default_fit := hdflt
  step_fit hFit :=
    ⟨fun k sR _ => InvR k sR, fun _ _ _ _ _ h _ _ => h, fun s₀ hs₀ p hp => hInit hFit s₀ hs₀ p hp,
     fun k hk t ht sR s hsR hs q hq => hStep hFit k hk t ht sR s hsR hs q hq⟩

/-- Contravariant monotonicity of `DslRedWFit` in the input query predicate `Q_in`. -/
theorem DslRedWFit.mono_qIn {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)} {Cd : GameCodec S G}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q₁ Q₂ : G.Domain → Prop} {qF : ℕ} {R : CostedReduction O I G Cd .unit .unit .bool .bool}
    (himp : ∀ t, Q₁ t → Q₂ t) (h : DslRedWFit WF_W WF_G Q₂ qF R) : DslRedWFit WF_W WF_G Q₁ qF R where
  default_fit := h.default_fit
  step_fit hFit := by
    obtain ⟨InvR, hCoin, hInit, hStep⟩ := h.step_fit hFit
    exact ⟨InvR, hCoin, hInit, fun k hk t ht => hStep k hk t (himp t ht)⟩

/-- `fig8ToSessOps` preserves `DslRedWFit` identically because `.init.eval` and `.impl` coincide. -/
theorem dslRedWFit_fig8ToSessOps {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}
    (K : MlKem) (decT : PublicKey → Option Pt)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ}
    {R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd .unit .unit .bool .bool}
    (h : DslRedWFit WF_W WF_G Q_in qF R₀) : DslRedWFit WF_W WF_G Q_in qF (fig8ToSessOps K decT R₀) where
  default_fit := h.default_fit
  step_fit hFit := by
    obtain ⟨InvR, hCoin, hInit, hStep⟩ := h.step_fit hFit
    have hInitEq : (fig8ToSessOps K decT R₀).init.eval (.cons () .nil) = R₀.init.eval (.cons () .nil) := by
      simp [fig8ToSessOps, Fig8Compile.inlOpsRed, Fig8Compile.inlOpsC_eval]
    have hImplEq : ∀ t sR, ((fig8ToSessOps K decT R₀).impl (.inr t)).run sR = (R₀.impl (.inr t)).run sR := fun t sR => by
      simp [CostedReduction.impl, handlerImpl, fig8ToSessOps, Fig8Compile.inlOpsRed, Fig8Compile.inlOpsC_eval]
    refine ⟨InvR, hCoin, fun s₀ hs₀ p hp => ?_, fun k hk t ht sR s hsR hs q hq => ?_⟩
    · rw [hInitEq] at hp; exact hInit s₀ hs₀ p hp
    · rw [hImplEq t sR] at hq; exact hStep k hk t ht sR s hsR hs q hq

private inductive DslState (σR σ : Type) : Type
  | halted (overFuel : Bool) (bad : Bool) (b : Bool) (sR : σR) (s : σ)
  | live (fuel : ℕ) (sR : σR) (s : σ)

private def dslExtGuard {σR σ : Type} : Bool × DslState σR σ → (Bool × σR) × σ
  | (_, .halted _ _ b sR s) => ((b, sR), s)
  | (a, .live _ sR s) => ((a, sR), s)

private def dslExtBad {σR σ : Type} (onZero : Bool) : Bool × DslState σR σ → Bool × (σR × σ)
  | (_, .halted overFuel bad _ sR s) => ((if onZero then overFuel || bad else bad), (sR, s))
  | (_, .live _ sR s) => (false, (sR, s))

section DslPriv

variable {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW} {G : OracleSpec κ}
  [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)} {Cd : GameCodec S G}

open Classical in
private noncomputable def dslLoopImpl (Q_in : G.Domain → Prop)
    (R : CostedReduction O I G Cd .unit .unit .bool .bool)
    {σ : Type} (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)) :
    QueryImpl (unifSpec + G) (StateT (DslState R.σ.denote σ) ProbComp)
  | .inl u => fun
      | .halted overFuel bad b sR s =>
          (fun v => (v, .halted overFuel bad b sR s)) <$> ($[0..u] : ProbComp (Fin (u + 1)))
      | .live fuel sR s =>
          (fun p => (p.1, .live fuel sR p.2)) <$> (simulateQ impl (advCoin W u)).run s
  | .inr t => fun
      | .halted overFuel bad b sR s => pure (default, .halted overFuel bad b sR s)
      | .live 0 sR s => pure (default, .halted true false false sR s)
      | .live (fuel' + 1) sR s =>
          if Q_in t then
            (fun p => (p.1.1, .live fuel' p.1.2 p.2)) <$> (simulateQ impl ((R.impl (.inr t)).run sR)).run s
          else pure (default, .halted false true false sR s)

private theorem coinUnif_dslLoopImpl (Q_in : G.Domain → Prop)
    (R : CostedReduction O I G Cd .unit .unit .bool .bool)
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} (hc : CoinUnif (advCoin W) impl) :
    CoinUnif (advCoin G) (dslLoopImpl Q_in R impl) := fun n st => by
  rw [show advCoin G n = liftM ((unifSpec + G).query (.inl n)) from rfl, simulateQ_spec_query]
  rcases st with ⟨overFuel, bad, b, sR, s⟩ | ⟨fuel, sR, s⟩
  · exact EvalDistEq.rfl
  · change ((fun p => (p.1, DslState.live fuel sR p.2)) <$> (simulateQ impl (advCoin W n)).run s) =ᵈ
      ((fun u => (u, DslState.live fuel sR s)) <$> $[0..n])
    simpa [Functor.map_map] using (hc n s).map (fun p => (p.1, DslState.live fuel sR p.2))

open Classical in
private theorem implWFit_dslLoopImpl
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ} {R : CostedReduction O I G Cd .unit .unit .bool .bool}
    (hdflt : ∀ t : G.Domain, WF_G t default)
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WF_W impl Inv) (InvR : ℕ → R.σ.denote → σ → Prop)
    (hCoin : ∀ k u sR s q, InvR k sR s → Inv s →
      q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl u)))).run s) → InvR k sR q.2)
    (hStep : ∀ k, k < qF → ∀ t, Q_in t → ∀ sR s, InvR (k + 1) sR s → Inv s →
      ∀ q ∈ support ((simulateQ impl ((R.impl (.inr t)).run sR)).run s),
        WF_G t q.1.1 ∧ InvR k q.1.2 q.2 ∧ Inv q.2) :
    ImplWFit WF_G (dslLoopImpl Q_in R impl) (fun
      | .halted _ _ _ _ _ => True
      | .live fuel sR s => fuel ≤ qF ∧ InvR fuel sR s ∧ Inv s) where
  coin_inv u st hst p hp := by
    rcases st with ⟨overFuel, bad, b, sR, s⟩ | ⟨fuel, sR, s⟩ <;> rcases p with ⟨p1, p2⟩
    · change _ ∈ support ((fun v => (v, DslState.halted overFuel bad b sR s)) <$> $[0..u]) at hp
      supp_solve
    · obtain ⟨hfl, hIR, hInvF⟩ := hst
      change _ ∈ support ((fun q => (q.1, DslState.live fuel sR q.2)) <$>
        (simulateQ impl (advCoin W u)).run s) at hp
      supp_norm; rename_i a b hq
      have hq' : (a, b) ∈ support ((impl (.inl u)).run s) := by
        simpa [advCoin, simulateQ_spec_query] using hq
      exact ⟨hfl, hCoin fuel u sR s (a, b) hIR hInvF hq', hFit.coin_inv u s hInvF (a, b) hq'⟩
  chal_fit t st hst p hp := by
    rcases st with ⟨overFuel, bad, b, sR, s⟩ | ⟨fuel, sR, s⟩ <;> rcases p with ⟨p1, p2⟩
    · change _ ∈ support (pure (default, DslState.halted overFuel bad b sR s)) at hp; supp_solve
    · cases fuel with
      | zero => change _ ∈ support (pure (default, DslState.halted true false false sR s)) at hp; supp_solve
      | succ fuel' =>
        obtain ⟨hfl, hIR0, hInv0⟩ := hst
        change _ ∈ support (if Q_in t then
            (fun q => (q.1.1, DslState.live fuel' q.1.2 q.2)) <$> (simulateQ impl ((R.impl (.inr t)).run sR)).run s
          else pure (default, DslState.halted false true false sR s)) at hp
        split_ifs at hp with hQt
        · supp_norm; rename_i _ _ _ hq
          obtain ⟨hwf, hIR, hI⟩ := hStep fuel' (by omega) t hQt sR s hIR0 hInv0 _ hq
          exact ⟨hwf, by omega, hIR, hI⟩
        · supp_solve

private theorem dslLoopImpl_halted_ext (Q_in : G.Domain → Prop)
    (R : CostedReduction O I G Cd .unit .unit .bool .bool)
    {σ γ : Type} (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp))
    (ext : Bool × DslState R.σ.denote σ → γ)
    (overFuel bad b : Bool) (sR : R.σ.denote) (s : σ) (c : γ)
    (hExt : ∀ a, ext (a, .halted overFuel bad b sR s) = c)
    (oa : OracleComp (unifSpec + G) Bool) :
    ext <$> (simulateQ (dslLoopImpl Q_in R impl) oa).run (.halted overFuel bad b sR s) =ᵈ
      (pure c : ProbComp γ) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    change ext <$> (pure (a, DslState.halted overFuel bad b sR s) : ProbComp _) =ᵈ _
    simp [hExt]
  | query_bind q k ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    rcases q with u | t
    · change ext <$> (((fun v => (v, DslState.halted overFuel bad b sR s)) <$> $[0..u]) >>=
          fun p => (simulateQ (dslLoopImpl Q_in R impl) (k p.1)).run p.2) =ᵈ _
      rw [bind_map_left, map_bind]
      exact (EvalDistEq.rfl.bind fun v => ih v).trans (uniformFin_bind_const u c)
    · change ext <$> ((pure (default, DslState.halted overFuel bad b sR s) : ProbComp _) >>=
          fun p => (simulateQ (dslLoopImpl Q_in R impl) (k p.1)).run p.2) =ᵈ _
      rw [pure_bind]; exact ih default

open Classical in
private theorem dslLoopImpl_live_filter
    (hIU : ∀ u, I.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (Q_in : G.Domain → Prop) (R : CostedReduction O I G Cd .unit .unit .bool .bool)
    {σ γ : Type} (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp))
    (ext : Bool × DslState R.σ.denote σ → γ) (post : (Bool × R.σ.denote) × σ → γ)
    (onPure : Bool → Bool) (onZero onBad : Bool)
    (hLive : ∀ a fuel sR s, ext (a, .live fuel sR s) = post ((onPure a, sR), s))
    (hZero : ∀ a sR s, ext (a, .halted true false false sR s) = post ((onZero, sR), s))
    (hBad : ∀ a sR s, ext (a, .halted false true false sR s) = post ((onBad, sR), s))
    (oa : OracleComp (unifSpec + G) Bool) (fuel : ℕ) (sR : R.σ.denote) (s : σ) :
    ext <$> (simulateQ (dslLoopImpl Q_in R impl) oa).run (.live fuel sR s) =ᵈ
      post <$> (simulateQ impl ((simulateQ R.impl (filterAdv onPure onZero onBad Q_in oa fuel)).run sR)).run s := by
  induction oa using OracleComp.inductionOn generalizing fuel sR s with
  | pure b =>
    change ext <$> (pure (b, DslState.live fuel sR s) : ProbComp _) =ᵈ _
    simp [filterAdv, hLive]
  | query_bind q k ih =>
    rcases q with u | t
    · have hcoin : ((simulateQ R.impl ((query (spec := unifSpec + G) (.inl u) : OracleComp (unifSpec + G) _) >>=
            fun v => filterAdv onPure onZero onBad Q_in (k v) fuel)).run sR) =
          (advCoin W u >>= fun v => (simulateQ R.impl (filterAdv onPure onZero onBad Q_in (k v) fuel)).run sR) := by
        simp [CostedReduction.impl, handlerImpl, StateT.run_bind, StateT.run_lift, hIU u, advCoin]
      rw [filterAdv_inl, hcoin]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
      change ext <$> (((fun p : unifSpec.Range u × σ => (p.1, DslState.live fuel sR p.2)) <$>
            (simulateQ impl (advCoin W u)).run s) >>=
          fun p => (simulateQ (dslLoopImpl Q_in R impl) (k p.1)).run p.2) =ᵈ
        post <$> ((simulateQ impl (advCoin W u)).run s >>= fun p : unifSpec.Range u × σ =>
          (simulateQ impl ((simulateQ R.impl (filterAdv onPure onZero onBad Q_in (k p.1) fuel)).run sR)).run p.2)
      rw [bind_map_left, map_bind, map_bind]
      exact EvalDistEq.rfl.bind fun (p : unifSpec.Range u × σ) => ih p.1 fuel sR p.2
    · cases fuel with
      | zero =>
        simp only [filterAdv, construct_query_bind, simulateQ_pure, StateT.run_pure,
          simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
        change ext <$> ((pure (default, DslState.halted true false false sR s) : ProbComp _) >>=
            fun p => (simulateQ (dslLoopImpl Q_in R impl) (k p.1)).run p.2) =ᵈ
          post <$> pure ((onZero, sR), s)
        rw [pure_bind, map_pure]
        exact dslLoopImpl_halted_ext Q_in R impl ext true false false sR s _ (fun a => hZero a sR s) (k default)
      | succ fuel' =>
        rw [filterAdv_inr_succ]
        split_ifs with hQt
        · have hgame : ((simulateQ R.impl ((query (spec := unifSpec + G) (.inr t) : OracleComp (unifSpec + G) _) >>=
                fun y => filterAdv onPure onZero onBad Q_in (k y) fuel')).run sR) =
              ((R.impl (.inr t)).run sR >>=
                fun p => (simulateQ R.impl (filterAdv onPure onZero onBad Q_in (k p.1) fuel')).run p.2) := by
            simp [StateT.run_bind]
          rw [hgame]; simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
          change ext <$> (((if Q_in t then
                (fun p : (G.Range t × R.σ.denote) × σ => (p.1.1, DslState.live fuel' p.1.2 p.2)) <$>
                  (simulateQ impl ((R.impl (.inr t)).run sR)).run s
              else pure (default, DslState.halted false true false sR s)) : ProbComp _) >>=
              fun p => (simulateQ (dslLoopImpl Q_in R impl) (k p.1)).run p.2) =ᵈ
            post <$> ((simulateQ impl ((R.impl (.inr t)).run sR)).run s >>=
              fun p : (G.Range t × R.σ.denote) × σ =>
                (simulateQ impl ((simulateQ R.impl (filterAdv onPure onZero onBad Q_in (k p.1.1) fuel')).run p.1.2)).run p.2)
          simp only [hQt, ↓reduceIte, bind_map_left, map_bind]
          exact EvalDistEq.rfl.bind fun (p : (G.Range t × R.σ.denote) × σ) => ih p.1.1 fuel' p.1.2 p.2
        · simp only [simulateQ_pure, StateT.run_pure, simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
          change ext <$> (((if Q_in t then
                (fun p : (G.Range t × R.σ.denote) × σ => (p.1.1, DslState.live fuel' p.1.2 p.2)) <$>
                  (simulateQ impl ((R.impl (.inr t)).run sR)).run s
              else pure (default, DslState.halted false true false sR s)) : ProbComp _) >>=
              fun p => (simulateQ (dslLoopImpl Q_in R impl) (k p.1)).run p.2) =ᵈ
            post <$> pure ((onBad, sR), s)
          simp only [hQt, ↓reduceIte, pure_bind, map_pure]
          exact dslLoopImpl_halted_ext Q_in R impl ext false true false sR s _ (fun a => hBad a sR s) (k default)

open Classical in
private theorem dslLoopImpl_live_guard
    (hIU : ∀ u, I.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (Q_in : G.Domain → Prop) (R : CostedReduction O I G Cd .unit .unit .bool .bool)
    {σ : Type} (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + G) Bool) (fuel : ℕ) (sR : R.σ.denote) (s : σ) :
    dslExtGuard <$> (simulateQ (dslLoopImpl Q_in R impl) oa).run (.live fuel sR s) =ᵈ
      (simulateQ impl ((simulateQ R.impl (guardAdv false Q_in oa fuel)).run sR)).run s := by
  dsimp only [guardAdv]
  simpa [id_map] using
    dslLoopImpl_live_filter hIU Q_in R impl dslExtGuard id id false false
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) oa fuel sR s

open Classical in
private theorem dslLoopImpl_live_bad (onZero : Bool)
    (hIU : ∀ u, I.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (Q_in : G.Domain → Prop) (R : CostedReduction O I G Cd .unit .unit .bool .bool)
    {σ : Type} (impl : QueryImpl (unifSpec + W) (StateT σ ProbComp))
    (oa : OracleComp (unifSpec + G) Bool) (fuel : ℕ) (sR : R.σ.denote) (s : σ) :
    dslExtBad onZero <$> (simulateQ (dslLoopImpl Q_in R impl) oa).run (.live fuel sR s) =ᵈ
      (fun p : (Bool × R.σ.denote) × σ => (p.1.1, (p.1.2, p.2))) <$>
        (simulateQ impl ((simulateQ R.impl (probeBadG onZero Q_in oa fuel)).run sR)).run s :=
  dslLoopImpl_live_filter hIU Q_in R impl (dslExtBad onZero) (fun p => (p.1.1, (p.1.2, p.2)))
    (fun _ => false) onZero true (fun _ _ _ _ => rfl)
    (fun _ _ _ => by cases onZero <;> rfl) (fun _ _ _ => by cases onZero <;> rfl) oa fuel sR s

end DslPriv

/-- Parametric pure-DSL `AdvEqW` congruence and `probeBadG onZero` `false`-support from
`DslRedWFit`. -/
theorem dsl_congrW_and_no_badG {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)} {Cd : GameCodec S G}
    (onZero : Bool) (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ} {R : CostedReduction O I G Cd .unit .unit .bool .bool}
    (hFitR : DslRedWFit WF_W WF_G Q_in qF R) {X X' : OracleComp (unifSpec + G) Bool}
    (hqX' : IsQueryBoundP X' (fun q => q.isRight = true) qF) (hGX' : AllGameQueries Q_in X')
    (hXX' : AdvEqW WF_G X X') :
    AdvEqW WF_W (R.eval (fun _ => guardAdv false Q_in X qF) ()) (R.eval (fun _ => X') ()) ∧
    (∀ {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop},
      CoinUnif (advCoin W) impl → ImplWFit WF_W impl Inv → ∀ s₀, Inv s₀ →
        ∀ r ∈ support ((simulateQ impl
          (R.init.eval (.cons () .nil) >>= fun p₀ =>
            Prod.fst <$> (simulateQ R.impl (probeBadG onZero Q_in X qF)).run p₀.2)).run s₀),
          r.1 = false) := by
  have hX'eq : guardAdv false Q_in X' qF = X' := guardAdv_eq_self false hqX' hGX'
  constructor
  · intro σ impl Inv hc hFit s₀ hs₀
    obtain ⟨InvR, hCoin, hInit, hStep⟩ := hFitR.step_fit hFit
    have hDslFit := implWFit_dslLoopImpl hFitR.default_fit hFit InvR hCoin hStep
    have hDslCoin := coinUnif_dslLoopImpl Q_in R hc
    unfold CostedReduction.eval
    simp only [simulateQ_bind, StateT.run_bind]
    let : MeasurableSpace (Bool × σ) := ⊤
    refine evalDistEq_iff_evalDist_eq.mpr (OracleComp.evalDist_bind_congr_of_support _ _ _ fun p₀ hp₀ => ?_)
    obtain ⟨hIR₀, hI₀⟩ := hInit s₀ hs₀ p₀ hp₀
    have hRun := (hXX' _ (dslLoopImpl Q_in R impl) _ hDslCoin hDslFit
      (.live qF p₀.1.2 p₀.2) ⟨le_rfl, hIR₀, hI₀⟩).map dslExtGuard
    have hMid : (simulateQ impl ((simulateQ R.impl (guardAdv false Q_in X qF)).run p₀.1.2)).run p₀.2 =ᵈ
          (simulateQ impl ((simulateQ R.impl X').run p₀.1.2)).run p₀.2 := by
      have hL := dslLoopImpl_live_guard hIU Q_in R impl X qF p₀.1.2 p₀.2
      have hR := dslLoopImpl_live_guard hIU Q_in R impl X' qF p₀.1.2 p₀.2
      rw [hX'eq] at hR; exact hL.symm.trans (hRun.trans hR)
    exact (hMid.bind fun _ => EvalDistEq.rfl).evalDist_eq
  · intro σ impl Inv hc hFit s₀ hs₀ r hr
    obtain ⟨InvR, hCoin, hInit, hStep⟩ := hFitR.step_fit hFit
    have hDslFit := implWFit_dslLoopImpl hFitR.default_fit hFit InvR hCoin hStep
    have hDslCoin := coinUnif_dslLoopImpl Q_in R hc
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hr
    obtain ⟨p₀, hp₀, hr'⟩ := hr
    obtain ⟨hIR₀, hI₀⟩ := hInit s₀ hs₀ p₀ hp₀
    have hRun := (hXX' _ (dslLoopImpl Q_in R impl) _ hDslCoin hDslFit
      (.live qF p₀.1.2 p₀.2) ⟨le_rfl, hIR₀, hI₀⟩).map (dslExtBad onZero)
    have hEqBad := (dslLoopImpl_live_bad onZero hIU Q_in R impl X qF p₀.1.2 p₀.2).symm.trans
      (hRun.trans (dslLoopImpl_live_bad onZero hIU Q_in R impl X' qF p₀.1.2 p₀.2))
    simp only [simulateQ_map, StateT.run_map, support_map] at hr'
    obtain ⟨q, hq, rfl⟩ := hr'
    have hmemL : (q.1.1, (q.1.2, q.2)) ∈ support ((fun p : (Bool × R.σ.denote) × σ => (p.1.1, (p.1.2, p.2))) <$>
          (simulateQ impl ((simulateQ R.impl (probeBadG onZero Q_in X qF)).run p₀.1.2)).run p₀.2) := by
      rw [support_map]; exact ⟨q, hq, rfl⟩
    let : MeasurableSpace (Bool × (R.σ.denote × σ)) := ⊤
    rw [OracleComp.support_eq_of_evalDistEq hEqBad, support_map] at hmemL
    obtain ⟨q', hq', hqq'⟩ := hmemL
    have hfst : q.1.1 = q'.1.1 := ((by simpa using hqq'.symm : q.1.1 = q'.1.1 ∧ q.1.2 = q'.1.2 ∧ q.2 = q'.2)).1
    let stepG : QueryImpl (unifSpec + G) (StateT (R.σ.denote × σ) ProbComp) :=
      fun qy ⟨sR', s'⟩ =>
        (fun p : ((unifSpec + G).Range qy × R.σ.denote) × σ => (p.1.1, (p.1.2, p.2))) <$>
          (simulateQ impl ((R.impl qy).run sR')).run s'
    have hStepEq : ∀ (oa : OracleComp (unifSpec + G) Bool) (sR' : R.σ.denote) (s' : σ),
        (fun p : (Bool × R.σ.denote) × σ => (p.1.1, (p.1.2, p.2))) <$>
          (simulateQ impl ((simulateQ R.impl oa).run sR')).run s' =
        (simulateQ stepG oa).run (sR', s') := fun oa => by
      induction oa using OracleComp.inductionOn with
      | pure _ => intro _ _; simp
      | query_bind qy mx ih =>
        intro sR' s'
        simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, map_bind]
        change _ = (stepG qy (sR', s') >>= fun p => (simulateQ stepG (mx p.1)).run p.2)
        dsimp only [stepG]; rw [bind_map_left]
        exact bind_congr fun p => ih p.1.1 p.1.2 p.2
    have hq'' : (q'.1.1, (q'.1.2, q'.2)) ∈ support
        ((simulateQ stepG (probeBadG onZero Q_in X' qF)).run (p₀.1.2, p₀.2)) := by
      rw [← hStepEq, support_map]; exact ⟨q', hq', rfl⟩
    exact hfst.trans (probeBadG_support_false onZero hqX' hGX' stepG (p₀.1.2, p₀.2) hq'')

/-- Pure-DSL `AdvEqW` congruence (with `guardAdv`) and `probeBad` `false`-support from
`DslRedWFit`. -/
theorem dsl_congrW_and_no_bad {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)} {Cd : GameCodec S G}
    (hIU : ∀ u, I.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ} {R : CostedReduction O I G Cd .unit .unit .bool .bool}
    (hFitR : DslRedWFit WF_W WF_G Q_in qF R) {X X' : OracleComp (unifSpec + G) Bool}
    (hqX' : IsQueryBoundP X' (fun q => q.isRight = true) qF) (hGX' : AllGameQueries Q_in X')
    (hXX' : AdvEqW WF_G X X') :
    AdvEqW WF_W (R.eval (fun _ => guardAdv false Q_in X qF) ()) (R.eval (fun _ => X') ()) ∧
    (∀ {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop},
      CoinUnif (advCoin W) impl → ImplWFit WF_W impl Inv → ∀ s₀, Inv s₀ →
        ∀ r ∈ support ((simulateQ impl
          (R.init.eval (.cons () .nil) >>= fun p₀ =>
            Prod.fst <$> (simulateQ R.impl (probeBad Q_in X qF)).run p₀.2)).run s₀),
          r.1 = false) :=
  dsl_congrW_and_no_badG false hIU hFitR hqX' hGX' hXX'

open Classical in
private theorem loop_eq_guardAdv_of_no_bad {κ σ₁ σ₂ : Type} {G : OracleSpec κ}
    (onZero : Bool) (Q_in : G.Domain → Prop)
    (run : OracleComp (unifSpec + G) Bool → ℕ → σ₁ → σ₂ → ProbComp ((Bool × σ₁) × σ₂))
    (hPure : ∀ b fuel s₁ s₂, run (pure b) fuel s₁ s₂ = pure ((b, s₁), s₂))
    (hZero : onZero = false → ∀ (t : G.Domain) (k : G.Range t → OracleComp (unifSpec + G) Bool) s₁ s₂,
      run (liftM ((unifSpec + G).query (.inr t)) >>= k) 0 s₁ s₂ = run (pure false) 0 s₁ s₂)
    (hInl : ∀ (u : ℕ), ∃ (step : σ₁ → σ₂ → ProbComp ((unifSpec.Range u × σ₁) × σ₂)),
      ∀ k fuel s₁ s₂, run (liftM ((unifSpec + G).query (.inl u)) >>= k) fuel s₁ s₂ =
        step s₁ s₂ >>= fun p => run (k p.1.1) fuel p.1.2 p.2)
    (hInr : ∀ (t : G.Domain), ∃ (step : σ₁ → σ₂ → ProbComp ((G.Range t × σ₁) × σ₂)),
      ∀ k fuel' s₁ s₂, run (liftM ((unifSpec + G).query (.inr t)) >>= k) (fuel' + 1) s₁ s₂ =
        step s₁ s₂ >>= fun p => run (k p.1.1) fuel' p.1.2 p.2)
    (oa : OracleComp (unifSpec + G) Bool) :
    ∀ (fuel : ℕ) (s₁ : σ₁) (s₂ : σ₂),
      (∀ r' ∈ support ((fun p : (Bool × σ₁) × σ₂ => (p.1.1, p.2)) <$>
          run (probeBadG onZero Q_in oa fuel) fuel s₁ s₂), r'.1 = false) →
      run oa fuel s₁ s₂ = run (guardAdv false Q_in oa fuel) fuel s₁ s₂ := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; rfl
  | query_bind q k ih =>
    intro fuel s₁ s₂ hno
    rcases q with u | t
    · obtain ⟨step, hStep⟩ := hInl u
      rw [guardAdv, filterAdv_inl]; erw [hStep, hStep]
      refine bind_congr_of_forall_mem_support _ fun p hp => ih p.1.1 fuel p.1.2 p.2 fun r' hr' =>
        hno r' (by rw [probeBadG, filterAdv_inl]; erw [hStep]; rw [map_bind, mem_support_bind_iff]; exact ⟨p, hp, hr'⟩)
    · cases fuel with
      | zero =>
        cases onZero
        · exact hZero rfl t k s₁ s₂
        · exact Bool.noConfusion (hno (true, s₂) (by
            rw [probeBadG, filterAdv, construct_query_bind, hPure]; supp_solve))
      | succ fuel' =>
        by_cases hQt : Q_in t
        · obtain ⟨step, hStep⟩ := hInr t
          rw [guardAdv, filterAdv_inr_succ]; simp only [hQt, ↓reduceIte]; erw [hStep, hStep]
          refine bind_congr_of_forall_mem_support _ fun p hp => ih p.1.1 fuel' p.1.2 p.2 fun r' hr' =>
            hno r' (by rw [probeBadG, filterAdv_inr_succ]; simp only [hQt, ↓reduceIte]; erw [hStep]; rw [map_bind, mem_support_bind_iff]; exact ⟨p, hp, hr'⟩)
        · exact Bool.noConfusion (hno (true, s₂) (by
            rw [probeBadG, filterAdv_inr_succ]; simp only [hQt, ↓reduceIte]; rw [hPure]; supp_solve))

/-- **Public pure-DSL `AdvEqW` congruence from `DslRedWFit` (unguarded LHS `X`):**
for any 1-stage `CostedReduction` `R` satisfying `DslRedWFit WF_W WF_G Q_in qF R`, if `X'` makes at
most `qF` game queries all in `Q_in` and `AdvEqW WF_G X X'`, then
`AdvEqW WF_W (R.eval (fun _ => X) ()) (R.eval (fun _ => X') ())` (no query or `Q_in` hypothesis on
`X` needed). -/
theorem dsl_congrW {S : Sig} {O : Ops S} {ιW κ : Type} {W : OracleSpec ιW}
    {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)] {I : Iface S (unifSpec + W)} {Cd : GameCodec S G}
    (hIU : ∀ u, I.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {WF_W : ∀ t : W.Domain, W.Range t → Prop} {WF_G : ∀ t : G.Domain, G.Range t → Prop}
    {Q_in : G.Domain → Prop} {qF : ℕ} {R : CostedReduction O I G Cd .unit .unit .bool .bool}
    (hFitR : DslRedWFit WF_W WF_G Q_in qF R) {X X' : OracleComp (unifSpec + G) Bool}
    (hqX' : IsQueryBoundP X' (fun q => q.isRight = true) qF) (hGX' : AllGameQueries Q_in X')
    (hXX' : AdvEqW WF_G X X') : AdvEqW WF_W (R.eval (fun _ => X) ()) (R.eval (fun _ => X') ()) := by
  obtain ⟨hGuardEq, hNoBadTrue⟩ := dsl_congrW_and_no_badG true hIU hFitR hqX' hGX' hXX'
  suffices hXY : AdvEqW WF_W (R.eval (fun _ => X) ()) (R.eval (fun _ => guardAdv false Q_in X qF) ())
    from hXY.trans hGuardEq
  intro σ impl Inv hc hFit s₀ hs₀
  suffices hEqRun :
      (simulateQ impl (R.eval (fun _ => X) ())).run s₀ =
        (simulateQ impl (R.eval (fun _ => guardAdv false Q_in X qF) ())).run s₀ by rw [hEqRun]
  unfold CostedReduction.eval
  simp only [simulateQ_bind, StateT.run_bind]
  refine bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
  have hStep : ∀ q, ∃ step : R.σ.denote → σ → ProbComp (((unifSpec + G).Range q × R.σ.denote) × σ),
      ∀ (k : (unifSpec + G).Range q → OracleComp (unifSpec + G) Bool) sR s,
        (simulateQ impl ((simulateQ R.impl (liftM ((unifSpec + G).query q) >>= k)).run sR)).run s =
          step sR s >>= fun p => (simulateQ impl ((simulateQ R.impl (k p.1.1)).run p.1.2)).run p.2 := fun q =>
    ⟨fun sR s => (simulateQ impl ((R.impl q).run sR)).run s, fun _ _ _ => by
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]⟩
  rw [loop_eq_guardAdv_of_no_bad true Q_in (fun oa _ sR s => (simulateQ impl ((simulateQ R.impl oa).run sR)).run s)
    (fun _ _ _ _ => by simp) (fun h => nomatch h) (fun u => hStep (.inl u) |> fun ⟨st, hs⟩ => ⟨st, fun k _ => hs k⟩)
    (fun t => hStep (.inr t) |> fun ⟨st, hs⟩ => ⟨st, fun k _ => hs k⟩) X qF p₀.1.2 p₀.2 fun r' hr' =>
    hNoBadTrue hc hFit s₀ hs₀ r' (by
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff]
      refine ⟨p₀, hp₀, ?_⟩; simpa [simulateQ_map, StateT.run_map] using hr')]

end DslCongr

/-! ## 3. RAM-side `init + runRAMHandleLoop` coupling and 1-stage `AdvEqW` congruence -/

section RamCongr

private theorem loop_coupN_qIn {ιG ιW : Type} {G' : OracleSpec ιG} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)] {aOut' σ ιD : Type} {D : OracleSpec ιD} {r : Nat}
    (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : Nat)
    (game : GameWireCodec G') (cAOut : WireCodec aOut') (gd : QueryImpl (unifSpec + W) (OptionT (OracleComp D)))
    (wImpl : QueryImpl (unifSpec + G') (StateT σ (OracleComp (unifSpec + W)))) (Q_in : G'.Domain → Prop)
    (InvN : Nat → RAMSnapshot r → σ → Prop)
    (hwu : ∀ u, wImpl (.inl u) = StateT.lift (query (spec := unifSpec + W) (.inl u) :
      OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hstep : ∀ n t snap s, Q_in t → InvN (n + 1) snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (q : G'.Range t × σ) =>
          game.decR t p.1 = q.1 ∧ InvN n p.2 q.2)
        (simulateQ gd (evalRAMPhase (spec := W) w M handleP tStep snap (game.encQ t)))
        (simulateQ gd ((wImpl (.inr t)).run s)))
    (oa : OracleComp (unifSpec + G') aOut') : ∀ n snap s, IsQueryBoundP oa (fun q => q.isRight = true) n →
      AllGameQueries Q_in oa → InvN n snap s →
      Coup (fun (p : aOut' × RAMSnapshot r) (q : aOut' × σ) => p.1 = q.1 ∧ ∃ m ≤ n, InvN m p.2 q.2)
        (simulateQ gd (runRAMHandleLoop (W_chal := W) w M handleP (fun _ => tStep) game cAOut oa n snap))
        (simulateQ gd ((simulateQ wImpl oa).run s)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro n snap s _ _ hInv
    simp only [runRAMHandleLoop, construct_pure, simulateQ_pure, StateT.run_pure]
    exact Coup.pure ⟨rfl, n, le_rfl, hInv⟩
  | query_bind q mx ih =>
    intro n snap s hb hG hInv
    rw [isQueryBoundP_query_bind_iff] at hb
    simp only [AllGameQueries, construct_query_bind] at hG
    rcases q with u | t
    · rw [runRAMHandleLoop, construct_query_bind]
      simp [simulateQ_query, StateT.run_bind, hwu]
      exact (Coup.refl _).bind fun a b hab => by
        subst hab; exact ih a n snap s (by simpa using hb.2 a) (hG a) hInv
    · obtain ⟨n', rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hb; omega⟩
      rw [runRAMHandleLoop, construct_query_bind]
      simp only [simulateQ_bind, StateT.run_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map]
      refine (hstep n' t snap s hG.1 hInv).bind fun p q hpq => ?_
      rw [hpq.1]
      exact (ih q.1 n' p.2 q.2 (by simpa using hb.2 q.1) (hG.2 q.1) hpq.2).mono
        fun _ _ ⟨h1, m, hm, h2⟩ => ⟨h1, m, by omega, h2⟩

private theorem compileRedB_initLoop_eq_implA {S : Sig} {O : Ops S} {T_i κ : Type}
    {T : OracleSpec T_i} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn : Ty S}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)] {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I} (R : CostedReduction O I G Cd rIn aIn .bool .bool) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote Bool Bool)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat) (h : RedHolesRB B w M enc A Q_in E EC R rc ws InvN Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) (oa : OracleComp (unifSpec + G) Bool)
    (hQ : IsQueryBoundP oa (fun q => q.isRight = true) qFuel) (hG : AllGameQueries Q_in oa) :
    let T_ram := compileRedB B w E EC R rc
    simulateQ (implA I A)
      (evalRAMPhase (spec := wireSpec I) w M T_ram.initP T_ram.tInit (RAMSnapshot.empty T_ram.r)
          (ws.cIn.encode x) >>= fun p₀ =>
        Prod.fst <$> runRAMHandleLoop (W_chal := wireSpec I) w M T_ram.handleP
          (stepFuel w T_ram.tStep T_ram.tStepK ws.game) ws.game ws.cAOut oa qFuel p₀.2) =
    simulateQ (implA I A)
      (wireEval R.init (.cons x .nil) >>= fun q₀ =>
        Prod.fst <$> (simulateQ (wireHandlerImpl R.handle) oa).run q₀.2) := by
  intro T_ram
  obtain ⟨XI, hXI, hXIb⟩ := h.xInit
  obtain ⟨XS, hXS, hXSb⟩ := h.xStep
  have hinit : PhaseOK w M enc A T_ram.initP T_ram.tInit (RAMSnapshot.empty numRegs)
      (ws.cIn.encode x) R.init (.cons x .nil) id
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2) :=
    phaseOK_of_genOKC ((h.gen hB hw).init hXI) rc.init h.reqInit _ _ _ hXIb _ _ h.dsInit h.fitsInit
  have hstep : ∀ n t snap s, n < qFuel → Q_in t → InvN (n + 1) snap s → Reach (n + 1) s →
      PhaseOKG w M enc A T_ram.handleP T_ram.tStep snap (ws.game.encQ t)
        R.handle (.cons s (.cons (Cd.qenc t) .nil)) id
        (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
          ws.game.decR t p.1 = Cd.rdec t v.1 ∧ InvN n p.2 v.2) :=
    fun n q snap s hn hq hs hR =>
      phaseOKG_of_genOKC ((h.gen hB hw).handle hXS) rc.step h.reqStep _ _ _
        (hXSb n q snap s hn hq hs hR) _ _ (h.dsStep n q snap s hn hq hs hR) (h.fitsStep n q snap s hn hq hs hR)
  have hA := answersIn_implA (I := I) A
  have hK : Coup Eq (simulateQ (liftImpl (implA I A))
        (evalRAMPhase (spec := wireSpec I) w M T_ram.initP T_ram.tInit (RAMSnapshot.empty T_ram.r)
            (ws.cIn.encode x) >>= fun p₀ =>
          Prod.fst <$> runRAMHandleLoop (W_chal := wireSpec I) w M T_ram.handleP
            (stepFuel w T_ram.tStep T_ram.tStepK ws.game) ws.game ws.cAOut oa qFuel p₀.2))
      (simulateQ (liftImpl (implA I A))
        (wireEval R.init (.cons x .nil) >>= fun q₀ =>
          Prod.fst <$> (simulateQ (wireHandlerImpl R.handle) oa).run q₀.2)) := by
    simp only [simulateQ_bind, simulateQ_map, stepFuel_nil_of (rfl : T_ram.tStepK = [])]
    have hC' := coup_restrict_map (implA I A) A hA _ _ _
      (fun q : aIn.denote × R.σ.denote => Reach qFuel q.2) (fun v hv => h.reachInit v hv)
      (phaseOK_coup w M enc A _ _ _ _ _ _ _ _ hinit _ hA)
    rw [show (fun v : aIn.denote × R.σ.denote => v) = id from rfl, id_map] at hC'
    refine (hC'.mono
      (R' := fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        InvN qFuel p.2 q.2 ∧ Reach qFuel q.2)
      fun _ _ h0 => ⟨h0.1.2, h0.2⟩).bind fun p₀ q₀ hpq₀ => ?_
    refine (loop_coupN_qIn w M T_ram.handleP T_ram.tStep ws.game ws.cAOut (liftImpl (implA I A))
      (wireHandlerImpl R.handle) Q_in (fun n snap s => n ≤ qFuel ∧ InvN n snap s ∧ Reach n s) (fun _ => rfl)
      (fun n t snap s ht ⟨hn, hinv, hR⟩ => by
        have hlt : n < qFuel := by omega
        have hC1 := coup_restrict_map (implA I A) A hA _ (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))) id
          (fun v : Cd.R.denote × R.σ.denote => Reach n v.2) (fun v hv => h.reachStep n s hlt hR t ht v hv)
          (phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ (hstep n t snap s hlt ht hinv hR) (implA I A) hA)
        rw [id_map] at hC1
        have hC2 := hC1.map (f := id) (g := fun v : Cd.R.denote × R.σ.denote => (Cd.rdec t v.1, v.2))
          (R' := fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
            ws.game.decR t p.1 = q.1 ∧ (n ≤ qFuel ∧ InvN n p.2 q.2 ∧ Reach n q.2))
          fun p v hv => ⟨hv.1.1, by omega, hv.1.2, hv.2⟩
        rw [id_map, ← simulateQ_map] at hC2
        simp only [wireHandlerImpl, StateT.run_mk]
        exact hC2)
      oa qFuel p₀.2 q₀.2 hQ hG ⟨le_rfl, hpq₀.1, hpq₀.2⟩).map (f := Prod.fst) (g := Prod.fst)
      fun _ _ hpq => hpq.1
  have hOpt := Coup.eq hK
  rw [simulateQ_liftImpl, simulateQ_liftImpl] at hOpt
  exact optionT_lift_inj false hOpt

open Classical in
private theorem runRAMHandleLoop_eq_guardAdv_of_no_bad {ιG ιW : Type} {G : OracleSpec ιG} {W_chal : OracleSpec ιW}
    [BitCodec W_chal.Domain] [BitCodec (Σ q : W_chal.Domain, W_chal.Range q)]
    {r : Nat} (w : Nat) (M : RAMMacros) (handleP : RAMProgram r) (tStep : G.Domain → Nat)
    (game : GameWireCodec G) (cAOut : WireCodec Bool) (hd : cAOut.defaultVal = false) (Q_in : G.Domain → Prop)
    {τ : Type} (chal_br : QueryImpl (unifSpec + W_chal) (StateT τ ProbComp))
    (oa : OracleComp (unifSpec + G) Bool) (fuel : ℕ) (snap : RAMSnapshot r) (bs : τ)
    (hno : ∀ r' ∈ support ((simulateQ chal_br
        (Prod.fst <$> runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
          (probeBad Q_in oa fuel) fuel snap)).run bs), r'.1 = false) :
    (simulateQ chal_br (runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut oa fuel snap)).run bs =
    (simulateQ chal_br (runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut
        (guardAdv false Q_in oa fuel) fuel snap)).run bs :=
  loop_eq_guardAdv_of_no_bad false Q_in
    (fun z fl sn b => (simulateQ chal_br (runRAMHandleLoop (W_chal := W_chal) w M handleP tStep game cAOut z fl sn)).run b)
    (fun _ _ _ _ => by simp [runRAMHandleLoop])
    (fun _ _ _ _ _ => by simp [runRAMHandleLoop, hd])
    (fun u => ⟨fun sn b => (fun q : unifSpec.Range u × τ => ((q.1, sn), q.2)) <$>
        (simulateQ chal_br (query (spec := unifSpec + W_chal) (.inl u) :
          OracleComp (unifSpec + W_chal) (unifSpec.Range u))).run b, fun k fl sn b => by
      rw [runRAMHandleLoop_inl]; simp only [simulateQ_bind, StateT.run_bind, bind_map_left]; rfl⟩)
    (fun t => ⟨fun sn b => (fun q : (List Bool × RAMSnapshot r) × τ => ((game.decR t q.1.1, q.1.2), q.2)) <$>
        (simulateQ chal_br (evalRAMPhase (spec := W_chal) w M handleP (tStep t) sn (game.encQ t))).run b,
      fun k fl' sn b => by
        rw [runRAMHandleLoop_inr]; simp only [simulateQ_bind, StateT.run_bind, bind_map_left]⟩)
    oa fuel snap bs fun r' hr' => hno r' (by simpa [simulateQ_map, StateT.run_map] using hr')

private theorem comp_queries_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp O J Γ t) : c.queries (fun _ => 0) (fun _ => 0) = 0 := by
  induction c <;> simp [Comp.queries, *]

private theorem simulateQ_wireEval_initLoop {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {J : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    (R : CostedReduction O J G Cd .unit .unit .bool .bool) (oa : OracleComp (unifSpec + G) Bool) :
    simulateQ (wireBridge J)
      (wireEval R.init (.cons () .nil) >>= fun q₀ =>
        Prod.fst <$> (simulateQ (wireHandlerImpl R.handle) oa).run q₀.2) =
    (R.init.eval (.cons () .nil) >>= fun q₀ =>
      Prod.fst <$> (simulateQ R.impl oa).run q₀.2) := by
  simp only [simulateQ_bind, simulateQ_map, wireBridge_sound R.init, simulateQ_wireHandlerImpl,
    CostedReduction.impl]

private theorem simBound_advCls0_of_sim' {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} (P : SessPrimArgs ℓ Pt) (W : OracleSpec ιW) {α : Type}
    (X : OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) α) {n : ℕ}
    (h : IsQueryBoundP (simulateQ (P.simAdv W) X) (wQ ιW) n) : SimBound X (P.simAdv W) (advCls ℓ Pt ιW 0) n := by
  suffices H : ∀ s, ∀ z ∈ support ((simulateQ (cntSim (advCls ℓ Pt ιW 0) (P.simAdv W)) X).run s), z.2 ≤ s + n by
    intro z hz; simpa using H 0 z hz
  induction X using OracleComp.inductionOn generalizing n with
  | pure _ => intro _ _ _; supp_solve
  | query_bind t k ih =>
    intro s z hz
    rw [run_simulateQ_cntSim_query_bind] at hz; supp_norm; rename_i w hw hz'
    rcases t with v | (pq | t')
    · have h' : IsQueryBoundP (liftM ((unifSpec + W).query (.inl v)) >>=
          fun u => simulateQ (P.simAdv W) (k u)) (wQ ιW) n := h
      rw [isQueryBoundP_query_bind_iff] at h'
      exact ih w (by simpa using h'.2 w) s z (by simpa [advCls] using hz')
    · exact ih w (isQueryBoundP_of_bind_mem_support h hw) s z (by simpa [advCls] using hz')
    · have h' : IsQueryBoundP (liftM ((unifSpec + W).query (.inr t')) >>=
          fun u => simulateQ (P.simAdv W) (k u)) (wQ ιW) n := h
      rw [isQueryBoundP_query_bind_iff] at h'
      have hn : 0 < n := by simpa using h'.1
      have := ih w (by simpa using h'.2 w) (s + 1) z (by simpa [advCls] using hz'); omega

private theorem isQueryBoundP_initLoop_of_eval {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {J : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {p : ι → Prop} [DecidablePred p] {n : ℕ} (R : CostedReduction O J G Cd .unit .unit .bool .bool)
    (oa : OracleComp (unifSpec + G) Bool) (h : IsQueryBoundP (R.eval (fun _ => oa) ()) p n) :
    IsQueryBoundP (R.init.eval (.cons () .nil) >>= fun q₀ => Prod.fst <$> (simulateQ R.impl oa).run q₀.2) p n := by
  have h1 : (R.init.eval (.cons () .nil) >>= fun q₀ => Prod.fst <$> (simulateQ R.impl oa).run q₀.2) =
      ((R.init.eval (.cons () .nil) >>= fun q₀ => (simulateQ R.impl oa).run q₀.2) >>= fun q₁ => pure q₁.1) := by
    simp [bind_assoc, map_eq_bind_pure_comp]
  have h2 : R.eval (fun _ => oa) () =
      ((R.init.eval (.cons () .nil) >>= fun q₀ => (simulateQ R.impl oa).run q₀.2) >>=
        fun q₁ => R.finish.eval (.cons q₁.2 (.cons q₁.1 .nil))) := by
    simp [CostedReduction.eval, bind_assoc]
  rw [h1]; rw [h2] at h
  exact isQueryBoundP_bind_congr_of_imp h fun _ _ _ _ => by simp

section SessRamHelpers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

private theorem sessReSampFn_support_sub' [BitCodec Pt] {w : ℕ} (hw0 : 0 < w)
    (s : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.Samp)
    (x : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.sDom s).denote) :
    ∀ v ∈ support (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0 s x),
      v ∈ support ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).smp.samp s x) := by
  rcases s with _ | _ | (_ | _ | _)
  · exact fun _ hv => hv
  · exact fun _ hv => hv
  all_goals
    intro v _
    simp [sessBaseIface, withBaseSmp, atomicBaseSamplers, unifSamplers, AtomicBaseUnif.sort]
    exact Set.mem_univ _

private theorem support_simulateQ_liftM_probComp'
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) {α : Type} (oa : ProbComp α) : ∀ (s : σ), Inv s →
      ∀ q ∈ support ((simulateQ impl (liftM oa : OracleComp (unifSpec + W) α)).run s),
        q.1 ∈ support (liftM oa : OracleComp (unifSpec + W) α) ∧ Inv q.2 := by
  have hSim : ∀ (p : ProbComp α),
      simulateQ (fun n => (liftM ((unifSpec + W).query (.inl n)) :
        OracleComp (unifSpec + W) (unifSpec.Range n)) : QueryImpl unifSpec _) p = liftM p := fun p => by
    induction p using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind _ _ ih => simp only [simulateQ_bind, simulateQ_spec_query]; exact bind_congr ih
  rw [← hSim oa]
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; supp_solve
  | query_bind n _ ih =>
    intro s hs q hq; supp_norm
    obtain ⟨hq1, hq2⟩ := ih _ _ (hFit.coin_inv n s hs _ ‹_›) q ‹_›
    exact ⟨⟨_, by simp, hq1⟩, hq2⟩

private theorem sessBase_enc_inl_is_prim'
    (g₁ : {o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op //
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam o).isSome = true})
    (x' : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inl g₁)).denote) :
    ∃ pq : SessPrimQuery ℓ Pt,
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc (.inl g₁) x' = .inr (.inl pq) := by
  rcases g₁ with ⟨((((p | (⟨⟩ | o)) | o) | (⟨⟩ | (_ | _))) | o), h⟩
  · exact nomatch h
  all_goals exact ⟨_, rfl⟩

private theorem sessBase_enc_smp_is_prim'
    (g₂ : {s : (withAtomicSmp I).smp.Samp // (ptStbl ℓ Pt W I s).isSome = true})
    (x' : ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom (.inr (.inl g₂))).denote) :
    ∃ pq : SessPrimQuery ℓ Pt,
      (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc (.inr (.inl g₂)) x' = .inr (.inl pq) := by
  rcases g₂ with ⟨(_ | _ | (_ | _ | _ | _)), h⟩ <;> first | exact ⟨_, rfl⟩ | exact nomatch h

private theorem simAdv_prim_fit' (P : SessPrimArgs ℓ Pt)
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop} (hFit : ImplWFit WFit impl Inv)
    {α : Type} {i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain} {pq : SessPrimQuery ℓ Pt}
    (hi : i = .inr (.inl pq)) {dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → α} {A_pred : α → Prop}
    (hPrim : ∀ u ∈ support (P.simAdv W i), A_pred (dec u)) {s : σ} (hs : Inv s)
    {q : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i × σ}
    (hq : q ∈ support ((simulateQ impl (P.simAdv W i)).run s)) : A_pred (dec q.1) ∧ Inv q.2 := by
  subst hi
  have hsim : P.simAdv W (.inr (.inl pq)) = liftM (P.impl pq) := rfl
  rw [hsim] at hq hPrim
  obtain ⟨hq1, hq2⟩ := support_simulateQ_liftM_probComp' hFit (P.impl pq) s hs q hq
  exact ⟨hPrim q.1 hq1, hq2⟩

private theorem simAdv_chal_fit' (P : SessPrimArgs ℓ Pt)
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop} (hFit : ImplWFit WFit impl Inv)
    {α : Type} {i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain} {t : W.Domain} (hi : i = .inr (.inr t))
    {dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → α} {ansBack : W.Range t → α} (hdec : HEq dec ansBack)
    {A_pred : α → Prop} (hChal : ∀ y : W.Range t, WFit t y → A_pred (ansBack y)) {s : σ} (hs : Inv s)
    {q : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i × σ}
    (hq : q ∈ support ((simulateQ impl (P.simAdv W i)).run s)) : A_pred (dec q.1) ∧ Inv q.2 := by
  subst hi; cases hdec
  have hsim : P.simAdv W (.inr (.inr t)) = liftM ((unifSpec + W).query (.inr t)) := rfl
  rw [hsim, simulateQ_spec_query] at hq
  obtain ⟨hwf, hinv⟩ := hFit.chal_fit t s hs q hq
  exact ⟨hChal q.1 hwf, hinv⟩

private theorem answersInSInvQ_sessCapChalS' [Inhabited Pt] [∀ t, Inhabited (W t)]
    (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (f : SampFn (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)) {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {Q : ∀ g : (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).Tag,
      ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dom g).denote → Prop}
    {A : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    (hdflt : ∀ g' x', Q g' x' → A g' x' ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dec g' x'
      (advDflt ℓ Pt W ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc g' x'))))
    (hPrimInl : ∀ g₁ x', Q (.inl g₁) x' →
      ∀ u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv W
          ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc (.inl g₁) x')),
        A (.inl g₁) x' ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dec (.inl g₁) x' u))
    (hPrimSmp : ∀ g₂ x', Q (.inr (.inl g₂)) x' →
      ∀ u ∈ support ((⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt).simAdv W
          ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).enc (.inr (.inl g₂)) x')),
        A (.inr (.inl g₂)) x' ((sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I).dec (.inr (.inl g₂)) x' u))
    (hChal : ∀ g₀ x', Q (.inr (.inr g₀)) x' → ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
        A (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) :
    let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
    AnswersInSInvQ (I := reSampI J f) (chal ∘ₛ wireBridge (reSampI J f)) Q (fun _ => 0) A
      (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) := by
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
  let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
  refine answersInSInvQ_comp_wireBridge (I := reSampI J f) chal Q (fun _ => 0) A
    (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) ?_ ?_
  · intro _ u bs hbs p hp
    have hfwd : (reSampI J f).fwdU u = (liftM ((unifSpec + (sessPrimSpec ℓ Pt + W)).query (.inl u)) :
          OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) (unifSpec.Range u)) := by
      change simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u) = _
      rw [hIU u]; simp [TEmbed.impl, TEmbed.mid]
    rw [hfwd, simulateQ_spec_query] at hp
    have hnc : ¬ ∃ j : Fin 2, advCls ℓ Pt ιW j (.inl u) = true ∧ bs.1 j = 0 := by
      rintro ⟨j, hj, -⟩; fin_cases j <;> simp [advCls] at hj
    change p ∈ support ((if ∃ j, advCls ℓ Pt ιW j (.inl u) = true ∧ bs.1 j = 0 then
        pure (advDflt ℓ Pt W (.inl u), bs)
      else (fun q => (q.1, (capDec (advCls ℓ Pt ιW) (.inl u) bs.1, q.2))) <$>
        ((impl ∘ₛ P.simAdv W) (.inl u)).run bs.2)) at hp
    simp only [hnc, ↓reduceIte, support_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [QueryImpl.apply_compose] at hq
    change q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl u)))).run bs.2) at hq
    rw [simulateQ_spec_query] at hq
    exact hFit.coin_inv u bs.2 hbs q hq
  · intro _ g' x' bs _ hqx hbs p hp
    change p ∈ support ((if ∃ j, advCls ℓ Pt ιW j (J.enc g' x') = true ∧ bs.1 j = 0 then
        pure (advDflt ℓ Pt W (J.enc g' x'), bs)
      else (fun q => (q.1, (capDec (advCls ℓ Pt ιW) (J.enc g' x') bs.1, q.2))) <$>
        ((impl ∘ₛ P.simAdv W) (J.enc g' x')).run bs.2)) at hp
    split_ifs at hp with hblk
    · simp only [support_pure] at hp; subst hp; exact ⟨hdflt g' x' hqx, hbs⟩
    · rw [support_map] at hp; obtain ⟨q, hq, rfl⟩ := hp; rw [QueryImpl.apply_compose] at hq
      rcases g' with g₁ | (g₂ | g₀)
      · obtain ⟨pq, hpq⟩ := sessBase_enc_inl_is_prim' g₁ x'
        exact simAdv_prim_fit' P hFit hpq (hPrimInl g₁ x' hqx) hbs hq
      · obtain ⟨pq, hpq⟩ := sessBase_enc_smp_is_prim' g₂ x'
        exact simAdv_prim_fit' P hFit hpq (hPrimSmp g₂ x' hqx) hbs hq
      · have he : J.enc (.inr (.inr g₀)) x' = .inr (.inr (hI.toQ g₀ x')) := by
          change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x') = _; rw [hI.enc_eq g₀ x']; rfl
        exact simAdv_chal_fit' P hFit he
          ((sessPtWireBij ℓ Pt W C K Dh encPt encT decT lam I hI).dec_heq (.inr (.inr g₀)) x')
          (hChal g₀ x' hqx) hbs hq

end SessRamHelpers

section CompileCongrSec

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)]
  [∀ t, Inhabited (W t)] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {κ : Type} {G : OracleSpec κ} [∀ t, Inhabited (G.Range t)]
  {Cd : GameCodec (atomicSig ℓ Pt) G} {WF_W : ∀ t : W.Domain, W.Range t → Prop}
  {WF_G : ∀ t : G.Domain, G.Range t → Prop}

/-- **Generic 1-stage `AdvEqW` congruence for `compileSessAdv` at a fixed query-fit predicate `Q₀`.** -/
theorem compileSessAdv_congrW_at (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (g : GameWireCodec G) (w qF qOut c : ℕ) (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool)
    (hcost : R.totalCost qF ≤ c) (hs : SessAdvUnliftSimHoles WF_W hI g w qF AdvOK p R)
    (hQOut : ∀ Z : OracleComp (unifSpec + G) Bool, IsQueryBoundP Z (fun q => q.isRight = true) qF →
        IsQueryBoundP (R.eval (fun _ => Z) ()) (fun q => q.isRight = true) qOut)
    (Q₀ : G.Domain → Prop) (hAdvQ₀ : ∀ Z, AdvOK Z → AllGameQueries Q₀ Z) (hFitR : DslRedWFit WF_W WF_G Q₀ qF R)
    {X X' : OracleComp (unifSpec + G) Bool} (hX' : AdvOK X') (hXX' : AdvEqW WF_G X X') : AdvEqW WF_W
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g () () w qF qOut c
        (compileSessAdv w p R) (fun _ => X) ())
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g () () w qF qOut c
        (compileSessAdv w p R) (fun _ => X') ()) := by
  obtain ⟨enc, Ans, Q_in, Q, InvN, Reach, hR, hQi, hQs, hQf, hdflt, hPi, hPs, hCh, hAdv⟩ := hs.holes
  obtain ⟨hqX', hGX'_in⟩ := hAdv X' hX'
  let P : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
  let Q_both : G.Domain → Prop := fun t => Q_in t ∧ Q₀ t
  have hGX' : AllGameQueries Q_both X' := allGameQueries_and hGX'_in (hAdvQ₀ X' hX')
  let Y := guardAdv false Q_both X qF
  have hqY : IsQueryBoundP Y (fun q => q.isRight = true) qF := isQueryBoundP_guardAdv false Q_both X qF
  have hGY : AllGameQueries Q_in Y := allGameQueries_mono (fun _ h => h.1) (allGameQueries_guardAdv false Q_both X qF)
  have hRunY : AdvEqW WF_W (runAdv P W g () () w qF qOut c (compileSessAdv w p R) (fun _ => Y) ())
      (R.eval (fun _ => Y) ()) :=
    runAdv_sessBaseCompileB_advEqW
      (iD := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).domCodec)
      (iP := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).pairCodec)
      (A := Ans) (Q := Q) hs.hw0 hI rfl rfl hIU g () () qOut c R p.rc InvN Reach () qF
      hR hs.hB28 hs.hw hQi hQs hQf hdflt hPi hPs hCh (fun _ => Y) (fun _ => hqY) (fun _ => hGY)
      (hQOut Y hqY)
      (reSamp_liftSessBase_prim_queryBound_unlift hIU _ R hcost (fun _ => Y) (fun _ => hqY) ())
  have hRunX' := compileSessAdv_runAdv_unlift hI hIU g w qF qOut c AdvOK p R hcost hs X' hX' (hQOut X' hqX')
  obtain ⟨hDslEq, hNoBadDsl⟩ :=
    dsl_congrW_and_no_bad (I := withAtomicSmp I)
      (show ∀ u, (withAtomicSmp I).fwdU u = liftM ((unifSpec + W).query (.inl u)) from hIU)
      (hFitR.mono_qIn fun _ h => h.2) hqX' hGX' hXX'
  suffices hXY : AdvEqW WF_W
      (runAdv P W g () () w qF qOut c (compileSessAdv w p R) (fun _ => X) ())
      (runAdv P W g () () w qF qOut c (compileSessAdv w p R) (fun _ => Y) ()) from
    hXY.trans (hRunY.trans (hDslEq.trans hRunX'.symm))
  intro σ impl Inv hc hFit s₀ hs₀
  suffices hEqRun :
      (simulateQ impl (runAdv P W g () () w qF qOut c (compileSessAdv w p R) (fun _ => X) ())).run s₀ =
      (simulateQ impl (runAdv P W g () () w qF qOut c (compileSessAdv w p R) (fun _ => Y) ())).run s₀ by
    rw [hEqRun]
  let _ := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).domCodec
  let _ := (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI).pairCodec
  let J := sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
  let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0
  let R_base := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R
  let R_re := reSampR f R_base
  let wt := advWire ℓ Pt W g () ()
  let ws := wt.withBridge (wireBridgeT (reSampI J f))
  let T_re := compileRedB p.B w p.E (reSampEC f p.EC) R_re p.rc
  have hTeq : compileSessAdv w p R = T_re := (compileRedB_reSampR f p.B w p.E p.EC R_base p.rc).symm
  have hWireZ : ∀ Z : OracleComp (unifSpec + G) Bool, T_re.eval w RAMMacros.none wt (fun _ => Z) () qF =
        T_re.eval w RAMMacros.none ws (fun _ => Z) () qF := fun Z =>
    compileJ_eval_wire (J := reSampI J f) R_re p.rc
      (Computational.Proofs.WordRAM.Session.WireBijIso.WireIso.ofBij
        (sessReSampWireBij ℓ Pt W C K Dh encPt encT decT lam I w hs.hw0 hI)) wt
      (sessReSamp_bridgeCompat (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) hs.hw0 hI hIU) (fun _ => Z) () qF
  let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
  let chal_br := chal ∘ₛ wireBridge (reSampI J f)
  have hbr : ws.bridge.toQueryImpl = wireBridge (reSampI J f) := wireBridgeT_toQueryImpl (reSampI J f)
  let PB := probeBad Q_both X qF
  have hqPB : IsQueryBoundP PB (fun q => q.isRight = true) qF := isQueryBoundP_probeBad Q_both X qF
  have hGPB : AllGameQueries Q_in PB := allGameQueries_mono (fun _ h => h.1) (allGameQueries_probeBad Q_both X qF)
  let ramPB := evalRAMPhase (spec := wireSpec (reSampI J f)) w RAMMacros.none T_re.initP T_re.tInit
      (RAMSnapshot.empty T_re.r) (ws.cIn.encode ()) >>= fun p₀ =>
    Prod.fst <$> runRAMHandleLoop (W_chal := wireSpec (reSampI J f)) w RAMMacros.none
      T_re.handleP (stepFuel w T_re.tStep T_re.tStepK ws.game) ws.game ws.cAOut PB qF p₀.2
  have hKPB := compileRedB_initLoop_eq_implA R_re p.rc ws InvN Reach () qF hR hs.hB28 hs.hw PB hqPB hGPB
  have hQWPB : GuardedQueriesWithin (reSampI J f) Ans Q (fun _ => 0) 0
      (wireEval R_re.init (.cons () .nil) >>= fun q₀ =>
        Prod.fst <$> (simulateQ (wireHandlerImpl R_re.handle) PB).run q₀.2) := by
    have h1 := wireEval_queriesWithin (I := reSampI J f) Ans Q (fun _ => 0) (fun _ => 0)
      R_re.init (.cons () .nil) hQi
    rw [comp_queries_zero] at h1
    refine (GuardedQueriesWithin.bind h1 (n₂ := 0) fun q₀ hq₀ => ?_).mono le_rfl
    have hloop := wireHandlerImpl_reach_and_queries_qIn (I := reSampI J f) Ans Q_in Q
      (fun _ => 0) (fun _ => 0) R_re Reach qF hR.reachStep hQs PB qF q₀.2 le_rfl
      (hR.reachInit q₀ hq₀) hqPB hGPB
    rw [comp_queries_zero, Nat.mul_zero] at hloop
    simpa [map_eq_bind_pure_comp] using
      GuardedQueriesWithin.bind hloop.1 (n₂ := 0) fun r _ => GuardedQueriesWithin.pure 0 r.1
  have hEqPB := run_eq_of_implA_q (I := reSampI J f) Ans Q (fun _ => 0) 0 chal_br
    (fun _ bs => Inv bs.2) (answersInSInvQ_sessCapChalS' hI hIU f hdflt hPi hPs hCh hFit)
    false hKPB hQWPB (![qOut, c], s₀) hs₀
  let R_echo : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I)
      G Cd .unit .unit .bool .bool :=
    { σ := R.σ, init := R.init, handle := R.handle, finish := .ret (.var (.succ .zero)) }
  have hEcho_eval : ∀ {ι' : Type} {T' : OracleSpec ι'} {J' : Iface (atomicSig ℓ Pt) T'}
      (R' : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J' G Cd .unit .unit .bool .bool),
      ({ σ := R'.σ, init := R'.init, handle := R'.handle, finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) J' G Cd
          .unit .unit .bool .bool).eval (fun _ => PB) () =
      (R'.init.eval (.cons () .nil) >>= fun q₀ => Prod.fst <$> (simulateQ R'.impl PB).run q₀.2) := fun _ => by
    simp [CostedReduction.eval, CostedReduction.impl, Comp.eval, Expr.eval, map_eq_bind_pure_comp]
  let R_echo_base := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I R_echo
  let R_echo_re := reSampR f R_echo_base
  have hEcho_re_eq : R_echo_re.eval (fun _ => PB) () =
      (R_re.init.eval (.cons () .nil) >>= fun q₀ => Prod.fst <$> (simulateQ R_re.impl PB).run q₀.2) := by
    rw [← hEcho_eval R_re]; rfl
  have hEcho_sim : simulateQ (P.simAdv W) (R_echo_base.eval (fun _ => PB) ()) = R_echo.eval (fun _ => PB) () := by
    rw [liftSessBaseRed_eval, simulateQ_liftRed_eval (ansOK_sessPt_simAdv P W I hIU)]
  have hEcho_sub : CoinPathSub (simulateQ (P.simAdv W) (R_echo_re.eval (fun _ => PB) ()))
      (R_echo.eval (fun _ => PB) ()) :=
    hEcho_sim ▸ coinPathSub_simAdv_reSampR P hIU f (sessReSampFn_support_sub' hs.hw0) R_echo_base (fun _ => PB) ()
  have hEcho_W : IsQueryBoundP (R_echo.eval (fun _ => PB) ()) (fun q => q.isRight = true) qOut := by
    rw [hEcho_eval R]; exact isQueryBoundP_initLoop_of_eval R PB (hQOut PB hqPB)
  have hSim0_PB : SimBound (R_echo_re.eval (fun _ => PB) ()) (P.simAdv W) (advCls ℓ Pt ιW 0) qOut :=
    simBound_advCls0_of_sim' P W _ <| hEcho_sub.isQueryBoundP (wQ ιW) (fun _ => by simp [wQ])
      (hEcho_W.of_imp fun q hq => by rcases q with _ | _ <;> simp [wQ] at hq ⊢)
  have hSim1_PB : SimBound (R_echo_re.eval (fun _ => PB) ()) (P.simAdv W) (advCls ℓ Pt ιW 1) c := by
    refine simBound_of_isQueryBoundP (P.simAdv W) ?_; rw [hEcho_re_eq]
    exact isQueryBoundP_initLoop_of_eval R_re PB
      (reSamp_liftSessBase_prim_queryBound_unlift hIU f R hcost (fun _ => PB) (fun _ => hqPB) ())
  have : ∀ t, Nonempty ((unifSpec + W).Range t) := fun | .inl n => ⟨(0 : Fin (n + 1))⟩ | .inr _ => ⟨default⟩
  have hcap_PB := simulateQ_capQ_eq_of_simBound (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (P.simAdv W)
    (R_echo_re.eval (fun _ => PB) ()) ![qOut, c] (Fin.forall_fin_two.2 ⟨hSim0_PB, hSim1_PB⟩)
  have hdeq_PB : DEqS (advCoin W) (simulateQ (P.simAdv W) (R_echo_re.eval (fun _ => PB) ()))
      (R_echo.eval (fun _ => PB) ()) := by
    rw [← hEcho_sim]
    exact deqS_simAdv_of_deqS (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) P hIU
      (eval_reSampR (I := J) f (fun s x' => atomicSampR_deq w hs.hw0 s x') R_echo_base (fun _ => PB) ())
  have hEqPB' : ((fun p : Bool × ((Fin 2 → ℕ) × σ) => (p.1, p.2.2)) <$>
        (simulateQ chal_br ramPB).run (![qOut, c], s₀)) =
      (simulateQ impl (simulateQ (P.simAdv W) (R_echo_re.eval (fun _ => PB) ()))).run s₀ := by
    refine (congrArg (fun z => (fun p : Bool × ((Fin 2 → ℕ) × σ) => (p.1, p.2.2)) <$> z) hEqPB).trans ?_
    dsimp only [chal_br, chal]
    rw [QueryImpl.simulateQ_compose, simulateQ_wireEval_initLoop, ← hEcho_re_eq,
      ← run_simulateQ_capQ, QueryImpl.simulateQ_compose, hcap_PB]
  have hDistPB : (Prod.fst <$> (simulateQ chal_br ramPB).run (![qOut, c], s₀)) =ᵈ
      (Prod.fst <$> (simulateQ impl (R_echo.eval (fun _ => PB) ())).run s₀) := by
    have hfst := congrArg (fun z => Prod.fst <$> z) hEqPB'
    rw [Functor.map_map] at hfst; change (Prod.fst <$> _) = _ at hfst; rw [hfst]
    exact (hdeq_PB σ impl hc s₀).map Prod.fst
  have hNoBadRam : ∀ r' ∈ support ((simulateQ chal_br ramPB).run (![qOut, c], s₀)), r'.1 = false := by
    intro r' hr'
    have hmem : r'.1 ∈ support (Prod.fst <$> (simulateQ impl (R_echo.eval (fun _ => PB) ())).run s₀) := by
      let : MeasurableSpace Bool := ⊤
      rw [← OracleComp.support_eq_of_evalDistEq hDistPB, support_map]; exact ⟨r', hr', rfl⟩
    rw [support_map] at hmem; obtain ⟨q, hq, hqr⟩ := hmem
    rw [hEcho_eval R] at hq
    exact hqr.symm.trans (hNoBadDsl hc hFit s₀ hs₀ q hq)
  rw [hTeq]; unfold runAdv
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose,
    run_simulateQ_capQ, run_simulateQ_capQ, hWireZ X, hWireZ Y]
  simp only [OracleRAMTransducer.eval, hbr]
  rw [← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  change (fun p : Bool × ((Fin 2 → ℕ) × σ) => (p.1, p.2.2)) <$>
      (simulateQ chal_br (T_re.evalKernel w RAMMacros.none ws (fun _ => X) () qF)).run (![qOut, c], s₀) =
    (fun p : Bool × ((Fin 2 → ℕ) × σ) => (p.1, p.2.2)) <$>
      (simulateQ chal_br (T_re.evalKernel w RAMMacros.none ws (fun _ => Y) () qF)).run (![qOut, c], s₀)
  congr 1; unfold OracleRAMTransducer.evalKernel; simp only [simulateQ_bind, StateT.run_bind]
  refine bind_congr_of_forall_mem_support _ fun p₀ hp₀ => ?_
  rw [runRAMHandleLoop_eq_guardAdv_of_no_bad w RAMMacros.none T_re.handleP
    (stepFuel w T_re.tStep T_re.tStepK ws.game) ws.game ws.cAOut rfl Q_both chal_br X qF p₀.1.2 p₀.2
    fun r' hr' => hNoBadRam r' (by
      simp only [ramPB, simulateQ_bind, StateT.run_bind, mem_support_bind_iff]; exact ⟨p₀, hp₀, hr'⟩)]

/-- **Generic 1-stage `AdvEqW` congruence for `compileFig8Adv` at a fixed query-fit predicate `Q₀`.** -/
theorem compileFig8Adv_congrW_at (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (g : GameWireCodec G) (w qF qOut c : ℕ) (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd .unit .unit .bool .bool)
    (hcost : R₀.totalCost qF ≤ c) (hs : SessAdvUnliftSimHoles WF_W hI g w qF AdvOK p (fig8ToSessOps K decT R₀))
    (hQOut : ∀ Z : OracleComp (unifSpec + G) Bool, IsQueryBoundP Z (fun q => q.isRight = true) qF →
        IsQueryBoundP ((fig8ToSessOps K decT R₀).eval (fun _ => Z) ())
          (fun q => q.isRight = true) qOut)
    (Q₀ : G.Domain → Prop) (hAdvQ₀ : ∀ Z, AdvOK Z → AllGameQueries Q₀ Z) (hFitR : DslRedWFit WF_W WF_G Q₀ qF R₀)
    {X X' : OracleComp (unifSpec + G) Bool} (hX' : AdvOK X') (hXX' : AdvEqW WF_G X X') : AdvEqW WF_W
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g () () w qF qOut c
        (compileFig8Adv w p R₀) (fun _ => X) ())
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g () () w qF qOut c
        (compileFig8Adv w p R₀) (fun _ => X') ()) :=
  compileSessAdv_congrW_at hI hIU g w qF qOut c AdvOK p (fig8ToSessOps K decT R₀)
    (by rw [fig8ToSessOps_totalCost]; exact hcost) hs hQOut Q₀ hAdvQ₀
    (dslRedWFit_fig8ToSessOps K decT hFitR) hX' hXX'

/-- **Existential-`Q₀` 1-stage `AdvEqW` congruence for `compileFig8Adv`.** -/
theorem compileFig8Adv_congrW (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u = (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (g : GameWireCodec G) (w qF qOut c : ℕ) (AdvOK : OracleComp (unifSpec + G) Bool → Prop)
    (p : SessRedParams ℓ Pt W C K Dh encPt encT decT lam I)
    (R₀ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) G Cd .unit .unit .bool .bool)
    (hcost : R₀.totalCost qF ≤ c) (hs : SessAdvUnliftSimHoles WF_W hI g w qF AdvOK p (fig8ToSessOps K decT R₀))
    (hQOut : ∀ Z : OracleComp (unifSpec + G) Bool, IsQueryBoundP Z (fun q => q.isRight = true) qF →
        IsQueryBoundP ((fig8ToSessOps K decT R₀).eval (fun _ => Z) ())
          (fun q => q.isRight = true) qOut)
    (hFitR : ∃ Q₀ : G.Domain → Prop, (∀ Z, AdvOK Z → AllGameQueries Q₀ Z) ∧ DslRedWFit WF_W WF_G Q₀ qF R₀)
    {X X' : OracleComp (unifSpec + G) Bool} (hX' : AdvOK X') (hXX' : AdvEqW WF_G X X') : AdvEqW WF_W
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g () () w qF qOut c
        (compileFig8Adv w p R₀) (fun _ => X) ())
      (runAdv (⟨C, K, Dh, encPt, encT, decT, lam⟩ : SessPrimArgs ℓ Pt) W g () () w qF qOut c
        (compileFig8Adv w p R₀) (fun _ => X') ()) :=
  let ⟨Q₀, hAdvQ₀, hFit⟩ := hFitR
  compileFig8Adv_congrW_at hI hIU g w qF qOut c AdvOK p R₀ hcost hs hQOut Q₀ hAdvQ₀ hFit hX' hXX'

end CompileCongrSec

end RamCongr

/-! ## 4. `DeliverForge` `SessCongrW` bundle on `v1SessionRedsHaltedClamped` -/

section OuterDFBundle

section FitHolesSec

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

set_option quotPrecheck false in
local notation "DFExFit(" AdvDF "," WF_W "," WF_G "," q "," R' ")" =>
  ∃ Q₀ : (Fig8DFG Pt ℓ).Domain → Prop,
    (∀ Z, AdvDF Z → AllGameQueries Q₀ Z) ∧ DslRedWFit WF_W WF_G Q₀ q R'

/-- Semantic `DslRedWFit` obligations for the 7 `DeliverForge` reductions in `SessCongrW`, each at
some query-fit predicate `Q₀` satisfied by all `AdvDF` adversaries. -/
structure OuterDFDslFitHoles (WF : WFits Pt ℓ) (qep q : ℕ) (AdvDF : Fig8AdvDF Pt ℓ → Prop)
    (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam) : Prop where
  challSimDF : DFExFit(AdvDF, WF.df, WF.df, q, R.challSimDF)
  B_cka2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), DFExFit(AdvDF, fun _ _ => True, WF.df, q, R.B_cka (some (t - 2)) t)
  B_prng2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), DFExFit(AdvDF, fun _ _ => True, WF.df, q, R.B_prng (some (t - 2)) t)
  B_fs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
    DFExFit(AdvDF, WF.fs, WF.df, q, R.B_fs stage la j (some (t - 2)) t)
  B_cka3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), DFExFit(AdvDF, fun _ _ => True, WF.df, q, R.B_cka (some (t - 3)) t)
  B_prng3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), DFExFit(AdvDF, fun _ _ => True, WF.df, q, R.B_prng (some (t - 3)) t)
  B_fs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
    DFExFit(AdvDF, WF.fs, WF.df, q, R.B_fs stage la j (some (t - 3)) t)
  B_cka_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    DFExFit(AdvDF, fun _ _ => True, WF.df, q, R.B_cka_u tL par)
  B_prng_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
      DFExFit(AdvDF, fun _ _ => True, WF.df, q, R.B_prng_u tL par t)
  B_fs_u : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
    ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
      DFExFit(AdvDF, WF.fs, WF.df, q, R.B_fs_u stage la j tL par t)

/-- Construct `OuterDFDslFitHoles` from a single shared query-fit predicate `Q₀` satisfied by all
`AdvDF` adversaries. -/
theorem OuterDFDslFitHoles.of_q0 {WF : WFits Pt ℓ} {qep q : ℕ} {AdvDF : Fig8AdvDF Pt ℓ → Prop}
    {R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam} (Q₀ : (Fig8DFG Pt ℓ).Domain → Prop)
    (hAdvQ₀ : ∀ Z, AdvDF Z → AllGameQueries Q₀ Z) (hChall : DslRedWFit WF.df WF.df Q₀ q R.challSimDF)
    (hCka2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
      DslRedWFit (fun _ _ => True) WF.df Q₀ q (R.B_cka (some (t - 2)) t))
    (hPrng2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2),
      DslRedWFit (fun _ _ => True) WF.df Q₀ q (R.B_prng (some (t - 2)) t))
    (hFs2 : ∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
      DslRedWFit WF.fs WF.df Q₀ q (R.B_fs stage la j (some (t - 2)) t))
    (hCka3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      DslRedWFit (fun _ _ => True) WF.df Q₀ q (R.B_cka (some (t - 3)) t))
    (hPrng3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2),
      DslRedWFit (fun _ _ => True) WF.df Q₀ q (R.B_prng (some (t - 3)) t))
    (hFs3 : ∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
      DslRedWFit WF.fs WF.df Q₀ q (R.B_fs stage la j (some (t - 3)) t))
    (hCkaU : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
      DslRedWFit (fun _ _ => True) WF.df Q₀ q (R.B_cka_u tL par))
    (hPrngU : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        DslRedWFit (fun _ _ => True) WF.df Q₀ q (R.B_prng_u tL par t))
    (hFsU : ∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par : Bool,
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la : Bool,
        DslRedWFit WF.fs WF.df Q₀ q (R.B_fs_u stage la j tL par t)) :
    OuterDFDslFitHoles WF qep q AdvDF R where
  challSimDF := ⟨Q₀, hAdvQ₀, hChall⟩
  B_cka2 t ht := ⟨Q₀, hAdvQ₀, hCka2 t ht⟩
  B_prng2 t ht := ⟨Q₀, hAdvQ₀, hPrng2 t ht⟩
  B_fs2 t ht j hj stage la := ⟨Q₀, hAdvQ₀, hFs2 t ht j hj stage la⟩
  B_cka3 t ht := ⟨Q₀, hAdvQ₀, hCka3 t ht⟩
  B_prng3 t ht := ⟨Q₀, hAdvQ₀, hPrng3 t ht⟩
  B_fs3 t ht j hj stage la := ⟨Q₀, hAdvQ₀, hFs3 t ht j hj stage la⟩
  B_cka_u tL htL par := ⟨Q₀, hAdvQ₀, hCkaU tL htL par⟩
  B_prng_u tL htL par t ht := ⟨Q₀, hAdvQ₀, hPrngU tL htL par t ht⟩
  B_fs_u tL htL par t ht j hj stage la := ⟨Q₀, hAdvQ₀, hFsU tL htL par t ht j hj stage la⟩

end FitHolesSec

section OuterCongrSec

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

/-- Discharges all 10 `DeliverForge` congruence obligations of `MapsCongr.SessCongrW` from
`OuterDFUnliftSimHoles` + `OuterDFDslFitHoles` + `sessionCostedReductionsBounded` (zero `hcost`
and zero `qOut` obligations). -/
theorem outerDF_congrW_of_bounded (WF : WFits Pt ℓ) (w qep q : ℕ) (AdvSess : SessAdv ℓ → Prop)
    (AdvDF : Fig8AdvDF Pt ℓ → Prop) (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam)
    (hB : sessionCostedReductionsBounded ℓ C K idA idB Dh encPt encT decT lam qep q R)
    (P : OuterDFRedParams ℓ Pt C K Dh encPt encT decT lam)
    (hs : OuterDFUnliftSimHoles WF w qep q AdvSess AdvDF R P) (hf : OuterDFDslFitHoles WF qep q AdvDF R) :
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, lam⟩
    let D := compileOuterDF w R P
    let gD := gameOf (Fig8DFG Pt ℓ)
    let c := ratchetCostBudgetN q (qep + 1)
    let ok {ιW' : Type} (W' : OracleSpec ιW') [BitCodec W'.Domain] [BitCodec (Σ t : W'.Domain, W'.Range t)]
        [∀ t, Inhabited (W' t)] (WF' : ∀ t : W'.Domain, W'.Range t → Prop) (qOut : ℕ) (T : OracleRAMTransducer) :=
      ∀ {X X'}, AdvDF X' → AdvEqW WF.df X X' →
        AdvEqW WF' (runAdv P_args W' gD () () w q qOut c T (fun _ => X) ())
          (runAdv P_args W' gD () () w q qOut c T (fun _ => X') ())
    let okT {ιW' : Type} (W' : OracleSpec ιW') [BitCodec W'.Domain] [BitCodec (Σ t : W'.Domain, W'.Range t)]
        [∀ t, Inhabited (W' t)] (qOut : ℕ) (T : OracleRAMTransducer) :=
      ∀ {X X'}, AdvDF X' → AdvEqW WF.df X X' →
        AdvEq (runAdv P_args W' gD () () w q qOut c T (fun _ => X) ())
          (runAdv P_args W' gD () () w q qOut c T (fun _ => X') ())
    ok (Fig8DFG Pt ℓ) WF.df q D.challSimDF ∧
    (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), okT (CkaG Pt) (2 + 2 * q) (D.B_cka (some (t - 2)) t)) ∧
    (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), okT (PrngG Pt) (min (2 + 2 * q) (q + 3)) (D.B_prng (some (t - 2)) t)) ∧
    (∀ t ∈ Finset.Ico 2 ((qep + 1) + 2), ∀ j < q, ∀ stage la,
      ok (FsG Pt ℓ) WF.fs (min (2 * q) (q + 2)) (D.B_fs stage la j (some (t - 2)) t)) ∧
    (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), okT (CkaG Pt) (2 + 2 * q) (D.B_cka (some (t - 3)) t)) ∧
    (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), okT (PrngG Pt) (min (2 + 2 * q) (q + 3)) (D.B_prng (some (t - 3)) t)) ∧
    (∀ t ∈ Finset.Ico 3 ((qep + 1) + 2), ∀ j < q, ∀ stage la,
      ok (FsG Pt ℓ) WF.fs (min (2 * q) (q + 2)) (D.B_fs stage la j (some (t - 3)) t)) ∧
    (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
      okT (CkaG Pt) (2 + 2 * q) (D.B_cka_u tL par)) ∧
    (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        okT (PrngG Pt) (min (2 + 2 * q) (q + 3)) (D.B_prng_u tL par t)) ∧
    (∀ tL ∈ admissibleLastLeakGuesses 4 ((qep + 1) + 1), ∀ par,
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q, ∀ stage la,
        ok (FsG Pt ℓ) WF.fs (min (2 * q) (q + 2)) (D.B_fs_u stage la j tL par t)) := by
  have hQOut := outerDFQOutBounds_of_bounded 0 qep q hB
  have hDF0 : ∀ Z : Fig8AdvDF Pt ℓ,
      IsQueryBoundP Z (fun qy => qy.isRight = true) q → (qbClasses Pt ℓ 0 q).df Z := fun Z hZ =>
    hZ.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢
  let mk {ιW' : Type} {W' : OracleSpec ιW'} [BitCodec W'.Domain] [BitCodec (Σ t : W'.Domain, W'.Range t)]
      [∀ t, Inhabited (W' t)] {I' : Iface (atomicSig ℓ Pt) (unifSpec + W')}
      {WF_W' : ∀ t : W'.Domain, W'.Range t → Prop} {Cd' : GameCodec (atomicSig ℓ Pt) (Fig8DFG Pt ℓ)}
      (hI' : WireBij W' I')
      (hIU' : ∀ u, I'.fwdU u = (liftM ((unifSpec + W').query (.inl u)) : OracleComp (unifSpec + W') (unifSpec.Range u)))
      {qOut : ℕ} (p' : SessRedParams ℓ Pt W' C K Dh encPt encT decT lam I')
      (R' : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I')
        (Fig8DFG Pt ℓ) Cd' .unit .unit .bool .bool)
      (hcost : R'.totalCost q ≤ ratchetCostBudgetN q (qep + 1))
      (hs' : SessAdvUnliftSimHoles WF_W' hI' (gameOf (Fig8DFG Pt ℓ)) w q AdvDF p' (fig8ToSessOps K decT R'))
      (hQ' : ∀ Z : Fig8AdvDF Pt ℓ, (qbClasses Pt ℓ 0 q).df Z →
        IsQueryBoundP ((fig8ToSessOps K decT R').eval (fun _ => Z) ()) (fun qy => qy.isRight = true) qOut)
      (hf' : ∃ Q₀, (∀ Z, AdvDF Z → AllGameQueries Q₀ Z) ∧ DslRedWFit WF_W' WF.df Q₀ q R')
      {X X'} (hX' : AdvDF X') (hXX' : AdvEqW WF.df X X') :=
    compileFig8Adv_congrW hI' hIU' _ w q qOut _ AdvDF p' R' hcost hs' (fun Z hZ => hQ' Z (hDF0 Z hZ)) hf' hX' hXX'
  rcases hB with ⟨_, _, _, _, _, _, _, hChallDF, hC2, hC3, hCU, _, _, _⟩
  exact ⟨fun hX' hXX' => mk (fig8SmDFWireBij ℓ Pt) (fig8SmDF_fwdU ℓ Pt) P.challSimDF R.challSimDF
      hChallDF.1 hs.challSimDF hQOut.challSimDF hf.challSimDF hX' hXX',
    fun t ht _ _ hX' hXX' => advEqW_true_iff.mp <| mk (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt)
      (P.B_cka (some (t - 2)) t) (R.B_cka (some (t - 2)) t) (hC2 t ht).1.1 (hs.B_cka2 t ht)
      (hQOut.B_cka2 t ht) (hf.B_cka2 t ht) hX' hXX',
    fun t ht _ _ hX' hXX' => advEqW_true_iff.mp <| mk (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt)
      (P.B_prng (some (t - 2)) t) (R.B_prng (some (t - 2)) t) (hC2 t ht).2.1.1 (hs.B_prng2 t ht)
      (hQOut.B_prng2 t ht) (hf.B_prng2 t ht) hX' hXX',
    fun t ht j hj stage la _ _ hX' hXX' => mk (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt)
      (P.B_fs stage la j (some (t - 2)) t) (R.B_fs stage la j (some (t - 2)) t)
      ((hC2 t ht).2.2 j hj stage la).1 (hs.B_fs2 t ht j hj stage la)
      (hQOut.B_fs2 t ht j hj stage la) (hf.B_fs2 t ht j hj stage la) hX' hXX',
    fun t ht _ _ hX' hXX' => advEqW_true_iff.mp <| mk (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt)
      (P.B_cka (some (t - 3)) t) (R.B_cka (some (t - 3)) t) (hC3 t ht).1.1 (hs.B_cka3 t ht)
      (hQOut.B_cka3 t ht) (hf.B_cka3 t ht) hX' hXX',
    fun t ht _ _ hX' hXX' => advEqW_true_iff.mp <| mk (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt)
      (P.B_prng (some (t - 3)) t) (R.B_prng (some (t - 3)) t) (hC3 t ht).2.1.1 (hs.B_prng3 t ht)
      (hQOut.B_prng3 t ht) (hf.B_prng3 t ht) hX' hXX',
    fun t ht j hj stage la _ _ hX' hXX' => mk (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt)
      (P.B_fs stage la j (some (t - 3)) t) (R.B_fs stage la j (some (t - 3)) t)
      ((hC3 t ht).2.2 j hj stage la).1 (hs.B_fs3 t ht j hj stage la)
      (hQOut.B_fs3 t ht j hj stage la) (hf.B_fs3 t ht j hj stage la) hX' hXX',
    fun tL htL par _ _ hX' hXX' => advEqW_true_iff.mp <| mk (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt)
      (P.B_cka_u tL par) (R.B_cka_u tL par) (hCU tL htL par).1.1 (hs.B_cka_u tL htL par)
      (hQOut.B_cka_u tL htL par) (hf.B_cka_u tL htL par) hX' hXX',
    fun tL htL par t ht _ _ hX' hXX' => advEqW_true_iff.mp <| mk (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt)
      (P.B_prng_u tL par t) (R.B_prng_u tL par t) ((hCU tL htL par).2 t ht).1.1
      (hs.B_prng_u tL htL par t ht) (hQOut.B_prng_u tL htL par t ht) (hf.B_prng_u tL htL par t ht) hX' hXX',
    fun tL htL par t ht j hj stage la _ _ hX' hXX' => mk (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt)
      (P.B_fs_u stage la j tL par t) (R.B_fs_u stage la j tL par t)
      (((hCU tL htL par).2 t ht).2 j hj stage la).1 (hs.B_fs_u tL htL par t ht j hj stage la)
      (hQOut.B_fs_u tL htL par t ht j hj stage la) (hf.B_fs_u tL htL par t ht j hj stage la) hX' hXX'⟩

omit [BitCodec Pt] [Inhabited Pt] in
/-- Pure-DSL `OuterDFCongrW` on `dslMaps q R` directly from `OuterDFDslFitHoles` + query bound on
`AdvDF`. -/
theorem outerDF_dsl_congrW (WF : WFits Pt ℓ) (Kc : Classes Pt ℓ) (qep q : ℕ)
    (hqDF : ∀ Z, Kc.df Z → IsQueryBoundP Z (fun qy => qy.isRight = true) q)
    (R : SessionCostedReductions Pt ℓ C K idA idB Dh encPt encT decT lam)
    (hf : OuterDFDslFitHoles WF qep q Kc.df R) : OuterDFCongrW WF Kc qep q (dslMaps q R) :=
  let mk {ιW' : Type} {W' : OracleSpec ιW'} {I' : Iface (atomicSig ℓ Pt) (unifSpec + W')}
      {WF_W' : ∀ t : W'.Domain, W'.Range t → Prop}
      {Cd' : GameCodec (atomicSig ℓ Pt) (Fig8DFG Pt ℓ)}
      (hIU : ∀ u, I'.fwdU u = (liftM ((unifSpec + W').query (.inl u)) : OracleComp (unifSpec + W') (unifSpec.Range u)))
      (R' : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I')
        (Fig8DFG Pt ℓ) Cd' .unit .unit .bool .bool)
      (hfit : ∃ Q₀, (∀ Z, Kc.df Z → AllGameQueries Q₀ Z) ∧ DslRedWFit WF_W' WF.df Q₀ q R')
      {X X'} (hX' : Kc.df X') (hXX' : AdvEqW WF.df X X') :
      AdvEqW WF_W' (R'.eval (fun _ => X) ()) (R'.eval (fun _ => X') ()) :=
    let ⟨_, hAdvQ₀, hFit⟩ := hfit
    dsl_congrW (I := withAtomicSmp I') hIU hFit (hqDF X' hX') (hAdvQ₀ X' hX') hXX'
  { challSimDF := fun {_ _} hX' hXX' => mk (fig8SmDF_fwdU ℓ Pt) R.challSimDF hf.challSimDF hX' hXX'
    B_cka2 := fun t ht {_ _} hX' hXX' => advEqW_true_iff.mp <|
      mk (ckaTarget_fwdU ℓ Pt) (R.B_cka (some (t - 2)) t) (hf.B_cka2 t ht) hX' hXX'
    B_prng2 := fun t ht {_ _} hX' hXX' => advEqW_true_iff.mp <|
      mk (prngTarget_fwdU ℓ Pt) (R.B_prng (some (t - 2)) t) (hf.B_prng2 t ht) hX' hXX'
    B_fs2 := fun t ht j hj stage la {_ _} hX' hXX' =>
      mk (fsaeadHeader_fwdU ℓ Pt) (R.B_fs stage la j (some (t - 2)) t) (hf.B_fs2 t ht j hj stage la) hX' hXX'
    B_cka3 := fun t ht {_ _} hX' hXX' => advEqW_true_iff.mp <|
      mk (ckaTarget_fwdU ℓ Pt) (R.B_cka (some (t - 3)) t) (hf.B_cka3 t ht) hX' hXX'
    B_prng3 := fun t ht {_ _} hX' hXX' => advEqW_true_iff.mp <|
      mk (prngTarget_fwdU ℓ Pt) (R.B_prng (some (t - 3)) t) (hf.B_prng3 t ht) hX' hXX'
    B_fs3 := fun t ht j hj stage la {_ _} hX' hXX' =>
      mk (fsaeadHeader_fwdU ℓ Pt) (R.B_fs stage la j (some (t - 3)) t) (hf.B_fs3 t ht j hj stage la) hX' hXX'
    B_cka_u := fun tL htL par {_ _} hX' hXX' => advEqW_true_iff.mp <|
      mk (ckaTarget_fwdU ℓ Pt) (R.B_cka_u tL par) (hf.B_cka_u tL htL par) hX' hXX'
    B_prng_u := fun tL htL par t ht {_ _} hX' hXX' => advEqW_true_iff.mp <|
      mk (prngTarget_fwdU ℓ Pt) (R.B_prng_u tL par t) (hf.B_prng_u tL htL par t ht) hX' hXX'
    B_fs_u := fun tL htL par t ht j hj stage la {_ _} hX' hXX' =>
      mk (fsaeadHeader_fwdU ℓ Pt) (R.B_fs_u stage la j tL par t) (hf.B_fs_u tL htL par t ht j hj stage la) hX' hXX' }

end OuterCongrSec

/-- **Direct `LinkSlices.OuterDFCongrW` closer on `v1SessionRedsHaltedClamped`** (both RAM `toMaps`
and pure-DSL `dslMaps`) for `OuterDFSlice.congr_outerDF`. -/
theorem outerDF_slice_congrW_clamped {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hWin : RAMWordWindow w) (WF : WFits Pt ℓ) (Kc : Classes Pt ℓ)
    (PF : SessionFamilyParams ℓ Pt w (pos_of_ramWordWindow hWin))
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ)
    (P : OuterDFRedParams ℓ Pt C K Dh encPt encT decT 0)
    (hPF : (PF C K idA idB Dh encPt encT decT 0 qep q).outerDF = P)
    (hs : OuterDFUnliftSimHoles WF w qep q Kc.sess Kc.df
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q) P)
    (hf : OuterDFDslFitHoles WF qep q Kc.df
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)) :
    OuterDFCongrW WF Kc qep q
      ((compileSessionReds (pos_of_ramWordWindow hWin) C K idA idB Dh encPt encT decT 0 qep q
        (PF C K idA idB Dh encPt encT decT 0 qep q)).toMaps
        (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w q qep) ∧
    OuterDFCongrW WF Kc qep q
      (dslMaps q
        (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)) := by
  have hB := v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10⟩ :=
    outerDF_congrW_of_bounded WF w qep q Kc.sess Kc.df _ hB P hs hf
  refine ⟨?_, outerDF_dsl_congrW WF Kc qep q ?_ _ hf⟩
  · dsimp only [compileSessionReds, CryptoVerification.E2E.RAM.SessionRAMReds.toMaps]
    rw [hPF]; exact ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10⟩
  · intro Z hZ
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hAdv⟩ := hs.challSimDF.holes
    exact (hAdv Z hZ).1

end OuterDFBundle

end Computational.Proofs.WordRAM.Session.OuterDFCongrW
