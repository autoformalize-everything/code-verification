/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsReSamp  -- proof-setup: allow-public-import statements use FsAdv1Code/FsAdv2Code/FsCoin2CodeR/FsCompileCodeR/compileFsRAMRedsR/fsSampFn
public import Computational.Proofs.WordRAM.Session.MapsCongr  -- proof-setup: allow-public-import statements use AdvEq/AdvEqW/PrgEq/WFits/Classes/FsAgreeW
import Computational.Proofs.ReductionDsl.FsAtomicBounds
import Computational.Proofs.ReductionDsl.MacroLift
import Computational.Proofs.WordRAM.Form1.AdvTransfer
import Computational.Proofs.WordRAM.Form1.QueryCapTransfer
import Computational.Proofs.WordRAM.Session.FsQueryCaps
import Computational.Proofs.WordRAM.Session.WireTransport
import ProofLib.Solvers

/-!
# `WFit` & reachable-query (`Q` / `QT`) FS simulation and `MapsCongr.FsAgreeW` (`FsSimW`, SC2)

Untrusted, proofs only. Replaces the unrelativized `FsAdv1Sim` / `FsAdv2Sim` / `FsCoin2SimR`
simulation structures with **`WFit`-indexed, reachable-query-restricted** structures (`FsAdv1SimW`,
`FsAdv2SimW`, `FsCoin2SimRW`, `FsCompileSimRW`, `FsInstSimRW`) aligned with SC3's shared
`MapsCongr.WFits` / `AdvEqW` / `FsAgreeW` interface.

## Why `WFit` + `Q` / `QT` is required for `w = 64` satisfiability

1. **Reachable target queries (`Q` / `QT`)**: `fsPadIface` and `fsCoinPadIfaceR` include rest-padding
   tags `padRest` for uncovered `SessOp`s (such as `.spqr .chain` with `SpqrChainV` list inputs) and
   tabled `.sym .signalMsgEncode` (unbounded byte-list output). An unrelativized `∀ g' x'` answer-fit
   obligation fails at `w = 64` on `2 ^ 64`-length `SpqrChainV`/list inputs, whereas the 9 reductions
   of `fsCostedRedsInst` never invoke `padRest` (`Q (.inr _) _ = False`) and only invoke `fsTbl` on
   width-bounded ratchet headers/plaintexts (`ℓ`-bounded).
2. **`W`-answer-fit (`WFit` / `WFits`)**: Stateful challengers for `FsPubG` carry `ℕ` epoch/message
   counters (which an unconstrained challenger could set to `2 ^ 64`, overflowing 64-bit `sLay` at
   `w = 64`), and `WireG` carries variable-length `List (BitVec 8)` plaintexts. Indexing agreement by
   `WF : WFits Pt ℓ` restricts challenger replies on `FsPubG`, `SlotG`, and `WireG` to `WF.pub`,
   `WF.slot`, and `WF.wire` (`wireGameFit` on `lWire`), while `SaltPrfG` (`lSaltRed`) returns
   fixed-size 96-byte `DerivedMessageKeys` (`WFit = fun _ _ => True`, recovering plain `AdvEq`).
3. **66-byte `lIds` retract on `lWireRed`**: `wireOtccaTargetIface` applies `fitBytesN 66` to
   associated data; `FsExtCode.lWireRedR_gen` proves unconditionally that `lWireRed` only ever
   queries `wireOtccaTargetIfaceR` on 66-byte `lIds` payloads, where `WireSurj` is an exact retract.
4. **Word-by-word coins (`DEqS`)**: At `w = 64` under `RAMMacros.none`, 128/256/512-bit uniform draws
   are compiled via `fsSampFn` (`UnifSampRandAtomic.atomicBaseRand`), agreeing with DSL single-draw
   samplers up to `DEqS` / `=ᵈ` (`AdvEqW` / `PrgEq`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.FsSimW

open OracleComp OracleSpec
open _root_.CryptoGames (Party)
open _root_.CryptoGames.FSAEAD.Thm5 (slotToHybridHopIndex)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open _root_.CryptoVerification.E2E (FsMaps FsPubAdv SlotAdv fsRatchetCostBudgetN
  ratchetFsAdapterBudgetN)
open _root_.CryptoVerification.E2E.RAM (FsG FsPubG SaltPrfG SessPrimArgs SlotG WireG advCls advDflt
  advWire advWire2 coinCls coinDflt coinWire2 fsQ gameOf runAdv runAdv2 runCoin2)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (FsAdv FsCostedReds evalTwoStage1 fsSlotCount)
open _root_.MainSecurity (BitCodec GameWireCodec OracleRAMTransducer RAMMacros RAMProgram
  RAMSnapshot RAMTransducerMid TransducerWireSpec TwoStageRAMTransducer TwoStageWireSpec WireCodec
  capDec capQ evalRAMPhase runRAMHandleLoop runRAMStage1Loop)
open _root_.ReductionDsl (BV256 Comp CostedReduction Env GameCodec Iface Mid Ops Sig
  TwoStageCostedReduction Ty atomicFsOps atomicSig coinOnlyBaseIface fsaeadPubTargetIface
  saltPrfTargetIface slotOtccaTargetIface wireOtccaTargetIface)
open SessionPrim (SessPrimQuery sessPrimSpec)
open Computational.Proofs.ReductionDsl.FsAtomicBounds (fsCostedRedsInst_bounds)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst)
open Computational.Proofs.ReductionDsl.MacroLift (dummyTwoStageRed guardTwoStageRed)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl TEmbed WireBij inlRed2_eval1 inlRed2_eval2
  liftC liftRed liftRed2 simulateQ_liftRed_eval withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryPad (coinEmb coinWireBij fsCov padCoinIface padIface
  padRestC padRestL sessDomIn)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.CompileRed (DesSerOK PhaseCode RedCode compilePhase
  phaseFuel phaseOK_of_genOKC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries AnswersInSInvQ DesSerOKG
  RedGenOK1 RedHolesRB answersInSInvQ_comp_wireBridge compQFit compileRedB kernel_eq_phasesR_qIn
  phaseOKG_coup phaseOKG_of_genOKC run_eq_of_implA_q wireRedR_queriesWithin_qIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (AnswersInOpt RedGenOK
  TargetAnswersInSInvQ TargetQueriesWithin answersInOpt_comp_wireBridge compileRed2B
  coup_opt_of_implA runRAMHandleLoop_coupNQ run_simulateQ_tGuard support_simulateQ_opt_subset
  tGuard tGuard_elim_stateful)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB ExtCodeC GenOKC compLen compReq
  compileComp)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.ExprCompileOn (ExtOKOn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp numRegs wireBridge wireEval
  wireSpec)
open Computational.Proofs.WordRAM.Compile.Simulation (Coup optionT_bind_congr simulateQ_wireRedR
  wireRedR)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.StatefulChal (answersIn_implA implA)
open Computational.Proofs.WordRAM.Compile.Transducer (phaseOK_coup)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel runRAMStage1Loop_inl
  runRAMStage1Loop_inr_succ runRAMStage1Loop_inr_zero runRAMStage1Loop_pure simulateQ_wireEval1
  simulateQ_wireEval2 wireChDone wireEval2 wireRun1 wireRun1_inl wireRun1_inr_succ
  wireRun1_inr_zero wireRun1_pure)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR reSampR2
  totalCost_reSampR totalCost_reSampR2 totalQueries_reSampR totalQueries_reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif DEqS eval_reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (capChalS capQ_eq_self run_simulateQ_capQ)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (capChal simulateQ_capQ)
open Computational.Proofs.WordRAM.Session.FsAssembly (FsAdv1Code FsAdv2Code fsCovAdv fsCovCoin
  fsDslMaps fsLiftRest1 fsLiftRest2 fsPadIface fsPadSurj fsTblAdv fsTblCoin)
open Computational.Proofs.WordRAM.Session.FsQueryCaps (fsTblAdv_advCls0_false fsTblAdv_one_le_cost
  fsTblCoin_one_le_cost liftRed2_advCls_queryBound liftRed2_coinCls_queryBound
  liftRed_advCls_queryBound)
open Computational.Proofs.WordRAM.Session.FsReSamp (FsCoin2CodeR FsCompileCodeR coinOnlyBaseIfaceR
  compileFsRAMRedsR evalTwoStage1_reSampR2 evalTwoStage1_reSampR2_coin fsCoinBijR fsCoinPadIfaceR
  fsLiftCoin2R fsSampFn fsaeadPubTargetIfaceR fsaeadPubWireSurjR saltPrfTargetIfaceR
  saltPrfWireSurjR slotOtccaTargetIfaceR slotOtccaWireSurjR wireOtccaSurjR wireOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsWireSurj (coinOnlyBaseIface_fwdU
  fsaeadPubTargetIface_fwdU saltPrfTargetIface_fwdU slotOtccaTargetIface_fwdU
  wireOtccaTargetIface_fwdU)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT wireBridgeT_toQueryImpl)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (compileJ_eval_wire liftRestRed_eval)
open Computational.Proofs.WordRAM.Session.LiftCompilePad (ansOK_fsTbl_simAdv ansOK_fsTbl_simCoin
  coin_bridgeCompat padWireSurj pad_bridgeCompat)
open Computational.Proofs.WordRAM.Session.LiftCompileSess2 (simulateQ_liftRestRed2_run)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW Classes FsAgreeW ImplWFit PrgEq
  WFits advCoin advEqW_true_iff)
open Computational.Proofs.WordRAM.Session.WireBijIso (WireIso.ofBij)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireIso.ofSurj WireSurj)
open Computational.Proofs.WordRAM.Session.WireTransport (eval1_transport eval2_transport)

/-! ## 1. Generic target-guard & reachable-query helpers -/

section GenericHelpers

/-- Target-level answer predicate induced by `A : AnsPred J`: every preimage `(g, x)` of `i` under
`J.enc` decodes `u` inside `A g x`. -/
@[expose] def encAnsPred {S : Sig} {ι : Type} {T : OracleSpec ι} (J : Iface S T) (A : AnsPred J)
    (i : ι) (u : T i) : Prop :=
  ∀ (g : J.Tag) (x : (J.dom g).denote) (he : J.enc g x = i), A g x (J.dec g x (he ▸ u))

open Classical in
private theorem of_mem_support_tGuard {ι : Type} {T : OracleSpec ι}
    {AT : ∀ i : ι, T i → Prop} {i : ι} {u : T i}
    (hu : some u ∈ support (tGuard T AT i).run) : AT i u := by
  simp [tGuard, OptionT.run_bind, Option.elimM, OptionT.run_lift] at hu
  obtain ⟨u', hu'⟩ := hu
  split_ifs at hu' with h <;> simp_all

/-- `tGuard T (encAnsPred J A)` satisfies `AnswersInOpt` on `wireBridge J` unconditionally. -/
theorem answersInOpt_tGuard_encAnsPred {S : Sig} {ι : Type} {T : OracleSpec ι} (J : Iface S T)
    (A : AnsPred J) :
    AnswersInOpt (tGuard T (encAnsPred J A) ∘ₛ wireBridge J) A :=
  answersInOpt_comp_wireBridge (tGuard T (encAnsPred J A)) A fun g x _ hu =>
    of_mem_support_tGuard hu g x rfl

/-- Pathwise target-query validity along an `OracleComp T α`. -/
@[expose] def AllTargetQueries {ι : Type} {T : OracleSpec ι} (QT : ι → Prop) {α : Type}
    (oa : OracleComp T α) : Prop :=
  OracleComp.construct (C := fun _ => Prop) (fun _ => True) (fun i _ r => QT i ∧ ∀ u, r u) oa

open Classical in
/-- `AllTargetQueries QT oa` transfers through `(simulateQ (tGuard T AT) oa).run` at zero weight. -/
theorem targetQueriesWithin_tGuard_of_all {ι : Type} {T : OracleSpec ι} (QT : ι → Prop)
    (AT : ∀ i : ι, T i → Prop) {α : Type} (oa : OracleComp T α)
    (hQ : AllTargetQueries QT oa) :
    TargetQueriesWithin T QT (fun _ => 0) (simulateQ (tGuard T AT) oa).run 0 := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [TargetQueriesWithin, construct_pure]
  | query_bind i mx ih =>
    simp only [AllTargetQueries, construct_query_bind] at hQ
    obtain ⟨hqi, hcont⟩ := hQ
    rw [run_simulateQ_tGuard]
    simp only [TargetQueriesWithin, construct_query_bind]
    refine ⟨Nat.le_refl 0, hqi, fun u => ?_⟩
    by_cases hAu : AT i u
    · simp only [hAu, ↓reduceIte]
      exact ih u (hcont u)
    · simp [hAu, construct_pure]

private theorem dec_cast_mem_support {S : Sig} {ι : Type} {T : OracleSpec ι} (J : Iface S T)
    {ι' : Type} {spec' : OracleSpec ι'}
    {A : AnsPred J} (impl : QueryImpl T (OracleComp spec'))
    {g' : J.Tag} {x' : (J.dom g').denote} {i : ι}
    (he : J.enc g' x' = i) {u : T i} (hu : u ∈ support (impl i))
    (h : ∀ v ∈ support (impl (J.enc g' x')), A g' x' (J.dec g' x' v)) :
    A g' x' (J.dec g' x' (he ▸ u)) := by
  subst he
  exact h u hu

private theorem chal_cast_ansBack {ℓ : ℕ} {Pt ιW : Type} {W : OracleSpec ιW} {α : Type}
    {i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain} {t : W.Domain}
    (he : i = .inr (.inr t))
    {dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → α}
    {ansBack : W.Range t → α} (hdec : HEq dec ansBack)
    {y : W.Range t} {P_a : α → Prop} (hy : P_a (ansBack y)) :
    P_a (dec (he ▸ y)) := by
  subst he
  cases hdec
  exact hy

private theorem comp_queries_zero {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp O J Γ t) :
    c.queries (fun _ => 0) (fun _ => 0) = 0 := by
  induction c <;> simp [Comp.queries, *]

private theorem totalQueries_zero {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι}
    {J : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O J G Cd rIn aIn aOut out) (qF : ℕ) :
    R.totalQueries (fun _ => 0) (fun _ => 0) qF ≤ 0 := by
  simp [CostedReduction.totalQueries, comp_queries_zero]

private theorem simulateQ_inl_eq_liftM {ιW : Type} (W : OracleSpec ιW) {α : Type}
    (p : ProbComp α) :
    simulateQ
      (fun n => (liftM ((unifSpec + W).query (.inl n)) :
        OracleComp (unifSpec + W) (unifSpec.Range n)) : QueryImpl unifSpec _) p =
      (liftM p : OracleComp (unifSpec + W) α) := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n mx ih =>
    simp only [simulateQ_bind, simulateQ_spec_query]
    refine bind_congr fun u => ih u

private theorem support_simulateQ_liftM_probComp {ιW : Type} {W : OracleSpec ιW}
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) {α : Type} (oa : ProbComp α) :
    ∀ (s : σ), Inv s →
      ∀ q ∈ support ((simulateQ impl (liftM oa : OracleComp (unifSpec + W) α)).run s),
        q.1 ∈ support (liftM oa : OracleComp (unifSpec + W) α) ∧ Inv q.2 := by
  rw [← simulateQ_inl_eq_liftM W oa]
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s hs q hq
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hq ⊢
    subst hq
    exact ⟨rfl, hs⟩
  | query_bind n k ih =>
    intro s hs q hq
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query, support_bind,
      Set.mem_iUnion, exists_prop] at hq ⊢
    obtain ⟨z, hz, hqk⟩ := hq
    obtain ⟨hq1, hq2⟩ := ih z.1 z.2 (hFit.coin_inv n s hs z hz) q hqk
    exact ⟨⟨z.1, by simp, hq1⟩, hq2⟩

private theorem bind_eval1_eq_evalTwoStage1 {S : Sig} {O : Ops S} {ι κ : Type}
    {T : OracleSpec ι} {I : Iface S T} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut .unit .unit out)
    (fuel : ℕ) {d₁ d₂ : aOut.denote} (hd : d₁ = d₂)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (R.eval1 A x fuel d₁ >>= fun o => R.eval2 o.2 () fuel d₁) = evalTwoStage1 R fuel d₂ A x := by
  subst hd
  unfold evalTwoStage1
  exact bind_congr fun ⟨_, _⟩ => rfl

end GenericHelpers

/-! ## 1B. Pause-query-indexed (`t : κ`) 2-stage simulation (`RedHoles2NYBT`)

In two-stage games whose wire response codec `ws.game.decR t` is untagged per-arm (such as
`gameOf (FsPubG Pt ℓ)`), `R.resume` only executes after `R.handlePre` paused on a specific game
query `t` (both `TwoStage.Mid.paused t` and `RAMTransducerMid.paused t` carry `t`). Indexing `InvP`
and `ReachP` by `t : G.Domain` threads the exact paused query `t` from `handlePre` into `resume`. -/

section TwoStageT

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- Reachability of DSL states with pause-query-indexed `ReachP : G.Domain → R.π → R.σ → Prop`. -/
structure ReachOK2QYT (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (Ans : AnsPred I) (Q_in : G.Domain → Prop) (YOK : rIn2.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop)
    (ReachP : G.Domain → R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote) : Prop where
  rInit : ∀ v ∈ gsupp I Ans (wireEval R.init (.cons x .nil)), Reach1 q₁ v.2
  rPre : ∀ n s, n < q₁ → Reach1 (n + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp I Ans (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil))),
      Sum.elim (fun u => Reach1 n u.2) (fun u => ReachP t u.2.1 u.2.2) v
  rCD : ∀ n s, n ≤ q₁ → Reach1 n s → Reach2 q₂ s
  rRes : ∀ t pv s, Q_in t → ReachP t pv s → ∀ y, YOK y →
    ∀ v ∈ gsupp I Ans (wireEval R.resume (.cons s (.cons pv (.cons y .nil)))), Reach2 q₂ v.2
  rPost : ∀ n s, n < q₂ → Reach2 (n + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp I Ans (wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil))), Reach2 n v.2

/-- `GenOKC`-direct 1-stage compiler holes (`RedHolesRBG`), generalizing `RedHolesRB` so
reductions with step-varying loop bounds (e.g. `CompXBSum` on `sampleIdealComp`) discharge `gStep`
directly without going through uniform `CompXB.iter`. Every `RedHolesRB` lifts via `.ofRB`. -/
structure RedHolesRBG (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel : Nat) : Prop where
  extOK : ExtOKOn (fun _ => False) w M enc B E
  gInit : 28 ≤ B → 23 * w + 30 ≤ 128 * B → ∃ X,
    GenOKC w M enc A B (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) X
      R.init ∧
    X (.cons x .nil) ≤ rc.init.xMax
  gStep : 28 ≤ B → 23 * w + 30 ≤ 128 * B → ∃ X,
    GenOKC w M enc A B (compileComp w E EC R.handle) (compLen E EC R.handle)
      (compReq E EC R.handle) X R.handle ∧
    ∀ n q snap s, n < qFuel → Q_in q → InvN (n + 1) snap s → Reach (n + 1) s →
      X (.cons s (.cons (Cd.qenc q) .nil)) ≤ rc.step.xMax
  gFin : 28 ≤ B → 23 * w + 30 ≤ 128 * B → ∃ X,
    GenOKC w M enc A B (compileComp w E EC R.finish) (compLen E EC R.finish)
      (compReq E EC R.finish) X R.finish ∧
    ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
      X (.cons s (.cons b .nil)) ≤ rc.fin.xMax
  reqInit : compReq E EC R.init ≤ rc.init.room
  reqStep : compReq E EC R.handle ≤ rc.step.room
  reqFin : compReq E EC R.finish ≤ rc.fin.room
  dsInit : DesSerOK I w M enc rc.init (compilePhase w E EC rc.init R.init) (compLen E EC R.init)
    (B * R.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn.encode x)
    (.prod aIn R.σ) (.cons x .nil : Env [rIn]) id
    (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
      ws.cAIn.decodeOut p.1 = q.1 ∧ InvN qFuel p.2 q.2)
  dsStep : ∀ n q snap s, n < qFuel → Q_in q → InvN (n + 1) snap s → Reach (n + 1) s →
    DesSerOKG I w M enc A rc.step (compilePhase w E EC rc.step R.handle) (compLen E EC R.handle)
      (B * R.handle.cost + rc.step.xMax) snap (ws.game.encQ q) R.handle
      (.cons s (.cons (Cd.qenc q) .nil) : Env [R.σ, Cd.Q]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (v : Cd.R.denote × R.σ.denote) =>
        ws.game.decR q p.1 = Cd.rdec q v.1 ∧ InvN n p.2 v.2)
  dsFin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
    DesSerOKG I w M enc A rc.fin (compilePhase w E EC rc.fin R.finish) (compLen E EC R.finish)
      (B * R.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode b) R.finish
      (.cons s (.cons b .nil) : Env [R.σ, aOut]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o)
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsStep : ∀ n q snap s, n < qFuel → Q_in q → InvN (n + 1) snap s → Reach (n + 1) s →
    compFitsW w enc A R.handle (.cons s (.cons (Cd.qenc q) .nil))
  fitsFin : ∀ n snap s b, n ≤ qFuel → InvN n snap s → Reach n s →
    compFitsW w enc A R.finish (.cons s (.cons b .nil))
  reachInit : ∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2
  reachStep : ∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
    ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2

/-- Lift a `CompXB`-based `RedHolesRB` directly into `RedHolesRBG`. -/
theorem RedHolesRBG.ofRB {B w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {Q_in : G.Domain → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    {R : CostedReduction O I G Cd rIn aIn aOut out} {rc : RedCode}
    {ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote}
    {InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop} {Reach : Nat → R.σ.denote → Prop}
    {x : rIn.denote} {qFuel : Nat}
    (h : RedHolesRB B w M enc A Q_in E EC R rc ws InvN Reach x qFuel) :
    RedHolesRBG B w M enc A Q_in E EC R rc ws InvN Reach x qFuel where
  extOK := h.extOK
  gInit hB hw := let ⟨X, hX, hb⟩ := h.xInit; ⟨X, (h.gen hB hw).init hX, hb⟩
  gStep hB hw := let ⟨X, hX, hb⟩ := h.xStep; ⟨X, (h.gen hB hw).handle hX, hb⟩
  gFin hB hw := let ⟨X, hX, hb⟩ := h.xFin; ⟨X, (h.gen hB hw).finish hX, hb⟩
  reqInit := h.reqInit
  reqStep := h.reqStep
  reqFin := h.reqFin
  dsInit := h.dsInit
  dsStep := h.dsStep
  dsFin := h.dsFin
  fitsInit := h.fitsInit
  fitsStep := h.fitsStep
  fitsFin := h.fitsFin
  reachInit := h.reachInit
  reachStep := h.reachStep

theorem compileRedB_eval_eqR_stateful_q_gen {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {E : ExtCode O} {EC : ExtCodeC O I}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode)
    (ws : TransducerWireSpec G (wireSpec I) T rIn.denote aIn.denote aOut.denote out.denote)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop) (Reach : Nat → R.σ.denote → Prop)
    (x : rIn.denote) (qFuel qOut : Nat)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (wt : I.Tag → Nat) (wsmp : I.smp.Samp → Nat)
    (h : RedHolesRBG B w M enc A Q_in E EC R rc ws InvN Reach x qFuel)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (hbr : ws.bridge.toQueryImpl = wireBridge I)
    (hQinit : compQFit A Q R.init (.cons x .nil))
    (hQstep : ∀ n t s, n < qFuel → Q_in t → Reach (n + 1) s →
      compQFit A Q R.handle (.cons s (.cons (Cd.qenc t) .nil)))
    (hQfin : ∀ n s b, n ≤ qFuel → Reach n s →
      compQFit A Q R.finish (.cons s (.cons b .nil)))
    (hqOut : R.totalQueries wt wsmp qFuel ≤ qOut)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, IsQueryBoundP (Adv a) (fun q => q.isRight = true) qFuel)
    (hG : ∀ a, AllGameQueries Q_in (Adv a))
    {ι' : Type} {spec' : OracleSpec ι'} {σ : Type}
    (chal : QueryImpl T (StateT σ (OracleComp spec'))) (Inv : Nat → σ → Prop)
    (hA : AnswersInSInvQ (chal ∘ₛ wireBridge I) Q wt A Inv) (s₀ : σ) (hs₀ : Inv qOut s₀) :
    (simulateQ chal ((compileRedB B w E EC R rc).eval w M ws Adv x qFuel)).run s₀ =
      (simulateQ chal (R.eval Adv x)).run s₀ := by
  obtain ⟨XI, gI, hXIb⟩ := h.gInit hB hw
  obtain ⟨XS, gS, hXSb⟩ := h.gStep hB hw
  obtain ⟨XF, gF, hXFb⟩ := h.gFin hB hw
  have hK : simulateQ (implA I A) ((compileRedB B w E EC R rc).evalKernel w M ws Adv x qFuel) =
      simulateQ (implA I A) (wireRedR R Adv x) := by
    refine kernel_eq_phasesR_qIn R w M enc A Q_in _ _ _ _ _ _ ws InvN Reach x qFuel
      h.reachInit h.reachStep ?_ ?_ ?_ Adv hAdv hG (implA I A) (answersIn_implA A)
    · exact phaseOK_of_genOKC gI rc.init h.reqInit _ _ _ hXIb _ _ h.dsInit h.fitsInit
    · intro n q snap s hn hq hs hR
      exact phaseOKG_of_genOKC gS rc.step h.reqStep _ _ _ (hXSb n q snap s hn hq hs hR) _ _
        (h.dsStep n q snap s hn hq hs hR) (h.fitsStep n q snap s hn hq hs hR)
    · intro n snap s b hn hs hR
      exact phaseOKG_of_genOKC gF rc.fin h.reqFin _ _ _ (hXFb n snap s b hn hs hR) _ _
        (h.dsFin n snap s b hn hs hR) (h.fitsFin n snap s b hn hs hR)
  have hQW := wireRedR_queriesWithin_qIn A Q_in Q wt wsmp R Reach x qFuel qOut h.reachInit
    h.reachStep hQinit hQstep hQfin hqOut Adv hAdv hG
  have hEq := run_eq_of_implA_q A Q wt qOut (chal ∘ₛ wireBridge I) Inv hA ws.cOut.defaultVal hK
    hQW s₀ hs₀
  rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireRedR] at hEq
  rw [OracleRAMTransducer.eval, hbr]
  exact hEq

/-- Pause-query-indexed (`InvP t` / `ReachP t`) named holes of `compileRed2B`, taking `GenOKC`
directly on each of the 6 phases. -/
structure RedHoles2NYBT (B w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (A : AnsPred I) (Q_in : G.Domain → Prop) (YOK : rIn2.denote → Prop)
    (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : G.Domain → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop)
    (ReachP : G.Domain → R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote) : Prop where
  extOK : ExtOKOn (fun _ => False) w M enc B E
  gInit : 28 ≤ B → 23 * w + 30 ≤ 128 * B → ∃ X,
    GenOKC w M enc A B (compileComp w E EC R.init) (compLen E EC R.init) (compReq E EC R.init) X
      R.init ∧
    X (.cons x .nil) ≤ rc.init.xMax
  gPre : 28 ≤ B → 23 * w + 30 ≤ 128 * B → ∃ X,
    GenOKC w M enc A B (compileComp w E EC R.handlePre) (compLen E EC R.handlePre)
      (compReq E EC R.handlePre) X R.handlePre ∧
    ∀ n t snap s, Q_in t → n < q₁ → Inv1 (n + 1) snap s →
      Reach1 (n + 1) s → X (.cons s (.cons (Cd.qenc t) .nil)) ≤ rc.pre.xMax
  gCD : 28 ≤ B → 23 * w + 30 ≤ 128 * B → ∃ X,
    GenOKC w M enc A B (compileComp w E EC R.chDone) (compLen E EC R.chDone)
      (compReq E EC R.chDone) X R.chDone ∧
    ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
      X (.cons s (.cons b .nil)) ≤ rc.cd.xMax
  gRes : 28 ≤ B → 23 * w + 30 ≤ 128 * B → ∃ X,
    GenOKC w M enc A B (compileComp w E EC R.resume) (compLen E EC R.resume)
      (compReq E EC R.resume) X R.resume ∧
    ∀ t snap pv s y, Q_in t → YOK y → InvP t snap pv s →
      ReachP t pv s → X (.cons s (.cons pv (.cons y .nil))) ≤ rc.res.xMax
  gPost : 28 ≤ B → 23 * w + 30 ≤ 128 * B → ∃ X,
    GenOKC w M enc A B (compileComp w E EC R.handlePost) (compLen E EC R.handlePost)
      (compReq E EC R.handlePost) X R.handlePost ∧
    ∀ n t snap s, Q_in t → n < q₂ → Inv2 (n + 1) snap s → Reach2 (n + 1) s →
      X (.cons s (.cons (Cd.qenc t) .nil)) ≤ rc.post.xMax
  gFin : 28 ≤ B → 23 * w + 30 ≤ 128 * B → ∃ X,
    GenOKC w M enc A B (compileComp w E EC R.finish) (compLen E EC R.finish)
      (compReq E EC R.finish) X R.finish ∧
    ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s →
      Reach2 n s → X (.cons s (.cons b (.cons y .nil))) ≤ rc.fin.xMax
  reqInit : compReq E EC R.init ≤ rc.init.room
  reqPre : compReq E EC R.handlePre ≤ rc.pre.room
  reqCD : compReq E EC R.chDone ≤ rc.cd.room
  reqRes : compReq E EC R.resume ≤ rc.res.room
  reqPost : compReq E EC R.handlePost ≤ rc.post.room
  reqFin : compReq E EC R.finish ≤ rc.fin.room
  dsInit : DesSerOK I w M enc rc.init (compilePhase w E EC rc.init R.init) (compLen E EC R.init)
    (B * R.init.cost + rc.init.xMax) (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x)
    (.prod aIn R.σ) (.cons x .nil : Env [rIn]) id
    (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
      ws.cAIn.decodeOut p.1 = q.1 ∧ Inv1 q₁ p.2 q.2)
  dsPre : ∀ n t snap s, Q_in t → n < q₁ → Inv1 (n + 1) snap s → Reach1 (n + 1) s →
    DesSerOKG I w M enc A rc.pre (compilePhase w E EC rc.pre R.handlePre)
      (compLen E EC R.handlePre) (B * R.handlePre.cost + rc.pre.xMax) snap (ws.game.encQ t)
      R.handlePre (.cons s (.cons (Cd.qenc t) .nil) : Env [R.σ, Cd.Q]) id
      (PreRel R t ws.game ws.cCh (Inv1 n) (InvP t))
  dsCD : ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
    DesSerOKG I w M enc A rc.cd (compilePhase w E EC rc.cd R.chDone) (compLen E EC R.chDone)
      (B * R.chDone.cost + rc.cd.xMax) snap (ws.cAOut.encode b) R.chDone
      (.cons s (.cons b .nil) : Env [R.σ, aOut]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
        ws.cCh.decodeOut p.1 = c ∧ Inv2 q₂ p.2 s)
  dsRes : ∀ snap pv s (t : κ) y, Q_in t → YOK y → InvP t snap pv s → ReachP t pv s →
    DesSerOKG I w M enc A rc.res (compilePhase w E EC rc.res R.resume) (compLen E EC R.resume)
      (B * R.resume.cost + rc.res.xMax) snap (ws.cIn₂.encode y) R.resume
      (.cons s (.cons pv (.cons y .nil)) : Env [R.σ, R.π, rIn2]) (fun p => (Cd.rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
        ws.game.decR t p.1 = q.1 ∧ Inv2 q₂ p.2 q.2)
  dsPost : ∀ n t snap s, Q_in t → n < q₂ → Inv2 (n + 1) snap s → Reach2 (n + 1) s →
    DesSerOKG I w M enc A rc.post (compilePhase w E EC rc.post R.handlePost)
      (compLen E EC R.handlePost) (B * R.handlePost.cost + rc.post.xMax) snap (ws.game.encQ t)
      R.handlePost (.cons s (.cons (Cd.qenc t) .nil) : Env [R.σ, Cd.Q])
      (fun p => (Cd.rdec t p.1, p.2))
      (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
        ws.game.decR t p.1 = q.1 ∧ Inv2 n p.2 q.2)
  dsFin : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s → Reach2 n s →
    DesSerOKG I w M enc A rc.fin (compilePhase w E EC rc.fin R.finish) (compLen E EC R.finish)
      (B * R.finish.cost + rc.fin.xMax) snap (ws.cAOut.encode b ++ ws.cIn₂.encode y) R.finish
      (.cons s (.cons b (.cons y .nil)) : Env [R.σ, aOut, rIn2]) id
      (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o)
  fitsInit : compFitsW w enc A R.init (.cons x .nil)
  fitsPre : ∀ n t snap s, Q_in t → n < q₁ → Inv1 (n + 1) snap s → Reach1 (n + 1) s →
    compFitsW w enc A R.handlePre (.cons s (.cons (Cd.qenc t) .nil))
  fitsCD : ∀ n snap s b, n ≤ q₁ → Inv1 n snap s → Reach1 n s →
    compFitsW w enc A R.chDone (.cons s (.cons b .nil))
  fitsRes : ∀ t snap pv s y, Q_in t → YOK y → InvP t snap pv s → ReachP t pv s →
    compFitsW w enc A R.resume (.cons s (.cons pv (.cons y .nil)))
  fitsPost : ∀ n t snap s, Q_in t → n < q₂ → Inv2 (n + 1) snap s → Reach2 (n + 1) s →
    compFitsW w enc A R.handlePost (.cons s (.cons (Cd.qenc t) .nil))
  fitsFin : ∀ n snap s b y, YOK y → n ≤ q₂ → Inv2 n snap s → Reach2 n s →
    compFitsW w enc A R.finish (.cons s (.cons b (.cons y .nil)))
  reach : ReachOK2QYT R A Q_in YOK Reach1 Reach2 ReachP q₁ q₂ x

/-- Stage-1 suspension relation with pause-query-indexed `InvP t`. -/
@[expose] def MidRelQT {r : Nat} (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (Q_in : G.Domain → Prop)
    (Inv2 : RAMSnapshot r → R.σ.denote → Prop)
    (InvP : G.Domain → RAMSnapshot r → R.π.denote → R.σ.denote → Prop) :
    RAMTransducerMid G aOut.denote r → Mid G aOut.denote R.π.denote R.σ.denote ch.denote → Prop
  | .done b snap, .done b' s => b = b' ∧ Inv2 snap s
  | .paused t snap k, .paused t' _ pv s k' =>
      t = t' ∧ HEq k k' ∧ InvP t snap pv s ∧ Q_in t ∧ ∀ ans, AllGameQueries Q_in (k ans)
  | _, _ => False

@[expose] def Stage1RelQT {r : Nat} (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (Q_in : G.Domain → Prop)
    (Inv2 : RAMSnapshot r → R.σ.denote → Prop)
    (InvP : G.Domain → RAMSnapshot r → R.π.denote → R.σ.denote → Prop)
    (p : ch.denote × RAMTransducerMid G aOut.denote r)
    (q : ch.denote × Mid G aOut.denote R.π.denote R.σ.denote ch.denote) : Prop :=
  p.1 = q.1 ∧ MidRelQT R Q_in Inv2 InvP p.2 q.2

theorem runRAMStage1Loop_coupNQT {r : Nat} (w : Nat) (M : RAMMacros) (game : GameWireCodec G)
    {ιD : Type} {D : OracleSpec ιD}
    (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp D)))
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (Q_in : G.Domain → Prop)
    (hPre cdP : RAMProgram r) (tPre tCD : Nat) (cCh : WireCodec ch.denote)
    (cA : WireCodec aOut.denote)
    (Inv1 : Nat → RAMSnapshot r → R.σ.denote → Prop) (Inv2 : RAMSnapshot r → R.σ.denote → Prop)
    (InvP : G.Domain → RAMSnapshot r → R.π.denote → R.σ.denote → Prop) (N : Nat)
    (hpre : ∀ n t snap s, Q_in t → n < N → Inv1 (n + 1) snap s →
      Coup (PreRel R t game cCh (Inv1 n) (InvP t))
        (simulateQ gd (evalRAMPhase (spec := wireSpec I) w M hPre tPre snap (game.encQ t)))
        (simulateQ gd (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))))
    (hcd : ∀ n snap s b, n ≤ N → Inv1 n snap s →
      Coup (fun (p : List Bool × RAMSnapshot r) (c : ch.denote) =>
          cCh.decodeOut p.1 = c ∧ Inv2 p.2 s)
        (simulateQ gd (evalRAMPhase (spec := wireSpec I) w M cdP tCD snap (cA.encode b)))
        (simulateQ gd (wireEval R.chDone (.cons s (.cons b .nil)))))
    (oa : OracleComp (unifSpec + G) aOut.denote) (hq : AllGameQueries Q_in oa) :
    ∀ (n : Nat) (snap : RAMSnapshot r) (s : R.σ.denote), n ≤ N → Inv1 n snap s →
      Coup (Stage1RelQT R Q_in Inv2 InvP)
        (simulateQ gd (runRAMStage1Loop (W_chal₁ := wireSpec I) w M hPre tPre cdP tCD game cCh cA
          oa n snap))
        (simulateQ gd (wireRun1 R cA.defaultVal oa n s) >>= fun m =>
          simulateQ gd (wireChDone R m)) := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro n snap s hn hInv
    rw [runRAMStage1Loop_pure, wireRun1_pure]
    simp only [simulateQ_bind, simulateQ_pure, pure_bind, wireChDone]
    exact (hcd n snap s b hn hInv).bind fun p c h => Coup.pure ⟨h.1, rfl, h.2⟩
  | query_bind q mx ih =>
    simp only [AllGameQueries, construct_query_bind] at hq
    intro n snap s hn hInv
    rcases q with u | t
    · rw [runRAMStage1Loop_inl, wireRun1_inl]
      simp only [simulateQ_bind, bind_assoc]
      exact (Coup.refl _).bind fun a b hab => by subst hab; exact ih a (hq a) n snap s hn hInv
    · cases n with
      | zero =>
        rw [runRAMStage1Loop_inr_zero, wireRun1_inr_zero]
        simp only [simulateQ_bind, simulateQ_pure, pure_bind, wireChDone]
        exact (hcd 0 snap s _ hn hInv).bind fun p c h => Coup.pure ⟨h.1, rfl, h.2⟩
      | succ n =>
        rw [runRAMStage1Loop_inr_succ, wireRun1_inr_succ]
        simp only [simulateQ_bind, bind_assoc]
        refine (hpre n t snap s hq.1 (by omega) hInv).bind fun p o hpo => ?_
        rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
        · obtain ⟨resp, hp, hdec, hI⟩ := hpo
          rw [hp]
          dsimp only
          rw [hdec]
          exact ih _ (hq.2 _) n p.2 s' (by omega) hI
        · obtain ⟨chBits, hp, hc, hI⟩ := hpo
          rw [hp]
          dsimp only
          simp only [simulateQ_pure, pure_bind, wireChDone]
          exact Coup.pure ⟨hc, rfl, HEq.rfl, hI, hq.1, hq.2⟩

private theorem phaseOKG_coup_opt {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {E : ExtCode O} {EC : ExtCodeC O I} {Γ : List (Ty S)} {t : Ty S} {β : Type}
    {c : Comp O I Γ t} {pc : PhaseCode} {X : Env Γ → Nat}
    {Rel Rel' : (List Bool × RAMSnapshot numRegs) → β → Prop} {Pred : β → Prop}
    (gC : GenOKC w M enc A B (compileComp w E EC c) (compLen E EC c) (compReq E EC c) X c)
    (hreq : compReq E EC c ≤ pc.room) (ρ : Env Γ) (hb : X ρ ≤ pc.xMax)
    (snap : RAMSnapshot numRegs) (inB : List Bool) (f : t.denote → β)
    (hds : DesSerOKG I w M enc A pc (compilePhase w E EC pc c) (compLen E EC c)
      (B * c.cost + pc.xMax) snap inB c ρ f Rel)
    (hfit : compFitsW w enc A c ρ)
    (hPred : ∀ v ∈ gsupp I A (wireEval c ρ), Pred (f v))
    {ι' : Type} {spec' : OracleSpec ι'}
    (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp spec')))
    (hA : AnswersInOpt gd A)
    (hMono : ∀ p b, Rel p b ∧ Pred b → Rel' p b) :
    Coup Rel'
      (simulateQ gd (evalRAMPhase (spec := wireSpec I) w M (compilePhase w E EC pc c)
        (phaseFuel B pc c) snap inB))
      (simulateQ gd (f <$> wireEval c ρ)) := by
  have hP := phaseOKG_of_genOKC gC pc hreq _ _ _ hb _ _ hds hfit
  have hC := phaseOKG_coup w M enc A _ _ _ _ _ _ _ _ hP (implA I A) (answersIn_implA A)
  have hC' := coup_restrict_map (implA I A) A (answersIn_implA A) _ _ _ Pred hPred hC
  exact coup_opt_of_implA A gd hA (hC'.mono hMono)

theorem compileRed2B_eval1_coup_optNQT {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {YOK : rIn2.denote → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : G.Domain → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop)
    (ReachP : G.Domain → R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote)
    (h : RedHoles2NYBT B w M enc A Q_in YOK E EC R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂
      x)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (hbr₁ : ws.bridge₁.toQueryImpl = wireBridge I)
    {ι' : Type} {spec' : OracleSpec ι'}
    (gchal₁ : QueryImpl T (OptionT (OracleComp spec')))
    (hA₁ : AnswersInOpt (gchal₁ ∘ₛ wireBridge I) A)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, AllGameQueries Q_in (Adv a)) :
    Coup (Stage1RelQT R Q_in (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
        (fun t snap pv s => InvP t snap pv s ∧ ReachP t pv s))
      (simulateQ gchal₁ ((compileRed2B B w E EC R rc).eval1 w M ws Adv x q₁))
      (simulateQ gchal₁ (R.eval1 Adv x q₁ ws.cAOut.defaultVal)) := by
  let gd := gchal₁ ∘ₛ wireBridge I
  obtain ⟨XI, gI, bXI⟩ := h.gInit hB hw
  obtain ⟨XP, gP, bXP⟩ := h.gPre hB hw
  obtain ⟨XC, gC, bXC⟩ := h.gCD hB hw
  have hinit : Coup
      (fun (p : List Bool × RAMSnapshot numRegs) (q : aIn.denote × R.σ.denote) =>
        ws.cAIn.decodeOut p.1 = q.1 ∧ (Inv1 q₁ p.2 q.2 ∧ Reach1 q₁ q.2))
      (simulateQ gd (evalRAMPhase (spec := wireSpec I) w M
        (compileRed2B B w E EC R rc).initP (compileRed2B B w E EC R rc).tInit
        (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x)))
      (simulateQ gd (wireEval R.init (.cons x .nil))) := by
    have hI0 := phaseOK_of_genOKC gI rc.init h.reqInit _ _ _ bXI _ _ h.dsInit h.fitsInit
    have hC0 := phaseOK_coup w M enc A _ _ _ _ _ _ _ _ hI0 (implA I A) (answersIn_implA A)
    have hC1 := coup_restrict_map (implA I A) A (answersIn_implA A) _ _ _
      (fun q : aIn.denote × R.σ.denote => Reach1 q₁ q.2) (fun v hv => h.reach.rInit v hv) hC0
    have hm : (fun v : aIn.denote × R.σ.denote => v) = id := rfl
    rw [hm, id_map] at hC1
    exact coup_opt_of_implA A gd hA₁ (hC1.mono fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩)
  have hpre : ∀ n t snap s, Q_in t → n < q₁ → (Inv1 (n + 1) snap s ∧ Reach1 (n + 1) s) →
      Coup (PreRel R t ws.game ws.cCh (fun sn s' => Inv1 n sn s' ∧ Reach1 n s')
          (fun sn pv s' => InvP t sn pv s' ∧ ReachP t pv s'))
        (simulateQ gd (evalRAMPhase (spec := wireSpec I) w M
          (compileRed2B B w E EC R rc).handlePreP (compileRed2B B w E EC R rc).tPre snap
          (ws.game.encQ t)))
        (simulateQ gd (wireEval R.handlePre (.cons s (.cons (Cd.qenc t) .nil)))) := by
    intro n t snap s ht hn hs
    have hC := phaseOKG_coup_opt gP h.reqPre _ (bXP n t snap s ht hn hs.1 hs.2) _ _ id
      (h.dsPre n t snap s ht hn hs.1 hs.2) (h.fitsPre n t snap s ht hn hs.1 hs.2)
      (Pred := Sum.elim (fun u : Cd.R.denote × R.σ.denote => Reach1 n u.2)
        (fun u : ch.denote × R.π.denote × R.σ.denote => ReachP t u.2.1 u.2.2))
      (fun v hv => h.reach.rPre n s hn hs.2 t ht v hv) gd hA₁
      (Rel' := PreRel R t ws.game ws.cCh (fun sn s' => Inv1 n sn s' ∧ Reach1 n s')
        (fun sn pv s' => InvP t sn pv s' ∧ ReachP t pv s'))
      fun p o ho => by
        rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
        · obtain ⟨⟨resp, hp, hdec, hI⟩, hr⟩ := ho; exact ⟨resp, hp, hdec, hI, hr⟩
        · obtain ⟨⟨chBits, hp, hc, hI⟩, hr⟩ := ho; exact ⟨chBits, hp, hc, hI, hr⟩
    rwa [id_map] at hC
  have hcd : ∀ n snap s b, n ≤ q₁ → (Inv1 n snap s ∧ Reach1 n s) →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (c : ch.denote) =>
          ws.cCh.decodeOut p.1 = c ∧ (Inv2 q₂ p.2 s ∧ Reach2 q₂ s))
        (simulateQ gd (evalRAMPhase (spec := wireSpec I) w M
          (compileRed2B B w E EC R rc).chDoneP (compileRed2B B w E EC R rc).tCD snap
          (ws.cAOut.encode b)))
        (simulateQ gd (wireEval R.chDone (.cons s (.cons b .nil)))) := by
    intro n snap s b hn hs
    have hC := phaseOKG_coup_opt gC h.reqCD _ (bXC n snap s b hn hs.1 hs.2) _ _ id
      (h.dsCD n snap s b hn hs.1 hs.2) (h.fitsCD n snap s b hn hs.1 hs.2)
      (Pred := fun _ => True) (fun _ _ => trivial) gd hA₁
      (Rel' := fun p c => ws.cCh.decodeOut p.1 = c ∧ (Inv2 q₂ p.2 s ∧ Reach2 q₂ s))
      fun _ _ hq => ⟨hq.1.1, hq.1.2, h.reach.rCD n s hn hs.2⟩
    rwa [id_map] at hC
  change Coup (Stage1RelQT R Q_in (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
        (fun t snap pv s => InvP t snap pv s ∧ ReachP t pv s))
      (simulateQ gchal₁ (simulateQ ws.bridge₁.toQueryImpl
        (evalRAMPhase (spec := wireSpec I) w M
            (compileRed2B B w E EC R rc).initP (compileRed2B B w E EC R rc).tInit
            (RAMSnapshot.empty numRegs) (ws.cIn₁.encode x) >>= fun p =>
          runRAMStage1Loop (W_chal₁ := wireSpec I) w M
            (compileRed2B B w E EC R rc).handlePreP (compileRed2B B w E EC R rc).tPre
            (compileRed2B B w E EC R rc).chDoneP (compileRed2B B w E EC R rc).tCD
            ws.game ws.cCh ws.cAOut (Adv (ws.cAIn.decodeOut p.1)) q₁ p.2)))
      (simulateQ gchal₁ (R.eval1 Adv x q₁ ws.cAOut.defaultVal))
  rw [hbr₁, ← simulateQ_wireEval1, ← QueryImpl.simulateQ_compose, ← QueryImpl.simulateQ_compose]
  change Coup _ _
    (simulateQ gd (wireEval R.init (.cons x .nil) >>= fun p =>
      wireRun1 R ws.cAOut.defaultVal (Adv p.1) q₁ p.2 >>= fun m =>
      wireChDone R m))
  change Coup _ (simulateQ gd _) _
  simp only [simulateQ_bind]
  refine hinit.bind fun p q hpq => ?_
  rw [hpq.1]
  exact runRAMStage1Loop_coupNQT w M ws.game gd R Q_in _ _ _ _ ws.cCh ws.cAOut
    (fun n snap s => Inv1 n snap s ∧ Reach1 n s)
    (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
    (fun t snap pv s => InvP t snap pv s ∧ ReachP t pv s) q₁ hpre hcd (Adv q.1) (hAdv q.1) q₁ p.2
    q.2 le_rfl hpq.2

theorem compileRed2B_eval2_eq_atQYT {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {YOK : rIn2.denote → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : G.Domain → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop)
    (ReachP : G.Domain → R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote)
    (h : RedHoles2NYBT B w M enc A Q_in YOK E EC R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂
      x)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B) (_hbr₂ : ws.bridge₂.toQueryImpl = wireBridge I)
    {ι' : Type} {spec' : OracleSpec ι'}
    (gd : QueryImpl (unifSpec + wireSpec I) (OptionT (OracleComp spec')))
    (hA : AnswersInOpt gd A)
    (mid : RAMTransducerMid G aOut.denote numRegs)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote)
    (hm : MidRelQT R Q_in (fun snap s => Inv2 q₂ snap s ∧ Reach2 q₂ s)
      (fun t snap pv s => InvP t snap pv s ∧ ReachP t pv s) mid m)
    (y : rIn2.denote) (hy : YOK y) :
    Coup (· = ·)
      (simulateQ gd ((compileRed2B B w E EC R rc).eval2Kernel w M ws mid y q₂))
      (simulateQ gd (wireEval2 R m y q₂ ws.cAOut.defaultVal)) := by
  obtain ⟨XR, gR, bXR⟩ := h.gRes hB hw
  obtain ⟨XO, gO, bXO⟩ := h.gPost hB hw
  obtain ⟨XF, gF, bXF⟩ := h.gFin hB hw
  have hpost : ∀ n t snap s, Q_in t → n < q₂ → (Inv2 (n + 1) snap s ∧ Reach2 (n + 1) s) →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (q : G.Range t × R.σ.denote) =>
          ws.game.decR t p.1 = q.1 ∧ (Inv2 n p.2 q.2 ∧ Reach2 n q.2))
        (simulateQ gd (evalRAMPhase (spec := wireSpec I) w M
          (compileRed2B B w E EC R rc).handlePostP (compileRed2B B w E EC R rc).tPost snap
          (ws.game.encQ t)))
        (simulateQ gd ((fun p => (Cd.rdec t p.1, p.2)) <$>
          wireEval R.handlePost (.cons s (.cons (Cd.qenc t) .nil)))) :=
    fun n t snap s ht hn hs => phaseOKG_coup_opt gO h.reqPost _ (bXO n t snap s ht hn hs.1 hs.2)
      _ _ (fun p => (Cd.rdec t p.1, p.2))
      (h.dsPost n t snap s ht hn hs.1 hs.2) (h.fitsPost n t snap s ht hn hs.1 hs.2)
      (Pred := fun q : G.Range t × R.σ.denote => Reach2 n q.2)
      (fun v hv => h.reach.rPost n s hn hs.2 t ht v hv) gd hA
      (Rel' := fun p q => ws.game.decR t p.1 = q.1 ∧ (Inv2 n p.2 q.2 ∧ Reach2 n q.2))
      fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩
  have hfin : ∀ n snap s b, n ≤ q₂ → (Inv2 n snap s ∧ Reach2 n s) →
      Coup (fun (p : List Bool × RAMSnapshot numRegs) (o : out.denote) => ws.cOut.decodeOut p.1 = o)
        (simulateQ gd (evalRAMPhase (spec := wireSpec I) w M
          (compileRed2B B w E EC R rc).finishP (compileRed2B B w E EC R rc).tFin snap
          (ws.cAOut.encode b ++ ws.cIn₂.encode y)))
        (simulateQ gd (wireEval R.finish (.cons s (.cons b (.cons y .nil))))) := by
    intro n snap s b hn hs
    have hC := phaseOKG_coup_opt gF h.reqFin _ (bXF n snap s b y hy hn hs.1 hs.2) _ _ id
      (h.dsFin n snap s b y hy hn hs.1 hs.2) (h.fitsFin n snap s b y hy hn hs.1 hs.2)
      (Pred := fun _ => True) (fun _ _ => trivial) gd hA
      (Rel' := fun p o => ws.cOut.decodeOut p.1 = o) fun _ _ hq => hq.1
    rwa [id_map] at hC
  rcases mid with ⟨b, snap⟩ | ⟨t, snap, k⟩ <;> rcases m with ⟨b', s⟩ | ⟨t', c, pv, s, k'⟩ <;>
    simp only [MidRelQT] at hm
  · obtain ⟨rfl, hI⟩ := hm
    simp only [TwoStageRAMTransducer.eval2Kernel, wireEval2, simulateQ_bind, simulateQ_pure,
      pure_bind]
    have := (hfin q₂ snap s b le_rfl hI).bind fun p o ho => Coup.pure (R := (· = ·)) ho
    rwa [bind_pure] at this
  · obtain ⟨rfl, hk, hI, ht, hkQ⟩ := hm
    obtain rfl := eq_of_heq hk
    have hres := phaseOKG_coup_opt gR h.reqRes _ (bXR t snap pv s y ht hy hI.1 hI.2) _ _
      (fun p => (Cd.rdec t p.1, p.2))
      (h.dsRes snap pv s t y ht hy hI.1 hI.2) (h.fitsRes t snap pv s y ht hy hI.1 hI.2)
      (Pred := fun q : G.Range t × R.σ.denote => Reach2 q₂ q.2)
      (fun v hv => h.reach.rRes t pv s ht hI.2 y hy v hv) gd hA
      (Rel' := fun p q => ws.game.decR t p.1 = q.1 ∧ Inv2 q₂ p.2 q.2 ∧ Reach2 q₂ q.2)
      fun _ _ hq => ⟨hq.1.1, hq.1.2, hq.2⟩
    simp only [TwoStageRAMTransducer.eval2Kernel, wireEval2, simulateQ_bind]
    refine hres.bind fun p q hpq => ?_
    rw [hpq.1]
    refine (runRAMHandleLoop_coupNQ w M ws.game gd Q_in R.handlePost
      (compileRed2B B w E EC R rc).handlePostP (compileRed2B B w E EC R rc).tPost ws.cAOut
      (fun n snap s => Inv2 n snap s ∧ Reach2 n s) q₂ hpost (k q.1) (hkQ q.1) q₂ p.2 q.2 le_rfl
      hpq.2).bind fun p' q' hpq' => ?_
    rw [hpq'.1]
    simp only [simulateQ_pure]
    obtain ⟨m', hm', hI'⟩ := hpq'.2
    have := (hfin m' p'.2 q'.2 q'.1 hm' hI').bind fun p'' o h'' => Coup.pure (R := (· = ·)) h''
    rwa [bind_pure] at this

theorem compileRed2B_bind_eq_optNYT {B w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Q_in : G.Domain → Prop}
    {YOK : rIn2.denote → Prop} {E : ExtCode O} {EC : ExtCodeC O I}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (rc : RedCode2)
    (ws : TwoStageWireSpec G (wireSpec I) (wireSpec I) T rIn.denote ch.denote rIn2.denote
      aIn.denote aOut.denote out.denote)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (InvP : G.Domain → RAMSnapshot numRegs → R.π.denote → R.σ.denote → Prop)
    (Reach1 Reach2 : Nat → R.σ.denote → Prop)
    (ReachP : G.Domain → R.π.denote → R.σ.denote → Prop)
    (q₁ q₂ : Nat) (x : rIn.denote)
    (h : RedHoles2NYBT B w M enc A Q_in YOK E EC R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂
      x)
    (hB : 28 ≤ B) (hw : 23 * w + 30 ≤ 128 * B)
    (hbr₁ : ws.bridge₁.toQueryImpl = wireBridge I) (hbr₂ : ws.bridge₂.toQueryImpl = wireBridge I)
    {ι' : Type} {spec' : OracleSpec ι'}
    (gchal : QueryImpl T (OptionT (OracleComp spec')))
    (hA : AnswersInOpt (gchal ∘ₛ wireBridge I) A)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote)
    (hAdv : ∀ a, AllGameQueries Q_in (Adv a))
    (k : ch.denote → OracleComp T rIn2.denote)
    (hk : ∀ c, ∀ y ∈ support (k c), YOK y) :
    simulateQ gchal (do
        let o ← (compileRed2B B w E EC R rc).eval1 w M ws Adv x q₁
        let y ← k o.1
        (compileRed2B B w E EC R rc).eval2 w M ws o.2 y q₂) =
      simulateQ gchal (do
        let o ← R.eval1 Adv x q₁ ws.cAOut.defaultVal
        let y ← k o.1
        R.eval2 o.2 y q₂ ws.cAOut.defaultVal) := by
  simp only [simulateQ_bind]
  refine ((compileRed2B_eval1_coup_optNQT R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x h hB
    hw hbr₁ gchal hA Adv hAdv).bind fun p q hpq => ?_).eq
  rw [hpq.1]
  have hbind : (simulateQ gchal (k q.1) >>= fun y =>
        simulateQ gchal ((compileRed2B B w E EC R rc).eval2 w M ws p.2 y q₂)) =
      (simulateQ gchal (k q.1) >>= fun y =>
        simulateQ gchal (R.eval2 q.2 y q₂ ws.cAOut.defaultVal)) := by
    refine optionT_bind_congr _ fun y hy => ?_
    have hyk : y ∈ support (k q.1) := support_simulateQ_opt_subset gchal (k q.1) hy
    have hK := (compileRed2B_eval2_eq_atQYT R rc ws Inv1 Inv2 InvP Reach1 Reach2 ReachP q₁ q₂ x h hB
      hw hbr₂ (gchal ∘ₛ wireBridge I) hA p.2 q.2 hpq.2 y (hk q.1 y hyk)).eq
    rw [QueryImpl.simulateQ_compose, QueryImpl.simulateQ_compose, simulateQ_wireEval2] at hK
    change simulateQ gchal (simulateQ ws.bridge₂.toQueryImpl
      ((compileRed2B B w E EC R rc).eval2Kernel w M ws p.2 y q₂)) = _
    rwa [hbr₂]
  rw [hbind]
  exact Coup.refl _

end TwoStageT

/-! ## 2. `WFit` + reachable-query 1-stage & 2-stage FS simulation structures -/

section SimW

variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt]

omit [BitCodec Pt] [Inhabited Pt] in
private theorem simAdv_prim_fit (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv)
    {α : Type} {i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain} {pq : SessPrimQuery ℓ Pt}
    (hi : i = .inr (.inl pq))
    {dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → α}
    {A_pred : α → Prop}
    (hPrim : ∀ u ∈ support (P.simAdv W i), A_pred (dec u))
    {s : σ} (hs : Inv s)
    {q : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i × σ}
    (hq : q ∈ support ((simulateQ impl (P.simAdv W i)).run s)) :
    A_pred (dec q.1) ∧ Inv q.2 := by
  subst hi
  have hsim : P.simAdv W (.inr (.inl pq)) = liftM (P.impl pq) := rfl
  rw [hsim] at hq hPrim
  obtain ⟨hq1, hq2⟩ := support_simulateQ_liftM_probComp hFit (P.impl pq) s hs q hq
  exact ⟨hPrim q.1 hq1, hq2⟩

omit [BitCodec Pt] [Inhabited Pt] in
private theorem simAdv_chal_fit (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    {WFit : ∀ t : W.Domain, W.Range t → Prop} {σ : Type}
    {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv)
    {α : Type} {i : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain} {t : W.Domain}
    (hi : i = .inr (.inr t))
    {dec : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i → α}
    {ansBack : W.Range t → α}
    (hdec : HEq dec ansBack)
    {A_pred : α → Prop}
    (hChal : ∀ y : W.Range t, WFit t y → A_pred (ansBack y))
    {s : σ} (hs : Inv s)
    {q : (unifSpec + (sessPrimSpec ℓ Pt + W)).Range i × σ}
    (hq : q ∈ support ((simulateQ impl (P.simAdv W i)).run s)) :
    A_pred (dec q.1) ∧ Inv q.2 := by
  subst hi
  cases hdec
  have hsim : P.simAdv W (.inr (.inr t)) = liftM ((unifSpec + W).query (.inr t)) := rfl
  rw [hsim, simulateQ_spec_query] at hq
  obtain ⟨hwf, hinv⟩ := hFit.chal_fit t s hs q hq
  exact ⟨hChal q.1 hwf, hinv⟩

omit [BitCodec Pt] in
private theorem answersInSInvQ_fsCapChalS (P : SessPrimArgs ℓ Pt) {ιW : Type} {W : OracleSpec ιW}
    [∀ t, Inhabited (W t)] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hI : WireSurj W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {Q : ∀ g : (fsPadIface ℓ Pt P.C P.encT W I).Tag,
      ((fsPadIface ℓ Pt P.C P.encT W I).dom g).denote → Prop}
    {A : AnsPred (fsPadIface ℓ Pt P.C P.encT W I)}
    (hdflt : ∀ g' x', Q g' x' →
      A g' x' ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x'
        (advDflt ℓ Pt W ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x'))))
    (hPrimInl : ∀ o x', Q (.inl (.inl o)) x' →
      ∀ u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W I).enc (.inl (.inl o)) x')),
        A (.inl (.inl o)) x' ((fsPadIface ℓ Pt P.C P.encT W I).dec (.inl (.inl o)) x' u))
    (hPrimRest : ∀ r x', Q (.inr r) x' →
      ∀ u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W I).enc (.inr r) x')),
        A (.inr r) x' ((fsPadIface ℓ Pt P.C P.encT W I).dec (.inr r) x' u))
    (hChal : ∀ g₀ x', Q (.inl (.inr (.inr g₀))) x' →
      ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
        A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y))
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) :
    let J := fsPadIface ℓ Pt P.C P.encT W I
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
    AnswersInSInvQ (I := J) (chal ∘ₛ wireBridge J) Q (fun _ => 0) A
      (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) := by
  let J := fsPadIface ℓ Pt P.C P.encT W I
  let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
  refine answersInSInvQ_comp_wireBridge (I := J) chal Q (fun _ => 0) A
    (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) ?_ ?_
  · intro _ u bs hbs p hp
    have hfwd : J.fwdU u =
        (liftM ((unifSpec + (sessPrimSpec ℓ Pt + W)).query (.inl u)) :
          OracleComp (unifSpec + (sessPrimSpec ℓ Pt + W)) (unifSpec.Range u)) := by
      change simulateQ (TEmbed.mid (sessPrimSpec ℓ Pt) W).impl (I.fwdU u) = _
      rw [hIU u]
      simp [TEmbed.impl, TEmbed.mid]
    rw [hfwd, simulateQ_spec_query] at hp
    have hnc : ¬ ∃ j : Fin 2, advCls ℓ Pt ιW j (.inl u) = true ∧ bs.1 j = 0 := by
      rintro ⟨j, hj, -⟩
      fin_cases j <;> simp [advCls] at hj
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
    · simp only [support_pure, Set.mem_singleton_iff] at hp
      subst hp
      exact ⟨hdflt g' x' hqx, hbs⟩
    · rw [support_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      rw [QueryImpl.apply_compose] at hq
      rcases g' with (o | (⟨_, h⟩ | g₀)) | r
      · have hpq : J.enc (.inl (.inl o)) x' =
            .inr (.inl ((fsCovAdv ℓ Pt P.C P.encT W).toP o.1 o.2 x')) :=
          (fsCovAdv ℓ Pt P.C P.encT W).q_eq o.1 o.2 x'
        exact simAdv_prim_fit P hFit hpq (hPrimInl o x' hqx) hbs hq
      · exact nomatch h
      · have he : J.enc (.inl (.inr (.inr g₀))) x' = .inr (.inr (hI.toQ g₀ x')) := by
          change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x') = _
          rw [hI.enc_eq g₀ x']
          rfl
        have hdec : HEq (J.dec (.inl (.inr (.inr g₀))) x') (hI.ansBack g₀ x') :=
          (fsPadSurj ℓ Pt P.C P.encT W I hI).dec_heq (.inl (.inr (.inr g₀))) x'
        exact simAdv_chal_fit P hFit he hdec (hChal g₀ x' hqx) hbs hq
      · have hpq : J.enc (.inr r) x' = .inr (.inl ⟨r.1, sessDomIn ℓ Pt r.1 x'⟩) := rfl
        exact simAdv_prim_fit P hFit hpq (hPrimRest r x' hqx) hbs hq

/-- Shared existential body for `FsAdv1SimW` and `FsInstAdv1SimRW`. -/
@[expose] def FsAdv1SimBody (P : SessPrimArgs ℓ Pt) {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (w qF : Nat) (cd : FsAdv1Code ℓ Pt P.C P.encT W I)
    (R : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .bool)
    (mkK : (G.Domain → Prop) → Prop) : Prop :=
  let J := fsPadIface ℓ Pt P.C P.encT W I
  let RL := fsLiftRest1 ℓ Pt P.C P.encT W I R
  ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (A : AnsPred J) (Q_in : G.Domain → Prop)
    (Q : ∀ g' : J.Tag, (J.dom g').denote → Prop)
    (InvN : Nat → RAMSnapshot numRegs → R.σ.denote → Prop)
    (Reach : Nat → R.σ.denote → Prop),
    @RedHolesRBG _ _ _ _ J _ G Cd .unit .unit .bool .bool
      (fsPadSurj ℓ Pt P.C P.encT W I hI).domCodec (fsPadSurj ℓ Pt P.C P.encT W I hI).pairCodec
      cd.B w RAMMacros.none enc A Q_in cd.E cd.EC RL cd.rc
      ((advWire ℓ Pt W g () ()).withBridge (wireBridgeT J)) InvN Reach () qF ∧
    compQFit A Q RL.init (.cons () .nil) ∧
    (∀ n t s, n < qF → Q_in t → Reach (n + 1) s →
      compQFit A Q RL.handle (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ n s b, n ≤ qF → Reach n s → compQFit A Q RL.finish (.cons s (.cons b .nil))) ∧
    (∀ g' x', Q g' x' → A g' x' (J.dec g' x' (advDflt ℓ Pt W (J.enc g' x')))) ∧
    (∀ o x', Q (.inl (.inl o)) x' →
      ∀ u ∈ support (P.simAdv W (J.enc (.inl (.inl o)) x')),
        A (.inl (.inl o)) x' (J.dec (.inl (.inl o)) x' u)) ∧
    (∀ r x', Q (.inr r) x' →
      ∀ u ∈ support (P.simAdv W (J.enc (.inr r) x')),
        A (.inr r) x' (J.dec (.inr r) x' u)) ∧
    (∀ g₀ x', Q (.inl (.inr (.inr g₀))) x' →
      ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
        A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y)) ∧
    mkK Q_in

/-- **1-stage `WFit` + reachable-query (`Q`) simulation obligations** for a re-sampled FS
assumption-target reduction (`pubRed`, `slotSaltRed`, `lSaltRed`, `slotWireRed`, `lWireRed`). -/
structure FsAdv1SimW (P : SessPrimArgs ℓ Pt) {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w qF qOut cc : Nat) (cd : FsAdv1Code ℓ Pt P.C P.encT W I)
    (R : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .bool) : Prop where
  hB : 28 ≤ cd.B
  hwB : 23 * w + 30 ≤ 128 * cd.B
  sim : FsAdv1SimBody P WFit hI g w qF cd R fun Q_in =>
    ∀ X, K_in X → IsQueryBoundP X (fun q => q.isRight = true) qF ∧ AllGameQueries Q_in X ∧
      ∀ j, IsQueryBoundP
        ((liftRed I (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (noStbl I)
            R).eval (fun _ => X) ())
        (fun i => advCls ℓ Pt ιW j i = true) (![qOut, cc] j)

theorem FsAdv1SimW.advEqW {P : SessPrimArgs ℓ Pt} {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I}
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (hI : WireSurj W (reSampI I f))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hCoin : I.fwdU = advCoin W)
    {G : OracleSpec κ} {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop}
    {w qF qOut cc : Nat} {cd : FsAdv1Code ℓ Pt P.C P.encT W (reSampI I f)}
    {R : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .bool}
    (hs : FsAdv1SimW P WFit hI g K_in w qF qOut cc cd (reSampR f R))
    {X : OracleComp (unifSpec + G) Bool} (hX : K_in X) :
    AdvEqW WFit
      (runAdv P W g () () w qF qOut cc (cd.compile ℓ Pt P.C P.encT w (reSampR f R))
        (fun _ => X) ())
      (R.eval (fun _ => X) ()) := by
  let J := fsPadIface ℓ Pt P.C P.encT W (reSampI I f)
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).domCodec
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).pairCodec
  obtain ⟨hB, hwB, enc, A, Q_in, Q, InvN, Reach, hh, hQi, hQs, hQf, hdflt, hPrimInl, hPrimRest,
    hChal, hK⟩ := hs
  obtain ⟨hQ, hG, hY⟩ := hK X hX
  let R_lift : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) J G Cd .unit .unit .bool .bool :=
    fsLiftRest1 ℓ Pt P.C P.encT W (reSampI I f) (reSampR f R)
  have hXwire : (compileRedB cd.B w cd.E cd.EC R_lift cd.rc).eval w RAMMacros.none
        (advWire ℓ Pt W g () ()) (fun _ => X) () qF =
      (compileRedB cd.B w cd.E cd.EC R_lift cd.rc).eval w RAMMacros.none
        ((advWire ℓ Pt W g () ()).withBridge (wireBridgeT J)) (fun _ => X) () qF :=
    compileJ_eval_wire (J := J) R_lift cd.rc
      (WireIso.ofSurj (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI))
      (advWire ℓ Pt W g () ()) (pad_bridgeCompat hI hIU) (fun _ => X) () qF
  have hR_eval1 : R_lift.eval (fun _ => X) () =
      (liftRed (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W)
        (noStbl (reSampI I f)) (reSampR f R)).eval (fun _ => X) () :=
    liftRestRed_eval (I := reSampI I f) (Emb := TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (tbl := fsTblAdv ℓ Pt P.C P.encT W) (stbl := noStbl (reSampI I f))
      (Rt := padRestL ℓ Pt W fsCov) (reSampR f R) (fun _ => X) ()
  have hcap_dsl : capQ (advCls ℓ Pt ιW) ![qOut, cc] (advDflt ℓ Pt W)
      (R_lift.eval (fun _ => X) ()) = R_lift.eval (fun _ => X) () :=
    capQ_eq_self (advCls ℓ Pt ιW) ![qOut, cc] (advDflt ℓ Pt W) _ fun j => by
      rw [hR_eval1]
      exact hY j
  have hsim_dsl : simulateQ (P.simAdv W) (R_lift.eval (fun _ => X) ()) =
      (reSampR f R).eval (fun _ => X) () :=
    (congrArg (simulateQ (P.simAdv W)) hR_eval1).trans
      (simulateQ_liftRed_eval (ansOK_fsTbl_simAdv P W (reSampI I f)) (reSampR f R) (fun _ => X) ())
  have hdeq : AdvEqW WFit ((reSampR f R).eval (fun _ => X) ()) (R.eval (fun _ => X) ()) := by
    apply AdvEq.toAdvEqW
    unfold AdvEq
    rw [← hCoin]
    exact eval_reSampR f hf R (fun _ => X) ()
  intro σ impl Inv hc hFit s₀ hs₀
  have hTeq : cd.compile ℓ Pt P.C P.encT w (reSampR f R) =
      compileRedB cd.B w cd.E cd.EC R_lift cd.rc := rfl
  have hCore := compileRedB_eval_eqR_stateful_q_gen R_lift cd.rc _ InvN Reach () qF 0 Q (fun _ => 0)
    (fun _ => 0) hh hB hwB (wireBridgeT_toQueryImpl J) hQi hQs hQf
    (totalQueries_zero R_lift qF) (fun _ => X) (fun _ => hQ) (fun _ => hG)
    (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W))
    (fun _ bs => Inv bs.2)
    (answersInSInvQ_fsCapChalS P hI hIU hdflt hPrimInl hPrimRest hChal hFit)
    (![qOut, cc], s₀) hs₀
  have hstep : (simulateQ impl
        (runAdv P W g () () w qF qOut cc (compileRedB cd.B w cd.E cd.EC R_lift cd.rc)
          (fun _ => X) ())).run s₀ =
      (simulateQ impl ((reSampR f R).eval (fun _ => X) ())).run s₀ := by
    unfold runAdv
    rw [← QueryImpl.simulateQ_compose, run_simulateQ_capQ, hXwire]
    refine (congrArg ((fun p => (p.1, p.2.2)) <$> ·) hCore).trans ?_
    rw [← run_simulateQ_capQ, hcap_dsl, QueryImpl.simulateQ_compose, hsim_dsl]
  rw [hTeq, hstep]
  exact hdeq σ impl Inv hc hFit s₀ hs₀

omit [BitCodec Pt] in
private theorem targetAnswersInSInvQ_fsAdv2 (P : SessPrimArgs ℓ Pt) {ιW : Type}
    {W : OracleSpec ιW} [∀ t, Inhabited (W t)] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    (hI : WireSurj W I)
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {QT : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain → Prop}
    {A : AnsPred (fsPadIface ℓ Pt P.C P.encT W I)}
    (hdflt : ∀ g' x', QT ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x') →
      A g' x' ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x'
        (advDflt ℓ Pt W ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x'))))
    (hPrim : ∀ g' x', QT ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x') →
      (∃ pq, (fsPadIface ℓ Pt P.C P.encT W I).enc g' x' = .inr (.inl pq)) →
      ∀ u ∈ support (P.simAdv W ((fsPadIface ℓ Pt P.C P.encT W I).enc g' x')),
        A g' x' ((fsPadIface ℓ Pt P.C P.encT W I).dec g' x' u))
    (hChal : ∀ g₀ x', QT (.inr (.inr (hI.toQ g₀ x'))) →
      ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
        A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y))
    {σ : Type} {impl : QueryImpl (unifSpec + W) (StateT σ ProbComp)} {Inv : σ → Prop}
    (hFit : ImplWFit WFit impl Inv) :
    let J := fsPadIface ℓ Pt P.C P.encT W I
    let chal := capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W)
    TargetAnswersInSInvQ chal QT (fun _ => 0) (encAnsPred J A)
      (fun _ (bs : (Fin 2 → ℕ) × σ) => Inv bs.2) := by
  let J := fsPadIface ℓ Pt P.C P.encT W I
  dsimp only
  intro _ i bs _ hqi hbs p hp
  change p ∈ support ((if ∃ j, advCls ℓ Pt ιW j i = true ∧ bs.1 j = 0 then
      pure (advDflt ℓ Pt W i, bs)
    else (fun q => (q.1, (capDec (advCls ℓ Pt ιW) i bs.1, q.2))) <$>
      ((impl ∘ₛ P.simAdv W) i).run bs.2)) at hp
  split_ifs at hp with hblk
  · simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp
    refine ⟨fun g' x' he => ?_, hbs⟩
    subst he
    exact hdflt g' x' hqi
  · rw [support_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [QueryImpl.apply_compose] at hq
    rcases i with n | (pq | t)
    · change q ∈ support ((simulateQ impl (liftM ((unifSpec + W).query (.inl n)))).run bs.2) at hq
      rw [simulateQ_spec_query] at hq
      refine ⟨fun g' x' he => ?_, hFit.coin_inv n bs.2 hbs q hq⟩
      rw [(fsPadSurj ℓ Pt P.C P.encT W I hI).enc_eq g' x'] at he
      cases he
    · have hsim : P.simAdv W (.inr (.inl pq)) = liftM (P.impl pq) := rfl
      rw [hsim] at hq
      obtain ⟨hq1, hq2⟩ := support_simulateQ_liftM_probComp hFit (P.impl pq) bs.2 hbs q hq
      refine ⟨fun g' x' he => ?_, hq2⟩
      have hqi' : QT (J.enc g' x') := he.symm ▸ hqi
      exact dec_cast_mem_support J (P.simAdv W) he (by rwa [hsim])
        (hPrim g' x' hqi' ⟨pq, he⟩)
    · have hsim : P.simAdv W (.inr (.inr t)) = liftM ((unifSpec + W).query (.inr t)) := rfl
      rw [hsim, simulateQ_spec_query] at hq
      obtain ⟨hwf, hinv⟩ := hFit.chal_fit t bs.2 hbs q hq
      refine ⟨fun g' x' he => ?_, hinv⟩
      rcases g' with (o | (⟨_, h⟩ | g₀)) | r
      · change ((fsTblAdv ℓ Pt P.C P.encT W o.1).get o.2).q x' = .inr (.inr t) at he
        rw [(fsCovAdv ℓ Pt P.C P.encT W).q_eq o.1 o.2 x'] at he
        cases he
      · exact nomatch h
      · have he0 : J.enc (.inl (.inr (.inr g₀))) x' = .inr (.inr (hI.toQ g₀ x')) := by
          change (TEmbed.mid (sessPrimSpec ℓ Pt) W).emb (I.enc g₀ x') = _
          rw [hI.enc_eq g₀ x']
          rfl
        have ht : hI.toQ g₀ x' = t := by
          rw [he0] at he
          injection he with he'
          injection he'
        subst ht
        have hdec : HEq (J.dec (.inl (.inr (.inr g₀))) x') (hI.ansBack g₀ x') :=
          (fsPadSurj ℓ Pt P.C P.encT W I hI).dec_heq (.inl (.inr (.inr g₀))) x'
        exact chal_cast_ansBack he hdec (hChal g₀ x' hqi q.1 hwf)
      · change (.inr (.inl ⟨r.1, sessDomIn ℓ Pt r.1 x'⟩) :
            (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain) = .inr (.inr t) at he
        cases he

/-- Shared existential body for `FsAdv2SimW` and `FsInstAdv2SimRW`. -/
@[expose] def FsAdv2SimBody (P : SessPrimArgs ℓ Pt) {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (w qF : Nat) (cd : FsAdv2Code ℓ Pt P.C P.encT W I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .unit .unit
      .bool)
    (mkK : (G.Domain → Prop) → ((unifSpec + (sessPrimSpec ℓ Pt + W)).Domain → Prop) → Prop) :
    Prop :=
  let J := fsPadIface ℓ Pt P.C P.encT W I
  let RL := fsLiftRest2 ℓ Pt P.C P.encT W I R
  ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (A : AnsPred J) (Q_in : G.Domain → Prop) (YOK : Unit → Prop)
    (QT : (unifSpec + (sessPrimSpec ℓ Pt + W)).Domain → Prop)
    (Inv1 Inv2 : Nat → RAMSnapshot numRegs → RL.σ.denote → Prop)
    (InvP : G.Domain → RAMSnapshot numRegs → RL.π.denote → RL.σ.denote → Prop)
    (Reach1 Reach2 : Nat → RL.σ.denote → Prop)
    (ReachP : G.Domain → RL.π.denote → RL.σ.denote → Prop),
    YOK () ∧
    @RedHoles2NYBT _ _ _ _ J _ G Cd .unit .unit .bool .unit .unit .bool
      (fsPadSurj ℓ Pt P.C P.encT W I hI).domCodec (fsPadSurj ℓ Pt P.C P.encT W I hI).pairCodec
      cd.B w RAMMacros.none enc A Q_in YOK cd.E cd.EC RL cd.rc
      ((advWire2 ℓ Pt W g () ()).withBridges (wireBridgeT J) (wireBridgeT J))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF () ∧
    (∀ g' x', QT (J.enc g' x') → A g' x' (J.dec g' x' (advDflt ℓ Pt W (J.enc g' x')))) ∧
    (∀ g' x', QT (J.enc g' x') → (∃ pq, J.enc g' x' = .inr (.inl pq)) →
      ∀ u ∈ support (P.simAdv W (J.enc g' x')), A g' x' (J.dec g' x' u)) ∧
    (∀ g₀ x', QT (.inr (.inr (hI.toQ g₀ x'))) →
      ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
        A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y)) ∧
    mkK Q_in QT

/-- **2-stage `WFit` + reachable-target-query (`QT`) simulation obligations** for a re-sampled FS
assumption-target reduction (`multiRed`, `multiRedAuth`). -/
structure FsAdv2SimW (P : SessPrimArgs ℓ Pt) {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w qF qOut cc : Nat) (cd : FsAdv2Code ℓ Pt P.C P.encT W I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .unit .unit
      .bool) : Prop where
  hB : 28 ≤ cd.B
  hwB : 23 * w + 30 ≤ 128 * cd.B
  sim : FsAdv2SimBody P WFit hI g w qF cd R fun Q_in QT =>
    ∀ X, K_in X → AllGameQueries Q_in X ∧
      AllTargetQueries QT
        ((fsLiftRest2 ℓ Pt P.C P.encT W I R).eval1 (fun _ => X) () qF false >>= fun o =>
          (fsLiftRest2 ℓ Pt P.C P.encT W I R).eval2 o.2 () qF false) ∧
      ∀ j, IsQueryBoundP
        ((fsLiftRest2 ℓ Pt P.C P.encT W I R).eval1 (fun _ => X) () qF false >>= fun o =>
          (fsLiftRest2 ℓ Pt P.C P.encT W I R).eval2 o.2 () qF false)
        (fun i => advCls ℓ Pt ιW j i = true) (![qOut, cc] j)

theorem FsAdv2SimW.advEqW {P : SessPrimArgs ℓ Pt} {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I}
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (hI : WireSurj W (reSampI I f))
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (hCoin : I.fwdU = advCoin W)
    {G : OracleSpec κ} {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop}
    {w qF qOut cc : Nat} {cd : FsAdv2Code ℓ Pt P.C P.encT W (reSampI I f)}
    {R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .unit
      .unit .bool}
    (hs : FsAdv2SimW P WFit hI g K_in w qF qOut cc cd (reSampR2 f R))
    {X : OracleComp (unifSpec + G) Bool} (hX : K_in X) :
    AdvEqW WFit
      (runAdv2 P W g () () w qF qOut cc (cd.compile ℓ Pt P.C P.encT w (reSampR2 f R))
        (fun _ => X) ())
      (evalTwoStage1 R qF false (fun _ => X) ()) := by
  let J := fsPadIface ℓ Pt P.C P.encT W (reSampI I f)
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).domCodec
  let _ := (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI).pairCodec
  obtain ⟨hB, hwB, enc, A, Q_in, YOK, QT, Inv1, Inv2, InvP, Reach1, Reach2, ReachP, hy, hh,
    hdflt, hPrim, hChal, hK⟩ := hs
  obtain ⟨hG, hQT, hY⟩ := hK X hX
  let R_lift : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) J G Cd .unit .unit .bool
      .unit .unit .bool :=
    fsLiftRest2 ℓ Pt P.C P.encT W (reSampI I f) (reSampR2 f R)
  have hcJ := pad_bridgeCompat (c := fsCovAdv ℓ Pt P.C P.encT W) hI hIU
  have h1 := eval1_transport
    (WireIso.ofSurj (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI))
    (b₁ := wireBridgeT J) (b₂ := wireBridgeT J)
    (R := compileRed2B cd.B w cd.E cd.EC R_lift cd.rc) (wd := w) (M := RAMMacros.none)
    (w := advWire2 ℓ Pt W g () ())
    (fun q => by dsimp only [advWire2]; rw [hcJ q, wireBridgeT_toQueryImpl]) (fun _ => X) () qF
  have h2 : ∀ mid y,
      (compileRed2B cd.B w cd.E cd.EC R_lift cd.rc).eval2 w RAMMacros.none
        (advWire2 ℓ Pt W g () ()) mid y qF =
      (compileRed2B cd.B w cd.E cd.EC R_lift cd.rc).eval2 w RAMMacros.none
        ((advWire2 ℓ Pt W g () ()).withBridges (wireBridgeT J) (wireBridgeT J)) mid y qF :=
    fun mid y =>
      eval2_transport
        (WireIso.ofSurj (padWireSurj ℓ Pt W (fsCovAdv ℓ Pt P.C P.encT W) (reSampI I f) hI))
        (b₁ := wireBridgeT J) (b₂ := wireBridgeT J)
        (R := compileRed2B cd.B w cd.E cd.EC R_lift cd.rc) (wd := w) (M := RAMMacros.none)
        (w := advWire2 ℓ Pt W g () ())
        (fun q => by dsimp only [advWire2]; rw [hcJ q, wireBridgeT_toQueryImpl]) mid y qF
  have hGuard0 := compileRed2B_bind_eq_optNYT R_lift cd.rc
    ((advWire2 ℓ Pt W g () ()).withBridges (wireBridgeT J) (wireBridgeT J))
    Inv1 Inv2 InvP Reach1 Reach2 ReachP
    qF qF () hh hB hwB (wireBridgeT_toQueryImpl J) (wireBridgeT_toQueryImpl J)
    (tGuard (unifSpec + (sessPrimSpec ℓ Pt + W)) (encAnsPred J A))
    (answersInOpt_tGuard_encAnsPred J A) (fun _ => X) (fun _ => hG)
    (fun _ => pure ()) (fun _ y _ => by rcases y with ⟨⟩; exact hy)
  simp only [pure_bind] at hGuard0
  have hdfltVal :
      ((advWire2 ℓ Pt W g () ()).withBridges (wireBridgeT J) (wireBridgeT J)).cAOut.defaultVal =
        false := rfl
  rw [hdfltVal] at hGuard0
  have hcap_dsl : capQ (advCls ℓ Pt ιW) ![qOut, cc] (advDflt ℓ Pt W)
      (R_lift.eval1 (fun _ => X) () qF false >>= fun o => R_lift.eval2 o.2 () qF false) =
      (R_lift.eval1 (fun _ => X) () qF false >>= fun o => R_lift.eval2 o.2 () qF false) :=
    capQ_eq_self (advCls ℓ Pt ιW) ![qOut, cc] (advDflt ℓ Pt W) _ hY
  have hsim_dsl : simulateQ (P.simAdv W)
      (R_lift.eval1 (fun _ => X) () qF false >>= fun o => R_lift.eval2 o.2 () qF false) =
      evalTwoStage1 (reSampR2 f R) qF false (fun _ => X) () := by
    exact (simulateQ_liftRestRed2_run (ansOK_fsTbl_simAdv P W (reSampI I f))
      (reSampR2 f R) (fun _ => X) () qF qF () false).trans
      (bind_eval1_eq_evalTwoStage1 (reSampR2 f R) qF rfl (fun _ => X) ())
  have hdeq : AdvEqW WFit (evalTwoStage1 (reSampR2 f R) qF false (fun _ => X) ())
      (evalTwoStage1 R qF false (fun _ => X) ()) := by
    apply AdvEq.toAdvEqW
    unfold AdvEq
    rw [← hCoin]
    exact evalTwoStage1_reSampR2 f hf R qF false (fun _ => X) ()
  intro σ impl Inv hc hFit s₀ hs₀
  have hTeq : cd.compile ℓ Pt P.C P.encT w (reSampR2 f R) =
      compileRed2B cd.B w cd.E cd.EC R_lift cd.rc := rfl
  have hCore := tGuard_elim_stateful
    (capChalS (advCls ℓ Pt ιW) (advDflt ℓ Pt W) (impl ∘ₛ P.simAdv W))
    QT (fun _ => 0) (encAnsPred J A) (fun _ bs => Inv bs.2) 0
    (targetAnswersInSInvQ_fsAdv2 P hI hdflt hPrim hChal hFit)
    false hGuard0
    (targetQueriesWithin_tGuard_of_all QT (encAnsPred J A) _ hQT)
    (![qOut, cc], s₀) hs₀
  have hstep : (simulateQ impl
        (runAdv2 P W g () () w qF qOut cc (compileRed2B cd.B w cd.E cd.EC R_lift cd.rc)
          (fun _ => X) ())).run s₀ =
      (simulateQ impl (evalTwoStage1 (reSampR2 f R) qF false (fun _ => X) ())).run s₀ := by
    unfold runAdv2
    simp only [h1, h2]
    rw [← QueryImpl.simulateQ_compose, run_simulateQ_capQ]
    refine (congrArg ((fun p => (p.1, p.2.2)) <$> ·) hCore).trans ?_
    rw [← run_simulateQ_capQ, hcap_dsl, QueryImpl.simulateQ_compose, hsim_dsl]
  rw [hTeq, hstep]
  exact hdeq σ impl Inv hc hFit s₀ hs₀

private theorem targetAnswersInSInvQ_fsCoin2 (P : SessPrimArgs ℓ Pt) {w : ℕ} {hw : 0 < w}
    {QT : (unifSpec + sessPrimSpec ℓ Pt).Domain → Prop}
    {A : AnsPred (fsCoinPadIfaceR ℓ Pt P.C P.encT w hw)}
    (hdflt : ∀ g' x', QT ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x') →
      A g' x' ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dec g' x'
        (coinDflt ℓ Pt ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x'))))
    (himpl : ∀ g' x', QT ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x') →
      ∀ u ∈ support (P.simCoin ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).enc g' x')),
        A g' x' ((fsCoinPadIfaceR ℓ Pt P.C P.encT w hw).dec g' x' u)) :
    let Jc := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
    let chal := capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin
    TargetAnswersInSInvQ chal QT (fun _ => 0) (encAnsPred Jc A)
      (fun _ (_ : Fin 1 → ℕ) => True) := by
  let Jc := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
  dsimp only
  intro _ i b _ hqi _ p hp
  change p ∈ support (if ∃ j, coinCls ℓ Pt j i = true ∧ b j = 0 then
      pure (coinDflt ℓ Pt i, b)
    else (fun u => (u, capDec (coinCls ℓ Pt) i b)) <$> P.simCoin i) at hp
  split_ifs at hp with hblk
  · supp_norm [support_pure, Set.mem_singleton_iff]
    exact fun g' x' he => by subst he; exact hdflt g' x' hqi
  · rw [support_map] at hp
    obtain ⟨u, hu, rfl⟩ := hp
    exact ⟨fun g' x' he => by subst he; exact himpl g' x' hqi u hu, trivial⟩

/-- Shared existential body for `FsCoin2SimRW` and `FsInstCoin2SimRW`. -/
@[expose] def FsCoin2SimBody (P : SessPrimArgs ℓ Pt) {κ : Type}
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (w : ℕ) (hw : 0 < w) (qF : ℕ) (cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool)
    (mkK : BitVec 256 × BitVec 256 → (G.Domain → Prop) →
      ((unifSpec + sessPrimSpec ℓ Pt).Domain → Prop) → Prop) : Prop :=
  let Jc := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
  let RL := fsLiftCoin2R ℓ Pt P.C P.encT w hw R
  ∀ rc : BitVec 256 × BitVec 256,
    ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred Jc) (Q_in : G.Domain → Prop) (YOK : Unit → Prop)
      (QT : (unifSpec + sessPrimSpec ℓ Pt).Domain → Prop)
      (Inv1 Inv2 : Nat → RAMSnapshot numRegs → RL.σ.denote → Prop)
      (InvP : G.Domain → RAMSnapshot numRegs → RL.π.denote → RL.σ.denote → Prop)
      (Reach1 Reach2 : Nat → RL.σ.denote → Prop)
      (ReachP : G.Domain → RL.π.denote → RL.σ.denote → Prop),
    YOK () ∧
    @RedHoles2NYBT _ _ _ _ Jc _ G Cd (.prod BV256 BV256) .unit .bool .unit .unit .bool
      (fsCoinBijR ℓ Pt P.C P.encT w hw).domCodec (fsCoinBijR ℓ Pt P.C P.encT w hw).pairCodec
      cd.B w RAMMacros.none enc A Q_in YOK cd.E cd.EC RL cd.rc
      ((coinWire2 ℓ Pt g rc ()).withBridges (wireBridgeT Jc) (wireBridgeT Jc))
      Inv1 Inv2 InvP Reach1 Reach2 ReachP qF qF rc ∧
    (∀ g' x', QT (Jc.enc g' x') → A g' x' (Jc.dec g' x' (coinDflt ℓ Pt (Jc.enc g' x')))) ∧
    (∀ g' x', QT (Jc.enc g' x') →
      ∀ u ∈ support (P.simCoin (Jc.enc g' x')), A g' x' (Jc.dec g' x' u)) ∧
    mkK rc Q_in QT

/-- **2-stage reachable-target-query (`QT`) simulation obligations** for a re-sampled FS
coin-target reduction (`prgRedZero`, `prgRedAuth`). -/
structure FsCoin2SimRW (P : SessPrimArgs ℓ Pt) {κ : Type}
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w : ℕ) (hw : 0 < w) (qF cc : ℕ) (cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool) : Prop where
  hB : 28 ≤ cd.B
  hwB : 23 * w + 30 ≤ 128 * cd.B
  sim : FsCoin2SimBody P g w hw qF cd R fun rc Q_in QT =>
    ∀ X, K_in X → AllGameQueries Q_in X ∧
      AllTargetQueries QT
        ((fsLiftCoin2R ℓ Pt P.C P.encT w hw R).eval1 (fun _ => X) rc qF false >>= fun o =>
          (fsLiftCoin2R ℓ Pt P.C P.encT w hw R).eval2 o.2 () qF false) ∧
      ∀ j, IsQueryBoundP
        (evalTwoStage1
          (liftRed2 (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt))
            (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw)) R)
          qF false (fun _ => X) rc)
        (fun i => coinCls ℓ Pt j i = true) (![cc] j)

theorem FsCoin2SimRW.prgEq {P : SessPrimArgs ℓ Pt} {κ : Type}
    {G : OracleSpec κ} {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop}
    {w : ℕ} {hw : 0 < w} {qF cc : ℕ} {cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw}
    {R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool}
    (hs : FsCoin2SimRW P g K_in w hw qF cc cd (reSampR2 (fsSampFn ℓ Pt w hw) R))
    {X : OracleComp (unifSpec + G) Bool} (hX : K_in X) :
    PrgEq
      (fun rc => runCoin2 P g rc () w qF cc
        (cd.compile ℓ Pt P.C P.encT (reSampR2 (fsSampFn ℓ Pt w hw) R)) (fun _ => X) rc)
      (fun rc => evalTwoStage1 R qF false (fun _ => X) rc) := by
  intro rc
  let Jc := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
  let _ := (coinWireBij ℓ Pt (fsCovCoin ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw)).domCodec
  let _ := (coinWireBij ℓ Pt (fsCovCoin ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw)).pairCodec
  obtain ⟨hB, hwB, hrc⟩ := hs
  obtain ⟨enc, A, Q_in, YOK, QT, Inv1, Inv2, InvP, Reach1, Reach2, ReachP, hy, hh, hdflt, himpl,
    hK⟩ := hrc rc
  obtain ⟨hG, hQT, hY⟩ := hK X hX
  let R_lift : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) Jc G Cd (.prod BV256 BV256)
      .unit .bool .unit .unit .bool :=
    fsLiftCoin2R ℓ Pt P.C P.encT w hw (reSampR2 (fsSampFn ℓ Pt w hw) R)
  have hcJ := coin_bridgeCompat (c := fsCovCoin ℓ Pt P.C P.encT)
    (I := coinOnlyBaseIfaceR ℓ Pt w hw) (coinOnlyBaseIface_fwdU ℓ Pt)
  have h1 := eval1_transport
    (WireIso.ofBij (coinWireBij ℓ Pt (fsCovCoin ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw)))
    (b₁ := wireBridgeT Jc) (b₂ := wireBridgeT Jc)
    (R := compileRed2B cd.B w cd.E cd.EC R_lift cd.rc) (wd := w) (M := RAMMacros.none)
    (w := coinWire2 ℓ Pt g rc ())
    (fun q => by dsimp only [coinWire2]; rw [hcJ q, wireBridgeT_toQueryImpl]) (fun _ => X) rc qF
  have h2 : ∀ mid y,
      (compileRed2B cd.B w cd.E cd.EC R_lift cd.rc).eval2 w RAMMacros.none
        (coinWire2 ℓ Pt g rc ()) mid y qF =
      (compileRed2B cd.B w cd.E cd.EC R_lift cd.rc).eval2 w RAMMacros.none
        ((coinWire2 ℓ Pt g rc ()).withBridges (wireBridgeT Jc) (wireBridgeT Jc)) mid y qF :=
    fun mid y =>
      eval2_transport
        (WireIso.ofBij (coinWireBij ℓ Pt (fsCovCoin ℓ Pt P.C P.encT)
          (coinOnlyBaseIfaceR ℓ Pt w hw)))
        (b₁ := wireBridgeT Jc) (b₂ := wireBridgeT Jc)
        (R := compileRed2B cd.B w cd.E cd.EC R_lift cd.rc) (wd := w) (M := RAMMacros.none)
        (w := coinWire2 ℓ Pt g rc ())
        (fun q => by dsimp only [coinWire2]; rw [hcJ q, wireBridgeT_toQueryImpl]) mid y qF
  have hGuard0 := compileRed2B_bind_eq_optNYT R_lift cd.rc
    ((coinWire2 ℓ Pt g rc ()).withBridges (wireBridgeT Jc) (wireBridgeT Jc))
    Inv1 Inv2 InvP Reach1 Reach2 ReachP
    qF qF rc hh hB hwB (wireBridgeT_toQueryImpl Jc) (wireBridgeT_toQueryImpl Jc)
    (tGuard (unifSpec + sessPrimSpec ℓ Pt) (encAnsPred Jc A))
    (answersInOpt_tGuard_encAnsPred Jc A) (fun _ => X) (fun _ => hG)
    (fun _ => pure ()) (fun _ y _ => by rcases y with ⟨⟩; exact hy)
  simp only [pure_bind] at hGuard0
  have hdfltVal :
      ((coinWire2 ℓ Pt g rc ()).withBridges (wireBridgeT Jc) (wireBridgeT Jc)).cAOut.defaultVal =
        false := rfl
  rw [hdfltVal] at hGuard0
  let R_mid := liftRed2 (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt))
    (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
    (reSampR2 (fsSampFn ℓ Pt w hw) R)
  have hR_eval :
      (R_lift.eval1 (fun _ => X) rc qF false >>= fun o => R_lift.eval2 o.2 () qF false) =
      evalTwoStage1 R_mid qF false (fun _ => X) rc :=
    (congrArg₂ Bind.bind
      (inlRed2_eval1 (Rt := padRestC ℓ Pt fsCov) R_mid (fun _ => X) rc qF false)
      (funext fun o => inlRed2_eval2 (Rt := padRestC ℓ Pt fsCov) R_mid o.2 () qF false)).trans
      (bind_eval1_eq_evalTwoStage1 R_mid qF rfl (fun _ => X) rc)
  have hY' : ∀ j, IsQueryBoundP
      (R_lift.eval1 (fun _ => X) rc qF false >>= fun o => R_lift.eval2 o.2 () qF false)
      (fun i => coinCls ℓ Pt j i = true) (![cc] j) := fun j => by
    rw [hR_eval]
    exact hY j
  have hcap_dsl : capQ (coinCls ℓ Pt) ![cc] (coinDflt ℓ Pt)
      (R_lift.eval1 (fun _ => X) rc qF false >>= fun o => R_lift.eval2 o.2 () qF false) =
      (R_lift.eval1 (fun _ => X) rc qF false >>= fun o => R_lift.eval2 o.2 () qF false) :=
    capQ_eq_self (coinCls ℓ Pt) ![cc] (coinDflt ℓ Pt) _ hY'
  have hsim_coin : simulateQ P.simCoin
      (R_lift.eval1 (fun _ => X) rc qF false >>= fun o => R_lift.eval2 o.2 () qF false) =
      evalTwoStage1 (reSampR2 (fsSampFn ℓ Pt w hw) R) qF false (fun _ => X) rc :=
    (simulateQ_liftRestRed2_run (ansOK_fsTbl_simCoin P (coinOnlyBaseIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw) R) (fun _ => X) rc qF qF () false).trans
      (bind_eval1_eq_evalTwoStage1 (reSampR2 (fsSampFn ℓ Pt w hw) R) qF rfl (fun _ => X) rc)
  have hTeq : cd.compile ℓ Pt P.C P.encT (reSampR2 (fsSampFn ℓ Pt w hw) R) =
      compileRed2B cd.B w cd.E cd.EC R_lift cd.rc := rfl
  have hCore := tGuard_elim_stateful (capChal (coinCls ℓ Pt) (coinDflt ℓ Pt) P.simCoin)
    QT (fun _ => 0) (encAnsPred Jc A) (fun _ _ => True) 0
    (targetAnswersInSInvQ_fsCoin2 P hdflt himpl) false hGuard0
    (targetQueriesWithin_tGuard_of_all QT (encAnsPred Jc A) _ hQT) ![cc] trivial
  have hrun_eq : runCoin2 P g rc () w qF cc (compileRed2B cd.B w cd.E cd.EC R_lift cd.rc)
        (fun _ => X) rc =
      evalTwoStage1 (reSampR2 (fsSampFn ℓ Pt w hw) R) qF false (fun _ => X) rc := by
    unfold runCoin2
    simp only [h1, h2]
    rw [simulateQ_capQ, StateT.run'_eq]
    refine (congrArg (Prod.fst <$> ·) hCore).trans ?_
    rw [← StateT.run'_eq, ← simulateQ_capQ, hcap_dsl, hsim_coin]
  dsimp only
  rw [hTeq, hrun_eq]
  exact evalTwoStage1_reSampR2_coin (fsSampFn ℓ Pt w hw) (atomicSampR_deq w hw)
    (coinOnlyBaseIface_fwdU ℓ Pt) R qF false (fun _ => X) rc

/-! ## 3. Bundle assembly onto `MapsCongr.FsAgreeW` (`FsCompileSimRW` & `FsInstSimRW`) -/

/-- **`WFits`-indexed simulation obligations** for `compileFsRAMRedsR` on an arbitrary `FsCostedReds`
bundle (producing `MapsCongr.FsAgreeW WF Kc qR`).

**Satisfiability at `w = 64`**: Each of the 9 fields is instantiated at `B = 35` (`28 ≤ 35`,
`23 * w + 30 ≤ 128 * 35` for all `64 ≤ w ≤ 128`), `enc = sEnc`, `A = ValFitsW w`, reachable query
predicates `Q` / `QT` excluding `padRest` (`.spqr .chain`), and `WF : WFits Pt ℓ` bounding `ℕ`
counters on `FsPubG` and byte-list plaintexts on `WireG` (`wireGameFit`). -/
structure FsCompileSimRW {idOf : Party → IdentityKey} (P : SessPrimArgs ℓ Pt)
    (WF : WFits Pt ℓ) (w : ℕ) (hw : 0 < w) (qR qep : ℕ) (cd : FsCompileCodeR ℓ Pt P.C P.encT w hw)
    (R : FsCostedReds P.C protoSignalCodec ℓ P.encT idOf)
    (K_fs : FsAdv Pt ℓ → Prop) (K_pub : FsPubAdv Pt ℓ → Prop) (K_slot : SlotAdv Pt ℓ → Prop) :
    Prop where
  pubRed : FsAdv1SimW P WF.pub (fsaeadPubWireSurjR ℓ Pt w hw)
    (gameOf (FsG Pt ℓ)) K_fs w qR qR (ratchetFsAdapterBudgetN qR qep) cd.pubRed
    (reSampR (fsSampFn ℓ Pt w hw) R.pubRed)
  prgRedZero : ∀ j < fsSlotCount qR,
    FsCoin2SimRW P (gameOf (FsPubG Pt ℓ)) K_pub w hw qR (fsRatchetCostBudgetN qR qep)
      (cd.prgRedZero (slotToHybridHopIndex qR j))
      (reSampR2 (fsSampFn ℓ Pt w hw) (R.prgRedZero (slotToHybridHopIndex qR j)))
  multiRed : ∀ la : Bool,
    FsAdv2SimW P WF.slot (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (FsPubG Pt ℓ)) K_pub w qR qR (fsRatchetCostBudgetN qR qep) (cd.multiRed la)
      (reSampR2 (fsSampFn ℓ Pt w hw) (R.multiRed la))
  slotSaltRed : ∀ j < fsSlotCount qR,
    FsAdv1SimW P WF.slot (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (SlotG Pt ℓ)) K_slot w qR qR (ratchetFsAdapterBudgetN qR qep)
      (cd.slotSaltRed (slotToHybridHopIndex qR j))
      (reSampR (fsSampFn ℓ Pt w hw) (R.slotSaltRed (slotToHybridHopIndex qR j)))
  lSaltRed : FsAdv1SimW P (fun _ _ => True) (saltPrfWireSurjR ℓ Pt w hw)
    (gameOf (SlotG Pt ℓ)) K_slot w qR qR (ratchetFsAdapterBudgetN qR qep) cd.lSaltRed
    (reSampR (fsSampFn ℓ Pt w hw) R.lSaltRed)
  slotWireRed : ∀ j < fsSlotCount qR,
    FsAdv1SimW P WF.slot (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (SlotG Pt ℓ)) K_slot w qR qR (ratchetFsAdapterBudgetN qR qep)
      (cd.slotWireRed (slotToHybridHopIndex qR j))
      (reSampR (fsSampFn ℓ Pt w hw) (R.slotWireRed (slotToHybridHopIndex qR j)))
  lWireRed : FsAdv1SimW P WF.wire (wireOtccaSurjR ℓ Pt w hw)
    (gameOf (SlotG Pt ℓ)) K_slot w qR qR (ratchetFsAdapterBudgetN qR qep) cd.lWireRed
    (reSampR (fsSampFn ℓ Pt w hw) R.lWireRed)
  prgRedAuth : ∀ j < fsSlotCount qR,
    FsCoin2SimRW P (gameOf (FsPubG Pt ℓ)) K_pub w hw qR (fsRatchetCostBudgetN qR qep)
      (cd.prgRedAuth (slotToHybridHopIndex qR j))
      (reSampR2 (fsSampFn ℓ Pt w hw) (R.prgRedAuth (slotToHybridHopIndex qR j)))
  multiRedAuth : ∀ la : Bool,
    FsAdv2SimW P WF.slot (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (FsPubG Pt ℓ)) K_pub w qR qR (fsRatchetCostBudgetN qR qep) (cd.multiRedAuth la)
      (reSampR2 (fsSampFn ℓ Pt w hw) (R.multiRedAuth la))

/-- **`MapsCongr.FsAgreeW` for `compileFsRAMRedsR`**. -/
theorem fsToMaps_agreeRW {idOf : Party → IdentityKey} {P : SessPrimArgs ℓ Pt}
    {WF : WFits Pt ℓ} {Kc : Classes Pt ℓ}
    {w : ℕ} {hw : 0 < w} {qR qep : ℕ}
    {cd : FsCompileCodeR ℓ Pt P.C P.encT w hw}
    {R : FsCostedReds P.C protoSignalCodec ℓ P.encT idOf}
    (h : FsCompileSimRW P WF w hw qR qep cd R Kc.fs Kc.pub Kc.slot) :
    FsAgreeW WF Kc qR
      ((compileFsRAMRedsR ℓ Pt P.C P.encT w hw cd R).toMaps P w qR qep) (fsDslMaps qR R) where
  pubRed _ hX := h.pubRed.advEqW (atomicSampR_deq w hw) _ (fsaeadPubTargetIface_fwdU ℓ Pt) rfl hX
  prgRedZero j hj _ hX := (h.prgRedZero j hj).prgEq hX
  multiRed la _ hX := (h.multiRed la).advEqW (atomicSampR_deq w hw) _
    (slotOtccaTargetIface_fwdU ℓ Pt) rfl hX
  slotSaltRed j hj _ hX := (h.slotSaltRed j hj).advEqW (atomicSampR_deq w hw) _
    (slotOtccaTargetIface_fwdU ℓ Pt) rfl hX
  lSaltRed _ hX := advEqW_true_iff.mp
    (h.lSaltRed.advEqW (atomicSampR_deq w hw) _ (saltPrfTargetIface_fwdU ℓ Pt) rfl hX)
  slotWireRed j hj _ hX := (h.slotWireRed j hj).advEqW (atomicSampR_deq w hw) _
    (slotOtccaTargetIface_fwdU ℓ Pt) rfl hX
  lWireRed _ hX := h.lWireRed.advEqW (atomicSampR_deq w hw) _ (wireOtccaTargetIface_fwdU ℓ Pt) rfl
    hX
  prgRedAuth j hj _ hX := (h.prgRedAuth j hj).prgEq hX
  multiRedAuth la _ hX := (h.multiRedAuth la).advEqW (atomicSampR_deq w hw) _
    (slotOtccaTargetIface_fwdU ℓ Pt) rfl hX

/-! ### `hY`-discharged simulation structures for `fsCostedRedsInst` (`FsInstSimRW`) -/

/-- `FsAdv1SimW` with `hY` omitted (discharged unconditionally via `FsQueryCaps` + `ReSamp`). -/
structure FsInstAdv1SimRW (P : SessPrimArgs ℓ Pt) {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w qF : Nat) (cd : FsAdv1Code ℓ Pt P.C P.encT W I)
    (R : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .bool) : Prop where
  hB : 28 ≤ cd.B
  hwB : 23 * w + 30 ≤ 128 * cd.B
  sim : FsAdv1SimBody P WFit hI g w qF cd R fun Q_in =>
    ∀ X, K_in X → IsQueryBoundP X (fun q => q.isRight = true) qF ∧ AllGameQueries Q_in X

/-- `FsAdv2SimW` with `hY` omitted (discharged unconditionally via `FsQueryCaps` + `ReSamp`). -/
structure FsInstAdv2SimRW (P : SessPrimArgs ℓ Pt) {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w qF : Nat) (cd : FsAdv2Code ℓ Pt P.C P.encT W I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .unit .unit
      .bool) : Prop where
  hB : 28 ≤ cd.B
  hwB : 23 * w + 30 ≤ 128 * cd.B
  sim : FsAdv2SimBody P WFit hI g w qF cd R fun Q_in QT =>
    ∀ X, K_in X → AllGameQueries Q_in X ∧
      AllTargetQueries QT
        ((fsLiftRest2 ℓ Pt P.C P.encT W I R).eval1 (fun _ => X) () qF false >>= fun o =>
          (fsLiftRest2 ℓ Pt P.C P.encT W I R).eval2 o.2 () qF false)

/-- `FsCoin2SimRW` with `hY` omitted (discharged unconditionally via `FsQueryCaps` + `ReSamp`). -/
structure FsInstCoin2SimRW (P : SessPrimArgs ℓ Pt) {κ : Type}
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w : ℕ) (hw : 0 < w) (qF : ℕ) (cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool) : Prop where
  hB : 28 ≤ cd.B
  hwB : 23 * w + 30 ≤ 128 * cd.B
  sim : FsCoin2SimBody P g w hw qF cd R fun rc Q_in QT =>
    ∀ X, K_in X → AllGameQueries Q_in X ∧
      AllTargetQueries QT
        ((fsLiftCoin2R ℓ Pt P.C P.encT w hw R).eval1 (fun _ => X) rc qF false >>= fun o =>
          (fsLiftCoin2R ℓ Pt P.C P.encT w hw R).eval2 o.2 () qF false)

/-- **Reduced `FsCompileSimRW` bundle for `fsCostedRedsInst`**: wire surjections, `hIU`, `AnsOK`,
AND all nine output query-cap (`hY`) obligations are discharged!

**Satisfiability at `w = 64` (RET §3 witness summary)**:
* Instantiated at `B = 35` (`RAMWordWindow w`: `64 ≤ w ≤ 128`), `cd.E = fsEMF ℓ Pt P.C P.encT w
  sigParseTbl` (`FsExtCode`, with `fsEMF0` already covering `lWireRed` unconditionally),
  `SampCode` from `FsExtCode.fsAdvSampCode` / `fsCoinSampCode`, `Q` / `QT` excluding `padRest`
  (`.spqr .chain`) and bounding `.signalMsgEncode` on `RAMWidthOK`, `lWireRed` queries restricted
  to 66-byte `lIds` (`FsExtCode.lWireRedR_gen`), and `WF : WFits Pt ℓ` matching SC3/SC4's
  `natFitClassesAt` + `wireGameFit (lWire P.C protoSignalCodec ℓ)`. -/
structure FsInstSimRW {idOf : Party → IdentityKey} (P : SessPrimArgs ℓ Pt)
    (WF : WFits Pt ℓ) (w : ℕ) (hw : 0 < w) (qR : ℕ) (cd : FsCompileCodeR ℓ Pt P.C P.encT w hw)
    (K_fs : FsAdv Pt ℓ → Prop) (K_pub : FsPubAdv Pt ℓ → Prop) (K_slot : SlotAdv Pt ℓ → Prop) :
    Prop where
  pubRed : FsInstAdv1SimRW P WF.pub (fsaeadPubWireSurjR ℓ Pt w hw)
    (gameOf (FsG Pt ℓ)) K_fs w qR cd.pubRed
    (reSampR (fsSampFn ℓ Pt w hw)
      (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).pubRed)
  prgRedZero : ∀ j < fsSlotCount qR,
    FsInstCoin2SimRW P (gameOf (FsPubG Pt ℓ)) K_pub w hw qR
      (cd.prgRedZero (slotToHybridHopIndex qR j))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).prgRedZero
          (slotToHybridHopIndex qR j)))
  multiRed : ∀ la : Bool,
    FsInstAdv2SimRW P WF.slot (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (FsPubG Pt ℓ)) K_pub w qR (cd.multiRed la)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).multiRed la))
  slotSaltRed : ∀ j < fsSlotCount qR,
    FsInstAdv1SimRW P WF.slot (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (SlotG Pt ℓ)) K_slot w qR (cd.slotSaltRed (slotToHybridHopIndex qR j))
      (reSampR (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).slotSaltRed
          (slotToHybridHopIndex qR j)))
  lSaltRed : FsInstAdv1SimRW P (fun _ _ => True) (saltPrfWireSurjR ℓ Pt w hw)
    (gameOf (SlotG Pt ℓ)) K_slot w qR cd.lSaltRed
    (reSampR (fsSampFn ℓ Pt w hw)
      (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).lSaltRed)
  slotWireRed : ∀ j < fsSlotCount qR,
    FsInstAdv1SimRW P WF.slot (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (SlotG Pt ℓ)) K_slot w qR (cd.slotWireRed (slotToHybridHopIndex qR j))
      (reSampR (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).slotWireRed
          (slotToHybridHopIndex qR j)))
  lWireRed : FsInstAdv1SimRW P WF.wire (wireOtccaSurjR ℓ Pt w hw)
    (gameOf (SlotG Pt ℓ)) K_slot w qR cd.lWireRed
    (reSampR (fsSampFn ℓ Pt w hw)
      (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).lWireRed)
  prgRedAuth : ∀ j < fsSlotCount qR,
    FsInstCoin2SimRW P (gameOf (FsPubG Pt ℓ)) K_pub w hw qR
      (cd.prgRedAuth (slotToHybridHopIndex qR j))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).prgRedAuth
          (slotToHybridHopIndex qR j)))
  multiRedAuth : ∀ la : Bool,
    FsInstAdv2SimRW P WF.slot (slotOtccaWireSurjR ℓ Pt w hw)
      (gameOf (FsPubG Pt ℓ)) K_pub w qR (cd.multiRedAuth la)
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).multiRedAuth la))

private theorem reSampR2_guard_chDone_zero {Pr : Prop} [Decidable Pr]
    {S : Sig} {O : Ops S} {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} {f : SampFn I} {E : TEmbed T T'} {tbl : OpQTbl O T'}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (dAIn : ReductionDsl.Expr O [] aIn) (dR : ReductionDsl.Expr O [] Cd.R)
    (dCh : ReductionDsl.Expr O [] ch) (dOut : ReductionDsl.Expr O [] out)
    (wt : (withOpQ (reSampI I f) E tbl (noStbl (reSampI I f))).Tag → ℕ)
    (h1 : (liftC (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampC f R.chDone)).queries wt
      (fun _ => 0) = 0)
    (h2 : (liftC (reSampI I f) E tbl (noStbl (reSampI I f))
      (reSampC f (dummyTwoStageRed (I := I) (C := Cd) (rIn := rIn) (aOut := aOut) (rIn2 := rIn2)
        dAIn dR dCh dOut).chDone)).queries wt (fun _ => 0) = 0) :
    (liftC (reSampI I f) E tbl (noStbl (reSampI I f))
      (reSampR2 f (guardTwoStageRed Pr R dAIn dR dCh dOut)).chDone).queries wt (fun _ => 0) = 0 := by
  by_cases hP : Pr
  · rw [show guardTwoStageRed Pr R dAIn dR dCh dOut = R by simp [guardTwoStageRed, hP]]; exact h1
  · rw [show guardTwoStageRed Pr R dAIn dR dCh dOut =
      dummyTwoStageRed dAIn dR dCh dOut by simp [guardTwoStageRed, hP]]; exact h2

private theorem reSampR2_guard_handlePost_zero {Pr : Prop} [Decidable Pr]
    {S : Sig} {O : Ops S} {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    {I : Iface S T} {f : SampFn I} {E : TEmbed T T'} {tbl : OpQTbl O T'}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (dAIn : ReductionDsl.Expr O [] aIn) (dR : ReductionDsl.Expr O [] Cd.R)
    (dCh : ReductionDsl.Expr O [] ch) (dOut : ReductionDsl.Expr O [] out)
    (wt : (withOpQ (reSampI I f) E tbl (noStbl (reSampI I f))).Tag → ℕ)
    (h1 : (liftC (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampC f R.handlePost)).queries wt
      (fun _ => 0) = 0)
    (h2 : (liftC (reSampI I f) E tbl (noStbl (reSampI I f))
      (reSampC f (dummyTwoStageRed (I := I) (C := Cd) (rIn := rIn) (aOut := aOut) (rIn2 := rIn2)
        dAIn dR dCh dOut).handlePost)).queries wt (fun _ => 0) = 0) :
    (liftC (reSampI I f) E tbl (noStbl (reSampI I f))
      (reSampR2 f (guardTwoStageRed Pr R dAIn dR dCh dOut)).handlePost).queries wt
        (fun _ => 0) = 0 := by
  by_cases hP : Pr
  · rw [show guardTwoStageRed Pr R dAIn dR dCh dOut = R by simp [guardTwoStageRed, hP]]; exact h1
  · rw [show guardTwoStageRed Pr R dAIn dR dCh dOut =
      dummyTwoStageRed dAIn dR dCh dOut by simp [guardTwoStageRed, hP]]; exact h2

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
theorem prgRedZeroR_handlePost_zero {P : SessPrimArgs ℓ Pt} {idOf : Party → IdentityKey}
    {w : ℕ} {hw : 0 < w} (qR m : ℕ) (wt) :
    (liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt P.C P.encT)
      (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).prgRedZero m)).handlePost).queries
      wt (fun _ => 0) = 0 := by
  dsimp only [fsCostedRedsInst]; exact reSampR2_guard_handlePost_zero _ _ _ _ _ wt rfl rfl

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
theorem prgRedAuthR_handlePost_zero {P : SessPrimArgs ℓ Pt} {idOf : Party → IdentityKey}
    {w : ℕ} {hw : 0 < w} (qR m : ℕ) (wt) :
    (liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt P.C P.encT)
      (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).prgRedAuth m)).handlePost).queries
      wt (fun _ => 0) = 0 := by
  dsimp only [fsCostedRedsInst]; exact reSampR2_guard_handlePost_zero _ _ _ _ _ wt rfl rfl

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
theorem multiRedR_handlePost_zero {P : SessPrimArgs ℓ Pt} {idOf : Party → IdentityKey}
    {w : ℕ} {hw : 0 < w} (qR : ℕ) (la : Bool) (wt) :
    (liftC (slotOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).multiRed la)).handlePost).queries
      wt (fun _ => 0) = 0 := by
  dsimp only [fsCostedRedsInst]; exact reSampR2_guard_handlePost_zero _ _ _ _ _ wt rfl rfl

omit [Inhabited Pt] [Zero Pt] [SampleableType Pt] in
theorem multiRedAuthR_handlePost_zero {P : SessPrimArgs ℓ Pt} {idOf : Party → IdentityKey}
    {w : ℕ} {hw : 0 < w} (qR : ℕ) (la : Bool) (wt) :
    (liftC (slotOtccaTargetIfaceR ℓ Pt w hw) (TEmbed.mid (sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt P.C P.encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw))
      (reSampR2 (fsSampFn ℓ Pt w hw)
        ((fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR).multiRedAuth la)).handlePost).queries
      wt (fun _ => 0) = 0 := by
  dsimp only [fsCostedRedsInst]; exact reSampR2_guard_handlePost_zero _ _ _ _ _ wt rfl rfl

omit [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem liftRestRed2_advCls_bound {ιW κ : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G}
    {P : SessPrimArgs ℓ Pt} {qOut cc qF : ℕ}
    {R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .unit .unit
      .bool}
    (X : OracleComp (unifSpec + G) Bool)
    (h : ∀ j, IsQueryBoundP
      (evalTwoStage1
        (liftRed2 I (TEmbed.mid (sessPrimSpec ℓ Pt) W) (fsTblAdv ℓ Pt P.C P.encT W) (noStbl I) R)
        qF false (fun _ => X) ())
      (fun i => advCls ℓ Pt ιW j i = true) (![qOut, cc] j)) :
    ∀ j, IsQueryBoundP
      ((fsLiftRest2 ℓ Pt P.C P.encT W I R).eval1 (fun _ => X) () qF false >>= fun o =>
        (fsLiftRest2 ℓ Pt P.C P.encT W I R).eval2 o.2 () qF false)
      (fun i => advCls ℓ Pt ιW j i = true) (![qOut, cc] j) := fun j => by
  simpa only [evalTwoStage1, fsLiftRest2,
    Computational.Proofs.WordRAM.Session.LiftCompileJ.liftRestRed2,
    inlRed2_eval1, inlRed2_eval2] using h j

private theorem fsInstAdv1SimRW_to_simW {P : SessPrimArgs ℓ Pt} {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I}
    {hI : WireSurj W (reSampI I f)}
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {G : OracleSpec κ} {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop}
    {w qF qOut cc : ℕ} {cd : FsAdv1Code ℓ Pt P.C P.encT W (reSampI I f)}
    {R : CostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .bool}
    (hp : FsInstAdv1SimRW P WFit hI g K_in w qF cd (reSampR f R))
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut)
    (hC : R.totalCost qF ≤ cc) :
    FsAdv1SimW P WFit hI g K_in w qF qOut cc cd (reSampR f R) := by
  obtain ⟨hB, hwB, enc, A, Q_in, Q, InvN, Reach, hh, hQi, hQs, hQf, hd, hpi, hpr, hc, hK⟩ := hp
  refine ⟨hB, hwB, enc, A, Q_in, Q, InvN, Reach, hh, hQi, hQs, hQf, hd, hpi, hpr, hc,
    fun X hX => ?_⟩
  obtain ⟨hQ', hG⟩ := hK X hX
  exact ⟨hQ', hG, liftRed_advCls_queryBound (I := reSampI I f) _
    (fsTblAdv_one_le_cost P.C P.encT _) (fsTblAdv_advCls0_false P.C P.encT _) hIU
    (reSampR f R) ((totalQueries_reSampR f R _ _ qF).trans_le hQ)
    ((totalCost_reSampR f R qF).trans_le hC) (fun _ => X) () (fun _ => hQ')⟩

private theorem fsInstCoin2SimRW_to_simRW {P : SessPrimArgs ℓ Pt} {κ : Type}
    {G : OracleSpec κ} {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop}
    {w : ℕ} {hw : 0 < w} {qF cc : ℕ} {cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw}
    {R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIface ℓ Pt) G Cd
      (.prod BV256 BV256) .unit .bool .unit .unit .bool}
    (hp : FsInstCoin2SimRW P g K_in w hw qF cd (reSampR2 (fsSampFn ℓ Pt w hw) R))
    (hChDone : ∀ wt,
      (liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt))
        (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
        (reSampR2 (fsSampFn ℓ Pt w hw) R).chDone).queries wt (fun _ => 0) = 0)
    (hPost : ∀ wt,
      (liftC (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt))
        (fsTblCoin ℓ Pt P.C P.encT) (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw))
        (reSampR2 (fsSampFn ℓ Pt w hw) R).handlePost).queries wt (fun _ => 0) = 0)
    (hC : R.totalCost qF ≤ cc) :
    FsCoin2SimRW P g K_in w hw qF cc cd (reSampR2 (fsSampFn ℓ Pt w hw) R) := by
  obtain ⟨hB, hwB, hrc⟩ := hp
  refine ⟨hB, hwB, fun rc => ?_⟩
  obtain ⟨enc, A, Q_in, YOK, QT, Inv1, Inv2, InvP, Reach1, Reach2, ReachP, hy, hh, hd, himpl,
    hK⟩ := hrc rc
  refine ⟨enc, A, Q_in, YOK, QT, Inv1, Inv2, InvP, Reach1, Reach2, ReachP, hy, hh, hd, himpl,
    fun X hX => ?_⟩
  obtain ⟨hG, hQT⟩ := hK X hX
  exact ⟨hG, hQT, liftRed2_coinCls_queryBound (I := coinOnlyBaseIfaceR ℓ Pt w hw)
    Empty.elim _ (fsTblCoin_one_le_cost P.C P.encT) (coinOnlyBaseIface_fwdU ℓ Pt)
    (reSampR2 (fsSampFn ℓ Pt w hw) R) hChDone hPost
    ((totalCost_reSampR2 (fsSampFn ℓ Pt w hw) R qF).trans_le hC) (fun _ => X) rc⟩

private theorem fsInstAdv2SimRW_to_simW {P : SessPrimArgs ℓ Pt} {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    {WFit : ∀ t : W.Domain, W.Range t → Prop}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {f : SampFn I}
    {hI : WireSurj W (reSampI I f)}
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    {G : OracleSpec κ} {g : GameWireCodec G} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {K_in : OracleComp (unifSpec + G) Bool → Prop}
    {w qF qOut cc : ℕ} {cd : FsAdv2Code ℓ Pt P.C P.encT W (reSampI I f)}
    {R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .unit .unit
      .bool}
    (hp : FsInstAdv2SimRW P WFit hI g K_in w qF cd (reSampR2 f R))
    (hChDone : ∀ wt,
      (liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f))
        (reSampR2 f R).chDone).queries wt (fun _ => 0) = 0)
    (hPost : ∀ wt,
      (liftC (reSampI I f) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (fsTblAdv ℓ Pt P.C P.encT W) (noStbl (reSampI I f))
        (reSampR2 f R).handlePost).queries wt (fun _ => 0) = 0)
    (hQ : R.totalQueries (fun _ => 1) (fun _ => 0) qF ≤ qOut)
    (hC : R.totalCost qF ≤ cc) :
    FsAdv2SimW P WFit hI g K_in w qF qOut cc cd (reSampR2 f R) := by
  obtain ⟨hB, hwB, enc, A, Q_in, YOK, QT, Inv1, Inv2, InvP, Reach1, Reach2, ReachP, hy, hh, hd,
    hp0, hc, hK⟩ := hp
  refine ⟨hB, hwB, enc, A, Q_in, YOK, QT, Inv1, Inv2, InvP, Reach1, Reach2, ReachP, hy, hh, hd,
    hp0, hc, fun X hX => ?_⟩
  obtain ⟨hG, hQT⟩ := hK X hX
  exact ⟨hG, hQT, liftRestRed2_advCls_bound X
    (liftRed2_advCls_queryBound (I := reSampI I f) _
      (fsTblAdv_one_le_cost P.C P.encT _) (fsTblAdv_advCls0_false P.C P.encT _) hIU
      (reSampR2 f R) hChDone hPost
      ((totalQueries_reSampR2 f R _ _ qF).trans_le hQ)
      ((totalCost_reSampR2 f R qF).trans_le hC) (fun _ => X) ())⟩

theorem FsInstSimRW.toFsCompileSimRW {idOf : Party → IdentityKey} {P : SessPrimArgs ℓ Pt}
    {WF : WFits Pt ℓ} {w : ℕ} {hw : 0 < w} {qR : ℕ} (qep : ℕ)
    {cd : FsCompileCodeR ℓ Pt P.C P.encT w hw}
    {K_fs : FsAdv Pt ℓ → Prop} {K_pub : FsPubAdv Pt ℓ → Prop} {K_slot : SlotAdv Pt ℓ → Prop}
    (h : FsInstSimRW (idOf := idOf) P WF w hw qR cd K_fs K_pub K_slot) :
    FsCompileSimRW P WF w hw qR qep cd
      (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR)
      K_fs K_pub K_slot := by
  have hb := fsCostedRedsInst_bounds (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR qep
  exact
    { pubRed := fsInstAdv1SimRW_to_simW (fsaeadPubTargetIface_fwdU ℓ Pt) h.pubRed hb.1.2.2.1 hb.1.1
      prgRedZero := fun j hj => fsInstCoin2SimRW_to_simRW (h.prgRedZero j hj)
        (fun wt => by dsimp only [fsCostedRedsInst]; exact reSampR2_guard_chDone_zero _ _ _ _ _ wt rfl rfl)
        (prgRedZeroR_handlePost_zero qR _) (hb.2.1 j hj).1
      multiRed := fun la => fsInstAdv2SimRW_to_simW (slotOtccaTargetIface_fwdU ℓ Pt) (h.multiRed la)
        (fun wt => by dsimp only [fsCostedRedsInst]; exact reSampR2_guard_chDone_zero _ _ _ _ _ wt rfl rfl)
        (multiRedR_handlePost_zero qR la) (hb.2.2.1 la).2.2.1 (hb.2.2.1 la).1
      slotSaltRed := fun j hj => fsInstAdv1SimRW_to_simW (slotOtccaTargetIface_fwdU ℓ Pt)
        (h.slotSaltRed j hj) (hb.2.2.2.1 j hj).2.2.1 (hb.2.2.2.1 j hj).1
      lSaltRed := fsInstAdv1SimRW_to_simW (saltPrfTargetIface_fwdU ℓ Pt) h.lSaltRed
        hb.2.2.2.2.1.2.2.1 hb.2.2.2.2.1.1
      slotWireRed := fun j hj => fsInstAdv1SimRW_to_simW (slotOtccaTargetIface_fwdU ℓ Pt)
        (h.slotWireRed j hj) (hb.2.2.2.2.2.1 j hj).2.2.1 (hb.2.2.2.2.2.1 j hj).1
      lWireRed := fsInstAdv1SimRW_to_simW (wireOtccaTargetIface_fwdU ℓ Pt) h.lWireRed
        hb.2.2.2.2.2.2.1.2.2.1 hb.2.2.2.2.2.2.1.1
      prgRedAuth := fun j hj => fsInstCoin2SimRW_to_simRW (h.prgRedAuth j hj)
        (fun wt => by dsimp only [fsCostedRedsInst]; exact reSampR2_guard_chDone_zero _ _ _ _ _ wt rfl rfl)
        (prgRedAuthR_handlePost_zero qR _) (hb.2.2.2.2.2.2.2.1 j hj).1
      multiRedAuth := fun la => fsInstAdv2SimRW_to_simW (slotOtccaTargetIface_fwdU ℓ Pt)
        (h.multiRedAuth la)
        (fun wt => by dsimp only [fsCostedRedsInst]; exact reSampR2_guard_chDone_zero _ _ _ _ _ wt rfl rfl)
        (multiRedAuthR_handlePost_zero qR la) (hb.2.2.2.2.2.2.2.2 la).2.2.1
        (hb.2.2.2.2.2.2.2.2 la).1 }


/-- **`MapsCongr.FsAgreeW` for `compileFsRAMRedsR` on `fsCostedRedsInst`** (`hY` discharged). -/
theorem fsToMaps_agreeW_instR {idOf : Party → IdentityKey} {P : SessPrimArgs ℓ Pt}
    {WF : WFits Pt ℓ} {Kc : Classes Pt ℓ}
    {w : ℕ} {hw : 0 < w} {qR qep : ℕ} {cd : FsCompileCodeR ℓ Pt P.C P.encT w hw}
    (h : FsInstSimRW (idOf := idOf) P WF w hw qR cd Kc.fs Kc.pub Kc.slot) :
    FsAgreeW WF Kc qR
      ((compileFsRAMRedsR ℓ Pt P.C P.encT w hw cd
        (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR)).toMaps P w qR qep)
      (fsDslMaps qR (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf qR)) :=
  fsToMaps_agreeRW (h.toFsCompileSimRW qep)

/-- Session-level specialization (`fsQ q = min (2 * q) (q + 2)`, `qep + 1`) matching SC4's
`MapsCongr.FsAgreeW` conjunct of `SessionRAMLink`. -/
theorem fsToMaps_agreeW_instR_session {idOf : Party → IdentityKey} {P : SessPrimArgs ℓ Pt}
    {WF : WFits Pt ℓ} {Kc : Classes Pt ℓ}
    {w : ℕ} {hw : 0 < w} {qep q : ℕ} {cd : FsCompileCodeR ℓ Pt P.C P.encT w hw}
    (h : FsInstSimRW (idOf := idOf) P WF w hw (fsQ q) cd Kc.fs Kc.pub Kc.slot) :
    FsAgreeW WF Kc (min (2 * q) (q + 2))
      ((compileFsRAMRedsR ℓ Pt P.C P.encT w hw cd
        (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf (fsQ q))).toMaps P w
        (fsQ q) (qep + 1))
      (fsDslMaps (min (2 * q) (q + 2))
        (fsCostedRedsInst (Pt := Pt) P.C protoSignalCodec ℓ P.encT idOf (fsQ q))) :=
  fsToMaps_agreeW_instR h

end SimW

end Computational.Proofs.WordRAM.Session.FsSimW
