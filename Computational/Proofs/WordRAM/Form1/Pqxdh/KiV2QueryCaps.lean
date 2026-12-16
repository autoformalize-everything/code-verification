/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.ReductionDsl.StepSim
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH
import Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDhEvalEq
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KeyInd1KeySigBounds
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHHandlerRefine
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndSigKHHandlerRefine
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXBase
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhErase
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhEraseGdh

/-!
# V2 `QBLe`, Single-Pass Reflective `QAbs`, `sig`/`ddh` Bounds, & `Res1ForAbstract.queryCaps` (`KiV2QueryCaps`)
-/

public section

set_option autoImplicit false

open scoped ReductionDsl
open Computational.Proofs.SignalPqxdh.AtomicLift (embedEnv embedTy embedVal embedVal_projVal
  mapComp mapComp_eval mapComp_queries_le projVal samplerZeroQueryWeight_eq tlSigDdhKeyInd
  tlSigDdhKeyInd_ddhW tlSigDdhKeyInd_sigW)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (activeSigBudget
  fgActiveTotalIndexCount gdh1KeyActiveStateTy sig1KeyActiveStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindGapDhPrimBoundsH (fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdh1KeyActiveKindStateTy
  gdh1KeyKindBaseInit gdh1KeyKindBaseInit_unsupported gdh1KeyKindInitC gdhKindGenOpkLeg
  gdhKindInitPrinLeg gdhKindRoArm gdhWrapDelegNoFgLeg initParams1KeyKindC liftSigDdhNoFgArm
  liftSigDdhSessArm sig1KeyActiveKindStTy sig1KeyKindBaseFinish sig1KeyKindBaseInit
  sig1KeyKindBaseInit_unsupported sig1KeyKindInitC sigKindInitPrinLeg sigKindRoArm
  sigWrapGdh2NoFgLeg)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (fgKeyInd1KeyGapDhKindAtomicProgH
  gdh1KeyKindHandleCH gdhKindAcceptNoOpkSessLegH gdhKindAcceptOpkSessLegH gdhKindGenSpkLegH
  gdhKindInitiateSessLegH genSpk1KeyActiveGdhBH sig1KeyKindHandleCH sig1KeyTargetGenSpkBH
  sigKeyInd1KeyKindAtomicProgH sigKindAcceptNoOpkSessLegH sigKindAcceptOpkSessLegH
  sigKindGenSpkLegH sigKindInitiateSessLegH)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindSigPrimBoundsH (compRename_queries'
  sigKeyInd1KeyKindAtomicProgH_primBounded_gdhPrimQueryBudget)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (atomicRNoneE
  dispatchKeyIndQ runAt2)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase (dispatchKeyIndQ_eval
  runAt2_eval)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels
  emptyFgShadowE fgSessCtrTy fgShadowAtomicTy gdhLift1Key keyIndKFuelsOfBudget
  roParsedShadowAtomicC simShadowAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (extractMode0KCH
  gdhFinishKH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKHHandlerRefine (noFgArm_eval
  sessArm_eval)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin run_eq_of_implA_q)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireBridge)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.Simulation (simulateQ_wireRedR wireRedR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange CanonWidths
  canonAuthSigDdhC_eval canonAuthSigDdhQuery pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (gdhKH_toAuth_inRange
  sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC canonKiTruncQuery
  canonKiTruncR truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (answersInSInvQ_of_imp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns
  pqAuthSigDdh_tight_wireCompat)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts (kiAns
  shortAnsAt_pqChal_to_keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXBase (kiF0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhErase (erase_ro erase_sigAccNoOpk
  erase_sigAccOpk erase_sigIni)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhEraseGdh (erase_gdhAccNoOpk
  erase_gdhAccOpk erase_gdhIni)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 WireCompat pqBaseSampFn
  pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedBounded_gdh
  clampFixedBounded_sig clampIn1 clampIn1_eval pqSigDdhToAuthR_clampIn1
  redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrCerts (eraseLoopsC eraseLoopsE
  kiS0)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonQueryCaps (assocPred
  isQueryBoundP_simulateQ_restrictAssoc liftStateless liftStateless_comp
  restrictAnsAt_eq_restrictAssoc_comp restrictAssoc simulateQ_run'_liftStateless
  wireQueriesWithin_true)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (AdvGameBounded GdhInHonest
  KeyIndAdvOK SigInHonest gdhChalPreds isQueryBoundP_min isQueryBoundP_mono_pred
  liftChalPred pqChalAnsBudget sigChalPreds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (WireSec pqSigDdhToAuthR
  pqSigDdhToAuthR_eval)
open Computational.Proofs.WordRAM.Form1.QueryCapTransfer (run_simulateQ_stateT_query_bind)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.WireTransport (simulateQ_evalKernel_transport)
open MainSecurity (BitCodec OracleRAMTransducer ShortAnsAt TransducerWireSpec restrictAnsAt
  specAnsAt)
open MainSecurity.RAMBound (unifAssocBridge)
open Matrix (vecCons vecEmpty)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops PB Sig Ty Var anyML
  anyML_queryBound consumeFirstML consumeFirstML_queryBound findML findML_queryBound foldML
  foldML_queryBound handlerImpl isQueryBoundP_of_imp iterM iterM_queryBound mapML
  mapML_queryBound onGame pqAtomicOps pqAtomicSig pqKeyIndCodec pqSigAndDdhIface)
open SignalPqxdh (BoundedAdv Bytes KeyIndAdversary KeyIndQuery PrimBaseSpec QueryBudget
  Setup isDdhChalQuery isSigChalQuery keyIndSpec primSpec sigAndDdhSpec)
open SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open SignalPqxdh.LegacyCosted (pqGapDhIface pqxdhOps)
open SignalPqxdh.Security (chalIfaceDdhQueryWeight chalIfaceSigQueryWeight
  gdhPrimQueryBudget gdhQueryBudget keyIndKindCounts samplerZeroQueryWeight)
open SignalPqxdh.Security.RAM (gdhWire keyIndGame sigWire)
open SignalPqxdh.Security.ReductionDsl.KeyInd (Ext PT bernoulliRatioGdhC bindV caseOptV
  chooseArm2C corruptB findMapStepC genOpkGdh2B initDh1CandHC keyIndRespTy letV
  liftGdhToSigDdh_sigQueries logFindC natEq qSigDdhSign registerGdhB respDh1CandC revealB
  revealSpkB s1Budget s1Prim_sigQueries simTy spkPowsC testB v wrapBase2 wrapSim2)
open SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh (liftGdhComp liftGdhComp_queries_ddh
  liftGdhComp_queries_sig sigChalQ_dsl_queries_sig)
open SignalPqxdh.Security.ReductionDsl.KeyIndGapDh (bindV_queries caseOptV_queries
  ddhQ_queries_wDdhGdh findMV_queries foldMV_queries gPrim_queries_wDdhGdh letV_queries
  mapMV_queries wDdhGdh wsZero)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2QueryCaps

export PqCanonQueryCaps (restrictAssoc assocPred wireQueriesWithin_true)

open OracleComp OracleSpec

private abbrev CompSD (α : Type) := OracleComp (PrimBaseSpec + sigAndDdhSpec) α
private abbrev LegSig := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
private abbrev StK (stTy : PT) : Ty pqAtomicSig := .prod (embedTy stTy) fgShadowAtomicTy
private abbrev PayE (S : Setup) (stTy : PT) (PayA : Ty pqAtomicSig) (qPayTy : PT) :=
  Expr pqAtomicOps (PayA :: [StK stTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy)
private abbrev NfLeg (stTy qPayTy : PT) :=
  Comp pqxdhOps LegSig [stTy, qPayTy] (.prod keyIndRespTy stTy)
private abbrev SeLeg (stTy qPayTy : PT) :=
  Comp pqxdhOps LegSig [.prod stTy fgSessCtrTy, qPayTy] (.prod keyIndRespTy (.prod stTy fgSessCtrTy))
local notation "kC" => pqKeyIndCodec
local notation "kF" => keyIndKFuelsOfBudget
local notation "kG" => keyIndGame
local notation "Unsp" => tlSigDdhKeyInd.unsupportedW

/-! ## §1. Generic `QBLe` / `CompStructTrans` / `reSampR` & `res1_assoc_queryCaps` -/

section RestrictAssocTransport

abbrev coinQ {ιX : Type} {X : OracleSpec ιX} (u : unifSpec.Domain) :
    OracleComp (PrimBaseSpec + X) (unifSpec.Range u) :=
  query (spec := PrimBaseSpec + X) (.inl (.inl u))

theorem simulateQ_coin_bind_isQueryBoundP_iff {ιX : Type} {X : OracleSpec ιX}
    (P : (PrimBaseSpec + X).Domain → Prop) [DecidablePred P] (hP0 : ∀ u, ¬ P (.inl (.inl u)))
    {α β : Type} (p : ProbComp α) (k : α → OracleComp (PrimBaseSpec + X) β) (M : ℕ) :
    ((simulateQ (fun u => coinQ (X := X) u) p >>= k).IsQueryBoundP P M) ↔
      ∀ a ∈ support p, (k a).IsQueryBoundP P M := by
  induction p using OracleComp.inductionOn generalizing M with
  | pure _ => simp
  | query_bind u mx ih =>
    simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query, bind_assoc]
    rw [show (liftM (coinQ (X := X) u) >>= _) = (liftM ((PrimBaseSpec + X).query (.inl (.inl u))) >>= _) from rfl,
      isQueryBoundP_query_bind_iff]
    simp only [hP0 u, not_false_eq_true, true_or, ↓reduceIte, true_and]
    refine ⟨fun h a ha => by rw [mem_support_bind_iff] at ha; obtain ⟨r, _, hr⟩ := ha; exact (ih r M).mp (h r) a hr,
      fun h r => (ih r M).mpr fun a ha => h a (by rw [mem_support_bind_iff]; exact ⟨r, by simp, ha⟩)⟩

abbrev QBLe {ι : Type} {T : OracleSpec ι} (P : ι → Prop) [DecidablePred P] {α : Type}
    (m₁ m₂ : OracleComp T α) : Prop :=
  ∀ {β : Type} (k₁ k₂ : α → OracleComp T β),
    (∀ a N, (k₂ a).IsQueryBoundP P N → (k₁ a).IsQueryBoundP P N) →
    ∀ M, (m₂ >>= k₂).IsQueryBoundP P M → (m₁ >>= k₁).IsQueryBoundP P M

section QBLeLoops
variable {ι : Type} {T : OracleSpec ι} (P : ι → Prop) [DecidablePred P]

private theorem qble_pure {α : Type} (a : α) : QBLe (T := T) P (pure a) (pure a) :=
  fun _ _ hk M h => by rw [pure_bind] at h ⊢; exact hk a M h
private theorem qble_bind {α β : Type} {m₁ m₂ : OracleComp T α} {k₁ k₂ : α → OracleComp T β}
    (hm : QBLe P m₁ m₂) (hk : ∀ a, QBLe P (k₁ a) (k₂ a)) : QBLe P (m₁ >>= k₁) (m₂ >>= k₂) :=
  fun c₁ c₂ hc M h => by simp only [bind_assoc] at h ⊢; exact hm _ _ (fun a N ha => hk a c₁ c₂ hc N ha) M h
private theorem qble_ite {α : Type} : ∀ (b : Bool) {t₁ t₂ e₁ e₂ : OracleComp T α},
    QBLe P t₁ t₂ → QBLe P e₁ e₂ → QBLe P (if b then t₁ else e₁) (if b then t₂ else e₂)
  | true, _, _, _, _, ht, _ => ht
  | false, _, _, _, _, _, he => he

private theorem iterM_qble {α} {f₁ f₂ : α → OracleComp T α} (hf : ∀ a, QBLe P (f₁ a) (f₂ a)) :
    ∀ n a, QBLe P (iterM f₁ n a) (iterM f₂ n a)
  | 0, a => qble_pure P a
  | n + 1, a => qble_bind P (hf a) fun b => iterM_qble hf n b
private theorem findML_qble {α} {f₁ f₂ : α → OracleComp T Bool} (hf : ∀ a, QBLe P (f₁ a) (f₂ a)) :
    ∀ l, QBLe P (findML f₁ l) (findML f₂ l)
  | [] => qble_pure P none
  | x :: xs => qble_bind P (hf x) fun b => qble_ite P b (qble_pure P (some x)) (findML_qble hf xs)
private theorem anyML_qble {α} {f₁ f₂ : α → OracleComp T Bool} (hf : ∀ a, QBLe P (f₁ a) (f₂ a)) :
    ∀ l, QBLe P (anyML f₁ l) (anyML f₂ l)
  | [] => qble_pure P false
  | x :: xs => qble_bind P (hf x) fun b => qble_ite P b (qble_pure P true) (anyML_qble hf xs)
private theorem mapML_qble {α δ} {f₁ f₂ : α → OracleComp T δ} (hf : ∀ a, QBLe P (f₁ a) (f₂ a)) :
    ∀ l, QBLe P (mapML f₁ l) (mapML f₂ l)
  | [] => qble_pure P []
  | x :: xs => qble_bind P (hf x) fun y => qble_bind P (mapML_qble hf xs) fun ys => qble_pure P (y :: ys)
private theorem consumeFirstML_qble {α} {f₁ f₂ : α → OracleComp T Bool} (mark : α → α)
    (hf : ∀ a, QBLe P (f₁ a) (f₂ a)) : ∀ l, QBLe P (consumeFirstML f₁ mark l) (consumeFirstML f₂ mark l)
  | [] => qble_pure P (false, [])
  | x :: xs => qble_bind P (hf x) fun b => qble_ite P b (qble_pure P (true, mark x :: xs))
      (qble_bind P (consumeFirstML_qble mark hf xs) fun r => qble_pure P (r.1, x :: r.2))
private theorem foldML_qble {α δ} {f₁ f₂ : α → δ → OracleComp T δ}
    (hf : ∀ a acc, QBLe P (f₁ a acc) (f₂ a acc)) : ∀ l z, QBLe P (foldML f₁ z l) (foldML f₂ z l)
  | [], z => qble_pure P z
  | x :: xs, z => qble_bind P (hf x z) fun z' => foldML_qble hf xs z'
end QBLeLoops

structure CompStructTrans {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (I₁ I₂ : Iface S T) where
  tr : ∀ {Γ : List (Ty S)} {t : Ty S}, Comp O I₁ Γ t → Comp O I₂ Γ t
  ret : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), tr (.ret e) = .ret e
  bind : ∀ {Γ : List (Ty S)} {a b : Ty S} (c : Comp O I₁ Γ a) (d : Comp O I₁ (a :: Γ) b),
    tr (.bind c d) = .bind (tr c) (tr d)
  ite : ∀ {Γ : List (Ty S)} {t : Ty S} (b : Expr O Γ .bool) (c d : Comp O I₁ Γ t),
    tr (.ite b c d) = .ite b (tr c) (tr d)
  caseOpt : ∀ {Γ : List (Ty S)} {a t : Ty S} (e : Expr O Γ (.opt a))
    (n : Comp O I₁ Γ t) (s : Comp O I₁ (a :: Γ) t), tr (.caseOpt e n s) = .caseOpt e (tr n) (tr s)
  caseSum : ∀ {Γ : List (Ty S)} {a b t : Ty S} (e : Expr O Γ (.sum a b))
    (l : Comp O I₁ (a :: Γ) t) (r : Comp O I₁ (b :: Γ) t), tr (.caseSum e l r) = .caseSum e (tr l) (tr r)
  iter : ∀ {Γ : List (Ty S)} {t : Ty S} (n : ℕ) (e : Expr O Γ t) (body : Comp O I₁ (t :: Γ) t),
    tr (.iter n e body) = .iter n e (tr body)
  findM : ∀ {Γ : List (Ty S)} {a : Ty S} (K : ℕ) (l : Expr O Γ (.list a)) (p : Comp O I₁ (a :: Γ) .bool),
    tr (.findM K l p) = .findM K l (tr p)
  anyM : ∀ {Γ : List (Ty S)} {a : Ty S} (K : ℕ) (l : Expr O Γ (.list a)) (p : Comp O I₁ (a :: Γ) .bool),
    tr (.anyM K l p) = .anyM K l (tr p)
  mapM : ∀ {Γ : List (Ty S)} {a b : Ty S} (K : ℕ) (l : Expr O Γ (.list a)) (g : Comp O I₁ (a :: Γ) b),
    tr (.mapM K l g) = .mapM K l (tr g)
  consumeFirstM : ∀ {Γ : List (Ty S)} {a : Ty S} (K : ℕ) (l : Expr O Γ (.list a))
    (p : Comp O I₁ (a :: Γ) .bool) (mk : Expr O (a :: Γ) a),
    tr (.consumeFirstM K l p mk) = .consumeFirstM K l (tr p) mk
  foldM : ∀ {Γ : List (Ty S)} {a b : Ty S} (K : ℕ) (l : Expr O Γ (.list a)) (z : Expr O Γ b)
    (g : Comp O I₁ (a :: b :: Γ) b),
    tr (.foldM K l z g) = .foldM K l z (tr g)

theorem compTrans_qble {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I₁ I₂ : Iface S T} (P : ι → Prop) [DecidablePred P] (U : I₁.Tag → Prop)
    (M : CompStructTrans (O := O) I₁ I₂)
    (hS : ∀ {Γ : List (Ty S)} (s : I₁.smp.Samp) (e : Expr O Γ (I₁.smp.sDom s)) (ρ : Env Γ),
      QBLe P ((M.tr (.sample s e)).eval ρ) ((ReductionDsl.Comp.sample (I := I₁) s e).eval ρ))
    (hQ : ∀ {Γ : List (Ty S)} (g : I₁.Tag) (e : Expr O Γ (I₁.dom g)),
      U g → ∀ (ρ : Env Γ), QBLe P ((M.tr (.query g e)).eval ρ) ((ReductionDsl.Comp.query (I := I₁) g e).eval ρ)) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I₁ Γ t), QueriesIn U c → ∀ (ρ : Env Γ),
      QBLe P ((M.tr c).eval ρ) (c.eval ρ) := by
  intro Γ t c hU ρ
  induction c with
  | ret e => rw [M.ret]; exact qble_pure P (e.eval ρ)
  | sample s e => exact hS s e ρ
  | query g e => exact hQ g e hU ρ
  | bind _ _ i1 i2 => rw [M.bind]; exact qble_bind P (i1 hU.1 ρ) fun x => i2 hU.2 (.cons x ρ)
  | ite b _ _ i1 i2 => rw [M.ite]; exact qble_ite P (b.eval ρ) (i1 hU.1 ρ) (i2 hU.2 ρ)
  | caseOpt e _ _ i1 i2 =>
    rw [M.caseOpt]; dsimp only [ReductionDsl.Comp.eval]; cases e.eval ρ <;> [exact i1 hU.1 _; exact i2 hU.2 (.cons _ ρ)]
  | caseSum e _ _ i1 i2 =>
    rw [M.caseSum]; dsimp only [ReductionDsl.Comp.eval]; cases e.eval ρ <;> [exact i1 hU.1 (.cons _ ρ); exact i2 hU.2 (.cons _ ρ)]
  | iter n _ _ ih => rw [M.iter]; exact iterM_qble P (fun a => ih hU (.cons a ρ)) n _
  | findM _ _ _ ih => rw [M.findM]; exact findML_qble P (fun a => ih hU (.cons a ρ)) _
  | anyM _ _ _ ih => rw [M.anyM]; exact anyML_qble P (fun a => ih hU (.cons a ρ)) _
  | mapM _ _ _ ih => rw [M.mapM]; exact mapML_qble P (fun a => ih hU (.cons a ρ)) _
  | consumeFirstM _ _ _ mk ih =>
    rw [M.consumeFirstM]; exact consumeFirstML_qble P (fun a => mk.eval (.cons a ρ)) (fun a => ih hU (.cons a ρ)) _
  | foldM _ _ _ _ ih => rw [M.foldM]; exact foldML_qble P (fun a acc => ih hU (.cons a (.cons acc ρ))) _ _

section RedTrans
variable {S : Sig} {O : Ops S} {ιX : Type} {X : OracleSpec ιX} {I₁ I₂ : Iface S (PrimBaseSpec + X)}
  {κ : Type} {G : OracleSpec κ} {C : GameCodec S G}

private theorem handlerTrans_qble
    (hcoin₁ : ∀ u, I₁.fwdU u = coinQ (X := X) u) (hcoin₂ : ∀ u, I₂.fwdU u = coinQ (X := X) u)
    (P : (PrimBaseSpec + X).Domain → Prop) [DecidablePred P] (hP0 : ∀ u, ¬ P (.inl (.inl u)))
    {σ : Ty S} (hnd₁ : Comp O I₁ [σ, C.Q] (.prod C.R σ)) (hnd₂ : Comp O I₂ [σ, C.Q] (.prod C.R σ))
    (hHnd : ∀ ρ, QBLe P (hnd₂.eval ρ) (hnd₁.eval ρ)) {α : Type} (oa : OracleComp (unifSpec + G) α) :
    ∀ s : σ.denote, QBLe P ((simulateQ (handlerImpl (I := I₂) (C := C) hnd₂) oa).run s)
      ((simulateQ (handlerImpl (I := I₁) (C := C) hnd₁) oa).run s) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro s _ _ _ hk M h; simp only [simulateQ_pure, StateT.run_pure, pure_bind] at h ⊢; exact hk (a, s) M h
  | query_bind q _ ih =>
    intro s _ k₁ k₂ hk M h; rw [run_simulateQ_stateT_query_bind, bind_assoc] at h ⊢
    rcases q with u | t
    · have hL : ∀ {I : Iface S (PrimBaseSpec + X)} (hnd : Comp O I [σ, C.Q] (.prod C.R σ)),
          I.fwdU u = coinQ (X := X) u → ((handlerImpl (I := I) (C := C) hnd) (.inl u)).run s =
            (·, s) <$> (liftM ((PrimBaseSpec + X).query (.inl (.inl u))) : OracleComp (PrimBaseSpec + X) _) :=
        fun _ hc => by
          change (StateT.lift _).run s = _
          rw [hc, StateT.run_lift]
          simp [coinQ, map_eq_bind_pure_comp]
      rw [hL hnd₁ (hcoin₁ u), bind_map_left, isQueryBoundP_query_bind_iff] at h
      rw [hL hnd₂ (hcoin₂ u), bind_map_left, isQueryBoundP_query_bind_iff]
      simp only [hP0 u, not_false_eq_true, true_or, ↓reduceIte, true_and] at h ⊢
      exact fun r => ih r s k₁ k₂ hk M (h r)
    · dsimp only [handlerImpl, StateT.run, StateT.mk] at h ⊢
      simp only [bind_assoc, pure_bind] at h ⊢
      exact hHnd (.cons s (.cons (C.qenc t) .nil)) _ _ (fun p N => ih (C.rdec t p.1) p.2 k₁ k₂ hk N) M h

theorem redTrans_eval_isQueryBoundP {rIn aIn aOut out : Ty S}
    (hcoin₁ : ∀ u, I₁.fwdU u = coinQ (X := X) u) (hcoin₂ : ∀ u, I₂.fwdU u = coinQ (X := X) u)
    (P : (PrimBaseSpec + X).Domain → Prop) [DecidablePred P] (hP0 : ∀ u, ¬ P (.inl (.inl u)))
    (R₁ : CostedReduction O I₁ G C rIn aIn aOut out)
    (init₂ : Comp O I₂ [rIn] (.prod aIn R₁.σ)) (handle₂ : Comp O I₂ [R₁.σ, C.Q] (.prod C.R R₁.σ))
    (finish₂ : Comp O I₂ [R₁.σ, aOut] out)
    (hInit : ∀ ρ, QBLe P (init₂.eval ρ) (R₁.init.eval ρ))
    (hHandle : ∀ ρ, QBLe P (handle₂.eval ρ) (R₁.handle.eval ρ))
    (hFinish : ∀ ρ, QBLe P (finish₂.eval ρ) (R₁.finish.eval ρ))
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) {M : ℕ}
    (hR : (R₁.eval Adv x).IsQueryBoundP P M) :
    ((⟨R₁.σ, init₂, handle₂, finish₂⟩ :
      CostedReduction O I₂ G C rIn aIn aOut out).eval Adv x).IsQueryBoundP P M := by
  unfold ReductionDsl.CostedReduction.eval ReductionDsl.CostedReduction.impl at hR ⊢
  dsimp only at hR ⊢; rw [← bind_pure (_ >>= _)] at hR ⊢; simp only [bind_assoc] at hR ⊢
  exact hInit (.cons x .nil) _ _ (fun p N => handlerTrans_qble hcoin₁ hcoin₂ P hP0 _ _ hHandle (Adv p.1)
    p.2 _ _ (fun q K => hFinish (.cons q.2 (.cons q.1 .nil)) pure pure (fun _ _ hz => hz) K) N) M hR

private theorem coinSamp_qble {I : Iface S (PrimBaseSpec + X)}
    (hcoin : ∀ u, I.fwdU u = coinQ (X := X) u)
    (P : (PrimBaseSpec + X).Domain → Prop) [DecidablePred P] (hP0 : ∀ u, ¬ P (.inl (.inl u)))
    {α : Type} {p₁ p₂ : ProbComp α} (heq : p₁ =ᵈ p₂) :
    QBLe P (simulateQ I.fwdU p₁) (simulateQ I.fwdU p₂) := fun _ _ hk M h => by
  rw [funext hcoin, simulateQ_coin_bind_isQueryBoundP_iff P hP0] at h ⊢
  exact fun a ha => hk a M (h a (support_eq_of_evalDistEq heq ▸ ha))

theorem reSampR_eval_isQueryBoundP {I : Iface S (PrimBaseSpec + X)} {rIn aIn aOut out : Ty S}
    (f : SampFn I) (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (hcoin : ∀ u, I.fwdU u = coinQ (X := X) u)
    (P : (PrimBaseSpec + X).Domain → Prop) [DecidablePred P] (hP0 : ∀ u, ¬ P (.inl (.inl u)))
    (R : CostedReduction O I G C rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) {M : ℕ}
    (hR : (R.eval Adv x).IsQueryBoundP P M) : ((reSampR f R).eval Adv x).IsQueryBoundP P M := by
  let tr : CompStructTrans (O := O) I (reSampI I f) :=
    ⟨reSampC f, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
     fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hQ : ∀ {Γ t} (c : Comp O I Γ t) ρ, QBLe P ((reSampC f c).eval ρ) (c.eval ρ) := fun c ρ =>
    compTrans_qble P (fun _ => True) tr
      (by intro _ s e ρ'; exact coinSamp_qble hcoin P hP0 (hf s (e.eval ρ')))
      (by
        intro _ g e _ ρ' _ k₁ k₂ hk M h
        change ((I.dec g (e.eval ρ') <$> (liftM ((PrimBaseSpec + X).query (I.enc g (e.eval ρ'))) :
          OracleComp (PrimBaseSpec + X) _)) >>= k₂).IsQueryBoundP P M at h
        change ((I.dec g (e.eval ρ') <$> (liftM ((PrimBaseSpec + X).query (I.enc g (e.eval ρ'))) :
          OracleComp (PrimBaseSpec + X) _)) >>= k₁).IsQueryBoundP P M
        rw [bind_map_left, isQueryBoundP_query_bind_iff] at h ⊢
        exact ⟨h.1, fun u => hk _ _ (h.2 u)⟩)
      c (by clear ρ; induction c <;> simp [QueriesIn, *]) ρ
  exact redTrans_eval_isQueryBoundP (I₂ := reSampI I f) hcoin hcoin P hP0 R
    (reSampC f R.init) (reSampC f R.handle) (reSampC f R.finish)
    (hQ R.init) (hQ R.handle) (hQ R.finish) Adv x hR
end RedTrans

theorem res1_assoc_queryCaps_of_kernelSim1_q {ιG ιX : Type} {G : OracleSpec.{0, 0} ιG}
    {X : OracleSpec.{0, 0} ιX} [BitCodec X.Domain] [BitCodec (Σ q : X.Domain, X.Range q)]
    {I : Iface pqAtomicSig (PrimBaseSpec + X)} (B_ws : WireSec (primSpec + X) (PrimBaseSpec + X) I)
    (hCompat : WireCompat B_ws (unifAssocBridge primSpec X))
    (f : SampFn I) (Ans : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd : CostedReduction pqAtomicOps I G Cd rIn .unit .bool out)
    (wire : TransducerWireSpec G (primSpec + X) (PrimBaseSpec + X) rIn.denote Unit Bool out.denote)
    (R : OracleRAMTransducer) (w qFuel : ℕ) {numClasses : ℕ}
    (ps : Fin numClasses → (primSpec + X).Domain → Bool) (caps : Fin numClasses → ℕ)
    (hAns : ∀ g x a, Q g x → ShortAnsAt (primSpec + X) pqChalAnsBudget (B_ws.toQ g x) a →
      Ans g x (B_ws.ansBack g x a))
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim1 B_ws f Ans Rd wire R w qFuel oa x)
    (hQW : letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
      GuardedQueriesWithin (reSampI I f) Ans Q (fun _ => 0) 0 (wireRedR (reSampR f Rd) (fun _ => oa) x))
    (hEval : ∀ j : Fin numClasses,
      IsQueryBoundP ((reSampR f Rd).eval (fun _ => oa) x) (fun t => assocPred (ps j) t = true) (caps j))
    (j : Fin numClasses) :
    IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + X) pqChalAnsBudget)
        (R.evalKernel w MainSecurity.RAMMacros.none wire (fun _ => oa) x qFuel))
      (fun q => liftChalPred (W := specAnsAt (primSpec + X) pqChalAnsBudget) (ps j) q = true) (caps j) :=
  letI := (B_ws.reSamp f).domCodec; letI := (B_ws.reSamp f).pairCodec
  by
    let J := reSampI I f; let e := (B_ws.reSamp f).wireIso
    let impl₀ := restrictAnsAt (spec := primSpec + X) pqChalAnsBudget; let gI := liftStateless impl₀ ∘ₛ e.impl
    have hInv : AnswersInSInv gI (fun g x y => Q g x → Ans g x y) (fun _ => True) := by
      refine ⟨fun _ _ _ _ _ => trivial, fun g x _ _ p hp => ⟨fun hQ => ?_, trivial⟩⟩
      rw [show gI = _ from liftStateless_comp impl₀ e.impl] at hp
      have h1 : (impl₀ ∘ₛ e.impl) (.inr ⟨g, x⟩) = (e.ansBack ⟨g, x⟩ ∘ Subtype.val) <$>
          (query (spec := unifSpec + specAnsAt (primSpec + X) pqChalAnsBudget) (.inr (e.toQ ⟨g, x⟩)) : OracleComp _ _) := by
        change simulateQ impl₀ (e.ansBack ⟨g, x⟩ <$>
          (liftM ((unifSpec + (primSpec + X)).query (.inr (e.toQ ⟨g, x⟩))) : OracleComp _ _)) = _
        rw [simulateQ_map, simulateQ_spec_query]; simp [impl₀, restrictAnsAt, Functor.map_map]; rfl
      change p ∈ support ((StateT.lift ((impl₀ ∘ₛ e.impl) (.inr ⟨g, x⟩))).run ()) at hp
      simp only [h1, StateT.run_lift, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
        pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
      obtain ⟨⟨a, ha⟩, -, rfl⟩ := hp; exact hAns g x a hQ ha
    rw [simulateQ_evalKernel_transport e R w MainSecurity.RAMMacros.none wire (wireBridgeT J) (fun _ => oa) x qFuel]
    have hRun := congrArg (Prod.fst <$> ·) (run_eq_of_implA_q (I := J) Ans Q (fun _ => 0) 0
      gI (fun _ _ => True) (answersInSInvQ_of_imp hInv (fun _ => 0)) wire.cOut.defaultVal hSim hQW () trivial)
    change (simulateQ gI _).run' () = (simulateQ gI _).run' () at hRun
    rw [show gI = _ from liftStateless_comp impl₀ e.impl, simulateQ_run'_liftStateless,
      simulateQ_run'_liftStateless] at hRun
    have hBr : impl₀ ∘ₛ e.impl = restrictAssoc ∘ₛ wireBridge J := funext fun q => by
      change simulateQ impl₀ (e.impl q) = simulateQ restrictAssoc (wireBridge J q)
      dsimp only [impl₀]
      rw [restrictAnsAt_eq_restrictAssoc_comp, QueryImpl.simulateQ_compose, B_ws.reSamp_bridgeCompat f hCompat q]
    rw [hRun, hBr, QueryImpl.simulateQ_compose, simulateQ_wireRedR]
    exact isQueryBoundP_simulateQ_restrictAssoc (ps j) _ (hEval j)

end RestrictAssocTransport

/-! ## §2. Single-Pass Reflective `QAbs` Engine (Joint `ddh` + `sig=0` + `noUnsup`) -/

section QAbsEngine

private inductive QShp {S : Sig} : Ty S → Type where
  | top {t : Ty S} : QShp t
  | natB : QShp .nat
  | prod {a b : Ty S} : QShp a → QShp b → QShp (.prod a b)
  | list {a : Ty S} : ℕ → ℕ → ℕ → QShp (.list a)

private inductive QEnv {S : Sig} : List (Ty S) → Type where
  | nil : QEnv []
  | cons {t : Ty S} {Γ : List (Ty S)} : QShp t → QEnv Γ → QEnv (t :: Γ)

private abbrev QB := ℕ × ℕ × ℕ
private def qbAdd (a b : QB) : QB := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
private def qbLe (a b : QB) : Bool := a.1.ble b.1 && a.2.1.ble b.2.1 && a.2.2.ble b.2.2
private def qbEval (L S : ℕ) (q : QB) : ℕ := q.1 + q.2.1 * L + q.2.2 * S

section QAbsCore
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

private def QEnv.get : ∀ {Γ : List (Ty S)} {t : Ty S}, QEnv Γ → Var Γ t → QShp t
  | _, _, .cons h _, .zero => h | _, _, .cons _ r, .succ v => r.get v
private def qJoin : {t : Ty S} → QShp t → QShp t → QShp t
  | _, .natB, .natB => .natB
  | _, .prod a1 b1, .prod a2 b2 => .prod (qJoin a1 a2) (qJoin b1 b2)
  | _, .list c1 l1 s1, .list c2 l2 s2 => .list (max c1 c2) (max l1 l2) (max s1 s2)
  | _, _, _ => .top
private def qSub : {t : Ty S} → QShp t → QShp t → Bool
  | _, _, .top => true | _, .natB, .natB => true
  | _, .prod a1 b1, .prod a2 b2 => qSub a1 a2 && qSub b1 b2
  | _, .list c1 l1 s1, .list c2 l2 s2 => c1.ble c2 && l1.ble l2 && s1.ble s2
  | _, _, _ => false
private def qbMulLen {a : Ty S} (l : QShp (.list a)) : QB → Option QB
  | (0, 0, 0) => some (0, 0, 0)
  | (c0, 0, 0) => match l with | .list c aL aS => some (c * c0, aL * c0, aS * c0) | _ => none
  | _ => none
private def qEvalE : ∀ {Γ : List (Ty S)} {t : Ty S}, QEnv Γ → Expr O Γ t → QShp t
  | _, _, env, .var v => env.get v | _, _, _, .nil => .list 0 0 0
  | _, _, env, .cons _ l => match qEvalE env l with | .list c a b => .list (c + 1) a b | _ => .top
  | _, _, env, .pair a b => .prod (qEvalE env a) (qEvalE env b)
  | _, _, env, .fst a => match qEvalE env a with | .prod x _ => x | _ => .top
  | _, _, env, .snd a => match qEvalE env a with | .prod _ y => y | _ => .top
  | _, _, env, .ite _ a b => qJoin (qEvalE env a) (qEvalE env b)
  | _, _, env, .caseOpt _ n s => qJoin (qEvalE env n) (qEvalE (.cons .top env) s)
  | _, _, env, .caseSum _ l r => qJoin (qEvalE (.cons .top env) l) (qEvalE (.cons .top env) r)
  | _, _, env, .letE x b => qEvalE (.cons (qEvalE env x) env) b
  | _, _, _, _ => .top
private def qBranch {t : Ty S} : Option (QB × QShp t) → Option (QB × QShp t) → Option (QB × QShp t)
  | some (q1, s1), some (q2, s2) => some ((max q1.1 q2.1, max q1.2.1 q2.2.1, max q1.2.2 q2.2.2), qJoin s1 s2)
  | _, _ => none
private def qLoop {a b t : Ty S} (l : QShp (.list a)) : Option (QB × QShp b) → Option (QB × QShp t)
  | some (qb, _) => (qbMulLen l qb).map (·, .top) | none => none
private def qEvalC (w : I.Tag → ℕ) (okZ : I.Tag → Bool) : ∀ {Γ : List (Ty S)} {t : Ty S},
    QEnv Γ → Comp O I Γ t → Option (QB × QShp t)
  | _, _, env, .ret e => some ((0, 0, 0), qEvalE env e)
  | _, _, _, .sample _ _ => some ((0, 0, 0), .top)
  | _, _, _, .query g _ => if okZ g then some ((w g, 0, 0), .top) else none
  | _, _, env, .bind c k => match qEvalC w okZ env c with
    | some (q1, s1) => (qEvalC w okZ (.cons s1 env) k).map fun (q2, s2) => (qbAdd q1 q2, s2) | none => none
  | _, _, env, .ite _ c d => qBranch (qEvalC w okZ env c) (qEvalC w okZ env d)
  | _, _, env, .caseOpt _ n s => qBranch (qEvalC w okZ env n) (qEvalC w okZ (.cons .top env) s)
  | _, _, env, .caseSum _ l r => qBranch (qEvalC w okZ (.cons .top env) l) (qEvalC w okZ (.cons .top env) r)
  | _, _, env, .iter _ _ b => match qEvalC w okZ (.cons .top env) b with
    | some ((0, 0, 0), _) => some ((0, 0, 0), .top) | _ => none
  | _, _, env, .findM _ l p | _, _, env, .anyM _ l p | _, _, env, .mapM _ l p
  | _, _, env, .consumeFirstM _ l p _ => qLoop (qEvalE env l) (qEvalC w okZ (.cons .top env) p)
  | _, _, env, .foldM _ l _ g => qLoop (qEvalE env l) (qEvalC w okZ (.cons .top (.cons .top env)) g)
private def qCertOK (w : I.Tag → ℕ) (okZ : I.Tag → Bool) {Γ t} (env : QEnv Γ) (qMax : QB)
    (sOut : QShp t) (c : Comp O I Γ t) : Bool :=
  match qEvalC w okZ env c with | some (q, s) => qbLe q qMax && qSub s sOut | none => false
private def QShpOK (B L S' : ℕ) : ∀ {t : Ty S}, QShp t → t.denote → Prop
  | _, .top, _ => True | _, .natB, n => n ≤ B
  | _, .prod sa sb, p => QShpOK B L S' sa p.1 ∧ QShpOK B L S' sb p.2
  | _, .list c aL aS, xs => xs.length ≤ c + aL * L + aS * S'
private def QEnvOK (B L S' : ℕ) : ∀ {Γ : List (Ty S)}, QEnv Γ → Env Γ → Prop
  | [], .nil, .nil => True | _ :: _, .cons s r, .cons v ρ => QShpOK B L S' s v ∧ QEnvOK B L S' r ρ

section QAbsPriv
variable {P : ι → Prop} [DecidablePred P] {B L S' : ℕ}

private theorem qbEval_le {c1 c2 l1 l2 s1 s2 : ℕ} (h1 : c1 ≤ c2) (h2 : l1 ≤ l2) (h3 : s1 ≤ s2) :
    c1 + l1 * L + s1 * S' ≤ c2 + l2 * L + s2 * S' := by
  have := Nat.mul_le_mul_right L h2; have := Nat.mul_le_mul_right S' h3; omega
private theorem qEnvOK_get : ∀ {Γ : List (Ty S)} {t : Ty S} {env : QEnv Γ} {ρ : Env Γ} (v : Var Γ t),
    QEnvOK B L S' env ρ → QShpOK B L S' (env.get v) (ρ.get v)
  | _ :: _, _, .cons _ _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ _, .cons _ _, .succ v, h => qEnvOK_get v h.2
private theorem qJoin_ok : ∀ {t : Ty S} (s1 s2 : QShp t) (v : t.denote),
    (QShpOK B L S' s1 v → QShpOK B L S' (qJoin s1 s2) v) ∧
    (QShpOK B L S' s2 v → QShpOK B L S' (qJoin s1 s2) v)
  | _, .natB, .natB, _ => ⟨id, id⟩
  | _, .prod a1 b1, .prod a2 b2, p =>
    ⟨fun h => ⟨(qJoin_ok a1 a2 p.1).1 h.1, (qJoin_ok b1 b2 p.2).1 h.2⟩,
     fun h => ⟨(qJoin_ok a1 a2 p.1).2 h.1, (qJoin_ok b1 b2 p.2).2 h.2⟩⟩
  | _, .list c1 l1 s1, .list c2 l2 s2, _ =>
    ⟨fun h => h.trans (qbEval_le (Nat.le_max_left c1 c2) (Nat.le_max_left l1 l2) (Nat.le_max_left s1 s2)),
     fun h => h.trans (qbEval_le (Nat.le_max_right c1 c2) (Nat.le_max_right l1 l2) (Nat.le_max_right s1 s2))⟩
  | _, .top, _, _ | _, .natB, .top, _ | _, .prod _ _, .top, _ | _, .list _ _ _, .top, _ =>
    ⟨fun _ => trivial, fun _ => trivial⟩
private theorem qSub_ok : ∀ {t : Ty S} {s1 s2 : QShp t} {v : t.denote},
    qSub s1 s2 = true → QShpOK B L S' s1 v → QShpOK B L S' s2 v
  | _, _, .top, _, _, _ => trivial | _, .natB, .natB, _, _, hv => hv
  | _, .prod _ _, .prod _ _, _, hs, hv => by
    rw [qSub, Bool.and_eq_true] at hs; exact ⟨qSub_ok hs.1 hv.1, qSub_ok hs.2 hv.2⟩
  | _, .list _ _ _, .list _ _ _, _, hs, hv => by
    simp only [qSub, Bool.and_eq_true, Nat.ble_eq] at hs; exact hv.trans (qbEval_le hs.1.1 hs.1.2 hs.2)
  | _, .top, .natB, _, hs, _ | _, .top, .prod _ _, _, hs, _ | _, .top, .list _ _ _, _, hs, _ => Bool.noConfusion hs
private theorem qEvalE_sound {Γ t} (e : Expr O Γ t) {env : QEnv Γ} {ρ : Env Γ}
    (h : QEnvOK B L S' env ρ) : QShpOK B L S' (qEvalE env e) (e.eval ρ) := by
  induction e with
  | var v => exact qEnvOK_get v h
  | nil => exact Nat.zero_le _
  | cons _ _ _ ihl =>
    dsimp only [qEvalE, ReductionDsl.Expr.eval]; have hl := ihl h
    cases hE : qEvalE env _ with
    | list _ _ _ => rw [hE] at hl; simp only [QShpOK, List.length_cons] at hl ⊢; omega
    | _ => trivial
  | pair _ _ iha ihb => exact ⟨iha h, ihb h⟩
  | fst _ iha | snd _ iha =>
    dsimp only [qEvalE, ReductionDsl.Expr.eval]; have ha := iha h
    cases hE : qEvalE env _ with
    | prod _ _ => rw [hE] at ha; (first | exact ha.1 | exact ha.2)
    | _ => trivial
  | ite _ _ _ _ iha ihb =>
    dsimp only [qEvalE, ReductionDsl.Expr.eval]
    split_ifs <;> [exact (qJoin_ok _ _ _).1 (iha h); exact (qJoin_ok _ _ _).2 (ihb h)]
  | caseOpt e _ _ _ ih1 ih2 | caseSum e _ _ _ ih1 ih2 =>
    dsimp only [qEvalE, ReductionDsl.Expr.eval]
    cases e.eval ρ <;> [exact (qJoin_ok _ _ _).1 (ih1 (by first | exact h | exact ⟨trivial, h⟩));
      exact (qJoin_ok _ _ _).2 (ih2 ⟨trivial, h⟩)]
  | letE _ _ ihx ihb => exact ihb ⟨ihx h, h⟩
  | _ => trivial
private theorem qbMulLen_bound {a : Ty S} {K : ℕ} {lS : QShp (.list a)} {xs : List a.denote}
    {qb q : QB} (hL : QShpOK B L S' lS xs) (hMul : qbMulLen lS qb = some q) :
    (xs.take K).length * qbEval L S' qb ≤ qbEval L S' q := by
  rcases qb with ⟨c0, bL, bS⟩; match c0, bL, bS with
  | 0, 0, 0 => cases hMul; simp [qbEval]
  | c0 + 1, 0, 0 =>
    cases lS with
    | list c aL aS =>
      cases hMul; have hM := Nat.mul_le_mul_right (c0 + 1) ((List.length_take_le' K xs).trans hL)
      simp only [qbEval, Nat.zero_mul, Nat.add_zero] at hM ⊢; exact hM.trans (by ring_nf; exact le_rfl)
    | top => cases hMul
  | _, _ + 1, _ | _, 0, _ + 1 => simp only [qbMulLen] at hMul; cases hMul
private theorem qBranch_sound {t : Ty S} {o1 o2 : Option (QB × QShp t)} {qb : QB} {sOut : QShp t}
    {m : OracleComp T t.denote} (hE : qBranch o1 o2 = some (qb, sOut))
    (h : ∀ q1 s1 q2 s2, o1 = some (q1, s1) → o2 = some (q2, s2) →
      (m.IsQueryBoundP P (qbEval L S' q1) ∧ ∀ r ∈ support m, QShpOK B L S' s1 r) ∨
      (m.IsQueryBoundP P (qbEval L S' q2) ∧ ∀ r ∈ support m, QShpOK B L S' s2 r)) :
    m.IsQueryBoundP P (qbEval L S' qb) ∧ ∀ r ∈ support m, QShpOK B L S' sOut r := by
  cases o1 with
  | none => cases hE
  | some p1 =>
    cases o2 with
    | none => cases hE
    | some p2 =>
      obtain ⟨q1, s1⟩ := p1; obtain ⟨q2, s2⟩ := p2
      cases hE; rcases h q1 s1 q2 s2 rfl rfl with ⟨hq, hs⟩ | ⟨hq, hs⟩
      · exact ⟨hq.mono (qbEval_le (Nat.le_max_left _ _) (Nat.le_max_left _ _) (Nat.le_max_left _ _)),
          fun r hr => (qJoin_ok s1 s2 r).1 (hs r hr)⟩
      · exact ⟨hq.mono (qbEval_le (Nat.le_max_right _ _) (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
          fun r hr => (qJoin_ok s1 s2 r).2 (hs r hr)⟩
private theorem qLoop_sound {K : ℕ} {Γ a b t} {env : QEnv Γ} {ρ : Env Γ} {l : Expr O Γ (.list a)}
    {ob : Option (QB × QShp b)} {qb : QB} {sOut : QShp t} {m : OracleComp T t.denote}
    (hρ : QEnvOK B L S' env ρ) (hE : qLoop (qEvalE env l) ob = some (qb, sOut))
    (hm : ∀ q0 s0, ob = some (q0, s0) → m.IsQueryBoundP P (((l.eval ρ).take K).length * qbEval L S' q0)) :
    m.IsQueryBoundP P (qbEval L S' qb) ∧ ∀ r ∈ support m, QShpOK B L S' sOut r := by
  rcases ob with _ | ⟨q0, s0⟩; · cases hE
  dsimp only [qLoop] at hE; rw [Option.map_eq_some_iff] at hE; obtain ⟨q, hM, hEq⟩ := hE; cases hEq
  exact ⟨(hm q0 s0 rfl).mono (qbMulLen_bound (qEvalE_sound l hρ) hM), fun _ _ => trivial⟩
private theorem qEvalE_eraseLoopsE {Γ t} (e : Expr O Γ t) :
    ∀ env, qEvalE env (eraseLoopsE e) = qEvalE env e := by
  induction e <;> intro env <;> simp only [eraseLoopsE, qEvalE, *]
private theorem qb_map {α β : Type} {M : ℕ} {oa : OracleComp T α} (f : α → β)
    (hq : oa.IsQueryBoundP P M) : (f <$> oa).IsQueryBoundP P M := by
  rw [map_eq_bind_pure_comp]; exact (isQueryBoundP_bind hq fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)
end QAbsPriv

private theorem qEvalC_queriesIn (w : I.Tag → ℕ) (okZ : I.Tag → Bool) {Γ t} (c : Comp O I Γ t)
    {env : QEnv Γ} {p} (h : qEvalC w okZ env c = some p) : QueriesIn (fun g => okZ g = true) c := by
  induction c with
  | ret _ | sample _ _ => trivial
  | query _ _ => dsimp only [qEvalC] at h; split at h <;> first | assumption | cases h
  | bind c _ i1 i2 =>
    dsimp only [qEvalC] at h; cases h1 : qEvalC w okZ env c with
    | none => simp [h1] at h
    | some _ => rw [h1, Option.map_eq_some_iff] at h; obtain ⟨_, h2, _⟩ := h; exact ⟨i1 h1, i2 h2⟩
  | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    dsimp only [qEvalC, qBranch] at h; split at h <;> first | exact ⟨i1 ‹_›, i2 ‹_›⟩ | cases h
  | iter _ _ b ih =>
    dsimp only [qEvalC] at h; cases hb : qEvalC w okZ (.cons .top env) b with
    | none => simp [hb] at h | some _ => exact ih hb
  | _ => rename_i ih; dsimp only [qEvalC, qLoop] at h; split at h <;> first | exact ih ‹_› | cases h

private theorem queries_zero_of_in {Q : I.Tag → Prop} {w0 : I.Tag → ℕ} (hQ : ∀ g, Q g → w0 g = 0)
    {Γ t} (c : Comp O I Γ t) (h : QueriesIn Q c) : c.queries w0 (fun _ => 0) = 0 := by
  induction c with
  | ret _ | sample _ _ => rfl | query g _ => exact hQ g h
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 => simp [ReductionDsl.Comp.queries, i1 h.1, i2 h.2]
  | _ => rename_i ih; simp [ReductionDsl.Comp.queries, ih h]

private theorem qEvalC_sound {P : ι → Prop} [DecidablePred P] (w : I.Tag → ℕ) (okZ : I.Tag → Bool)
    (hW : ∀ g x, P (I.enc g x) → 1 ≤ w g) (hU : ∀ u, (I.fwdU u).IsQueryBoundP P 0) {B L S' : ℕ}
    {Γ t} (c : Comp O I Γ t) {env : QEnv Γ} {qb : QB} {sOut : QShp t} {ρ : Env Γ}
    (hE : qEvalC w okZ env c = some (qb, sOut)) (hρ : QEnvOK B L S' env ρ) :
    (c.eval ρ).IsQueryBoundP P (qbEval L S' qb) ∧ ∀ r ∈ support (c.eval ρ), QShpOK B L S' sOut r := by
  induction c generalizing qb with
  | ret e =>
    cases hE; exact ⟨isQueryBoundP_pure _ _ _, fun _ hr => by
      simp only [ReductionDsl.Comp.eval, support_pure, Set.mem_singleton_iff] at hr; exact hr ▸ qEvalE_sound e hρ⟩
  | sample s e =>
    cases hE; exact ⟨(ReductionDsl.Comp.queryBound_eval P w (fun _ => 0) hW hU (.sample s e) ρ).mono (Nat.zero_le _), fun _ _ => trivial⟩
  | query g e =>
    dsimp only [qEvalC] at hE; split at hE
    · cases hE; exact ⟨(ReductionDsl.Comp.queryBound_eval P w (fun _ => 0) hW hU (.query g e) ρ).mono (by
        dsimp only [ReductionDsl.Comp.queries, qbEval]; omega), fun _ _ => trivial⟩
    · cases hE
  | bind c _ i1 i2 =>
    dsimp only [qEvalC] at hE; cases h1 : qEvalC w okZ env c with
    | none => simp [h1] at hE
    | some _ =>
      rw [h1, Option.map_eq_some_iff] at hE; obtain ⟨⟨_, _⟩, h2, hEq⟩ := hE; cases hEq
      obtain ⟨hq1, hs1⟩ := i1 h1 hρ; have hk := fun x hx => i2 (ρ := .cons x ρ) h2 ⟨hs1 x hx, hρ⟩
      refine ⟨(isQueryBoundP_bind hq1 fun x hx => (hk x hx).1).mono
        (by simp only [qbEval, qbAdd, Nat.add_mul]; omega), fun r hr => ?_⟩
      dsimp only [ReductionDsl.Comp.eval] at hr; rw [mem_support_bind_iff] at hr
      obtain ⟨x, hx, hr⟩ := hr; exact (hk x hx).2 r hr
  | ite _ _ _ i1 i2 =>
    exact qBranch_sound hE fun _ _ _ _ h1 h2 => by
      dsimp only [ReductionDsl.Comp.eval]; split_ifs <;> [exact Or.inl (i1 h1 hρ); exact Or.inr (i2 h2 hρ)]
  | caseOpt e _ _ i1 i2 | caseSum e _ _ i1 i2 =>
    exact qBranch_sound hE fun _ _ _ _ h1 h2 => by
      dsimp only [ReductionDsl.Comp.eval]
      cases e.eval ρ <;> [exact Or.inl (i1 h1 (by first | exact hρ | exact ⟨trivial, hρ⟩));
        exact Or.inr (i2 h2 ⟨trivial, hρ⟩)]
  | iter n e b ih =>
    dsimp only [qEvalC] at hE; cases hb : qEvalC w okZ (.cons .top env) b with
    | none => simp [hb] at hE
    | some p =>
      rw [hb] at hE; rcases p with ⟨⟨c0, bL, bS⟩, _⟩
      cases c0 <;> cases bL <;> cases bS <;> (simp only at hE; cases hE)
      exact ⟨(iterM_queryBound _ _ (fun a => (ih (ρ := .cons a ρ) hb ⟨trivial, hρ⟩).1) n
        (e.eval ρ)).mono (by simp [qbEval]), fun _ _ => trivial⟩
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    exact qLoop_sound hρ hE fun _ _ hp => by
      have h := fun a => (ih (ρ := .cons a ρ) hp ⟨trivial, hρ⟩).1
      first | exact findML_queryBound _ h _ | exact anyML_queryBound _ h _
            | exact mapML_queryBound _ h _ | exact consumeFirstML_queryBound _ _ h _
  | foldM _ _ _ _ ih =>
    exact qLoop_sound hρ hE fun _ _ hg =>
      foldML_queryBound _ (fun a b => (ih (ρ := .cons a (.cons b ρ)) hg ⟨trivial, trivial, hρ⟩).1) _ _

private theorem qEvalC_eraseLoopsC (w : I.Tag → ℕ) (okZ : I.Tag → Bool) {Γ t} (c : Comp O I Γ t) :
    ∀ env, qEvalC w okZ env (eraseLoopsC c) = qEvalC w okZ env c := by
  induction c <;> intro env <;> simp only [eraseLoopsC, qEvalC, qBranch, qLoop, qEvalE_eraseLoopsE, *]

private theorem qCertOK_sound {P : ι → Prop} [DecidablePred P] (w : I.Tag → ℕ) (okZ : I.Tag → Bool)
    (hW : ∀ g x, P (I.enc g x) → 1 ≤ w g) (hU : ∀ u, (I.fwdU u).IsQueryBoundP P 0) {B L S' : ℕ}
    {Γ t} {env : QEnv Γ} {qMax : QB} {sOut : QShp t} {c c0 : Comp O I Γ t} {ρ : Env Γ}
    (hEr : eraseLoopsC c = eraseLoopsC c0) (hCert : qCertOK w okZ env qMax sOut c0 = true)
    (hρ : QEnvOK B L S' env ρ) :
    (c.eval ρ).IsQueryBoundP P (qbEval L S' qMax) ∧
      (∀ r ∈ support (c.eval ρ), QShpOK B L S' sOut r) ∧ QueriesIn (fun g => okZ g = true) c := by
  rw [qCertOK, ← qEvalC_eraseLoopsC, ← hEr, qEvalC_eraseLoopsC] at hCert
  cases hEv : qEvalC w okZ env c with
  | none => simp [hEv] at hCert
  | some p =>
    rw [hEv, Bool.and_eq_true, qbLe, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.ble_eq] at hCert
    obtain ⟨hq, hs⟩ := qEvalC_sound w okZ hW hU c hEv hρ
    exact ⟨hq.mono (qbEval_le hCert.1.1.1 hCert.1.1.2 hCert.1.2),
      fun r hr => qSub_ok hCert.2 (hs r hr), qEvalC_queriesIn w okZ c hEv⟩
end QAbsCore

private def isRoQ {S : Setup} : KeyIndQuery S → Bool | .roQuery _ => true | _ => false
private def isSessQ {S : Setup} : KeyIndQuery S → Bool
  | .initiateOPK _ _ _ | .initiateNoOPK _ _ _ | .acceptOPK _ _ _ _ | .acceptNoOPK _ _ _ _ => true
  | _ => false

private abbrev isSigP (q : (PrimBaseSpec + sigAndDdhSpec).Domain) : Prop := isSigChalQuery q = true
private abbrev isDdh (q : (PrimBaseSpec + sigAndDdhSpec).Domain) : Prop := isDdhChalQuery q = true
private abbrev wSig := chalIfaceSigQueryWeight
private abbrev wDdh := chalIfaceDdhQueryWeight
private abbrev wZ : pqSigAndDdhIface.smp.Samp → ℕ := samplerZeroQueryWeight
private abbrev lcSigW := _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight
private abbrev lcDdhW := _root_.SignalPqxdh.LegacyCosted.chalIfaceDdhQueryWeight
private abbrev lcZeroWS := _root_.SignalPqxdh.LegacyCosted.samplerZeroQueryWeight
private abbrev lcSigW1 := SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wSig1Key
private abbrev lcDdhW1 := SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wDdh1Key
private abbrev lcZeroWS1 := SignalPqxdh.Security.ReductionDsl.KeyInd1KeyGapDh.wsZero1Key

private noncomputable def okLegSD (g : LegSig.Tag) : Bool := Unsp g == 0 && lcSigW g == 0
private noncomputable def okLegU (g : LegSig.Tag) : Bool := Unsp g == 0
private noncomputable def okAtSig0 (g : pqSigAndDdhIface.Tag) : Bool := wSig g == 0

private theorem okLegSD_unsup (g : LegSig.Tag) (h : okLegSD g = true) : Unsp g = 0 :=
  beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).1
private theorem okLegSD_sig (g : LegSig.Tag) (h : okLegSD g = true) : lcSigW g = 0 :=
  beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2
private theorem okLegU_unsup (g : LegSig.Tag) (h : okLegU g = true) : Unsp g = 0 := beq_iff_eq.mp h
private theorem okAtSig0_sig (g : pqSigAndDdhIface.Tag) (h : okAtSig0 g = true) : wSig g = 0 := beq_iff_eq.mp h

section HoistedChalBounds
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] _root_.SignalPqxdh.LegacyCosted.sigAndDdhOracle
  _root_.SignalPqxdh.LegacyCosted.gapDhDdhOracle _root_.SignalPqxdh.LegacyCosted.pqChalIface
  _root_.SignalPqxdh.LegacyCosted.pqPrimIface _root_.SignalPqxdh.LegacyCosted.pqGapDhIface
  _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface _root_.SignalPqxdh.LegacyCosted.pqSamplers

private theorem legacySig1_eq : lcSigW1 = lcSigW := funext fun g => by rcases g with _ | (_ | ⟨⟩) <;> rfl
private theorem legacyZeroWS1_eq : lcZeroWS1 = lcZeroWS := funext fun s => by cases s <;> rfl

private theorem fwdU_qb0 {P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop} [DecidablePred P]
    (h0 : ∀ n, ¬ P (.inl (.inl n))) (n : ℕ) : (pqSigAndDdhIface.fwdU n).IsQueryBoundP P 0 := by
  change IsQueryBoundP (liftM ((PrimBaseSpec + sigAndDdhSpec).query (.inl (.inl n))) : CompSD _) _ 0
  rw [isQueryBoundP_query_iff]; exact fun h => (h0 n h).elim

private theorem sigW_hw : ∀ g x, isSigP (pqSigAndDdhIface.enc g x) → 1 ≤ wSig g := by
  rintro (_ | (_ | ⟨⟩)) _ hx <;> simp [isSigP, isSigChalQuery, wSig, chalIfaceSigQueryWeight] at hx ⊢
private theorem ddhW_hw : ∀ g x, isDdh (pqSigAndDdhIface.enc g x) → 1 ≤ wDdh g := by
  rintro (_ | (_ | ⟨⟩)) _ hx <;> simp [isDdh, isDdhChalQuery, wDdh, chalIfaceDdhQueryWeight] at hx ⊢
private theorem lcSigW_hw : ∀ g x, isSigP (LegSig.enc g x) → 1 ≤ lcSigW g := by
  rintro (pt | (_ | ⟨⟩)) _ hx <;>
    first | exact le_rfl | (cases pt <;> cases hx) | cases hx
private theorem lcDdhW_hw : ∀ g x, isDdh (LegSig.enc g x) → 1 ≤ lcDdhW g := by
  rintro (pt | (_ | ⟨⟩)) _ hx <;>
    first | exact le_rfl | (cases pt <;> cases hx) | cases hx
private theorem sigFwd0 : ∀ n, (pqSigAndDdhIface.fwdU n).IsQueryBoundP isSigP 0 :=
  fwdU_qb0 fun _ h => Bool.noConfusion h
private theorem ddhFwd0 : ∀ n, (pqSigAndDdhIface.fwdU n).IsQueryBoundP isDdh 0 :=
  fwdU_qb0 fun _ h => Bool.noConfusion h

private theorem letV_eval_eq {ι : Type} {T : OracleSpec ι}
    {I : Iface _root_.SignalPqxdh.LegacyCosted.pqSig T} {Γ : List PT} {α β : PT}
    (e : Expr pqxdhOps Γ α) (k : Var (α :: Γ) α → Comp pqxdhOps I (α :: Γ) β)
    (ρ : Env Γ) (val : α.denote) (h : e.eval ρ = val) :
    (letV e k).eval ρ = (k .zero).eval (.cons val ρ) := by subst h; simp [letV, ReductionDsl.Comp.eval]

private theorem initC_unpack {inTy stTy : PT} (c : Comp pqxdhOps LegSig [inTy] (.prod .unit stTy))
    (hU : c.queries Unsp (fun _ => 0) = 0) (x : (embedTy inTy).denote) {p : Unit × (StK stTy).denote}
    (hp : p ∈ support (((mapComp tlSigDdhKeyInd c).bind
        (.ret (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero)) emptyFgShadowE)))).eval (.cons x .nil))) :
    ∃ r ∈ support (c.eval (.cons (projVal inTy x) .nil)), p.2.1 = embedVal stTy r.2 ∧ p.2.2.1 = [] := by
  have hE : (ReductionDsl.Env.cons x .nil : Env [embedTy inTy]) = embedEnv (.cons (projVal inTy x) .nil) := by
    simp [embedEnv, embedVal_projVal]
  simp only [ReductionDsl.Comp.eval, hE, mapComp_eval tlSigDdhKeyInd c hU, mem_support_bind_iff,
    support_map, Set.mem_image, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hp; exact ⟨r, hr, rfl, rfl⟩

private theorem activeSigBudget_le (S : Setup) (b : QueryBudget) :
    2 * activeSigBudget S b ≤ 2 * min S.N_spk_tot S.N_recv := by
  unfold activeSigBudget; exact Nat.mul_le_mul_left 2 (Nat.min_le_right _ _)

private theorem sig1KeyKindInitC_init (S : Setup) (b : QueryBudget) (pk : Bytes)
    {p : Unit × sig1KeyActiveKindStTy.denote}
    (hp : p ∈ support ((sig1KeyKindInitC S b).eval (.cons pk .nil))) :
    2 * p.2.1.2.2.2.2.1 ≤ 2 * min S.N_spk_tot S.N_recv ∧ p.2.1.2.1.2.1.length = 0 ∧ p.2.2.1.length = 0 := by
  obtain ⟨r, hr0, h1, h2⟩ := initC_unpack (sig1KeyKindBaseInit S b) (sig1KeyKindBaseInit_unsupported S b) pk hp
  simp only [sig1KeyKindBaseInit, bindV, ReductionDsl.Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr0
  obtain ⟨_, _, _, _, rfl⟩ := hr0; rw [h1, h2]; exact ⟨activeSigBudget_le S b, rfl, rfl⟩

private theorem gdh1KeyKindInitC_init (S : Setup) (b : QueryBudget) (U V : Bytes)
    {p : Unit × gdh1KeyActiveKindStateTy.denote}
    (hp : p ∈ support ((gdh1KeyKindInitC S b).eval (.cons (U, V) .nil))) :
    2 * p.2.1.1.2 ≤ 2 * min S.N_spk_tot S.N_recv ∧ p.2.1.1.1.2.2.1.length = 0 ∧ p.2.2.1.length = 0 := by
  obtain ⟨r, hr0, h1, h2⟩ := initC_unpack (gdh1KeyKindBaseInit S b) (gdh1KeyKindBaseInit_unsupported S b) (U, V) hp
  simp only [gdh1KeyKindBaseInit, letV, bindV, ReductionDsl.Comp.eval, pure_bind, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff] at hr0
  obtain ⟨_, _, _, _, rfl⟩ := hr0; rw [h1, h2]; exact ⟨activeSigBudget_le S b, rfl, rfl⟩

private theorem of_mem_map {α β : Type} {f : α → β} {m : CompSD α} {p : β}
    (hp : p ∈ support (f <$> m)) : ∃ r ∈ support m, f r = p := by
  rw [support_map, Set.mem_image] at hp; exact hp

private theorem lcSig_qb {Γ t} (c : Comp pqxdhOps LegSig Γ t) (ρ : Env Γ) {N : ℕ}
    (h : c.queries lcSigW lcZeroWS ≤ N) : (c.eval ρ).IsQueryBoundP isSigP N :=
  (ReductionDsl.Comp.queryBound_eval (I := LegSig) isSigP lcSigW lcZeroWS lcSigW_hw sigFwd0 c ρ).mono h

private abbrev smShp (cL : ℕ) : QShp simTy := .prod .top (.prod (.list cL 1 0) .top)
private abbrev fgScShp (cS : ℕ) : QShp fgSessCtrTy := .prod (.list cS 0 1) .top
private abbrev simShAtShp (cL cS : ℕ) : QShp simShadowAtomicTy :=
  .prod (.prod .top (.prod (.list cL 1 0) .top)) (.prod (.list cS 0 1) .top)

private structure ArmCfg (stTy : PT) where
  budA : (embedTy stTy).denote → ℕ
  budL : stTy.denote → ℕ
  hBud : ∀ r, budA (embedVal stTy r) = budL r
  lenLA : (embedTy stTy).denote → ℕ
  lenLL : stTy.denote → ℕ
  hLE : ∀ r, lenLA (embedVal stTy r) = lenLL r
  shp : ℕ → QShp stTy
  ddhShp : QShp stTy
  hIn : ∀ stL S', QShpOK (budL stL) (lenLL stL) S' (shp 0) stL
  hOut : ∀ c stL S' stL', QShpOK (budL stL) (lenLL stL) S' (shp c) stL' →
    budL stL' ≤ budL stL ∧ lenLL stL' ≤ lenLL stL + c
  hDdhOut : ∀ stL S' stL', QShpOK (budL stL) (lenLL stL) S' ddhShp stL' → lenLL stL' ≤ lenLL stL

private def sigArmCfg : ArmCfg sig1KeyActiveStTy :=
  ⟨fun s => s.2.2.2.2.1, fun s => s.2.2.2.2.1, fun ⟨_, _, _, _, _, _⟩ => rfl,
   fun s => s.2.1.2.1.length, fun s => s.2.1.2.1.length, fun _ => by simp [embedVal],
   fun c => .prod .top (.prod (smShp c) (.prod .top (.prod .top (.prod .natB .top)))),
   .prod .top (.prod (smShp 0) .top),
   fun _ _ => ⟨trivial, ⟨trivial, by simp [QShpOK], trivial⟩, trivial, trivial, le_rfl, trivial⟩,
   fun _ _ _ _ h => ⟨h.2.2.2.2.1, by have := h.2.1.2.1; simp only [QShpOK] at this; omega⟩,
   fun _ _ _ h => by have := h.2.1.2.1; simp only [QShpOK] at this; omega⟩

private def gdhArmCfg : ArmCfg gdh1KeyActiveStateTy :=
  ⟨fun s => s.1.2, fun s => s.1.2, fun ⟨⟨_, _⟩, _⟩ => rfl,
   fun s => s.1.1.2.2.1.length, fun s => s.1.1.2.2.1.length, fun _ => by simp [embedVal],
   fun c => .prod (.prod (.prod .top (smShp c)) .natB) .top,
   .prod (.prod (.prod .top (smShp 0)) .top) .top,
   fun _ _ => ⟨⟨⟨trivial, ⟨trivial, by simp [QShpOK], trivial⟩⟩, le_rfl⟩, trivial⟩,
   fun _ _ _ _ h => ⟨h.1.2, by have := h.1.1.2.2.1; simp only [QShpOK] at this; omega⟩,
   fun _ _ _ h => by have := h.1.1.2.2.1; simp only [QShpOK] at this; omega⟩

private noncomputable def nfSD {stTy q : PT} (cfg : ArmCfg stTy) (c : NfLeg stTy q) : Bool :=
  qCertOK lcDdhW okLegSD (.cons (cfg.shp 0) (.cons .top .nil)) (0, 0, 0) (.prod .top (cfg.shp 0)) c

private noncomputable def nfSpk {stTy q : PT} (cfg : ArmCfg stTy) (c : NfLeg stTy q) : Bool :=
  qCertOK lcDdhW okLegU (.cons (cfg.shp 0) (.cons .top .nil)) (0, 0, 0) (.prod .top cfg.ddhShp) c

private noncomputable def seSD {stTy q : PT} (cfg : ArmCfg stTy) (c : SeLeg stTy q) : Bool :=
  qCertOK lcDdhW okLegSD (.cons (.prod (cfg.shp 0) (fgScShp 0)) (.cons .top .nil)) (0, 4, 0)
    (.prod .top (.prod (cfg.shp 1) (fgScShp 1))) c

private theorem qc_sig :
    let sw {q} := @sigWrapGdh2NoFgLeg q
    (nfSD sigArmCfg (sigKindInitPrinLeg 0) = true ∧
      nfSD sigArmCfg (sw fun p s b u => wrapBase2 p s (corruptB 0 b u)) = true ∧
      nfSpk sigArmCfg (sigKindGenSpkLegH 0) = true ∧
      nfSD sigArmCfg (sw fun p s b x => wrapSim2 p (genOpkGdh2B 0 p s b x)) = true ∧
      nfSD sigArmCfg (sw fun p s b sid => wrapBase2 p s (testB 0 b sid)) = true ∧
      nfSD sigArmCfg (sw fun p s b sid => wrapBase2 p s (revealB 0 b sid)) = true ∧
      nfSD sigArmCfg (sw fun p s b sk => wrapSim2 p (registerGdhB s b sk)) = true ∧
      nfSD sigArmCfg (sw fun p s b x => wrapBase2 p s (revealSpkB 0 b x)) = true) ∧
    (seSD sigArmCfg (sigKindInitiateSessLegH kiS0 kiF0 true) = true ∧
      seSD sigArmCfg (sigKindInitiateSessLegH kiS0 kiF0 false) = true ∧
      seSD sigArmCfg (sigKindAcceptOpkSessLegH kiS0 kiF0) = true ∧
      seSD sigArmCfg (sigKindAcceptNoOpkSessLegH kiS0 kiF0) = true) := by decide +kernel

private theorem qc_gdh :
    let gw {q} := @gdhWrapDelegNoFgLeg q
    (nfSD gdhArmCfg (gdhKindInitPrinLeg 0) = true ∧
      nfSD gdhArmCfg (gw fun p s b u => wrapBase2 p s (corruptB 0 b u)) = true ∧
      nfSpk gdhArmCfg (gdhKindGenSpkLegH 0) = true ∧
      nfSD gdhArmCfg (gdhKindGenOpkLeg 0) = true ∧
      nfSD gdhArmCfg (gw fun p s b sid => wrapBase2 p s (testB 0 b sid)) = true ∧
      nfSD gdhArmCfg (gw fun p s b sid => wrapBase2 p s (revealB 0 b sid)) = true ∧
      nfSD gdhArmCfg (gw fun p s b sk => wrapSim2 p (registerGdhB s b sk)) = true ∧
      nfSD gdhArmCfg (gw fun p s b x => wrapBase2 p s (revealSpkB 0 b x)) = true) ∧
    (seSD gdhArmCfg (gdhKindInitiateSessLegH kiS0 kiF0 true) = true ∧
      seSD gdhArmCfg (gdhKindInitiateSessLegH kiS0 kiF0 false) = true ∧
      seSD gdhArmCfg (gdhKindAcceptOpkSessLegH kiS0 kiF0) = true ∧
      seSD gdhArmCfg (gdhKindAcceptNoOpkSessLegH kiS0 kiF0) = true) ∧
    qCertOK wDdh okAtSig0 (.cons (simShAtShp 0 0) (.cons .top .nil)) (0, 0, 4)
      (.prod .top (simShAtShp 1 0)) (roParsedShadowAtomicC gdhLift1Key kiF0) = true := by decide +kernel

private abbrev StepSigPot {α : Type} (pot : α → ℕ) (oa : CompSD α) (n : ℕ) : Prop :=
  ∃ k ≤ n, oa.IsQueryBoundP isSigP k ∧ ∀ a ∈ support oa, pot a ≤ n - k

private theorem stepSigPot_of0 {α} {pot : α → ℕ} {oa : CompSD α} {n : ℕ}
    (h0 : oa.IsQueryBoundP isSigP 0) (hs : ∀ a ∈ support oa, pot a ≤ n) : StepSigPot pot oa n :=
  ⟨0, Nat.zero_le n, h0, fun a ha => by simpa using hs a ha⟩

private theorem stepSigPot_pure {α} {pot : α → ℕ} {a : α} {n : ℕ} (h : pot a ≤ n) : StepSigPot pot (pure a) n :=
  stepSigPot_of0 (isQueryBoundP_pure _ a 0) fun _ hb => by
    simp only [support_pure, Set.mem_singleton_iff] at hb; exact hb ▸ h

private abbrev DdhStep {α : Type} (M : ℕ) (Q : α → Prop) (oa : CompSD α) : Prop :=
  oa.IsQueryBoundP isDdh M ∧ ∀ p ∈ support oa, Q p

private theorem ddhStep_pure {α} {Q : α → Prop} {a : α} (ha : Q a) : DdhStep 0 Q (pure a) :=
  ⟨isQueryBoundP_pure _ a 0, fun _ h => by simp only [support_pure, Set.mem_singleton_iff] at h; exact h ▸ ha⟩

private def DdhArmStep {S : Setup} {σ : Ty pqAtomicSig} (lenL lenS : σ.denote → ℕ)
    (st : σ.denote) (gq : KeyIndQuery S) (oa : CompSD ((kC S).R.denote × σ.denote)) : Prop :=
  if isRoQ gq then DdhStep (4 * lenS st) (fun p => lenL p.2 ≤ lenL st + 1 ∧ lenS p.2 ≤ lenS st) oa
  else if isSessQ gq then DdhStep (4 * lenL st) (fun p => lenL p.2 ≤ lenL st + 1 ∧ lenS p.2 ≤ lenS st + 1) oa
  else DdhStep 0 (fun p => lenL p.2 ≤ lenL st ∧ lenS p.2 ≤ lenS st) oa

private abbrev NfBothOK (S : Setup) {stTy : PT} (cfg : ArmCfg stTy) (sK : (StK stTy).denote)
    (gq : KeyIndQuery S) (oa : CompSD ((kC S).R.denote × (StK stTy).denote)) : Prop :=
  StepSigPot (fun p => 2 * cfg.budA p.2.1) oa (2 * cfg.budA sK.1) ∧
  DdhArmStep (σ := StK stTy) (fun s => cfg.lenLA s.1) (fun s => s.2.1.length) sK gq oa

private abbrev armEnv {S : Setup} {stTy : PT} {PayA : Ty pqAtomicSig}
    (p : PayA.denote) (sK : (StK stTy).denote) (gq : KeyIndQuery S) : Env [PayA, StK stTy, (kC S).Q] :=
  .cons p (.cons sK (.cons ((kC S).qenc gq) .nil))

private theorem noFg_both {S : Setup} {stTy qPayTy : PT} {PayA : Ty pqAtomicSig} (cfg : ArmCfg stTy)
    (payE : PayE S stTy PayA qPayTy) (payA : PayA.denote) (sK : (StK stTy).denote) (gq : KeyIndQuery S)
    {leg leg0 : NfLeg stTy qPayTy} (okZ : LegSig.Tag → Bool) (sOut : QShp stTy)
    (hR : isRoQ gq = false) (hS : isSessQ gq = false)
    (hEr : eraseLoopsC leg = eraseLoopsC leg0)
    (hCert : qCertOK lcDdhW okZ (.cons (cfg.shp 0) (.cons .top .nil)) (0, 0, 0) (.prod .top sOut) leg0 = true)
    (hUnsp : ∀ g, okZ g = true → Unsp g = 0)
    (hLen : ∀ stL stL', QShpOK (cfg.budL stL) (cfg.lenLL stL) 0 sOut stL' → cfg.lenLL stL' ≤ cfg.lenLL stL)
    (hSig : ∀ stL payL, QueriesIn (fun g => okZ g = true) leg →
      (∀ r ∈ support (leg.eval (.cons stL (.cons payL .nil))), QShpOK (cfg.budL stL) (cfg.lenLL stL) 0 sOut r.2) →
      StepSigPot (fun r => 2 * cfg.budL r.2) (leg.eval (.cons stL (.cons payL .nil))) (2 * cfg.budL stL)) :
    NfBothOK S cfg sK gq ((liftSigDdhNoFgArm S payE leg).eval (armEnv payA sK gq)) := by
  let stL := projVal stTy sK.1
  have hsK : sK = (embedVal stTy stL, sK.2) := by rcases sK with ⟨_, _⟩; simp [stL, embedVal_projVal]
  let payL := projVal qPayTy (payE.eval (armEnv payA (embedVal stTy stL, sK.2) gq))
  obtain ⟨hqD, hs, hIn⟩ := qCertOK_sound (I := LegSig) (P := isDdh) lcDdhW okZ lcDdhW_hw ddhFwd0
    (B := cfg.budL stL) (L := cfg.lenLL stL) (S' := 0) (ρ := .cons stL (.cons payL .nil))
    hEr hCert ⟨cfg.hIn stL 0, trivial, trivial⟩
  rw [armEnv, hsK, noFgArm_eval S payE leg (queries_zero_of_in hUnsp leg hIn) payA stL sK.2 ((kC S).qenc gq) payL
    (embedVal_projVal _ _).symm]
  obtain ⟨k, hk, hqS, hsS⟩ := hSig stL payL hIn fun r hr => (hs r hr).2
  refine ⟨⟨k, by rw [cfg.hBud]; exact hk, qb_map _ hqS, fun p hp => by
      obtain ⟨r, hr, rfl⟩ := of_mem_map hp; simp only [cfg.hBud]; exact hsS r hr⟩, ?_⟩
  simp only [DdhArmStep, hR, hS, Bool.false_eq_true, ↓reduceIte]
  exact ⟨qb_map _ (hqD.mono (by simp [qbEval])), fun p hp => by
    obtain ⟨r, hr, rfl⟩ := of_mem_map hp; rw [cfg.hLE, cfg.hLE]; exact ⟨hLen stL r.2 (hs r hr).2, le_rfl⟩⟩

private theorem noFg_sd_both {S : Setup} {stTy qPayTy : PT} {PayA : Ty pqAtomicSig} (cfg : ArmCfg stTy)
    (payE : PayE S stTy PayA qPayTy) (payA : PayA.denote) (sK : (StK stTy).denote) (gq : KeyIndQuery S)
    {leg leg0 : NfLeg stTy qPayTy} (hR : isRoQ gq = false) (hS : isSessQ gq = false)
    (hEr : eraseLoopsC leg = eraseLoopsC leg0) (hCert : nfSD cfg leg0 = true) :
    NfBothOK S cfg sK gq ((liftSigDdhNoFgArm S payE leg).eval (armEnv payA sK gq)) :=
  noFg_both cfg payE payA sK gq okLegSD (cfg.shp 0) hR hS hEr hCert okLegSD_unsup
    (fun stL stL' h => by have := (cfg.hOut 0 stL 0 stL' h).2; omega)
    fun stL _ hIn hs => stepSigPot_of0 (lcSig_qb leg _ (le_of_eq (queries_zero_of_in okLegSD_sig leg hIn)))
      fun r hr => Nat.mul_le_mul_left 2 (cfg.hOut 0 stL 0 r.2 (hs r hr)).1

private theorem sess_sd_both {S : Setup} {stTy qPayTy : PT} {PayA : Ty pqAtomicSig} (cfg : ArmCfg stTy)
    (payE : PayE S stTy PayA qPayTy) (payA : PayA.denote) (sK : (StK stTy).denote) (gq : KeyIndQuery S)
    {leg leg0 : SeLeg stTy qPayTy} (hR : isRoQ gq = false) (hS : isSessQ gq = true)
    (hEr : eraseLoopsC leg = eraseLoopsC leg0) (hCert : seSD cfg leg0 = true) :
    NfBothOK S cfg sK gq ((liftSigDdhSessArm S payE leg).eval (armEnv payA sK gq)) := by
  let stL := projVal stTy sK.1; let fgSc := projVal fgSessCtrTy (sK.2.1, sK.2.2.1)
  have hsK : sK = (embedVal stTy stL, sK.2) := by rcases sK with ⟨_, _⟩; simp [stL, embedVal_projVal]
  let payL := projVal qPayTy (payE.eval (armEnv payA (embedVal stTy stL, sK.2) gq))
  obtain ⟨hqD, hs, hIn⟩ := qCertOK_sound (I := LegSig) (P := isDdh) lcDdhW okLegSD lcDdhW_hw ddhFwd0
    (B := cfg.budL stL) (L := cfg.lenLL stL) (S' := fgSc.1.length)
    (env := .cons (.prod (cfg.shp 0) (fgScShp 0)) (.cons .top .nil))
    (ρ := .cons (stL, fgSc) (.cons payL .nil)) hEr hCert
    ⟨⟨cfg.hIn stL _, ⟨by simp [QShpOK, fgSc], trivial⟩⟩, trivial, trivial⟩
  rw [armEnv, hsK, sessArm_eval S payE leg (queries_zero_of_in okLegSD_unsup leg hIn) payA stL fgSc sK.2
    (embedVal_projVal fgSessCtrTy (sK.2.1, sK.2.2.1)).symm ((kC S).qenc gq) payL (embedVal_projVal _ _).symm]
  have hPost : ∀ p ∈ support ((fun r => (embedVal keyIndRespTy r.1, (embedVal stTy r.2.1,
      ((embedVal fgSessCtrTy r.2.2).1, ((embedVal fgSessCtrTy r.2.2).2, sK.2.2.2))))) <$>
      leg.eval (.cons (stL, fgSc) (.cons payL .nil))),
      2 * cfg.budA p.2.1 ≤ 2 * cfg.budL stL ∧ cfg.lenLA p.2.1 ≤ cfg.lenLL stL + 1 ∧ p.2.2.1.length ≤ sK.2.1.length + 1 :=
    fun p hp => by
      obtain ⟨r, hr, rfl⟩ := of_mem_map hp
      have ho := cfg.hOut 1 stL fgSc.1.length r.2.1 (hs r hr).2.1
      have hf := (hs r hr).2.2.1; simp only [QShpOK] at hf; rw [cfg.hBud, cfg.hLE]
      refine ⟨Nat.mul_le_mul_left 2 ho.1, ho.2, ?_⟩
      dsimp only [embedVal]; rw [List.length_map]
      exact (by omega : r.2.2.1.length ≤ fgSc.1.length + 1).trans (by dsimp only [fgSc, projVal]; rw [List.length_map])
  refine ⟨stepSigPot_of0 (qb_map _ (lcSig_qb leg _ (le_of_eq (queries_zero_of_in okLegSD_sig leg hIn))))
      fun p hp => by rw [cfg.hBud]; exact (hPost p hp).1, ?_⟩
  simp only [DdhArmStep, hR, hS, Bool.false_eq_true, ↓reduceIte]
  exact ⟨qb_map _ (hqD.mono (by rw [cfg.hLE]; simp only [qbEval]; omega)),
    fun p hp => ⟨by rw [cfg.hLE]; exact (hPost p hp).2.1, (hPost p hp).2.2⟩⟩

private theorem stepSigPot_sub2 {α} {pot : α → ℕ} {oa : CompSD α} {b : ℕ}
    (hNe : b ≠ 0) (hq : oa.IsQueryBoundP isSigP 2)
    (hs : ∀ a ∈ support oa, pot a ≤ 2 * (b - 1)) : StepSigPot pot oa (2 * b) :=
  ⟨2, Nat.mul_le_mul_left 2 (Nat.one_le_iff_ne_zero.mpr hNe), hq,
    fun a ha => (hs a ha).trans (by rw [Nat.mul_sub_left_distrib])⟩

private theorem sigKindGenSpkLegH_sigPot (K_on : ℕ) (stL : sig1KeyActiveStTy.denote)
    (payL : (ReductionDsl.Ty.prod .nat .nat : PT).denote) :
    StepSigPot (fun r => 2 * sigArmCfg.budL r.2)
      ((sigKindGenSpkLegH K_on).eval (.cons stL (.cons payL .nil))) (2 * sigArmCfg.budL stL) := by
  unfold sigKindGenSpkLegH; dsimp only [ReductionDsl.Comp.eval]; split_ifs <;> try exact stepSigPot_pure le_rfl
  · rw [letV_eval_eq _ _ _ stL.2 rfl]; dsimp only [bindV, ReductionDsl.Comp.eval]
    unfold sig1KeyTargetGenSpkBH; dsimp only [ReductionDsl.Comp.eval]; split_ifs <;> try exact stepSigPot_pure le_rfl
    unfold caseOptV; dsimp only [ReductionDsl.Comp.eval]; split <;> try exact stepSigPot_pure le_rfl
    split_ifs with hBud0 <;> try exact stepSigPot_pure le_rfl
    refine stepSigPot_sub2
      (by simp only [ReductionDsl.Expr.eval, natEq, s1Budget, v, SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.step_wk', SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.refl_wk', ReductionDsl.Env.get] at hBud0
          exact of_decide_eq_false (Bool.eq_false_iff.mpr hBud0))
      ((isQueryBoundP_bind (m := 0) (lcSig_qb (N := 2) _ _ (by simp [bindV_queries, s1Prim_sigQueries,
        qSigDdhSign, ReductionDsl.Comp.queries, lcSigW, _root_.SignalPqxdh.LegacyCosted.chalIfaceSigQueryWeight]))
        fun _ _ => isQueryBoundP_pure _ _ 0).mono (by omega)) fun _ hout => ?_
    simp only [bindV, ReductionDsl.Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    obtain ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩, rfl⟩ := hout; exact le_rfl
  · refine stepSigPot_of0 (lcSig_qb _ _ (le_of_eq (by
      simp [letV_queries, bindV_queries, liftGdhToSigDdh_sigQueries, ReductionDsl.Comp.queries]))) fun _ hout => ?_
    simp only [letV, bindV, ReductionDsl.Comp.eval, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    obtain ⟨_, _, rfl⟩ := hout; exact le_rfl

private theorem gdhKindGenSpkLegH_sigPot (K_on : ℕ) (stL : gdh1KeyActiveStateTy.denote)
    (payL : (ReductionDsl.Ty.prod .nat .nat : PT).denote) :
    StepSigPot (fun r => 2 * gdhArmCfg.budL r.2)
      ((gdhKindGenSpkLegH K_on).eval (.cons stL (.cons payL .nil))) (2 * gdhArmCfg.budL stL) := by
  unfold gdhKindGenSpkLegH genSpk1KeyActiveGdhBH
  rw [letV_eval_eq _ _ _ stL.1 rfl, letV_eval_eq _ _ _ stL.1.1.1 rfl,
    letV_eval_eq _ _ _ stL.1.1.2 rfl, letV_eval_eq _ _ _ stL.1.1.2.1 rfl, letV_eval_eq _ _ _ stL.1.2 rfl]
  dsimp only [ReductionDsl.Comp.eval]; split_ifs <;> try exact stepSigPot_pure le_rfl
  · unfold caseOptV; dsimp only [ReductionDsl.Comp.eval]; split <;> try exact stepSigPot_pure le_rfl
    split_ifs with hBud0 <;> try exact stepSigPot_pure le_rfl
    refine stepSigPot_sub2
      (by simp only [ReductionDsl.Expr.eval, natEq, v, SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.step_wk', SignalPqxdh.Security.ReductionDsl.KeyInd.Ext.refl_wk', ReductionDsl.Env.get] at hBud0
          exact of_decide_eq_false (Bool.eq_false_iff.mpr hBud0))
      (lcSig_qb _ _ (by
        rw [← legacySig1_eq, ← legacyZeroWS1_eq]
        simp [letV_queries, bindV_queries, liftGdhComp_queries_sig, sigChalQ_dsl_queries_sig, ReductionDsl.Comp.queries]))
      fun _ hout => ?_
    simp only [letV, bindV, ReductionDsl.Comp.eval, pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hout; exact le_rfl
  · refine stepSigPot_of0 (lcSig_qb _ _ (le_of_eq (by
      rw [← legacySig1_eq, ← legacyZeroWS1_eq]; simp [bindV_queries, liftGdhComp_queries_sig, ReductionDsl.Comp.queries])))
      fun _ hout => ?_
    simp only [bindV, ReductionDsl.Comp.eval, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    obtain ⟨_, _, rfl⟩ := hout; exact le_rfl

section IrredRoShadow
attribute [local irreducible] roParsedShadowAtomicC ReductionDsl.Comp.eval

private theorem roShadow_wrap {S : Setup} {stTy : PT} (cfg : ArmCfg stTy) (f : KeyIndKFuels)
    (sK : (StK stTy).denote) (sec : Bytes) (sSh : simShadowAtomicTy.denote)
    (wrap : ((embedTy keyIndRespTy).denote × simShadowAtomicTy.denote) →
      (kC S).R.denote × (StK stTy).denote)
    (hLen : sSh.1.2.1.length = cfg.lenLA sK.1 ∧ sSh.2.1.length = sK.2.1.length)
    (hWrap : ∀ x, cfg.budA (wrap x).2.1 = cfg.budA sK.1 ∧
      cfg.lenLA (wrap x).2.1 = x.2.1.2.1.length ∧ (wrap x).2.2.1.length = x.2.2.1.length) :
    NfBothOK S cfg sK (.roQuery sec)
      ((roParsedShadowAtomicC gdhLift1Key f).eval (.cons sSh (.cons sec .nil)) >>= fun x => pure (wrap x)) := by
  obtain ⟨hqD, hs, hIn⟩ := qCertOK_sound (I := pqSigAndDdhIface) (P := isDdh) wDdh okAtSig0 ddhW_hw ddhFwd0
    (B := 0) (L := sSh.1.2.1.length) (S' := sSh.2.1.length) (env := .cons (simShAtShp 0 0) (.cons .top .nil))
    (ρ := .cons sSh (.cons sec .nil)) (erase_ro f) qc_gdh.2.2
    (by simp [QEnvOK, QShpOK, simShAtShp])
  have hPost : ∀ p ∈ support ((roParsedShadowAtomicC gdhLift1Key f).eval (.cons sSh (.cons sec .nil)) >>=
      fun x => pure (wrap x)),
      2 * cfg.budA p.2.1 ≤ 2 * cfg.budA sK.1 ∧
        cfg.lenLA p.2.1 ≤ cfg.lenLA sK.1 + 1 ∧ p.2.2.1.length ≤ sK.2.1.length := fun p hp => by
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
    obtain ⟨x, hx, rfl⟩ := hp; have ⟨hb, hl, hsW⟩ := hWrap x
    have h1 := (hs x hx).2.1.2.1; have h2 := (hs x hx).2.2.1; simp only [QShpOK] at h1 h2
    rw [hb, hl, hsW, ← hLen.1, ← hLen.2]; exact ⟨le_rfl, by omega, by omega⟩
  have hqS := (ReductionDsl.Comp.queryBound_eval (I := pqSigAndDdhIface) isSigP wSig wZ sigW_hw sigFwd0
      (roParsedShadowAtomicC gdhLift1Key f) (.cons sSh (.cons sec .nil))).mono
    (le_of_eq (queries_zero_of_in okAtSig0_sig _ hIn))
  refine ⟨stepSigPot_of0 ((isQueryBoundP_bind hqS fun _ _ => isQueryBoundP_pure _ _ 0).mono (Nat.zero_le _))
      fun p hp => (hPost p hp).1, ?_⟩
  simp only [DdhArmStep, isRoQ, ↓reduceIte]
  exact ⟨(isQueryBoundP_bind hqD fun _ _ => isQueryBoundP_pure _ _ 0).mono (by simp only [qbEval]; rw [← hLen.2]; omega),
    fun p hp => (hPost p hp).2⟩

end IrredRoShadow

section IrredHandle
attribute [local irreducible] sigKindInitiateSessLegH sigKindAcceptOpkSessLegH sigKindAcceptNoOpkSessLegH
  gdhKindInitiateSessLegH gdhKindAcceptOpkSessLegH gdhKindAcceptNoOpkSessLegH roParsedShadowAtomicC

private theorem handle_both_gen {S : Setup} {stTy : PT} (cfg : ArmCfg stTy)
    (sK : (StK stTy).denote) (gq : KeyIndQuery S)
    {q1 q2 q3 q4 q5 q6 q7 q8 q9 q12 q13 q14 p1 p2 p3 p4 p5 p6 p7 p8 p9 p12 p13 p14}
    {a1 a2 a3 a3' a4 a5 a5' a6 a6' a7 a7' a8 a8' a9 a12 a13 a14}
    {a10 : Comp pqAtomicOps pqSigAndDdhIface [PB 192, StK stTy, (kC S).Q] (.prod (kC S).R (StK stTy))}
    (hNf : nfSD cfg (q := q1) a1 = true ∧ nfSD cfg (q := q2) a2 = true ∧ nfSpk cfg (q := q3) a3' = true ∧
      nfSD cfg (q := q4) a4 = true ∧ nfSD cfg (q := q9) a9 = true ∧ nfSD cfg (q := q12) a12 = true ∧
      nfSD cfg (q := q13) a13 = true ∧ nfSD cfg (q := q14) a14 = true)
    (hSe : seSD cfg (q := q5) a5' = true ∧ seSD cfg (q := q6) a6' = true ∧
      seSD cfg (q := q7) a7' = true ∧ seSD cfg (q := q8) a8' = true)
    (hE3 : eraseLoopsC a3 = eraseLoopsC a3')
    (hE5 : eraseLoopsC a5 = eraseLoopsC a5') (hE6 : eraseLoopsC a6 = eraseLoopsC a6')
    (hE7 : eraseLoopsC a7 = eraseLoopsC a7') (hE8 : eraseLoopsC a8 = eraseLoopsC a8')
    (hSpk : ∀ stL payL, StepSigPot (fun r => 2 * cfg.budL r.2) (a3.eval (.cons stL (.cons payL .nil))) (2 * cfg.budL stL))
    (hRo : ∀ sec, NfBothOK S cfg sK (.roQuery sec) (a10.eval (.cons sec (.cons sK (.cons ((kC S).qenc (.roQuery sec)) .nil))))) :
    NfBothOK S cfg sK gq ((dispatchKeyIndQ S .v1
      (liftSigDdhNoFgArm S p1 a1) (liftSigDdhNoFgArm S p2 a2)
      (liftSigDdhNoFgArm S p3 a3) (liftSigDdhNoFgArm S p4 a4)
      (liftSigDdhSessArm S p5 a5) (liftSigDdhSessArm S p6 a6)
      (liftSigDdhSessArm S p7 a7) (liftSigDdhSessArm S p8 a8)
      (liftSigDdhNoFgArm S p9 a9) a10 (.ret (.pair (atomicRNoneE (S := S)) .v1))
      (liftSigDdhNoFgArm S p12 a12) (liftSigDdhNoFgArm S p13 a13)
      (liftSigDdhNoFgArm S p14 a14)).eval (.cons sK (.cons ((kC S).qenc gq) .nil))) := by
  obtain ⟨h1, h2, h3, h4, h9, h12, h13, h14⟩ := hNf; obtain ⟨h5, h6, h7, h8⟩ := hSe
  rw [dispatchKeyIndQ_eval]
  cases gq with
  | genSPK u j =>
    exact noFg_both cfg p3 (u, j) sK _ okLegU cfg.ddhShp rfl rfl hE3 h3
      okLegU_unsup (fun _ _ h => cfg.hDdhOut _ 0 _ h) fun _ _ _ _ => hSpk _ _
  | initiateOPK _ _ _ => exact sess_sd_both cfg _ _ sK _ rfl rfl hE5 h5
  | initiateNoOPK _ _ _ => exact sess_sd_both cfg _ _ sK _ rfl rfl hE6 h6
  | acceptOPK _ _ _ _ => exact sess_sd_both cfg _ _ sK _ rfl rfl hE7 h7
  | acceptNoOPK _ _ _ _ => exact sess_sd_both cfg _ _ sK _ rfl rfl hE8 h8
  | roQuery sec => exact hRo sec
  | revealDhSecrets =>
    exact ⟨stepSigPot_pure le_rfl, by
      simp only [DdhArmStep, isRoQ, isSessQ, Bool.false_eq_true, ↓reduceIte]
      exact ddhStep_pure ⟨le_rfl, le_rfl⟩⟩
  | _ => exact noFg_sd_both cfg _ _ sK _ rfl rfl rfl ‹_›

private theorem sigHandle_both (S : Setup) (b : QueryBudget) (sK : sig1KeyActiveKindStTy.denote) (gq : KeyIndQuery S) :
    NfBothOK S sigArmCfg sK gq ((sig1KeyKindHandleCH S b).eval (.cons sK (.cons ((kC S).qenc gq) .nil))) :=
  handle_both_gen sigArmCfg sK gq qc_sig.1 qc_sig.2 (by unfold sigKindGenSpkLegH; rfl)
    (erase_sigIni _ _ true) (erase_sigIni _ _ false) (erase_sigAccOpk _ _) (erase_sigAccNoOpk _ _)
    (sigKindGenSpkLegH_sigPot (kF S b).kOn) fun sec => by
      rcases sK with ⟨⟨tp?, ⟨smA, ⟨ord, ⟨pkV, ⟨bud, fg?⟩⟩⟩⟩⟩, shA⟩
      unfold sigKindRoArm; dsimp only [ReductionDsl.Comp.eval]; split_ifs
      · exact ⟨stepSigPot_pure le_rfl, by
          simp only [DdhArmStep, isRoQ, ↓reduceIte]
          exact (ddhStep_pure ⟨Nat.le_succ _, le_rfl⟩).imp (fun h => h.mono (Nat.zero_le _)) id⟩
      · rw [runAt2_eval]
        exact roShadow_wrap sigArmCfg (kF S b) _ sec (smA, shA)
          (fun x => (x.1, ((tp?, x.2.1, ord, pkV, bud, fg?), x.2.2))) ⟨rfl, rfl⟩ (fun _ => ⟨rfl, rfl, rfl⟩)

private theorem gdhHandle_both (S : Setup) (b : QueryBudget) (sK : gdh1KeyActiveKindStateTy.denote) (gq : KeyIndQuery S) :
    NfBothOK S gdhArmCfg sK gq ((gdh1KeyKindHandleCH S b).eval (.cons sK (.cons ((kC S).qenc gq) .nil))) :=
  handle_both_gen gdhArmCfg sK gq qc_gdh.1 qc_gdh.2.1 (by unfold gdhKindGenSpkLegH; rfl)
    (erase_gdhIni _ _ true) (erase_gdhIni _ _ false) (erase_gdhAccOpk _ _) (erase_gdhAccNoOpk _ _)
    (gdhKindGenSpkLegH_sigPot (kF S b).kOn) fun sec => by
      unfold gdhKindRoArm; dsimp only [ReductionDsl.Comp.eval]; rw [runAt2_eval]
      exact roShadow_wrap gdhArmCfg (kF S b) sK sec (sK.1.1.1.2, sK.2)
        (fun x => (x.1, ((((sK.1.1.1.1, x.2.1), sK.1.1.2), sK.1.2), x.2.2))) ⟨rfl, rfl⟩ (fun _ => ⟨rfl, rfl, rfl⟩)
end IrredHandle

/-! ## §3. Potential Induction for `sigBounded` & `ddhBounded` -/

private theorem red_sigBounded_of_step {S : Setup} {rIn out : Ty pqAtomicSig}
    (H : CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (kC S) rIn .unit .bool out)
    (pot : H.σ.denote → ℕ) (B : ℕ) (x : rIn.denote)
    (hInitZ : H.init.queries wSig wZ = 0) (hFinZ : H.finish.queries wSig wZ = 0)
    (hInit : ∀ p ∈ support (H.init.eval (.cons x .nil)), pot p.2 ≤ B)
    (hStep : ∀ s t, StepSigPot (fun p => pot p.2) (H.handle.eval (.cons s (.cons ((kC S).qenc t) .nil))) (pot s))
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) :
    (H.eval A x).IsQueryBoundP isSigP B := by
  have hLoop : ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (s : H.σ.denote),
      ((simulateQ (handlerImpl (C := kC S) H.handle) oa).run s).IsQueryBoundP isSigP (pot s) := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _; simp
    | query_bind t _ ih =>
      intro s; rw [run_simulateQ_stateT_query_bind]; rcases t with uq | gq
      · change ((StateT.lift (pqSigAndDdhIface.fwdU uq)).run s >>= _).IsQueryBoundP _ _
        rw [StateT.run_lift]; simp only [bind_assoc, pure_bind]
        exact (isQueryBoundP_bind (sigFwd0 uq) fun v _ => ih v s).mono (by omega)
      · dsimp only [handlerImpl, StateT.run, StateT.mk]; simp only [bind_assoc, pure_bind]
        obtain ⟨k, hk, hq, hs⟩ := hStep s gq
        exact (isQueryBoundP_bind hq fun p hp => (ih _ p.2).mono (hs p hp)).mono (by omega)
  unfold ReductionDsl.CostedReduction.eval ReductionDsl.CostedReduction.impl
  refine (isQueryBoundP_bind (m := B) ((H.init.queryBound_eval isSigP wSig wZ sigW_hw sigFwd0 _).mono (le_of_eq hInitZ))
    fun p hp => (isQueryBoundP_bind (m := 0) ((hLoop (A p.1) p.2).mono (hInit p hp)) fun _ _ =>
      (H.finish.queryBound_eval isSigP wSig wZ sigW_hw sigFwd0 _).mono (le_of_eq hFinZ)).mono (by omega)).mono (by omega)

private def ddhQuadPhi (m q : ℕ) : ℕ := 2 * q * (2 * m + q - 1)
private def shadowDdhPhi (lenL lenS r s : ℕ) : ℕ :=
  4 * lenL * s + 4 * lenS * r + 4 * r * s + 2 * s * (s - 1)
private def ddhPot (lenL lenS r s q : ℕ) : ℕ := min (ddhQuadPhi (max lenL lenS) q) (shadowDdhPhi lenL lenS r s)

private theorem ddhQuadPhi_step {a m m' q : ℕ} (ha : a ≤ m) (hm : m' ≤ m + 1) :
    4 * a + ddhQuadPhi m' q ≤ ddhQuadPhi m (q + 1) := by
  have h1 : ddhQuadPhi m' q ≤ ddhQuadPhi (m + 1) q := by unfold ddhQuadPhi; gcongr
  refine (Nat.add_le_add (Nat.mul_le_mul_left 4 ha) h1).trans ?_
  unfold ddhQuadPhi
  cases q with
  | zero => simp; omega
  | succ k => simp only [show 2 * (m + 1) + (k + 1) - 1 = 2 * m + k + 2 by omega,
      show 2 * m + (k + 1 + 1) - 1 = 2 * m + k + 1 by omega]; nlinarith

private theorem ddhPot_mono {L₁ L₂ S₁ S₂ r s q₁ q₂ : ℕ} (hL : L₁ ≤ L₂) (hS : S₁ ≤ S₂) (hq : q₁ ≤ q₂) :
    ddhPot L₁ S₁ r s q₁ ≤ ddhPot L₂ S₂ r s q₂ := by unfold ddhPot ddhQuadPhi shadowDdhPhi; gcongr

private theorem ddhPot_step_sess (L S' r s' q' : ℕ) :
    4 * L + ddhPot (L + 1) (S' + 1) r s' q' ≤ ddhPot L S' r (s' + 1) (q' + 1) :=
  le_min ((Nat.add_le_add_left (Nat.min_le_left _ _) _).trans (ddhQuadPhi_step (le_max_left _ _) (by omega)))
    ((Nat.add_le_add_left (Nat.min_le_right _ _) _).trans (by unfold shadowDdhPhi; cases s' <;> simp_all <;> nlinarith))

private theorem ddhPot_step_ro (L S' r' s q' : ℕ) :
    4 * S' + ddhPot (L + 1) S' r' s q' ≤ ddhPot L S' (r' + 1) s (q' + 1) :=
  le_min ((Nat.add_le_add_left (Nat.min_le_left _ _) _).trans (ddhQuadPhi_step (le_max_right _ _) (by omega)))
    ((Nat.add_le_add_left (Nat.min_le_right _ _) _).trans (by unfold shadowDdhPhi; nlinarith))

private theorem arm_ddhBounded {S : Setup} {b : QueryBudget} {rIn out : Ty pqAtomicSig}
    (H : CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (kC S) rIn .unit .bool out)
    (lenL lenS : H.σ.denote → ℕ) (x : rIn.denote) (A : BoundedAdv (KeyIndAdversary S) b)
    (hInitZ : H.init.queries wDdh wZ = 0)
    (hFinLe : H.finish.queries wDdh wZ ≤ b.q_total + S.N_dh + S.N_sess_tot)
    (hInitEmpty : ∀ p ∈ support (H.init.eval (.cons x .nil)), lenL p.2 = 0 ∧ lenS p.2 = 0)
    (hStep : ∀ st gq, DdhArmStep lenL lenS st gq (H.handle.eval (.cons st (.cons ((kC S).qenc gq) .nil)))) :
    (H.eval (fun _ => A.1.run) x).IsQueryBoundP isDdh (gdhQueryBudget S b) := by
  have hLoop : ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool) (r_rem s_rem q_rem : ℕ) (st : H.σ.denote),
      oa.IsQueryBoundP (_root_.ReductionDsl.isGameQuery (G := keyIndSpec S)) q_rem →
      oa.IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isRoQ t = true)) r_rem →
      oa.IsQueryBoundP (onGame (G := keyIndSpec S) (fun t => isSessQ t = true)) s_rem →
      ((simulateQ (handlerImpl (C := kC S) H.handle) oa).run st).IsQueryBoundP isDdh
        (ddhPot (lenL st) (lenS st) r_rem s_rem q_rem) := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure _ => intros; simp
    | query_bind t _ ih =>
      intro r_rem s_rem q_rem st hQ hR hS
      rw [isQueryBoundP_query_bind_iff] at hQ hR hS; rw [run_simulateQ_stateT_query_bind]
      rcases t with uq | gq
      · change ((StateT.lift (pqSigAndDdhIface.fwdU uq)).run st >>= _).IsQueryBoundP _ _
        rw [StateT.run_lift]; simp only [bind_assoc, pure_bind]
        exact (isQueryBoundP_bind (ddhFwd0 uq) fun v _ => ih v r_rem s_rem q_rem st
          (by simpa [_root_.ReductionDsl.isGameQuery] using hQ.2 v)
          (by simpa [onGame] using hR.2 v) (by simpa [onGame] using hS.2 v)).mono (by omega)
      · obtain ⟨q', rfl⟩ : ∃ q', q_rem = q' + 1 :=
          ⟨q_rem - 1, have := hQ.1.resolve_left (by simp [_root_.ReductionDsl.isGameQuery]); by omega⟩
        dsimp only [handlerImpl, StateT.run, StateT.mk]; simp only [bind_assoc, pure_bind]
        have hSt := hStep st gq; unfold DdhArmStep at hSt
        have go := fun {L' S' r' s' q2 M}
            (hr' : (if isRoQ gq = true then r_rem - 1 else r_rem) = r')
            (hs' : (if isSessQ gq = true then s_rem - 1 else s_rem) = s')
            (hq : q' ≤ q2)
            (hB : DdhStep M (fun (p : ((kC S).R.prod H.σ).denote) => lenL p.2 ≤ L' ∧ lenS p.2 ≤ S')
              (H.handle.eval (.cons st (.cons ((kC S).qenc gq) .nil))))
            (hle : M + ddhPot L' S' r' s' q2 ≤ ddhPot (lenL st) (lenS st) r_rem s_rem (q' + 1)) =>
          (isQueryBoundP_bind hB.1 fun p hp =>
            (ih ((kC S).rdec gq p.1) r' s' q' p.2
              (by simpa [_root_.ReductionDsl.isGameQuery] using hQ.2 ((kC S).rdec gq p.1))
              (by have hr := hR.2 ((kC S).rdec gq p.1); rw [← hr']; by_cases hc : isRoQ gq = true <;> simpa [onGame, hc] using hr)
              (by have hs := hS.2 ((kC S).rdec gq p.1); rw [← hs']; by_cases hc : isSessQ gq = true <;> simpa [onGame, hc] using hs)).mono
              (ddhPot_mono (hB.2 p hp).1 (hB.2 p hp).2 hq)).mono hle
        cases hrB : isRoQ gq <;> rw [hrB] at hSt
        · cases hsB : isSessQ gq <;> rw [hsB] at hSt
          · exact go (r' := r_rem) (s' := s_rem) (by simp [hrB]) (by simp [hsB]) (Nat.le_succ q') hSt
              (by rw [Nat.zero_add])
          · obtain ⟨s', rfl⟩ : ∃ s', s_rem = s' + 1 :=
              ⟨s_rem - 1, have := hS.1.resolve_left (by simp [onGame, hsB]); by omega⟩
            exact go (r' := r_rem) (s' := s') (by simp [hrB]) (by simp [hsB]) le_rfl hSt (ddhPot_step_sess ..)
        · have hsB : isSessQ gq = false := by cases gq <;> first | rfl | cases hrB
          obtain ⟨r', rfl⟩ : ∃ r', r_rem = r' + 1 :=
            ⟨r_rem - 1, have := hR.1.resolve_left (by simp [onGame, hrB]); by omega⟩
          exact go (r' := r') (s' := s_rem) (by simp [hrB]) (by simp [hsB]) le_rfl hSt (ddhPot_step_ro ..)
  obtain ⟨hRoRaw, hSend, hRecv, hTotRaw, hOnRaw⟩ := A.2
  have onG (q : KeyIndQuery S → Bool) {p : (unifSpec + keyIndSpec S).Domain → Prop} [DecidablePred p]
      {N : ℕ} (h : ∀ gq, q gq = true → p (.inr gq)) (hQ : A.1.run.IsQueryBoundP p N) :=
    isQueryBoundP_of_imp (p' := onGame (G := keyIndSpec S) (fun t => q t = true))
      (fun | .inl _, hx => hx.elim | .inr gq, hx => h gq hx) hQ
  have hTot := isQueryBoundP_of_imp (p' := _root_.ReductionDsl.isGameQuery (G := keyIndSpec S))
    (fun | .inl _, ht => ht.elim | .inr _, _ => rfl) hTotRaw
  have hRoM := isQueryBoundP_min A.1.run (onG isRoQ (fun gq _ => by cases gq <;> trivial) hRoRaw)
    (onG isRoQ (fun _ _ => rfl) hTotRaw)
  have hSessM := isQueryBoundP_min A.1.run (isQueryBoundP_min A.1.run
      (onG isSessQ (fun gq _ => by cases gq <;> trivial) hOnRaw) (onG isSessQ (fun _ _ => rfl) hTotRaw))
    (_root_.ReductionDsl.isQueryBoundP_or_add (fun q ht => match q, ht with
      | .inl _, ht => ht.elim
      | .inr gq, ht => by cases gq <;> first | exact Or.inl trivial | exact Or.inr trivial | cases ht) hSend hRecv)
  set M_ro := min b.q_ro b.q_total; set M_sess := min (min b.q_on b.q_total) S.N_sess_tot
  have hPot0 : ddhPot 0 0 M_ro M_sess b.q_total ≤ min (4 * b.q_total ^ 2) (4 * M_ro * M_sess + 2 * M_sess * (M_sess - 1)) :=
    min_le_min (by unfold ddhQuadPhi; cases b.q_total with | zero => simp | succ _ => simp; nlinarith)
      (by simp [shadowDdhPhi])
  unfold ReductionDsl.CostedReduction.eval ReductionDsl.CostedReduction.impl
  refine (isQueryBoundP_bind (m := gdhQueryBudget S b)
    ((H.init.queryBound_eval isDdh wDdh wZ ddhW_hw ddhFwd0 _).mono (le_of_eq hInitZ)) fun p hp => ?_).mono (by omega)
  obtain ⟨hL0, hS0⟩ := hInitEmpty p hp
  exact (isQueryBoundP_bind (m := b.q_total + S.N_dh + S.N_sess_tot)
    ((hLoop A.1.run M_ro M_sess b.q_total p.2 hTot hRoM hSessM).mono
      ((by rw [hL0, hS0] : ddhPot (lenL p.2) (lenS p.2) M_ro M_sess b.q_total = _).le.trans hPot0)) fun _ _ =>
      (H.finish.queryBound_eval isDdh wDdh wZ ddhW_hw ddhFwd0 _).mono hFinLe).mono
    (by dsimp only [gdhQueryBudget, M_ro, M_sess] at *; omega)

private theorem initParams1KeyKindC_ddhZero (S : Setup) (b : QueryBudget) {Γ₁ Δ : List PT}
    [Ext Γ₁ Δ] (uv : Var Γ₁ _) : (initParams1KeyKindC S b (Δ := Δ) uv).queries wDdhGdh wsZero = 0 := by
  unfold initParams1KeyKindC; dsimp only
  by_cases h0 : fgActiveTotalIndexCount S b.q_on = 0
  · simp only [h0, ↓reduceIte]; rfl
  · simp only [h0, ↓reduceIte]
    have hCh : ∀ {Γ₁' Δ' : List PT} [Ext Γ₁' Δ'] {τ : PT} (w1 w2 : ℕ)
        (c1 c2 : ∀ {Δ'' : List PT} [Ext Γ₁' Δ''], Comp pqxdhOps pqGapDhIface Δ'' τ),
        (∀ {Δ''} [Ext Γ₁' Δ''], (@c1 Δ'' _).queries wDdhGdh wsZero = 0) →
        (∀ {Δ''} [Ext Γ₁' Δ''], (@c2 Δ'' _).queries wDdhGdh wsZero = 0) →
        (chooseArm2C (Γ₁ := Γ₁') (Δ := Δ') w1 w2 c1 c2).queries wDdhGdh wsZero = 0 := fun _ _ _ _ h1 h2 => by
      unfold chooseArm2C bernoulliRatioGdhC; split_ifs <;> simp [bindV_queries, gPrim_queries_wDdhGdh, ReductionDsl.Comp.queries, h1, h2]
    refine hCh _ _ _ _ (fun {_} [_] => hCh _ _ _ _ ?_ ?_) (fun {_} [_] => hCh _ _ _ _ ?_ ?_) <;>
      (intro _ _; split_ifs <;> simp [bindV_queries, gPrim_queries_wDdhGdh, ReductionDsl.Comp.queries])

section IrredBounds
attribute [local irreducible] sigKindInitiateSessLegH sigKindAcceptOpkSessLegH sigKindAcceptNoOpkSessLegH
  gdhKindInitiateSessLegH gdhKindAcceptOpkSessLegH gdhKindAcceptNoOpkSessLegH roParsedShadowAtomicC

private theorem init_q_zero {inTy stTy : PT} {wL wA} {wsL}
    (hw : ∀ {Γ} g (e : Expr pqAtomicOps Γ (embedTy (LegSig.dom g))),
      (tlSigDdhKeyInd.mapQuery g e).queries wA (fun _ => 0) ≤ wL g)
    (c : Comp pqxdhOps LegSig [inTy] (.prod .unit stTy)) (hc : c.queries wL wsL = 0) :
    ((mapComp tlSigDdhKeyInd c).bind (.ret (.pair (.fst .v0) (.pair (.snd .v0) emptyFgShadowE)))).queries wA wZ = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  simp only [ReductionDsl.Comp.queries, Nat.add_zero, wZ, samplerZeroQueryWeight_eq]
  exact (mapComp_queries_le tlSigDdhKeyInd wL wsL wA hw c).trans (le_of_eq hc)

private theorem runAt2_map_q_le {Γ} {aL bL tL : PT}
    {e1 : Expr pqAtomicOps Γ (embedTy aL)} {e2 : Expr pqAtomicOps Γ (embedTy bL)}
    {wL wA} {wsL} {N : ℕ}
    (hw : ∀ {Γ'} g (e : Expr pqAtomicOps Γ' (embedTy (LegSig.dom g))),
      (tlSigDdhKeyInd.mapQuery g e).queries wA (fun _ => 0) ≤ wL g)
    (c : Comp pqxdhOps LegSig [aL, bL] tL) (h : c.queries wL wsL ≤ N) :
    (runAt2 e1 e2 (mapComp tlSigDdhKeyInd c)).queries wA wZ ≤ N := by
  unfold runAt2; simp only [ReductionDsl.Comp.queries, compRename_queries', Nat.zero_add, wZ, samplerZeroQueryWeight_eq]
  exact (mapComp_queries_le tlSigDdhKeyInd wL wsL wA hw c).trans h

private theorem sigBaseInit_q0 (S : Setup) (b : QueryBudget) (w : LegSig.Tag → ℕ) :
    (sig1KeyKindBaseInit S b).queries w (fun _ => 0) = 0 := by
  simp [sig1KeyKindBaseInit, bindV_queries, SignalPqxdh.Security.ReductionDsl.KeyInd.s1Prim, SignalPqxdh.Security.ReductionDsl.KeyInd.liftBase, SignalPqxdh.Security.ReductionDsl.KeyInd.sIndex, SignalPqxdh.Security.ReductionDsl.KeyInd.sBool, ReductionDsl.Comp.queries]

private theorem sigProg_sigBounded (S : Setup) (b : QueryBudget)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) (pk : Bytes) :
    ((sigKeyInd1KeyKindAtomicProgH S b).eval A pk).IsQueryBoundP isSigP (2 * min S.N_spk_tot S.N_recv) :=
  red_sigBounded_of_step (sigKeyInd1KeyKindAtomicProgH S b) (fun s => 2 * sigArmCfg.budA s.1) _ pk
    (init_q_zero (wsL := fun _ => 0) tlSigDdhKeyInd_sigW (sig1KeyKindBaseInit S b) (sigBaseInit_q0 S b _))
    (Nat.eq_zero_of_le_zero (runAt2_map_q_le (wsL := fun _ => 0) tlSigDdhKeyInd_sigW sig1KeyKindBaseFinish le_rfl))
    (fun _ hp => (sig1KeyKindInitC_init S b pk hp).1) (fun s t => (sigHandle_both S b s t).1) A

private theorem gdhProg_sigBounded (S : Setup) (b : QueryBudget)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) (U V : Bytes) :
    ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval A (U, V)).IsQueryBoundP isSigP (2 * min S.N_spk_tot S.N_recv) :=
  let hwS {Γ'} g (e : Expr pqAtomicOps Γ' (embedTy (LegSig.dom g))) :=
    (tlSigDdhKeyInd_sigW g e).trans (by rw [legacySig1_eq])
  red_sigBounded_of_step (fgKeyInd1KeyGapDhKindAtomicProgH S b) (fun s => 2 * gdhArmCfg.budA s.1) _ (U, V)
    (init_q_zero (wL := lcSigW1) (wsL := lcZeroWS1) hwS (gdh1KeyKindBaseInit S b)
      (by simp [gdh1KeyKindBaseInit, letV_queries, bindV_queries, liftGdhComp_queries_sig, ReductionDsl.Comp.queries]))
    (Nat.eq_zero_of_le_zero (runAt2_map_q_le (wL := lcSigW1) (wsL := lcZeroWS1) hwS
      (liftGdhComp (gdhFinishKH S (kF S b))) (le_of_eq (liftGdhComp_queries_sig _))))
    (fun p hp => (gdh1KeyKindInitC_init S b U V hp).1) (fun s t => (gdhHandle_both S b s t).1) A

private theorem sigProg_ddhBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (pk : Bytes) :
    ((sigKeyInd1KeyKindAtomicProgH S b).eval (fun _ => A.1.run) pk).IsQueryBoundP isDdh (gdhQueryBudget S b) :=
  arm_ddhBounded (sigKeyInd1KeyKindAtomicProgH S b) (fun s => sigArmCfg.lenLA s.1) (fun s => s.2.1.length) pk A
    (init_q_zero (wsL := fun _ => 0) tlSigDdhKeyInd_ddhW (sig1KeyKindBaseInit S b) (sigBaseInit_q0 S b _))
    (runAt2_map_q_le (wsL := fun _ => 0) tlSigDdhKeyInd_ddhW sig1KeyKindBaseFinish (Nat.zero_le _))
    (fun _ hp => (sig1KeyKindInitC_init S b pk hp).2) (fun s t => (sigHandle_both S b s t).2)

private theorem gdhProg_ddhBounded (S : Setup) (b : QueryBudget)
    (A : BoundedAdv (KeyIndAdversary S) b) (U V : Bytes) :
    ((fgKeyInd1KeyGapDhKindAtomicProgH S b).eval (fun _ => A.1.run) (U, V)).IsQueryBoundP isDdh (gdhQueryBudget S b) := by
  have hwD : ∀ {Γ'} g (e : Expr pqAtomicOps Γ' (embedTy (LegSig.dom g))),
      (tlSigDdhKeyInd.mapQuery g e).queries wDdh (fun _ => 0) ≤ lcDdhW1 g :=
    fun g e => (tlSigDdhKeyInd_ddhW g e).trans (by rcases g with _ | (_ | ⟨⟩) <;> rfl)
  exact arm_ddhBounded (fgKeyInd1KeyGapDhKindAtomicProgH S b) (fun s => gdhArmCfg.lenLA s.1)
    (fun s => s.2.1.length) (U, V) A
    (init_q_zero (wL := lcDdhW1) (wsL := lcZeroWS1) hwD (gdh1KeyKindBaseInit S b)
      (by simp [gdh1KeyKindBaseInit, letV_queries, bindV_queries, liftGdhComp_queries_ddh,
        initParams1KeyKindC_ddhZero, gPrim_queries_wDdhGdh, ReductionDsl.Comp.queries]))
    (runAt2_map_q_le (wL := lcDdhW1) (wsL := lcZeroWS1) hwD (liftGdhComp (gdhFinishKH S (kF S b))) (by
      rw [liftGdhComp_queries_ddh]
      have hfOff : (kF S b).kOff ≤ b.q_total := Nat.min_le_right _ _
      have hD : min (kF S b).kOn S.N_dh ≤ S.N_dh := Nat.min_le_right _ _
      have hS : min (kF S b).kOn S.N_sess_tot ≤ S.N_sess_tot := Nat.min_le_right _ _
      simp only [gdhFinishKH, extractMode0KCH, logFindC, spkPowsC, findMapStepC, initDh1CandHC, respDh1CandC,
        letV_queries, bindV_queries, caseOptV_queries, findMV_queries, mapMV_queries, foldMV_queries,
        ddhQ_queries_wDdhGdh, gPrim_queries_wDdhGdh, ReductionDsl.Comp.queries, Nat.mul_one, Nat.mul_zero,
        Nat.add_zero, Nat.zero_add, Nat.max_zero, max_self]; omega))
    (fun p hp => (gdh1KeyKindInitC_init S b U V hp).2) (fun s t => (gdhHandle_both S b s t).2)
end IrredBounds
end HoistedChalBounds
end QAbsEngine

/-! ## §4. Closed `Res1ForAbstract.queryCaps` for `KeyInd.sig` & `KeyInd.gdh` -/

section ConcreteKeyIndQueryCaps
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] _root_.SignalPqxdh.Costed.sigAndDdhOracle
  _root_.SignalPqxdh.Costed.pqAuthChalIface _root_.SignalPqxdh.Costed.pqAuthSigAndDdhIface

theorem pqAuthSigAndDdhIface_dec_surj (g : pqAuthSigAndDdhIface.Tag)
    (x : (pqAuthSigAndDdhIface.dom g).denote) (v : (pqAuthSigAndDdhIface.cod g).denote) :
    ∃ u : (PrimBaseSpec + sigAndDdhSpec).Range (pqAuthSigAndDdhIface.enc g x),
      pqAuthSigAndDdhIface.dec g x u = v := by
  rcases g with (t | t) | (_ | _) <;>
    first | (cases t <;> first | exact ⟨v, rfl⟩ | exact ⟨⟨v.1, v.2.1, v.2.2⟩, rfl⟩) | exact ⟨v, rfl⟩

theorem canonKiTruncQuery_qble (W : CanonWidths)
    (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) [DecidablePred P]
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (hg : QueriesIn (AuthSigDdhTagInRange W) (ReductionDsl.Comp.query (I := pqAuthSigAndDdhIface) g e)) (ρ : Env Γ) :
    QBLe P ((canonKiTruncQuery W g e).eval ρ) ((ReductionDsl.Comp.query (I := pqAuthSigAndDdhIface) g e).eval ρ) := by
  intro _ k₁ k₂ hk M h
  have hc : (canonAuthSigDdhQuery W g e).eval ρ = (ReductionDsl.Comp.query (I := pqAuthSigAndDdhIface) g e).eval ρ :=
    canonAuthSigDdhC_eval W (.query g e) hg ρ
  change ((pqAuthSigAndDdhIface.dec g (e.eval ρ) <$>
    (liftM ((PrimBaseSpec + sigAndDdhSpec).query (pqAuthSigAndDdhIface.enc g (e.eval ρ))) : CompSD _)) >>= k₂).IsQueryBoundP P M at h
  rw [bind_map_left, isQueryBoundP_query_bind_iff] at h
  have hBase : ∀ {f : (pqAuthSigAndDdhIface.cod g).denote → (pqAuthSigAndDdhIface.cod g).denote},
      ((pqAuthSigAndDdhIface.dec g (e.eval ρ) <$>
          (liftM ((PrimBaseSpec + sigAndDdhSpec).query (pqAuthSigAndDdhIface.enc g (e.eval ρ))) : CompSD _)) >>=
        fun a => k₁ (f a)).IsQueryBoundP P M := by
    intro f; rw [bind_map_left, isQueryBoundP_query_bind_iff]; refine ⟨h.1, fun u => ?_⟩
    obtain ⟨u', hu'⟩ := pqAuthSigAndDdhIface_dec_surj g (e.eval ρ) (f (pqAuthSigAndDdhIface.dec g (e.eval ρ) u))
    exact hk _ _ (hu' ▸ h.2 u')
  rcases g with (_ | _) | (_ | ⟨⟩) <;>
    (simp only [canonKiTruncQuery, truncQ, ReductionDsl.Comp.eval, bind_assoc, pure_bind, hc]; exact hBase (f := _))

theorem canonKiTruncR_eval_isQueryBoundP (W : CanonWidths)
    (P : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop) [DecidablePred P] (hP0 : ∀ u, ¬ P (.inl (.inl u)))
    {κ : Type} {G : OracleSpec κ} {C : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig}
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G C rIn aIn aOut out)
    (hQ : RedQueriesIn (AuthSigDdhTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) {M : ℕ}
    (hR : (R.eval Adv x).IsQueryBoundP P M) : ((canonKiTruncR W R).eval Adv x).IsQueryBoundP P M := by
  let tr : CompStructTrans (O := pqAtomicOps) pqAuthSigAndDdhIface pqAuthSigAndDdhIface :=
    ⟨canonKiTruncC W, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
     fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hC : ∀ {Γ t} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t),
      QueriesIn (AuthSigDdhTagInRange W) c → ∀ ρ, QBLe P ((canonKiTruncC W c).eval ρ) (c.eval ρ) :=
    fun c hUc ρ => compTrans_qble P (AuthSigDdhTagInRange W) tr
      (by intro _ _ _ _; exact coinSamp_qble (fun _ => rfl) P hP0 (EvalDistEq.refl _))
      (by intro _ g e hg ρ'; exact canonKiTruncQuery_qble W P g e hg ρ') c hUc ρ
  exact redTrans_eval_isQueryBoundP (fun _ => rfl) (fun _ => rfl) P hP0 R
    (canonKiTruncC W R.init) (canonKiTruncC W R.handle) (canonKiTruncC W R.finish)
    (hC R.init hQ.init) (hC R.handle hQ.handle) (hC R.finish hQ.finish) Adv x hR

section IrredEvalCaps
attribute [local irreducible] ReductionDsl.CostedReduction.eval

abbrev KiKSim (S : Setup) (b : QueryBudget) {w n nIO : ℕ} (hw : 0 < w) {rIn out : Ty pqAtomicSig}
    (InH : rIn.denote → Prop) (H : CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (kC S) rIn .unit .bool out)
    (wr : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec) (PrimBaseSpec + sigAndDdhSpec) rIn.denote Unit Bool out.denote)
    (R : OracleRAMTransducer) : Prop :=
  ∀ x, InH x → (wr.cIn.encode x).length ≤ nIO → ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
    AdvGameBounded wr.game b.q_total (keyIndKindCounts b) n oa → KeyIndAdvOK S b oa →
    KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w hw) (keyIndNativeSigDdhAns keyIndAnsCap)
      (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 H))) wr R w b.q_total oa x

abbrev KiQCaps (S : Setup) (b : QueryBudget) (w n nIO : ℕ) {α β : Type}
    (InH : α → Prop)
    (wr : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec) (PrimBaseSpec + sigAndDdhSpec) α Unit Bool β)
    (R : OracleRAMTransducer) (ps : Fin 3 → (primSpec + sigAndDdhSpec).Domain → Bool) (caps : Fin 3 → ℕ) : Prop :=
  ∀ x, InH x → (wr.cIn.encode x).length ≤ nIO → ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
    AdvGameBounded wr.game b.q_total (keyIndKindCounts b) n oa → KeyIndAdvOK S b oa → ∀ j : Fin 3,
      IsQueryBoundP (simulateQ (restrictAnsAt (spec := primSpec + sigAndDdhSpec) pqChalAnsBudget)
        (R.evalKernel w MainSecurity.RAMMacros.none wr (fun _ => oa) x b.q_total))
        (fun q => liftChalPred (W := specAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget) (ps j) q = true) (caps j)

private theorem ki_tArm_queryCaps_of_kernelSim1 (S : Setup) (b : QueryBudget) {w n nIO : ℕ}
    {rIn out : Ty pqAtomicSig} (hw : 0 < w)
    (H : CostedReduction pqAtomicOps pqSigAndDdhIface (keyIndSpec S) (kC S) rIn .unit .bool out)
    (InHon : rIn.denote → Prop)
    (wire : TransducerWireSpec (keyIndSpec S) (primSpec + sigAndDdhSpec)
      (PrimBaseSpec + sigAndDdhSpec) rIn.denote Unit Bool out.denote)
    (preds : Fin 3 → (primSpec + sigAndDdhSpec).Domain → Bool) (caps : Fin 3 → ℕ)
    (hInR : RedQueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthR (clampIn1 H)))
    (hClamp : ∀ x, InHon x → ∀ (oa : OracleComp (unifSpec + keyIndSpec S) Bool),
      (clampIn1 H).eval (fun _ => oa) x = H.eval (fun _ => oa) x)
    (hCaps : ∀ x, InHon x → ∀ (A : BoundedAdv (KeyIndAdversary S) b) (i : Fin 3),
      (H.eval (fun _ => A.1.run) x).IsQueryBoundP (fun t => assocPred (preds i) t = true) (caps i))
    (R : OracleRAMTransducer) (hSim : KiKSim S b (n := n) (nIO := nIO) hw InHon H wire R) :
    KiQCaps S b w n nIO InHon wire R preds caps := by
  intro x hxHon hx oa hAGB hAdvOK j
  let fs := pqBaseSampFn w hw; let p (i : Fin 3) := fun t => assocPred (preds i) t = true
  have hSim0 := hSim x hxHon hx oa hAGB hAdvOK
  have hEv : ∀ i : Fin 3, ((pqSigDdhToAuthR (clampIn1 H)).eval (fun _ => oa) x).IsQueryBoundP (p i) (caps i) := fun i => by
    rw [pqSigDdhToAuthR_eval, hClamp x hxHon]; exact hCaps x hxHon ⟨⟨oa⟩, hAdvOK⟩ i
  generalize pqSigDdhToAuthR (clampIn1 H) = R0 at hSim0 hInR hEv
  exact res1_assoc_queryCaps_of_kernelSim1_q (pqAuthSigDdhWireSecW tightWidths)
    pqAuthSigDdh_tight_wireCompat fs kiAns (fun _ _ => True)
    (canonKiTruncR tightWidths R0) wire R w b.q_total preds caps
    (fun g x a _ ha => shortAnsAt_pqChal_to_keyIndNativeSigDdhAns (w := 64) (by decide) g x a ha)
    oa x hSim0 (wireQueriesWithin_true (reSampI pqAuthSigAndDdhIface fs) _)
    (fun i => reSampR_eval_isQueryBoundP fs (pqBaseSampFn_deq w hw) (fun _ => rfl) (p i)
      (fun _ h => Bool.noConfusion h) (canonKiTruncR tightWidths R0) (fun _ => oa) x
      (canonKiTruncR_eval_isQueryBoundP tightWidths (p i) (fun _ h => Bool.noConfusion h) R0 hInR (fun _ => oa) x (hEv i))) j

private theorem qb_assoc_id {α : Type} {oa : CompSD α} {p : (primSpec + sigAndDdhSpec).Domain → Bool}
    {q : (PrimBaseSpec + sigAndDdhSpec).Domain → Prop} [DecidablePred q] {N : ℕ}
    (hp : ∀ t, assocPred p t = true → q t := by rintro ((_ | _) | (_ | _)) ht <;> exact ht)
    (h : oa.IsQueryBoundP q N) : oa.IsQueryBoundP (fun t => assocPred p t = true) N :=
  isQueryBoundP_mono_pred _ hp h

theorem ki_tSig_queryCaps_of_kernelSim1 (S : Setup) (b : QueryBudget) {w n nIO : ℕ} (hw : 0 < w)
    (R : OracleRAMTransducer) (hSim : KiKSim S b (n := n) (nIO := nIO) hw SigInHonest (sigKeyInd1KeyKindAtomicProgH S b) (sigWire (kG S)) R) :
    KiQCaps S b w n nIO SigInHonest (sigWire (kG S)) R sigChalPreds
      ![2 * min S.N_spk_tot S.N_recv, gdhQueryBudget S b, gdhPrimQueryBudget S b] :=
  ki_tArm_queryCaps_of_kernelSim1 S b hw _ _ _ _ _
    (pqSigDdhToAuthR_clampIn1 _ ▸ redQueriesIn_clampIn1 _ _ (sigKH_toAuth_inRange S b))
    (fun _ hpk _ => clampIn1_eval _ _ (clampFixedBounded_sig hpk))
    (fun pk _ A (i : Fin 3) => by
      fin_cases i
      · exact qb_assoc_id (h := sigProg_sigBounded S b (fun _ => A.1.run) pk)
      · exact qb_assoc_id (h := sigProg_ddhBounded S b A pk)
      · exact qb_assoc_id (h := sigKeyInd1KeyKindAtomicProgH_primBounded_gdhPrimQueryBudget S b A pk)) R hSim

theorem ki_tGdh_queryCaps_of_kernelSim1 (S : Setup) (b : QueryBudget) {w n nIO : ℕ} (hw : 0 < w)
    (R : OracleRAMTransducer) (hSim : KiKSim S b (n := n) (nIO := nIO) hw GdhInHonest (fgKeyInd1KeyGapDhKindAtomicProgH S b) (gdhWire (kG S)) R) :
    KiQCaps S b w n nIO GdhInHonest (gdhWire (kG S)) R gdhChalPreds
      ![gdhQueryBudget S b, 2 * min S.N_spk_tot S.N_recv, gdhPrimQueryBudget S b] :=
  ki_tArm_queryCaps_of_kernelSim1 S b hw _ _ _ _ _
    (pqSigDdhToAuthR_clampIn1 _ ▸ redQueriesIn_clampIn1 _ _ (gdhKH_toAuth_inRange S b))
    (fun _ huv _ => clampIn1_eval _ _ (clampFixedBounded_gdh huv))
    (fun uv _ A (i : Fin 3) => by
      fin_cases i
      · exact qb_assoc_id (h := gdhProg_ddhBounded S b A uv.1 uv.2)
      · exact qb_assoc_id (h := gdhProg_sigBounded S b (fun _ => A.1.run) uv.1 uv.2)
      · exact qb_assoc_id (h := fgKeyInd1KeyGapDhKindAtomicProgH_primBounded_gdhPrimQueryBudget S b A uv)) R hSim
end IrredEvalCaps
end ConcreteKeyIndQueryCaps

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2QueryCaps
