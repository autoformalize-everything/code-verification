/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD  -- proof-setup: allow-public-import
public meta import Lean  -- required by exported `dynx_arith` / `cost_lb_walk` tactics
import Computational.Proofs.E2E.Dsl.CompositionHaltedReds
import Computational.Proofs.E2E.Dsl.CompositionHaltedRedsCost
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter
import Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.CostAlg.IoWork
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.ReductionDsl.OpQueryModelSim
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CompCompile
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompMFTable
import Computational.Proofs.WordRAM.Compile.CompXBExact
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW
import Computational.Proofs.WordRAM.Compile.UnifSampRand
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.DslBitCodecProofs
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase
import Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import ProofLib.Solvers

/-!
# Guarded Dynamic `exactX` Bounds & State Invariants for 2-Stage Prefix Reduction (`HaltedPrefixDynXBounds`, L3)

Untrusted, proofs only (`Computational/Proofs/`). Provides `PrefixShortKeysInv` / `PrefixTrackAInv`,
`tightSiteD` / `exactX_le_dynX_tight`, `ESpec` / `CSpec` / `ESpecE2E` / `CSpecE2E` combinators,
`dynx_arith` / `cost_lb_walk` meta tactics, and `prefix_XF_trackAInv_le`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds

open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixDynXCoreBase (OpFreeExpr
  dynX_compUnInl dynX_inlR dynX_renameM dynX_wk1 exprCalls_true_all exprWork_eq_zero_of_opFree
  exprWork_renameM liftE_of_qFree qFree_of_opFree sitesOK_true_all wireEval_renameM wireEval_wk1)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (liftC_renameM
  reSampC_renameM renComp_eq_renameM)
open scoped BigOperators
open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec LawfulBitCodec RAMWordWindow)
open _root_.SignalPqxdh (CryptoWellFormedPrimitivesδ PreKeyBundleInput Primitives QueryBudget
  Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32 SpqrOutBounded)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetByKindN
  e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.Costed (BV256 E2EPureOp FinT PU32 e2eOps e2ePureOps e2eSig)
open CryptoVerification.E2E.RAM (BhG ModelPrimArgs SessG modelWireMin)
open _root_.ReductionDsl (AtomicPqxdhOp AtomicPureOp AtomicSort B Comp Env Expr Iface Ops PB Sig
  TwoStageCostedReduction Ty UniformSamplerTag Var atomicE2EOps atomicPureOps atomicSig bits
  drKeyT e2eSessionTargetIface hdrT prefixCtxT)
open Computational.Proofs.E2E.Dsl.CompositionHaltedReds (redsHalted)
open Computational.Proofs.E2E.Dsl.CompositionHaltedRedsCost (bhE2ECostBudget_online_le_min)
open Computational.Proofs.E2E.Dsl.CompositionHaltedWitness (bhE2ECostBudget_eq_factors
  e2eFreshScanInnerFactor e2ePerStepWeightedFactor)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter (castExprTy castExprTy_cost
  emptyTargetE2EIface liftE2ECoinComp liftE2ECoinComp_cost)
open Computational.Proofs.E2E.Dsl.HaltedDrSessionSimAux (appLiftE appLiftE_cost)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (finishPrefixHaltedClampedC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castComp castComp_cost castDen
  castExpr castExpr_cost lift1Comp liftE2EExpr liftE2EExpr_cost liftE2EOp liftE2EOp_cod
  liftE2EOp_dom liftPureOp liftSamp liftSessionComp liftSessionComp_cost)
open Computational.Proofs.E2E.Dsl.PqxdhSimBranches (natEqE)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (anyMV bindV caseOptV caseSumV
  e2eInitiatorEntryTy e2eKeyIndStateTy e2ePrincipalEntryTy e2eRespEntryTy e2eSpkBundleEntryTy
  eAny eCaseOpt eCaseSum eFind eLet eMap findMV ieTested isNoneE isSomeE letV mapMV optMapE orE
  stPrin stResp stSess stSpk stepAIface)
open Computational.Proofs.E2E.Dsl.FreshnessSim (boolEqE boolXorE drvWonE finishPrefixClampedC gsB
  gsWin isHonestUncorruptedPeerSomeE isKeyIndInitStillFreshE isSpkRevealedE keyIndInitCorrClauseE
  keyIndPartnerE optPow8EqE testedInitSessionsFreshE)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2ePureOp)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (drvInsts drvSt e2eDrvStateTy miGs)
open Computational.Proofs.E2E.Dsl.PrefixRedHaltedByKind (bhE2ECostBudgetByKind_eq_online_add_roTable
  onlineClampedBudget)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftTy liftVar
  renComp renComp_cost renExpr renExpr_cost wk1Comp wk1Comp_cost)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.OpQuery (Comp.inlR OpQTbl SampQTbl TEmbed guardQ liftC
  liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (e2ePbTake e2eRest modelRawTbl pqxdhRawPost)
open Computational.Proofs.ReductionDsl.OpQueryModelSim (modelE)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_bytes_len)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompMFTable (compSz)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteExtCodeC)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_findML_mem
  gsupp_mapML_mem gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI reSampR2)
open Computational.Proofs.WordRAM.Compile.Templates.BlobEqW (blobEqExtra blobEqExtra_pbytes_le)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampCodeR_XS)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampCodeR)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer (prefixLiftAnsPred
  prefixLiftQueryCode_XQ_pow8_all wordBaseTD_pow17_le_all)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (activeAnsPred
  compFullEMFInst compFullEMFInst_opTableOKSize dynX_eq_activeAnsPred exactX_eq_activeAnsPred
  gsuppFiniteAll_activeAnsPred prefixLiftAnsPred_active_finite sitesOK_iff_activeAnsPred)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  haltedPurePrefixRed2Sat haltedPurePrefixRed2Sat_queriesIn_active withCodec2Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (PrefixLiftQueryCodecSpec)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedQueryCodecInst (hwFour
  prefixLiftQueryCodecSpecInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs (Bundle32OkProp
  haltedPurePrefixRed2Guarded)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseSem (PrefixCanonicalInv)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (PrefixExecSigmaTy)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (e2eActiveTag hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (e2eSessionReSampFn
  e2eSessionTargetIfaceR liftPureRed2 prefixLiftIface prefixSampCode)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (IsInlOp compUnInl)

/-! ## §1. `Bundle32OkProp` & Semantic State Invariants -/

private theorem bundle32_iff_aux (b : PreKeyBundleInput) :
    (b.ikB.length = 32 ∧ b.spkB.length = 32 ∧ ∀ x ∈ b.opkB?, x.2.length = 32) ↔
      b.ikB.length = 32 ∧ b.spkB.length = 32 ∧
        (∀ id pk, b.opkB? = some (id, pk) → pk.length = 32) :=
  ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun id pk h => h3 (id, pk) (Option.mem_def.2 h)⟩,
   fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun ⟨id, pk⟩ h => h3 id pk (Option.mem_def.1 h)⟩⟩

theorem bundle32OkProp_initiateOPK_iff {S : Setup} {ℓ : ℕ} (u : Fin S.N_id)
    (i : Fin S.N_send_opk) (b : PreKeyBundleInput) :
    Bundle32OkProp (ℓ := ℓ) (.inl (.inl (.initiateOPK u i b))) ↔
      b.ikB.length = 32 ∧ b.spkB.length = 32 ∧
        (∀ id pk, b.opkB? = some (id, pk) → pk.length = 32) :=
  bundle32_iff_aux b

theorem bundle32OkProp_initiateNoOPK_iff {S : Setup} {ℓ : ℕ} (u : Fin S.N_id)
    (i : Fin S.N_send_no_opk) (b : PreKeyBundleInput) :
    Bundle32OkProp (ℓ := ℓ) (.inl (.inl (.initiateNoOPK u i b))) ↔
      b.ikB.length = 32 ∧ b.spkB.length = 32 ∧
        (∀ id pk, b.opkB? = some (id, pk) → pk.length = 32) :=
  bundle32_iff_aux b

/-- Tuple-level `hdrT` byte-length bound (`ikAPk ≤ 32`, `ekAPk ≤ 32`, `kemCt ≤ 1568`). -/
@[expose] def HdrShort {ℓ : ℕ} {Pt : Type} (h : (hdrT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  h.1.length ≤ 32 ∧ h.2.1.length ≤ 32 ∧ h.2.2.2.2.2.length ≤ 1568

/-- Tuple-level `drKeyT` byte-length bound (`rk ≤ 32`, `ck ≤ 32`, `pqrk ≤ 32`). -/
@[expose] def DrKeyShort {ℓ : ℕ} {Pt : Type} (dk : (drKeyT (ℓ := ℓ) (Pt := Pt)).denote) : Prop :=
  dk.1.length ≤ 32 ∧ dk.2.1.length ≤ 32 ∧ dk.2.2.length ≤ 32

/-- Initiator-entry short-key predicate for `stSess`. -/
@[expose] def InitEntryShort {S : Setup} {ℓ : ℕ} {Pt : Type}
    (ie : (liftTy (Pt := Pt) (e2eInitiatorEntryTy ℓ S)).denote) : Prop :=
  ie.2.2.1.length ≤ 32 ∧ ie.2.2.2.1.length ≤ 32 ∧ (∀ pk ∈ ie.2.2.2.2.1, pk.length ≤ 32) ∧
  ie.2.2.2.2.2.2.2.2.2.1.length ≤ 32 ∧
  DrKeyShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  DrKeyShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.2.1 ∧
  HdrShort (ℓ := ℓ) (Pt := Pt) ie.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- Responder-entry short-key predicate for `stResp`. -/
@[expose] def RespEntryShort {S : Setup} {ℓ : ℕ} {Pt : Type}
    (re : (liftTy (Pt := Pt) (e2eRespEntryTy ℓ S)).denote) : Prop :=
  re.2.1.length ≤ 32 ∧ re.2.2.1.length ≤ 32 ∧ (∀ pk ∈ re.2.2.2.1, pk.length ≤ 32) ∧
  re.2.2.2.2.1.length ≤ 1568 ∧
  (re.2.2.2.2.2.1.1.length ≤ 32 ∧ re.2.2.2.2.2.1.2.1.length ≤ 32) ∧
  DrKeyShort (ℓ := ℓ) (Pt := Pt) re.2.2.2.2.2.2.2.1 ∧
  DrKeyShort (ℓ := ℓ) (Pt := Pt) re.2.2.2.2.2.2.2.2.1

/-- Runtime short-key and mirror-table width invariant complementing `PrefixCanonicalInv`. -/
structure PrefixShortKeysInv {S : Setup} {ℓ : ℕ} {Pt : Type}
    (s0 : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop where
  mbPrins_short : ∀ e ∈ s0.1.1.1, e.2.length ≤ 32
  mbBundles_short : ∀ e ∈ s0.1.1.2.1, e.2.1.length ≤ 32 ∧ e.2.2.length ≤ 1568
  mbOpks_short : ∀ e ∈ s0.1.1.2.2.1, e.2.length ≤ 32
  mbSends_short : ∀ e ∈ s0.1.1.2.2.2,
    e.2.1.1.length ≤ 32 ∧ e.2.1.2.2.1.length ≤ 32 ∧
    (∀ opk ∈ e.2.1.2.2.2.2.1, opk.2.length ≤ 32) ∧ HdrShort (ℓ := ℓ) (Pt := Pt) e.2.2
  insts_hdr_short : ∀ d ∈ s0.1.2.2.2.1, HdrShort (ℓ := ℓ) (Pt := Pt) d.2.1
  stPrin_signPk : ∀ e ∈ s0.1.2.2.2.2.2.1.2.1, e.2.2.2.2.1.length ≤ 32
  stSpk_extra : ∀ e ∈ s0.1.2.2.2.2.2.1.2.2.1,
    e.2.2.2.1.length ≤ 64 ∧ e.2.2.2.2.1.length ≤ 3168 ∧
    e.2.2.2.2.2.1.length ≤ 1568 ∧ e.2.2.2.2.2.2.1.length ≤ 64
  stOpk_sk : ∀ e ∈ s0.1.2.2.2.2.2.1.2.2.2.1, e.2.1.length ≤ 32
  stSess_short : ∀ ie ∈ s0.1.2.2.2.2.2.1.2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie
  stResp_short : ∀ re ∈ s0.1.2.2.2.2.2.1.2.2.2.2.2.1, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re
  stSeen_short : ∀ ke ∈ s0.1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1, ke.2.2.2.length ≤ 32
  stAdv_sk : ∀ ae ∈ s0.1.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2, ae.1.length ≤ 32

/-- Combined Track-A + Track-B state invariant (`PrefixCanonicalInv ∧ PrefixShortKeysInv`). -/
@[expose] def PrefixTrackAInv (S : Setup) (ℓ : ℕ) (b : QueryBudget) (qStart : ℕ) {Pt : Type}
    (s0 : (PrefixExecSigmaTy S ℓ Pt).denote) : Prop :=
  PrefixCanonicalInv S ℓ b qStart s0 ∧ PrefixShortKeysInv s0

/-! ## §2. Tight `blobEqExtra` Site Table (`tightSiteD`) & Unconditional `exactX ≤ dynX` -/

/-- Tight pure-op weight bounding `(compFullEMFInst ℓ Pt w hWin).opX`. -/
@[expose] def tightPureOpW (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) :
    (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → ℕ
  | .bytesEq _ _, (x, y) | .pbytesEq _ _, (x, y) =>
      blobEqExtra w (BitCodec.encode x).length (BitCodec.encode y).length
  | .parsePreKeyWire, bs =>
      Computational.Proofs.WordRAM.Compile.InlineParsePreKey.parsePreKeyX bs.length
  | .partneredInnerBytes, (_, (_, (_, bs))) =>
      Computational.Proofs.WordRAM.Compile.InlinePartneredInner.partX bs.length
  | .checkShortCiphertext, _ => 37
  | o, x => 1600 * (atomicPureOps ℓ Pt).cost o + 1600 * compSz ℓ Pt w o x

/-- Tight `SiteD` on `prefixLiftIface` using `tightPureOpW`. -/
@[expose] def tightSiteD (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] (w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    {capS : ℕ} (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS) :
    SiteD (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w hw0) where
  f := tightPureOpW ℓ Pt w
  s := fun _ _ => 6
  q := fun g x => qcs.qc.XQ g x + 6

private theorem compFullEMFInst_opX_le_tightPureOpW (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] (w : ℕ) (hWin : RAMWordWindow w) (o : AtomicPureOp)
    (x : ((atomicPureOps ℓ Pt).dom o).denote) :
    (compFullEMFInst ℓ Pt w hWin).opX o x ≤ tightPureOpW ℓ Pt w o x := by
  cases o <;> try exact compFullEMFInst_opTableOKSize ℓ Pt w hWin _ trivial x
  all_goals exact le_rfl

theorem exactX_le_dynX_tight {ℓ : ℕ} (qep w n : ℕ)
    {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)) Γ t)
    (hU : QueriesIn e2eActiveTag cm) (ρ : Env Γ) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    exactX qcs.A (compFullEMFInst ℓ Pt w hWin)
      (concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc) cm ρ ≤
    dynX qcs.A (tightSiteD ℓ Pt w MP (hwPos hWin) qcs) cm ρ := by
  intro qcs
  let E := compFullEMFInst ℓ Pt w hWin
  let EC : ExtCodeC (atomicPureOps ℓ Pt) (prefixLiftIface ℓ Pt MP w (hwPos hWin)) :=
    concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
  let W := tightSiteD ℓ Pt w MP (hwPos hWin) qcs
  have hFin := prefixLiftAnsPred_active_finite (capM := 9 * ℓ + 2 ^ 23)
    (capS := sessionIOBound ℓ qep n) hLaw MP (hwPos hWin)
  rw [exactX_eq_activeAnsPred qcs.A E EC cm ρ hU, dynX_eq_activeAnsPred qcs.A W cm ρ hU]
  refine exactX_le_dynX (activeAnsPred e2eActiveTag qcs.A) E EC W
    (gsuppFiniteAll_activeAnsPred hFin) (fun _ _ => True)
    (fun e ρ' _ => ExprCalls.imp
      (fun o x _ => compFullEMFInst_opX_le_tightPureOpW ℓ Pt w hWin o x)
      e ρ' (exprCalls_true_all e ρ'))
    (fun s' _ e ρ' _ => by
      change (prefixSampCode ℓ Pt MP w (hwPos hWin)).XS s' (e.eval ρ') + 6 ≤ 6
      dsimp only [prefixSampCode, atomicSampCodeR]
      rw [unifSampCodeR_XS (atomicBaseRand ℓ Pt w (hwPos hWin)) rfl])
    (fun _ _ _ _ _ => le_rfl)
    cm ρ ((sitesOK_iff_activeAnsPred qcs.A (fun _ _ => True) cm ρ hU).1 (sitesOK_true_all _ cm ρ))

/-! ## §3A. `liftPureRed2` Transport & Unified `ESpec` / `CSpec` Hoare-`dynX` Combinators -/

abbrev siteDInl := @AutoCompHaltedPrefixDynXCoreBase.siteDInl
abbrev siteDInlR := @AutoCompHaltedPrefixDynXCoreBase.siteDInlR

@[expose] def siteDPureE2E {ℓ : ℕ} {Pt : Type} {P : Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (W : SiteD (atomicPureOps ℓ Pt) I) : SiteD (atomicE2EOps ℓ P C K decT encT) I :=
  siteDInl (siteDInl W)

section LiftSiteD
variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]

@[expose] def tightLiftSiteD0 (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS) :
    SiteD (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
      (withOpQ (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl (e2eSessionTargetIfaceR ℓ Pt w hw0))) :=
  siteDInlR _ (e2eRest ℓ Pt (SessG ℓ)) (siteDPureE2E (tightSiteD ℓ Pt w MP hw0 qcs))

theorem dynX_compUnInl2_inlR (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) (e2eSessionTargetIfaceR ℓ Pt w hw0) Γ t)
    (ρ : Env Γ)
    {hA : CompOps IsInlOp (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) c))}
    {hB : CompOps IsInlOp (compUnInl (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
      (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
        (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) c)) hA)} :
    dynX qcs.A (tightSiteD ℓ Pt w MP hw0 qcs)
      (compUnInl (compUnInl (Comp.inlR _ (e2eRest ℓ Pt (SessG ℓ))
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) c)) hA) hB) ρ =
      dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP hw0 qcs)
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ))
          (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) c) ρ :=
  (dynX_compUnInl _ _ _ _ ρ).trans ((dynX_compUnInl _ _ _ _ ρ).trans (dynX_inlR _ _ _ _ _ ρ))

section LiftRed2Phases
variable (S : Setup) (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w) {capS : ℕ}
  (qcs : PrefixLiftQueryCodecSpec ℓ MP w hw0 capS)
  (R₀ : TwoStageCostedReduction (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    (e2eSessionTargetIface ℓ Pt) (BhG S ℓ) (e2eTargetGameCodec S ℓ Pt) .unit .unit .bool
    (prefixCtxT (ℓ := ℓ) (Pt := Pt)) .bool .bool)

theorem dynX_liftPureRed2_handlePre
    (ρ : Env [(liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))).σ,
      (e2eTargetGameCodecSat S ℓ Pt w).Q]) :
    dynX qcs.A (tightSiteD ℓ Pt w MP hw0 qcs)
      (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))).handlePre ρ =
      dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP hw0 qcs)
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R₀.handlePre)) ρ :=
  dynX_compUnInl2_inlR ℓ w MP hw0 qcs _ ρ

theorem dynX_liftPureRed2_handlePost
    (ρ : Env [(liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))).σ,
      (e2eTargetGameCodecSat S ℓ Pt w).Q]) :
    dynX qcs.A (tightSiteD ℓ Pt w MP hw0 qcs)
      (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))).handlePost ρ =
      dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP hw0 qcs)
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R₀.handlePost)) ρ :=
  dynX_compUnInl2_inlR ℓ w MP hw0 qcs _ ρ

private theorem dynX_liftPureRed2_finish
    (ρ : Env [(liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))).σ, .bool, .bool]) :
    dynX qcs.A (tightSiteD ℓ Pt w MP hw0 qcs)
      (liftPureRed2 MP (withCodec2Sat w (reSampR2 (e2eSessionReSampFn ℓ Pt w hw0) R₀))).finish ρ =
      dynX (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP hw0 qcs)
        (liftC (e2eSessionTargetIfaceR ℓ Pt w hw0) (modelE ℓ Pt (SessG ℓ)) (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
          (reSampC (e2eSessionReSampFn ℓ Pt w hw0) R₀.finish)) ρ :=
  dynX_compUnInl2_inlR ℓ w MP hw0 qcs _ ρ

end LiftRed2Phases
end LiftSiteD

/-! ### Generic `ESpec` and `CSpec` Hoare + `dynX` Combinators -/

theorem liftE_eq_ret_of_qFree {S₀ : Sig} {O : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (h : qFree tbl e = true) :
    liftE I E tbl stbl e = .ret e := liftE_of_qFree I E tbl stbl e h

section WSpecSec
variable {S₀ : Sig} {O : Ops S₀} {ι : Type} {T : OracleSpec ι} {I : Iface S₀ T}

/-- Combined `(gsupp ⊆ Q) ∧ (dynX ≤ B)` Hoare bound on a compiled `Comp`. -/
@[expose] def WSpec (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (cm : Comp O I Γ t) (ρ : Env Γ) (Q : t.denote → Prop) (B : ℕ) : Prop :=
  (∀ y ∈ gsupp I A (wireEval cm ρ), Q y) ∧ dynX A W cm ρ ≤ B

variable {A : AnsPred I} {W : SiteD O I}

theorem WSpec.mono {Γ : List (Ty S₀)} {t : Ty S₀} {cm : Comp O I Γ t} {ρ : Env Γ}
    {Q Q' : t.denote → Prop} {B B' : ℕ} (h : WSpec A W cm ρ Q B)
    (hQ : ∀ y, Q y → Q' y) (hB : B ≤ B') : WSpec A W cm ρ Q' B' :=
  ⟨fun y hy => hQ y (h.1 y hy), h.2.trans hB⟩

private theorem wspec_ret_pure (A : AnsPred I) (W : SiteD O I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O Γ t) (ρ : Env Γ) {Q : t.denote → Prop} {B : ℕ}
    (hQ : Q (e.eval ρ)) (hW : exprWork W.f e ρ ≤ B) : WSpec A W (.ret e) ρ Q B :=
  ⟨fun _ hy => by cases mem_gsupp_pure hy; exact hQ, hW⟩

private theorem wspec_bind {Γ : List (Ty S₀)} {a b : Ty S₀} {c : Comp O I Γ a}
    {k : Comp O I (a :: Γ) b} {ρ : Env Γ} {Qa : a.denote → Prop} {Q : b.denote → Prop} {Bc Bk : ℕ}
    (hc : WSpec A W c ρ Qa Bc) (hk : ∀ x, Qa x → WSpec A W k (.cons x ρ) Q Bk) :
    WSpec A W (.bind c k) ρ Q (Bc + Bk) :=
  ⟨fun y hy => let ⟨x, hx, hy'⟩ := mem_gsupp_bind hy; (hk x (hc.1 x hx)).1 y hy',
   Nat.add_le_add hc.2 (csSup_le' fun _ ⟨x, hx, h⟩ => h ▸ (hk x (hc.1 x hx)).2)⟩

private theorem wspec_renameM {Γ Δ : List (Ty S₀)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S₀}
    (c : Comp O I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v)
    {Q : t.denote → Prop} {B : ℕ} (hc : WSpec A W c ρ₁ Q B) : WSpec A W (c.renameM ξ) ρ₂ Q B :=
  ⟨fun y hy => by rw [wireEval_renameM c hξ] at hy; exact hc.1 y hy,
   by rw [dynX_renameM A W c hξ]; exact hc.2⟩

private theorem wspec_liftRen {Γ : List (Ty S₀)} {a b t : Ty S₀} (c : Comp O I (a :: Γ) t)
    (x : a.denote) (y : b.denote) (ρ : Env Γ) {Q : t.denote → Prop} {B : ℕ}
    (hc : WSpec A W c (.cons x ρ) Q B) :
    WSpec A W (c.renameM (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (z : Var Γ _) => z.succ)))
      (.cons x (.cons y ρ)) Q B :=
  wspec_renameM c (fun _ w0 => by cases w0 <;> rfl) hc

private theorem wspec_wk1 {Γ : List (Ty S₀)} {a t : Ty S₀} {c : Comp O I Γ t} {ρ : Env Γ}
    {x : a.denote} {Q : t.denote → Prop} {B : ℕ} (hc : WSpec A W c ρ Q B) :
    WSpec A W c.wk1 (.cons x ρ) Q B :=
  ⟨fun y hy => by rw [wireEval_wk1] at hy; exact hc.1 y hy, by rw [dynX_wk1]; exact hc.2⟩

end WSpecSec

/-- Hoare + `dynX` specification for `liftE I E tbl stbl e` at `ρ`. -/
@[expose] def ESpec {S₀ : Sig} {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))
    {Γ : List (Ty S₀)} {t : Ty S₀} (e : Expr O Γ t) (ρ : Env Γ)
    (Q : t.denote → Prop) (B : ℕ) : Prop :=
  WSpec A W (liftE I E tbl stbl e) ρ Q B

/-- Hoare + `dynX` specification for `liftC I E tbl stbl c` at `ρ`. -/
@[expose] def CSpec {S₀ : Sig} {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S₀ T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (A : AnsPred (withOpQ I E tbl stbl)) (W : SiteD O (withOpQ I E tbl stbl))
    {Γ : List (Ty S₀)} {t : Ty S₀} (c : Comp O I Γ t) (ρ : Env Γ)
    (Q : t.denote → Prop) (B : ℕ) : Prop :=
  WSpec A W (liftC I E tbl stbl c) ρ Q B

theorem loopX_le_mul_of_mem {α : Type} (K : ℕ) (xs : List α) (f : α → ℕ) (B : ℕ)
    (h : ∀ x ∈ xs.take K, f x ≤ B) : loopX K xs f ≤ K * B := by
  unfold loopX
  have h1 : ((xs.take K).map f).sum ≤ (xs.take K).length * B := by
    simpa [List.length_map] using List.sum_le_length_nsmul ((xs.take K).map f) B
      (fun y hy => let ⟨x, hx, he⟩ := List.mem_map.1 hy; he ▸ h x hx)
  exact h1.trans (Nat.mul_le_mul_right B (List.length_take_le K xs))

section ESpecComb
variable {S₀ : Sig} {O : Ops S₀} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S₀ T} {E : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'}
  {A : AnsPred (withOpQ I E tbl stbl)} {W : SiteD O (withOpQ I E tbl stbl)}
  {Γ : List (Ty S₀)} {a b t t₁ t₂ : Ty S₀} {B B' B₁ B₂ Ba Bb Bc Bd Be Bf Bk Bl Bn Bo Bp Bq Br Bs : ℕ}

local notation "ES" => ESpec I E tbl stbl A W
local notation "CS" => CSpec I E tbl stbl A W
local notation "Tr" => (fun _ => True)

private theorem espec_qf_elim {e : Expr O Γ t} {ρ : Env Γ} {Q : t.denote → Prop}
    (h : ES e ρ Q B) (hqf : qFree tbl e = true) : Q (e.eval ρ) ∧ exprWork W.f e ρ ≤ B := by
  unfold ESpec at h; rw [liftE_eq_ret_of_qFree I E tbl stbl e hqf] at h
  exact ⟨h.1 _ (by simp [wireEval, gsupp]), h.2⟩

theorem espec_qFree (e : Expr O Γ t) (ρ : Env Γ) {Q : t.denote → Prop}
    (hqf : qFree tbl e = true) (hQ : Q (e.eval ρ)) (hW : exprWork W.f e ρ ≤ B) : ES e ρ Q B := by
  unfold ESpec; rw [liftE_eq_ret_of_qFree I E tbl stbl e hqf]; exact wspec_ret_pure A W e ρ hQ hW

private theorem wspec_qFree_split {e : Expr O Γ a} {ρ : Env Γ} {Qe : a.denote → Prop}
    {Q : t.denote → Prop} {cQ : Comp O (withOpQ I E tbl stbl) Γ t}
    {cN : Comp O (withOpQ I E tbl stbl) (a :: Γ) t} (he : ES e ρ Qe Be)
    (hQ : Qe (e.eval ρ) → exprWork W.f e ρ ≤ Be → WSpec A W cQ ρ Q (Be + B))
    (hN : ∀ v, Qe v → WSpec A W cN (.cons v ρ) Q B) :
    WSpec A W (if qFree tbl e = true then cQ else .bind (liftE I E tbl stbl e) cN) ρ Q (Be + B) := by
  split_ifs with hqf
  · obtain ⟨hQe, hWe⟩ := espec_qf_elim he hqf; exact hQ hQe hWe
  · exact wspec_bind he hN

private theorem espec_guardQ_unary {e₀ : Expr O Γ a}
    (mk : ∀ {Δ}, Expr O Δ a → Expr O Δ t) (f : a.denote → t.denote)
    (hmk_qf : qFree tbl (mk (Δ := Γ) e₀) = qFree tbl e₀)
    (hmk_ev : ∀ {Δ} (u : Expr O Δ a) (σ : Env Δ), (mk u).eval σ = f (u.eval σ))
    (hmk_wk : ∀ {Δ} (u : Expr O Δ a) (σ : Env Δ), exprWork W.f (mk u) σ = exprWork W.f u σ)
    {ρ : Env Γ} {Qa : a.denote → Prop} {Q : t.denote → Prop}
    (ha : ES e₀ ρ Qa B) (hQ : ∀ x, Qa x → Q (f x)) :
    WSpec A W (guardQ tbl (mk e₀) (.bind (liftE I E tbl stbl e₀) (.ret (mk (.var .zero))))) ρ Q B := by
  dsimp only [guardQ]; split_ifs with hqf
  · obtain ⟨hQa, hWa⟩ := espec_qf_elim ha (hmk_qf.symm.trans hqf)
    exact wspec_ret_pure A W (mk e₀) ρ (by rw [hmk_ev]; exact hQ _ hQa) ((hmk_wk e₀ ρ).le.trans hWa)
  · exact WSpec.mono (wspec_bind (Bk := 0) ha fun x hx => wspec_ret_pure A W (mk (.var .zero))
      (.cons x ρ) (by rw [hmk_ev]; exact hQ x hx) (by rw [hmk_wk]; exact le_rfl))
      (fun _ h => h) (Nat.add_zero B).le

theorem espec_not {a : Expr O Γ .bool} {ρ : Env Γ} {Qa Q : Bool → Prop}
    (ha : ES a ρ Qa B) (hQ : ∀ x, Qa x → Q (!x)) : ES (.not a) ρ Q B :=
  espec_guardQ_unary (fun u => .not u) (!·) rfl (fun _ _ => rfl) (fun _ _ => rfl) ha hQ

theorem espec_snd {a : Expr O Γ (.prod t₁ t₂)} {ρ : Env Γ}
    {Qa : (Ty.prod t₁ t₂).denote → Prop} {Q : t₂.denote → Prop}
    (ha : ES a ρ Qa B) (hQ : ∀ x, Qa x → Q x.2) : ES (.snd a) ρ Q B :=
  espec_guardQ_unary (fun u => .snd u) Prod.snd rfl (fun _ _ => rfl) (fun _ _ => rfl) ha hQ

theorem espec_guardQ_binary {e₁ : Expr O Γ t₁} {e₂ : Expr O Γ t₂}
    (mk : ∀ {Δ}, Expr O Δ t₁ → Expr O Δ t₂ → Expr O Δ t) (f : t₁.denote → t₂.denote → t.denote)
    (hmk_qf : qFree tbl (mk (Δ := Γ) e₁ e₂) = (qFree tbl e₁ && qFree tbl e₂))
    (hmk_ev : ∀ {Δ} (u : Expr O Δ t₁) (v : Expr O Δ t₂) (σ : Env Δ), (mk u v).eval σ = f (u.eval σ) (v.eval σ))
    (hmk_wk : ∀ {Δ} (u : Expr O Δ t₁) (v : Expr O Δ t₂) (σ : Env Δ),
      exprWork W.f (mk u v) σ = exprWork W.f u σ + exprWork W.f v σ)
    {ρ : Env Γ} {Q₁ : t₁.denote → Prop} {Q₂ : t₂.denote → Prop} {Q : t.denote → Prop}
    (h₁ : ES e₁ ρ Q₁ B₁) (h₂ : ES e₂ ρ Q₂ B₂) (hQ : ∀ x y, Q₁ x → Q₂ y → Q (f x y)) :
    WSpec A W (guardQ tbl (mk e₁ e₂) (.bind (liftE I E tbl stbl e₁)
      (.bind (liftE I E tbl stbl e₂).wk1 (.ret (mk (.var (.succ .zero)) (.var .zero)))))) ρ Q (B₁ + B₂) := by
  dsimp only [guardQ]; split_ifs with hqf
  · obtain ⟨hqf₁, hqf₂⟩ := Bool.and_eq_true_iff.1 (hmk_qf.symm.trans hqf)
    obtain ⟨hQ₁, hW₁⟩ := espec_qf_elim h₁ hqf₁; obtain ⟨hQ₂, hW₂⟩ := espec_qf_elim h₂ hqf₂
    exact wspec_ret_pure A W (mk e₁ e₂) ρ (by rw [hmk_ev]; exact hQ _ _ hQ₁ hQ₂)
      (by rw [hmk_wk]; exact Nat.add_le_add hW₁ hW₂)
  · refine wspec_bind h₁ fun x hx => WSpec.mono (wspec_bind (Bk := 0) (wspec_wk1 h₂) fun y hy =>
      wspec_ret_pure A W (mk (.var (.succ .zero)) (.var .zero)) (.cons y (.cons x ρ))
        (by rw [hmk_ev]; exact hQ x y hx hy) (by rw [hmk_wk]; exact le_rfl)) (fun _ h => h) (Nat.add_zero B₂).le

theorem espec_pair {a : Expr O Γ t₁} {b : Expr O Γ t₂} {ρ : Env Γ}
    {Q₁ : t₁.denote → Prop} {Q₂ : t₂.denote → Prop} {Q : (Ty.prod t₁ t₂).denote → Prop}
    (ha : ES a ρ Q₁ B₁) (hb : ES b ρ Q₂ B₂) (hQ : ∀ x y, Q₁ x → Q₂ y → Q (x, y)) :
    ES (.pair a b) ρ Q (B₁ + B₂) :=
  espec_guardQ_binary (fun u v => .pair u v) Prod.mk rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) ha hb hQ

theorem espec_and {a b : Expr O Γ .bool} {ρ : Env Γ} {Q₁ Q₂ Q : Bool → Prop}
    (ha : ES a ρ Q₁ B₁) (hb : ES b ρ Q₂ B₂) (hQ : ∀ x y, Q₁ x → Q₂ y → Q (x && y)) :
    ES (.and a b) ρ Q (B₁ + B₂) :=
  espec_guardQ_binary (fun u v => .and u v) (· && ·) rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) ha hb hQ

theorem espec_cons {a : Expr O Γ t} {b : Expr O Γ (.list t)} {ρ : Env Γ}
    {Q₁ : t.denote → Prop} {Q₂ Q : List t.denote → Prop}
    (ha : ES a ρ Q₁ B₁) (hb : ES b ρ Q₂ B₂) (hQ : ∀ x xs, Q₁ x → Q₂ xs → Q (x :: xs)) :
    ES (.cons a b) ρ Q (B₁ + B₂) :=
  espec_guardQ_binary (fun u v => .cons u v) List.cons rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) ha hb hQ

theorem espec_letE {x : Expr O Γ a} {b : Expr O (a :: Γ) t} {ρ : Env Γ}
    {Qx : a.denote → Prop} {Q : t.denote → Prop} {Bx Bb : ℕ}
    (hx : ES x ρ Qx Bx) (hb : ∀ v, Qx v → ES b (.cons v ρ) Q Bb) : ES (.letE x b) ρ Q (Bx + Bb) := by
  dsimp only [ESpec, liftE, guardQ]; split_ifs with hqf
  · simp only [qFree, Bool.and_eq_true] at hqf
    obtain ⟨hQx, hWx⟩ := espec_qf_elim hx hqf.1; obtain ⟨hQb, hWb⟩ := espec_qf_elim (hb _ hQx) hqf.2
    exact wspec_ret_pure A W (.letE x b) ρ hQb (Nat.add_le_add hWx hWb)
  · exact wspec_bind hx hb

private theorem wspec_ite_v0 {c d : Comp O (withOpQ I E tbl stbl) Γ t} {ρ : Env Γ}
    {Q : t.denote → Prop} (vc : Bool) (h : if vc = true then WSpec A W c ρ Q B else WSpec A W d ρ Q B) :
    WSpec A W (.ite (.var .zero) c.wk1 d.wk1) (.cons vc ρ) Q B := by
  cases vc <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · exact ⟨fun y hy => by simp only [wireEval, Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte, wireEval_wk1] at hy; exact h.1 y hy,
      by simp only [dynX, exprWork, Expr.eval, Env.get, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, dynX_wk1]; exact h.2⟩
  · exact ⟨fun y hy => by simp only [wireEval, Expr.eval, Env.get, ↓reduceIte, wireEval_wk1] at hy; exact h.1 y hy,
      by simp only [dynX, exprWork, Expr.eval, Env.get, ↓reduceIte, Nat.zero_add, dynX_wk1]; exact h.2⟩

private theorem wspec_caseOpt_v0 {n : Comp O (withOpQ I E tbl stbl) Γ t}
    {s : Comp O (withOpQ I E tbl stbl) (a :: Γ) t} {ρ : Env Γ} {Q : t.denote → Prop}
    (ve : Option a.denote) (hn : ve = none → WSpec A W n ρ Q B)
    (hs : ∀ v, ve = some v → WSpec A W s (.cons v ρ) Q B) :
    WSpec A W (.caseOpt (.var .zero) n.wk1
      (s.renameM (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (z : Var Γ _) => z.succ)))) (.cons ve ρ) Q B := by
  rcases ve with _ | v
  · exact ⟨fun y hy => by simp only [wireEval, Expr.eval, Env.get, wireEval_wk1] at hy; exact (hn rfl).1 y hy,
      by simp only [dynX, exprWork, Expr.eval, Env.get, Option.elim, Nat.zero_add, dynX_wk1]; exact (hn rfl).2⟩
  · have hsr := wspec_liftRen (b := .opt a) s v (some v) ρ (hs v rfl)
    exact ⟨fun y hy => by simp only [wireEval, Expr.eval, Env.get] at hy; exact hsr.1 y hy,
      by simp only [dynX, exprWork, Expr.eval, Env.get, Option.elim, Nat.zero_add]; exact hsr.2⟩

private theorem wspec_caseSum_v0 {l : Comp O (withOpQ I E tbl stbl) (t₁ :: Γ) t}
    {r : Comp O (withOpQ I E tbl stbl) (t₂ :: Γ) t} {ρ : Env Γ} {Q : t.denote → Prop}
    (ve : t₁.denote ⊕ t₂.denote)
    (hl : ∀ u, ve = .inl u → WSpec A W l (.cons u ρ) Q B)
    (hr : ∀ v, ve = .inr v → WSpec A W r (.cons v ρ) Q B) :
    WSpec A W (.caseSum (.var .zero)
      (l.renameM (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (z : Var Γ _) => z.succ)))
      (r.renameM (_root_.ReductionDsl.liftRen (fun ⦃_⦄ (z : Var Γ _) => z.succ)))) (.cons ve ρ) Q B := by
  rcases ve with u | v
  · have hlr := wspec_liftRen (b := .sum t₁ t₂) l u (.inl u) ρ (hl u rfl)
    exact ⟨fun y hy => by simp only [wireEval, Expr.eval, Env.get] at hy; exact hlr.1 y hy,
      by simp only [dynX, exprWork, Expr.eval, Env.get, Sum.elim_inl, Nat.zero_add]; exact hlr.2⟩
  · have hrr := wspec_liftRen (b := .sum t₁ t₂) r v (.inr v) ρ (hr v rfl)
    exact ⟨fun y hy => by simp only [wireEval, Expr.eval, Env.get] at hy; exact hrr.1 y hy,
      by simp only [dynX, exprWork, Expr.eval, Env.get, Sum.elim_inr, Nat.zero_add]; exact hrr.2⟩

theorem espec_ite {c : Expr O Γ .bool} {a b : Expr O Γ t} {ρ : Env Γ}
    {Qc : Bool → Prop} {Qa Qb Q : t.denote → Prop}
    (hc : ES c ρ Qc Bc) (ha : ES a ρ Qa Ba) (hb : ES b ρ Qb Bb)
    (hQt : Qc true → ∀ v, Qa v → Q v) (hQf : Qc false → ∀ v, Qb v → Q v) :
    ES (.ite c a b) ρ Q (Bc + max Ba Bb) := by
  dsimp only [ESpec, liftE, guardQ]; split_ifs with hqf
  · simp only [qFree, Bool.and_eq_true] at hqf
    obtain ⟨hQc, hWc⟩ := espec_qf_elim hc hqf.1.1
    obtain ⟨hQa, hWa⟩ := espec_qf_elim ha hqf.1.2; obtain ⟨hQb, hWb⟩ := espec_qf_elim hb hqf.2
    refine wspec_ret_pure A W (.ite c a b) ρ ?_ (Nat.add_le_add hWc (max_le_max hWa hWb))
    dsimp only [Expr.eval]; rcases hcev : c.eval ρ with _ | _ <;> rw [hcev] at hQc
    · exact hQf hQc _ hQb
    · exact hQt hQc _ hQa
  · exact wspec_bind hc fun vc hvc => wspec_ite_v0 vc (by
      cases vc
      · exact WSpec.mono hb (hQf hvc) (Nat.le_max_right _ _)
      · exact WSpec.mono ha (hQt hvc) (Nat.le_max_left _ _))

theorem espec_caseOpt {e : Expr O Γ (.opt a)} {n : Expr O Γ t} {s : Expr O (a :: Γ) t}
    {ρ : Env Γ} {Qe : Option a.denote → Prop} {Q : t.denote → Prop}
    (he : ES e ρ Qe Be) (hn : Qe none → ES n ρ Q B)
    (hs : ∀ v, Qe (some v) → ES s (.cons v ρ) Q B) : ES (.caseOpt e n s) ρ Q (Be + B) := by
  dsimp only [ESpec, liftE, guardQ]; split_ifs with hqf
  · simp only [qFree, Bool.and_eq_true] at hqf; obtain ⟨hQe, hWe⟩ := espec_qf_elim he hqf.1.1
    rcases hev : e.eval ρ with _ | v <;> rw [hev] at hQe
    · obtain ⟨hQn, hWn⟩ := espec_qf_elim (hn hQe) hqf.1.2
      exact wspec_ret_pure A W (.caseOpt e n s) ρ (by simp only [Expr.eval, hev]; exact hQn)
        (by simp only [exprWork, hev, Option.elim]; exact Nat.add_le_add hWe hWn)
    · obtain ⟨hQs, hWs⟩ := espec_qf_elim (hs v hQe) hqf.2
      exact wspec_ret_pure A W (.caseOpt e n s) ρ (by simp only [Expr.eval, hev]; exact hQs)
        (by simp only [exprWork, hev, Option.elim]; exact Nat.add_le_add hWe hWs)
  · exact wspec_bind he fun ve hve => wspec_caseOpt_v0 ve (fun h => hn (h ▸ hve)) (fun v h => hs v (h ▸ hve))

private theorem espec_caseSum {e : Expr O Γ (.sum t₁ t₂)} {l : Expr O (t₁ :: Γ) t}
    {r : Expr O (t₂ :: Γ) t} {ρ : Env Γ} {Qe : (t₁.denote ⊕ t₂.denote) → Prop} {Q : t.denote → Prop}
    (he : ES e ρ Qe Be) (hl : ∀ u, Qe (.inl u) → ES l (.cons u ρ) Q B)
    (hr : ∀ v, Qe (.inr v) → ES r (.cons v ρ) Q B) : ES (.caseSum e l r) ρ Q (Be + B) := by
  dsimp only [ESpec, liftE, guardQ]; split_ifs with hqf
  · simp only [qFree, Bool.and_eq_true] at hqf; obtain ⟨hQe, hWe⟩ := espec_qf_elim he hqf.1.1
    rcases hev : e.eval ρ with u | v <;> rw [hev] at hQe
    · obtain ⟨hQl, hWl⟩ := espec_qf_elim (hl u hQe) hqf.1.2
      exact wspec_ret_pure A W (.caseSum e l r) ρ (by simp only [Expr.eval, hev]; exact hQl)
        (by simp only [exprWork, hev, Sum.elim_inl]; exact Nat.add_le_add hWe hWl)
    · obtain ⟨hQr, hWr⟩ := espec_qf_elim (hr v hQe) hqf.2
      exact wspec_ret_pure A W (.caseSum e l r) ρ (by simp only [Expr.eval, hev]; exact hQr)
        (by simp only [exprWork, hev, Sum.elim_inr]; exact Nat.add_le_add hWe hWr)
  · exact wspec_bind he fun ve hve => wspec_caseSum_v0 ve (fun u h => hl u (h ▸ hve)) (fun v h => hr v (h ▸ hve))

private theorem espec_findB (K : ℕ) {l : Expr O Γ (.list a)} {p : Expr O (a :: Γ) .bool}
    {ρ : Env Γ} {Ql : List a.denote → Prop} {Q : Option a.denote → Prop} (hl : ES l ρ Ql Bl)
    (hp : ∀ xs, Ql xs → ∀ x ∈ xs.take K, ES p (.cons x ρ) Tr Bp)
    (hQ : ∀ xs, Ql xs → Q none ∧ ∀ v ∈ xs.take K, Q (some v)) : ES (.findB K l p) ρ Q (Bl + K * Bp) := by
  dsimp only [ESpec, liftE, guardQ]; split_ifs with hqf
  · simp only [qFree, Bool.and_eq_true] at hqf; obtain ⟨hQl, hWl⟩ := espec_qf_elim hl hqf.1
    refine wspec_ret_pure A W (.findB K l p) ρ ?_ (Nat.add_le_add hWl
      (loopX_le_mul_of_mem K (l.eval ρ) _ Bp fun x hx => (espec_qf_elim (hp _ hQl x hx) hqf.2).2))
    dsimp only [Expr.eval]; rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
    · exact (hQ _ hQl).1
    · exact (hQ _ hQl).2 v (List.mem_of_find?_eq_some hf)
  · refine wspec_bind hl fun xs hxs => ⟨fun y hy => ?_, ?_⟩
    · simp only [wireEval, Expr.eval, Env.get] at hy
      rcases y with _ | v
      · exact (hQ xs hxs).1
      · exact (hQ xs hxs).2 v (gsupp_findML_mem A _ (xs.take K) v hy)
    · simp only [dynX, exprWork, Expr.eval, Env.get, Nat.zero_add]
      exact loopX_le_mul_of_mem K xs _ Bp fun x hx => (wspec_liftRen (liftE I E tbl stbl p) x xs ρ (hp xs hxs x hx)).2

theorem espec_anyB (K : ℕ) {l : Expr O Γ (.list a)} {p : Expr O (a :: Γ) .bool}
    {ρ : Env Γ} {Ql : List a.denote → Prop} (hl : ES l ρ Ql Bl)
    (hp : ∀ xs, Ql xs → ∀ x ∈ xs.take K, ES p (.cons x ρ) Tr Bp) : ES (.anyB K l p) ρ Tr (Bl + K * Bp) := by
  dsimp only [ESpec, liftE, guardQ]; split_ifs with hqf
  · simp only [qFree, Bool.and_eq_true] at hqf; obtain ⟨hQl, hWl⟩ := espec_qf_elim hl hqf.1
    exact wspec_ret_pure A W (.anyB K l p) ρ trivial (Nat.add_le_add hWl
      (loopX_le_mul_of_mem K (l.eval ρ) _ Bp fun x hx => (espec_qf_elim (hp _ hQl x hx) hqf.2).2))
  · refine wspec_bind hl fun xs hxs => ⟨fun _ _ => trivial, ?_⟩
    simp only [dynX, exprWork, Expr.eval, Env.get, Nat.zero_add]
    exact loopX_le_mul_of_mem K xs _ Bp fun x hx => (wspec_liftRen (liftE I E tbl stbl p) x xs ρ (hp xs hxs x hx)).2

private theorem espec_mapB (K : ℕ) {l : Expr O Γ (.list a)} {f : Expr O (a :: Γ) b}
    {ρ : Env Γ} {Ql : List a.denote → Prop} {Qf : b.denote → Prop} (hl : ES l ρ Ql Bl)
    (hf : ∀ xs, Ql xs → ∀ x ∈ xs.take K, ES f (.cons x ρ) Qf Bf) :
    ES (.mapB K l f) ρ (fun ys => ys.length ≤ K ∧ ∀ y ∈ ys, Qf y) (Bl + K * Bf) := by
  dsimp only [ESpec, liftE, guardQ]; split_ifs with hqf
  · simp only [qFree, Bool.and_eq_true] at hqf; obtain ⟨hQl, hWl⟩ := espec_qf_elim hl hqf.1
    refine wspec_ret_pure A W (.mapB K l f) ρ ?_ (Nat.add_le_add hWl
      (loopX_le_mul_of_mem K (l.eval ρ) _ Bf fun x hx => (espec_qf_elim (hf _ hQl x hx) hqf.2).2))
    refine ⟨by dsimp only [Expr.eval]; list_solve, fun y hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact (espec_qf_elim (hf _ hQl x hx) hqf.2).1
  · refine wspec_bind hl fun xs hxs => ⟨fun ys hys => ?_, ?_⟩
    · simp only [wireEval, Expr.eval, Env.get] at hys
      obtain ⟨hlen, hmem⟩ := gsupp_mapML_mem A _ (xs.take K) ys hys
      refine ⟨hlen.le.trans (List.length_take_le K xs), fun y hy => ?_⟩
      obtain ⟨x, hx, hyx⟩ := hmem y hy; exact (wspec_liftRen (liftE I E tbl stbl f) x xs ρ (hf xs hxs x hx)).1 y hyx
    · simp only [dynX, exprWork, Expr.eval, Env.get, Nat.zero_add]
      exact loopX_le_mul_of_mem K xs _ Bf fun x hx => (wspec_liftRen (liftE I E tbl stbl f) x xs ρ (hf xs hxs x hx)).2

theorem espec_op_some (o : O.Op) (ho : (tbl o).isSome = true) {a : Expr O Γ (O.dom o)}
    {ρ : Env Γ} {Qa : (O.dom o).denote → Prop} {Q : (O.cod o).denote → Prop}
    (ha : ES a ρ Qa Ba) (hq : ∀ x, Qa x → W.q (.inl ⟨o, ho⟩) x ≤ Bq)
    (hp : ∀ x (r : (((tbl o).get ho).raw).denote), Qa x → A (.inl ⟨o, ho⟩) x r →
      Q (((tbl o).get ho).post.eval (.cons r (.cons x .nil))) ∧
        exprWork W.f ((tbl o).get ho).post (.cons r (.cons x .nil)) ≤ Bp) :
    ES (.op o a) ρ Q (Ba + (Bq + Bp)) := by
  dsimp only [ESpec, liftE]; simp only [ho, ↓reduceDIte]
  refine wspec_bind ha fun x hx => wspec_bind (Qa := fun r => A (.inl ⟨o, ho⟩) x r) (Bc := Bq) (Bk := Bp)
    ⟨fun _ hr => gsupp_query_inr_subset A (.inl ⟨o, ho⟩) x hr,
     by simp only [dynX, exprWork, Expr.eval, Nat.zero_add]; exact hq x hx⟩ fun r hr => ?_
  let r0 : (((tbl o).get ho).raw).denote := r; obtain ⟨hQ, hW⟩ := hp x r0 hx hr
  refine wspec_ret_pure A W (((tbl o).get ho).postE _) (.cons r (.cons x ρ)) ?_ ?_
  · change Q ((Expr.renameM _root_.ReductionDsl.top2Ren ((tbl o).get ho).post).eval (.cons (t := ((tbl o).get ho).raw) r0 (.cons x ρ)))
    rw [Expr.renameM_eval _ (_root_.ReductionDsl.get_top2Ren r0 x ρ)]; exact hQ
  · change exprWork W.f (Expr.renameM _root_.ReductionDsl.top2Ren ((tbl o).get ho).post) (.cons (t := ((tbl o).get ho).raw) r0 (.cons x ρ)) ≤ Bp
    rw [exprWork_renameM _ _ (_root_.ReductionDsl.get_top2Ren r0 x ρ)]; exact hW

private theorem espec_op_none (o : O.Op) (ho : (tbl o).isSome = false) {a : Expr O Γ (O.dom o)}
    {ρ : Env Γ} {Qa : (O.dom o).denote → Prop} {Q : (O.cod o).denote → Prop}
    (ha : ES a ρ Qa Ba) (hop : ∀ x, Qa x → Q (O.eval o x) ∧ W.f o x ≤ Bo) : ES (.op o a) ρ Q (Ba + Bo) := by
  dsimp only [ESpec, liftE]; simp only [ho, Bool.false_eq_true, ↓reduceDIte]
  dsimp only [guardQ]; split_ifs with hqf
  · simp only [qFree, Bool.and_eq_true] at hqf
    obtain ⟨hQa, hWa⟩ := espec_qf_elim ha hqf.2; obtain ⟨hQ, hW⟩ := hop _ hQa
    exact wspec_ret_pure A W (.op o a) ρ hQ (Nat.add_le_add hWa hW)
  · refine wspec_bind ha fun x hx => ?_; obtain ⟨hQ, hW⟩ := hop x hx
    exact wspec_ret_pure A W (.op o (.var .zero)) (.cons x ρ) hQ
      (by simp only [exprWork, Expr.eval, Env.get, Nat.zero_add]; exact hW)

theorem cspec_ret {e : Expr O Γ t} {ρ : Env Γ} {Q : t.denote → Prop} (he : ES e ρ Q B) : CS (.ret e) ρ Q B := he

theorem cspec_bind {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b} {ρ : Env Γ}
    {Qa : a.denote → Prop} {Q : b.denote → Prop}
    (hc : CS c ρ Qa Bc) (hk : ∀ x, Qa x → CS k (.cons x ρ) Q Bk) : CS (.bind c k) ρ Q (Bc + Bk) := wspec_bind hc hk

theorem cspec_ite {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ}
    {Qb : Bool → Prop} {Q : t.denote → Prop}
    (hb : ES b ρ Qb Bb) (hc : Qb true → CS c ρ Q B) (hd : Qb false → CS d ρ Q B) :
    CS (.ite b c d) ρ Q (Bb + B) :=
  wspec_qFree_split hb (fun hQb hWb => by
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [wireEval] at hy; rcases hbev : b.eval ρ with _ | _ <;> simp only [hbev, Bool.false_eq_true, ↓reduceIte] at hQb hy
      · exact (hd hQb).1 y hy
      · exact (hc hQb).1 y hy
    · dsimp only [dynX]; rcases hbev : b.eval ρ with _ | _ <;> simp only [hbev, Bool.false_eq_true, ↓reduceIte] at hQb ⊢
      · exact Nat.add_le_add hWb (hd hQb).2
      · exact Nat.add_le_add hWb (hc hQb).2)
    (fun vb hvb => wspec_ite_v0 vb (by cases vb <;> [exact hd hvb; exact hc hvb]))

private theorem cspec_caseOpt {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {ρ : Env Γ} {Qe : Option a.denote → Prop} {Q : t.denote → Prop}
    (he : ES e ρ Qe Be) (hn : Qe none → CS n ρ Q B) (hs : ∀ v, Qe (some v) → CS s (.cons v ρ) Q B) :
    CS (.caseOpt e n s) ρ Q (Be + B) :=
  wspec_qFree_split he (fun hQe hWe => by
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [wireEval] at hy; rcases hev : e.eval ρ with _ | v <;> simp only [hev] at hQe hy
      · exact (hn hQe).1 y hy
      · exact (hs v hQe).1 y hy
    · dsimp only [dynX]; rcases hev : e.eval ρ with _ | v <;> simp only [hev, Option.elim] at hQe ⊢
      · exact Nat.add_le_add hWe (hn hQe).2
      · exact Nat.add_le_add hWe (hs v hQe).2)
    (fun ve hve => wspec_caseOpt_v0 ve (fun h => hn (h ▸ hve)) (fun v h => hs v (h ▸ hve)))

theorem cspec_caseSum {e : Expr O Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) t} {r : Comp O I (t₂ :: Γ) t}
    {ρ : Env Γ} {Qe : (t₁.denote ⊕ t₂.denote) → Prop} {Q : t.denote → Prop}
    (he : ES e ρ Qe Be) (hl : ∀ u, Qe (.inl u) → CS l (.cons u ρ) Q B)
    (hr : ∀ v, Qe (.inr v) → CS r (.cons v ρ) Q B) : CS (.caseSum e l r) ρ Q (Be + B) :=
  wspec_qFree_split he (fun hQe hWe => by
    refine ⟨fun y hy => ?_, ?_⟩
    · simp only [wireEval] at hy; rcases hev : e.eval ρ with u | v <;> simp only [hev] at hQe hy
      · exact (hl u hQe).1 y hy
      · exact (hr v hQe).1 y hy
    · dsimp only [dynX]; rcases hev : e.eval ρ with u | v <;> simp only [hev, Sum.elim_inl, Sum.elim_inr] at hQe ⊢
      · exact Nat.add_le_add hWe (hl u hQe).2
      · exact Nat.add_le_add hWe (hr v hQe).2)
    (fun ve hve => wspec_caseSum_v0 ve (fun u h => hl u (h ▸ hve)) (fun v h => hr v (h ▸ hve)))

theorem cspec_sample_noStbl {A : AnsPred (withOpQ I E tbl (noStbl I))} {W : SiteD O (withOpQ I E tbl (noStbl I))}
    (s : I.smp.Samp) {e : Expr O Γ (I.smp.sDom s)} {ρ : Env Γ}
    {Qe : (I.smp.sDom s).denote → Prop} {Q : (I.smp.sTy s).denote → Prop}
    (he : ESpec I E tbl (noStbl I) A W e ρ Qe Be)
    (hs : ∀ x, Qe x → W.s s x ≤ Bs ∧ ∀ y ∈ support (I.smp.samp s x), Q y) :
    CSpec I E tbl (noStbl I) A W (.sample s e) ρ Q (Be + Bs) := by
  dsimp only [CSpec, liftC]; rw [dite_eq_right_iff.2 fun h => nomatch h]
  exact wspec_qFree_split he (fun hQe hWe => let ⟨hWs, hQs⟩ := hs _ hQe
      ⟨fun y hy => hQs y (gsupp_coins_subset A _ hy), Nat.add_le_add hWe hWs⟩)
    (fun x hx => let ⟨hWs, hQs⟩ := hs x hx
      ⟨fun y hy => hQs y (gsupp_coins_subset A _ hy), by simp only [dynX, exprWork, Expr.eval, Nat.zero_add]; exact hWs⟩)

theorem cspec_query (g : I.Tag) {e : Expr O Γ (I.dom g)} {ρ : Env Γ}
    {Qe : (I.dom g).denote → Prop} {Q : (I.cod g).denote → Prop} (he : ES e ρ Qe Be)
    (hq : ∀ x, Qe x → W.q (.inr (.inr g)) x ≤ Bq ∧ ∀ y, A (.inr (.inr g)) x y → Q y) :
    CS (.query g e) ρ Q (Be + Bq) :=
  wspec_qFree_split he (fun hQe hWe => let ⟨hWq, hQq⟩ := hq _ hQe
      ⟨fun y hy => hQq y (gsupp_query_inr_subset A (.inr (.inr g)) _ hy), Nat.add_le_add hWe hWq⟩)
    (fun x hx => let ⟨hWq, hQq⟩ := hq x hx
      ⟨fun y hy => hQq y (gsupp_query_inr_subset A (.inr (.inr g)) _ hy),
       by simp only [dynX, exprWork, Expr.eval, Nat.zero_add]; exact hWq⟩)

private theorem cspec_renameM {Γ₁ Γ₂ : List (Ty S₀)} (c : Comp O I Γ₁ t)
    {ξ : ∀ ⦃u⦄, Var Γ₁ u → Var Γ₂ u} {ρ₁ : Env Γ₁} {ρ₂ : Env Γ₂}
    (hξ : ∀ ⦃u⦄ (v : Var Γ₁ u), ρ₂.get (ξ v) = ρ₁.get v) {Q : t.denote → Prop} (h : CS c ρ₁ Q B) :
    CS (c.renameM ξ) ρ₂ Q B := by unfold CSpec at h ⊢; rw [liftC_renameM]; exact wspec_renameM _ hξ h

private theorem cspec_findM (K : ℕ) {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool}
    {ρ : Env Γ} {Ql : List a.denote → Prop} {Q : Option a.denote → Prop} (hl : ES l ρ Ql Bl)
    (hp : ∀ xs, Ql xs → ∀ x ∈ xs.take K, CS p (.cons x ρ) Tr Bp)
    (hQ : ∀ xs, Ql xs → Q none ∧ ∀ v ∈ xs.take K, Q (some v)) : CS (.findM K l p) ρ Q (Bl + K * Bp) :=
  wspec_qFree_split hl (fun hQl hWl => ⟨fun y hy => by
      simp only [wireEval] at hy; rcases y with _ | v
      · exact (hQ _ hQl).1
      · exact (hQ _ hQl).2 v (gsupp_findML_mem A _ ((l.eval ρ).take K) v hy),
      Nat.add_le_add hWl (loopX_le_mul_of_mem K (l.eval ρ) _ Bp fun x hx => (hp _ hQl x hx).2)⟩)
    (fun xs hxs => ⟨fun y hy => by
      simp only [wireEval, Expr.eval, Env.get] at hy; rcases y with _ | v
      · exact (hQ xs hxs).1
      · exact (hQ xs hxs).2 v (gsupp_findML_mem A _ (xs.take K) v hy),
      by simp only [dynX, exprWork, Expr.eval, Env.get, Nat.zero_add]
         exact loopX_le_mul_of_mem K xs _ Bp fun x hx => (wspec_liftRen (liftC I E tbl stbl p) x xs ρ (hp xs hxs x hx)).2⟩)

private theorem cspec_anyM (K : ℕ) {l : Expr O Γ (.list a)} {p : Comp O I (a :: Γ) .bool}
    {ρ : Env Γ} {Ql : List a.denote → Prop} (hl : ES l ρ Ql Bl)
    (hp : ∀ xs, Ql xs → ∀ x ∈ xs.take K, CS p (.cons x ρ) Tr Bp) : CS (.anyM K l p) ρ Tr (Bl + K * Bp) :=
  wspec_qFree_split hl (fun hQl hWl => ⟨fun _ _ => trivial,
      Nat.add_le_add hWl (loopX_le_mul_of_mem K (l.eval ρ) _ Bp fun x hx => (hp _ hQl x hx).2)⟩)
    (fun xs hxs => ⟨fun _ _ => trivial, by
      simp only [dynX, exprWork, Expr.eval, Env.get, Nat.zero_add]
      exact loopX_le_mul_of_mem K xs _ Bp fun x hx => (wspec_liftRen (liftC I E tbl stbl p) x xs ρ (hp xs hxs x hx)).2⟩)

/-! ### Fast Op-Free, `max`, & Cast `ESpec` / `CSpec` Combinators -/

theorem espec_opFree (e : Expr O Γ t) (ρ : Env Γ) {Q : t.denote → Prop}
    (hof : OpFreeExpr e = true) (hQ : Q (e.eval ρ)) : ES e ρ Q 0 :=
  espec_qFree e ρ (qFree_of_opFree tbl e hof) hQ (exprWork_eq_zero_of_opFree W.f e ρ hof).le

theorem espec_opFree_true (e : Expr O Γ t) (ρ : Env Γ) (hof : OpFreeExpr e = true) : ES e ρ Tr 0 :=
  espec_opFree e ρ hof trivial

theorem espec_castExpr (h : t₁ = t₂) (a : Expr O Γ t₁) (ρ : Env Γ) {Q : t₁.denote → Prop}
    (ha : ES a ρ Q B) : ES (castExpr h a) ρ (fun x => Q (castDen h.symm x)) B := by cases h; exact ha

theorem espec_cast_op (o : O.Op) (hd : O.dom o = O.dom o) (hc : O.cod o = O.cod o)
    (a : Expr O Γ (O.dom o)) (ρ : Env Γ) {Q : (O.cod o).denote → Prop}
    (h : ES (.op o a) ρ Q B) : ES (castExpr hc (.op o (castExpr hd a))) ρ Q B := by
  cases Subsingleton.elim hc rfl; cases Subsingleton.elim hd rfl; exact h

theorem espec_letE_opFree {x : Expr O Γ a} {b : Expr O (a :: Γ) t} {ρ : Env Γ} {Q : t.denote → Prop}
    (hof : OpFreeExpr x = true) (hb : ES b (.cons (x.eval ρ) ρ) Q Bb) : ES (.letE x b) ρ Q Bb :=
  WSpec.mono (espec_letE (espec_opFree x ρ hof (Q := (· = x.eval ρ)) rfl) fun _ hv => hv ▸ hb) (fun _ h => h) (Nat.zero_add _).le

theorem espec_caseOpt_max {e : Expr O Γ (.opt a)} {n : Expr O Γ t} {s : Expr O (a :: Γ) t}
    {ρ : Env Γ} {Qe : Option a.denote → Prop} {Q : t.denote → Prop}
    (he : ES e ρ Qe Be) (hn : Qe none → ES n ρ Q Bn) (hs : ∀ v, Qe (some v) → ES s (.cons v ρ) Q Bs) :
    ES (.caseOpt e n s) ρ Q (Be + max Bn Bs) :=
  espec_caseOpt he (fun h => WSpec.mono (hn h) (fun _ h => h) (Nat.le_max_left _ _))
    (fun v h => WSpec.mono (hs v h) (fun _ h => h) (Nat.le_max_right _ _))

theorem espec_caseOpt_opFree {e : Expr O Γ (.opt a)} {n : Expr O Γ t} {s : Expr O (a :: Γ) t}
    {ρ : Env Γ} {Q : t.denote → Prop} (hof : OpFreeExpr e = true)
    (hn : e.eval ρ = none → ES n ρ Q Bn) (hs : ∀ v, e.eval ρ = some v → ES s (.cons v ρ) Q Bs) :
    ES (.caseOpt e n s) ρ Q (max Bn Bs) :=
  WSpec.mono (espec_caseOpt_max (espec_opFree e ρ hof (Q := (· = e.eval ρ)) rfl)
    (fun h => hn h.symm) (fun v h => hs v h.symm)) (fun _ h => h) (Nat.zero_add _).le

private theorem espec_caseSum_max {e : Expr O Γ (.sum t₁ t₂)} {l : Expr O (t₁ :: Γ) t}
    {r : Expr O (t₂ :: Γ) t} {ρ : Env Γ} {Qe : (t₁.denote ⊕ t₂.denote) → Prop} {Q : t.denote → Prop}
    (he : ES e ρ Qe Be) (hl : ∀ u, Qe (.inl u) → ES l (.cons u ρ) Q Bl)
    (hr : ∀ v, Qe (.inr v) → ES r (.cons v ρ) Q Br) : ES (.caseSum e l r) ρ Q (Be + max Bl Br) :=
  espec_caseSum he (fun u h => WSpec.mono (hl u h) (fun _ h => h) (Nat.le_max_left _ _))
    (fun v h => WSpec.mono (hr v h) (fun _ h => h) (Nat.le_max_right _ _))

theorem cspec_let_opFree {x : Expr O Γ a} {k : Comp O I (a :: Γ) b} {ρ : Env Γ} {Q : b.denote → Prop}
    (hof : OpFreeExpr x = true) (hk : CS k (.cons (x.eval ρ) ρ) Q Bk) : CS (.bind (.ret x) k) ρ Q Bk :=
  WSpec.mono (cspec_bind (cspec_ret (espec_opFree x ρ hof (Q := (· = x.eval ρ)) rfl)) fun _ hv => hv ▸ hk)
    (fun _ h => h) (Nat.zero_add _).le

private theorem cspec_ite_max {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ}
    {Qb : Bool → Prop} {Q : t.denote → Prop}
    (hb : ES b ρ Qb Bb) (hc : Qb true → CS c ρ Q Bc) (hd : Qb false → CS d ρ Q Bd) :
    CS (.ite b c d) ρ Q (Bb + max Bc Bd) :=
  cspec_ite hb (fun h => WSpec.mono (hc h) (fun _ h => h) (Nat.le_max_left _ _))
    (fun h => WSpec.mono (hd h) (fun _ h => h) (Nat.le_max_right _ _))

theorem cspec_ite_opFree {b : Expr O Γ .bool} {c d : Comp O I Γ t} {ρ : Env Γ} {Q : t.denote → Prop}
    (hof : OpFreeExpr b = true) (hc : b.eval ρ = true → CS c ρ Q Bc) (hd : b.eval ρ = false → CS d ρ Q Bd) :
    CS (.ite b c d) ρ Q (max Bc Bd) :=
  WSpec.mono (cspec_ite_max (espec_opFree b ρ hof (Q := (· = b.eval ρ)) rfl)
    (fun h => hc h.symm) (fun h => hd h.symm)) (fun _ h => h) (Nat.zero_add _).le

theorem cspec_caseOpt_max {e : Expr O Γ (.opt a)} {n : Comp O I Γ t} {s : Comp O I (a :: Γ) t}
    {ρ : Env Γ} {Qe : Option a.denote → Prop} {Q : t.denote → Prop}
    (he : ES e ρ Qe Be) (hn : Qe none → CS n ρ Q Bn) (hs : ∀ v, Qe (some v) → CS s (.cons v ρ) Q Bs) :
    CS (.caseOpt e n s) ρ Q (Be + max Bn Bs) :=
  cspec_caseOpt he (fun h => WSpec.mono (hn h) (fun _ h => h) (Nat.le_max_left _ _))
    (fun v h => WSpec.mono (hs v h) (fun _ h => h) (Nat.le_max_right _ _))

theorem cspec_caseSum_opFree {e : Expr O Γ (.sum t₁ t₂)} {l : Comp O I (t₁ :: Γ) t}
    {r : Comp O I (t₂ :: Γ) t} {ρ : Env Γ} {Q : t.denote → Prop} (hof : OpFreeExpr e = true)
    (hl : ∀ u, e.eval ρ = .inl u → CS l (.cons u ρ) Q Bl)
    (hr : ∀ v, e.eval ρ = .inr v → CS r (.cons v ρ) Q Br) : CS (.caseSum e l r) ρ Q (max Bl Br) :=
  WSpec.mono (cspec_caseSum (espec_opFree e ρ hof (Q := (· = e.eval ρ)) rfl)
    (fun u h => WSpec.mono (hl u h.symm) (fun _ h => h) (Nat.le_max_left _ _))
    (fun v h => WSpec.mono (hr v h.symm) (fun _ h => h) (Nat.le_max_right _ _))) (fun _ h => h) (Nat.zero_add _).le

theorem espec_orE {a b : Expr O Γ .bool} {ρ : Env Γ}
    (ha : ES a ρ Tr Ba) (hb : ES b ρ Tr Bb) : ES (.not (.and (.not a) (.not b))) ρ Tr (Ba + Bb) :=
  espec_not (Qa := Tr) (Q := Tr) (espec_and (Q := Tr) (espec_not (Qa := Tr) (Q := Tr) ha fun _ _ => trivial)
    (espec_not (Qa := Tr) (Q := Tr) hb fun _ _ => trivial) fun _ _ _ _ => trivial) fun _ _ => trivial

end ESpecComb

theorem cspec_lift1Comp {ℓ : ℕ} {Pt : Type} [BitCodec Pt]
    {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι' : Type} {T' : OracleSpec ι'} {E : TEmbed (unifSpec + SessG ℓ) T'}
    {tbl : OpQTbl (atomicE2EOps ℓ P C K decT encT) T'} (fn : SampFn (e2eSessionTargetIface ℓ Pt))
    {A : AnsPred (withOpQ (reSampI (e2eSessionTargetIface ℓ Pt) fn) E tbl
      (noStbl (reSampI (e2eSessionTargetIface ℓ Pt) fn)))}
    {W : SiteD (atomicE2EOps ℓ P C K decT encT)
      (withOpQ (reSampI (e2eSessionTargetIface ℓ Pt) fn) E tbl
        (noStbl (reSampI (e2eSessionTargetIface ℓ Pt) fn)))}
    {a b : Ty (e2eSig ℓ)} {Γ : List (Ty (atomicSig ℓ Pt))}
    (argE : Expr (atomicE2EOps ℓ P C K decT encT) Γ (liftTy (Pt := Pt) a))
    (body : Comp (e2eOps ℓ P C K decT encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) [a] b)
    (ρ : Env Γ) {Qa : (liftTy (Pt := Pt) a).denote → Prop} {Q : (liftTy (Pt := Pt) b).denote → Prop}
    {Ba Bb : ℕ}
    (ha : ESpec (reSampI (e2eSessionTargetIface ℓ Pt) fn) E tbl (noStbl _) A W argE ρ Qa Ba)
    (hb : ∀ x, Qa x → CSpec (reSampI (e2eSessionTargetIface ℓ Pt) fn) E tbl (noStbl _) A W
      (reSampC fn (liftSessionComp (Pt := Pt) body)) (.cons x .nil) Q Bb) :
    CSpec (reSampI (e2eSessionTargetIface ℓ Pt) fn) E tbl (noStbl _) A W
      (reSampC fn (lift1Comp argE body)) ρ Q (Ba + Bb) := by
  dsimp only [lift1Comp, wk1Comp, reSampC]
  refine cspec_bind (cspec_ret ha) fun x hx => ?_
  rw [renComp_eq_renameM, reSampC_renameM]
  exact cspec_renameM _ (fun _ w0 => by cases w0 with | zero => rfl | succ w1 => nomatch w1) (hb x hx)

theorem castExpr_eq_self {S₀ : Sig} {O₀ : Ops S₀} {Γ : List (Ty S₀)} {t : Ty S₀}
    (h : t = t) (e : Expr O₀ Γ t) : castExpr h e = e := by cases Subsingleton.elim h rfl; rfl

theorem qFree_castExpr {S₀ : Sig} {O₀ : Ops S₀} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O₀ T') {Γ : List (Ty S₀)} {t₁ t₂ : Ty S₀} (h : t₁ = t₂) (e : Expr O₀ Γ t₁) :
    qFree tbl (castExpr h e) = qFree tbl e := by cases h; rfl

theorem env_get_zero {S₀ : Sig} {Γ : List (Ty S₀)} {t : Ty S₀} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl

theorem env_get_succ {S₀ : Sig} {Γ : List (Ty S₀)} {a t : Ty S₀} (x : a.denote) (ρ : Env Γ)
    (v : Var Γ t) : (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

theorem lift_eval_v_refl {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {τ : Ty (e2eSig ℓ)} (x : Var Γ τ) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (liftE2EExpr (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v (O := e2eOps ℓ P C K decT encT) (Δ := Γ) x)).eval ρ =
      ρ.get (liftVar x) := rfl

theorem lift_eval_v_cons {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ Δ : List (Ty (e2eSig ℓ))} {σ τ : Ty (e2eSig ℓ)}
    [Computational.Proofs.E2E.Dsl.PqxdhSimTypes.Ext Γ Δ] (x : Var Γ τ)
    (a : (liftTy (Pt := Pt) σ).denote) (ρ : Env (liftCtx (Pt := Pt) Δ)) :
    (liftE2EExpr (Pt := Pt)
      (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v (O := e2eOps ℓ P C K decT encT) (Δ := σ :: Δ) x)).eval
        (.cons a ρ) =
      (liftE2EExpr (Pt := Pt)
        (Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v (O := e2eOps ℓ P C K decT encT) (Δ := Δ) x)).eval ρ := rfl

theorem cspec_reSamp_cast_sample {S₀ : Sig} {O₀ : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I₀ : Iface S₀ T}
    (fn : SampFn I₀) {E : TEmbed T T'} {tbl : OpQTbl O₀ T'}
    {A : AnsPred (withOpQ (reSampI I₀ fn) E tbl (noStbl _))}
    {W : SiteD O₀ (withOpQ (reSampI I₀ fn) E tbl (noStbl _))}
    {Γ : List (Ty S₀)} (s : I₀.smp.Samp)
    (hd : I₀.smp.sDom s = I₀.smp.sDom s) (hc : I₀.smp.sTy s = I₀.smp.sTy s)
    (e : Expr O₀ Γ (I₀.smp.sDom s)) (ρ : Env Γ) {Q : (I₀.smp.sTy s).denote → Prop} {B : ℕ}
    (h : CSpec (reSampI I₀ fn) E tbl (noStbl _) A W (reSampC fn (.sample s e)) ρ Q B) :
    CSpec (reSampI I₀ fn) E tbl (noStbl _) A W
      (reSampC fn (castComp hc (.sample s (castExpr hd e)))) ρ Q B := by
  cases Subsingleton.elim hc rfl; cases Subsingleton.elim hd rfl; exact h

private theorem bits_le_self_add_one (m : ℕ) : bits m ≤ m + 1 := by
  unfold bits
  by_cases hm : m = 0
  · subst hm; decide
  · have hpow : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm
    have hlt : ∀ k : ℕ, k < 2 ^ k := fun k => by induction k with | zero => decide | succ k ih => bound_solve
    have := hlt (Nat.log 2 m); bound_solve

private theorem bits_div_256_eq_zero_of_lt64 {n : ℕ} (hn : n < 2 ^ 64) : bits n / 256 = 0 := by
  by_cases h0 : n = 0
  · subst h0; decide
  · have hlog : Nat.log 2 n < 250 := (Nat.log_lt_iff_lt_pow (by decide) h0).2 (lt_trans hn (by bound_solve))
    have hb : bits n = Nat.log 2 n + 1 := rfl; bound_solve

private theorem bits_div_256_eq_zero_of_lt32 {n : ℕ} (hn : n < 2 ^ 32) : bits n / 256 = 0 :=
  bits_div_256_eq_zero_of_lt64 (lt_trans hn (by bound_solve))

theorem foldrX_zero {α β : Type} (step : α → β → β) :
    ∀ (xs : List α) (z : β), foldrX step (fun _ _ => 0) xs z = 0
  | [], _ => rfl
  | _ :: xs, z => by dsimp only [foldrX]; rw [Nat.zero_add, foldrX_zero step xs z]

theorem foldrX_le_const {α β : Type} (step : α → β → β) (wStep : α → β → ℕ) (B : ℕ)
    (hw : ∀ x acc, wStep x acc ≤ B) : ∀ (xs : List α) (z : β), foldrX step wStep xs z ≤ xs.length * B
  | [], _ => by simp [foldrX]
  | x :: xs, z => by
      dsimp only [foldrX, List.length_cons]
      have h1 := hw x (xs.foldr step z); have h2 := foldrX_le_const step wStep B hw xs z
      have hEq : (xs.length + 1) * B = B + xs.length * B := by nat_ring
      bound_solve

private theorem pow8_wire_len_le_32 (ℓ w : ℕ) (Pt : Type) [BitCodec Pt]
    (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .pow8))))).isSome = true)
    (pk : SignalPqxdh.Bytes) (hpk : pk.length ≤ 32) :
    let g0 : (prefixLiftIface ℓ Pt MP w hw0).Tag := .inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)
    (BitCodec.encode (⟨g0, pk⟩ : Σ g' : (prefixLiftIface ℓ Pt MP w hw0).Tag,
        ((prefixLiftIface ℓ Pt MP w hw0).dom g').denote)).length ≤ 320 := by
  change (false :: false :: BitCodec.encode (SignalPqxdh.PrimQuery.pow8 pk)).length ≤ 320
  delta SignalPqxdh.NativeCodecs.instBitCodecPrimQuery
  simp only [SignalPqxdh.NativeCodecs.enc, List.length_cons, List.length_append]
  have htag3 := encode_nat_length_le 3; have hb3 : bits 3 ≤ 3 := by decide
  rw [encode_bytes_len pk]; bound_solve

private theorem pow8_raw_len_le {Pt : Type} [BitCodec Pt]
    (ℓ w capM capS : ℕ) (MP : ModelPrimArgs ℓ Pt) (hw0 : 0 < w)
    (ho : (modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .pow8))))).isSome = true)
    (pk rawOut : SignalPqxdh.Bytes)
    (hAns : prefixLiftAnsPred ℓ Pt MP w hw0 capM capS
      (.inl (.inl ⟨.inr (.inr (.inr (.inr .pow8))), ho⟩)) pk rawOut) : rawOut.length ≤ 14564 := by
  have hShort : (false :: false :: (BitCodec.encode (SignalPqxdh.PrimQuery.pow8 pk) ++
      BitCodec.encode rawOut)).length ≤
      (false :: false :: BitCodec.encode (SignalPqxdh.PrimQuery.pow8 pk)).length + 2 ^ 17 := hAns rfl
  simp only [List.length_cons, List.length_append] at hShort
  rw [encode_bytes_len rawOut] at hShort; bound_solve

@[expose] def Pow8CodecOK {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] {ℓ w capS : ℕ}
    (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS) : Prop :=
  (∀ (pk : SignalPqxdh.Bytes), pk.length ≤ 32 →
    qcs.qc.XQ (.inl (.inl ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr _root_.ReductionDsl.AtomicPqxdhOp.pow8))), rfl⟩)) pk + 6 ≤ 460000) ∧
  (∀ (pk rawOut : SignalPqxdh.Bytes),
    qcs.A (.inl (.inl ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr _root_.ReductionDsl.AtomicPqxdhOp.pow8))), rfl⟩)) pk rawOut →
    rawOut.length ≤ 14564)

theorem pow8CodecOK_inst {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (ℓ qep w n : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P) :
    Pow8CodecOK MP hWin (prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr) := by
  refine ⟨fun pk hpk32 => ?_, fun pk rawOut hAns =>
    pow8_raw_len_le ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n) MP (hwPos hWin) rfl pk rawOut hAns⟩
  have hXQ := prefixLiftQueryCode_XQ_pow8_all ℓ w (9 * ℓ + 2 ^ 23) (sessionIOBound ℓ qep n)
    Pt MP (hwPos hWin) (hwFour hWin) rfl pk
  have hL := pow8_wire_len_le_32 ℓ w Pt MP (hwPos hWin) rfl pk hpk32
  have htd := wordBaseTD_pow17_le_all w
  have hdiv : 2 ^ 17 / w ≤ 2 ^ 17 / 64 := Nat.div_le_div_left hWin.1 (by decide)
  dsimp only [prefixLiftQueryCodecSpecInst] at hXQ ⊢; bound_solve

section Pow8PbytesAtomic
variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w) {capS : ℕ}
  (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)

local notation "ES0" => ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
  (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (fun g x y => qcs.A (Sum.inl g) x y)
  (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
local notation "AO0" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT

private theorem espec_pow8_32_tight (hPow8 : Pow8CodecOK MP hWin qcs) {Γ : List (Ty (atomicSig ℓ Pt))}
    (pkE : Expr AO0 Γ (PB 32)) (ρ : Env Γ) {Ba : ℕ} (hpk : ES0 pkE ρ (fun pk => pk.length ≤ 32) Ba) :
    ES0 (Expr.op (O := AO0) (.inr (.inr (.inr (.inr .pow8)))) pkE) ρ (fun out => out.length ≤ 32) (Ba + 1300000) := by
  refine WSpec.mono (espec_op_some (O := AO0) (.inr (.inr (.inr (.inr .pow8)))) rfl hpk
    (Bq := 460000) (Bp := 840000) hPow8.1 ?_) (fun _ hy => hy) (by bound_solve)
  intro pk rawOut _ hAns
  have hraw : (rawOut : SignalPqxdh.Bytes).length ≤ 14564 := hPow8.2 pk rawOut hAns
  refine ⟨List.length_take_le 32 _, ?_⟩
  let rawB : SignalPqxdh.Bytes := rawOut
  have hEqWork : exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (((modelRawTbl ℓ Pt (SessG ℓ) MP (.inr (.inr (.inr (.inr .pow8))))).get rfl).post)
      (.cons rawOut (.cons pk .nil)) = tightPureOpW ℓ Pt w (.pbytesTakeK 32 32) rawB := by
    change exprWork (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs).f
      (pqxdhRawPost ℓ Pt MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT .pow8) (.cons rawOut (.cons pk .nil)) = _
    dsimp only [pqxdhRawPost, e2ePbTake, exprWork, Expr.eval, Env.get,
      tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl, tightSiteD, rawB]
    exact Nat.zero_add _
  rw [hEqWork]; unfold tightPureOpW
  dsimp only [compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom, AtomicPureOp.cod,
    AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, AtomicSort.io, PB]
  have h32 : (32 : ℕ+).val = 32 := rfl; simp only [h32]
  have htake : (rawB.take 32).length ≤ 32 := List.length_take_le 32 rawB
  have hraw' : rawB.length ≤ 14564 := hraw; bound_solve

theorem espec_pow8_32 (hPow8 : Pow8CodecOK MP hWin qcs) {Γ : List (Ty (atomicSig ℓ Pt))}
    (pkE : Expr AO0 Γ (PB 32)) (ρ : Env Γ) {Ba : ℕ} (hpk : ES0 pkE ρ (fun pk => pk.length ≤ 32) Ba) :
    ES0 (Expr.op (O := AO0) (.inr (.inr (.inr (.inr .pow8)))) pkE) ρ (fun out => out.length ≤ 32) (Ba + 2000000) :=
  WSpec.mono (espec_pow8_32_tight ℓ w MP hWin qcs hPow8 pkE ρ hpk) (fun _ h => h) (by bound_solve)

theorem espec_pbytesEq_short (m₁ m₂ : ℕ+) {Γ : List (Ty (atomicSig ℓ Pt))}
    (aE : Expr AO0 Γ (.prod (PB m₁) (PB m₂))) (ρ : Env Γ) {Ba cap : ℕ}
    (ha : ES0 aE ρ (fun p => min p.1.length p.2.length ≤ cap) Ba) (hcap : cap ≤ 1568) :
    ES0 (Expr.op (O := AO0) (.inl (.inl (.pbytesEq m₁ m₂))) aE) ρ (fun _ => True) (Ba + 3500) := by
  refine espec_op_none (O := AO0) (.inl (.inl (.pbytesEq m₁ m₂))) rfl ha fun ⟨u, v⟩ huv => ⟨trivial, ?_⟩
  change blobEqExtra w (BitCodec.encode u).length (BitCodec.encode v).length ≤ 3500
  have hB := blobEqExtra_pbytes_le w u v
  have hd : min u.length v.length / w ≤ 1568 / 64 :=
    (Nat.div_le_div_left hWin.1 (by decide)).trans (Nat.div_le_div_right (huv.trans hcap))
  bound_solve

end Pow8PbytesAtomic

/-! ## §3B. Shared `ESpecE2E` / `CSpecE2E`, `tightPureOpW` Leaves, & Pure-Op `ESpecE2E` Library -/

abbrev E2EExpr (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  Expr (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)

abbrev E2EComp (ℓ : ℕ) {Pt : Type} (MP : ModelPrimArgs ℓ Pt) :=
  Comp (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)

/-- Lifted `ESpec` over `e2eSig ℓ` expressions via `liftE2EExpr`. -/
@[expose] def ESpecE2E {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    {capS : ℕ} (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (e : E2EExpr ℓ MP Γ t)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (Q : (liftTy (Pt := Pt) t).denote → Prop) (B : ℕ) : Prop :=
  ESpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
    (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
    (liftE2EExpr (Pt := Pt) e) ρ Q B

/-- Lifted `CSpec` over `e2eSig ℓ` computations via `reSampC ∘ liftSessionComp`. -/
@[expose] def CSpecE2E {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt] (ℓ w : ℕ) (MP : ModelPrimArgs ℓ Pt) (hWin : RAMWordWindow w)
    {capS : ℕ} (qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS)
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)} (c : E2EComp ℓ MP Γ t)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) (Q : (liftTy (Pt := Pt) t).denote → Prop) (B : ℕ) : Prop :=
  CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
    (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _)
    (fun g x y => qcs.A (.inl g) x y) (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
    (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) (liftSessionComp (Pt := Pt) c)) ρ Q B

section ESpecE2EComb

variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
  {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
  {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)}
  {a b t t₁ t₂ : Ty (e2eSig ℓ)} {B B' B₁ B₂ Ba Bb Bc Bd Be Bf Bk Bl Bn Bo Bp Br Bs Bx : ℕ}

local notation "EE" => ESpecE2E ℓ w MP hWin qcs
local notation "CE" => CSpecE2E ℓ w MP hWin qcs
local notation "Ex" => E2EExpr ℓ MP
local notation "Cp" => E2EComp ℓ MP
local notation "LF" => liftE2EExpr (Pt := Pt)
local notation "Dn" x:arg => Ty.denote (liftTy (Pt := Pt) x)
local notation "Tr" => (fun _ => True)

theorem especE2E_mono {e : Ex Γ t} {Q Q' : Dn t → Prop} (h : EE e ρ Q B)
    (hQ : ∀ y, Q y → Q' y) (hB : B ≤ B') : EE e ρ Q' B' := WSpec.mono h hQ hB
theorem cspecE2E_mono {c : Cp Γ t} {Q Q' : Dn t → Prop} (h : CE c ρ Q B)
    (hQ : ∀ y, Q y → Q' y) (hB : B ≤ B') : CE c ρ Q' B' := WSpec.mono h hQ hB
theorem especE2E_le {e : Ex Γ t} {Q : Dn t → Prop} (h : EE e ρ Q B) (hB : B ≤ B') :
    EE e ρ Q B' := WSpec.mono h (fun _ hy => hy) hB
theorem cspecE2E_le {c : Cp Γ t} {Q : Dn t → Prop} (h : CE c ρ Q B) (hB : B ≤ B') :
    CE c ρ Q B' := WSpec.mono h (fun _ hy => hy) hB
theorem especE2E_leT {e : Ex Γ t} {Q : Dn t → Prop} (h : EE e ρ Q B) (hB : B ≤ B') :
    EE e ρ Tr B' := WSpec.mono h (fun _ _ => trivial) hB
theorem cspecE2E_leT {c : Cp Γ t} {Q : Dn t → Prop} (h : CE c ρ Q B) (hB : B ≤ B') :
    CE c ρ Tr B' := WSpec.mono h (fun _ _ => trivial) hB
theorem cspecE2E_elim {c : Cp Γ t} {Q : Dn t → Prop} (h : CE c ρ Q B) :
    CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (fun g x y => qcs.A (.inl g) x y)
      (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin)) (liftSessionComp (Pt := Pt) c)) ρ Q B := h

theorem especE2E_opFree {e : Ex Γ t} {Q : Dn t → Prop}
    (hof : OpFreeExpr (LF e) = true) (hQ : Q ((LF e).eval ρ)) : EE e ρ Q 0 :=
  espec_opFree _ ρ hof hQ
theorem especE2E_opFree_true {e : Ex Γ t} (hof : OpFreeExpr (LF e) = true := by rfl) :
    EE e ρ Tr 0 := espec_opFree_true _ ρ hof
theorem especE2E_opFree_mem {e : Ex Γ (.opt a)} {P : Dn a → Prop}
    (hof : OpFreeExpr (LF e) = true) (hQ : ∀ u ∈ (LF e).eval ρ, P u) :
    EE e ρ (fun opt => ∀ u ∈ opt, P u) 0 := espec_opFree _ ρ hof hQ
theorem especE2E_opFree_list {e : Ex Γ (.list a)} {P : Dn a → Prop}
    (hof : OpFreeExpr (LF e) = true) (hQ : ∀ x ∈ (LF e).eval ρ, P x) :
    EE e ρ (fun xs => ∀ x ∈ xs, P x) 0 := espec_opFree _ ρ hof hQ

theorem especE2E_pair {a : Ex Γ t₁} {b : Ex Γ t₂} {Q₁ : Dn t₁ → Prop} {Q₂ : Dn t₂ → Prop}
    {Q : Dn (.prod t₁ t₂) → Prop} (ha : EE a ρ Q₁ B₁) (hb : EE b ρ Q₂ B₂)
    (hQ : ∀ x y, Q₁ x → Q₂ y → Q (x, y)) : EE (.pair a b) ρ Q (B₁ + B₂) := espec_pair ha hb hQ
theorem especE2E_pairConj {a : Ex Γ t₁} {b : Ex Γ t₂} {Q₁ : Dn t₁ → Prop} {Q₂ : Dn t₂ → Prop}
    (ha : EE a ρ Q₁ B₁) (hb : EE b ρ Q₂ B₂) :
    EE (.pair a b) ρ (fun p => Q₁ p.1 ∧ Q₂ p.2) (B₁ + B₂) :=
  espec_pair ha hb fun _ _ h1 h2 => ⟨h1, h2⟩
theorem especE2E_pairT {a : Ex Γ t₁} {b : Ex Γ t₂} {Q₁ : Dn t₁ → Prop} {Q₂ : Dn t₂ → Prop}
    (ha : EE a ρ Q₁ B₁) (hb : EE b ρ Q₂ B₂) : EE (.pair a b) ρ Tr (B₁ + B₂) :=
  espec_pair ha hb fun _ _ _ _ => trivial
theorem especE2E_fst {a : Ex Γ (.prod t₁ t₂)} {Qa : Dn (.prod t₁ t₂) → Prop} {Q : Dn t₁ → Prop}
    (ha : EE a ρ Qa B) (hQ : ∀ x, Qa x → Q x.1) : EE (.fst a) ρ Q B :=
  espec_guardQ_unary (fun u => .fst u) Prod.fst rfl (fun _ _ => rfl) (fun _ _ => rfl) ha hQ
theorem especE2E_snd {a : Ex Γ (.prod t₁ t₂)} {Qa : Dn (.prod t₁ t₂) → Prop} {Q : Dn t₂ → Prop}
    (ha : EE a ρ Qa B) (hQ : ∀ x, Qa x → Q x.2) : EE (.snd a) ρ Q B := espec_snd ha hQ
theorem especE2E_and {a b : Ex Γ .bool} {Q₁ Q₂ Q : Bool → Prop} (ha : EE a ρ Q₁ B₁)
    (hb : EE b ρ Q₂ B₂) (hQ : ∀ x y, Q₁ x → Q₂ y → Q (x && y)) :
    EE (.and a b) ρ Q (B₁ + B₂) := espec_and ha hb hQ
theorem especE2E_andT {a b : Ex Γ .bool} {Q₁ Q₂ : Bool → Prop} (ha : EE a ρ Q₁ B₁)
    (hb : EE b ρ Q₂ B₂) : EE (.and a b) ρ Tr (B₁ + B₂) :=
  espec_and ha hb fun _ _ _ _ => trivial
theorem especE2E_not {a : Ex Γ .bool} {Qa Q : Bool → Prop} (ha : EE a ρ Qa B)
    (hQ : ∀ x, Qa x → Q (!x)) : EE (.not a) ρ Q B := espec_not ha hQ
theorem especE2E_notT {a : Ex Γ .bool} {Qa : Bool → Prop} (ha : EE a ρ Qa B) :
    EE (.not a) ρ Tr B := espec_not ha fun _ _ => trivial
theorem especE2E_orE {a b : Ex Γ .bool} (ha : EE a ρ Tr Ba) (hb : EE b ρ Tr Bb) :
    EE (orE a b) ρ Tr (Ba + Bb) := espec_orE ha hb
theorem especE2E_eqN {a b : Ex Γ .nat} {Q₁ Q₂ : ℕ → Prop} {Q : Bool → Prop} (ha : EE a ρ Q₁ B₁)
    (hb : EE b ρ Q₂ B₂) (hQ : ∀ x y, Q₁ x → Q₂ y → Q (decide (x = y))) :
    EE (.eqN a b) ρ Q (B₁ + B₂) :=
  espec_guardQ_binary (fun u v => .eqN u v) (fun x y => decide (x = y))
    rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) ha hb hQ
theorem especE2E_eqNT {a b : Ex Γ .nat} {Q₁ Q₂ : ℕ → Prop} (ha : EE a ρ Q₁ B₁)
    (hb : EE b ρ Q₂ B₂) : EE (.eqN a b) ρ Tr (B₁ + B₂) :=
  especE2E_eqN ha hb fun _ _ _ _ => trivial
theorem especE2E_some {a : Ex Γ t} {Qa : Dn t → Prop} {Q : Option (Dn t) → Prop}
    (ha : EE a ρ Qa B) (hQ : ∀ x, Qa x → Q (some x)) : EE (.some a) ρ Q B :=
  espec_guardQ_unary (fun u => .some u) Option.some rfl (fun _ _ => rfl) (fun _ _ => rfl) ha hQ
theorem especE2E_someT {a : Ex Γ t} {Qa : Dn t → Prop} (ha : EE a ρ Qa B) :
    EE (.some a) ρ Tr B := especE2E_some ha fun _ _ => trivial
theorem especE2E_cons {a : Ex Γ t} {b : Ex Γ (.list t)} {Q₁ : Dn t → Prop}
    {Q₂ Q : List (Dn t) → Prop} (ha : EE a ρ Q₁ B₁) (hb : EE b ρ Q₂ B₂)
    (hQ : ∀ x xs, Q₁ x → Q₂ xs → Q (x :: xs)) : EE (.cons a b) ρ Q (B₁ + B₂) :=
  espec_cons ha hb hQ
theorem especE2E_consT {a : Ex Γ t} {b : Ex Γ (.list t)} {Q₁ : Dn t → Prop}
    {Q₂ : List (Dn t) → Prop} (ha : EE a ρ Q₁ B₁) (hb : EE b ρ Q₂ B₂) :
    EE (.cons a b) ρ Tr (B₁ + B₂) := espec_cons ha hb fun _ _ _ _ => trivial
theorem especE2E_inlT {a : Ex Γ t₁} {Qa : Dn t₁ → Prop} (ha : EE a ρ Qa B) :
    EE (Expr.inl (u := t₂) a) ρ Tr B :=
  espec_guardQ_unary (fun u => .inl u) Sum.inl rfl (fun _ _ => rfl) (fun _ _ => rfl) ha
    fun _ _ => trivial
theorem especE2E_inrT {a : Ex Γ t₂} {Qa : Dn t₂ → Prop} (ha : EE a ρ Qa B) :
    EE (Expr.inr (t := t₁) a) ρ Tr B :=
  espec_guardQ_unary (fun u => .inr u) Sum.inr rfl (fun _ _ => rfl) (fun _ _ => rfl) ha
    fun _ _ => trivial
theorem especE2E_iteT {c : Ex Γ .bool} {a b : Ex Γ t} {Qc : Bool → Prop} {Qa Qb : Dn t → Prop}
    (hc : EE c ρ Qc Bc) (ha : EE a ρ Qa Ba) (hb : EE b ρ Qb Bb) :
    EE (.ite c a b) ρ Tr (Bc + max Ba Bb) :=
  espec_ite hc ha hb (fun _ _ _ => trivial) (fun _ _ _ => trivial)
theorem especE2E_ite_opFree {c : Ex Γ .bool} {a b : Ex Γ t} {Q : Dn t → Prop}
    (hof : OpFreeExpr (LF c) = true) (ha : EE a ρ Q Ba) (hb : EE b ρ Q Bb) :
    EE (.ite c a b) ρ Q (max Ba Bb) :=
  especE2E_le (espec_ite (espec_opFree _ ρ hof (Q := Tr) trivial) ha hb (fun _ _ h => h)
    (fun _ _ h => h)) (Nat.zero_add _).le
theorem especE2E_eLet {x : Ex Γ a} {k : Var (a :: Γ) a → Ex (a :: Γ) t} {Qx : Dn a → Prop}
    {Q : Dn t → Prop} (hx : EE x ρ Qx Bx) (hk : ∀ v0, Qx v0 → EE (k .zero) (.cons v0 ρ) Q Bb) :
    EE (eLet x k) ρ Q (Bx + Bb) := espec_letE hx hk
theorem especE2E_eLet_opFree {x : Ex Γ a} {k : Var (a :: Γ) a → Ex (a :: Γ) t} {Q : Dn t → Prop}
    (hof : OpFreeExpr (LF x) = true) (hk : EE (k .zero) (.cons ((LF x).eval ρ) ρ) Q Bb) :
    EE (eLet x k) ρ Q Bb := espec_letE_opFree hof hk
theorem especE2E_eCaseOpt {e : Ex Γ (.opt a)} {n : Ex Γ t} {s : Var (a :: Γ) a → Ex (a :: Γ) t}
    {Qe : Option (Dn a) → Prop} {Q : Dn t → Prop} (he : EE e ρ Qe Be) (hn : Qe none → EE n ρ Q B)
    (hs : ∀ v0, Qe (some v0) → EE (s .zero) (.cons v0 ρ) Q B) :
    EE (eCaseOpt e n s) ρ Q (Be + B) := espec_caseOpt he hn hs
theorem especE2E_eCaseOpt_max {e : Ex Γ (.opt a)} {n : Ex Γ t} {s : Var (a :: Γ) a → Ex (a :: Γ) t}
    {Qe : Option (Dn a) → Prop} {Q : Dn t → Prop} (he : EE e ρ Qe Be) (hn : Qe none → EE n ρ Q Bn)
    (hs : ∀ v0, Qe (some v0) → EE (s .zero) (.cons v0 ρ) Q Bs) :
    EE (eCaseOpt e n s) ρ Q (Be + max Bn Bs) := espec_caseOpt_max he hn hs
theorem especE2E_eCaseOpt_opFree {e : Ex Γ (.opt a)} {n : Ex Γ t}
    {s : Var (a :: Γ) a → Ex (a :: Γ) t} {Q : Dn t → Prop} (hof : OpFreeExpr (LF e) = true)
    (hn : (LF e).eval ρ = none → EE n ρ Q Bn)
    (hs : ∀ v0, (LF e).eval ρ = some v0 → EE (s .zero) (.cons v0 ρ) Q Bs) :
    EE (eCaseOpt e n s) ρ Q (max Bn Bs) := espec_caseOpt_opFree hof hn hs
theorem especE2E_eCaseSum_max {e : Ex Γ (.sum t₁ t₂)} {l : Var (t₁ :: Γ) t₁ → Ex (t₁ :: Γ) t}
    {r : Var (t₂ :: Γ) t₂ → Ex (t₂ :: Γ) t} {Qe : (Dn t₁ ⊕ Dn t₂) → Prop} {Q : Dn t → Prop}
    (he : EE e ρ Qe Be) (hl : ∀ u, Qe (.inl u) → EE (l .zero) (.cons u ρ) Q Bl)
    (hr : ∀ v0, Qe (.inr v0) → EE (r .zero) (.cons v0 ρ) Q Br) :
    EE (eCaseSum e l r) ρ Q (Be + max Bl Br) := espec_caseSum_max he hl hr
theorem especE2E_eCaseSum_opFree {e : Ex Γ (.sum t₁ t₂)} {l : Var (t₁ :: Γ) t₁ → Ex (t₁ :: Γ) t}
    {r : Var (t₂ :: Γ) t₂ → Ex (t₂ :: Γ) t} {Q : Dn t → Prop} (hof : OpFreeExpr (LF e) = true)
    (hl : ∀ u, (LF e).eval ρ = .inl u → EE (l .zero) (.cons u ρ) Q Bl)
    (hr : ∀ v0, (LF e).eval ρ = .inr v0 → EE (r .zero) (.cons v0 ρ) Q Br) :
    EE (eCaseSum e l r) ρ Q (max Bl Br) :=
  especE2E_le (espec_caseSum_max (espec_opFree _ ρ hof (Q := (· = (LF e).eval ρ)) rfl)
    (fun u h => hl u h.symm) (fun v h => hr v h.symm)) (Nat.zero_add _).le
theorem especE2E_eFind (K : ℕ) {l : Ex Γ (.list a)} {p : Var (a :: Γ) a → Ex (a :: Γ) .bool}
    {Ql : List (Dn a) → Prop} {Q : Option (Dn a) → Prop} (hl : EE l ρ Ql Bl)
    (hp : ∀ xs, Ql xs → ∀ x ∈ xs.take K, EE (p .zero) (.cons x ρ) Tr Bp)
    (hQ : ∀ xs, Ql xs → Q none ∧ ∀ v0 ∈ xs.take K, Q (some v0)) :
    EE (eFind K l p) ρ Q (Bl + K * Bp) := espec_findB K hl hp hQ
theorem especE2E_eFind_opFree (K : ℕ) {l : Ex Γ (.list a)}
    {p : Var (a :: Γ) a → Ex (a :: Γ) .bool} (hof : OpFreeExpr (LF l) = true)
    (hp : ∀ x ∈ ((LF l).eval ρ).take K, EE (p .zero) (.cons x ρ) Tr Bp) :
    EE (eFind K l p) ρ (fun o => ∀ v0 ∈ o, v0 ∈ ((LF l).eval ρ).take K) (K * Bp) :=
  especE2E_le (espec_findB K (Q := fun o => ∀ v0 ∈ o, v0 ∈ ((LF l).eval ρ).take K)
    (espec_opFree _ ρ hof (Q := (· = (LF l).eval ρ)) rfl) (fun _ hxs x hx => hp x (hxs ▸ hx))
    (fun _ hxs => ⟨(fun _ h => nomatch h), fun v hv _ h => by cases h; exact hxs ▸ hv⟩))
    (Nat.zero_add _).le
theorem especE2E_eAny (K : ℕ) {l : Ex Γ (.list a)} {p : Var (a :: Γ) a → Ex (a :: Γ) .bool}
    {Ql : List (Dn a) → Prop} (hl : EE l ρ Ql Bl)
    (hp : ∀ xs, Ql xs → ∀ x ∈ xs.take K, EE (p .zero) (.cons x ρ) Tr Bp) :
    EE (eAny K l p) ρ Tr (Bl + K * Bp) := espec_anyB K hl hp
theorem especE2E_eAny_opFree (K : ℕ) {l : Ex Γ (.list a)} {p : Var (a :: Γ) a → Ex (a :: Γ) .bool}
    (hof : OpFreeExpr (LF l) = true)
    (hp : ∀ x ∈ ((LF l).eval ρ).take K, EE (p .zero) (.cons x ρ) Tr Bp) :
    EE (eAny K l p) ρ Tr (K * Bp) :=
  especE2E_le (espec_anyB K (espec_opFree _ ρ hof (Q := (· = (LF l).eval ρ)) rfl)
    (fun _ hxs x hx => hp x (hxs ▸ hx))) (Nat.zero_add _).le
theorem especE2E_eMap (K : ℕ) {l : Ex Γ (.list a)} {f : Var (a :: Γ) a → Ex (a :: Γ) b}
    {Ql : List (Dn a) → Prop} {Qf : Dn b → Prop} (hl : EE l ρ Ql Bl)
    (hf : ∀ xs, Ql xs → ∀ x ∈ xs.take K, EE (f .zero) (.cons x ρ) Qf Bf) :
    EE (eMap K l f) ρ (fun ys => ys.length ≤ K ∧ ∀ y ∈ ys, Qf y) (Bl + K * Bf) :=
  espec_mapB K hl hf

theorem cspecE2E_ret {e : Ex Γ t} {Q : Dn t → Prop} (he : EE e ρ Q B) :
    CE (.ret e) ρ Q B := cspec_ret he
theorem cspecE2E_ret_opFree {e : Ex Γ t} (hof : OpFreeExpr (LF e) = true := by rfl) :
    CE (.ret e) ρ Tr 0 := cspec_ret (especE2E_opFree_true (hWin := hWin) (qcs := qcs) hof)
theorem cspecE2E_ret_opFree_le {e : Ex Γ t} (hof : OpFreeExpr (LF e) = true := by rfl) :
    CE (.ret e) ρ Tr B :=
  cspecE2E_le (cspecE2E_ret_opFree (hWin := hWin) (qcs := qcs) hof) (Nat.zero_le B)
theorem cspecE2E_bind {c : Cp Γ a} {k : Cp (a :: Γ) b} {Qa : Dn a → Prop} {Q : Dn b → Prop}
    (hc : CE c ρ Qa Bc) (hk : ∀ x, Qa x → CE k (.cons x ρ) Q Bk) :
    CE (.bind c k) ρ Q (Bc + Bk) := cspec_bind hc hk
theorem cspecE2E_bindV {c : Cp Γ a} {k : Var (a :: Γ) a → Cp (a :: Γ) b} {Qa : Dn a → Prop}
    {Q : Dn b → Prop} (hc : CE c ρ Qa Bc) (hk : ∀ x, Qa x → CE (k .zero) (.cons x ρ) Q Bk) :
    CE (bindV c k) ρ Q (Bc + Bk) := cspec_bind hc hk
theorem cspecE2E_letV {e : Ex Γ a} {k : Var (a :: Γ) a → Cp (a :: Γ) b} {Qa : Dn a → Prop}
    {Q : Dn b → Prop} (he : EE e ρ Qa Be) (hk : ∀ x, Qa x → CE (k .zero) (.cons x ρ) Q Bk) :
    CE (letV e k) ρ Q (Be + Bk) := cspec_bind (cspec_ret he) hk
private theorem cspecE2E_let_opFree {e : Ex Γ a} {k : Cp (a :: Γ) b} {Q : Dn b → Prop}
    (hof : OpFreeExpr (LF e) = true) (hk : CE k (.cons ((LF e).eval ρ) ρ) Q Bk) :
    CE (.bind (.ret e) k) ρ Q Bk := cspec_let_opFree hof hk
theorem cspecE2E_letV_opFree {e : Ex Γ a} {k : Var (a :: Γ) a → Cp (a :: Γ) b} {Q : Dn b → Prop}
    (hof : OpFreeExpr (LF e) = true) (hk : CE (k .zero) (.cons ((LF e).eval ρ) ρ) Q Bk) :
    CE (letV e k) ρ Q Bk := cspec_let_opFree hof hk
theorem cspecE2E_ite {b : Ex Γ .bool} {c d : Cp Γ t} {Qb : Bool → Prop} {Q : Dn t → Prop}
    (hb : EE b ρ Qb Bb) (hc : Qb true → CE c ρ Q B) (hd : Qb false → CE d ρ Q B) :
    CE (.ite b c d) ρ Q (Bb + B) := cspec_ite hb hc hd
theorem cspecE2E_ite_max {b : Ex Γ .bool} {c d : Cp Γ t} {Qb : Bool → Prop} {Q : Dn t → Prop}
    (hb : EE b ρ Qb Bb) (hc : Qb true → CE c ρ Q Bc) (hd : Qb false → CE d ρ Q Bd) :
    CE (.ite b c d) ρ Q (Bb + max Bc Bd) := cspec_ite_max hb hc hd
theorem cspecE2E_ite_opFree {b : Ex Γ .bool} {c d : Cp Γ t} {Q : Dn t → Prop}
    (hof : OpFreeExpr (LF b) = true) (hc : (LF b).eval ρ = true → CE c ρ Q Bc)
    (hd : (LF b).eval ρ = false → CE d ρ Q Bd) :
    CE (.ite b c d) ρ Q (max Bc Bd) := cspec_ite_opFree hof hc hd
theorem cspecE2E_caseOptV {e : Ex Γ (.opt a)} {n : Cp Γ t} {s : Var (a :: Γ) a → Cp (a :: Γ) t}
    {Qe : Option (Dn a) → Prop} {Q : Dn t → Prop} (he : EE e ρ Qe Be) (hn : Qe none → CE n ρ Q B)
    (hs : ∀ v0, Qe (some v0) → CE (s .zero) (.cons v0 ρ) Q B) :
    CE (caseOptV e n s) ρ Q (Be + B) := cspec_caseOpt he hn hs
theorem cspecE2E_caseOptV_max {e : Ex Γ (.opt a)} {n : Cp Γ t} {s : Var (a :: Γ) a → Cp (a :: Γ) t}
    {Qe : Option (Dn a) → Prop} {Q : Dn t → Prop} (he : EE e ρ Qe Be) (hn : Qe none → CE n ρ Q Bn)
    (hs : ∀ v0, Qe (some v0) → CE (s .zero) (.cons v0 ρ) Q Bs) :
    CE (caseOptV e n s) ρ Q (Be + max Bn Bs) := cspec_caseOpt_max he hn hs
theorem cspecE2E_caseOptV_opFree {e : Ex Γ (.opt a)} {n : Cp Γ t}
    {s : Var (a :: Γ) a → Cp (a :: Γ) t} {Q : Dn t → Prop} (hof : OpFreeExpr (LF e) = true)
    (hn : (LF e).eval ρ = none → CE n ρ Q Bn)
    (hs : ∀ v0, (LF e).eval ρ = some v0 → CE (s .zero) (.cons v0 ρ) Q Bs) :
    CE (caseOptV e n s) ρ Q (max Bn Bs) :=
  cspecE2E_le (cspec_caseOpt_max (espec_opFree _ ρ hof (Q := (· = (LF e).eval ρ)) rfl)
    (fun h => hn h.symm) (fun v h => hs v h.symm)) (Nat.zero_add _).le
theorem cspecE2E_caseSumV_opFree {e : Ex Γ (.sum t₁ t₂)} {l : Var (t₁ :: Γ) t₁ → Cp (t₁ :: Γ) t}
    {r : Var (t₂ :: Γ) t₂ → Cp (t₂ :: Γ) t} {Q : Dn t → Prop} (hof : OpFreeExpr (LF e) = true)
    (hl : ∀ u, (LF e).eval ρ = .inl u → CE (l .zero) (.cons u ρ) Q Bl)
    (hr : ∀ v0, (LF e).eval ρ = .inr v0 → CE (r .zero) (.cons v0 ρ) Q Br) :
    CE (caseSumV e l r) ρ Q (max Bl Br) := cspec_caseSum_opFree hof hl hr
theorem cspecE2E_findMV (K : ℕ) {l : Ex Γ (.list a)} {p : Var (a :: Γ) a → Cp (a :: Γ) .bool}
    {Ql : List (Dn a) → Prop} {Q : Option (Dn a) → Prop} (hl : EE l ρ Ql Bl)
    (hp : ∀ xs, Ql xs → ∀ x ∈ xs.take K, CE (p .zero) (.cons x ρ) Tr Bp)
    (hQ : ∀ xs, Ql xs → Q none ∧ ∀ v0 ∈ xs.take K, Q (some v0)) :
    CE (findMV K l p) ρ Q (Bl + K * Bp) := cspec_findM K hl hp hQ
theorem cspecE2E_anyMV (K : ℕ) {l : Ex Γ (.list a)} {p : Var (a :: Γ) a → Cp (a :: Γ) .bool}
    {Ql : List (Dn a) → Prop} (hl : EE l ρ Ql Bl)
    (hp : ∀ xs, Ql xs → ∀ x ∈ xs.take K, CE (p .zero) (.cons x ρ) Tr Bp) :
    CE (anyMV K l p) ρ Tr (Bl + K * Bp) := cspec_anyM K hl hp

private theorem espec_cast_op_none {S₀ : Sig} {O₀ : Ops S₀} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} {I : Iface S₀ T} {E : TEmbed T T'}
    {tbl : OpQTbl O₀ T'} {stbl : SampQTbl I T'}
    {A : AnsPred (withOpQ I E tbl stbl)} {W : SiteD O₀ (withOpQ I E tbl stbl)}
    {Γ : List (Ty S₀)} {tD tC : Ty S₀} (o : O₀.Op) (ho : (tbl o).isSome = false)
    (hd : tD = O₀.dom o) (hc : O₀.cod o = tC) (a : Expr O₀ Γ tD) (ρ : Env Γ)
    {Qa : tD.denote → Prop} {Q : tC.denote → Prop} (ha : ESpec I E tbl stbl A W a ρ Qa Ba)
    (hop : ∀ x, Qa x → Q (castDen hc (O₀.eval o (castDen hd x))) ∧ W.f o (castDen hd x) ≤ Bo) :
    ESpec I E tbl stbl A W (castExpr hc (.op o (castExpr hd a))) ρ Q (Ba + Bo) := by
  cases hd; cases hc; exact espec_op_none o ho ha hop

/-- Generic `ESpecE2E` combinator for any `e2ePureOp op aE`. -/
theorem especE2E_pureOp (op : E2EPureOp) {aE : Ex Γ ((e2ePureOps ℓ).dom op)}
    {Qa : Dn ((e2ePureOps ℓ).dom op) → Prop} {Q : Dn ((e2ePureOps ℓ).cod op) → Prop}
    (ha : EE aE ρ Qa Ba)
    (hop : ∀ x, Qa x →
      Q (castDen (liftE2EOp_cod (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) (.inl op)).symm
        ((atomicPureOps ℓ Pt).eval (liftPureOp op)
          (castDen (liftE2EOp_dom (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
              (decT := MP.sp.decT) (encT := MP.sp.encT) (.inl op)) x))) ∧
      tightPureOpW ℓ Pt w (liftPureOp op)
        (castDen (liftE2EOp_dom (Pt := Pt) (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
            (decT := MP.sp.decT) (encT := MP.sp.encT) (.inl op)) x) ≤ Bo) :
    EE (e2ePureOp op aE) ρ Q (Ba + Bo) := by
  unfold ESpecE2E; dsimp only [e2ePureOp, liftE2EExpr]
  exact espec_cast_op_none (O₀ := atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT)
    (liftE2EOp (Pt := Pt) (.inl op)) rfl (liftE2EOp_dom (Pt := Pt) (.inl op))
    (liftE2EOp_cod (Pt := Pt) (.inl op)).symm _ ρ ha hop

theorem especE2E_pow8_tight (hPow8 : Pow8CodecOK MP hWin qcs)
    {pkE : Ex Γ (CryptoVerification.E2E.Costed.PB 32)}
    (hpk : EE pkE ρ (fun pk => pk.length ≤ 32) Ba) :
    EE (e2eCryptoOp .pow8 pkE) ρ (fun out => out.length ≤ 32) (Ba + 1300000) := by
  unfold ESpecE2E; dsimp only [e2eCryptoOp, liftE2EExpr, liftE2EOp]
  exact espec_cast_op _ _ _ _ ρ (espec_pow8_32_tight ℓ w MP hWin qcs hPow8 _ ρ hpk)

end ESpecE2EComb

/-! ### Shared `tightPureOpW` & `ESpecE2E` Pure-Op Leaf Bounds -/

section TightPureOpLeaves
variable {Pt : Type} [BitCodec Pt]

private theorem p32_val_eq : (32 : ℕ+).val = 32 := rfl

local macro "unfold_tpow" : tactic => `(tactic| (
  unfold tightPureOpW
  dsimp only [compSz, atomicPureOps, AtomicPureOp.cost, AtomicPureOp.dom, AtomicPureOp.cod,
    AtomicPureOp.eval, Ops.ioW, Ty.io, Sig.io, atomicSig, _root_.ReductionDsl.AtomicSort.io, PB,
    _root_.ReductionDsl.FinT, _root_.ReductionDsl.PU32, _root_.ReductionDsl.U32,
    _root_.ReductionDsl.BV256, _root_.ReductionDsl.IdKey, p32_val_eq]))

theorem tightPureOpW_finVal_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    {N : ℕ} (hN : N ≤ 2 ^ 32) (k : Fin N) : tightPureOpW ℓ Pt w (.finVal N) k ≤ 5000 := by
  have hd := bits_div_256_eq_zero_of_lt32 (lt_of_lt_of_le k.isLt hN); unfold_tpow; rw [hd]; bound_solve

theorem tightPureOpW_pbytesTakeK_le (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ)
    (k : ℕ+) (bs : SignalPqxdh.Bytes) :
    tightPureOpW ℓ Pt w (.pbytesTakeK k k) bs ≤ 50 * bs.length + 3250 * (k : ℕ) + 6400 := by
  unfold_tpow; have htake : (bs.take k.val).length ≤ k.val := List.length_take_le k.val bs; bound_solve

section E2EPureOpSpecs
variable [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {ℓ w : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w} {capS : ℕ}
  {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
  {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)} {Ba Bb cap L : ℕ}

local notation "EE" => ESpecE2E ℓ w MP hWin qcs
local notation "Ex" => E2EExpr ℓ MP
local notation "EPB" => CryptoVerification.E2E.Costed.PB
local notation "Tr" => (fun _ => True)

theorem especE2E_pbytesEq_short (m₁ m₂ : ℕ+) {aE : Ex Γ (.prod (EPB m₁) (EPB m₂))}
    (ha : EE aE ρ (fun p => min p.1.length p.2.length ≤ cap) Ba) (hcap : cap ≤ 1568) :
    EE (e2ePureOp (.pbytesEq m₁ m₂) aE) ρ Tr (Ba + 3500) :=
  especE2E_pureOp (.pbytesEq m₁ m₂) ha fun ⟨a, b⟩ hp => ⟨trivial, by
    change blobEqExtra w (BitCodec.encode a).length (BitCodec.encode b).length ≤ 3500
    have hB := blobEqExtra_pbytes_le w a b
    have hd : min a.length b.length / w ≤ 1568 / 64 :=
      (Nat.div_le_div_left hWin.1 (by decide)).trans (Nat.div_le_div_right (hp.trans hcap))
    bound_solve⟩

theorem especE2E_pbytesEq_pair_left (m₁ m₂ : ℕ+) (hcap : cap ≤ 1568) {a : Ex Γ (EPB m₁)}
    {b : Ex Γ (EPB m₂)} {Qb : SignalPqxdh.Bytes → Prop} (ha : EE a ρ (fun x => x.length ≤ cap) Ba)
    (hb : EE b ρ Qb Bb) : EE (e2ePureOp (.pbytesEq m₁ m₂) (.pair a b)) ρ Tr (Ba + Bb + 3500) :=
  especE2E_pbytesEq_short m₁ m₂ (especE2E_pair ha hb fun _ _ h1 _ => (Nat.min_le_left _ _).trans h1) hcap

theorem especE2E_pbytesEq_pair_right (m₁ m₂ : ℕ+) (hcap : cap ≤ 1568) {a : Ex Γ (EPB m₁)}
    {b : Ex Γ (EPB m₂)} {Qa : SignalPqxdh.Bytes → Prop} (ha : EE a ρ Qa Ba)
    (hb : EE b ρ (fun y => y.length ≤ cap) Bb) :
    EE (e2ePureOp (.pbytesEq m₁ m₂) (.pair a b)) ρ Tr (Ba + Bb + 3500) :=
  especE2E_pbytesEq_short m₁ m₂ (especE2E_pair ha hb fun _ _ _ h2 => (Nat.min_le_right _ _).trans h2) hcap

theorem especE2E_finVal {N : ℕ} (hN : N ≤ 2 ^ 32) {aE : Ex Γ (FinT N)} (ha : EE aE ρ Tr Ba) :
    EE (e2ePureOp (.finVal N) aE) ρ (fun y => y < 2 ^ 32) (Ba + 5000) :=
  especE2E_pureOp (.finVal N) ha fun k _ => ⟨lt_of_lt_of_le k.isLt hN, tightPureOpW_finVal_le ℓ Pt w hN k⟩

theorem especE2E_finEq {N : ℕ} (hN : N ≤ 2 ^ 32) {aE : Ex Γ (.prod (FinT N) (FinT N))}
    (ha : EE aE ρ Tr Ba) : EE (e2ePureOp (.finEq N) aE) ρ Tr (Ba + 10000) :=
  especE2E_pureOp (.finEq N) ha fun ab _ => ⟨trivial, by
    change tightPureOpW ℓ Pt w (.finEq N) ab ≤ 10000
    have h1 := bits_div_256_eq_zero_of_lt32 (lt_of_lt_of_le ab.1.isLt hN)
    have h2 := bits_div_256_eq_zero_of_lt32 (lt_of_lt_of_le ab.2.isLt hN)
    unfold_tpow; rw [h1, h2]; bound_solve⟩

theorem especE2E_pu32OfNat32 {aE : Ex Γ .nat} (ha : EE aE ρ (fun n => n < 2 ^ 32) Ba) :
    EE (e2ePureOp .pu32OfNat aE) ρ Tr (Ba + 5000) :=
  especE2E_pureOp .pu32OfNat ha fun n hn => ⟨trivial, by
    change tightPureOpW ℓ Pt w .pu32OfNat n ≤ 5000
    have hd := bits_div_256_eq_zero_of_lt32 hn; unfold_tpow; rw [hd]; bound_solve⟩

theorem especE2E_u32OfNat {aE : Ex Γ .nat} (ha : EE aE ρ (fun n => n < 2 ^ 64) Ba) :
    EE (e2ePureOp .u32OfNat aE) ρ Tr (Ba + 5000) :=
  especE2E_pureOp .u32OfNat ha fun n hn => ⟨trivial, by
    change tightPureOpW ℓ Pt w .u32OfNat n ≤ 5000
    have hd := bits_div_256_eq_zero_of_lt64 hn; unfold_tpow; rw [hd]; bound_solve⟩

theorem especE2E_pu32Eq {aE : Ex Γ (.prod PU32 PU32)} (ha : EE aE ρ Tr Ba) :
    EE (e2ePureOp .pu32Eq aE) ρ Tr (Ba + 8000) :=
  especE2E_pureOp .pu32Eq ha fun p _ =>
    ⟨trivial, by change tightPureOpW ℓ Pt w .pu32Eq p ≤ 8000; unfold_tpow; bound_solve⟩

theorem especE2E_pu32ToNat {aE : Ex Γ PU32} (ha : EE aE ρ Tr Ba) :
    EE (e2ePureOp .pu32ToNat aE) ρ (fun y => y < 2 ^ 32) (Ba + 55000) :=
  especE2E_pureOp .pu32ToNat ha fun u _ => ⟨u.toNat_lt, by
    change tightPureOpW ℓ Pt w .pu32ToNat u ≤ 55000
    have hd := bits_div_256_eq_zero_of_lt32 u.toNat_lt; unfold_tpow; rw [hd]; bound_solve⟩

theorem especE2E_u32Lit (u : BitVec 32) : EE (e2ePureOp (.u32Lit u) .unit) ρ Tr 5000 :=
  especE2E_le (especE2E_pureOp (.u32Lit u) (especE2E_opFree_true (e := .unit) rfl) fun _ _ =>
    ⟨trivial, by change tightPureOpW ℓ Pt w (.u32Lit u) () ≤ 5000; unfold_tpow; bound_solve⟩)
    (Nat.zero_add _).le

theorem especE2E_bv256ToPbytes32 {aE : Ex Γ BV256} (ha : EE aE ρ Tr Ba) :
    EE (e2ePureOp .bv256ToPbytes32 aE) ρ (fun out => out.length ≤ 32) (Ba + 60000) :=
  especE2E_pureOp .bv256ToPbytes32 ha fun bv _ =>
    ⟨by change (SignalPqxdh.word256ToBytes bv).length ≤ 32; simp [SignalPqxdh.word256ToBytes], by
      change tightPureOpW ℓ Pt w .bv256ToPbytes32 bv ≤ 60000
      have hlen : (SignalPqxdh.word256ToBytes bv).length = 32 := by simp [SignalPqxdh.word256ToBytes]
      unfold_tpow; rw [hlen]; bound_solve⟩

theorem especE2E_pbytesLit32 (val : SignalPqxdh.Bytes) (hv : val.length ≤ 32) :
    EE (e2ePureOp (.pbytesLit 32 val) .unit) ρ (fun out => out.length ≤ 32) 110000 :=
  especE2E_le (especE2E_pureOp (.pbytesLit 32 val) (especE2E_opFree_true (e := .unit) rfl)
    fun _ _ => ⟨hv, by change tightPureOpW ℓ Pt w (.pbytesLit 32 val) () ≤ 110000; unfold_tpow; bound_solve⟩)
    (Nat.zero_add _).le

theorem especE2E_pbytesLen32 {aE : Ex Γ (EPB 32)} (ha : EE aE ρ (fun x => x.length ≤ 32) Ba) :
    EE (e2ePureOp (.pbytesLen 32) aE) ρ (fun y => y ≤ 32) (Ba + 20000) :=
  especE2E_pureOp (.pbytesLen 32) ha fun bs hbs => ⟨hbs, by
    change tightPureOpW ℓ Pt w (.pbytesLen 32) bs ≤ 20000
    have hd := bits_div_256_eq_zero_of_lt64 (lt_of_le_of_lt hbs (by decide))
    have hb : bits 32 = 6 := by decide
    unfold_tpow; rw [hd, hb]; bound_solve⟩

theorem especE2E_pbytesToBv256 {aE : Ex Γ (EPB 32)} (ha : EE aE ρ (fun x => x.length ≤ 32) Ba) :
    EE (e2ePureOp .pbytesToBv256 aE) ρ Tr (Ba + 70000) :=
  especE2E_pureOp .pbytesToBv256 ha fun bs _ =>
    ⟨trivial, by change tightPureOpW ℓ Pt w .pbytesToBv256 bs ≤ 70000; unfold_tpow; bound_solve⟩

theorem especE2E_idKeyOfPbytes {aE : Ex Γ (EPB 32)} (ha : EE aE ρ (fun x => x.length ≤ 32) Ba) :
    EE (e2ePureOp .idKeyOfPbytes aE) ρ Tr (Ba + 70000) :=
  especE2E_pureOp .idKeyOfPbytes ha fun bs _ =>
    ⟨trivial, by change tightPureOpW ℓ Pt w .idKeyOfPbytes bs ≤ 70000; unfold_tpow; bound_solve⟩

theorem especE2E_pbytesCat_short (m n : ℕ+) (hm : m.val ≤ 160) (hn : n.val ≤ 32)
    {aE : Ex Γ (.prod (EPB m) (EPB n))}
    (ha : EE aE ρ (fun p => p.1.length ≤ m.val ∧ p.2.length ≤ n.val) Ba) :
    EE (e2ePureOp (.pbytesCat m n) aE) ρ (fun out => out.length ≤ m.val + n.val) (Ba + 350000) :=
  especE2E_pureOp (.pbytesCat m n) ha fun xy ⟨h1, h2⟩ =>
    ⟨by change (xy.1 ++ xy.2).length ≤ _; rw [List.length_append]; bound_solve, by
      change tightPureOpW ℓ Pt w (.pbytesCat m n) xy ≤ 350000
      have hcat : (xy.1 ++ xy.2).length = xy.1.length + xy.2.length := List.length_append
      unfold_tpow; rw [hcat]; bound_solve⟩

theorem especE2E_pbytesCons_short (b0 : UInt8) (w₀ : ℕ+) (hw₀ : w₀.val ≤ 1568)
    {aE : Ex Γ (EPB w₀)} (ha : EE aE ρ (fun x => x.length ≤ w₀.val) Ba) :
    EE (e2ePureOp (.pbytesCons b0 w₀) aE) ρ (fun out => out.length ≤ w₀.val + 1) (Ba + 2700000) :=
  especE2E_pureOp (.pbytesCons b0 w₀) ha fun x hx =>
    ⟨by change (b0 :: x).length ≤ _; list_solve, by
      change tightPureOpW ℓ Pt w (.pbytesCons b0 w₀) x ≤ 2700000
      unfold_tpow; simp only [List.length_cons]; bound_solve⟩

theorem especE2E_pbytesCons1568_wire (b0 : UInt8) {aE : Ex Γ (EPB 1568)}
    (ha : EE aE ρ (fun x => 9 * x.length ≤ L) Ba) :
    EE (e2ePureOp (.pbytesCons b0 1568) aE) ρ (fun out => 9 * out.length ≤ L + 9)
      (Ba + 12 * L + 2600000) := by
  refine especE2E_le (especE2E_pureOp (.pbytesCons b0 1568) (Bo := 12 * L + 2600000) ha
    fun x hx => ?_) (by bound_solve)
  change SignalPqxdh.Bytes at x; change 9 * x.length ≤ L at hx
  refine ⟨by change 9 * (b0 :: x).length ≤ _; simp only [List.length_cons]; bound_solve, ?_⟩
  change tightPureOpW ℓ Pt w (.pbytesCons b0 1568) x ≤ 12 * L + 2600000
  unfold_tpow; have h1568 : (1568 : ℕ+).val = 1568 := rfl
  simp only [h1568, List.length_cons]; bound_solve

theorem especE2E_pbytesWiden_short (w₀ d : ℕ+) (hw₀ : w₀.val ≤ 160) (hd : d.val ≤ 1536)
    {aE : Ex Γ (EPB w₀)} (ha : EE aE ρ (fun x => x.length ≤ cap) Ba) (hcap : cap ≤ 160) :
    EE (e2ePureOp (.pbytesWiden w₀ d) aE) ρ (fun out => out.length ≤ cap) (Ba + 2800000) :=
  especE2E_pureOp (.pbytesWiden w₀ d) ha fun x hx =>
    ⟨hx, by have hx' : x.length ≤ 160 := hx.trans hcap
            change tightPureOpW ℓ Pt w (.pbytesWiden w₀ d) x ≤ 2800000; unfold_tpow; bound_solve⟩

theorem especE2E_pbytesLen_wire (w₀ : ℕ+) (hw₀ : w₀.val ≤ 1568) {aE : Ex Γ (EPB w₀)}
    {P0 : SignalPqxdh.Bytes → Prop} (ha : EE aE ρ (fun x => 9 * x.length ≤ L ∧ P0 x) Ba) :
    EE (e2ePureOp (.pbytesLen w₀) aE) ρ (fun y => ∃ x, P0 x ∧ y = x.length)
      (Ba + 12 * L + 120000) := by
  refine especE2E_le (especE2E_pureOp (.pbytesLen w₀) (Bo := 12 * L + 120000) ha
    fun x ⟨hxL, hxP⟩ => ?_) (by bound_solve)
  have hbw : bits w₀.val ≤ 12 := by
    unfold bits; have := Nat.log_mono_right (b := 2) hw₀
    have : Nat.log 2 1568 = 10 := by decide
    bound_solve
  have hbx := bits_le_self_add_one x.length
  exact ⟨⟨x, hxP, rfl⟩,
    by change tightPureOpW ℓ Pt w (.pbytesLen w₀) x ≤ 12 * L + 120000; unfold_tpow; bound_solve⟩

end E2EPureOpSpecs
end TightPureOpLeaves

/-! ## §3C. Generic Static Cost Lower-Bound Combinators & `cost_lb_walk` `MetaM` Tactic -/

section StaticCostLB
variable {S₀ : Sig} {O₀ : Ops S₀} {ι : Type} {T₀ : OracleSpec ι} {I₀ : Iface S₀ T₀}
  {Γ Γ₁ Γ₂ : List (Ty S₀)} {a b t t₁ t₂ : Ty S₀}
  {K m m₁ m₂ ma mb mc md me mf ml mn mp mr ms k : ℕ}

local notation "EX" => Expr O₀
local notation "CP" => Comp O₀ I₀

theorem costLB_e_op {o : O₀.Op} {a : EX Γ (O₀.dom o)} (ha : m ≤ a.cost) (ho : k ≤ O₀.cost o) :
    m + k ≤ (Expr.op o a).cost := Nat.add_le_add ha ho
theorem costLB_e_not {a : EX Γ .bool} (h : m ≤ a.cost) :
    m ≤ (Expr.not a).cost := h.trans (Nat.le_succ _)
theorem costLB_e_fst {a : EX Γ (.prod t₁ t₂)} (h : m ≤ a.cost) :
    m ≤ (Expr.fst a).cost := h.trans (Nat.le_succ _)
theorem costLB_e_snd {a : EX Γ (.prod t₁ t₂)} (h : m ≤ a.cost) :
    m ≤ (Expr.snd a).cost := h.trans (Nat.le_succ _)
theorem costLB_e_inl {a : EX Γ t₁} (h : m ≤ a.cost) :
    m ≤ (Expr.inl (u := t₂) a).cost := h.trans (Nat.le_succ _)
theorem costLB_e_inr {a : EX Γ t₂} (h : m ≤ a.cost) :
    m ≤ (Expr.inr (t := t₁) a).cost := h.trans (Nat.le_succ _)
theorem costLB_e_some {a : EX Γ t} (h : m ≤ a.cost) :
    m ≤ (Expr.some a).cost := h.trans (Nat.le_succ _)
theorem costLB_e_len {a : EX Γ (.list t)} (h : m ≤ a.cost) :
    m ≤ (Expr.len a).cost := h.trans (Nat.le_succ _)
theorem costLB_e_pair {a : EX Γ t₁} {b : EX Γ t₂} (h₁ : m₁ ≤ a.cost) (h₂ : m₂ ≤ b.cost) :
    m₁ + m₂ ≤ (Expr.pair a b).cost := (Nat.add_le_add h₁ h₂).trans (Nat.le_succ _)
theorem costLB_e_and {a b : EX Γ .bool} (h₁ : m₁ ≤ a.cost) (h₂ : m₂ ≤ b.cost) :
    m₁ + m₂ ≤ (Expr.and a b).cost := (Nat.add_le_add h₁ h₂).trans (Nat.le_succ _)
theorem costLB_e_eqN {a b : EX Γ .nat} (h₁ : m₁ ≤ a.cost) (h₂ : m₂ ≤ b.cost) :
    m₁ + m₂ ≤ (Expr.eqN a b).cost := (Nat.add_le_add h₁ h₂).trans (Nat.le_succ _)
theorem costLB_e_cons {a : EX Γ t} {b : EX Γ (.list t)} (h₁ : m₁ ≤ a.cost) (h₂ : m₂ ≤ b.cost) :
    m₁ + m₂ ≤ (Expr.cons a b).cost := (Nat.add_le_add h₁ h₂).trans (Nat.le_succ _)
theorem costLB_e_letE {x : EX Γ a} {b : EX (a :: Γ) t} (h₁ : m₁ ≤ x.cost) (h₂ : m₂ ≤ b.cost) :
    m₁ + m₂ ≤ (Expr.letE x b).cost := (Nat.add_le_add h₁ h₂).trans (Nat.le_succ _)
theorem costLB_e_ite_max {c : EX Γ .bool} {a b : EX Γ t} (hc : mc ≤ c.cost) (ha : ma ≤ a.cost)
    (hb : mb ≤ b.cost) : mc + max ma mb ≤ (Expr.ite c a b).cost :=
  (Nat.add_le_add hc (max_le_max ha hb)).trans (Nat.le_succ _)
theorem costLB_e_caseOpt_max {e : EX Γ (.opt a)} {n : EX Γ t} {s : EX (a :: Γ) t}
    (he : me ≤ e.cost) (hn : mn ≤ n.cost) (hs : ms ≤ s.cost) :
    me + max mn ms ≤ (Expr.caseOpt e n s).cost :=
  (Nat.add_le_add he (max_le_max hn hs)).trans (Nat.le_succ _)
theorem costLB_e_caseSum_max {e : EX Γ (.sum t₁ t₂)} {l : EX (t₁ :: Γ) t} {r : EX (t₂ :: Γ) t}
    (he : me ≤ e.cost) (hl : ml ≤ l.cost) (hr : mr ≤ r.cost) :
    me + max ml mr ≤ (Expr.caseSum e l r).cost :=
  (Nat.add_le_add he (max_le_max hl hr)).trans (Nat.le_succ _)
theorem costLB_e_findB {l : EX Γ (.list a)} {p : EX (a :: Γ) .bool} (hl : ml ≤ l.cost)
    (hp : mp ≤ p.cost) : ml + K * (mp + 1) ≤ (Expr.findB K l p).cost :=
  (Nat.add_le_add hl (Nat.mul_le_mul_left K (Nat.add_le_add_right hp 1))).trans (Nat.le_succ _)
theorem costLB_e_anyB {l : EX Γ (.list a)} {p : EX (a :: Γ) .bool} (hl : ml ≤ l.cost)
    (hp : mp ≤ p.cost) : ml + K * (mp + 1) ≤ (Expr.anyB K l p).cost :=
  (Nat.add_le_add hl (Nat.mul_le_mul_left K (Nat.add_le_add_right hp 1))).trans (Nat.le_succ _)
theorem costLB_e_mapB_f {l : EX Γ (.list a)} {f : EX (a :: Γ) b} (hf : mf ≤ f.cost) :
    K * (mf + 1) ≤ (Expr.mapB K l f).cost :=
  ((Nat.mul_le_mul_left K (Nat.add_le_add_right hf 1)).trans (Nat.le_add_left _ _)).trans
    (Nat.le_succ _)
theorem costLB_e_foldrB_f {l : EX Γ (.list a)} {z : EX Γ b} {f : EX (a :: b :: Γ) b}
    (hf : mf ≤ f.cost) : K * (mf + 1) ≤ (Expr.foldrB K l z f).cost :=
  ((Nat.mul_le_mul_left K (Nat.add_le_add_right hf 1)).trans (Nat.le_add_left _ _)).trans
    (Nat.le_succ _)

theorem costLB_c_ret {e : EX Γ t} (h : m ≤ e.cost) :
    m + 1 ≤ (Comp.ret (I := I₀) e).cost := Nat.add_le_add_right h 1
theorem costLB_c_bind {c : CP Γ a} {k : CP (a :: Γ) b} (h₁ : m₁ ≤ c.cost) (h₂ : m₂ ≤ k.cost) :
    m₁ + m₂ + 1 ≤ (Comp.bind c k).cost := Nat.add_le_add_right (Nat.add_le_add h₁ h₂) 1
theorem costLB_c_bind_l {c : CP Γ a} {k : CP (a :: Γ) b} (h : m ≤ c.cost) :
    m + 1 ≤ (Comp.bind c k).cost := Nat.add_le_add_right (h.trans (Nat.le_add_right _ _)) 1
theorem costLB_c_bind_r {c : CP Γ a} {k : CP (a :: Γ) b} (h : m ≤ k.cost) :
    m + 1 ≤ (Comp.bind c k).cost := Nat.add_le_add_right (h.trans (Nat.le_add_left _ _)) 1
theorem costLB_c_ite_max {b : EX Γ .bool} {c d : CP Γ t} (hb : mb ≤ b.cost) (hc : mc ≤ c.cost)
    (hd : md ≤ d.cost) : mb + max mc md + 1 ≤ (Comp.ite b c d).cost :=
  Nat.add_le_add_right (Nat.add_le_add hb (max_le_max hc hd)) 1
theorem costLB_c_ite_l {b : EX Γ .bool} {c d : CP Γ t} (h : m ≤ c.cost) :
    m + 1 ≤ (Comp.ite b c d).cost :=
  Nat.add_le_add_right ((h.trans (Nat.le_max_left _ _)).trans (Nat.le_add_left _ _)) 1
theorem costLB_c_ite_r {b : EX Γ .bool} {c d : CP Γ t} (h : m ≤ d.cost) :
    m + 1 ≤ (Comp.ite b c d).cost :=
  Nat.add_le_add_right ((h.trans (Nat.le_max_right _ _)).trans (Nat.le_add_left _ _)) 1
theorem costLB_c_caseOpt_max {e : EX Γ (.opt a)} {n : CP Γ t} {s : CP (a :: Γ) t}
    (he : me ≤ e.cost) (hn : mn ≤ n.cost) (hs : ms ≤ s.cost) :
    me + max mn ms + 1 ≤ (Comp.caseOpt e n s).cost :=
  Nat.add_le_add_right (Nat.add_le_add he (max_le_max hn hs)) 1
theorem costLB_c_caseOpt_n {e : EX Γ (.opt a)} {n : CP Γ t} {s : CP (a :: Γ) t} (h : m ≤ n.cost) :
    m + 1 ≤ (Comp.caseOpt e n s).cost :=
  Nat.add_le_add_right ((h.trans (Nat.le_max_left _ _)).trans (Nat.le_add_left _ _)) 1
theorem costLB_c_caseOpt_s {e : EX Γ (.opt a)} {n : CP Γ t} {s : CP (a :: Γ) t} (h : m ≤ s.cost) :
    m + 1 ≤ (Comp.caseOpt e n s).cost :=
  Nat.add_le_add_right ((h.trans (Nat.le_max_right _ _)).trans (Nat.le_add_left _ _)) 1
theorem costLB_c_caseSum_max {e : EX Γ (.sum t₁ t₂)} {l : CP (t₁ :: Γ) t} {r : CP (t₂ :: Γ) t}
    (he : me ≤ e.cost) (hl : ml ≤ l.cost) (hr : mr ≤ r.cost) :
    me + max ml mr + 1 ≤ (Comp.caseSum e l r).cost :=
  Nat.add_le_add_right (Nat.add_le_add he (max_le_max hl hr)) 1
theorem costLB_c_caseSum_l {e : EX Γ (.sum t₁ t₂)} {l : CP (t₁ :: Γ) t} {r : CP (t₂ :: Γ) t}
    (h : m ≤ l.cost) : m + 1 ≤ (Comp.caseSum e l r).cost :=
  Nat.add_le_add_right ((h.trans (Nat.le_max_left _ _)).trans (Nat.le_add_left _ _)) 1
theorem costLB_c_caseSum_r {e : EX Γ (.sum t₁ t₂)} {l : CP (t₁ :: Γ) t} {r : CP (t₂ :: Γ) t}
    (h : m ≤ r.cost) : m + 1 ≤ (Comp.caseSum e l r).cost :=
  Nat.add_le_add_right ((h.trans (Nat.le_max_right _ _)).trans (Nat.le_add_left _ _)) 1
theorem costLB_c_sample_e {s : I₀.smp.Samp} {e : EX Γ (I₀.smp.sDom s)} (h : m ≤ e.cost) :
    m ≤ (Comp.sample s e).cost := h.trans (Nat.le_add_right _ _)
theorem costLB_c_query_e {g : I₀.Tag} {e : EX Γ (I₀.dom g)} (h : m ≤ e.cost) :
    m ≤ (Comp.query g e).cost := h.trans (Nat.le_add_right _ _)
theorem costLB_c_findM_p {l : EX Γ (.list a)} {p : CP (a :: Γ) .bool} (hp : mp ≤ p.cost) :
    K * (mp + 1) + 1 ≤ (Comp.findM K l p).cost :=
  Nat.add_le_add_right ((Nat.mul_le_mul_left K (Nat.add_le_add_right hp 1)).trans (Nat.le_add_left _ _)) 1
theorem costLB_c_anyM_p {l : EX Γ (.list a)} {p : CP (a :: Γ) .bool} (hp : mp ≤ p.cost) :
    K * (mp + 1) + 1 ≤ (Comp.anyM K l p).cost :=
  Nat.add_le_add_right ((Nat.mul_le_mul_left K (Nat.add_le_add_right hp 1)).trans (Nat.le_add_left _ _)) 1
theorem costLB_c_mapM_f {l : EX Γ (.list a)} {f : CP (a :: Γ) b} (hf : mf ≤ f.cost) :
    K * (mf + 1) + 1 ≤ (Comp.mapM K l f).cost :=
  Nat.add_le_add_right ((Nat.mul_le_mul_left K (Nat.add_le_add_right hf 1)).trans (Nat.le_add_left _ _)) 1
theorem costLB_c_castComp {h : t₁ = t₂} {c : CP Γ t₁} (hm : m ≤ c.cost) :
    m ≤ (castComp h c).cost := by rw [castComp_cost]; exact hm
theorem costLB_e_castExpr {h : t₁ = t₂} {e : EX Γ t₁} (hm : m ≤ e.cost) :
    m ≤ (castExpr h e).cost := by rw [castExpr_cost]; exact hm
theorem costLB_c_wk1Comp {c : CP [a] b} (hm : m ≤ c.cost) :
    m ≤ (wk1Comp (Γ := Γ) c).cost := by rw [wk1Comp_cost]; exact hm
theorem costLB_c_renComp {ξ : ∀ {u}, Var Γ₁ u → Var Γ₂ u} {c : CP Γ₁ t} (hm : m ≤ c.cost) :
    m ≤ (renComp ξ c).cost := by rw [renComp_cost]; exact hm
theorem costLB_e_renExpr {ξ : ∀ {u}, Var Γ₁ u → Var Γ₂ u} {e : EX Γ₁ t} (hm : m ≤ e.cost) :
    m ≤ (renExpr ξ e).cost := by rw [renExpr_cost]; exact hm
theorem costLB_e_castExprTy {h : t₁ = t₂} {e : EX Γ t₁} (hm : m ≤ e.cost) :
    m ≤ (castExprTy h e).cost := by rw [castExprTy_cost]; exact hm

section StaticCostLBE2E
variable {ℓ : ℕ} {Pt : Type} {P : Primitives} {C : Crypto} {K : MlKem}
  {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
  {Γe : List (Ty (e2eSig ℓ))} {Γa : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (e2eSig ℓ)}

local notation "EEx" => Expr (e2eOps ℓ P C K decT encT)
local notation "ECp" => Comp (e2eOps ℓ P C K decT encT) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)

theorem costLB_c_liftSessionComp {c : ECp Γe t} (hm : m ≤ c.cost) :
    m ≤ (liftSessionComp (Pt := Pt) c).cost := by rw [liftSessionComp_cost]; exact hm
theorem costLB_e_liftE2EExpr {e : EEx Γe t} (hm : m ≤ e.cost) :
    m ≤ (liftE2EExpr (Pt := Pt) e).cost := by rw [liftE2EExpr_cost]; exact hm
theorem costLB_c_lift1Comp_both {argE : Expr (atomicE2EOps ℓ P C K decT encT) Γa (liftTy (Pt := Pt) a)}
    {body : ECp [a] b} (he : me ≤ argE.cost) (hb : mb ≤ body.cost) :
    me + mb + 2 ≤ (lift1Comp argE body).cost := by
  dsimp only [lift1Comp]; simp only [Comp.cost, wk1Comp_cost, liftSessionComp_cost]; bound_solve
theorem costLB_c_liftE2ECoinComp {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {hsmp : I.smp = _root_.ReductionDsl.atomicBaseSamplers ℓ Pt}
    {c : Comp (e2eOps ℓ P C K decT encT) (stepAIface ℓ (emptyTargetE2EIface ℓ)) Γe t}
    (hm : m ≤ c.cost) : m ≤ (liftE2ECoinComp (Pt := Pt) I hsmp c).cost := by
  rw [liftE2ECoinComp_cost]; exact hm
theorem costLB_e_liftE2EExprDr {e : EEx Γe t} (hm : m ≤ e.cost) :
    m ≤ (Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr (Pt := Pt) e).cost := by
  rw [Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr_cost]; exact hm
theorem costLB_e_appLiftE {f : EEx [a] b}
    {argE : Expr (atomicE2EOps ℓ P C K decT encT) Γa (liftTy (Pt := Pt) a)} (hm : m ≤ f.cost) :
    m ≤ (appLiftE f argE).cost := by rw [appLiftE_cost]; bound_solve

end StaticCostLBE2E
end StaticCostLB

section MetaAutomation

open Lean.Meta Lean.Elab.Tactic

private meta def hasLargeNatLit (e : Lean.Expr) : Bool :=
  (e.find? fun | .lit (.natVal n) => n ≥ 100000000 | _ => false).isSome

syntax (name := dynxArithTac) "dynx_arith" : tactic

elab_rules : tactic
  | `(tactic| dynx_arith) => do
      try evalTactic (← `(tactic|
        simp only [Nat.zero_add, Nat.add_zero, Nat.mul_zero, Nat.zero_mul,
          Nat.zero_max, Nat.max_zero, max_self]))
      catch _ => pure ()
      let g ← getMainGoal
      let ty ← g.withContext do Lean.instantiateMVars (← g.getType)
      if hasLargeNatLit ty then
        try evalTactic (← `(tactic| linarith)) catch _ => evalTactic (← `(tactic| omega))
      else
        try evalTactic (← `(tactic| omega)) catch _ => evalTactic (← `(tactic| linarith))

private meta structure CostHint where
  target : Lean.Expr
  lb : Lean.Expr
  proof : Lean.Expr
  isComp : Bool

private meta def extractCostHint? (hProof : Lean.Expr) : Lean.Meta.MetaM (Option CostHint) := do
  let ty := (← Lean.instantiateMVars (← inferType hProof)).cleanupAnnotations
  if ty.isAppOfArity ``LE.le 4 then
    let args := ty.getAppArgs; let lb := args[2]!; let rhs := args[3]!.cleanupAnnotations
    if rhs.isAppOf ``Comp.cost then
      return some { target := rhs.getAppArgs.back!, lb, proof := hProof, isComp := true }
    else if rhs.isAppOf ``Expr.cost then
      return some { target := rhs.getAppArgs.back!, lb, proof := hProof, isComp := false }
  return none

private meta def costDefaultUnfolds : Array Lean.Name := #[
  ``eLet, ``eCaseOpt, ``eCaseSum, ``eFind, ``eAny, ``eMap, ``orE, ``isSomeE, ``isNoneE,
  ``optMapE, ``natEqE, ``bindV, ``letV, ``caseOptV, ``caseSumV, ``findMV, ``anyMV, ``mapMV,
  ``e2ePureOp, ``e2eCryptoOp]

private meta partial def evalNatValFull? (e : Lean.Expr) : Lean.Meta.MetaM (Option Nat) := do
  let e := (← withTransparency .default <| whnf e).cleanupAnnotations
  if let .lit (.natVal n) := e then return some n
  if e.isAppOfArity ``Nat.zero 0 then return some 0
  if e.isAppOfArity ``Nat.succ 1 then return (← evalNatValFull? e.appArg!).map (· + 1)
  if e.isAppOfArity ``Nat.add 2 then
    return Option.map₂ (· + ·) (← evalNatValFull? e.appFn!.appArg!) (← evalNatValFull? e.appArg!)
  if e.isAppOfArity ``Nat.mul 2 then
    return Option.map₂ (· * ·) (← evalNatValFull? e.appFn!.appArg!) (← evalNatValFull? e.appArg!)
  return none

private meta def natLitVal? (e : Lean.Expr) : Option Nat :=
  match e.cleanupAnnotations with | .lit (.natVal n) => some n | _ => none

private meta def matchCostHint? (hints : Array CostHint) (isComp : Bool) (t : Lean.Expr) :
    Lean.Meta.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let tHead? := t.getAppFn.constName?
  for h in hints do
    if h.isComp == isComp && h.target.getAppFn.constName? == tHead? then
      let st ← Lean.saveState
      if (← withTransparency .default <| isDefEq h.target t) then
        return some (← Lean.instantiateMVars h.lb, ← Lean.instantiateMVars h.proof)
      Lean.restoreState st
  return none

private meta def tryUnfoldHead? (unfolds : Array Lean.Name) (t : Lean.Expr) :
    Lean.Meta.MetaM (Option Lean.Expr) := do
  if let .const nm _ := t.getAppFn then
    if unfolds.contains nm || costDefaultUnfolds.contains nm then
      if let some u ← unfoldDefinition? t then return some (Lean.Expr.headBeta u)
  return none

private meta def applyCostLem (lem : Lean.Name) (target : Lean.Expr) (isComp : Bool)
    (subProofs : Array Lean.Expr) : Lean.Meta.MetaM (Lean.Expr × Lean.Expr) := do
  let lbM ← mkFreshExprMVar (Lean.mkConst ``Nat)
  let costFn := if isComp then ``Comp.cost else ``Expr.cost
  let m ← mkFreshExprMVar (← mkAppM ``LE.le #[lbM, ← mkAppM costFn #[target]])
  let proofGoals ← (← m.mvarId!.applyConst lem).filterM fun g => do isProp (← g.getType)
  if proofGoals.length != subProofs.size then
    throwError "cost_lb_walk: {lem} expected {proofGoals.length} subgoals, got {subProofs.size}"
  for (sg, sp) in proofGoals.zip subProofs.toList do
    if !(← isDefEq (← sg.getType) (← inferType sp)) then
      throwError "cost_lb_walk: {lem} subgoal mismatch"
    sg.assign sp
  return (← Lean.instantiateMVars lbM, ← Lean.instantiateMVars m)

private meta def mkZeroCost (isComp : Bool) (arg : Lean.Expr) : Lean.Meta.MetaM Lean.Expr := do
  mkAppM ``Nat.zero_le #[← mkAppM (if isComp then ``Comp.cost else ``Expr.cost) #[arg]]

private meta partial def normCostHead (unfolds : Array Lean.Name) (unfoldSelf : Bool)
    (t : Lean.Expr) : Lean.Meta.MetaM Lean.Expr := do
  let cur := t.headBeta.cleanupAnnotations
  if let .letE _ _ v b _ := cur then return ← normCostHead unfolds unfoldSelf (b.instantiate1 v)
  if cur.isApp && cur.getAppFn.isLet then
    let .letE _ _ v b _ := cur.getAppFn | return cur
    return ← normCostHead unfolds unfoldSelf (Lean.mkAppN (b.instantiate1 v) cur.getAppArgs)
  if cur.isProj || (cur.isApp && cur.getAppFn.isProj) then
    let (pExpr, appArgs) := if cur.isProj then (cur, #[]) else (cur.getAppFn, cur.getAppArgs)
    if let some r ← Lean.Meta.reduceProj? pExpr then
      return ← normCostHead unfolds unfoldSelf (Lean.mkAppN r appArgs)
    let .proj sName idx s := pExpr | return cur
    let s' ← normCostHead unfolds true s
    if s' != s then
      let rebuilt := Lean.Expr.proj sName idx s'
      if let some r ← Lean.Meta.reduceProj? rebuilt then
        return ← normCostHead unfolds unfoldSelf (Lean.mkAppN r appArgs)
      return Lean.mkAppN rebuilt appArgs
    return cur
  let mut cur := cur
  if let .const nm _ := cur.getAppFn then
    if let some info ← Lean.getProjectionFnInfo? nm then
      let args := cur.getAppArgs
      if info.numParams < args.size then
        let s := args[info.numParams]!
        let s' ← normCostHead unfolds true s
        let rebuilt := if s' != s then Lean.mkAppN cur.getAppFn (args.set! info.numParams s') else cur
        if let some u ← unfoldDefinition? rebuilt then
          let u := u.headBeta.cleanupAnnotations
          if u.isProj || (u.isApp && u.getAppFn.isProj) then
            let (pE, aA) := if u.isProj then (u, #[]) else (u.getAppFn, u.getAppArgs)
            if let some r ← Lean.Meta.reduceProj? pE then
              return ← normCostHead unfolds unfoldSelf (Lean.mkAppN r aA)
          else if u != cur && u != rebuilt then return ← normCostHead unfolds unfoldSelf u
        cur := rebuilt
    if unfoldSelf then
      if let some u ← tryUnfoldHead? unfolds cur then
        let u := u.cleanupAnnotations
        if u != cur then return ← normCostHead unfolds true u
      else if (← Lean.isReducible nm) then
        if let some u ← unfoldDefinition? cur then
          let u := u.headBeta.cleanupAnnotations
          if u != cur then return ← normCostHead unfolds true u
  return cur

private meta def exprUnaryLems : Array (Lean.Name × Lean.Name × Nat) := #[
  (``castExpr, ``costLB_e_castExpr, 1), (``liftE2EExpr, ``costLB_e_liftE2EExpr, 1),
  (``Computational.Proofs.E2E.Dsl.HaltedDrSessionLifter.liftE2EExpr, ``costLB_e_liftE2EExprDr, 1),
  (``castExprTy, ``costLB_e_castExprTy, 1), (``appLiftE, ``costLB_e_appLiftE, 2),
  (``renExpr, ``costLB_e_renExpr, 1), (``Expr.not, ``costLB_e_not, 1), (``Expr.fst, ``costLB_e_fst, 1),
  (``Expr.snd, ``costLB_e_snd, 1), (``Expr.inl, ``costLB_e_inl, 1), (``Expr.inr, ``costLB_e_inr, 1),
  (``Expr.some, ``costLB_e_some, 1), (``Expr.len, ``costLB_e_len, 1)]

private meta def exprBinLems : Array (Lean.Name × Lean.Name) := #[
  (``Expr.pair, ``costLB_e_pair), (``Expr.and, ``costLB_e_and), (``Expr.eqN, ``costLB_e_eqN),
  (``Expr.cons, ``costLB_e_cons), (``Expr.letE, ``costLB_e_letE)]

private meta def exprTriLems : Array (Lean.Name × Lean.Name) := #[
  (``Expr.ite, ``costLB_e_ite_max), (``Expr.caseOpt, ``costLB_e_caseOpt_max), (``Expr.caseSum, ``costLB_e_caseSum_max)]

private meta def compUnaryLems : Array (Lean.Name × Lean.Name × Bool) := #[
  (``Comp.ret, ``costLB_c_ret, false), (``Comp.sample, ``costLB_c_sample_e, false),
  (``Comp.query, ``costLB_c_query_e, false), (``castComp, ``costLB_c_castComp, true),
  (``wk1Comp, ``costLB_c_wk1Comp, true), (``liftSessionComp, ``costLB_c_liftSessionComp, true),
  (``renComp, ``costLB_c_renComp, true), (``liftE2ECoinComp, ``costLB_c_liftE2ECoinComp, true)]

private meta def compTriLems : Array (Lean.Name × Lean.Name × Lean.Name × Lean.Name) := #[
  (``Comp.ite, ``costLB_c_ite_l, ``costLB_c_ite_r, ``costLB_c_ite_max),
  (``Comp.caseOpt, ``costLB_c_caseOpt_n, ``costLB_c_caseOpt_s, ``costLB_c_caseOpt_max),
  (``Comp.caseSum, ``costLB_c_caseSum_l, ``costLB_c_caseSum_r, ``costLB_c_caseSum_max)]

private meta def compLoopLems : Array (Lean.Name × Lean.Name) := #[
  (``Comp.findM, ``costLB_c_findM_p), (``Comp.anyM, ``costLB_c_anyM_p), (``Comp.mapM, ``costLB_c_mapM_f)]

private meta def dropSmallerLit (r1 r2 : Option (Lean.Expr × Lean.Expr)) :
    Option (Lean.Expr × Lean.Expr) × Option (Lean.Expr × Lean.Expr) :=
  match r1, r2 with
  | some (m1, p1), some (m2, p2) =>
      match natLitVal? m1, natLitVal? m2 with
      | some n1, some n2 => if n1 ≥ n2 then (some (m1, p1), none) else (none, some (m2, p2))
      | _, _ => (some (m1, p1), some (m2, p2))
  | a, b => (a, b)

mutual

private meta partial def synthExprCostLB (hints : Array CostHint) (unfolds : Array Lean.Name)
    (e : Lean.Expr) : Lean.Meta.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let e ← normCostHead unfolds false e
  if let some res ← matchCostHint? hints false e then return some res
  if let some u ← tryUnfoldHead? unfolds e then return ← synthExprCostLB hints unfolds u
  let .const nm _ := e.getAppFn | return none
  let args := e.getAppArgs; let n := args.size
  if nm == ``Expr.op && n == 5 then
    let rArg ← synthExprCostLB hints unfolds args[4]!
    let costApp ← mkAppM ``Ops.cost #[args[1]!, args[3]!]
    let k? := (← evalNatValFull? costApp).filter (· > 0)
    if rArg.isNone && k?.isNone then return none
    let pa ← match rArg with | some (_, p) => pure p | none => mkZeroCost false args[4]!
    let po ← if let some k := k? then
        Lean.Meta.mkExpectedTypeHint (← mkAppM ``Nat.le_refl #[Lean.mkNatLit k])
          (← mkAppM ``LE.le #[Lean.mkNatLit k, costApp])
      else mkAppM ``Nat.zero_le #[costApp]
    return some (← applyCostLem ``costLB_e_op e false #[pa, po])
  if let some (_, lem, off) := exprUnaryLems.find? (·.1 == nm) then
    if n ≥ off then
      if let some (_, p) ← synthExprCostLB hints unfolds args[n - off]! then
        return some (← applyCostLem lem e false #[p])
    return none
  if let some (_, lem) := exprBinLems.find? (·.1 == nm) then
    if n < 2 then return none
    let r1 ← synthExprCostLB hints unfolds args[n - 2]!; let r2 ← synthExprCostLB hints unfolds args[n - 1]!
    if r1.isNone && r2.isNone then return none
    let p1 ← match r1 with | some (_, p) => pure p | none => mkZeroCost false args[n - 2]!
    let p2 ← match r2 with | some (_, p) => pure p | none => mkZeroCost false args[n - 1]!
    return some (← applyCostLem lem e false #[p1, p2])
  if let some (_, lem) := exprTriLems.find? (·.1 == nm) then
    if n < 3 then return none
    let rc ← synthExprCostLB hints unfolds args[n - 3]!
    let (r1, r2) := dropSmallerLit (← synthExprCostLB hints unfolds args[n - 2]!)
      (← synthExprCostLB hints unfolds args[n - 1]!)
    if rc.isNone && r1.isNone && r2.isNone then return none
    let pc ← match rc with | some (_, p) => pure p | none => mkZeroCost false args[n - 3]!
    let p1 ← match r1 with | some (_, p) => pure p | none => mkZeroCost false args[n - 2]!
    let p2 ← match r2 with | some (_, p) => pure p | none => mkZeroCost false args[n - 1]!
    return some (← applyCostLem lem e false #[pc, p1, p2])
  if (nm == ``Expr.findB || nm == ``Expr.anyB || nm == ``Expr.mapB) && n ≥ 3 then
    let some (_, pp) ← synthExprCostLB hints unfolds args[n - 1]! | return none
    if nm == ``Expr.mapB then return some (← applyCostLem ``costLB_e_mapB_f e false #[pp])
    let pl ← match ← synthExprCostLB hints unfolds args[n - 2]! with
      | some (_, p) => pure p | none => mkZeroCost false args[n - 2]!
    return some (← applyCostLem (if nm == ``Expr.findB then ``costLB_e_findB else ``costLB_e_anyB) e false #[pl, pp])
  if nm == ``Expr.foldrB && n ≥ 4 then
    if let some (_, pf) ← synthExprCostLB hints unfolds args[n - 1]! then
      return some (← applyCostLem ``costLB_e_foldrB_f e false #[pf])
  return none

private meta partial def synthCompCostLB (hints : Array CostHint) (unfolds : Array Lean.Name)
    (c : Lean.Expr) : Lean.Meta.MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let c ← normCostHead unfolds false c
  if let some res ← matchCostHint? hints true c then return some res
  if let some u ← tryUnfoldHead? unfolds c then return ← synthCompCostLB hints unfolds u
  let .const nm _ := c.getAppFn | return none
  let args := c.getAppArgs; let n := args.size
  if let some (_, lem, argIsComp) := compUnaryLems.find? (·.1 == nm) then
    if n ≥ 1 then
      let r ← if argIsComp then synthCompCostLB hints unfolds args.back!
              else synthExprCostLB hints unfolds args.back!
      if let some (_, p) := r then return some (← applyCostLem lem c true #[p])
    return none
  if nm == ``Comp.bind && n ≥ 2 then
    match ← synthCompCostLB hints unfolds args[n - 2]!, ← synthCompCostLB hints unfolds args[n - 1]! with
    | some (_, p1), some (_, p2) => return some (← applyCostLem ``costLB_c_bind c true #[p1, p2])
    | some (_, p1), none => return some (← applyCostLem ``costLB_c_bind_l c true #[p1])
    | none, some (_, p2) => return some (← applyCostLem ``costLB_c_bind_r c true #[p2])
    | none, none => return none
  if let some (_, lemL, lemR, lemM) := compTriLems.find? (·.1 == nm) then
    if n < 3 then return none
    let re ← synthExprCostLB hints unfolds args[n - 3]!
    let (r1, r2) := dropSmallerLit (← synthCompCostLB hints unfolds args[n - 2]!)
      (← synthCompCostLB hints unfolds args[n - 1]!)
    match re, r1, r2 with
    | none, none, none => return none
    | none, some (_, p1), none => return some (← applyCostLem lemL c true #[p1])
    | none, none, some (_, p2) => return some (← applyCostLem lemR c true #[p2])
    | _, _, _ =>
        let pe ← match re with | some (_, p) => pure p | none => mkZeroCost false args[n - 3]!
        let p1 ← match r1 with | some (_, p) => pure p | none => mkZeroCost true args[n - 2]!
        let p2 ← match r2 with | some (_, p) => pure p | none => mkZeroCost true args[n - 1]!
        return some (← applyCostLem lemM c true #[pe, p1, p2])
  if let some (_, lem) := compLoopLems.find? (·.1 == nm) then
    if n ≥ 3 then
      if let some (_, pp) ← synthCompCostLB hints unfolds args[n - 1]! then
        return some (← applyCostLem lem c true #[pp])
    return none
  if nm == ``lift1Comp && n ≥ 2 then
    let some (_, pb) ← synthCompCostLB hints unfolds args[n - 1]! | return none
    let pe ← match ← synthExprCostLB hints unfolds args[n - 2]! with
      | some (_, p) => pure p | none => mkZeroCost false args[n - 2]!
    return some (← applyCostLem ``costLB_c_lift1Comp_both c true #[pe, pb])
  return none

end

private meta partial def runCostLbWalkOne (g : Lean.MVarId) (extraHints : Array Lean.Expr)
    (unfolds : Array Lean.Name) : TacticM Unit := do
  let ty := (← g.withContext do Lean.instantiateMVars (← g.getType)).cleanupAnnotations
  if !ty.isAppOfArity ``LE.le 4 then throwError "cost_lb_walk: expected `L ≤ _.cost`, got {ty}"
  let rhs := ty.getAppArgs[3]!.cleanupAnnotations
  if rhs.isAppOfArity ``Min.min 4 then
    let [g1, g2] ← g.applyConst ``le_min | throwError "cost_lb_walk: `le_min` failed"
    runCostLbWalkOne g1 extraHints unfolds; runCostLbWalkOne g2 extraHints unfolds; return
  let synthRes ← g.withContext do
    let normHint (ch : CostHint) : Lean.Meta.MetaM CostHint := do
      return { ch with target := ← normCostHead unfolds false ch.target }
    let mut hints : Array CostHint := #[]
    for hE in extraHints do
      if let some ch ← extractCostHint? hE then hints := hints.push (← normHint ch)
    for ldecl in ← Lean.MonadLCtx.getLCtx do
      if !ldecl.isImplementationDetail then
        if let some ch ← extractCostHint? (Lean.Expr.fvar ldecl.fvarId) then
          hints := hints.push (← normHint ch)
    if rhs.isAppOf ``Comp.cost then synthCompCostLB hints unfolds rhs.getAppArgs.back!
    else if rhs.isAppOf ``Expr.cost then synthExprCostLB hints unfolds rhs.getAppArgs.back!
    else throwError "cost_lb_walk: expected `Comp.cost` or `Expr.cost` on RHS, got {rhs}"
  let some (lb, prf) := synthRes
    | throwError "cost_lb_walk: could not synthesize positive cost lower bound for {rhs}"
  let gArith ← g.withContext do
    let m ← mkFreshExprMVar (← mkAppM ``LE.le #[ty.getAppArgs[2]!, lb])
    g.assign (← mkAppM ``le_trans #[m, prf]); pure m.mvarId!
  setGoals [gArith]; evalTactic (← `(tactic| dynx_arith))
  if !(← getGoals).isEmpty then throwError "cost_lb_walk: arithmetic closer left unsolved goal(s)"

private meta def runCostLbWalkArgs (us? : Option (Array Lean.Ident))
    (hs? : Option (Array Lean.Term)) : TacticM Unit := do
  let g :: rest ← getGoals | throwNoGoalsToBeSolved
  let unfolds ← g.withContext do (us?.getD #[]).mapM fun u => Lean.realizeGlobalConstNoOverload u
  let extraHints ← g.withContext do (hs?.getD #[]).mapM fun t => elabTerm t none
  runCostLbWalkOne g extraHints unfolds; setGoals rest

/-- Structural bottom-up `Comp.cost` / `Expr.cost` lower-bound synthesizer. -/
syntax (name := costLbWalkTac) "cost_lb_walk"
  (ppSpace "unfold" "[" ident,* "]")? (ppSpace "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| cost_lb_walk) => runCostLbWalkArgs none none
  | `(tactic| cost_lb_walk [$hs,*]) => runCostLbWalkArgs none (some hs.getElems)
  | `(tactic| cost_lb_walk unfold [$us,*]) => runCostLbWalkArgs (some us.getElems) none
  | `(tactic| cost_lb_walk unfold [$us,*] [$hs,*]) => runCostLbWalkArgs (some us.getElems) (some hs.getElems)

end MetaAutomation

/-! ## §4A. Guarded `exactX` Bound for `Rp.finish` / `Rp'.finish` (`prefix_XF_trackAInv_le`) -/

section FreshnessPt
variable {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt]
  {ℓ w capS : ℕ} {MP : ModelPrimArgs ℓ Pt} {hWin : RAMWordWindow w}
  {qcs : PrefixLiftQueryCodecSpec ℓ MP w (hwPos hWin) capS}
  {Γ : List (Ty (e2eSig ℓ))} {ρ : Env (liftCtx (Pt := Pt) Γ)}

local notation "EE" => ESpecE2E ℓ w MP hWin qcs
local notation "Ex" => E2EExpr ℓ MP
local notation "LF" => liftE2EExpr (Pt := Pt)
local notation "LT" => liftTy (Pt := Pt)
local notation "EPB" => CryptoVerification.E2E.Costed.PB
local notation "Tr" => (fun _ => True)

private theorem espec_isHonestUncorruptedPeerSomeE (nId : ℕ) (hPow8 : Pow8CodecOK MP hWin qcs)
    (principalsE : Ex Γ (.list (.prod .nat e2ePrincipalEntryTy))) (pkE : Ex Γ (EPB 32))
    (hof_p : OpFreeExpr (LF principalsE) = true) (hprin : ∀ e ∈ (LF principalsE).eval ρ, e.2.2.1.length ≤ 32)
    (hof_pk : OpFreeExpr (LF pkE) = true) (hpk : ((LF pkE).eval ρ).length ≤ 32) :
    EE (isHonestUncorruptedPeerSomeE nId principalsE pkE) ρ Tr (2010000 * nId + 2010000) := by
  unfold isHonestUncorruptedPeerSomeE
  refine especE2E_le (especE2E_eLet (especE2E_pairConj (especE2E_opFree_list hof_p hprin)
    (especE2E_pow8_tight hPow8 (especE2E_opFree hof_pk hpk))) fun pp ⟨h1, h2⟩ =>
      especE2E_eCaseOpt_max (especE2E_eFind_opFree nId rfl fun pe hpe =>
        especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide) (especE2E_opFree rfl h2)
          (especE2E_pow8_tight hPow8 (especE2E_opFree rfl (h1 pe (List.mem_of_mem_take hpe)))))
        (fun _ => especE2E_opFree_true) (fun _ _ => especE2E_opFree_true)) (by dynx_arith)

private theorem espec_isSpkRevealedE (nSpk : ℕ) (hPow8 : Pow8CodecOK MP hWin qcs)
    (spkBundlesE : Ex Γ (.list (.prod (.prod .nat .nat) e2eSpkBundleEntryTy))) (pkE : Ex Γ (EPB 32))
    (hof_b : OpFreeExpr (LF spkBundlesE) = true) (hspk : ∀ e ∈ (LF spkBundlesE).eval ρ, e.2.2.1.length ≤ 32)
    (hof_pk : OpFreeExpr (LF pkE) = true) (hpk : ((LF pkE).eval ρ).length ≤ 32) :
    EE (isSpkRevealedE nSpk spkBundlesE pkE) ρ Tr (2010000 * nSpk + 2010000) := by
  unfold isSpkRevealedE
  refine especE2E_le (especE2E_eLet (especE2E_pairConj (especE2E_opFree_list hof_b hspk)
    (especE2E_pow8_tight hPow8 (especE2E_opFree hof_pk hpk))) fun bp ⟨h1, _⟩ =>
      especE2E_eAny_opFree nSpk rfl fun be hbe => especE2E_andT especE2E_opFree_true
        (especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
          (especE2E_pow8_tight hPow8 (especE2E_opFree rfl (h1 be (List.mem_of_mem_take hbe))))
          especE2E_opFree_true)) (by dynx_arith)

private theorem espec_optPow8EqE (hPow8 : Pow8CodecOK MP hWin qcs) (aE bE : Ex Γ (.opt (EPB 32)))
    (hof_a : OpFreeExpr (LF aE) = true) (ha : ∀ pk ∈ (LF aE).eval ρ, pk.length ≤ 32)
    (hof_b : OpFreeExpr (LF bE) = true) (hb : ∀ pk ∈ (LF bE).eval ρ, pk.length ≤ 32) :
    EE (optPow8EqE aE bE) ρ Tr 4005000 := by
  unfold optPow8EqE
  refine especE2E_le (especE2E_eLet_opFree (by simp [liftE2EExpr, OpFreeExpr, hof_a, hof_b])
    (especE2E_eCaseOpt_opFree rfl (fun _ => especE2E_opFree_true) fun va hva =>
      especE2E_eCaseOpt_opFree rfl (fun _ => especE2E_opFree_true) fun vb hvb =>
        especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
          (especE2E_pow8_tight hPow8 (especE2E_opFree rfl (ha va hva)))
          (especE2E_pow8_tight hPow8 (especE2E_opFree rfl (hb vb hvb))))) (by dynx_arith)

private theorem espec_keyIndPartnerE {S : Setup} (hPow8 : Pow8CodecOK MP hWin qcs)
    (sE : Ex Γ (e2eInitiatorEntryTy ℓ S)) (rE : Ex Γ (e2eRespEntryTy ℓ S))
    (hof_s : OpFreeExpr (LF sE) = true) (hs : InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ((LF sE).eval ρ))
    (hof_r : OpFreeExpr (LF rE) = true) (hr : RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ((LF rE).eval ρ)) :
    EE (keyIndPartnerE sE rE) ρ Tr 16050000 := by
  unfold keyIndPartnerE; apply especE2E_le
  · apply especE2E_eLet_opFree (by simp [liftE2EExpr, OpFreeExpr, hof_s, hof_r])
    apply especE2E_andT; apply especE2E_andT; apply especE2E_andT
    apply especE2E_andT; apply especE2E_andT; apply especE2E_andT
    · exact especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
        (especE2E_pow8_tight hPow8 (especE2E_opFree rfl hs.2.2.2.2.2.2.1))
        (especE2E_pow8_tight hPow8 (especE2E_opFree rfl hr.2.2.2.2.1.1))
    · exact especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
        (especE2E_pow8_tight hPow8 (especE2E_opFree rfl hs.1))
        (especE2E_pow8_tight hPow8 (especE2E_opFree rfl hr.1))
    · exact especE2E_pbytesEq_pair_left 32 32 (cap := 32) (by decide)
        (especE2E_pow8_tight hPow8 (especE2E_opFree rfl hs.2.1))
        (especE2E_pow8_tight hPow8 (especE2E_opFree rfl hr.2.1))
    · exact espec_optPow8EqE hPow8 _ _ rfl hs.2.2.1 rfl hr.2.2.1
    · exact especE2E_pbytesEq_short 32 32 (cap := 32)
        (especE2E_opFree rfl ((Nat.min_le_left _ _).trans hs.2.2.2.2.2.2.2.1)) (by decide)
    · exact especE2E_pbytesEq_short 1568 1568 (cap := 1568)
        (especE2E_opFree rfl ((Nat.min_le_right _ _).trans hr.2.2.2.1)) le_rfl
    · exact especE2E_pbytesEq_short 1568 1568 (cap := 1568)
        (especE2E_opFree rfl ((Nat.min_le_left _ _).trans hs.2.2.2.2.2.2.2.2)) le_rfl
  · dynx_arith

omit [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt] [Inhabited Pt] in
private theorem foldr_ieTested_mem {S : Setup} {O : Ops (atomicSig ℓ Pt)}
    {Γ₀ : List (Ty (atomicSig ℓ Pt))} (ρ0 : Env (LT (e2eKeyIndStateTy ℓ S) :: Γ₀))
    (fStep : Expr O (LT (e2eInitiatorEntryTy ℓ S) :: .list (LT (e2eInitiatorEntryTy ℓ S)) ::
      LT (e2eKeyIndStateTy ℓ S) :: Γ₀) (.list (LT (e2eInitiatorEntryTy ℓ S))))
    (hf : ∀ x acc, fStep.eval (.cons x (.cons acc ρ0)) = x :: acc ∨ fStep.eval (.cons x (.cons acc ρ0)) = acc) :
    ∀ (xs : List (LT (e2eInitiatorEntryTy ℓ S)).denote) (P : _ → Prop), (∀ z ∈ xs, P z) →
      ∀ y ∈ xs.foldr (fun x acc => fStep.eval (.cons x (.cons acc ρ0))) [], P y
  | [], _, _, _, hy => nomatch hy
  | x₀ :: xs, P, hxs, y, hy => by
      dsimp only [List.foldr] at hy
      have ih0 := foldr_ieTested_mem ρ0 fStep hf xs P fun z hz => hxs z (List.mem_cons_of_mem _ hz)
      rcases hf x₀ _ with h1 | h2
      · rw [h1] at hy; rcases List.mem_cons.1 hy with rfl | hy'
        · exact hxs y (by simp)
        · exact ih0 y hy'
      · rw [h2] at hy; exact ih0 y hy

private theorem espec_testedInitSessionsFreshE {S : Setup} (nInst nSend nId nSpk nRecv : ℕ)
    (hPow8 : Pow8CodecOK MP hWin qcs) (stE : Ex Γ (e2eKeyIndStateTy ℓ S))
    (hof_st : OpFreeExpr (LF stE) = true)
    (hprin : ∀ e ∈ ((LF stE).eval ρ).2.1, e.2.2.1.length ≤ 32)
    (hspk : ∀ e ∈ ((LF stE).eval ρ).2.2.1, e.2.2.1.length ≤ 32)
    (hsess : ∀ ie ∈ ((LF stE).eval ρ).2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie)
    (hresp : ∀ re ∈ ((LF stE).eval ρ).2.2.2.2.2.1, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re) :
    EE (testedInitSessionsFreshE nInst nSend nId nSpk nRecv stE) ρ Tr
      (nInst * (2010000 * nId + 2010000 * nSpk + 16050000 * nRecv + 4020000)) := by
  unfold testedInitSessionsFreshE
  refine especE2E_eLet_opFree hof_st (especE2E_notT (especE2E_eAny_opFree nInst rfl fun ie hie =>
    especE2E_notT (Qa := Tr) ?_))
  have hieS : InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie := by
    refine foldr_ieTested_mem (.cons ((LF stE).eval ρ) ρ) _ (fun x acc => ?_)
      (((LF stE).eval ρ).2.2.2.2.1.take nSend) (InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt))
      (fun z hz => hsess z (List.mem_of_mem_take hz)) ie (List.mem_of_mem_take hie)
    simp only [ieTested, liftE2EExpr, Expr.v0, Expr.v1, Expr.eval, Env.get, liftVar]
    split_ifs <;> [exact .inl rfl; exact .inr rfl]
  unfold isKeyIndInitStillFreshE keyIndInitCorrClauseE
  refine especE2E_le (especE2E_eLet_opFree rfl (especE2E_andT (especE2E_andT
    (especE2E_eLet_opFree rfl (especE2E_andT especE2E_opFree_true
      (especE2E_orE (especE2E_orE
        (espec_isHonestUncorruptedPeerSomeE nId hPow8 _ _ rfl hprin rfl hieS.1)
        (especE2E_andT especE2E_opFree_true
          (especE2E_notT (espec_isSpkRevealedE nSpk hPow8 _ _ rfl hspk rfl hieS.2.1))))
        especE2E_opFree_true)))
    especE2E_opFree_true)
    (especE2E_notT (especE2E_eAny_opFree nRecv rfl fun re hre =>
      especE2E_notT (especE2E_orE (especE2E_notT
        (espec_keyIndPartnerE hPow8 _ _ rfl hieS rfl (hresp re (List.mem_of_mem_take hre))))
        especE2E_opFree_true))))) (by clear * -; omega)

end FreshnessPt

private theorem prefix_XF_of_tables_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hPrin : ∀ e ∈ s.1.2.2.2.2.2.1.2.1, e.2.2.1.length ≤ 32)
    (hSpk : ∀ e ∈ s.1.2.2.2.2.2.1.2.2.1, e.2.2.1.length ≤ 32)
    (hSess : ∀ ie ∈ s.1.2.2.2.2.2.1.2.2.2.2.1, InitEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) ie)
    (hResp : ∀ re ∈ s.1.2.2.2.2.2.1.2.2.2.2.2.1, RespEntryShort (S := S) (ℓ := ℓ) (Pt := Pt) re)
    (bOut y : Bool) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    exactX qcs.A E EC Rp.finish (.cons s (.cons bOut (.cons y .nil))) ≤
      2000 * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
                 (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) := by
  intro qcs E EC Rp
  have hPow8 := pow8CodecOK_inst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
  have hEx := exactX_le_dynX_tight qep w n MP hWin hLaw hPtW hP hSpqr Rp.finish
    (haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k).finish
    (.cons s (.cons bOut (.cons y .nil)))
  have hPh := dynX_liftPureRed2_finish S ℓ w MP (hwPos hWin) qcs
    ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k)
    (.cons s (.cons bOut (.cons y .nil)))
  refine hEx.trans (hPh.le.trans ?_)
  let b_on := onlineClampedBudget b
  let nId := min b_on.q_total S.N_id; let nSpk := min b_on.q_total S.N_spk_tot
  let nSend := min b_on.q_total S.N_send_tot; let nRecv := min b_on.q_total S.N_recv_tot
  let nInst := min qStart nSend
  let B_fresh := nInst * (2010000 * nId + 2010000 * nSpk + 16050000 * nRecv + 4020000)
  suffices hCS : CSpec (e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin)) (modelE ℓ Pt (SessG ℓ))
      (modelRawTbl ℓ Pt (SessG ℓ) MP) (noStbl _) (fun g x y => qcs.A (.inl g) x y)
      (tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
      (reSampC (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
        ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT b qStart qDR qInst).prefixRed k).finish)
      (.cons s (.cons bOut (.cons y .nil))) (fun _ => True) (B_fresh + 6) by
    refine hCS.2.trans ?_
    have hOnBase : B_fresh + 6 ≤ 2000 * bhE2ECostBudget S b_on qStart qDR qInst qep ℓ := by
      rw [bhE2ECostBudget_eq_factors]
      have h1 : 1 ≤ e2ePerStepWeightedFactor S b_on qStart qInst qep ℓ := by
        unfold e2ePerStepWeightedFactor; bound_solve
      have h2 : 1024 ≤ 2 ^ 10 * (b_on.q_total + qStart + qDR + 1) *
          e2ePerStepWeightedFactor S b_on qStart qInst qep ℓ :=
        (by bound_solve : 1024 ≤ 2 ^ 10 * (b_on.q_total + qStart + qDR + 1)).trans (Nat.le_mul_of_pos_right _ h1)
      have hIn : 2010000 * nId + 2010000 * nSpk + 16050000 * nRecv + 4020000 ≤
          16384000 * (nId + nSpk + nRecv + 1) := by bound_solve
      have hMul : B_fresh ≤ 2000 * (2 ^ 13 * nInst * (nId + nSpk + nRecv + 1)) :=
        (Nat.mul_le_mul_left nInst hIn).trans (le_of_eq (by nat_ring))
      unfold e2eFreshScanInnerFactor; rw [Nat.mul_add]
      dsimp only [nInst, nId, nSpk, nRecv, nSend] at hMul
      have h2' : 6 ≤ 2000 * (2 ^ 10 * (b_on.q_total + qStart + qDR + 1) *
          e2ePerStepWeightedFactor S b_on qStart qInst qep ℓ) := by bound_solve
      exact (Nat.add_le_add hMul h2').trans (Nat.add_comm _ _).le
    have hByKind : bhE2ECostBudget S b_on qStart qDR qInst qep ℓ ≤
        bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
      change _ ≤ CryptoVerification.E2E.bhE2ECostBudgetByKind S b qStart qDR qInst qep ℓ
      rw [bhE2ECostBudgetByKind_eq_online_add_roTable]; exact Nat.le_add_right _ _
    exact hOnBase.trans (Nat.mul_le_mul_left 2000
      (le_min hByKind (bhE2ECostBudget_online_le_min S b qStart qDR qInst qep ℓ)))
  have hFinDef : ((redsHalted (Pt := Pt) S ℓ MP.P MP.sp.C MP.sp.K qep MP.sp.decT MP.sp.encT
        b qStart qDR qInst).prefixRed k).finish =
      finishPrefixHaltedClampedC b_on qStart (.fst .v0) .v1 .v2 := rfl
  rw [hFinDef]; dsimp only [finishPrefixHaltedClampedC]
  refine WSpec.mono (cspec_lift1Comp (e2eSessionReSampFn ℓ Pt w (hwPos hWin))
    (.pair (.fst .v0) (.pair .v1 .v2))
    (finishPrefixClampedC (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) qStart b_on.q_total
      (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero))))
    (.cons s (.cons bOut (.cons y .nil))) (Qa := (· = (s.1, (bOut, y)))) (Q := fun _ => True)
    (Ba := 0) (Bb := B_fresh + 6) (espec_opFree _ _ rfl rfl) fun v0 hv0 => ?_)
    (fun _ _ => trivial) (Nat.zero_add _).le
  subst hv0
  let τarg : Ty (e2eSig ℓ) := .prod (e2eDrvStateTy S ℓ) (.prod .bool .bool)
  let ρf0 : Env (liftCtx (Pt := Pt) [τarg]) := .cons (s.1, (bOut, y)) .nil
  change CSpecE2E ℓ w MP hWin qcs
    (finishPrefixClampedC (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ) qStart b_on.q_total
      (.fst (.var .zero)) (.fst (.snd (.var .zero))) (.snd (.snd (.var .zero)))) ρf0 (fun _ => True) (B_fresh + 6)
  unfold finishPrefixClampedC
  refine cspecE2E_le (cspecE2E_let_opFree rfl (cspecE2E_ite_opFree rfl (fun _ => cspecE2E_ret_opFree)
    fun _ => cspecE2E_ite_max
      (especE2E_notT (espec_testedInitSessionsFreshE nInst nSend nId nSpk nRecv hPow8
        (drvSt (.fst .v0)) rfl hPrin hSpk hSess hResp))
      (fun _ => cspecE2E_bind (by
        unfold CSpecE2E; dsimp only [liftSessionComp, liftSamp, reSampC]
        exact cspec_reSamp_cast_sample _ _ _ _ _ _ (WSpec.mono
          (cspec_sample_noStbl (I := e2eSessionTargetIfaceR ℓ Pt w (hwPos hWin))
            (E := modelE ℓ Pt (SessG ℓ)) (tbl := modelRawTbl ℓ Pt (SessG ℓ) MP)
            (A := fun g x y => qcs.A (.inl g) x y) (W := tightLiftSiteD0 ℓ w MP (hwPos hWin) qcs)
            UniformSamplerTag.bool (espec_opFree_true _ _ rfl)
            fun _ _ => ⟨by dsimp only [tightLiftSiteD0, siteDPureE2E, siteDInlR, siteDInl, tightSiteD]; exact le_rfl,
              fun _ _ => trivial⟩) (fun _ _ => trivial) (Nat.zero_add _).le))
        fun _ _ => cspecE2E_ret_opFree)
      fun _ => cspecE2E_ret_opFree (by
        simp only [boolXorE, drvWonE, boolEqE, gsB, gsWin, drvInsts, miGs, eLet, eAny, eCaseOpt,
          Computational.Proofs.E2E.Dsl.PqxdhSimTypes.v, Expr.v0, liftE2EExpr, OpFreeExpr,
          Bool.and_self]))) (by dynx_arith)

/-- **Guarded `exactX` bound (`cXF = 2000`) on `Rp.finish` and `Rp'.finish`** under `PrefixTrackAInv`. -/
theorem prefix_XF_trackAInv_le {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [Inhabited Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ) (hWin : RAMWordWindow w)
    (hLaw : LawfulBitCodec Pt) (hPtW : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hP : CryptoWellFormedPrimitivesδ MP.P) (hSpqr : SpqrOutBounded MP.P)
    (_hS : SetupFits32 S) (_hnMin : modelWireMin ≤ n)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) (s : (PrefixExecSigmaTy S ℓ Pt).denote)
    (hs : PrefixTrackAInv S ℓ b qStart s) (bOut y : Bool) :
    let qcs := prefixLiftQueryCodecSpecInst ℓ qep w n MP hWin hLaw hPtW hP hSpqr
    let E := compFullEMFInst ℓ Pt w hWin
    let EC := concreteExtCodeC (prefixSampCode ℓ Pt MP w (hwPos hWin)) qcs.qc
    let Rp := haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    exactX qcs.A E EC Rp.finish (.cons s (.cons bOut (.cons y .nil))) ≤
      2000 * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
                 (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) ∧
    exactX qcs.A E EC Rp'.finish (.cons s (.cons bOut (.cons y .nil))) ≤
      2000 * min (bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ)
                 (bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ) :=
  let h := prefix_XF_of_tables_le S ℓ MP qep w n hWin hLaw hPtW hP hSpqr b qStart qDR qInst k s
    hs.1.2.1.1.1 hs.1.2.1.1.2.1 hs.2.stSess_short hs.2.stResp_short bOut y
  ⟨h, h⟩

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixDynXBounds
