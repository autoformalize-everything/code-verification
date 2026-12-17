/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiHeadlineT -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompXBCongrA
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.NativeAnsFinite
import Computational.Proofs.WordRAM.Compile.PqMFSampR
import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic
import Computational.Proofs.WordRAM.Form1.NativeCodecsLawful
import Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns
import Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrResClose
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
import Computational.Proofs.WordRAM.Form1.Pqxdh.RoBothAvlReach
import Computational.Proofs.WordRAM.Session.FsSim2Base

/-!
# Shared V2 `evalCompDXG` Hooks & Static Certs for `KeyInd` `sig`/`gdh` (`KiV2SigGdhCerts`)
-/

public section

set_option autoImplicit false

open scoped ReductionDsl
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename liftRen projBase
  projVal)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CompCompile (CompXB compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (redOpsB redOps_of_redOpsB)
open Computational.Proofs.WordRAM.Compile.CompXBExact (compXB_exactX exactX)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX exactX_le_dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (concreteCompMapCfmCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll
  gsupp_finite_of_ansFinite)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NativeAnsFinite (nativeAnsA_finite)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK fits_mono)
open Computational.Proofs.WordRAM.Compile.PqMFSampR (exprCalls_of_exprOps sitesOK_of_compOps)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB pqMFOpB_covers pqMFTbl)
open Computational.Proofs.WordRAM.Compile.PqSampR (pqSampR)
open Computational.Proofs.WordRAM.Compile.QueryG (aEnc envHead envHead_cons qEnc)
open Computational.Proofs.WordRAM.Compile.ReSamp (cost_reSampC queriesIn_reSampC reSampC
  reSampR)
open Computational.Proofs.WordRAM.Compile.Touched.CompLoops (concreteCompMapCfmCode_okHT)
open Computational.Proofs.WordRAM.Compile.Touched.ExprComp (pqEMF_extOKOnT_opB_closed)
open Computational.Proofs.WordRAM.Compile.Touched.Queries (QueryCodeOKArgOnHT
  pqAuthSigDdhQuerySer_t)
open Computational.Proofs.WordRAM.Compile.Touched.Samplers (atomicSampCodeR_ok35HT')
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicSampCodeR)
open Computational.Proofs.WordRAM.Form1.NativeCodecsLawful (lawful_primSigDdh_domain)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BShp BShpOK FuelPoly
  OpHook baseOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks (auMkOpH auMkOpH_ok bcapS
  flatBits_le sampleIndex_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (OpHookOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AutoPqCanonMiscRen (widenPBE_exprRename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange
  CanonAuthSigDdhTag CanonWidths ansBridgeReSamp canonAuthPTagQuery canonAuthSigDdhQuery
  decode_encode_of_retract mapQueryComp mapQueryRed pqAuthSigDdhW_ofQ_toQ
  queriesArgIn_reSampC querySerReSamp tightWidths widenSigDom)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (gdhKH_toAuth_inRange
  sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (canonKiTGdhR canonKiTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiResT (canonKiTGdh_phase_boundsG
  canonKiTSig_phase_boundsG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC
  canonKiTruncC_cost_le canonKiTruncQuery canonKiTruncR redOpsB_canonKiTruncR truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns
  redOpsB_pqSigDdhToAuthR redOpsB_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns (KiSigDdhTag NonRootSigDdhTag
  canonAuthSigDdhQuery_queriesIn_ki keyIndNativeSigDdhAns_iff_capG mapQueryComp_queriesIn_of
  pqSigDdhToAuthC_queriesIn_nonRoot primOKCOnG_of_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn pqBaseSampFn_deq)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PhaseQueriesLe (shortAnsAt_wireIso_iff)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 clampPhase1
  clampTypeCost cost_clampPhase1_le pqSigDdhToAuthR_clampIn1 redOpsB_pqMFOpB_clampIn1
  redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums canonKeyIndNatFuels
  keyIndNIO_ge_n)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (canonKeyIndSplitNums
  canonKeyIndSplitOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ kiSdWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase (four_mul_two_pow_15 kiGdhEC
  kiGdhFB kiGdhHB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (gdhKH_pqMFOpB sigKH_pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (RedGenOK1HT canon1_hp_le_hm
  gen_of_asmOps_argOnHT pqCanon1Hp pqCanonHm pqQuerySer_primOKCOnG_HT
  pqQuerySer_queryCodeOKArgOnG_HT querySerReSamp_t wireAnsPred)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auSigDdhCapG auSigDdhCapG_le
  nativeQueryCodeG pqECNatAuthSigDdhG pqECNatReSampG_queryX_bits_le pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (toQ_ddh_encode_len
  toQ_sign_encode_len)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (keyIndNIO pqChalAnsBudget
  pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhQueryToAuth pqSigDdhToAuthC
  pqSigDdhToAuthR)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge pqAuthSigDdhToQ)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd keyIndRSer
  keyIndRSer_time_le)
open Computational.Proofs.WordRAM.Native.PqQuerySer (flatSer pqAuthSigDdhQuerySer
  ptagDom_flat ptagIdx ptagIdx_encode_len_le regQ_ge_13)
open MainSecurity (BitCodec Fits ShortAnsAt)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Ty Var keyIndRT pqAtomicOps
  pqAtomicSig pqKeyIndCodec pqSigAndDdhIface)
open SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup keyIndSpec primSpec sigAndDdhSpec)
open SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open SignalPqxdh.Security (keyIndKindCounts stepCostBudgetSplitRAM)
open SignalPqxdh.Security.ReductionDsl.KeyInd (handshakeHdrTy keyIndRespTy preKeyBundleTy)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts

open OracleComp

abbrev AIf := pqAuthSigAndDdhIface
abbrev SIf := pqSigAndDdhIface
abbrev kiAns := keyIndNativeSigDdhAns keyIndAnsCap

local instance instKiSdDomCodec {w : ℕ} {hw0 : 0 < w} :
    BitCodec ((g : (kiSdJ w hw0).Tag) × ((kiSdJ w hw0).dom g).denote) := (kiSdWS w hw0).domCodec

local instance instKiSdPairCodec {w : ℕ} {hw0 : 0 < w} :
    BitCodec ((q : (g : (kiSdJ w hw0).Tag) × ((kiSdJ w hw0).dom g).denote) ×
      (wireSpec (kiSdJ w hw0)).Range q) := (kiSdWS w hw0).pairCodec

/-! ## §1. Exact Short Response Predicates (`DrKeyShort`..`KeyIndRespShort`) -/

@[expose] def DrKeyShort (dk : Bytes × Bytes × Bytes) : Prop :=
  dk.1.length ≤ 32 ∧ dk.2.1.length ≤ 32 ∧ dk.2.2.length ≤ 32

@[expose] def HdrValShort (mCt : ℕ) (hd : handshakeHdrTy.denote) : Prop :=
  hd.1.length ≤ 32 ∧ hd.2.1.length ≤ 32 ∧ hd.2.2.2.2.2.length ≤ mCt

@[expose] def BundleValShort (bu : preKeyBundleTy.denote) : Prop :=
  bu.1.length ≤ 32 ∧ bu.2.2.1.length ≤ 32 ∧ bu.2.2.2.1.length ≤ 64 ∧
    (∀ p ∈ bu.2.2.2.2.1, p.2.length ≤ 32) ∧
    bu.2.2.2.2.2.2.1.length ≤ 1568 ∧ bu.2.2.2.2.2.2.2.length ≤ 64

@[expose] def LegacyRespShort : keyIndRespTy.denote → Prop
  | .inl () => True
  | .inr (.inl (a, b)) => a.length ≤ 32 ∧ b.length ≤ 32
  | .inr (.inr (.inl pk)) => pk.length ≤ 32
  | .inr (.inr (.inr (.inl (a, b)))) => a.length ≤ 32 ∧ b.length ≤ 32
  | .inr (.inr (.inr (.inr (.inl bu)))) => BundleValShort bu
  | .inr (.inr (.inr (.inr (.inr (.inl hd))))) => HdrValShort 1568 hd
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl (dk, hd))))))) => DrKeyShort dk ∧ HdrValShort 1568 hd
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ()))))))) => True
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk)))))))) => DrKeyShort dk
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl _))))))))) => False
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr sk))))))))) => sk.length ≤ 32

@[expose] def KeyIndRespShort (v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote) : Prop :=
  LegacyRespShort (projVal keyIndRespTy v)

theorem noDhSecretsKeyInd_of_respShort {v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote}
    (hv : KeyIndRespShort v) : NoDhSecretsKeyInd v := by
  rcases v with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> trivial

theorem keyIndResp_encode_len_le_18000 {S : Setup} (q : KeyIndQuery S)
    {v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote} (hv : KeyIndRespShort v) :
    (MainSecurity.BitCodec.encode ((pqKeyIndCodec S).rdec q v)).length ≤ 18000 := by
  have hP : ∀ {k : ℕ+} {xs : Bytes}, xs.length ≤ (if k.val = 1568 then 1568 else 64) →
      PqCanonKiShcrResClose.RespLeaf 64 (.pbytes k) xs := fun {_ _} h => by
    dsimp only [PqCanonKiShcrResClose.RespLeaf]; split_ifs at h ⊢ <;> omega
  have h32 : ∀ {k : ℕ+} {xs : Bytes}, xs.length ≤ 32 →
      PqCanonKiShcrResClose.RespLeaf 64 (.pbytes k) xs := fun h => hP (by split_ifs <;> omega)
  have hLeaf : Form1.BlobLenReach.LeafAll (PqCanonKiShcrResClose.RespLeaf 64) ((pqKeyIndCodec S).R) v := by
    rcases v with ⟨⟩ | ⟨_, _⟩ | _ | ⟨_, _⟩ | ⟨_, _, _, _, opk?, _, _, _⟩
      | ⟨_, _, _, opk?, _, _⟩ | ⟨⟨_, _, _⟩, ⟨_, _, _, opk?, _, _⟩⟩ | ⟨⟩ | ⟨_, _, _⟩ | _ | _ <;>
      try first
        | trivial | exact h32 (k := 32) hv
        | exact ⟨h32 hv.1, h32 hv.2⟩ | exact ⟨h32 hv.1, h32 hv.2.1, h32 hv.2.2⟩
    · dsimp only [KeyIndRespShort, projVal, LegacyRespShort, BundleValShort, projBase] at hv
      exact ⟨h32 hv.1, trivial, h32 hv.2.1, hP hv.2.2.1,
        (by cases opk? with | none => trivial | some p => exact ⟨trivial, h32 (hv.2.2.2.1 p rfl)⟩),
        trivial, hP hv.2.2.2.2.1, hP hv.2.2.2.2.2⟩
    · exact ⟨h32 hv.1, h32 hv.2.1, trivial, (by cases opk? <;> trivial), trivial, hP hv.2.2⟩
    · exact ⟨⟨h32 hv.1.1, h32 hv.1.2.1, h32 hv.1.2.2⟩,
        ⟨h32 hv.2.1, h32 hv.2.2.1, trivial, (by cases opk? <;> trivial), trivial, hP hv.2.2.2⟩⟩
  exact (PqCanonKiShcrResClose.keyIndRdec_encode_len_le_of_respLeaf_tight q
    (noDhSecretsKeyInd_of_respShort hv) hLeaf).trans (by decide)

theorem keyIndRSer_time_le_1200k (w : ℕ) {π : List Bool} (hπ : π.length ≤ 2) {S : Setup}
    (q : KeyIndQuery S) {v : (keyIndRT (ℓ := 0) (Pt := Empty)).denote} (hv : KeyIndRespShort v) :
    (keyIndRSer w π).time v ≤ 1200000 := by
  have := keyIndRSer_time_le w hπ q (noDhSecretsKeyInd_of_respShort hv)
  have := keyIndResp_encode_len_le_18000 q hv; omega

/-! ## §2. `kiTruncX`, `kiOpH`/`bcapQKi`/`kiSOut`, `exactX ≤ dynX`, & `gsupp` Bridges -/

@[expose] def kiTruncX {Γ t} (c : Comp pqAtomicOps SIf Γ t) : Comp pqAtomicOps AIf Γ t :=
  canonKiTruncC tightWidths (pqSigDdhToAuthC c)

private theorem truncE_rename : ∀ (u : Ty pqAtomicSig) {Γ Δ} (ξ : ∀ {a}, Var Γ a → Var Δ a)
    (e : Expr pqAtomicOps Γ u), truncE u (exprRename ξ e) = exprRename ξ (truncE u e)
  | .base b, _, _, _, _ => by cases b <;> rfl
  | .prod u1 u2, _, _, ξ, e => congrArg₂ ReductionDsl.Expr.pair (truncE_rename u1 ξ e.fst) (truncE_rename u2 ξ e.snd)
  | .opt u1, _, _, ξ, e =>
    congrArg (fun b => ReductionDsl.Expr.caseOpt (exprRename ξ e) .none (.some b)) (truncE_rename u1 (liftRen ξ) (.var .zero))
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .nat, _, _, _, _
  | .sum _ _, _, _, _, _ | .list _, _, _, _, _ | .tbl _, _, _, _, _ => rfl

private theorem truncQ_rename {Γ Δ u} (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps AIf Γ u) :
    truncQ (compRename ξ c) = compRename ξ (truncQ c) :=
  congrArg (fun e => ReductionDsl.Comp.bind (compRename ξ c) (.ret e)) (truncE_rename u (liftRen ξ) (.var .zero))

section
set_option allowUnsafeReducibility true
attribute [local implicit_reducible] _root_.SignalPqxdh.Costed.sigAndDdhOracle

theorem kiTruncX_compRename {Γ Δ t} (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps SIf Γ t) :
    kiTruncX (compRename ξ c) = compRename ξ (kiTruncX c) := by
  induction c generalizing Δ with
  | ret _ | sample _ _ => rfl
  | query g e =>
    rcases g with pt | (_ | ⟨⟩)
    · dsimp only [kiTruncX, compRename, pqSigDdhToAuthC, pqSigDdhQueryToAuth,
        canonKiTruncC, mapQueryComp, canonKiTruncQuery]
      rw [← truncQ_rename]; congr 1
      cases pt with
      | sigSign _ | sigVerify _ =>
        dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery, widenSigDom]
        split_ifs with h
        · subst h; rfl
        · simp only [compRename, exprRename, widenPBE_exprRename]; rfl
      | hkdfDerive96 _ => dsimp only [canonAuthSigDdhQuery, canonAuthPTagQuery, compRename]; rw [widenPBE_exprRename]
      | _ => rfl
    · dsimp only [kiTruncX, compRename, pqSigDdhToAuthC, pqSigDdhQueryToAuth,
        canonKiTruncC, mapQueryComp, canonKiTruncQuery]
      rw [← truncQ_rename]; congr 1; dsimp only [canonAuthSigDdhQuery, compRename]; rw [widenPBE_exprRename]
    · rfl
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
    dsimp only [kiTruncX, canonKiTruncC, mapQueryComp, pqSigDdhToAuthC, compRename]; congr 1 <;> [exact i1 _; exact i2 _]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
    dsimp only [kiTruncX, canonKiTruncC, mapQueryComp, pqSigDdhToAuthC, compRename]; congr 1; exact ih _
end

@[expose] def kiRawAns : AnsPred AIf := fun g x y => NonRootSigDdhTag g ∧ kiAns g x y

theorem kiRawAns_finite (g : AIf.Tag) (x : (AIf.dom g).denote) : {y | kiRawAns g x y}.Finite := by
  rcases g with (_ | _) | _ <;> first
    | exact (nativeAnsA_finite pqAuthSigDdhAnsBridge keyIndAnsCap _ x).subset fun _ hy => hy.2
    | exact Set.finite_empty.subset fun _ hy => hy.1.elim

theorem gsuppFiniteAll_kiRawAns (w : ℕ) (hw : 0 < w) : GsuppFiniteAll (kiSdJ w hw) kiRawAns :=
  gsupp_finite_of_ansFinite (I := kiSdJ w hw) kiRawAns kiRawAns_finite

theorem canonKiTruncC_pqSigDdh_queriesIn (W : CanonWidths) {Γ t} (c : Comp pqAtomicOps SIf Γ t) :
    QueriesIn (KiSigDdhTag W) (canonKiTruncC W (pqSigDdhToAuthC c)) :=
  mapQueryComp_queriesIn_of (canonKiTruncQuery W)
    (fun g e hg => by
      have h := canonAuthSigDdhQuery_queriesIn_ki W g e hg
      rcases g with (_ | _) | (_ | ⟨⟩) <;> first | exact ⟨h, trivial⟩ | exact hg.elim | exact h)
    _ (pqSigDdhToAuthC_queriesIn_nonRoot c)

theorem kiRawAns_iff_native (g : AIf.Tag) (hg : KiSigDdhTag tightWidths g)
    (x : (AIf.dom g).denote) (y : (AIf.cod g).denote) :
    kiAns g x y ↔ kiRawAns g x y := ⟨fun h => ⟨hg.2, h⟩, fun h => h.2⟩

theorem kiTComp_compXB {w : ℕ} (hw : 0 < w) {Γ t} (c : Comp pqAtomicOps SIf Γ t) :
    CompXB (I := kiSdJ w hw) kiAns (pqEMF w) (kiGdhEC w hw)
      (reSampC (pqBaseSampFn w hw) (kiTruncX c))
      (exactX (I := kiSdJ w hw) kiRawAns (pqEMF w) (kiGdhEC w hw) (reSampC (pqBaseSampFn w hw) (kiTruncX c))) :=
  Compile.CompXBCongrA.compXB_congrA (I := kiSdJ w hw) _ kiRawAns (pqEMF w) (kiGdhEC w hw)
    kiRawAns_iff_native (compXB_exactX (I := kiSdJ w hw) kiRawAns _ _ (gsuppFiniteAll_kiRawAns w hw) _)
    ((queriesIn_reSampC (I := AIf) (pqBaseSampFn w hw) (KiSigDdhTag tightWidths)
      (kiTruncX c)).mpr (canonKiTruncC_pqSigDdh_queriesIn tightWidths c))

@[expose] def kiRawBitsQ (w : ℕ) (g : AIf.Tag) (x : (AIf.dom g).denote) : ℕ :=
  49 * (MainSecurity.BitCodec.encode (pqAuthSigDdhAnsBridge.toQ g x)).length + 68 * auSigDdhCapG (2 ^ 15) g + w + 14306

@[expose] def kiRawSiteD (w : ℕ) : SiteD pqAtomicOps AIf := ⟨(pqEMF w).opX, fun _ _ => 6, kiRawBitsQ w⟩
@[expose] def kiSiteD (w : ℕ) (hw : 0 < w) : SiteD pqAtomicOps (kiSdJ w hw) := ⟨(pqEMF w).opX, fun _ _ => 6, kiRawBitsQ w⟩

theorem gsupp_kiTComp_eq_raw {w : ℕ} (hw0 : 0 < w) {Γ t} (c : Comp pqAtomicOps SIf Γ t) (ρ : Env Γ) :
    gsupp (kiSdJ w hw0) kiAns (wireEval (reSampC (pqBaseSampFn w hw0) (kiTruncX c)) ρ) =
      gsupp AIf kiRawAns (wireEval (kiTruncX c) ρ) := by
  rw [Compile.CompXBCongrA.wireEval_gsupp_congr (I := kiSdJ w hw0) _ kiRawAns kiRawAns_iff_native _
    ((queriesIn_reSampC (I := AIf) (pqBaseSampFn w hw0)
      (KiSigDdhTag tightWidths) (kiTruncX c)).mpr (canonKiTruncC_pqSigDdh_queriesIn tightWidths c)) ρ]
  exact RoBothAvlReach.gsupp_reSampC_eq (pqBaseSampFn w hw0)
    (fun s x => support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)) kiRawAns (kiTruncX c) ρ

theorem kiT_exactX_le_rawDynX {w : ℕ} (hw0 : 0 < w) {Γ t} (c : Comp pqAtomicOps AIf Γ t)
    (hOps : CompOps (fun o => pqMFOpB o = true) (reSampC (pqBaseSampFn w hw0) c)) (ρ : Env Γ) :
    exactX (I := kiSdJ w hw0) kiRawAns (pqEMF w) (kiGdhEC w hw0) (reSampC (pqBaseSampFn w hw0) c) ρ ≤
      dynX kiRawAns (kiRawSiteD w) c ρ :=
  (exactX_le_dynX (I := kiSdJ w hw0) kiRawAns (pqEMF w) (kiGdhEC w hw0) (kiSiteD w hw0)
    (gsuppFiniteAll_kiRawAns w hw0) (fun e _ => ExprOps (fun o => pqMFOpB o = true) e)
    (fun e ρ he => ReductionDsl.CostAlg.IoWork.ExprCalls.imp (fun _ _ _ => le_refl _) e ρ (exprCalls_of_exprOps e he ρ))
    (fun s _ e ρ _ => le_of_eq (pqECNatReSampG_sampX (B := pqAuthSigDdhAnsBridge) w hw0
      (pqBaseSampFn w hw0) rfl (pqAuthSigDdhQuerySer hw0) (auSigDdhCapG (2 ^ 15)) s (e.eval ρ)))
    (fun g _ e ρ _ => pqECNatReSampG_queryX_bits_le (B := pqAuthSigDdhAnsBridge) w hw0
      (pqBaseSampFn w hw0) rfl (pqAuthSigDdhQuerySer hw0) (auSigDdhCapG (2 ^ 15)) g (e.eval ρ))
    _ ρ (sitesOK_of_compOps (I := kiSdJ w hw0) kiRawAns _ hOps ρ)).trans
    (le_of_eq (Session.FsSim2Base.dynX_reSampC_eq (I := AIf) (pqBaseSampFn w hw0)
      (fun s x => support_eq_of_evalDistEq (pqBaseSampFn_deq w hw0 s x)) kiRawAns (kiSiteD w hw0) c ρ))

@[expose] def kiOpH : OpHook := fun o s => if pqMFOpB o then auMkOpH o s else none

theorem kiOpH_ok (F : AuthKindFuels) (M L : ℕ) {w : ℕ} (hw64 : 64 ≤ w) :
    OpHookOK F M L (pqEMF w).opX kiOpH := fun o s r hr x hx => by
  unfold kiOpH at hr; split at hr
  · rename_i hB
    cases hop : pqMFTbl w o with
    | none => exact absurd hop (pqMFOpB_covers w hw64 o hB)
    | some op =>
      have h1 : (Compile.PqAuthMFTable.pqAuthEMF w).opX o x = op.x x := by
        unfold Compile.PqAuthMFTable.pqAuthEMF Compile.PqAuthMFTable.pqAuthMFTbl Compile.InlineBlobEq.inlineE
        exact Compile.InlineOps.withInlineE_opX_some _ _
          (by simp [Compile.InlineOps.InlineTbl.orElse, hop]) x
      have h2 : (pqEMF w).opX o x = op.x x := by
        unfold pqEMF Compile.InlineBlobEq.inlineE
        exact Compile.InlineOps.withInlineE_opX_some _ _ hop x
      rw [h2, ← h1]; exact auMkOpH_ok F M L hw64 o s r hr x hx
  · cases hr

@[expose] def kiSOut : (s : AIf.smp.Samp) → BShp (AIf.smp.sDom s) → Option (FuelPoly × BShp (AIf.smp.sTy s))
  | .bool, _ => some (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.const 6, ())
  | .index N, _ => some (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.const 6, some ⟨N, 0⟩)
  | .base _, _ => some (Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.const 6, (⟨0, 0⟩ : BLin))

@[expose] def bcapQKi (g : AIf.Tag) (sh : BShp (AIf.dom g)) : Option BLin :=
  match g with
  | .inl (.inl _) => (bcapS _ sh).map fun b => ⟨b.c + 13, b.kq⟩
  | .inl (.inr _) => none
  | .inr (.inl _) => some ⟨9 * sh.c + 70, 9 * sh.kq⟩
  | .inr (.inr ()) => some ⟨9 * (sh.1.c + sh.2.1.c + sh.2.2.c) + 5, 9 * (sh.1.kq + sh.2.1.kq + sh.2.2.kq)⟩

theorem bcapQKi_ok {w : ℕ} (hw0 : 0 < w) (L : ℕ) (g : AIf.Tag) (sh : BShp (AIf.dom g))
    (b : BLin) (x : (AIf.dom g).denote) (hb : bcapQKi g sh = some b) (hx : BShpOK L _ sh x) :
    (MainSecurity.BitCodec.encode (pqAuthSigDdhAnsBridge.toQ g x)).length ≤ b.eval L := by
  rcases g with (pt | _) | (m | ⟨⟩)
  · rw [← (pqAuthSigDdhQuerySer hw0).bits_eq (.inl (.inl pt)) x]
    simp only [bcapQKi, Option.map_eq_some_iff] at hb; obtain ⟨a, ha, rfl⟩ := hb
    have := ptagIdx_encode_len_le pt
    have hf := flatBits_le (w := w) regQ_ge_13 L _ (ptagDom_flat pt) [] sh a x ha hx
    change (false :: (MainSecurity.BitCodec.encode (ptagIdx pt) ++
      (flatSer (w := w) regQ_ge_13 _ (ptagDom_flat pt) []).bits x)).length ≤ _
    simp only [List.length_cons, List.length_append, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval] at hf ⊢; omega
  · simp [bcapQKi] at hb
  · cases hb; have hlen := toQ_sign_encode_len m x
    change x.length ≤ sh.c + sh.kq * L at hx
    dsimp only [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval]
    change (MainSecurity.BitCodec.encode (pqAuthSigDdhToQ (.inr (.inl m)) x)).length ≤ _
    rw [Nat.mul_assoc]; omega
  · cases hb; rcases x with ⟨u, v, z⟩; have hlen := toQ_ddh_encode_len u v z
    obtain ⟨hu, hv, hz⟩ := hx
    dsimp only [BShpOK, baseOK, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.BLin.eval] at hu hv hz ⊢
    have : 9 * (sh.1.kq + sh.2.1.kq + sh.2.2.kq) * L = 9 * (sh.1.kq * L + sh.2.1.kq * L + sh.2.2.kq * L) := by ring
    change (MainSecurity.BitCodec.encode (pqAuthSigDdhToQ (.inr (.inr ())) (u, v, z))).length ≤ _; rw [hlen]; omega

theorem kiSOut_ok (F : AuthKindFuels) (M L : ℕ) :
    ∀ s sh r, kiSOut s sh = some r → ∀ x, BShpOK L _ sh x →
      6 ≤ r.1.eval F M L ∧ ∀ y ∈ support (AIf.smp.samp s x), BShpOK L _ r.2 y := by
  rintro (_ | _ | b) sh r hr x _ <;> cases hr <;> refine ⟨by simp [Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.eval, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.const], ?_⟩
  · exact fun _ _ => trivial
  · exact fun y hy => by show y ≤ _ + 0 * L; simpa using sampleIndex_le _ y hy
  · exact fun _ _ => by cases b <;> trivial

@[expose] def kiAF (f : KeyIndKFuels) : AuthKindFuels :=
  ⟨f.kOn, f.kOff, f.kOff, f.kOn, f.kOn, f.kOn + 1, f.kFg, f.kAvl⟩

/-! ## §3. Static `RedGenOK1HT`, `LayoutOK`, `hp ≤ pqCanonHm`, & `shortAnsAt` -/

private theorem kiSdWS_toQ {w : ℕ} (hw0 : 0 < w) (g : AIf.Tag) (x : (AIf.dom g).denote) :
    (kiSdWS w hw0).toQ g x = (ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)).toQ g x := by
  rcases g with _ | (_ | ⟨⟩) <;> rfl

private theorem kiSdWS_qEnc {w : ℕ} (hw0 : 0 < w) (g : AIf.Tag) (x : (AIf.dom g).denote) :
    qEnc (kiSdJ w hw0) g x =
      MainSecurity.BitCodec.encode ((ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)).toQ g x) :=
  congrArg MainSecurity.BitCodec.encode (kiSdWS_toQ hw0 g x)

private theorem kiSdWS_aEnc_split {w : ℕ} (hw0 : 0 < w) (g : AIf.Tag) (x : (AIf.dom g).denote)
    (y : (AIf.cod g).denote) :
    let ab := ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)
    aEnc (kiSdJ w hw0) g x y = qEnc (kiSdJ w hw0) g x ++ layEnc sEnc (ab.codLay g) y := by
  let ab := ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)
  have hp : MainSecurity.BitCodec.encode (⟨(kiSdWS w hw0).toQ g x, (kiSdWS w hw0).ansFwd g x y⟩ : Σ q : _, _) =
      MainSecurity.BitCodec.encode (⟨ab.toQ g x, ab.ansFwd g x y⟩ : Σ q : _, _) := by rcases g with _ | (_ | ⟨⟩) <;> rfl
  show MainSecurity.BitCodec.encode (⟨(kiSdWS w hw0).toQ g x, (kiSdWS w hw0).ansFwd g x y⟩ : Σ q : _, _) =
    MainSecurity.BitCodec.encode ((kiSdWS w hw0).toQ g x) ++ _
  rw [hp, kiSdWS_toQ hw0 g x]; exact ab.pair_encode_split g x y

private theorem canonKiT_redGenOK1HT_gen {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hw0 : 0 < w)
    (R : CostedReduction pqAtomicOps SIf G Cd rIn aIn aOut out) (hO : redOpsB pqMFOpB R = true) :
    letI := (kiSdWS w hw0).domCodec
    letI := (kiSdWS w hw0).pairCodec
    RedGenOK1HT (I := kiSdJ w hw0) 35 w MainSecurity.RAMMacros.none sEnc kiAns (pqEMF w) (kiGdhEC w hw0)
      (reSampR (pqBaseSampFn w hw0) (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 R)))) := by
  let f := pqBaseSampFn w hw0; let hI : (kiSdJ w hw0).smp = pqSampR w hw0 := rfl
  let ws := kiSdWS w hw0; let sr := querySerReSamp (pqAuthSigDdhQuerySer (w := w) hw0) f
  let _ := ws.domCodec; let _ := ws.pairCodec
  have h8 : 8 ≤ 4 * 2 ^ 15 := by decide
  have hcap : Fits w (4 * 2 ^ 15) := by
    rw [four_mul_two_pow_15]
    exact lt_of_lt_of_le (by decide : keyIndAnsCap < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  have hO' : redOpsB pqMFOpB (reSampR f (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 R)))) = true := by
    rw [redOpsB_reSampR, redOpsB_canonKiTruncR, redOpsB_pqSigDdhToAuthR, redOpsB_pqMFOpB_clampIn1]; exact hO
  have hQ1 := fun {Γ t} (c : Comp pqAtomicOps SIf Γ t) =>
    (queriesArgIn_reSampC (I := AIf) f _).mpr (Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp.QueriesArgIn.of_queriesIn _ (canonKiTruncC_pqSigDdh_queriesIn tightWidths c))
  have hqc0 := pqQuerySer_queryCodeOKArgOnG_HT (O := pqAtomicOps) (Bm := 35) (M := MainSecurity.RAMMacros.none)
    lawful_primSigDdh_domain sr (querySerReSamp_t _ f (pqAuthSigDdhQuerySer_t hw0)) ws
    (fun g _ => by rcases g with _ | (_ | ⟨⟩) <;> rfl) (fun g _ _ => by rcases g with _ | (_ | ⟨⟩) <;> rfl) hw0
    (fun g => fits_mono (auSigDdhCapG_le h8 g) hcap) (fun g _ => CanonAuthSigDdhTag tightWidths g)
    (fun g x hg => pqAuthSigDdhW_ofQ_toQ tightWidths g hg x)
  have hqc : QueryCodeOKArgOnHT (O := pqAtomicOps) (I := kiSdJ w hw0) (wireAnsPred kiAns) w MainSecurity.RAMMacros.none sEnc
      kiAns 35 (fun g _ => KiSigDdhTag tightWidths g) (nativeQueryCodeG sr hw0 (auSigDdhCapG (2 ^ 15))) := fun g => by
    by_cases hg : NonRootSigDdhTag g
    · have hAg := fun x y => by have := keyIndNativeSigDdhAns_iff_capG h8 g hg x y; rwa [four_mul_two_pow_15] at this
      have hdec := fun x (hx : KiSigDdhTag tightWidths g) =>
        decode_encode_of_retract lawful_primSigDdh_domain ws (pqAuthSigDdhW_ofQ_toQ tightWidths g hx.1 x)
      have hOn := primOKCOnG_of_iff (O := pqAtomicOps) (M := MainSecurity.RAMMacros.none) sr hw0 g
        (fits_mono (auSigDdhCapG_le h8 g) hcap) _ hAg (kiSdWS_qEnc hw0 g) (kiSdWS_aEnc_split hw0) hdec
      have hHT := pqQuerySer_primOKCOnG_HT (O := pqAtomicOps) (M := MainSecurity.RAMMacros.none) sr
        (querySerReSamp_t _ f (pqAuthSigDdhQuerySer_t hw0)) (wireAnsPred kiAns) hw0 g
        (fits_mono (auSigDdhCapG_le h8 g) hcap) _ (kiSdWS_qEnc hw0 g) (kiSdWS_aEnc_split hw0) hdec
        (fun x y hy => (hAg x y).mpr hy)
      refine Computational.Proofs.WordRAM.Compile.Touched.Queries.PrimOKCOnHT.mono_time ⟨hOn.1, fun Δ => ?_⟩ (fun _ => Nat.le_add_left _ _)
      obtain ⟨_, htb, okOn⟩ := hOn.2 Δ; obtain ⟨_, htbHT, okHT⟩ := hHT.2 Δ
      refine ⟨fun ρ => (nativeQueryCodeG sr hw0 (auSigDdhCapG (2 ^ 15))).XQ g (envHead ρ),
        fun _ _ => by simp only [envHead_cons]; exact le_rfl,
        fun p offs dst room o hroom hblk x hxQ ρ' hb => ?_⟩
      obtain ⟨F, hEq, hJ⟩ := okOn p offs dst room o hroom hblk x hxQ ρ' hb
      exact ⟨⟨F, hEq, hJ.mono (fun _ hc => ⟨Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head hc.1 (htb x ρ'), hc.2⟩)
          (fun _ _ _ _ hp => ⟨Compile.CompileCodec.frameDiscipline_mono hp.1 (htb x ρ'), hp.2⟩) (htb x ρ')⟩,
        (okHT p offs dst room o hroom hblk x hxQ ρ' hb).2.mono
          (fun _ _ hc => ⟨Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head hc.1 (htbHT x ρ'), ⟨hc.2.1, fun y hy => hc.2.2 y ((hAg x y).mp hy)⟩⟩)
          (fun _ _ _ => Nat.add_le_add_left (htbHT x ρ') _)⟩
    · exact ⟨(hqc0 g).1, fun _ => ⟨fun _ => 0, fun _ _ => Nat.zero_le _, fun _ _ _ _ _ _ _ _ hx => (hg hx.2).elim⟩⟩
  exact gen_of_asmOps_argOnHT (pqEMF w) (atomicSampCodeR w hw0 hI) _ concreteCompMapCfmCode _ _
    (pqEMF_extOKOnT_opB_closed w 35 hw64 (by decide) MainSecurity.RAMMacros.none) (atomicSampCodeR_ok35HT' _ _ hw64 hI)
    hqc (concreteCompMapCfmCode_okHT _ le_rfl) ⟨hQ1 _, hQ1 _, hQ1 _⟩
    (redOps_of_redOpsB (O := pqAtomicOps) pqMFOpB _ hO') (by decide) (by omega)

theorem canonKiTSig_redGenOK1HT (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := (kiSdWS w (by omega)).domCodec
    letI := (kiSdWS w (by omega)).pairCodec
    RedGenOK1HT (I := kiSdJ w (by omega)) 35 w MainSecurity.RAMMacros.none sEnc kiAns
      (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15)) (canonKiTSigR S b w (by omega)) :=
  canonKiT_redGenOK1HT_gen hw64 hw192 (by omega) _ (sigKH_pqMFOpB S b)

theorem canonKiTGdh_redGenOK1HT (S : Setup) (b : QueryBudget) {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) :
    letI := (kiSdWS w (by omega)).domCodec
    letI := (kiSdWS w (by omega)).pairCodec
    RedGenOK1HT (I := kiSdJ w (by omega)) 35 w MainSecurity.RAMMacros.none sEnc kiAns
      (pqEMF w) (pqECNatAuthSigDdhG w (by omega) (2 ^ 15)) (canonKiTGdhR S b w (by omega)) :=
  canonKiT_redGenOK1HT_gen hw64 hw192 (by omega) _ (gdhKH_pqMFOpB S b)

private theorem layoutOK_triple {w n a b c : ℕ} (ha : a ≤ 250000) (hb : b ≤ 250000) (hc : c ≤ 250000) :
    LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3 a ∧ LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3 b ∧
    LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3 c :=
  let mk {x} (hx : x ≤ 250000) : LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3 x :=
    ⟨by decide, by dsimp only [kiGdhHB]; omega, by dsimp only [kiGdhHB]; omega⟩
  ⟨mk ha, mk hb, mk hc⟩

theorem kiTSig_layoutOK (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    let hw0 : 0 < w := by omega
    LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3 (compReq (pqEMF w) (kiGdhEC w hw0) (canonKiTSigR S b w hw0).init) ∧
    LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3 (compReq (pqEMF w) (kiGdhEC w hw0) (canonKiTSigR S b w hw0).handle) ∧
    LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3 (compReq (pqEMF w) (kiGdhEC w hw0) (canonKiTSigR S b w hw0).finish) :=
  let hb := canonKiTSig_phase_boundsG S b (m := 2 ^ 15) hw
  layoutOK_triple (hb.2.1.trans (by decide)) (hb.2.2.2.1.trans (by decide)) (hb.2.2.2.2.2.trans (by decide))

theorem kiTGdh_layoutOK (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    let hw0 : 0 < w := by omega
    LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3 (compReq (pqEMF w) (kiGdhEC w hw0) (canonKiTGdhR S b w hw0).init) ∧
    LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3 (compReq (pqEMF w) (kiGdhEC w hw0) (canonKiTGdhR S b w hw0).handle) ∧
    LayoutOK (kiGdhFB w n) (kiGdhHB w n) 3 (compReq (pqEMF w) (kiGdhEC w hw0) (canonKiTGdhR S b w hw0).finish) :=
  let hb := canonKiTGdh_phase_boundsG S b (m := 2 ^ 15) hw
  layoutOK_triple (hb.2.1.trans (by decide)) (hb.2.2.2.1.trans (by decide)) (hb.2.2.2.2.2.trans (by decide))

private theorem canonKiT_hp_le_hm_gen {rIn out : Ty pqAtomicSig} (S : Setup) (b : QueryBudget)
    {w n c0 c1 xF : ℕ} (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192)
    (hc0 : c0 ≤ keyIndKindCounts b 0) (hc1 : c1 ≤ keyIndKindCounts b 1)
    (R : CostedReduction pqAtomicOps SIf (keyIndSpec S) (pqKeyIndCodec S) rIn .unit .bool out)
    (sp : ArmSplitNums) (hT : Compile.CompileSimOn.RedQueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthR R))
    (hCl : clampTypeCost rIn + 4 ≤ 4000) (hFixLe : R.init.cost + R.finish.cost ≤ sp.cFix)
    (hSpLe : sp.cFix + keyIndKindCounts b 0 * sp.cOn + keyIndKindCounts b 1 * sp.cOff ≤ stepCostBudgetSplitRAM S b b.q_ro)
    (hxF : xF ≤ 1000000000 + 500000000 * (keyIndKindCounts b 0 * (keyIndKindCounts b 0 + 1)) +
      50000000 * keyIndKindCounts b 1 + 60 * ((keyIndKindCounts b 0 + 1) * (n + 1))) :
    let Rd := reSampR (pqBaseSampFn w hw0) (canonKiTruncR tightWidths (pqSigDdhToAuthR (clampIn1 R)))
    pqCanon1Hp w (keyIndNIO n) Rd.init.cost Rd.finish.cost xF 8120 (keyIndKindCounts b 0) n 280 100
      240050000 sp c0 c1 ≤ pqCanonHm S b b.q_ro (keyIndNIO n) n := by
  have hTc := pqSigDdhToAuthR_clampIn1 R ▸ redQueriesIn_clampIn1 _ _ hT
  have hInit : (clampPhase1 R.init).cost ≤ R.init.cost + 4000 := (cost_clampPhase1_le R.init).trans (by omega)
  refine canon1_hp_le_hm S b hw0 (keyIndNIO_ge_n n) hq192 (keyIndKindCounts b) rfl rfl hc0 hc1
    (by decide) (by decide) (by decide) hxF sp ?_ hSpLe
  dsimp only [reSampR]; rw [cost_reSampC, cost_reSampC]
  have hi := canonKiTruncC_cost_le _ hTc.init; have hf := canonKiTruncC_cost_le _ hT.finish
  dsimp only [canonKiTruncR, mapQueryRed, canonKiTruncC, pqSigDdhToAuthR, clampIn1] at hi hf ⊢; omega

theorem canonKiTSig_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192) (hc0 : c0 ≤ keyIndKindCounts b 0) (hc1 : c1 ≤ keyIndKindCounts b 1) :
    pqCanon1Hp w (keyIndNIO n) (canonKiTSigR S b w hw0).init.cost (canonKiTSigR S b w hw0).finish.cost
      (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).sigXF 8120 (keyIndKindCounts b 0) n 280
      100 240050000 (canonKeyIndSplitNums S b).sig c0 c1 ≤ pqCanonHm S b b.q_ro (keyIndNIO n) n :=
  canonKiT_hp_le_hm_gen S b hw0 hq192 hc0 hc1 _ _ (sigKH_toAuth_inRange S b) (by decide)
    (canonKeyIndSplitOK S b).sig.fix_le (canonKeyIndSplitOK S b).sig.split_le (by dsimp only [canonKeyIndNatFuels]; omega)

theorem canonKiTGdh_hp_le_hm (S : Setup) (b : QueryBudget) {w n c0 c1 : ℕ}
    (hw0 : 0 < w) (hq192 : b.q_total ≤ 2 ^ 192) (hc0 : c0 ≤ keyIndKindCounts b 0) (hc1 : c1 ≤ keyIndKindCounts b 1) :
    pqCanon1Hp w (keyIndNIO n) (canonKiTGdhR S b w hw0).init.cost (canonKiTGdhR S b w hw0).finish.cost
      (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).gdhXF 8120 (keyIndKindCounts b 0) n 280
      100 240050000 (canonKeyIndSplitNums S b).gdh c0 c1 ≤ pqCanonHm S b b.q_ro (keyIndNIO n) n :=
  canonKiT_hp_le_hm_gen S b hw0 hq192 hc0 hc1 _ _ (gdhKH_toAuth_inRange S b) (by decide)
    (canonKeyIndSplitOK S b).gdh.fix_le (canonKeyIndSplitOK S b).gdh.split_le (by dsimp only [canonKeyIndNatFuels]; omega)

theorem shortAnsAt_pqChal_to_keyIndNativeSigDdhAns {w : ℕ} (hw0 : 0 < w) :
    ∀ g x (a' : (primSpec + sigAndDdhSpec).Range ((kiSdWS w hw0).wireIso.toQ ⟨g, x⟩)),
      ShortAnsAt (primSpec + sigAndDdhSpec) pqChalAnsBudget ((kiSdWS w hw0).wireIso.toQ ⟨g, x⟩) a' →
      kiAns g x ((kiSdWS w hw0).wireIso.ansBack ⟨g, x⟩ a') := by
  let ws := kiSdWS w hw0; let ab := ansBridgeReSamp pqAuthSigDdhAnsBridge (pqBaseSampFn w hw0)
  intro g x a' hSA; let y := ws.wireIso.ansBack ⟨g, x⟩ a'
  have hiff := (shortAnsAt_wireIso_iff ws.wireIso pqChalAnsBudget ⟨g, x⟩ a').mp hSA
  have hlay : (layEnc sEnc (pqAuthSigDdhAnsBridge.codLay g) y).length ≤ pqChalAnsBudget (ab.toQ g x) := by
    have hc : ab.codLay g = pqAuthSigDdhAnsBridge.codLay g := by rcases g with _ | (_ | ⟨⟩) <;> rfl
    change (aEnc (kiSdJ w hw0) g x y).length ≤ (qEnc (kiSdJ w hw0) g x).length + pqChalAnsBudget (ws.toQ g x) at hiff
    rw [kiSdWS_aEnc_split hw0 g x y, kiSdWS_toQ hw0 g x, hc, List.length_append] at hiff
    exact Nat.le_of_add_le_add_left hiff
  rcases g with (pt | _) | g2
  · exact hlay.trans (by
      cases pt <;> (try rcases x with ⟨_, _, _⟩) <;>
        simp [ab, ansBridgeReSamp, pqAuthSigDdhAnsBridge, pqAuthSigDdhToQ,
          _root_.SignalPqxdh.Costed.AuthPTag.enc, ReductionDsl.PTag.enc, pqChalAnsBudget, pqPrimAnsBudget, keyIndAnsCap])
  · trivial
  · exact hlay.trans (by
      cases g2 <;> simp [ab, ansBridgeReSamp, pqAuthSigDdhAnsBridge, pqAuthSigDdhToQ, pqChalAnsBudget, keyIndAnsCap])

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts
