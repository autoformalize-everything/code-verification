/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXCore -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Form1.GenOKCAt
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW
import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXGdh
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXRo
import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXSig
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight
import Computational.Proofs.WordRAM.Form1.SokS
import Computational.Proofs.WordRAM.Native.PqPhaseLaySer

/-!
# V2 Handle Short-State, `exactX`, `sig`/`gdh`-Finish, & Kind-1 RO `rSer` (`KiV2SigGdhDX`)
-/

public section

set_option autoImplicit false

open scoped ReductionDsl
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename embedTy embedVar exprRename
  exprRename_eval finSidToNatExpr mapComp mapExpr tlSigDdhKeyInd)
open Computational.Proofs.SignalPqxdh.Delta.KeyInd1KeyActiveProgs (gdh1KeyActiveStateTy
  saInner sig1KeyActiveStTy)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (gdh1KeyActiveKindStateTy
  gdhKindRoArm liftSigDdhNoFgArm liftSigDdhSessArm sig1KeyActiveKindStTy
  sig1KeyKindBaseFinish sig1KeyKindFinishC sigGetFgAtomicE sigHasForgeryAtomicE sigKindRoArm
  sigSetFgAtomicE)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgsH (fgKeyInd1KeyGapDhKindAtomicProgH
  gdh1KeyKindFinishCH gdh1KeyKindHandleCH sig1KeyKindHandleCH sigKeyInd1KeyKindAtomicProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (accPayToNatE
  atomicRNoneE dispatchKeyIndQ finPairToNatE finTripleToNatE initPayToNatE ren2 ren3 runAt2
  runAt3 wkRen1)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhK (KeyIndKFuels
  fgSessCtrTy fgSessScanPackC fgShadowAtomicTy gdhLift1Key keyIndKFuelsOfBudget
  liftGdhAtomic roParsedPostPosShadowAtomicC roParsedPrePos160C roParsedPrePos192C
  roParsedShadowAtomicC roPosPackTy roRawFallbackShadowAtomicC sampleDrKey96LiftC
  simShadowAtomicTy)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (gdhFinishKH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqMFOpB)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.AuthNoDhSecrets (AvoidsDhSecrets containsDhSecretsB)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (costAtS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach (compQFit_rename)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BShp BShpOK natOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange mapQueryComp
  tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (gdhKH_toAuth_inRange
  sigKH_toAuth_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (canonKiTGdhR canonKiTSigR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (canonKiTruncC
  canonKiTruncC_costAtS_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTruncFitsW (authDeclAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonSigDdhLeafOK (AuthSigDdhArgLen)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhCerts (KeyIndRespShort SIf
  gsupp_kiTComp_eq_raw keyIndRSer_time_le_1200k kiAF kiAns kiRawAns kiT_exactX_le_rawDynX
  kiTruncX kiTruncX_compRename noDhSecretsKeyInd_of_respShort)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXBase (KiArmCert accQRawShp declShp
  fgShp gdh1Shp initQRawShp mapL polyFin polyOn polyRo respShp shAuxShp sig1Shp simShp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXCore (DX GS GdhStepStateShort
  KiComp SigStateShort bshpB bu_rawShp dispatchKeyIndQ_eval dx_bind_le dx_gs_ite_guard
  dx_gs_runAt2 dx_rename encQ_bytes_le encR envAvoidsDh_of_all ew ew_accPay_v0 ew_finPair_v0
  ew_finSid_v0 ew_finTriple_v0 ew_finVal_v0 ew_initPay_v0 hd_rawShp
  keyIndRespShort_of_bshp_noDh mkBshpB redOps_canonKiT)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXGdh (arm_gdhAccNoOpk arm_gdhAccOpk
  arm_gdhCorrupt arm_gdhFin arm_gdhIni arm_gdhInitP arm_gdhOpk arm_gdhReg arm_gdhRevSpk
  arm_gdhReveal arm_gdhSpk arm_gdhTest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXRo (arm_ro)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDXSig (arm_sigAccNoOpk arm_sigAccOpk
  arm_sigCorrupt arm_sigFin arm_sigIni arm_sigInitP arm_sigOpk arm_sigReg arm_sigRevSpk
  arm_sigReveal arm_sigSpk arm_sigTest)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplitNums canonKeyIndNatFuels
  costAtS_reSampC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonHeadline (armSplitNumsOf1
  canonKeyIndSplitNums)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiSdJ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiGdhPhase (kiGdhEC)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (gdhKH_pqMFOpB sigKH_pqMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSplitCosts (fgKeyInd1KeyGapDhKindAtomicProgH_splitCert
  sigKeyInd1KeyKindAtomicProgH_splitCert)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (bytes_encode_length
  keyIndGame_roQuery_len_le_wireMax)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC)
open Computational.Proofs.WordRAM.Form1.SokS (exprWork_rename)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (NoDhSecretsKeyInd keyIndRSer
  keyIndRSer_time_le)
open MainSecurity.RAMBound (ramWireMax)
open ReductionDsl (Comp Env Expr PB Ty Var bits bundleV hdrV pqAtomicOps pqAtomicSig
  pqKeyIndCodec sidV)
open SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup SetupFits32)
open SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open SignalPqxdh.LegacyCosted (pqxdhOps)
open SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open SignalPqxdh.Security.RAM (keyIndGame)
open SignalPqxdh.Security.ReductionDsl.KeyInd (PT accQTy initQTy isSomeE keyIndRespTy
  s1Forgery sessionIdTy simTy)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDX

open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)
open _root_.SignalPqxdh.LegacyCosted (pqxdhOps)
open _root_.SignalPqxdh.Security (keyIndKindCounts keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open ReductionDsl.CostAlg.Work (exprWork)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndGapDhKH (gdhFinishKH)
open SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Form1.Pqxdh.Link (pqBaseSampFn)

attribute [local irreducible] Compile.Interface.gsupp AuthMkSimDynXEval.compLoopCaps

private abbrev LegSig := _root_.SignalPqxdh.LegacyCosted.pqSigAndDdhIface
private abbrev LegA stTy qTy := Comp pqxdhOps LegSig [stTy, qTy] (.prod keyIndRespTy stTy)
abbrev StA (stTy : PT) : Ty pqAtomicSig := .prod (embedTy stTy) fgShadowAtomicTy
abbrev StOK (stTy : PT) (stShp : BShp (embedTy stTy)) :=
  BShpOK 0 (StA stTy) (stShp, shAuxShp)
private abbrev PayE (S : Setup) (stTy : PT) (PayA : Ty pqAtomicSig) (qPayTy : PT) :=
  Expr pqAtomicOps (PayA :: [StA stTy, (pqKeyIndCodec S).Q]) (embedTy qPayTy)
private abbrev ArmOK {stTy qTy} (stShp : BShp (embedTy stTy))
    (qShp : BShp (embedTy qTy)) f (a : LegA stTy qTy) :=
  KiArmCert (.cons stShp (.cons qShp .nil)) (respShp, stShp) polyOn (kiAF f) f.kOff (mapL a)
private abbrev IsRDrKey (r : (embedTy keyIndRespTy).denote) : Prop :=
  ∃ dk, r = .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl dk))))))))
local notation "kC" => pqKeyIndCodec
local notation "kG" => keyIndGame
local notation "kF" => keyIndKFuelsOfBudget
local notation "kK" => keyIndKindCounts
local notation "kQ" => keyIndQueryKind
local notation "QF" => compQFit authDeclAns (AuthSigDdhArgLen (2 ^ 32))
noncomputable abbrev kiEx (w : ℕ) (hw0 : 0 < w) {Γ t} :=
  exactX (I := kiSdJ w hw0) kiRawAns (pqEMF w) (kiGdhEC w hw0) (Γ := Γ) (t := t)
abbrev kiGs (w : ℕ) (hw0 : 0 < w) {α} := gsupp (kiSdJ w hw0) kiAns (α := α)

private abbrev ArmRes (S : Setup) (w B : ℕ) {Γ R} (c : KiComp Γ R) (ρ : Env Γ)
    (P : R.denote → Prop) : Prop :=
  (SetupFits32 S → DX w (kiTruncX c) ρ ≤ B) ∧ (∀ v ∈ GS (kiTruncX c) ρ, P v) ∧ QF (pqSigDdhToAuthC c) ρ

private theorem pqSigDdhToAuthC_compRename {Γ Δ t}
    (ξ : ∀ {a}, Var Γ a → Var Δ a) (c : KiComp Γ t) :
    pqSigDdhToAuthC (compRename ξ c) = compRename ξ (pqSigDdhToAuthC c) := by
  induction c generalizing Δ with
  | query g _ => rcases g with _ | (_ | _) <;> rfl
  | _ => simp only [pqSigDdhToAuthC, compRename, *]

private theorem qfit_runAt2 {Γ a b t} (e1 : Expr pqAtomicOps Γ a) (e2 : Expr pqAtomicOps Γ b)
    (c : KiComp [a, b] t) (ρ : Env Γ)
    (hq : QF (pqSigDdhToAuthC c) (.cons (e1.eval ρ) (.cons (e2.eval ρ) .nil))) :
    QF (pqSigDdhToAuthC (runAt2 e1 e2 c)) ρ := by
  refine ⟨trivial, fun _ hx2 => ⟨trivial, fun _ hx1 => ?_⟩⟩
  rw [mem_gsupp_pure hx2, mem_gsupp_pure hx1, exprRename_eval e1 .succ ρ _ (fun _ => rfl),
    pqSigDdhToAuthC_compRename]
  exact (compQFit_rename _ _ (pqSigDdhToAuthC c) ren2 (.cons (e1.eval ρ) (.cons (e2.eval ρ) .nil))
    (.cons (e1.eval ρ) (.cons (e2.eval ρ) ρ))
    (fun | .zero | .succ .zero => rfl | .succ (.succ v) => nomatch v)).mpr hq

/-! ## §1. `sig-finish` & `gdh-finish` Certificates -/

theorem canonKiTSig_finish_dx_short (S : Setup) (b : QueryBudget) {w : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (st : sig1KeyActiveKindStTy.denote)
    (hst : SigStateShort st) (c₀ : Bool) :
    let hw0 : 0 < w := by omega
    kiEx w hw0 (canonKiTSigR S b w hw0).finish (.cons st (.cons c₀ .nil)) ≤ 1_000_000_000 ∧
    ∀ y ∈ kiGs w hw0 (wireEval (canonKiTSigR S b w hw0).finish (.cons st (.cons c₀ .nil))),
      y.1.length ≤ 1569 ∧ y.2.length ≤ 64 := by
  intro hw0
  have hIn := arm_sigFin 0 hw64 hw192 (.cons st.1 (.cons c₀ .nil)) ⟨hst.1, trivial, trivial⟩
    (KiV2SigGdhDXCore.envAvoidsDh_of_all (by decide) _)
  have hRun := dx_gs_runAt2 (w := w)
    (P := fun (y : Bytes × Bytes) => y.1.length ≤ 1569 ∧ y.2.length ≤ 64)
    (.fst .v0) .v1 (mapComp tlSigDdhKeyInd sig1KeyKindBaseFinish) (.cons st (.cons c₀ .nil))
    ⟨hIn.1, fun y hy => ⟨bshpB (k := 1569) (hIn.2.1 y hy).1.1, bshpB (k := 64) (hIn.2.1 y hy).1.2⟩⟩
  refine ⟨(kiT_exactX_le_rawDynX hw0 _ (redOps_canonKiT w hw0 _ (sigKH_pqMFOpB S b)).2.2 _).trans
    (hRun.1.trans (by simp [ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, exprWork, polyFin, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.eval])), fun y hy =>
    hRun.2 y ((Set.ext_iff.mp (gsupp_kiTComp_eq_raw hw0 sig1KeyKindFinishC _) y).mp hy)⟩

theorem canonKiTGdh_finish_dx_short (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (st : gdh1KeyActiveKindStateTy.denote)
    (hst : GdhStepStateShort st) (c₀ : Bool) :
    let hw0 : 0 < w := by omega
    kiEx w hw0 (canonKiTGdhR S b w hw0).finish (.cons st (.cons c₀ .nil)) ≤
      (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).gdhXF ∧
    ∀ y ∈ kiGs w hw0 (wireEval (canonKiTGdhR S b w hw0).finish (.cons st (.cons c₀ .nil))),
      y.length ≤ 32 := by
  intro hw0
  let f := kF S b
  have hIn := arm_gdhFin S f 0 hw64 hw192 (.cons st.1.1.1 (.cons c₀ .nil))
    ⟨hst.1.1.1, trivial, trivial⟩ (KiV2SigGdhDXCore.envAvoidsDh_of_all (by decide) _)
  have hRun := dx_gs_runAt2 (w := w) (P := fun (y : Bytes) => y.length ≤ 32)
    (.fst (.fst (.fst .v0))) .v1 (liftGdhAtomic gdhLift1Key (gdhFinishKH S f))
    (.cons st (.cons c₀ .nil)) ⟨hIn.1, fun y hy => bshpB (k := 32) (hIn.2.1 y hy).1⟩
  have hPoly : polyFin.eval (kiAF f) (f.kOn + f.kOff) 0 ≤
      (canonKeyIndNatFuels b n (canonKeyIndSplitNums S b)).gdhXF := by
    have hOn : f.kOn = kK b 0 := rfl
    have hOff : f.kOff = kK b 1 := rfl
    have := Nat.le_mul_of_pos_right (kK b 0) (by omega : 0 < kK b 0 + 1)
    have := Nat.mul_le_mul_left (kK b 0) (by omega : kK b 0 ≤ kK b 0 + 1)
    dsimp only [polyFin, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.eval, kiAF, canonKeyIndNatFuels]
    rw [hOn, hOff] at *
    omega
  refine ⟨(kiT_exactX_le_rawDynX hw0 _ (redOps_canonKiT w hw0 _ (gdhKH_pqMFOpB S b)).2.2 _).trans
    (hRun.1.trans (by simp only [ReductionDsl.Expr.v0, ReductionDsl.Expr.v1, exprWork, Nat.zero_add]; exact hPoly)),
    fun y hy => hRun.2 y ((Set.ext_iff.mp (gsupp_kiTComp_eq_raw hw0 (gdh1KeyKindFinishCH S b) _) y).mp hy)⟩

theorem canonKiTGdh_finish_qfit (S : Setup) (b : QueryBudget)
    (st : gdh1KeyActiveKindStateTy.denote) (hst : GdhStepStateShort st) (c₀ : Bool) :
    QF (pqSigDdhToAuthC (fgKeyInd1KeyGapDhKindAtomicProgH S b).finish) (.cons st (.cons c₀ .nil)) :=
  qfit_runAt2 (.fst (.fst (.fst .v0))) .v1 (liftGdhAtomic gdhLift1Key (gdhFinishKH S (kF S b))) _
    ((arm_gdhFin S (kF S b) 0 le_rfl (by decide) (.cons st.1.1.1 (.cons c₀ .nil))
      ⟨hst.1.1.1, trivial, trivial⟩ (KiV2SigGdhDXCore.envAvoidsDh_of_all (by decide) _)).2.2 rfl)

/-! ## §2. Unified Arm Lift Combinators, RO Core, & Parametric Handle Closer -/

private abbrev armRes_dispatchKeyIndQ {S : Setup} {w B : ℕ} {σ R : Ty pqAtomicSig}
    (P : R.denote → Prop) (st : σ.denote) (t : KeyIndQuery S)
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14} :=
  dispatchKeyIndQ_eval (S := S) (σ := σ) (R := R) (fun c ρ => ArmRes S w B c ρ P)
    (fun c x y ρ' => propext (by
      have hW : ∀ {a} (v : Var _ a), (ReductionDsl.Env.cons x (.cons y ρ')).get (wkRen1 v) = (ReductionDsl.Env.cons x ρ').get v :=
        fun v => by cases v <;> rfl
      simp only [ArmRes, GS, kiTruncX_compRename, pqSigDdhToAuthC_compRename,
        dx_rename _ wkRen1 _ _ hW, wireEval_rename _ wkRen1 _ _ hW, compQFit_rename _ _ _ wkRen1 _ _ hW]))
    (fun _ _ _ _ _ hx => propext (by
      simp only [ArmRes, DX, GS, kiTruncX, canonKiTruncC, mapQueryComp, pqSigDdhToAuthC,
        dynX, exprWork, wireEval, compQFit, ReductionDsl.Expr.eval, hx, Nat.zero_add]; rfl))
    (fun _ _ _ _ _ hy => propext (by
      simp only [ArmRes, DX, GS, kiTruncX, canonKiTruncC, mapQueryComp, pqSigDdhToAuthC,
        dynX, exprWork, wireEval, compQFit, ReductionDsl.Expr.eval, hy, Nat.zero_add]; rfl))
    st t (a1 := a1) (a2 := a2) (a3 := a3) (a4 := a4) (a5 := a5) (a6 := a6) (a7 := a7)
    (a8 := a8) (a9 := a9) (a10 := a10) (a11 := a11) (a12 := a12) (a13 := a13) (a14 := a14)

private theorem dx_gs_armCert {S : Setup} {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (f : KeyIndKFuels) {stTy armStTy qPayTy : PT} {PayA : Ty pqAtomicSig}
    {stE : Expr pqAtomicOps (PayA :: [StA stTy, (kC S).Q]) (embedTy armStTy)}
    {payE : PayE S stTy PayA qPayTy}
    {mkOut : Expr pqAtomicOps ((.prod (embedTy keyIndRespTy) (embedTy armStTy)) :: PayA :: [StA stTy, (kC S).Q])
      (.prod (embedTy keyIndRespTy) (StA stTy))}
    {arm : LegA armStTy qPayTy} {stShp : BShp (embedTy stTy)}
    {armShp : BShp (embedTy armStTy)} {payShp : BShp (embedTy qPayTy)}
    {ρ : Env (PayA :: [StA stTy, (kC S).Q])} {Q : Prop}
    (hStE0 : ew w stE ρ = 0) (hMk0 : ∀ r, ew w mkOut (.cons r ρ) = 0)
    (hStIn : BShpOK 0 (embedTy armStTy) armShp (stE.eval ρ))
    (hPay : BShpOK 0 (embedTy qPayTy) payShp (payE.eval ρ))
    (hp : SetupFits32 S → ew w payE ρ ≤ 100_000)
    (hnd : [embedTy armStTy, embedTy qPayTy].all (fun t => !containsDhSecretsB t) = true)
    (hArm : ArmOK armShp payShp f arm) (hQ : Q → False)
    (hOut : ∀ r, BShpOK 0 _ (respShp, armShp) r → AvoidsDhSecrets _ r →
      let v := mkOut.eval (.cons r ρ)
      KeyIndRespShort v.1 ∧ StOK stTy stShp v.2) :
    ArmRes S w (polyOn.eval (kiAF f) f.kOff 0 + 100_000)
      (ReductionDsl.Comp.bind (runAt2 stE payE (mapComp tlSigDdhKeyInd arm)) (.ret mkOut)) ρ
      (fun v => KeyIndRespShort v.1 ∧ StOK stTy stShp v.2 ∧ (Q → v.1 = .inl () ∨ IsRDrKey v.1)) := by
  have hA := hArm 0 hw64 hw192 (.cons (stE.eval ρ) (.cons (payE.eval ρ) .nil))
    ⟨hStIn, hPay, trivial⟩ (envAvoidsDh_of_all hnd _)
  have hr := dx_gs_runAt2 (w := w) stE payE (mapComp tlSigDdhKeyInd arm) ρ ⟨hA.1, hA.2.1⟩
  refine ⟨fun hF => (dx_bind_le (c := kiTruncX (runAt2 stE payE (mapComp tlSigDdhKeyInd arm)))
      (k := kiTruncX (.ret mkOut)) (B₁ := 100_000 + polyOn.eval (kiAF f) f.kOff 0) (B₂ := 0)
      (hr.1.trans (by have := hp hF; dsimp only [ew] at hStE0 this; omega))
      fun r _ => (hMk0 r).le).trans (by omega),
    fun v hv => by
      obtain ⟨r, hr1, hv⟩ := mem_gsupp_bind hv; rw [mem_gsupp_pure hv]
      obtain ⟨hb, hnd'⟩ := hr.2 r hr1; have ho := hOut r hb hnd'
      exact ⟨ho.1, ho.2, fun q => (hQ q).elim⟩,
    ⟨qfit_runAt2 stE payE (mapComp tlSigDdhKeyInd arm) ρ (hA.2.2 rfl), fun _ _ => trivial⟩⟩

private theorem dx_gs_nf {S : Setup} {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (f : KeyIndKFuels) {stTy qPayTy : PT} {stShp : BShp (embedTy stTy)}
    (hNdSt : containsDhSecretsB (embedTy stTy) = false) {st : (StA stTy).denote}
    (hst : StOK stTy stShp st) {PayA : Ty pqAtomicSig} {payE : PayE S stTy PayA qPayTy}
    {arm : LegA stTy qPayTy} {payShp : BShp (embedTy qPayTy)}
    {payA : PayA.denote} {qE : ((kC S).Q).denote} {Q : Prop}
    (hp : SetupFits32 S → ew w payE (.cons payA (.cons st (.cons qE .nil))) ≤ 100_000)
    (hnd : containsDhSecretsB (embedTy qPayTy) = false) (hArm : ArmOK stShp payShp f arm)
    (hpay : BShpOK 0 (embedTy qPayTy) payShp (payE.eval (.cons payA (.cons st (.cons qE .nil)))))
    (hQ : Q → False) :
    ArmRes S w (polyOn.eval (kiAF f) f.kOff 0 + 100_000)
      (liftSigDdhNoFgArm S payE arm) (.cons payA (.cons st (.cons qE .nil)))
      (fun v => KeyIndRespShort v.1 ∧ StOK stTy stShp v.2 ∧ (Q → v.1 = .inl () ∨ IsRDrKey v.1)) :=
  dx_gs_armCert hw64 hw192 f (armStTy := stTy) (armShp := stShp) (stE := .fst .v1) (payE := payE)
    (mkOut := .pair (.fst .v0) (.pair (.snd .v0) (.snd .v2))) rfl (fun _ => rfl)
    hst.1 hpay hp (by simp [hNdSt, hnd]) hArm hQ fun _ hb hnd' =>
      ⟨keyIndRespShort_of_bshp_noDh hb.1 hnd'.2.1, hb.2, hst.2⟩

private theorem dx_gs_se {S : Setup} {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (f : KeyIndKFuels) {stTy qPayTy : PT} {stShp : BShp (embedTy stTy)}
    (hNdFg : containsDhSecretsB (embedTy (.prod stTy fgSessCtrTy)) = false)
    {st : (StA stTy).denote} (hst : StOK stTy stShp st) {PayA : Ty pqAtomicSig}
    {payE : PayE S stTy PayA qPayTy} {arm : LegA (.prod stTy fgSessCtrTy) qPayTy}
    {payShp : BShp (embedTy qPayTy)} {payA : PayA.denote} {qE : ((kC S).Q).denote} {Q : Prop}
    (hpay : BShpOK 0 (embedTy qPayTy) payShp (payE.eval (.cons payA (.cons st (.cons qE .nil)))))
    (hp : SetupFits32 S → ew w payE (.cons payA (.cons st (.cons qE .nil))) ≤ 100_000)
    (hnd : containsDhSecretsB (embedTy qPayTy) = false) (hArm : ArmOK (stShp, fgShp) payShp f arm)
    (hQ : Q → False) :
    ArmRes S w (polyOn.eval (kiAF f) f.kOff 0 + 100_000)
      (liftSigDdhSessArm S payE arm) (.cons payA (.cons st (.cons qE .nil)))
      (fun v => KeyIndRespShort v.1 ∧ StOK stTy stShp v.2 ∧ (Q → v.1 = .inl () ∨ IsRDrKey v.1)) :=
  dx_gs_armCert hw64 hw192 f (armStTy := .prod stTy fgSessCtrTy) (armShp := (stShp, fgShp))
    (stE := .pair (.fst .v1) (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1))))) (payE := payE)
    (mkOut := .pair (.fst .v0) (.pair (.fst (.snd .v0))
      (.pair (.fst (.snd (.snd .v0))) (.pair (.snd (.snd (.snd .v0))) (.snd (.snd (.snd .v2)))))))
    rfl (fun _ => rfl) ⟨hst.1, hst.2.1, hst.2.2.1⟩ hpay hp
    (by simp [hNdFg, hnd]) hArm hQ fun _ hb hnd' =>
      ⟨keyIndRespShort_of_bshp_noDh hb.1 hnd'.2.1, hb.2.1, hb.2.2.1, hb.2.2.2, hst.2.2.2⟩

local macro "closeDrKey" hz:ident : tactic =>
  `(tactic| (
    obtain ⟨x, hx, $hz⟩ := mem_gsupp_bind $hz
    repeat (obtain ⟨_, _, hx⟩ := mem_gsupp_bind hx)
    rw [mem_gsupp_pure $hz, mem_gsupp_pure hx]; exact ⟨_, rfl⟩))

attribute [local irreducible]
  SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlSearchB192C
  SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.avlInsertAtPathC
  fgSessScanPackC sampleDrKey96LiftC roParsedPrePos160C roParsedPrePos192C in
private theorem roParsedShadow_isRDrKey (f : KeyIndKFuels) (ρ : Env [simShadowAtomicTy, PB 192])
    {y} (hy : y ∈ GS (kiTruncX (roParsedShadowAtomicC gdhLift1Key f)) ρ) : IsRDrKey y.1 := by
  have hRaw : ∀ (ρ' : Env [simShadowAtomicTy, PB 192]) {z},
      z ∈ GS (kiTruncX (roRawFallbackShadowAtomicC gdhLift1Key f)) ρ' → IsRDrKey z.1 := by
    intro ρ' z hz; unfold roRawFallbackShadowAtomicC at hz
    obtain ⟨u, _, hz⟩ := mem_gsupp_bind hz
    dsimp only [GS, kiTruncX, canonKiTruncC, mapQueryComp, pqSigDdhToAuthC, wireEval,
      ReductionDsl.Expr.eval, ReductionDsl.Expr.v0] at hz
    simp only [ReductionDsl.Env.get] at hz
    cases hu : u.1 with
    | none =>
      simp only [hu] at hz
      obtain ⟨_, _, hz⟩ := mem_gsupp_bind hz; obtain ⟨_, _, hz⟩ := mem_gsupp_bind hz
      closeDrKey hz
    | some _ => simp only [hu] at hz; closeDrKey hz
  have hPost : ∀ (ρ' : Env [embedTy roPosPackTy, simShadowAtomicTy, PB 192]) {z},
      z ∈ GS (kiTruncX (roParsedPostPosShadowAtomicC gdhLift1Key f)) ρ' → IsRDrKey z.1 := by
    intro ρ' z hz; unfold roParsedPostPosShadowAtomicC at hz
    obtain ⟨u1, _, hz⟩ := mem_gsupp_bind hz; obtain ⟨u2, _, hz⟩ := mem_gsupp_bind hz
    dsimp only [GS, kiTruncX, canonKiTruncC, mapQueryComp, pqSigDdhToAuthC, wireEval,
      ReductionDsl.Expr.eval, ReductionDsl.Expr.v0, ReductionDsl.Expr.v1] at hz
    simp only [ReductionDsl.Env.get] at hz
    cases u2 with
    | some _ => dsimp only at hz; closeDrKey hz
    | none =>
      dsimp only at hz
      cases hu1 : u1.1 with
      | some _ => simp only [hu1] at hz; closeDrKey hz
      | none =>
        simp only [hu1] at hz
        obtain ⟨_, _, hz⟩ := mem_gsupp_bind hz; obtain ⟨_, _, hz⟩ := mem_gsupp_bind hz
        closeDrKey hz
  have hBindRunPost : ∀ {Γ p a b c d} (pre : Comp pqAtomicOps SIf Γ p)
      (e1 : Expr pqAtomicOps (p :: Γ) a) (e2 : Expr pqAtomicOps (p :: Γ) b)
      (e3 : Expr pqAtomicOps (p :: Γ) c)
      (m : Comp pqAtomicOps SIf [a, b, c] (.prod (embedTy keyIndRespTy) d)) (ρ' : Env Γ) {z},
      (∀ σ {z}, z ∈ GS (kiTruncX m) σ → IsRDrKey z.1) →
      z ∈ GS (kiTruncX (.bind pre (runAt3 e1 e2 e3 m))) ρ' → IsRDrKey z.1 := by
    intro _ _ _ _ _ _ pre e1 e2 e3 m ρ' z hm hz
    have h0 : kiTruncX (.bind pre (runAt3 e1 e2 e3 m)) =
        .bind (kiTruncX pre) (.bind (.ret e3) (.bind (.ret (exprRename .succ e2))
          (.bind (.ret (exprRename (fun v => .succ (.succ v)) e1))
            (compRename ren3 (kiTruncX m))))) :=
      congrArg (fun d => ReductionDsl.Comp.bind (kiTruncX pre) (.bind (.ret e3)
        (.bind (.ret (exprRename .succ e2))
          (.bind (.ret (exprRename (fun v => .succ (.succ v)) e1)) d)))) (kiTruncX_compRename ren3 m)
    rw [h0] at hz
    obtain ⟨w, _, hz⟩ := mem_gsupp_bind hz
    obtain ⟨a3, _, hz⟩ := mem_gsupp_bind hz
    obtain ⟨a2, _, hz⟩ := mem_gsupp_bind hz
    obtain ⟨a1, _, hz⟩ := mem_gsupp_bind hz
    rw [wireEval_rename (kiTruncX m) ren3 (.cons a1 (.cons a2 (.cons a3 .nil)))
      (.cons a1 (.cons a2 (.cons a3 (.cons w ρ'))))
      (fun | .zero | .succ .zero | .succ (.succ .zero) => rfl | .succ (.succ (.succ v)) => nomatch v)] at hz
    exact hm (.cons a1 (.cons a2 (.cons a3 .nil))) hz
  have hIte : ∀ {Γ d} (e : Expr pqAtomicOps Γ .bool)
      (c1 c2 : Comp pqAtomicOps SIf Γ (.prod (embedTy keyIndRespTy) d)) (ρ' : Env Γ) {z},
      (z ∈ GS (kiTruncX c1) ρ' → IsRDrKey z.1) → (z ∈ GS (kiTruncX c2) ρ' → IsRDrKey z.1) →
      z ∈ GS (kiTruncX (.ite e c1 c2)) ρ' → IsRDrKey z.1 := by
    intro _ _ e c1 c2 ρ' z h1 h2 hz
    change z ∈ gsupp pqAuthSigAndDdhIface kiRawAns
      (if e.eval ρ' = true then wireEval (kiTruncX c1) ρ' else wireEval (kiTruncX c2) ρ') at hz
    split_ifs at hz
    · exact h1 hz
    · exact h2 hz
  unfold roParsedShadowAtomicC at hy
  exact hIte _ _ _ ρ (hRaw ρ)
    (hIte _ _ _ ρ (hBindRunPost _ .v0 .v1 .v2 _ ρ (fun σ _ => hPost σ))
      (hIte _ _ _ ρ (hBindRunPost _ .v0 .v1 .v2 _ ρ (fun σ _ => hPost σ)) (hRaw ρ))) hy

private theorem dx_gs_ro_run {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) {S : Setup}
    (f : KeyIndKFuels) (stTy : PT) (stShp : BShp (embedTy stTy))
    (getShE : Expr pqAtomicOps [PB 192, StA stTy, (kC S).Q] simShadowAtomicTy)
    (mkOut : Expr pqAtomicOps [(.prod (embedTy keyIndRespTy) simShadowAtomicTy), PB 192, StA stTy, (kC S).Q]
      (.prod (embedTy keyIndRespTy) (StA stTy)))
    (ρ0 : Env [PB 192, StA stTy, (kC S).Q])
    (hsh : BShpOK 0 simShadowAtomicTy (simShp, shAuxShp) (getShE.eval ρ0))
    (hsec : (ρ0.get .zero).length ≤ 116508)
    (hGet0 : ew w getShE ρ0 = 0) (hMk0 : ∀ r, ew w mkOut (.cons r ρ0) = 0)
    (hMkOk : ∀ r : (ReductionDsl.Ty.prod (embedTy keyIndRespTy) simShadowAtomicTy).denote,
      BShpOK 0 _ (respShp, (simShp, shAuxShp)) r → AvoidsDhSecrets _ r → IsRDrKey r.1 →
      let v := mkOut.eval (.cons r ρ0)
      KeyIndRespShort v.1 ∧ StOK stTy stShp v.2 ∧ IsRDrKey v.1) :
    let c := ReductionDsl.Comp.bind (runAt2 getShE .v0 (roParsedShadowAtomicC gdhLift1Key f)) (.ret mkOut)
    DX w (kiTruncX c) ρ0 ≤ polyRo.eval (kiAF f) f.kOff 0 ∧
    (∀ v ∈ GS (kiTruncX c) ρ0, KeyIndRespShort v.1 ∧ StOK stTy stShp v.2 ∧ (True → v.1 = .inl () ∨ IsRDrKey v.1)) ∧
    QF (pqSigDdhToAuthC c) ρ0 := by
  have hC := arm_ro f 0 hw64 hw192 (.cons (getShE.eval ρ0) (.cons (ρ0.get .zero) .nil)) ⟨hsh, mkBshpB hsec, trivial⟩
    (KiV2SigGdhDXCore.envAvoidsDh_of_all (by decide) _)
  have hRun := dx_gs_runAt2 (w := w)
    (P := fun (y : (ReductionDsl.Ty.prod (embedTy keyIndRespTy) simShadowAtomicTy).denote) =>
      BShpOK 0 _ (respShp, (simShp, shAuxShp)) y ∧ AvoidsDhSecrets _ y ∧ IsRDrKey y.1)
    getShE .v0 (roParsedShadowAtomicC gdhLift1Key f) ρ0
    ⟨hC.1, fun y hy => ⟨(hC.2.1 y hy).1, (hC.2.1 y hy).2, roParsedShadow_isRDrKey f _ hy⟩⟩
  refine ⟨(dx_bind_le (c := kiTruncX (runAt2 getShE .v0 (roParsedShadowAtomicC gdhLift1Key f)))
      (k := kiTruncX (.ret mkOut)) (B₁ := polyRo.eval (kiAF f) f.kOff 0) (B₂ := 0)
      (hRun.1.trans (by dsimp only [ew] at hGet0; rw [hGet0]; change 0 + 0 + _ ≤ _; omega))
      fun r _ => (hMk0 r).le).trans (by omega),
    fun v hv => by
      obtain ⟨r, hr, hv⟩ := mem_gsupp_bind hv; rw [mem_gsupp_pure hv]
      obtain ⟨hbr, hndr, hdk⟩ := hRun.2 r hr; have ho := hMkOk r hbr hndr hdk
      exact ⟨ho.1, ho.2.1, fun _ => Or.inr ho.2.2⟩,
    ⟨qfit_runAt2 getShE .v0 (roParsedShadowAtomicC gdhLift1Key f) ρ0 (hC.2.2 rfl), fun _ _ => trivial⟩⟩

private theorem dx_gs_sig_ro {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (S : Setup)
    (f : KeyIndKFuels) (st : sig1KeyActiveKindStTy.denote) (sec : Bytes)
    (qE : ((kC S).Q).denote) (hst : SigStateShort st) (hsec : sec.length ≤ 116508) :
    ArmRes S w (polyRo.eval (kiAF f) f.kOff 0)
      (sigKindRoArm S f) (.cons sec (.cons st (.cons qE .nil)))
      (fun v => KeyIndRespShort v.1 ∧ SigStateShort v.2 ∧ (True → v.1 = .inl () ∨ IsRDrKey v.1)) := by
  let ρ0 : Env [PB 192, sig1KeyActiveKindStTy, (kC S).Q] := .cons sec (.cons st (.cons qE .nil))
  have hBr := dx_gs_ro_run hw64 hw192 f sig1KeyActiveStTy sig1Shp
    (.pair (sigGetFgAtomicE (.fst .v1)) (.snd .v1))
    (.pair (.fst .v0) (.pair (sigSetFgAtomicE (.fst .v2) (.fst (.snd .v0))) (.snd (.snd .v0))))
    ρ0 ⟨hst.1.2.1, hst.2⟩ hsec
    (by simp only [ew, sigGetFgAtomicE, exprWork, ReductionDsl.Expr.eval, ReductionDsl.Expr.v1, Nat.zero_add, Nat.add_zero]
        exact (exprWork_rename (pqEMF w).opX _ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.ren1 (.cons st.1 .nil) (.cons st.1 ρ0) (fun | .zero => rfl)).trans rfl)
    (fun r => by
        simp only [ew, sigSetFgAtomicE, exprWork, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0, ReductionDsl.Expr.v2, ReductionDsl.Env.get, Nat.zero_add, Nat.add_zero]
        exact (exprWork_rename (pqEMF w).opX _ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.ren1
          (.cons (t := .prod (embedTy sig1KeyActiveStTy) (embedTy simTy)) (st.1, r.2.1) .nil)
          (.cons (t := .prod (embedTy sig1KeyActiveStTy) (embedTy simTy)) (st.1, r.2.1) (.cons r ρ0)) (fun | .zero => rfl)).trans rfl)
    (fun _ hbr hndr hdk => ⟨keyIndRespShort_of_bshp_noDh hbr.1 hndr.2.1, ⟨⟨hst.1.1, hbr.2.1, hst.1.2.2⟩, hbr.2.2⟩, hdk⟩)
  unfold sigKindRoArm
  have hBoth := dx_gs_ite_guard (w := w) (B_g := 0) (B_t := 0) (B_f := polyRo.eval (kiAF f) f.kOff 0)
    (cond := sigHasForgeryAtomicE (.fst .v1))
    (ct := kiTruncX (.ret (.pair (atomicRNoneE (S := S)) .v1))) (cf := kiTruncX _)
    (by dsimp only [sigHasForgeryAtomicE, exprWork, ReductionDsl.Expr.eval, ReductionDsl.Expr.v1, ReductionDsl.Env.get, Nat.zero_add]
        change 0 + exprWork (pqEMF w).opX (exprRename Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.ren1 _) (.cons st.1 ρ0) ≤ 0
        rw [Nat.zero_add, exprWork_rename (pqEMF w).opX _ Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK.ren1 (.cons st.1 .nil) (.cons st.1 ρ0) (fun | .zero => rfl)]
        simp only [isSomeE, saInner, s1Forgery, mapExpr, exprWork, ReductionDsl.Expr.eval, embedVar, ReductionDsl.Env.get]
        cases st.1.2.2.2.2.2 <;> exact Nat.le_refl 0)
    (fun _ => ⟨Nat.zero_le _, fun _ hv => by rw [mem_gsupp_pure hv]; exact ⟨trivial, hst, fun _ => Or.inl rfl⟩⟩)
    (fun _ => ⟨hBr.1, hBr.2.1⟩)
  refine ⟨fun _ => hBoth.1.trans (by rw [max_eq_right (Nat.zero_le _), Nat.zero_add]), hBoth.2, ?_⟩
  dsimp only [pqSigDdhToAuthC, compQFit]; split_ifs; exact hBr.2.2

private theorem dx_gs_gdh_ro {w : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (S : Setup)
    (f : KeyIndKFuels) (st : gdh1KeyActiveKindStateTy.denote) (sec : Bytes)
    (qE : ((kC S).Q).denote) (hst : GdhStepStateShort st) (hsec : sec.length ≤ 116508) :
    ArmRes S w (polyRo.eval (kiAF f) f.kOff 0)
      (gdhKindRoArm S f) (.cons sec (.cons st (.cons qE .nil)))
      (fun v => KeyIndRespShort v.1 ∧ GdhStepStateShort v.2 ∧ (True → v.1 = .inl () ∨ IsRDrKey v.1)) :=
  have h := dx_gs_ro_run hw64 hw192 f gdh1KeyActiveStateTy gdh1Shp
    (.pair (.snd (.fst (.fst (.fst .v1)))) (.snd .v1))
    (.pair (.fst .v0) (.pair (.pair (.pair (.pair (.fst (.fst (.fst (.fst .v2)))) (.fst (.snd .v0)))
      (.snd (.fst (.fst .v2)))) (.snd (.fst .v2))) (.snd (.snd .v0))))
    (.cons sec (.cons st (.cons qE .nil))) ⟨hst.1.1.1.2, hst.2⟩ hsec rfl (fun _ => rfl) fun _ hbr hndr hdk =>
      ⟨keyIndRespShort_of_bshp_noDh hbr.1 hndr.2.1, ⟨⟨⟨⟨hst.1.1.1.1, hbr.2.1⟩, hst.1.1.2⟩, hst.1.2⟩, hbr.2.2⟩, hdk⟩
  ⟨fun _ => h.1, h.2.1, h.2.2⟩

private theorem bshp_sid (sid : (embedTy sessionIdTy).denote) :
    BShpOK 0 (embedTy sessionIdTy) (declShp 32 1568 _) sid := by
  rcases sid with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> simp [BShpOK, declShp, natOK]

private abbrev HandleBothRes (S : Setup) (w : ℕ) (f : KeyIndKFuels) {stTy : PT}
    (stShp : BShp (embedTy stTy))
    (hdl : KiComp [StA stTy, (kC S).Q] (.prod (embedTy keyIndRespTy) (StA stTy)))
    (st : (StA stTy).denote) (t : KeyIndQuery S) : Prop :=
  ArmRes S w (if (kQ t).val = 0 then polyOn.eval (kiAF f) f.kOff 0 + 100_000
      else polyRo.eval (kiAF f) f.kOff 0)
    hdl (.cons st (.cons ((kC S).qenc t) .nil))
    (fun v => KeyIndRespShort v.1 ∧ StOK stTy stShp v.2 ∧ ((kQ t).val = 1 → v.1 = .inl () ∨ IsRDrKey v.1))

private theorem dx_gs_handle_both_gen {S : Setup} {w n : ℕ} (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hn : n ≤ ramWireMax) (f : KeyIndKFuels) {stTy : PT} {stShp : BShp (embedTy stTy)}
    (hNdSt : containsDhSecretsB (embedTy stTy) = false)
    (hNdFg : containsDhSecretsB (embedTy (.prod stTy fgSessCtrTy)) = false)
    (st : (StA stTy).denote) (t : KeyIndQuery S) (hst : StOK stTy stShp st)
    (hq : ((kG S).encQ t).length ≤ n)
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a12 a13 a14}
    {a10 : KiComp [PB 192, StA stTy, (kC S).Q] (.prod (embedTy keyIndRespTy) (StA stTy))}
    (ha1 : ArmOK (qTy := .nat) stShp none f a1) (ha2 : ArmOK (qTy := .nat) stShp none f a2)
    (ha3 : ArmOK (qTy := .prod .nat .nat) stShp (none, none) f a3)
    (ha4 : ArmOK (qTy := .prod .nat (.prod .nat .nat)) stShp (none, (none, none)) f a4)
    (ha5 : ArmOK (qTy := initQTy) (stShp, fgShp) initQRawShp f a5)
    (ha6 : ArmOK (qTy := initQTy) (stShp, fgShp) initQRawShp f a6)
    (ha7 : ArmOK (qTy := accQTy) (stShp, fgShp) accQRawShp f a7)
    (ha8 : ArmOK (qTy := accQTy) (stShp, fgShp) accQRawShp f a8)
    (ha9 : ArmOK (qTy := sessionIdTy) stShp (declShp 32 1568 _) f a9)
    (h10 : ∀ sec : Bytes, sec.length ≤ 116508 →
      ArmRes S w (polyRo.eval (kiAF f) f.kOff 0)
        a10 (.cons sec (.cons st (.cons ((kC S).qenc (.roQuery sec)) .nil)))
        (fun v => KeyIndRespShort v.1 ∧ StOK stTy stShp v.2 ∧ (True → v.1 = .inl () ∨ IsRDrKey v.1)))
    (ha12 : ArmOK (qTy := sessionIdTy) stShp (declShp 32 1568 _) f a12)
    (ha13 : ArmOK (qTy := .base (.bytes 32)) stShp (⟨116508, 0⟩ : BLin) f a13)
    (ha14 : ArmOK (qTy := .prod .nat .nat) stShp (none, none) f a14) :
    HandleBothRes S w f stShp (dispatchKeyIndQ S .v1
      (liftSigDdhNoFgArm S (ReductionDsl.Expr.op (O := pqAtomicOps) (ReductionDsl.AtomicPureOp.finVal S.N_id) .v0) a1)
      (liftSigDdhNoFgArm S (ReductionDsl.Expr.op (O := pqAtomicOps) (ReductionDsl.AtomicPureOp.finVal S.N_id) .v0) a2)
      (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) a3)
      (liftSigDdhNoFgArm S (finTripleToNatE S.N_id S.N_recv S.N_opk .v0) a4)
      (liftSigDdhSessArm S (initPayToNatE S.N_send_opk S .v0) a5)
      (liftSigDdhSessArm S (initPayToNatE S.N_send_no_opk S .v0) a6)
      (liftSigDdhSessArm S (accPayToNatE S.N_opk S .v0) a7)
      (liftSigDdhSessArm S (accPayToNatE S.N_no_opk S .v0) a8)
      (liftSigDdhNoFgArm S (finSidToNatExpr S .v0) a9) a10
      (.ret (.pair (atomicRNoneE (S := S)) .v1))
      (liftSigDdhNoFgArm S (finSidToNatExpr S .v0) a12) (liftSigDdhNoFgArm S .v0 a13)
      (liftSigDdhNoFgArm S (finPairToNatE S.N_id S.N_recv .v0) a14)) st t := by
  have hndI : containsDhSecretsB (embedTy initQTy) = false := by decide
  have hndA : containsDhSecretsB (embedTy accQTy) = false := by decide
  have hndS : containsDhSecretsB (embedTy sessionIdTy) = false := by decide
  have hQ0 : (0 : Fin 2).val = 1 → False := by decide
  let nf := fun {qTy : PT} {PayA : Ty pqAtomicSig} {payE : PayE S stTy PayA qTy}
      {arm : LegA stTy qTy} {payShp : BShp (embedTy qTy)} {payA : PayA.denote} {qE : ((kC S).Q).denote}
      hp hnd hArm hpay =>
    dx_gs_nf hw64 hw192 f hNdSt hst (qPayTy := qTy) (PayA := PayA) (payE := payE) (arm := arm)
      (payShp := payShp) (payA := payA) (qE := qE) hp hnd hArm hpay hQ0
  let se := fun {qTy : PT} {PayA : Ty pqAtomicSig} {payE : PayE S stTy PayA qTy}
      {arm : LegA (.prod stTy fgSessCtrTy) qTy} {payShp : BShp (embedTy qTy)} {payA : PayA.denote} {qE : ((kC S).Q).denote}
      hpay hp hnd hArm =>
    dx_gs_se hw64 hw192 f hNdFg hst (qPayTy := qTy) (PayA := PayA) (payE := payE) (arm := arm)
      (payShp := payShp) (payA := payA) (qE := qE) hpay hp hnd hArm hQ0
  dsimp only [HandleBothRes]
  rw [armRes_dispatchKeyIndQ]
  cases t with
  | initPrin u => exact nf (fun hF => ew_finVal_v0 hw64 hF.1 u _) rfl ha1 trivial
  | corruptIK u => exact nf (fun hF => ew_finVal_v0 hw64 hF.1 u _) rfl ha2 trivial
  | genSPK u j => exact nf (fun hF => ew_finPair_v0 hw64 hF.1 hF.2.1 (u, j) _) rfl ha3 ⟨trivial, trivial⟩
  | genOPK u j o => exact nf (fun hF => ew_finTriple_v0 hw64 hF.1 hF.2.1 hF.2.2.1 (u, j, o) _) rfl ha4 ⟨trivial, trivial, trivial⟩
  | initiateOPK u i bu => exact se (bu_rawShp hn (encR _ bu hq)) (fun hF => ew_initPay_v0 hw64 hF.1 hF.2.2.2.2.1 (u, i, bundleV bu) _) hndI ha5
  | initiateNoOPK u i bu => exact se (bu_rawShp hn (encR _ bu hq)) (fun hF => ew_initPay_v0 hw64 hF.1 hF.2.2.2.2.2 (u, i, bundleV bu) _) hndI ha6
  | acceptOPK k j o hd => exact se (hd_rawShp hn (encR _ hd hq)) (fun hF => ew_accPay_v0 hw64 hF.1 hF.2.1 hF.2.2.1 (k, j, o, hdrV hd) _) hndA ha7
  | acceptNoOPK k j l hd => exact se (hd_rawShp hn (encR _ hd hq)) (fun hF => ew_accPay_v0 hw64 hF.1 hF.2.1 hF.2.2.2.1 (k, j, l, hdrV hd) _) hndA ha8
  | testSession sid => exact nf (fun hF => ew_finSid_v0 hw64 hF (sidV sid) _) hndS ha9 (bshp_sid _)
  | roQuery sec =>
    have hr := h10 sec (keyIndGame_roQuery_len_le_wireMax hn hq)
    exact ⟨hr.1, fun v hv => ⟨(hr.2.1 v hv).1, (hr.2.1 v hv).2.1, fun _ => (hr.2.1 v hv).2.2 trivial⟩, hr.2.2⟩
  | revealDhSecrets =>
    exact ⟨fun _ => Nat.zero_le _, fun v hv => by rw [mem_gsupp_pure hv]; exact ⟨trivial, hst, fun _ => Or.inl rfl⟩, trivial⟩
  | revealSessionKey sid => exact nf (fun hF => ew_finSid_v0 hw64 hF (sidV sid) _) hndS ha12 (bshp_sid _)
  | registerKey sk => exact nf (fun _ => Nat.zero_le _) rfl ha13 (mkBshpB (encQ_bytes_le hn (encR _ sk hq)))
  | revealSpkSk u j => exact nf (fun hF => ew_finPair_v0 hw64 hF.1 hF.2.1 (u, j) _) rfl ha14 ⟨trivial, trivial⟩

private theorem dx_gs_sig_handle_both (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax)
    (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S) (hst : SigStateShort st)
    (hq : ((kG S).encQ t).length ≤ n) :
    HandleBothRes S w (kF S b) sig1Shp (sig1KeyKindHandleCH S b) st t := by
  unfold sig1KeyKindHandleCH; set f := kF S b
  exact dx_gs_handle_both_gen hw64 hw192 hn f (by decide) (by decide) st t hst hq
    (arm_sigInitP f) (arm_sigCorrupt f) (arm_sigSpk f) (arm_sigOpk f) (arm_sigIni S f true)
    (arm_sigIni S f false) (arm_sigAccOpk S f) (arm_sigAccNoOpk S f) (arm_sigTest f)
    (fun sec hsec => dx_gs_sig_ro hw64 hw192 S f st sec _ hst hsec)
    (arm_sigReveal f) (arm_sigReg f) (arm_sigRevSpk f)

private theorem dx_gs_gdh_handle_both (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax)
    (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S) (hst : GdhStepStateShort st)
    (hq : ((kG S).encQ t).length ≤ n) :
    HandleBothRes S w (kF S b) gdh1Shp (gdh1KeyKindHandleCH S b) st t := by
  unfold gdh1KeyKindHandleCH; set f := kF S b
  exact dx_gs_handle_both_gen hw64 hw192 hn f (by decide) (by decide) st t hst hq
    (arm_gdhInitP f) (arm_gdhCorrupt f) (arm_gdhSpk f) (arm_gdhOpk f) (arm_gdhIni S f true)
    (arm_gdhIni S f false) (arm_gdhAccOpk S f) (arm_gdhAccNoOpk S f) (arm_gdhTest f)
    (fun sec hsec => dx_gs_gdh_ro hw64 hw192 S f st sec _ hst hsec)
    (arm_gdhReveal f) (arm_gdhReg f) (arm_gdhRevSpk f)

/-! ## §3. Exported `handle_short` Seams & Bundled `handle_all` Theorems -/

private theorem rDrKey_or_rNone_rSer_le_100k (w : ℕ) {S : Setup} (t : KeyIndQuery S)
    {r : (embedTy keyIndRespTy).denote} (hs : KeyIndRespShort r)
    (hform : r = .inl () ∨ IsRDrKey r) : 5 + (keyIndRSer w []).time r + 5 ≤ 100_000 := by
  have := keyIndRSer_time_le w (π := []) (by simp) t (noDhSecretsKeyInd_of_respShort hs)
  have hidx : ∀ idx ≤ 10, (MainSecurity.BitCodec.encode idx).length ≤ 12 := fun idx _ => by
    have := Abstract.ShortAnsWitness.encode_nat_len_le idx
    have := Nat.log_lt_of_lt_pow (by omega) (show idx + 1 < 2 ^ 4 by omega)
    omega
  rcases hform with rfl | ⟨⟨rk, ck, pqk⟩, rfl⟩
  · have : (MainSecurity.BitCodec.encode ((kC S).rdec t (.inl ()))).length ≤ 12 := hidx 0 (by decide)
    omega
  · obtain ⟨_, _, _⟩ : rk.length ≤ 32 ∧ ck.length ≤ 32 ∧ pqk.length ≤ 32 := hs
    have := hidx 8 (by decide)
    have : (MainSecurity.BitCodec.encode ((kC S).rdec t (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (rk, (ck, pqk))))))))))))).length ≤ 1000 := by
      change (MainSecurity.BitCodec.encode (8 : ℕ) ++ (MainSecurity.BitCodec.encode rk ++ MainSecurity.BitCodec.encode ck ++ MainSecurity.BitCodec.encode pqk)).length ≤ _
      have := bytes_encode_length rk; have := bytes_encode_length ck; have := bytes_encode_length pqk
      simp only [List.length_append]; omega
    omega

private theorem handle_dx_gen (S : Setup) (b : QueryBudget) {n E cC hC cOn cOff : ℕ}
    (t : KeyIndQuery S)
    (hEx : E ≤ if (kQ t).val = 0 then polyOn.eval (kiAF (kF S b)) (kF S b).kOff 0 + 100_000
      else polyRo.eval (kiAF (kF S b)) (kF S b).kOff 0)
    (hCost : cC ≤ 58 * hC) (hC0 : (kQ t).val = 0 → hC ≤ cOn) (hC1 : (kQ t).val = 1 → hC ≤ cOff)
    (hOnLb : 1336 * (kF S b).kOff + 13836 * (kF S b).kOn + 102026 ≤ cOn)
    (hOffLb : 4420 * bits ((kF S b).kOff + 2 * (kF S b).kOn + 1) + 1345 * (kF S b).kOn + 8726 ≤ cOff) :
    E ≤ 4_000_000_000 * (b.q_total + 1) + 150 * (n + 1) ∧
    ((kQ t).val = 0 → 35 * cC + E ≤ 8120 * cOn + (4_000_000_000 * (kK b 0 + 1) + 150 * (n + 1))) ∧
    ((kQ t).val = 1 → 35 * cC + E ≤ 8120 * cOff + (400_000_000 + 20 * (n + 1))) := by
  set f := kF S b
  have : f.kOn ≤ b.q_total := Nat.min_le_right _ _
  have : f.kOff ≤ b.q_total := Nat.min_le_right _ _
  have : bits (f.kOff + 2 * f.kOn + 1) ≤ f.kOff + 2 * f.kOn + 2 := Nat.succ_le_succ (Nat.log_le_self 2 _)
  have hFg : f.kFg ≤ f.kOn + f.kOff := Nat.min_le_right _ _
  have hAvl : f.kAvl = f.kOff + 2 * f.kOn + 1 := rfl
  have hK0 : kK b 0 = f.kOn := rfl
  have hEx0 : (kQ t).val = 0 → E ≤ 320_000_000 + 223_000_000 * f.kOn + 3_000_000 * f.kOff + 100_000 := fun h0 => by
    rw [h0] at hEx
    simp only [↓reduceIte, polyOn, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.eval, kiAF, Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at hEx
    omega
  have hEx1 : ¬ (kQ t).val = 0 →
      E ≤ 90_000_000 + 3_000_000 * f.kOn + 7_500_000 * (2 * bits (f.kOff + 2 * f.kOn + 1)) := fun h0 => by
    rw [ite_eq_right h0] at hEx
    dsimp only [polyRo, Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval.FuelPoly.eval, kiAF, avlHeightCap] at hEx
    rw [hAvl] at hEx
    omega
  rw [hK0]
  refine ⟨by by_cases h : (kQ t).val = 0 <;> [have := hEx0 h; have := hEx1 h] <;> omega,
    fun hk0 => by have := hEx0 hk0; have := hC0 hk0; omega,
    fun hk1 => by have := hEx1 (by omega); have := hC1 hk1; omega⟩

abbrev HandleAllRes (S : Setup) (b : QueryBudget) {w n : ℕ} (hw0 : 0 < w) {stTy : PT}
    (stShp : BShp (embedTy stTy)) (sp : ArmSplitNums)
    (hdl : KiComp [StA stTy, (kC S).Q] (.prod (embedTy keyIndRespTy) (StA stTy)))
    (st : (StA stTy).denote) (t : KeyIndQuery S) : Prop :=
  let hdlT := reSampC (pqBaseSampFn w hw0) (kiTruncX hdl)
  let ρ := ReductionDsl.Env.cons st (.cons ((kC S).qenc t) .nil)
  QF (pqSigDdhToAuthC hdl) ρ ∧
  (kiEx w hw0 hdlT ρ ≤ 4_000_000_000 * (b.q_total + 1) + 150 * (n + 1) ∧
    ((kQ t).val = 0 → 35 * costAtS hdlT ρ + kiEx w hw0 hdlT ρ ≤
      8120 * sp.cOn + (4_000_000_000 * (kK b 0 + 1) + 150 * (n + 1))) ∧
    ((kQ t).val = 1 → 35 * costAtS hdlT ρ + kiEx w hw0 hdlT ρ ≤
      8120 * sp.cOff + (400_000_000 + 20 * (n + 1)))) ∧
  (∀ v ∈ kiGs w hw0 (wireEval hdlT ρ),
    KeyIndRespShort v.1 ∧ NoDhSecretsKeyInd v.1 ∧ 5 + (keyIndRSer w []).time v.1 + 5 ≤ 1200010 ∧
    StOK stTy stShp v.2 ∧ ((kQ t).val = 1 → 5 + (keyIndRSer w []).time v.1 + 5 ≤ 100_000))

private theorem handle_all_of_both {S : Setup} {b : QueryBudget} {w n : ℕ}
    (hw0 : 0 < w) {stTy : PT} {stShp : BShp (embedTy stTy)}
    {hdl : KiComp [StA stTy, (kC S).Q] (.prod (embedTy keyIndRespTy) (StA stTy))}
    {st : (StA stTy).denote} {t : KeyIndQuery S} {sp : ArmSplitNums}
    (hFit : SetupFits32 S)
    (hOp : CompOps (fun o => pqMFOpB o = true) (reSampC (pqBaseSampFn w hw0) (kiTruncX hdl)))
    (hInR : QueriesIn (AuthSigDdhTagInRange tightWidths) (pqSigDdhToAuthC hdl))
    (hC0 : (kQ t).val = 0 → costAtS hdl (.cons st (.cons ((kC S).qenc t) .nil)) ≤ sp.cOn)
    (hC1 : (kQ t).val = 1 → costAtS hdl (.cons st (.cons ((kC S).qenc t) .nil)) ≤ sp.cOff)
    (hOnLb : 1336 * (kF S b).kOff + 13836 * (kF S b).kOn + 102026 ≤ sp.cOn)
    (hOffLb : 4420 * bits ((kF S b).kOff + 2 * (kF S b).kOn + 1) + 1345 * (kF S b).kOn + 8726 ≤ sp.cOff)
    (hB : HandleBothRes S w (kF S b) stShp hdl st t) :
    HandleAllRes S b (n := n) hw0 stShp sp hdl st t :=
  ⟨hB.2.2,
   handle_dx_gen S b (n := n) t ((kiT_exactX_le_rawDynX hw0 _ hOp _).trans (hB.1 hFit))
     ((costAtS_reSampC (pqBaseSampFn w hw0) _ _).le.trans (canonKiTruncC_costAtS_le hdl hInR _))
     hC0 hC1 hOnLb hOffLb,
   fun v hv => by
     have h := hB.2.1 v ((Set.ext_iff.mp (gsupp_kiTComp_eq_raw hw0 hdl _) v).mp hv)
     exact ⟨h.1, noDhSecretsKeyInd_of_respShort h.1,
       by have := keyIndRSer_time_le_1200k w (π := []) (by simp) t h.1; omega,
       h.2.1, fun hk1 => rDrKey_or_rNone_rSer_le_100k w t h.1 (h.2.2 hk1)⟩⟩

theorem canonKiTSig_handle_all (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax) (hFit : SetupFits32 S)
    (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S)
    (hst : SigStateShort st) (hq : ((kG S).encQ t).length ≤ n) :
    HandleAllRes S b (n := n) (by omega : 0 < w) sig1Shp (canonKeyIndSplitNums S b).sig
      (sigKeyInd1KeyKindAtomicProgH S b).handle st t :=
  handle_all_of_both (by omega) hFit (redOps_canonKiT w (by omega) _ (sigKH_pqMFOpB S b)).2.1
    (sigKH_toAuth_inRange S b).handle
    (fun hk0 => (sigKeyInd1KeyKindAtomicProgH_splitCert S b).on_le st t (Fin.ext hk0))
    (fun hk1 => (sigKeyInd1KeyKindAtomicProgH_splitCert S b).off_le st t (Fin.ext hk1))
    (by dsimp only [canonKeyIndSplitNums, armSplitNumsOf1, sigKeyInd1KeyKindAtomicProgH_splitCert, keyIndKFuelsOfBudget]; omega)
    (by dsimp only [canonKeyIndSplitNums, armSplitNumsOf1, sigKeyInd1KeyKindAtomicProgH_splitCert, keyIndKFuelsOfBudget]; omega)
    (dx_gs_sig_handle_both S b hw64 hw192 hn st t hst hq)

theorem canonKiTGdh_handle_all (S : Setup) (b : QueryBudget) {w n : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hn : n ≤ ramWireMax) (hFit : SetupFits32 S)
    (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S)
    (hst : GdhStepStateShort st) (hq : ((kG S).encQ t).length ≤ n) :
    HandleAllRes S b (n := n) (by omega : 0 < w) gdh1Shp (canonKeyIndSplitNums S b).gdh
      (fgKeyInd1KeyGapDhKindAtomicProgH S b).handle st t :=
  handle_all_of_both (by omega) hFit (redOps_canonKiT w (by omega) _ (gdhKH_pqMFOpB S b)).2.1
    (gdhKH_toAuth_inRange S b).handle
    (fun hk0 => (fgKeyInd1KeyGapDhKindAtomicProgH_splitCert S b).on_le st t (Fin.ext hk0))
    (fun hk1 => (fgKeyInd1KeyGapDhKindAtomicProgH_splitCert S b).off_le st t (Fin.ext hk1))
    (by dsimp only [canonKeyIndSplitNums, armSplitNumsOf1, fgKeyInd1KeyGapDhKindAtomicProgH_splitCert, keyIndKFuelsOfBudget]; omega)
    (by dsimp only [canonKeyIndSplitNums, armSplitNumsOf1, fgKeyInd1KeyGapDhKindAtomicProgH_splitCert, keyIndKFuelsOfBudget]; omega)
    (dx_gs_gdh_handle_both S b hw64 hw192 hn st t hst hq)

private theorem handle_short_of_both {S : Setup} {b : QueryBudget} {w : ℕ} (hw : 0 < w)
    {stTy : PT} {stShp : BShp (embedTy stTy)}
    {hdl : KiComp [StA stTy, (kC S).Q] (.prod (embedTy keyIndRespTy) (StA stTy))}
    {st : (StA stTy).denote} {t : KeyIndQuery S}
    (hB : HandleBothRes S 64 (kF S b) stShp hdl st t)
    {v : ((kC S).R).denote × (StA stTy).denote}
    (hv : v ∈ kiGs w hw (wireEval (reSampC (pqBaseSampFn w hw) (kiTruncX hdl))
      (.cons st (.cons ((kC S).qenc t) .nil)))) :
    KeyIndRespShort v.1 ∧ NoDhSecretsKeyInd v.1 ∧ 5 + (keyIndRSer w []).time v.1 + 5 ≤ 1200010 ∧
      StOK stTy stShp v.2 :=
  have h := hB.2.1 v ((Set.ext_iff.mp (gsupp_kiTComp_eq_raw hw hdl _) v).mp hv)
  ⟨h.1, noDhSecretsKeyInd_of_respShort h.1,
    by have := keyIndRSer_time_le_1200k w (π := []) (by simp) t h.1; omega, h.2.1⟩

theorem canonKiTSig_handle_short (S : Setup) (b : QueryBudget) {w n : ℕ} (hw : 0 < w)
    (hn : n ≤ ramWireMax) (st : sig1KeyActiveKindStTy.denote) (t : KeyIndQuery S)
    (hst : SigStateShort st) (hq : ((kG S).encQ t).length ≤ n)
    {v : ((kC S).R).denote × sig1KeyActiveKindStTy.denote}
    (hv : v ∈ kiGs w hw (wireEval (canonKiTSigR S b w hw).handle (.cons st (.cons ((kC S).qenc t) .nil)))) :
    KeyIndRespShort v.1 ∧ NoDhSecretsKeyInd v.1 ∧ 5 + (keyIndRSer w []).time v.1 + 5 ≤ 1200010 ∧
      SigStateShort v.2 :=
  handle_short_of_both hw (dx_gs_sig_handle_both S b (w := 64) le_rfl (by decide) hn st t hst hq) hv

theorem canonKiTGdh_handle_short (S : Setup) (b : QueryBudget) {w n : ℕ} (hw : 0 < w)
    (hn : n ≤ ramWireMax) (st : gdh1KeyActiveKindStateTy.denote) (t : KeyIndQuery S)
    (hst : GdhStepStateShort st) (hq : ((kG S).encQ t).length ≤ n)
    {v : ((kC S).R).denote × gdh1KeyActiveKindStateTy.denote}
    (hv : v ∈ kiGs w hw (wireEval (canonKiTGdhR S b w hw).handle (.cons st (.cons ((kC S).qenc t) .nil)))) :
    KeyIndRespShort v.1 ∧ NoDhSecretsKeyInd v.1 ∧ 5 + (keyIndRSer w []).time v.1 + 5 ≤ 1200010 ∧
      GdhStepStateShort v.2 :=
  handle_short_of_both hw (dx_gs_gdh_handle_both S b (w := 64) le_rfl (by decide) hn st t hst hq) hv

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2SigGdhDX
