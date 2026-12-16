/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import SessionPrefixChainInLeafClasses appears in public #67 theorem signatures
public import Computational.Proofs.WordRAM.Session.AbstractBridge  -- proof-setup: allow-public-import SessionSecureAbstractAt, SessMapsPurePreds, SessionRAMLinkWAbs, and slotMultiWireAnsFit appear in public theorem signatures
public import Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight  -- proof-setup: allow-public-import dynSessionRAMRedsTight, dynSessionRAMFamilyTight, and dynSessionMapsAt appear in public theorem signatures
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.ExtAssembleC
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.ChainLink
import Computational.Proofs.WordRAM.Session.ClassesInst
import Computational.Proofs.WordRAM.Session.DslMaps
import Computational.Proofs.WordRAM.Session.DynIdBase
import Computational.Proofs.WordRAM.Session.DynIdsCompile
import Computational.Proofs.WordRAM.Session.DynIdsFsSim
import Computational.Proofs.WordRAM.Session.DynIdsTransducers
import Computational.Proofs.WordRAM.Session.DynSessionBounded
import Computational.Proofs.WordRAM.Session.DynSessionSlices
import Computational.Proofs.WordRAM.Session.DynSpkRegimeFsCongr
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8Compile
import Computational.Proofs.WordRAM.Session.Fig8DynFsAuthHoles
import Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore
import Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles
import Computational.Proofs.WordRAM.Session.Fig8ExtCode
import Computational.Proofs.WordRAM.Session.Fig8LiftCosts
import Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped
import Computational.Proofs.WordRAM.Session.Fig8RedParamsInst
import Computational.Proofs.WordRAM.Session.Fig8SimAssembler
import Computational.Proofs.WordRAM.Session.Fig8SimBridge
import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg
import Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka
import Computational.Proofs.WordRAM.Session.Fig8WFitBase
import Computational.Proofs.WordRAM.Session.Fig8WFitProofs
import Computational.Proofs.WordRAM.Session.Fig8WireBij
import Computational.Proofs.WordRAM.Session.FsCongrInst
import Computational.Proofs.WordRAM.Session.LiftCompile
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.LinkSlices
import Computational.Proofs.WordRAM.Session.MapsCongr
import Computational.Proofs.WordRAM.Session.OuterDFCongrW
import Computational.Proofs.WordRAM.Session.OuterDFDynRestCongrAgree
import Computational.Proofs.WordRAM.Session.SessOpAnsCap
import Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Closed Dynamic Session Congruence & Agreement (`Session/DynSessionLinkClosed`, `#61` & `#67`)

**Not trusted.** Combines all 34 dynamic Session Word-RAM reductions on `dynSessionRAMRedsTight` /
`dynSessionRAMFamilyTight` with zero residual hypotheses into:
* `exists_tightSessionRAMLinkWAbs_slotProps`,
* `DynSessionChainInLeafClassesTight` & `sessionSecureAbstract_of_tightDynChain` (`#61`),
* `hSessFam_of_tightPrefixChain` (`#67`).
-/

public section

set_option autoImplicit false

open scoped ENNReal
open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSM (Fig8Adv)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (MakesAtMostQueries admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_bounded)
open CryptoVerification.E2E.Abstract (SessAdvA SessGA SessPrimBundle SessionGroupAndKemOK
  SessionSecureAbstractAt evalSessInSecs sessGameAnsBudget sessionDescH sessionIOBound
  sessionPrimCap sessionTimeH)
open CryptoVerification.E2E.RAM (CkaG Fig8G FsG PrngG SessPrimArgs SessionRAMFamily
  SessionRAMReds advWire gameOf runAdv sessionRAMTimeMax sessionWireMin)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits GameAdvRAMWithinAt LawfulBitCodec OracleRangeCodec RAMMacros
  RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops atomicFig8Ops atomicSig
  ckaTargetIface fig8SmCodec fsaeadHeaderIface prngTargetIface)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed WireBij liftRed)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.Phase (InvN)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI reSampR totalQueries_reSampR)
open Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink
  (SessionPrefixChainInLeafClasses)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Native.SessLayPt (ptBitsOf_spec)
open Computational.Proofs.WordRAM.Session.AbstractBoundCollapse (SessMapsPurePreds
  sessionAdvantageMixAvgGMW_toMaps_pure_le)
open Computational.Proofs.WordRAM.Session.AbstractBridge (allGameQueriesFit_of_gameAdvRAMWithinAt
  ramWidthOK_sessionRAMTimeMax_of_timeH sessAbstractLeafPredsEqOn
  sessLeafPredsBounded_evalSessInSecs_eqOn sessionBoundScalar_eq_sessionAbstractBound
  session_bias_le_GMW_of_agreeW_honestCoins slotMultiWireAnsFit toScalarVals)
open Computational.Proofs.WordRAM.Session.ChainLink (spkDslMaps_v1SpkHaltedTier1_eq_clamped)
open Computational.Proofs.WordRAM.Session.ClassesInst (qbClasses)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps spkDslMaps)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeFsCongr (dynFs_congr_and_agree)
open Computational.Proofs.WordRAM.Session.DynIdBase (PureOpLift defaultIdKey dynExtOps dynInTy
  elimDynComp elimDynExpr elimDynRed elimDynRed_eval instDynRed pureOpLiftFig8 ren3)
open Computational.Proofs.WordRAM.Session.DynIdsCompile (dynFig8RedCKAAuth dynFig8RedCKAAuth_eval
  dynFig8RedCKAPriv dynFig8RedCKAPriv_eval dynFig8RedCKAPrivU dynFig8RedCKAPrivU_eval
  dynFig8RedFSPriv dynFig8RedFSPriv_eval dynFig8RedFSPrivCoin dynFig8RedFSPrivCoin_eval
  dynFig8RedPRNGAuth dynFig8RedPRNGAuth_eval dynFig8RedPRNGPriv dynFig8RedPRNGPriv_eval)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynFig8RedFSAuth dynFig8RedFSAuth_eval
  dynFig8RedFSAuthExt dynFig8RedFSAuthExt_inst)
open Computational.Proofs.WordRAM.Session.DynIdsTransducers (dynFig8Dst dynFig8FB dynFig8HB
  dynFig8SmCodecCode dynFig8XF dynFig8XI dynFig8XS dynSessionRAMReds dynSpkCompiledReds
  mkDynFig8RedParams)
open Computational.Proofs.WordRAM.Session.DynSessionBounded (dynSessionMapsAt
  dynSessionMapsAt_spkLeakRedU_agree dynSessionMapsAt_spkLeakRedU_congr dynSpkMapsAt)
open Computational.Proofs.WordRAM.Session.DynSessionSlices (compileDynFig8Adv_congrW_at
  compileDynFig8Adv_runAdv_wOpSamp dynCanonicalWFits dynSessAdvSimHolesAt_of_redHolesRB_opCap
  dynSessionMapsAt_challSimDF_agree_and_congr dynSessionMapsAt_challSim_agree_and_congr
  dynSessionMapsAt_privRedB_agree_and_congr dynSession_congr_dsl fsWF_slot_slotMultiWireAnsFit
  relaxClassesWF_sessionClassesAbs_slot)
open Computational.Proofs.WordRAM.Session.DynSpkOuterCoinTight (dynHop2PrfRedKTier1_agree_tight
  dynHop2PrgRedKTier1_agree_tight dynOuterCoin_agree_tight dynSessionRAMFamilyTight
  dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt dynSessionRAMRedsTight
  dynSpkCompiledRedsTight dynSpkLeakRed_agree_tight)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (sharedWF_fs_imp_fsChalAnsA_at)
open Computational.Proofs.WordRAM.Session.Fig8Compile (compileFig8Adv fig8ToSessOps
  fig8ToSessOps_eval liftSessBaseRed liftSessBaseRed_totalQueries ptStbl reSampEC sessBaseIface
  sessReSampFn sessReSampWireBij withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynFsAuthHoles (dynRedFSAuth_natCodecHolesRB)
open Computational.Proofs.WordRAM.Session.Fig8DynSessionBudgetsCore (dynFig8RedFSAuth_queryPkg)
open Computational.Proofs.WordRAM.Session.Fig8DynSingleHoles (dynRedCKAAuth_natCodecHolesRB
  dynRedCKAPrivU_natCodecHolesRB dynRedCKAPriv_natCodecHolesRB dynRedFSPrivCoin_natCodecHolesRB
  dynRedFSPriv_natCodecHolesRB dynRedPRNGAuth_natCodecHolesRB dynRedPRNGPriv_natCodecHolesRB
  dynSinglePair_redCKAAuth dynSinglePair_redCKAPriv dynSinglePair_redCKAPrivU
  dynSinglePair_redFSPriv dynSinglePair_redFSPrivCoin dynSinglePair_redPRNGAuth
  dynSinglePair_redPRNGPriv)
open Computational.Proofs.WordRAM.Session.Fig8ExtCode (mkSessRedParams sessBaseExtCodeC
  sessPureExtCode)
open Computational.Proofs.WordRAM.Session.Fig8LiftCosts (fig8QOutBounds_clamped)
open Computational.Proofs.WordRAM.Session.Fig8LiftCostsClamped (wOpSamp)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (ckaQC fig8Delta fig8Dst fig8FB
  fig8XF fsQC prngQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8Class_hAdv fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimBridge (fig8StepTD fig8StepTS)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns sessAnsPred_opCap_hPrimA)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkgCka (ckaCertAns prngCertAns)
open Computational.Proofs.WordRAM.Session.Fig8WFitBase (fig8QIn sessionClassesAbs_f8_allGameQueries)
open Computational.Proofs.WordRAM.Session.Fig8WFitProofs (v1SessionRedsHaltedClamped_fig8_dslFitAt)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (ckaTarget_fwdU ckaWireBij
  fsaeadHeaderWireBij fsaeadHeader_fwdU prngTarget_fwdU prngWireBij)
open Computational.Proofs.WordRAM.Session.FsCongrInst (sharedWF_fs_default)
open Computational.Proofs.WordRAM.Session.LiftCompile (wireBridgeT)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (SessionRAMLinkWAbs relaxClassesWF
  sessAgreeW_relaxClassesWF sessCongrW_relaxClassesWF sessPres_relaxClassesWF_clamped
  sessionClassesAbs sessionClassesAbs_adv sessionClassesAbs_refuse sharedWF_df sharedWF_f8
  sharedWF_fs slotQueryFit)
open Computational.Proofs.WordRAM.Session.MapsCongr (AdvEq AdvEqW Classes SessAgreeW SessCongrW
  WFits advEqW_true_iff)
open Computational.Proofs.WordRAM.Session.OuterDFCongrW (DslRedWFit)
open Computational.Proofs.WordRAM.Session.OuterDFDynRestCongrAgree
  (dynSessionRAMRedsTight_outerDF_rest_congr_and_agree)
open Computational.Proofs.WordRAM.Session.SessOpAnsCap (cka_chalAns_opCap prng_chalAns_opCap
  sessOpAnsCap)
open Computational.Proofs.WordRAM.Session.SessPresQueryFitProofs (sessPresNatAndQueryFit_clamped)
open Computational.Proofs.WordRAM.Session.SpkExtCode (NatCodecHolesRB nativeRC)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (nativeRC_reSampR_eq)

namespace Computational.Proofs.WordRAM.Session.DynSessionLinkClosed

/-! ## §1. Polymorphic `#42–#49` Dynamic `Fig8` Congruence & Agreement Core -/

section Fig8RestCore

private theorem ratchetCostBudgetN_ge_linear (q qep : ℕ) :
    10 * q + 20 ≤ ratchetCostBudgetN q qep := by
  unfold ratchetCostBudgetN
  have h1 : q + 1 ≤ (q + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have h2 : 1 ≤ maxForwardJumps + (Nat.log 2 qep + 1) := by omega
  have h3 : 4096 * (q + 1) * 1 ≤
      2 ^ 12 * (q + 1) ^ 2 * (maxForwardJumps + (Nat.log 2 qep + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4096 h1) h2
  omega

private theorem elimDynRed_echoEval {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G} (idA idB : IdentityKey)
    (R_ext : CostedReduction (dynExtOps O) I G Cd .unit .unit .bool .bool)
    (Z : OracleComp (unifSpec + G) Bool) :
    let R_dyn := elimDynRed L R_ext
    let R_stat := instDynRed L idA idB R_ext
    ({ σ := R_dyn.σ, init := R_dyn.init, handle := R_dyn.handle,
       finish := .ret (.var (.succ .zero)) } :
      CostedReduction O I G Cd (dynInTy .unit) .unit .bool .bool).eval (fun _ => Z) ((idA, idB), ()) =
    ({ σ := R_stat.σ, init := R_stat.init, handle := R_stat.handle,
       finish := .ret (.var (.succ .zero)) } :
      CostedReduction O I G Cd .unit .unit .bool .bool).eval (fun _ => Z) () := by
  intro R_dyn R_stat
  let R_ext' : CostedReduction (dynExtOps O) I G Cd .unit .unit .bool .bool :=
    { σ := R_ext.σ, init := R_ext.init, handle := R_ext.handle, finish := .ret (.var (.succ .zero)) }
  have hL : (CostedReduction.mk (O := O) (I := I) (G := G) (C := Cd) (rIn := dynInTy .unit)
        (aIn := .unit) (aOut := .bool) (out := .bool)
        R_dyn.σ R_dyn.init R_dyn.handle (.ret (.var (.succ .zero)))).eval (fun _ => Z) ((idA, idB), ()) =
      (elimDynRed L R_ext').eval (fun _ => Z) ((idA, idB), ()) := by
    dsimp only [R_dyn, R_ext', CostedReduction.eval, CostedReduction.impl]
    refine bind_congr fun _ => bind_congr fun _ => ?_
    simp only [elimDynComp, elimDynExpr, ren3, Comp.renameM, Expr.renameM, Comp.eval, Expr.eval,
      Expr.v0, Expr.v2, Env.get, pure_bind]; rfl
  rw [hL, elimDynRed_eval L idA idB R_ext' (fun _ => Z) ()]; rfl

variable {ℓ w n qep q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt]
  [SampleableType Pt] (hWin : RAMWordWindow w)
  (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
  (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
include hPtF

private theorem fig8_congr_and_agree_of_natCodecHolesRB {qOut : ℕ} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [OracleRangeCodec W]
    [∀ t, Inhabited (W t)] {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireBij W I)
    (hIU : ∀ u, I.fwdU u =
      (liftM ((unifSpec + W).query (.inl u)) : OracleComp (unifSpec + W) (unifSpec.Range u)))
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT 0 I))
    (Ans : AnsPred (sessBaseIface ℓ Pt W C K Dh encPt encT decT 0 I))
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    (R_dyn : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool)
    (R_stat : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool)
    {Reach_dyn : ℕ → R_dyn.σ.denote → Prop}
    (hNat :
      let hw0 := pos_of_ramWordWindow hWin
      let f := sessReSampFn ℓ Pt W C K Dh encPt encT decT 0 I w hw0
      let J_re := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT 0 I) f
      let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT 0 I w hw0 hI
      let E_sess := sessPureExtCode ℓ Pt C K Dh encPt encT decT 0 w
      let EC_re := reSampEC f (sessBaseExtCodeC w hw0 qc)
      let R_re := reSampR f (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT 0 I
        (fig8ToSessOps K decT R_dyn))
      let cc := dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q)
      @NatCodecHolesRB _ _ _ _ J_re _ _ _ _ _ _ _ BR.domCodec BR.pairCodec 35 w RAMMacros.none
        (aEnc ℓ Pt) Ans (fig8QinOf Pt ℓ w n) E_sess EC_re R_re cc (fig8FB ℓ n) (dynFig8HB ℓ n)
        fig8Dst (dynFig8XI ℓ q) (dynFig8XS ℓ n q) fig8XF (fig8Delta ℓ w n q)
        ((advWire ℓ Pt W (gameOf (Fig8G Pt ℓ))
          ((defaultIdKey, defaultIdKey), ()) ()).withBridge (wireBridgeT J_re))
        Reach_dyn ((idA, idB), ()) q)
    (hPrimA : ∀ g' x' y o,
      Computational.Proofs.WordRAM.Session.SessOpAnsCap.sessOpOfBaseTag
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := 0)
        (I := I) g' = some o →
      Computational.Proofs.WordRAM.Session.Fig8ExtCode.sessWireAnsA
        (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := 0)
        hI (sessOpAnsCap ℓ o) g' x' y → Ans g' x' y)
    (hChDflt : ∀ g₀ x', Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' default))
    (hChWFit : ∀ g₀ x' (y : W.Range (hI.toQ g₀ x')),
      WFit (hI.toQ g₀ x') y → Ans (.inr (.inr g₀)) x' (hI.ansBack g₀ x' y))
    (hEval : ∀ Z, R_dyn.eval (fun _ => Z) ((idA, idB), ()) = R_stat.eval (fun _ => Z) ())
    (hEcho : ∀ Z,
      ({ σ := R_dyn.σ, init := R_dyn.init, handle := R_dyn.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0) (withAtomicSmp I)
          (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) (dynInTy .unit) .unit .bool .bool).eval (fun _ => Z)
            ((idA, idB), ()) =
      ({ σ := R_stat.σ, init := R_stat.init, handle := R_stat.handle,
         finish := .ret (.var (.succ .zero)) } :
        CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT 0) (withAtomicSmp I)
          (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool).eval (fun _ => Z) ())
    (hWOp :
      (liftRed (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT 0) (ptStbl ℓ Pt W I)
        (fig8ToSessOps K decT R_dyn)).totalQueries
          (wOpSamp (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
            (sessTblL ℓ Pt W C K Dh encPt encT decT 0) (ptStbl ℓ Pt W I))
          (fun _ => 0) q ≤ ratchetCostBudgetN q (qep + 1))
    (hQOut : ∀ Z : Fig8Adv Pt ℓ, (qbClasses Pt ℓ 0 q).f8 Z →
        IsQueryBoundP ((fig8ToSessOps K decT R_stat).eval (fun _ => Z) ())
          (fun qy => qy.isRight = true) qOut)
    (hFit : DslRedWFit WFit (sharedWF_f8 Pt ℓ w n q) (fig8QIn Pt ℓ w n) q R_stat) :
    let hw0 := pos_of_ramWordWindow hWin
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let p := mkDynFig8RedParams C K Dh encPt encT decT 0 I w hw0 n q qc R_dyn (dynFig8XS ℓ n q)
    let T := compileFig8Adv w p R_dyn
    let Kc := sessionClassesAbs Pt ℓ w n q
    (∀ {X X'}, Kc.f8 X' → AdvEqW (sharedWF_f8 Pt ℓ w n q) X X' →
      AdvEqW WFit
        (runAdv P_args W (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
          w q qOut (ratchetCostBudgetN q (qep + 1)) T (fun _ => X) ((idA, idB), ()))
        (runAdv P_args W (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
          w q qOut (ratchetCostBudgetN q (qep + 1)) T (fun _ => X') ((idA, idB), ()))) ∧
    (∀ X, Kc.f8 X →
      AdvEqW WFit
        (runAdv P_args W (gameOf (Fig8G Pt ℓ)) ((defaultIdKey, defaultIdKey), ()) ()
          w q qOut (ratchetCostBudgetN q (qep + 1)) T (fun _ => X) ((idA, idB), ()))
        (R_stat.eval (fun _ => X) ())) := by
  intro hw0 P_args p T Kc
  let BR := sessReSampWireBij ℓ Pt W C K Dh encPt encT decT 0 I w hw0 hI
  let _ := BR.domCodec; let _ := BR.pairCodec
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  have hRB := hNat.toRB (by decide) (by have := hWin.2; omega)
  have hprc : p.rc = nativeRC (sessPureExtCode ℓ Pt C K Dh encPt encT decT 0 w)
      (reSampEC (sessReSampFn ℓ Pt W C K Dh encPt encT decT 0 I w hw0) (sessBaseExtCodeC w hw0 qc))
      (reSampR (sessReSampFn ℓ Pt W C K Dh encPt encT decT 0 I w hw0)
        (liftSessBaseRed ℓ Pt W C K Dh encPt encT decT 0 I (fig8ToSessOps K decT R_dyn)))
      (dynFig8SmCodecCode (ℓ := ℓ) (Pt := Pt) w hw0 (fig8StepTD ℓ w n) (fig8StepTS ℓ w n q))
      (dynFig8FB ℓ n) (dynFig8HB ℓ n) dynFig8Dst (dynFig8XI ℓ q) (dynFig8XS ℓ n q) dynFig8XF :=
    (nativeRC_reSampR_eq _ _ _ _ _ _ _ _ _ _ _).symm
  have hSim := dynSessAdvSimHolesAt_of_redHolesRB_opCap hI (gameOf (Fig8G Pt ℓ))
    ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) hWin.1 hWin.2 Kc.f8 p rfl
    (fig8ToSessOps K decT R_dyn) Ans (fig8QinOf Pt ℓ w n)
    (fun k snap s => InvN w (aEnc ℓ Pt) (dynFig8HB ℓ n) (fig8Delta ℓ w n q) q R_dyn.σ k snap s)
    Reach_dyn (by dsimp only [p, mkDynFig8RedParams, mkSessRedParams] at hprc ⊢; rw [hprc]; exact hRB)
    hPrimA hPtLe hChDflt hChWFit fig8Class_hAdv
  have hQOut' : ∀ Z : Fig8Adv Pt ℓ, IsQueryBoundP Z (fun qy => qy.isRight = true) q →
      IsQueryBoundP (R_stat.eval (fun _ => Z) ()) (fun qy => qy.isRight = true) qOut := fun Z hZ => by
    have h0 := hQOut Z (hZ.of_imp fun qy hqy => by rcases qy with _ | _ <;> simp at hqy ⊢)
    rwa [fig8ToSessOps_eval] at h0
  exact ⟨fun {X X'} hX' hXX' =>
      compileDynFig8Adv_congrW_at (rIn := dynInTy .unit) hI hIU (gameOf (Fig8G Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q qOut (ratchetCostBudgetN q (qep + 1))
        Kc.f8 p R_dyn R_stat hEval hEcho hWOp hSim hQOut' (fig8QIn Pt ℓ w n)
        (sessionClassesAbs_f8_allGameQueries (Pt := Pt) (ℓ := ℓ) (w := w) (n := n) (q := q))
        hFit hX' hXX',
    fun X hX =>
      compileDynFig8Adv_runAdv_wOpSamp (rIn := dynInTy .unit) hI hIU (gameOf (Fig8G Pt ℓ))
        ((defaultIdKey, defaultIdKey), ()) ((idA, idB), ()) w q qOut (ratchetCostBudgetN q (qep + 1))
        Kc.f8 p R_dyn R_stat hEval hWOp hSim X hX (hQOut' X (fig8Class_hAdv X hX).1)⟩

private theorem fig8_rest_congr_and_agree_core (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) (hLaw : LawfulBitCodec Pt) :
    let hw0 := pos_of_ramWordWindow hWin
    let wf := dynCanonicalWFits Pt ℓ w n C qep q
    let Kc := sessionClassesAbs Pt ℓ w n q
    let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
    let M := dynSessionMapsAt P_args w q qep idA idB
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q)
    let M_cl := dslMaps q
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' → AdvEq (M.fig8.redCKAAuth tL X) (M.fig8.redCKAAuth tL X')) ∧
      (∀ X, Kc.f8 X → AdvEq (M.fig8.redCKAAuth tL X) (M_cl.fig8.redCKAAuth tL X))) ∧
    (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2),
        (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
          AdvEq (M.fig8.redPRNGAuth tL t X) (M.fig8.redPRNGAuth tL t X')) ∧
        (∀ X, Kc.f8 X → AdvEq (M.fig8.redPRNGAuth tL t X) (M_cl.fig8.redPRNGAuth tL t X))) ∧
    (∀ tL ∈ admissibleLastLeakGuesses (2 + 1) ((qep + 1) + 1),
      ∀ t ∈ Finset.Ico (healEpoch tL) ((qep + 1) + 2), ∀ j < q + 1, ∀ stage la,
        (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
          AdvEqW wf.fs (M.fig8.redFSAuth stage la j tL t X) (M.fig8.redFSAuth stage la j tL t X')) ∧
        (∀ X, Kc.f8 X → AdvEqW wf.fs (M.fig8.redFSAuth stage la j tL t X)
          (M_cl.fig8.redFSAuth stage la j tL t X))) ∧
    (∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEq (M.fig8.redCKAPriv tL i X) (M.fig8.redCKAPriv tL i X')) ∧
      (∀ X, Kc.f8 X → AdvEq (M.fig8.redCKAPriv tL i X) (M_cl.fig8.redCKAPriv tL i X))) ∧
    (∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEq (M.fig8.redCKAPrivU tL i X) (M.fig8.redCKAPrivU tL i X')) ∧
      (∀ X, Kc.f8 X → AdvEq (M.fig8.redCKAPrivU tL i X) (M_cl.fig8.redCKAPrivU tL i X))) ∧
    (∀ i < (qep + 1) + 1, ∀ tL ∈ admissibleLastLeakGuesses (2 + 1) i,
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEq (M.fig8.redPRNGPriv tL i X) (M.fig8.redPRNGPriv tL i X')) ∧
      (∀ X, Kc.f8 X → AdvEq (M.fig8.redPRNGPriv tL i X) (M_cl.fig8.redPRNGPriv tL i X))) ∧
    (∀ i < (qep + 1) + 1,
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEqW wf.fs (M.fig8.redFSPriv i X) (M.fig8.redFSPriv i X')) ∧
      (∀ X, Kc.f8 X → AdvEqW wf.fs (M.fig8.redFSPriv i X) (M_cl.fig8.redFSPriv i X))) ∧
    (∀ i < (qep + 1) + 1,
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' →
        AdvEqW wf.fs (M.fig8.redFSPrivCoin i X) (M.fig8.redFSPrivCoin i X')) ∧
      (∀ X, Kc.f8 X → AdvEqW wf.fs (M.fig8.redFSPrivCoin i X) (M_cl.fig8.redFSPrivCoin i X))) := by
  intro hw0 wf Kc P_args M M_cl
  obtain ⟨hPt512, hPt⟩ := ptBitsOf_spec hPtF
  have hPtLe : ∀ pt : Pt, (BitCodec.encode pt).length ≤ 512 := fun pt => (hPt pt).le.trans hPt512
  rcases (v1SessionRedsHaltedClamped_bounded (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q).2.1
    with ⟨_, _, hB3, hB4, _, hB6, hB7, hB8, hB9, hB10, _, _, _, _, _, _, _, _⟩
  have hQOut := fig8QOutBounds_clamped (Pt := Pt) ℓ 0 C K idA idB Dh encPt encT decT 0 qep q
  have hFit := v1SessionRedsHaltedClamped_fig8_dslFitAt hPtF hWin hℓ hq32 hW C K idA idB Dh encPt encT decT 0
  have hcLin := ratchetCostBudgetN_ge_linear q (qep + 1)
  have toAdvEq : ∀ {ιW : Type} {W : OracleSpec ιW} {f g : Fig8Adv Pt ℓ → OracleComp (unifSpec + W) Bool},
      ((∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' → AdvEqW (fun _ _ => True) (f X) (f X')) ∧
       (∀ X, Kc.f8 X → AdvEqW (fun _ _ => True) (f X) (g X))) →
      (∀ {X X'}, Kc.f8 X' → AdvEqW wf.f8 X X' → AdvEq (f X) (f X')) ∧
      (∀ X, Kc.f8 X → AdvEq (f X) (g X)) := fun h =>
    ⟨fun hX' hXX' => advEqW_true_iff.mp (h.1 hX' hXX'), fun X hX => advEqW_true_iff.mp (h.2 X hX)⟩
  let qcCka := ckaQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT 0 w hw0
  let qcPrng := prngQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT 0 w hw0
  let qcFs := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT 0 w hw0 n q
  have mkCka := fun R_dyn R_stat Reach hNat hEv hEc hWOp hQ hF => toAdvEq <|
    fig8_congr_and_agree_of_natCodecHolesRB (n := n) (qep := qep) (q := q) (qOut := min (2 * q) (q + 2))
      hWin hPtF C K idA idB Dh encPt encT decT (ckaWireBij ℓ Pt) (ckaTarget_fwdU ℓ Pt) qcCka
      (ckaCertAns C K Dh encPt encT decT 0) (fun _ _ => True) R_dyn R_stat (Reach_dyn := Reach) hNat
      (sessAnsPred_opCap_hPrimA (ckaWireBij ℓ Pt) _)
      (fun g₀ x' => cka_chalAns_opCap hPtLe (sessOpAnsCap ℓ) g₀ x' default)
      (fun g₀ x' y _ => cka_chalAns_opCap hPtLe (sessOpAnsCap ℓ) g₀ x' y) hEv hEc hWOp hQ hF
  have mkPrng := fun qOut R_dyn R_stat Reach hNat hEv hEc hWOp hQ hF => toAdvEq <|
    fig8_congr_and_agree_of_natCodecHolesRB (n := n) (qep := qep) (q := q) (qOut := qOut)
      hWin hPtF C K idA idB Dh encPt encT decT (prngWireBij ℓ Pt) (prngTarget_fwdU ℓ Pt) qcPrng
      (prngCertAns C K Dh encPt encT decT 0) (fun _ _ => True) R_dyn R_stat (Reach_dyn := Reach) hNat
      (sessAnsPred_opCap_hPrimA (prngWireBij ℓ Pt) _)
      (fun g₀ x' => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x' default)
      (fun g₀ x' y _ => prng_chalAns_opCap (sessOpAnsCap ℓ) g₀ x' y) hEv hEc hWOp hQ hF
  have mkFs := fun R_dyn R_stat Reach hNat hEv hEc hWOp hQ hF =>
    fig8_congr_and_agree_of_natCodecHolesRB (n := n) (qep := qep) (q := q) (qOut := min (2 * q) (q + 2))
      hWin hPtF C K idA idB Dh encPt encT decT (fsaeadHeaderWireBij ℓ Pt) (fsaeadHeader_fwdU ℓ Pt)
      qcFs (fsCertAns C K Dh encPt encT decT 0 w n q) (sharedWF_fs Pt ℓ w n q) R_dyn R_stat
      (Reach_dyn := Reach) hNat (sessAnsPred_opCap_hPrimA (fsaeadHeaderWireBij ℓ Pt) _)
      (fun g₀ x' => sharedWF_fs_imp_fsChalAnsA_at (capPrim := 0) g₀ le_rfl x' default
        (sharedWF_fs_default ℓ w n q _))
      (fun g₀ x' y hy => sharedWF_fs_imp_fsChalAnsA_at (capPrim := 0) g₀ le_rfl x' y hy)
      hEv hEc hWOp hQ hF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro tL htL
    obtain ⟨_, hNat, _, _, _, _, _⟩ := dynRedCKAAuth_natCodecHolesRB (n := n) hWin hℓ hW hLaw hPtF
      C K idA idB Dh encPt encT decT 0 tL htL
    have hP := dynSinglePair_redCKAAuth (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0 qep q tL
    exact mkCka _ _ _ hNat
      (fun Z => dynFig8RedCKAAuth_eval ℓ C K idA idB Dh encPt encT decT 0 qep q tL (fun _ => Z))
      hP.echoEval (hP.wOpSamp_le K decT (hB3 tL htL).1 hcLin) (hQOut.redCKAAuth tL htL)
      (hFit.redCKAAuth tL)
  · intro tL htL t ht
    obtain ⟨_, hNat, _, _, _, _, _⟩ := dynRedPRNGAuth_natCodecHolesRB (n := n) hWin hℓ hW hLaw hPtF
      C K idA idB Dh encPt encT decT 0 tL htL t ht
    have hP := dynSinglePair_redPRNGAuth (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0 qep q tL t
    exact mkPrng (min (2 + 2 * q) (q + 3)) _ _ _ hNat
      (fun Z => dynFig8RedPRNGAuth_eval ℓ C K idA idB Dh encPt encT decT 0 qep q tL t (fun _ => Z))
      hP.echoEval (hP.wOpSamp_le K decT (hB4 tL htL t ht).1 hcLin) (hQOut.redPRNGAuth tL htL t ht)
      (hFit.redPRNGAuth tL t)
  · intro tL htL t ht j hj stage la
    obtain ⟨_, hNat, _, _, _, _, _⟩ := dynRedFSAuth_natCodecHolesRB (n := n) hWin hℓ hq32 hW hLaw hPtF
      C K idA idB Dh encPt encT decT 0 tL htL t ht j hj stage la
    let f := sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0 (fsaeadHeaderIface ℓ Pt) w hw0
    let R_dyn := dynFig8RedFSAuth (Pt := Pt) ℓ C Dh encPt encT 0 qep q stage la j tL t
    let wFs := wOpSamp (withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (TEmbed.mid (sessPrimSpec ℓ Pt) (FsG Pt ℓ))
      (sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT 0)
      (ptStbl ℓ Pt (FsG Pt ℓ) (fsaeadHeaderIface ℓ Pt))
    have hWOp := ((liftSessBaseRed_totalQueries wFs (fig8ToSessOps K decT R_dyn) q).symm.trans
      (totalQueries_reSampR f _ wFs (fun _ => 0) q).symm).trans_le
      (dynFig8RedFSAuth_queryPkg (Pt := Pt) (ℓ := ℓ) hw0 C K Dh encPt encT decT 0 qep q
        stage la j hj tL htL t ht).1
    exact mkFs R_dyn _ _ hNat
      (fun Z => dynFig8RedFSAuth_eval ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j tL t (fun _ => Z))
      (fun Z => by
        rw [← dynFig8RedFSAuthExt_inst (Pt := Pt) ℓ C Dh encPt encT 0 K idA idB decT qep q stage la j tL t]
        exact elimDynRed_echoEval (pureOpLiftFig8 ℓ Pt C Dh encPt encT 0) idA idB
          (dynFig8RedFSAuthExt (Pt := Pt) ℓ C Dh encPt encT 0 qep q stage la j tL t) Z)
      hWOp (hQOut.redFSAuth tL htL t ht j hj stage la) (hFit.redFSAuth stage la j tL t)
  · intro i hi tL htL
    obtain ⟨_, hNat, _, _, _, _, _⟩ := dynRedCKAPriv_natCodecHolesRB (n := n) hWin hℓ hW hLaw hPtF
      C K idA idB Dh encPt encT decT 0 i hi tL htL
    have hP := dynSinglePair_redCKAPriv (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0 qep q tL i
    exact mkCka _ _ _ hNat
      (fun Z => dynFig8RedCKAPriv_eval ℓ C K idA idB Dh encPt encT decT 0 qep q tL i (fun _ => Z))
      hP.echoEval (hP.wOpSamp_le K decT (hB6 i hi tL htL).1 hcLin) (hQOut.redCKAPriv i hi tL htL)
      (hFit.redCKAPriv tL i)
  · intro i hi tL htL
    obtain ⟨_, hNat, _, _, _, _, _⟩ := dynRedCKAPrivU_natCodecHolesRB (n := n) hWin hℓ hW hLaw hPtF
      C K idA idB Dh encPt encT decT 0 i hi tL htL
    have hP := dynSinglePair_redCKAPrivU (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0 qep q tL i
    exact mkCka _ _ _ hNat
      (fun Z => dynFig8RedCKAPrivU_eval ℓ C K idA idB Dh encPt encT decT 0 qep q tL i (fun _ => Z))
      hP.echoEval (hP.wOpSamp_le K decT (hB7 i hi tL htL).1 hcLin) (hQOut.redCKAPrivU i hi tL htL)
      (hFit.redCKAPrivU tL i)
  · intro i hi tL htL
    obtain ⟨_, hNat, _, _, _, _, _⟩ := dynRedPRNGPriv_natCodecHolesRB (n := n) hWin hℓ hW hLaw hPtF
      C K idA idB Dh encPt encT decT 0 i hi tL htL
    have hP := dynSinglePair_redPRNGPriv (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0 qep q tL i
    exact mkPrng (min (2 + 2 * q) (min (q + 3) (2 * (qep + 1) + 2))) _ _ _ hNat
      (fun Z => dynFig8RedPRNGPriv_eval ℓ C K idA idB Dh encPt encT decT 0 qep q tL i (fun _ => Z))
      hP.echoEval (hP.wOpSamp_le K decT (hB8 i hi tL htL).1 hcLin) (hQOut.redPRNGPriv i hi tL htL)
      (hFit.redPRNGPriv tL i)
  · intro i hi
    obtain ⟨_, hNat, _, _, _, _, _⟩ := dynRedFSPriv_natCodecHolesRB (n := n) hWin hℓ hq32 hW hLaw hPtF
      C K idA idB Dh encPt encT decT 0 i hi
    have hP := dynSinglePair_redFSPriv (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0 qep q i
    exact mkFs _ _ _ hNat
      (fun Z => dynFig8RedFSPriv_eval ℓ C K idA idB Dh encPt encT decT 0 qep q i (fun _ => Z))
      hP.echoEval (hP.wOpSamp_le K decT (hB9 i hi).1 hcLin) (hQOut.redFSPriv i hi) (hFit.redFSPriv i)
  · intro i hi
    obtain ⟨_, hNat, _, _, _, _, _⟩ := dynRedFSPrivCoin_natCodecHolesRB (n := n) hWin hℓ hq32 hW hLaw hPtF
      C K idA idB Dh encPt encT decT 0 i hi
    have hP := dynSinglePair_redFSPrivCoin (Pt := Pt) (ℓ := ℓ) C K idA idB Dh encPt encT decT 0 qep q i
    exact mkFs _ _ _ hNat
      (fun Z => dynFig8RedFSPrivCoin_eval ℓ C K idA idB Dh encPt encT decT 0 qep q i (fun _ => Z))
      hP.echoEval (hP.wOpSamp_le K decT (hB10 i hi).1 hcLin) (hQOut.redFSPrivCoin i hi)
      (hFit.redFSPrivCoin i)

end Fig8RestCore

/-! ## §2. Direct Tight-Family `SessionRAMLinkWAbs`, `#61`, & `#67` Closers -/

section TightLinkCore

variable {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ℓ w n : ℕ} (hWin : RAMWordWindow w) (hLaw : LawfulBitCodec Pt)
  (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) (hnMin : sessionWireMin ≤ n)
include hLaw hPtFixed hnMin

private theorem tight_sessCongrAndAgreeW
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep q : ℕ)
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let M := ((dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n)
      C K idA idB Dh encPt encT decT 0 qep q).toMaps
      (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w q qep
    let M_cl := dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q)
    SessCongrW (dynCanonicalWFits Pt ℓ w n C qep q) (sessionClassesAbs Pt ℓ w n q) qep q M ∧
    (Function.Injective encT →
      SessAgreeW (dynCanonicalWFits Pt ℓ w n C qep q) (sessionClassesAbs Pt ℓ w n q) qep q M M_cl) := by
  intro M M_cl; let hw0 := pos_of_ramWordWindow hWin
  have hMEq : M = dynSessionMapsAt (⟨C, K, Dh, encPt, encT, decT, 0⟩ : SessPrimArgs ℓ Pt) w q qep idA idB
      (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q) :=
    dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt (ℓ := ℓ) (Pt := Pt) hWin.1 n C K idA idB
      Dh encPt encT decT 0 qep q
  have hProj :
      let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let M_t := dynSessionMapsAt P_args w q qep idA idB
        (dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q)
      let M_s := dynSessionMapsAt P_args w q qep idA idB
        (dynSessionRAMReds ℓ Pt C K Dh encPt encT decT 0 w hw0 n qep q)
      M_t.fig8 = M_s.fig8 ∧ M_t.challSimDF = M_s.challSimDF ∧ M_t.spk.spkLeakRedU = M_s.spk.spkLeakRedU := by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only [dynSessionMapsAt, dynSpkMapsAt, dynSessionRAMRedsTight,
      dynSessionRAMReds, dynSpkCompiledRedsTight, dynSpkCompiledReds]
  obtain ⟨hF8Eq, hCDFEq, hLeakUEq⟩ := hProj
  have hFs := dynFs_congr_and_agree hWin hLaw hPtFixed hnMin (sharedWF_f8 Pt ℓ w n q)
    (sharedWF_df Pt ℓ w n q) C K idA idB Dh encPt encT decT 0 qep q hℓ hq32 hW
  have hChall := dynSessionMapsAt_challSim_agree_and_congr hWin hℓ hq32 hW hLaw hPtFixed
    C K idA idB Dh encPt encT decT
  have hPriv := fun i hi => dynSessionMapsAt_privRedB_agree_and_congr hWin hℓ hq32 hW hLaw hPtFixed
    C K idA idB Dh encPt encT decT i hi
  have hChallDF := dynSessionMapsAt_challSimDF_agree_and_congr hWin hℓ hq32 hW hLaw hPtFixed
    C K idA idB Dh encPt encT decT
  obtain ⟨fCkaA, fPrngA, fFsA, fCkaP, fCkaPU, fPrngP, fFsP, fFsPC⟩ :=
    fig8_rest_congr_and_agree_core hWin hPtFixed C K idA idB Dh encPt encT decT hℓ hq32 hW hLaw
  obtain ⟨aSimF8, aSimDF, dCka2, dPrng2, dFs2, dCka3, dPrng3, dFs3, dCkaU, dPrngU, dFsU⟩ :=
    dynSessionRAMRedsTight_outerDF_rest_congr_and_agree hWin hℓ hq32 hW hLaw hPtFixed hnMin
      C K idA idB Dh encPt encT decT
  rw [hMEq]; refine ⟨?_, fun hInj => ?_⟩
  · exact
      { fs := hFs.1
        fig8 :=
          { challSim := fun {_ _} hX' hXX' => by rw [hF8Eq]; exact hChall.2 hX' hXX'
            privRedB := fun i hi {_ _} hX' hXX' => by rw [hF8Eq]; exact (hPriv i hi).2 hX' hXX'
            redCKAAuth := fun tL htL => (fCkaA tL htL).1
            redPRNGAuth := fun tL htL t ht => (fPrngA tL htL t ht).1
            redFSAuth := fun tL htL t ht j hj stage la => (fFsA tL htL t ht j hj stage la).1
            redCKAPriv := fun i hi tL htL => (fCkaP i hi tL htL).1
            redCKAPrivU := fun i hi tL htL => (fCkaPU i hi tL htL).1
            redPRNGPriv := fun i hi tL htL => (fPrngP i hi tL htL).1
            redFSPriv := fun i hi => (fFsP i hi).1
            redFSPrivCoin := fun i hi => (fFsPC i hi).1 }
        spkLeakRedU := fun hFF' => dynSessionMapsAt_spkLeakRedU_congr _ _ _ _ _ _ _ hFF'
        challSimDF := fun {_ _} hX' hXX' => by rw [hCDFEq]; exact hChallDF.2 hX' hXX'
        B_cka2 := fun t ht => (dCka2 t ht).1, B_prng2 := fun t ht => (dPrng2 t ht).1
        B_fs2 := fun t ht j hj stage la => (dFs2 t ht j hj stage la).1
        B_cka3 := fun t ht => (dCka3 t ht).1, B_prng3 := fun t ht => (dPrng3 t ht).1
        B_fs3 := fun t ht j hj stage la => (dFs3 t ht j hj stage la).1
        B_cka_u := fun tL htL par => (dCkaU tL htL par).1
        B_prng_u := fun tL htL par t ht => (dPrngU tL htL par t ht).1
        B_fs_u := fun tL htL par t ht j hj stage la => (dFsU tL htL par t ht j hj stage la).1 }
  · obtain ⟨hEqLeak, _, hEqPrg, hEqPrf⟩ :=
      spkDslMaps_v1SpkHaltedTier1_eq_clamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT 0 qep q hInj hℓ
    obtain ⟨aEp0, aUnif⟩ := dynOuterCoin_agree_tight hWin hLaw hPtFixed C K idA idB Dh encPt encT
      decT qep q hℓ hq32 hW
    have aLeak := dynSpkLeakRed_agree_tight hWin hLaw hPtFixed hnMin C K idA idB Dh encPt encT
      decT qep q hℓ hq32 hW
    have aPrg := dynHop2PrgRedKTier1_agree_tight hWin hLaw hPtFixed C K idA idB Dh encPt encT decT qep q hℓ hW
    have aPrf := dynHop2PrfRedKTier1_agree_tight hWin hLaw hPtFixed C K idA idB Dh encPt encT decT qep q hℓ hW
    exact
      { fs := hFs.2
        fig8 :=
          { challSim := fun X hX => by rw [hF8Eq]; exact hChall.1 X hX
            privRedB := fun i hi X hX => by rw [hF8Eq]; exact (hPriv i hi).1 X hX
            redCKAAuth := fun tL htL => (fCkaA tL htL).2
            redPRNGAuth := fun tL htL t ht => (fPrngA tL htL t ht).2
            redFSAuth := fun tL htL t ht j hj stage la => (fFsA tL htL t ht j hj stage la).2
            redCKAPriv := fun i hi tL htL => (fCkaP i hi tL htL).2
            redCKAPrivU := fun i hi tL htL => (fCkaPU i hi tL htL).2
            redPRNGPriv := fun i hi tL htL => (fPrngP i hi tL htL).2
            redFSPriv := fun i hi => (fFsP i hi).2
            redFSPrivCoin := fun i hi => (fFsPC i hi).2 }
        spkLeakRed := fun s X hX => by
          have h2 := hEqLeak s X hX.1.1.1; dsimp only [M_cl, dslMaps, spkDslMaps] at h2 ⊢
          rw [← h2]; exact aLeak s X hX
        spkLeakRedU := fun F hF => by
          rw [hLeakUEq]
          exact (dynSessionMapsAt_spkLeakRedU_agree hLaw hPtFixed hWin hℓ hW C K idA idB Dh encPt encT decT) F hF
        hop2PrgRedK := fun j hj s X hX => by
          have h2 := hEqPrg j hj s X hX.1.1.1; dsimp only [M_cl, dslMaps, spkDslMaps] at h2 ⊢
          rw [← h2]; exact aPrg j hj s X hX
        hop2PrfRedK := fun j hj s X hX => by
          have h2 := hEqPrf j hj s X hX.1.1.1; dsimp only [M_cl, dslMaps, spkDslMaps] at h2 ⊢
          rw [← h2]; exact aPrf j hj s X hX
        simFig8 := aSimF8, simDeliverForge := aSimDF, epoch0Red := aEp0, uniformStartRed := aUnif
        challSimDF := fun X hX => by rw [hCDFEq]; exact hChallDF.1 X hX
        B_cka2 := fun t ht => (dCka2 t ht).2, B_prng2 := fun t ht => (dPrng2 t ht).2
        B_fs2 := fun t ht j hj stage la => (dFs2 t ht j hj stage la).2
        B_cka3 := fun t ht => (dCka3 t ht).2, B_prng3 := fun t ht => (dPrng3 t ht).2
        B_fs3 := fun t ht j hj stage la => (dFs3 t ht j hj stage la).2
        B_cka_u := fun tL htL par => (dCkaU tL htL par).2
        B_prng_u := fun tL htL par t ht => (dPrngU tL htL par t ht).2
        B_fs_u := fun tL htL par t ht j hj stage la => (dFsU tL htL par t ht j hj stage la).2 }

private theorem sessionRAMLinkWAbs_tight_core :
    let WF := dynCanonicalWFits Pt ℓ w n
    SessionRAMLinkWAbs ℓ w n WF (dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n)
      (fun C qep q => relaxClassesWF (WF C qep q) (sessionClassesAbs Pt ℓ w n q)) where
  wire := fun _ _ _ _ _ _ _ hy => hy
  congr := fun C K idA idB Dh encPt encT decT qep q hℓ hq32 hW =>
    sessCongrW_relaxClassesWF
      (tight_sessCongrAndAgreeW hWin hLaw hPtFixed hnMin C K idA idB Dh encPt encT decT qep q hℓ hq32 hW).1
  agree := fun C K idA idB Dh encPt encT decT qep q hInj hℓ hq32 hW =>
    let hCA := tight_sessCongrAndAgreeW hWin hLaw hPtFixed hnMin C K idA idB Dh encPt encT decT qep q hℓ hq32 hW
    sessAgreeW_relaxClassesWF hCA.1
      (dynSession_congr_dsl hWin hLaw hPtFixed hnMin C K idA idB Dh encPt encT decT qep q hℓ hq32 hW)
      (hCA.2 hInj)
  pres := fun C K idA idB Dh encPt encT decT qep q hℓ hq32 hW =>
    let hPres := sessPresNatAndQueryFit_clamped hPtFixed ℓ w n hWin hnMin C K idA idB Dh encPt encT decT qep q hℓ hq32 hW
    sessPres_relaxClassesWF_clamped (fun _ _ hy => hy) (fun _ _ hy => hy)
      (dynSession_congr_dsl hWin hLaw hPtFixed hnMin C K idA idB Dh encPt encT decT qep q hℓ hq32 hW)
      hPres.1 hPres.2.1 hPres.2.2
  refuse := fun _ _ q X hX => sessionClassesAbs_refuse ℓ w n q X hX
  adv := fun _ _ q X hq hfit => sessionClassesAbs_adv ℓ w n q X hq hfit

end TightLinkCore

/-- Exposed single-session chain-in-leaf-classes predicate on `dynSessionRAMRedsTight`. -/
@[expose] def DynSessionChainInLeafClassesTight {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] (D_sess ℓ : ℕ) : Prop :=
  LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
  ∀ (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idA idB : IdentityKey)
    (s : BitVec 256) (δ_dh : ℝ≥0∞), SessionGroupAndKemOK ℓ C K Dh encPt encT decT δ_dh →
  ∀ (qep q : ℕ), 2 * (q + 1) + 25002 < 2 ^ 32 →
  ∀ (w n T_A D_A : ℕ),
    let nIO := sessionIOBound ℓ qep n
    ∀ (hWin : RAMWordWindow w), sessionWireMin ≤ n →
    RAMWidthOK w (16 * sessionTimeH ℓ qep q T_A n) nIO → Fits w D_A →
    ∀ (A : SessAdvA ℓ), MakesAtMostQueries A q →
      GameAdvRAMWithinAt (SessGA ℓ) (4 * 2 ^ (w - 4)) w n (sessGameAnsBudget ℓ qep) T_A q D_A A →
      let T_H := sessionTimeH ℓ qep q T_A n
      let D_H := sessionDescH D_sess D_A
      let sP : SessPrimBundle ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
      let R_dyn := dynSessionRAMRedsTight ℓ Pt C K Dh encPt encT decT 0 w
        (pos_of_ramWordWindow hWin) n qep q
      SessMapsPurePreds idA idB qep q s
        (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q (sessionPrimCap ℓ qep q))
        (dynSessionMapsAt P_args w q qep idA idB R_dyn) A

/-- **Unconditional `(WF, Kc)` Existential with Multi-Slot Wire Fitness & Query-Fit Props**
on `dynSessionRAMFamilyTight` at any `(w, n)` with `sessionWireMin ≤ n`. -/
theorem exists_tightSessionRAMLinkWAbs_slotProps {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ w n : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hLaw : LawfulBitCodec Pt)
    (hPtFixed : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k)
    (hWin : RAMWordWindow w) (hnMin : sessionWireMin ≤ n) :
    ∃ (WF : Crypto → ℕ → ℕ → WFits Pt ℓ) (Kc : Crypto → ℕ → ℕ → Classes Pt ℓ),
      SessionRAMLinkWAbs ℓ w n WF
        (dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n) Kc ∧
      (∀ C qep q, slotMultiWireAnsFit ℓ (WF C qep q).slot) ∧
      (∀ C qep q X, (Kc C qep q).slot X →
        ∃ X₀, AdvEqW (WF C qep q).slot X X₀ ∧ AllGameQueries (slotQueryFit ℓ n) X₀) :=
  ⟨dynCanonicalWFits Pt ℓ w n,
   fun C qep q => relaxClassesWF (dynCanonicalWFits Pt ℓ w n C qep q) (sessionClassesAbs Pt ℓ w n q),
   sessionRAMLinkWAbs_tight_core hWin hLaw hPtFixed hnMin,
   fun _ _ _ => fsWF_slot_slotMultiWireAnsFit hWin.1 hℓ,
   fun _ _ _ X hX => relaxClassesWF_sessionClassesAbs_slot _ X hX⟩

/-- **Unconditional `#61 SESS-CHAIN-1` (`SessionSecureAbstract ℓ`) Closer** reducing `#61` strictly
to `DynSessionChainInLeafClassesTight (2 ^ 60) ℓ`. -/
theorem sessionSecureAbstract_of_tightDynChain {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hDyn : ℓ < 10 ^ 6 → DynSessionChainInLeafClassesTight (Pt := Pt) (2 ^ 60) ℓ) :
    SessionSecureAbstractAt (Pt := Pt) (2 ^ 60) ℓ := by
  intro hLaw hPtFixed C K Dh encPt encT decT idA idB s δ_dh δ_spqr hOK hSpqr qep q hq32 w n T_A D_A
    _nIO hWin hnMin hW hFitsDA A hAq hHC hARAM
  have hℓ : ℓ < 10 ^ 6 := hOK.plain_bound
  have hPtLe : ∀ p : Pt, (BitCodec.encode p).length ≤ 512 :=
    let ⟨_, hk512, hk⟩ := hPtFixed; fun p => (hk p).le.trans hk512
  have hL := sessionRAMLinkWAbs_tight_core (Pt := Pt) (ℓ := ℓ) (n := n) hWin hLaw hPtFixed hnMin
  have hWRAM := ramWidthOK_sessionRAMTimeMax_of_timeH hW
  let P_args : SessPrimArgs ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
  let R₀ := (dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n)
    C K idA idB Dh encPt encT decT 0 qep q
  have hInjEncT : Function.Injective encT := fun a b hab =>
    Option.some.inj ((hOK.dec_enc a).symm.trans (hab ▸ hOK.dec_enc b))
  have hBias := session_bias_le_GMW_of_agreeW_honestCoins ℓ n C K Dh encPt encT decT
    hOK.encaps1_total hOK.sym_roundtrip hOK.plain_bound hOK.dh_commutes hOK.x25519_realizes
    hOK.dec_enc hOK.enc_ne_dummy hOK.dh_zero hOK.dh_ker_uniform qep q hq32 δ_dh δ_spqr
    hOK.dh_base_coll hSpqr (pure ()) (fun _ => idA) (fun _ => idB) (fun _ => s) (fun _ => A)
    (fun _ _ => hAq) (fun _ _ => hHC) (dynCanonicalWFits Pt ℓ w n C qep q)
    (fsWF_slot_slotMultiWireAnsFit hWin.1 hℓ)
    (relaxClassesWF (dynCanonicalWFits Pt ℓ w n C qep q) (sessionClassesAbs Pt ℓ w n q))
    (fun X hX => relaxClassesWF_sessionClassesAbs_slot _ X hX) (fun _ => R₀.toMaps P_args w q qep)
    (fun _ _ => hL.congr C K idA idB Dh encPt encT decT qep q hℓ hq32 hWRAM)
    (fun _ _ => hL.agree C K idA idB Dh encPt encT decT qep q hInjEncT hℓ hq32 hWRAM)
    (fun _ _ => hL.pres C K idA idB Dh encPt encT decT qep q hℓ hq32 hWRAM)
    (hL.refuse C qep q)
    (fun _ _ => hL.adv C qep q A hAq (allGameQueriesFit_of_gameAdvRAMWithinAt hARAM))
  simp only [pure_bind] at hBias
  let sP : SessPrimBundle ℓ Pt := ⟨C, K, Dh, encPt, encT, decT, 0⟩
  let T_H := sessionTimeH ℓ qep q T_A n; let D_H := sessionDescH (2 ^ 60) D_A
  let cPrim := sessionPrimCap ℓ qep q
  have hPure : SessMapsPurePreds idA idB qep q s
      (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q cPrim) (R₀.toMaps P_args w q qep) A := by
    rw [dynSessionRAMFamilyTight_toMaps_eq_dynSessionMapsAt (ℓ := ℓ) (Pt := Pt) hWin.1 n C K idA idB
      Dh encPt encT decT 0 qep q]
    exact hDyn hℓ hLaw hPtFixed C K Dh encPt encT decT idA idB s δ_dh hOK qep q hq32
      w n T_A D_A hWin hnMin hW hFitsDA A hAq hARAM
  have hCollapse := sessionAdvantageMixAvgGMW_toMaps_pure_le C Dh encPt encT R₀ P_args w qep q
    δ_dh idA idB s A (sessAbstractLeafPredsEqOn ℓ Pt sP w T_H D_H q cPrim)
    (toScalarVals (evalSessInSecs ℓ Pt sP qep q w T_H D_H cPrim))
    hPure (sessLeafPredsBounded_evalSessInSecs_eqOn ℓ Pt hPtLe sP qep q w T_H D_H cPrim)
  rw [sessionBoundScalar_eq_sessionAbstractBound] at hCollapse
  exact hBias.trans (add_le_add hCollapse le_rfl)

/-- **Unconditional `#67 COMP-SESS-1` (`HeadlineCloseReduced.SessionLeafFamilyHoles Pt ℓ`) Closer**
reducing `#67.hSessFam` strictly to `SessionPrefixChainInLeafClasses (2 ^ 60) ℓ` on
`dynSessionRAMFamilyTight`. -/
theorem hSessFam_of_tightPrefixChain {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] [BitCodec Pt] [Inhabited Pt] {ℓ : ℕ}
    (hPrefixChain :
      ℓ < 10 ^ 6 → LawfulBitCodec Pt → (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
      SessionPrefixChainInLeafClasses (2 ^ 60) ℓ
        (fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n)) :
    ℓ < 10 ^ 6 → LawfulBitCodec Pt →
    (∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) →
    ∃ (WF : ℕ → ℕ → Crypto → ℕ → ℕ → WFits Pt ℓ)
      (D : (w n : ℕ) → RAMWordWindow w → SessionRAMFamily Pt)
      (Kc : ℕ → ℕ → Crypto → ℕ → ℕ → Classes Pt ℓ),
      (∀ (w n : ℕ) (hWin : RAMWordWindow w),
        sessionWireMin ≤ n → SessionRAMLinkWAbs ℓ w n (WF w n) (D w n hWin) (Kc w n)) ∧
      SessionPrefixChainInLeafClasses (2 ^ 60) ℓ D :=
  fun hℓ hLaw hPtFixed =>
    ⟨fun w n => dynCanonicalWFits Pt ℓ w n,
     fun w n hWin => dynSessionRAMFamilyTight ℓ Pt w (pos_of_ramWordWindow hWin) n,
     fun w n C qep q => relaxClassesWF (dynCanonicalWFits Pt ℓ w n C qep q)
       (sessionClassesAbs Pt ℓ w n q),
     fun _ _ hWin hnMin => sessionRAMLinkWAbs_tight_core hWin hLaw hPtFixed hnMin,
     hPrefixChain hℓ hLaw hPtFixed⟩

end Computational.Proofs.WordRAM.Session.DynSessionLinkClosed
