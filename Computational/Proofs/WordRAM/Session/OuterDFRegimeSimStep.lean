/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv  -- proof-setup: allow-public-import shared polymorphic receive SOK combinators
public import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimSendCorr  -- proof-setup: allow-public-import shared polymorphic send/corrupt SOK combinators
public import Computational.Proofs.WordRAM.Session.OuterDFSimBridge  -- proof-setup: allow-public-import sessionRAMTimeMax, RAMWidthOK, smRTFitsTS, and outerSessTS appear in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionWalker
import Computational.Proofs.WordRAM.Compile.Phase
import Computational.Proofs.WordRAM.Compile.Templates.ConvFin
import Computational.Proofs.WordRAM.Session.Fig8ChallCodecs
import Computational.Proofs.WordRAM.Session.Fig8CkaOpLift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared Target-Polymorphic `simFig8` (`#51`) / `simDeliverForge` (`#52`) Step Functors

**Not trusted.** Unifies the duplicated step-walk `SessOK` proofs shared across `#51` (`simFig8`,
`OuterDFSimF8SOK*`) and `#52` (`simDeliverForge`, `OuterDFSimDFSOK*`) over arbitrary `{ιW} {W} {I}`:

* **§1** `qep`-monotonicity (`sessionRAMTimeMax_mono_qep`, `ramWidthOK_mono_qep`, `fits_qep_min_succ`),
  shared cap/fit helpers, challenger domain weight (`chalDom_dl_ij_weight_le`), and `smRTFitsTS_recv_arm_poly`.
* **§2** Shared Corrupt & Send primitives (`corrChainsReveal_poly_sessOK`, `mRecordE_poly_sessOK`,
  `sentPostSend_poly_sessOK`, `nextEp_add1_poly_sessOK`, `u32Lit/Sub`, `drawRq/Rc`, `unsafeCh`,
  `scPostCorrFull_poly_sessOK`, `scPostSendFull_poly_sessOK`).
* **§3** Shared Receive primitives (`honestFindBase_poly_sessOK`, `mkCBase_poly_sessOK`,
  `orElseOpt_poly_sessOK`, `saltEqCore_poly_sessOK`, `scAmbCore_poly_sessOK`,
  `rangeBadCore_poly_sessOK`, `inTransitHonestCore_poly_sessOK`, `scKeptRecvPair_poly_sessOK`,
  `ghostChainsAccept_poly_sessOK`, `ssAcceptUpdate_poly_sessOK`, `onAcceptBody_poly_sessOK`,
  `evalCKSBody_poly_sessOK`, `recvRefuseCore_poly_sessOK`).
* **§4** Unified Corrupt & Send composite step functors (`postCorrCore_poly_sessOK`,
  `corrStepCore_poly_sessOK`, `postSendCore_poly_sessOK`, `haltedSendCore_poly_sessOK`).
* **§5** Unified Receive composite step functors (`caseChalAns_poly_sessOK`,
  `dlIjChalSwitch_poly_sessOK`, `eqCDelNotSafe_poly_sessOK`, `haltedRecvArm_poly_sessOK`).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey PublicKey maxForwardJumps)
open CryptoGames.SM (boolEq healedByE isSomeE leN maxN maxOptE orE otherE pGet pSet posEpoch posIdx
  posSender posTy senderOfE sendsInE)
open CryptoVerification.E2E (Bytes ratchetCostBudgetN)
open CryptoVerification.E2E.RAM (SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMWidthOK ramTime)
open ReductionDsl (AtomicGroupOp AtomicPureOp B BV256 BV512 Comp Env Expr GhostStT Iface PK PlainT
  PtT Ty U32 U64 Var atomicSessionOps atomicSig bits ckaStT fig8CtT fig8HdrT fig8StT fsRecvStT
  fsSendStT lctT lpubT recvResultDec recvResultT smRT smRrT wireSaltCtT)

namespace Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep

open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (trE_cand)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (injOKAtomicE kDecOutT
  knownSeedDecryptAtomicFastC lctSaltEqOfLctAtomicE orElseOptE toWireAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Kept (eqFig8CAtomicE f8Gamma f8Id f8Tcur
  f8VR f8VS keptEvalAtomicE keptOfStAtomicE keptRecvAtomicE sentEvalAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT sentEntryT
  simBaseT simFullT simMirT simRecT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (anyChainKeyNoneE compTblEmptyE
  compTblGetE compTblInsertE compTblOfListE eLet ghostAcceptC mAcceptE mAfterCorrFastE mB mChall
  mChallContainsE mComp mCorrs mEpMgmtE mEpoch mIdx mInTransitE mInWinE mLeakE mLeaks mMaxAcc mMk
  mRecordE mSafeChE mSafeInjE mSetWin mTL mTrans mTrivialE mWin modifyChainAcceptC pushChainE
  revealSpkChainsE sOpGrp sOpPtEnc sOpPure scBase scKept scMk scSent scSetBase scSnaps srecPos
  ssAmb ssChains ssHonest ssMir ssMk ssPn ssPq ssSetAmb ssSetMirWin ssStopped ssUnackA toGhostE)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Compile.Templates.ConvFin (encode_bv_length)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux (encode_opt_recvResult_len_le
  lctSaltEqOfLctAtomicE_poly_sessOK toWireAtomicE_wire_sessOK u32OfNat_poly_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (PolyPrimQuerySuite
  exprFitsW_of_noGrowE exprFitsW_of_noOpArithCons exprNoOpArithCons_of_B exprWork_of_exprNoOp
  exprWork_of_noOpE len_le_of_sat_bytes32 liftSessReC_caseOpt_rel_sessOK liftSessReC_caseOpt_sessOK
  liftSessReC_caseSum_qFree_sessOK liftSessReC_ite_rel_sessOK liftSessReC_ite_sessOK
  liftSessReE_and_sessOK liftSessReE_anyB_sessOK liftSessReE_caseSum_sessOK
  liftSessReE_findB_sessOK liftSessReE_grpOp_poly_sessOK liftSessReE_inr_sessOK
  liftSessReE_not_sessOK liftSessReE_orE_sessOK liftSessReE_ptEnc_poly_sessOK
  liftSessReE_pureOp_sessOK natCap_mono noGrowE noGrow_sessOK noOpE noOpE_of_noGrowE
  qFree_of_exprNoOp qFree_of_noOpE sat_bv256 sat_bytes32_of_len_le sat_keptShp_mono sat_pk
  sat_plain sat_simBaseShp_succ_of_simBaseShpAmb sat_simFullShpAmb_of_simFullShp
  sat_simFullShp_succ_of_simFullShpAmb sat_u64 sessOK_poly_pureB simBaseShpAmb simFullShpAmb
  wireBytesShp wireFig8CtShp)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimRecv (anyChainKeyNoneE_sessOK
  bytesEq_honest_ioFits bytesEq_honest_work_le eqFig8CAtomicE_poly_sessOK ghostAcceptC_sessOK
  ghostChainShp injOKAtomicE_poly_sessOK keptEvalAtomicE_poly_sessOK keptRecvAtomicE_poly_sessOK
  mAcceptE_sessOK mChallContainsE_sessOK mInTransitE_sessOK mInWinE_sessOK mSafeInjE_sessOK
  mTrivialE_sessOK modifyChainAcceptC_sessOK pushChainE_sessOK sentEvalAtomicE_poly_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimSendCorr (mAfterCorrFastE_fitsW
  mAfterCorrFastE_sat mEpMgmtE_poly_sessOK mSafeChE_fits_poly pSet_poly_sessOK
  revealSpkChainsE_poly_sessOK simMirMidShp toGhostE_poly_sessOK toWireAtomicE_poly_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8CkaOpLift (bits_le_of_fits)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (smRTFitsTS)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (L_honest L_inj RawSnapsWF
  fig8CrAnsShp honestBytesShp honestFig8CtShp keptShp listCap natCap outerPrimCap outerSessTS
  outerSessXS simBaseShp simFullShp simMirShp skCap smRTFitsTS_none spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (kemTrackReachShp
  liftSessReE_caseOpt_sessOK liftSessReE_ite_sessOK liftSessReE_letE_sessOK liftSessReE_pair_sessOK
  liftSessReE_some_sessOK sat_honestBytesShp_of_enc_le smRTFitsTS_of_arms_lt1M)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (GhostSnapWF)

local notation:25 h:25 " <~ " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

theorem get_zero_eq_envHd {S : ReductionDsl.Sig} {a : Ty S} {Γ : List (Ty S)}
    (ρ : Env (a :: Γ)) : ρ.get .zero = envHd ρ := by cases ρ; rfl

theorem get_succ_eq_envTl {S : ReductionDsl.Sig} {a b : Ty S} {Γ : List (Ty S)}
    (v : Var Γ b) (ρ : Env (a :: Γ)) : ρ.get (.succ v) = (envTl ρ).get v := by cases ρ; rfl

theorem eval_v0 {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} {Γ : List (Ty S)}
    {t : Ty S} (ρ : Env (t :: Γ)) : (Expr.v0 (O := O)).eval ρ = envHd ρ := by cases ρ; rfl

theorem eval_v1 {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} {Γ : List (Ty S)}
    {t0 t1 : Ty S} (ρ : Env (t0 :: t1 :: Γ)) :
    (Expr.v1 (O := O)).eval ρ = envHd (envTl ρ) := by
  cases ρ with | cons _ ρ1 => cases ρ1; rfl

theorem eval_v2 {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} {Γ : List (Ty S)}
    {t0 t1 t2 : Ty S} (ρ : Env (t0 :: t1 :: t2 :: Γ)) :
    (Expr.v2 (O := O)).eval ρ = envHd (envTl (envTl ρ)) := by
  cases ρ with | cons _ ρ1 => cases ρ1 with | cons _ ρ2 => cases ρ2; rfl

theorem eval_v3 {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} {Γ : List (Ty S)}
    {t0 t1 t2 t3 : Ty S} (ρ : Env (t0 :: t1 :: t2 :: t3 :: Γ)) :
    (Expr.v3 (O := O)).eval ρ = envHd (envTl (envTl (envTl ρ))) := by
  cases ρ with
  | cons _ ρ1 => cases ρ1 with | cons _ ρ2 => cases ρ2 with | cons _ ρ3 => cases ρ3; rfl

/-! ## §1. `qep`-Monotonicity, Shared Arithmetic Caps, & Challenger Weight Helpers -/

theorem sessionRAMTimeMax_mono_qep {ℓ q n qep₁ qep₂ : ℕ} (hle : qep₁ ≤ qep₂) :
    sessionRAMTimeMax ℓ qep₁ q n ≤ sessionRAMTimeMax ℓ qep₂ q n := by
  have hlog0 : Nat.log 2 qep₁ ≤ Nat.log 2 qep₂ := Nat.log_mono_right hle
  have hlog1 : Nat.log 2 (qep₁ + 1) ≤ Nat.log 2 (qep₂ + 1) :=
    Nat.log_mono_right (Nat.add_le_add_right hle 1)
  have hRatch : ratchetCostBudgetN (q + 2) (qep₁ + 1) ≤
      ratchetCostBudgetN (q + 2) (qep₂ + 1) := by
    unfold ratchetCostBudgetN
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add_right hlog1 1) _)
  have hAdap : CryptoVerification.E2E.ratchetFsAdapterBudgetN (q + 2) (qep₁ + 1) ≤
      CryptoVerification.E2E.ratchetFsAdapterBudgetN (q + 2) (qep₂ + 1) := by
    unfold CryptoVerification.E2E.ratchetFsAdapterBudgetN
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog1 1)) _
  have hFs : CryptoVerification.E2E.fsRatchetCostBudgetN (q + 2) (qep₁ + 1) ≤
      CryptoVerification.E2E.fsRatchetCostBudgetN (q + 2) (qep₂ + 1) := by
    unfold CryptoVerification.E2E.fsRatchetCostBudgetN
    exact min_le_min hRatch (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add_right hlog1 1) _)) _)
  have hSpk : CryptoVerification.E2E.spkHopBudgetN q qep₁ ℓ ≤
      CryptoVerification.E2E.spkHopBudgetN q qep₂ ℓ := by
    unfold CryptoVerification.E2E.spkHopBudgetN
    exact min_le_min
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog0 1)) _)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog0 1)) _) _))
  unfold sessionRAMTimeMax ramTime
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hRatch hAdap) hFs) hSpk) _)) _) _

theorem ramWidthOK_mono_qep {ℓ w n q qep₁ qep₂ : ℕ} (hle : qep₁ ≤ qep₂)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep₂ q n) n) :
    RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep₁ q n) n := by
  unfold RAMWidthOK at hW ⊢
  have hm := sessionRAMTimeMax_mono_qep (ℓ := ℓ) (q := q) (n := n) hle
  have hlog := Nat.log_mono_right (b := 2) (Nat.mul_le_mul_right (w + 1)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) n) 1))
  omega

theorem fits64 {w n : ℕ} (hw64 : 64 ≤ w) (hn : n < 2 ^ 64) : Fits w n :=
  lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) hw64)

theorem fits_qep_min_succ {w q qep : ℕ} (hw64 : 64 ≤ w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) : Fits w (min qep (q + 4) + 1) :=
  fits64 hw64 (lt_of_le_of_lt (Nat.add_le_add_right (Nat.min_le_right qep (q + 4)) 1) (by omega))

theorem fits_hon400 {w ℓ : ℕ} (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6) :
    Fits w (400 * L_honest ℓ + 2 ^ 31) :=
  fits64 hw64 (by dsimp only [L_honest]; omega)

theorem fits_w100 {w W_cap : ℕ} (h : Fits w (400 * W_cap + 2 ^ 31)) :
    Fits w (100 * W_cap + 2 ^ 30) :=
  fits_mono (by omega) h

theorem fits_q_bounds {w q j : ℕ} (hw64 : 64 ≤ w)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) :
    Fits w (q + 1) ∧ Fits w (natCap (j + 1) + 3) ∧
      Fits w (50000 * q + maxForwardJumps) ∧
      50000 * q + maxForwardJumps ≤ skCap q ∧ 2 ^ 32 ≤ natCap (j + 1) := by
  have hmfj : maxForwardJumps = 25000 := rfl
  refine ⟨fits64 hw64 (by omega), fits64 hw64 (by dsimp only [natCap]; omega),
    fits64 hw64 (by rw [hmfj]; omega), by rw [hmfj]; dsimp only [skCap]; omega,
    by dsimp only [natCap]; omega⟩

theorem natCap_lt61 {q j : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j ≤ q) :
    natCap j < 2 ^ 61 := by
  dsimp only [natCap]
  have : j * 25010 ≤ 2 ^ 31 * 25010 := Nat.mul_le_mul_right 25010 (by omega)
  omega

theorem natCap_step_le {j : ℕ} : natCap j + 1 ≤ natCap (j + 1) := by
  dsimp only [natCap]; rw [Nat.succ_mul]; omega

theorem listCap_step_le {q j : ℕ} : listCap q j + q + 1 ≤ listCap q (j + 1) := by
  dsimp only [listCap]; rw [Nat.succ_mul]; omega

theorem listCap_succ_lt64 {q j : ℕ} (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) :
    listCap q (j + 1) < 2 ^ 64 := by
  dsimp only [listCap]
  have hjm : (j + 1) * (q + 4) ≤ 2 ^ 31 * 2 ^ 31 := Nat.mul_le_mul (by omega) (by omega)
  exact lt_of_le_of_lt (Nat.add_le_add_right hjm 8) (by norm_num)

theorem outerPrimCap_le {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) :
    outerPrimCap ℓ ≤ 18 * 10 ^ 6 + 2 ^ 23 := by
  dsimp only [outerPrimCap]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 18 (Nat.le_of_lt hℓ)) _

theorem chalDom_dl_ij_weight_le {ℓ w W_cap nc : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hnc : Fits w nc) :
    97 * (24 + tyDomBits (Ty.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt)))
        ((), wireFig8CtShp W_cap nc)) ≤ 873 * W_cap + 200000 := by
  have hb : bits nc ≤ 192 := (bits_le_of_fits (by omega) hnc).trans hw192
  dsimp only [fig8CtT, fig8HdrT, lctT, wireSaltCtT, wireFig8CtShp, wireBytesShp,
    PtT, B, U64, BV256, tyDomBits]
  linarith

theorem smRTFitsTS_recv_arm_poly {ℓ q j : ℕ} {Pt : Type} [BitCodec Pt]
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
    (inp : (SessG ℓ).Domain)
    (rr? : (Ty.opt (recvResultT (ℓ := ℓ) (Pt := Pt))).denote)
    (hrr : Sat (aEnc ℓ Pt) (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
      ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) rr?) :
    smRTFitsTS ℓ Pt (outerSessTS ℓ) inp (none, (rr?, none)) :=
  smRTFitsTS_of_arms_lt1M hℓ inp (none, (rr?, none))
    (le_trans (by decide : 1 ≤ 2 ^ 17) (Nat.le_add_left _ _))
    (encode_opt_recvResult_len_le (by dsimp only [natCap]; omega) rr? hrr)
    (by change (1 : ℕ) ≤ 2 ^ 25 + 8; decide)

theorem keptOfSt_corr_sat {ℓ q j capCr : ℕ} {Pt : Type} [BitCodec Pt]
    (hCapCr : capCr ≤ skCap q)
    (fig8st : (fig8StT (ℓ := ℓ) (Pt := Pt)).denote)
    (hf8Sat : Sat (aEnc ℓ Pt) (fig8StT (ℓ := ℓ) (Pt := Pt))
      (fig8CrAnsShp capCr fig8CapNat) fig8st) :
    Sat (aEnc ℓ Pt) (keptT ℓ Pt) (keptShp q (j + 1)) (some fig8st, fig8st.2.2.2.1) := by
  have hcapNatLe : fig8CapNat ≤ natCap (j + 1) := by dsimp only [fig8CapNat, natCap]; omega
  have hrsLe : Shp.Le (fsRecvStT (ℓ := ℓ) (Pt := Pt))
      ((1, 256), (fig8CapNat, (capCr, (fig8CapNat, (1, 256)))))
      ((1, 256), (natCap (j + 1), (skCap q, (natCap (j + 1), (1, 256))))) :=
    ⟨⟨le_rfl, le_rfl⟩, hcapNatLe, hCapCr, hcapNatLe, ⟨le_rfl, le_rfl⟩⟩
  have hf8Le : Shp.Le (fig8StT (ℓ := ℓ) (Pt := Pt))
      (fig8CrAnsShp capCr fig8CapNat) (keptShp q (j + 1)).1 :=
    ⟨trivial, ⟨le_rfl, le_rfl⟩, ⟨⟨le_rfl, le_rfl⟩, hcapNatLe⟩, hrsLe,
      ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩, ⟨le_rfl, le_rfl⟩, hcapNatLe⟩
  exact ⟨sat_mono (aEnc ℓ Pt) (fig8StT (ℓ := ℓ) (Pt := Pt)) _ _ fig8st hf8Le hf8Sat,
    fun t => sat_mono (aEnc ℓ Pt) (.opt (fsRecvStT (ℓ := ℓ) (Pt := Pt))) _ _
      (fig8st.2.2.2.1 t) hrsLe (hf8Sat.2.2.2.1 t)⟩

theorem sendAnsPost_poly {ℓ nc k : ℕ} {Pt : Type} [BitCodec Pt]
    (hnc : fig8CapNat ≤ nc) (hk : k ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (y : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote)
    (hy : Sat (aEnc ℓ Pt) (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))
      ((fig8CapNat, (1, 768)), (fig8CapNat, (((k / 9 + 1, k), (1, 64)), (1, 256)))) y) :
    ∀ c, y = some c →
      Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ nc) c ∧
      (aEnc ℓ Pt (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 := by
  rintro c rfl
  have hHonCap : 48 * ℓ + 2 ^ 25 + 2 ^ 16 ≤ 9 * L_honest ℓ + 1 := by
    dsimp only [L_honest]; omega
  have hcEnc := hy.2.2.1.1.2.trans hk
  exact ⟨⟨⟨hy.1.1.trans hnc, hy.1.2⟩, hy.2.1.trans hnc,
    ⟨sat_honestBytesShp_of_enc_le (sb := k / 9 + 1) (se := 48 * ℓ + 2 ^ 25 + 2 ^ 16)
      ⟨hy.2.2.1.1.1, hcEnc⟩ hHonCap, hy.2.2.1.2⟩, hy.2.2.2⟩, hcEnc⟩

theorem wireFig8CtShp_mono {ℓ W₁ W₂ nc₁ nc₂ : ℕ} {Pt : Type} [BitCodec Pt]
    {c : (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote}
    (hs : Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W₁ nc₁) c)
    (hW : W₁ ≤ W₂) (hnc : nc₁ ≤ nc₂) :
    Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W₂ nc₂) c :=
  sat_mono (aEnc ℓ Pt) _ _ _ c (AutoSessOuterdfSimPolyBase.wireFig8CtShp_mono hW hnc) hs

theorem fig8Ct_wireAndHon_of_parts {ℓ W_cap nc : ℕ} {Pt : Type} [BitCodec Pt]
    {t : ℕ} {T? : Option Pt} {lct : (lctT (ℓ := ℓ) (Pt := Pt)).denote}
    {wLen : ℕ} {isDel : Bool} (ht : t ≤ nc) (hT : Sat (aEnc ℓ Pt) (.opt PtT) (1, 768) T?)
    (hl1 : lct.1 ≤ nc) (hl2 : lct.2.1.1.length ≤ wLen)
    (hwW : wLen ≤ W_cap) (hwDel : isDel = true → wLen ≤ L_honest ℓ) :
    Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (wireFig8CtShp W_cap nc) ((t, T?), lct) ∧
    (isDel = true →
      Sat (aEnc ℓ Pt) (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ nc) ((t, T?), lct)) :=
  ⟨⟨⟨ht, hT⟩, hl1, ⟨sat_bytes32_of_len_le (hl2.trans hwW), sat_u64 _⟩, sat_bv256 _⟩,
    fun hd => ⟨⟨ht, hT⟩, hl1, ⟨sat_bytes32_of_len_le (hl2.trans (hwDel hd)), sat_u64 _⟩, sat_bv256 _⟩⟩

private theorem ite_prop_both {b : Bool} {P Q : Prop} (hp : P) (hq : Q) :
    (if b = true then P else Q) := by
  cases b <;> assumption

private theorem prop_ite_swap {α : Type*} {P : α → Prop} {x y : α}
    (hx : P x) (hy : P y) (c : Prop) [Decidable c] : P (if c then x else y) := by
  split_ifs <;> assumption

/-! ## §2. Shared Target-Polymorphic Corrupt & Send Primitives -/

section PolyStep

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w
local notation "lReE" => liftSessReE C K Dh encPt encT decT lam I
local notation "lReC" => liftSessReC C K Dh encPt encT decT lam I
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem ng {hw0 : 0 < w} {A : AnsPred (reSampI sBaseI (sReFn hw0))}
    {qc : QueryCode sBaseI} {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop}
    {Q : Env Γ → t.denote → Prop} (e : Expr aSessOps Γ t) (hng : noGrowE e = true := by rfl)
    (hpost : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → Q ρ (e.eval ρ)) :
    SOKw A (WD16 hw0 qc) P (lReE hw0 e) Q 0 :=
  noGrow_sessOK e hng hpost

private theorem ngT {hw0 : 0 < w} {A : AnsPred (reSampI sBaseI (sReFn hw0))}
    {qc : QueryCode sBaseI} {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop}
    (e : Expr aSessOps Γ t) (hng : noGrowE e = true := by rfl) :
    SOKw A (WD16 hw0 qc) P (lReE hw0 e) (fun _ _ => True) 0 :=
  noGrow_sessOK e hng fun _ _ _ => trivial

private theorem bindC {hw0 : 0 < w} {A : AnsPred (reSampI sBaseI (sReFn hw0))}
    {qc : QueryCode sBaseI} {Γ : List (Ty sSig)} {a b : Ty sSig} {P : Env Γ → Prop}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {c : Comp aSessOps (withAtomicSmp I) Γ a} {k : Comp aSessOps (withAtomicSmp I) (a :: Γ) b}
    {Ba Bk : ℕ} (hc : SOKw A (WD16 hw0 qc) P (lReC hw0 c) Qa Ba)
    (hk : SOKw A (WD16 hw0 qc) (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (lReC hw0 k) (fun ρ' y => Qb (envTl ρ') y) Bk) :
    SOKw A (WD16 hw0 qc) P (lReC hw0 (.bind c k)) Qb (Ba + Bk) := by
  rw [liftSessReC_bind]; exact SessOK.bind hc hk

private theorem bindE {hw0 : 0 < w} {A : AnsPred (reSampI sBaseI (sReFn hw0))}
    {qc : QueryCode sBaseI} {Γ : List (Ty sSig)} {a b : Ty sSig} {P : Env Γ → Prop}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {e : Expr aSessOps Γ a} {k : Comp aSessOps (withAtomicSmp I) (a :: Γ) b}
    {Ba Bk : ℕ} (he : SOKw A (WD16 hw0 qc) P (lReE hw0 e) Qa Ba)
    (hk : SOKw A (WD16 hw0 qc) (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (lReC hw0 k) (fun ρ' y => Qb (envTl ρ') y) Bk) :
    SOKw A (WD16 hw0 qc) P (lReC hw0 (.bind (.ret e) k)) Qb (Ba + Bk) := by
  rw [liftSessReC_bind]; exact SessOK.bind he hk

/-- Target-polymorphic `SessOK` for the corrupt SPK-chain reveal conditional shared by
`corrChainsUpdE` (`#51`) and `dfPostCorrStateE` (`#52`). -/
theorem corrChainsReveal_poly_sessOK {j capCr : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (condE : Expr aSessOps Γ .bool)
    (csE : Expr aSessOps Γ (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))))
    (stE : Expr aSessOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt)))
    (csE1 : Expr aSessOps (PtT :: Γ)
      (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))))
    (csE2 : Expr aSessOps (BV256 :: Γ)
      (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))))
    (hCond : SOKw A (WD16 (by omega) qc) P (lReE (by omega) condE) (fun _ _ => True) 0)
    (hcsNg : noGrowE csE = true) (hstNg : noGrowE stE = true)
    (hcs1Ng : noGrowE csE1 = true) (hcs2Ng : noGrowE csE2 = true)
    (hcsSat : ∀ ρ, P ρ → SatE _
      ((5, ghostChainShp (natCap j)), (5, ghostChainShp (natCap j))) (csE.eval ρ))
    (hstSat : ∀ ρ, P ρ → SatE (fig8StT (ℓ := ℓ) (Pt := Pt))
      (fig8CrAnsShp capCr fig8CapNat) (stE.eval ρ))
    (hcs1Eq : ∀ (x : Pt) ρ, csE1.eval (.cons x ρ) = csE.eval ρ)
    (hcs2Eq : ∀ (x : BitVec 256) ρ, csE2.eval (.cons x ρ) = csE.eval ρ) :
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (.ite condE (.caseSum (f8Gamma stE) csE1
        (.pair (revealSpkChainsE (.fst csE2)
          (sOpPtEnc .ptEncPk (sOpGrp .ptDh (.pair .v0 (sOpGrp .ptBase .unit)))))
          (.snd csE2))) csE))
      (fun _ cs => SatE _ ((5, ghostChainShp (natCap j)), (5, ghostChainShp (natCap j))) cs)
      (2 ^ 24) := by
  have hGam := ng (A := A) (qc := qc) (P := P) (f8Gamma stE) (by dsimp only [f8Gamma, noGrowE]; exact hstNg)
    (Q := fun _ (g : Sum Pt (BitVec 256)) => (∀ h, g = .inl h → SatE PtT (1, 768) h) ∧
      (∀ x, g = .inr x → SatE BV256 (1, 256) x)) fun ρ hp _ => by
    have hgs := (hstSat ρ hp).2.2.2.2.1
    exact ⟨fun h hh => by dsimp only [f8Gamma, Expr.eval] at hh; rwa [hh] at hgs,
      fun x hx => by dsimp only [f8Gamma, Expr.eval] at hx; rwa [hx] at hgs⟩
  let PR : Env (BV256 :: Γ) → Prop := fun ρ => P (envTl ρ) ∧ SatE BV256 (1, 256) (envHd ρ)
  have hBasePt := (liftSessReE_grpOp_poly_sessOK hw64 hPt hℓ A qc hSuite .ptBase ()
      (ng (P := PR) .unit rfl fun _ _ _ => trivial)).conseq
    (Q' := fun _ p => SatE PtT (1, 768) p) (B' := 2 ^ 21) (fun _ h => h)
    (fun _ _ _ h => h.2 rfl) (by dsimp only [AtomicGroupOp.dom, tyDomBits]; omega)
  have hDh := (liftSessReE_grpOp_poly_sessOK hw64 hPt hℓ A qc hSuite .ptDh ((1, 256), (1, 768))
      (liftSessReE_pair_sessOK
        (ng (P := PR) .v0 rfl fun ρ hp _ => by simp only [eval_v0]; exact hp.2) hBasePt)).conseq
    (Q' := fun _ p => SatE PtT (1, 768) p) (B' := 2 ^ 22) (fun _ h => h)
    (fun _ _ _ h => h.2 rfl) (by dsimp only [AtomicGroupOp.dom, BV256, PtT, tyDomBits]; omega)
  have hInr := (liftSessReE_pair_sessOK
    (revealSpkChainsE_poly_sessOK hw64 A qc
      (ng (.fst csE2) (by dsimp only [noGrowE]; exact hcs2Ng) fun ρ hp _ => by
        rcases ρ with _ | ⟨x, ρ₀⟩; dsimp only [Expr.eval]; rw [hcs2Eq x ρ₀]; exact (hcsSat ρ₀ hp.1).1)
      ((liftSessReE_ptEnc_poly_sessOK hw64 hPt hℓ A qc hSuite hDh) <~ (by omega : _ ≤ 2 ^ 23)))
    (ng (Q := fun _ x => SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap j)) x)
      (.snd csE2) (by dsimp only [noGrowE]; exact hcs2Ng) fun ρ hp _ => by
      rcases ρ with _ | ⟨x, ρ₀⟩; dsimp only [Expr.eval]; rw [hcs2Eq x ρ₀]; exact (hcsSat ρ₀ hp.1).2))
    <~ (by norm_num : _ ≤ 2 ^ 24)
  let chShp : Shp (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))) :=
    ((5, ghostChainShp (natCap j)), (5, ghostChainShp (natCap j)))
  have hInl := (ng (A := A) (qc := qc)
    (P := fun ρ : Env (PtT :: Γ) => P (envTl ρ) ∧ SatE PtT (1, 768) (envHd ρ))
    (Q := fun _ cs => SatE _ chShp cs) csE1 hcs1Ng
    fun ρ hp _ => by rcases ρ with _ | ⟨x, ρ₀⟩; rw [hcs1Eq x ρ₀]; exact hcsSat ρ₀ hp.1) <~ (Nat.zero_le (2 ^ 24))
  exact (liftSessReE_ite_sessOK hCond ((liftSessReE_caseSum_sessOK hGam hInl hInr) <~ (Nat.zero_add _).le)
    ((ng (Q := fun _ cs => SatE _ chShp cs) csE hcsNg (fun ρ hp _ => hcsSat ρ hp)) <~ (Nat.zero_le (2 ^ 24)))) <~
    (by omega)

/-- Target-polymorphic `0`-work `SessOK` for `mRecordE s1E qE (pos, (m0, w0)) chBE` stepping
`simMirMidShp ℓ q j` to `simMirShp ℓ q (j + 1)`. -/
theorem mRecordE_poly_sessOK {q j : ℕ}
    (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
    {A : AnsPred (reSampI sBaseI (sReFn (by omega)))} {qc : QueryCode sBaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (s1E : Expr aSessOps Γ (simMirT ℓ Pt)) (qE : Expr aSessOps Γ .bool)
    (m0E : Expr aSessOps Γ PlainT) (w0E : Expr aSessOps Γ (B 32))
    (chBE : Expr aSessOps Γ .bool)
    (hngS1 : noGrowE s1E = true) (hngQ : noGrowE qE = true)
    (hngM : noGrowE m0E = true) (hngW : noGrowE w0E = true) (hngCh : noGrowE chBE = true)
    (hpre : ∀ ρ, P ρ →
      SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) (s1E.eval ρ) ∧
      SatE PlainT (ℓ / 32 + 1, 8 * ℓ) (m0E.eval ρ) ∧
      SatE (B 32) (honestBytesShp ℓ) (w0E.eval ρ)) :
    let posE : Expr aSessOps Γ posTy :=
      .pair qE (.pair (pGet (mEpoch s1E) qE) (.add (pGet (mIdx s1E) qE) (.nat 1)))
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (mRecordE s1E qE (.pair posE (.pair m0E w0E)) chBE))
      (fun _ mir' => SatE (simMirT ℓ Pt) (simMirShp ℓ q (j + 1)) mir') 0 := by
  intro posE
  have h10 : Fits w 10 := by sess_work_arith
  have hncjLt61 : natCap j < 2 ^ 61 := natCap_lt61 hq32 hj.le
  have hlcStep : listCap q j + 1 ≤ listCap q (j + 1) := by have := @listCap_step_le q j; omega
  have hlcMono : listCap q j ≤ listCap q (j + 1) := (Nat.le_succ _).trans hlcStep
  have hlcLt64 : listCap q (j + 1) < 2 ^ 64 := listCap_succ_lt64 hq32 hj
  have hncStep : natCap j + 1 ≤ natCap (j + 1) := natCap_step_le
  have hncMono : natCap j ≤ natCap (j + 1) := Nat.le_of_succ_le hncStep
  have hno : noOpE (mRecordE s1E qE (.pair posE (.pair m0E w0E)) chBE) = true := by
    simp only [mRecordE, posE, eLet, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
      mMaxAcc, mLeaks, mCorrs, pSet, pGet, posIdx, srecPos, mSafeChE, healedByE, leN,
      Expr.v0, Expr.v1, noOpE, noOpE_of_noGrowE _ hngS1, noOpE_of_noGrowE _ hngQ,
      noOpE_of_noGrowE _ hngM, noOpE_of_noGrowE _ hngW, noOpE_of_noGrowE _ hngCh, Bool.and_self]
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hno)]
  refine SessOK.ret A _ (fun ρ hp _ => ?_) (fun ρ hp _ => ?_)
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpE _ _ hno ρ))
  · obtain ⟨hs10, _, _⟩ := hpre ρ hp
    have hidxF : Fits w ((if qE.eval ρ then (s1E.eval ρ).2.2.2.1.2 else (s1E.eval ρ).2.2.2.1.1) + 1) := by
      have : (if qE.eval ρ then (s1E.eval ρ).2.2.2.1.2 else (s1E.eval ρ).2.2.2.1.1) ≤ natCap j :=
        prop_ite_swap hs10.2.2.2.1.2 hs10.2.2.2.1.1 _
      sess_work_arith
    have hfitL : ∀ n, n ≤ listCap q j → Fits w (n + 1) := fun n hn => by sess_work_arith
    let tupT : Ty sSig := .prod (simMirT ℓ Pt) (.prod .bool (.prod (simRecT ℓ Pt) .bool))
    let ρm : Env (tupT :: Γ) := .cons (t := tupT)
      (s1E.eval ρ, qE.eval ρ, (posE.eval ρ, m0E.eval ρ, w0E.eval ρ), chBE.eval ρ) ρ
    have hsafeF := mSafeChE_fits_poly hw64 (.fst .v0) (.fst (.snd .v0)) ρm
      (exprFitsW_of_noGrowE w sEnc (.fst (.v0 : Expr aSessOps (tupT :: Γ) tupT)) rfl ρm)
      (exprFitsW_of_noGrowE w sEnc (.fst (.snd (.v0 : Expr aSessOps (tupT :: Γ) tupT))) rfl ρm) fun v hv => by
        have hv' : (s1E.eval ρ).2.2.2.2.1 = some v := by
          simpa only [ρm, Expr.eval, eval_v0, envHd] using hv
        have ht : SatE (.opt .nat) (natCap j + 1) (s1E.eval ρ).2.2.2.2.1 := hs10.2.2.2.2.1
        rw [hv'] at ht; exact lt_of_le_of_lt ht (lt_trans (Nat.add_lt_add_right hncjLt61 1) (by norm_num))
    dsimp only [mRecordE, posE, eLet, mMk]
    refine ⟨⟨exprFitsW_of_noGrowE w sEnc s1E hngS1 ρ, exprFitsW_of_noGrowE w sEnc qE hngQ ρ,
        ⟨⟨exprFitsW_of_noGrowE w sEnc qE hngQ ρ,
          exprFitsW_of_noGrowE w sEnc (pGet (mEpoch s1E) qE)
            (by simp only [pGet, mEpoch, Expr.v0, noGrowE, hngS1, hngQ, Bool.and_self]) ρ,
          exprFitsW_of_noGrowE w sEnc (pGet (mIdx s1E) qE)
            (by simp only [pGet, mIdx, Expr.v0, noGrowE, hngS1, hngQ, Bool.and_self]) ρ,
          fits64 hw64 (by norm_num), by
            have hev : (pGet (mIdx s1E) qE).eval ρ =
                if qE.eval ρ = true then (s1E.eval ρ).2.2.2.1.2 else (s1E.eval ρ).2.2.2.1.1 := by
              dsimp only [pGet, mIdx, eLet, Expr.eval, Expr.v0, Env.get_cons_zero]; rfl
            simpa only [hev, Expr.eval] using hidxF⟩,
          exprFitsW_of_noGrowE w sEnc m0E hngM ρ, exprFitsW_of_noGrowE w sEnc w0E hngW ρ⟩,
        exprFitsW_of_noGrowE w sEnc chBE hngCh ρ⟩,
      trivial, trivial, trivial, exprFitsW_of_noOpArithCons sEnc h10 _ (exprNoOpArithCons_of_B rfl) _,
      trivial, ⟨trivial, trivial, hfitL _ hs10.2.2.2.2.2.1.1⟩,
      ⟨trivial, ite_prop_both ⟨trivial, trivial, hfitL _ hs10.2.2.2.2.2.2.1.1⟩ trivial⟩,
      ⟨hsafeF, ite_prop_both trivial ⟨trivial, trivial, hfitL _ hs10.2.2.2.2.2.2.2.1.1⟩⟩,
      trivial, trivial, trivial⟩
  · obtain ⟨hs10, hm0, hw0S⟩ := hpre ρ hp
    have hposSat : SatE (posTy : Ty sSig) ((), (natCap (j + 1), natCap (j + 1)))
        (qE.eval ρ, (if qE.eval ρ then (s1E.eval ρ).2.2.1.2 else (s1E.eval ρ).2.2.1.1,
          (if qE.eval ρ then (s1E.eval ρ).2.2.2.1.2 else (s1E.eval ρ).2.2.2.1.1) + 1)) :=
      ⟨trivial,
        prop_ite_swap (P := fun x => x ≤ natCap (j + 1)) (hs10.2.2.1.2.trans hncStep) (hs10.2.2.1.1.trans hncStep) _,
        by by_cases hq : qE.eval ρ = true <;> simp only [hq, ↓reduceIte, Bool.false_eq_true]
           · exact (Nat.add_le_add_right hs10.2.2.2.1.2 1).trans hncStep
           · exact (Nat.add_le_add_right hs10.2.2.2.1.1 1).trans hncStep⟩
    have hposMono : ∀ p, SatE (posTy : Ty sSig) ((), (natCap j, natCap j)) p →
        SatE (posTy : Ty sSig) ((), (natCap (j + 1), natCap (j + 1))) p :=
      fun _ hp' => ⟨trivial, hp'.2.1.trans hncMono, hp'.2.2.trans hncMono⟩
    have hconsPos : ∀ (xs : List posTy.denote),
        SatE (.list posTy) (listCap q j, ((), (natCap j, natCap j))) xs → ∀ b : Bool,
        SatE (.list posTy) (listCap q (j + 1), ((), (natCap (j + 1), natCap (j + 1))))
          (if b = true then (qE.eval ρ, (if qE.eval ρ then (s1E.eval ρ).2.2.1.2 else (s1E.eval ρ).2.2.1.1,
            (if qE.eval ρ then (s1E.eval ρ).2.2.2.1.2 else (s1E.eval ρ).2.2.2.1.1) + 1)) :: xs else xs) := fun xs hxs b => by
      cases b
      · exact ⟨hxs.1.trans hlcMono, fun p hp' => hposMono p (hxs.2 p hp')⟩
      · exact ⟨(Nat.add_le_add_right hxs.1 1).trans hlcStep, fun p hp' =>
          (List.mem_cons.mp hp').elim (fun h => h ▸ hposSat) (fun hm => hposMono p (hxs.2 p hm))⟩
    simp only [mRecordE, posE, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp, mMaxAcc,
      mLeaks, mCorrs, pSet, pGet, posIdx, srecPos, eLet, Expr.eval, Expr.v0, Env.get_cons_zero]
    refine ⟨trivial, trivial, ⟨hs10.2.2.1.1.trans hncStep, hs10.2.2.1.2.trans hncStep⟩,
      by by_cases hq : qE.eval ρ = true <;> simp only [hq, ↓reduceIte, Bool.false_eq_true]
         · exact ⟨hs10.2.2.2.1.1.trans hncMono, (Nat.add_le_add_right hs10.2.2.2.1.2 1).trans hncStep⟩
         · exact ⟨(Nat.add_le_add_right hs10.2.2.2.1.1 1).trans hncStep, hs10.2.2.2.1.2.trans hncMono⟩,
      by cases htl : (s1E.eval ρ).2.2.2.2.1 with
         | none => exact trivial
         | some v => have hv := hs10.2.2.2.2.1; rw [htl] at hv; exact hv.trans hncStep,
      ⟨(Nat.add_le_add_right hs10.2.2.2.2.2.1.1 1).trans hlcStep, fun r hr =>
        (List.mem_cons.mp hr).elim (fun h => h ▸ ⟨hposSat, hm0, hw0S⟩) fun hm =>
          ⟨hposMono r.1 (hs10.2.2.2.2.2.1.2 r hm).1, (hs10.2.2.2.2.2.1.2 r hm).2⟩⟩,
      hconsPos _ hs10.2.2.2.2.2.2.1 (chBE.eval ρ),
      by dsimp only [simMirShp]
         exact prop_ite_swap
           (by simpa only [Bool.false_eq_true, ↓reduceIte] using hconsPos _ hs10.2.2.2.2.2.2.2.1 false)
           (by by_cases hq : qE.eval ρ = true <;>
                 simpa only [hq, ↓reduceIte, Bool.false_eq_true] using hconsPos _ hs10.2.2.2.2.2.2.2.1 true) _,
      ⟨fun k => (hs10.2.2.2.2.2.2.2.2.1.1 k).trans hncMono, fun k => (hs10.2.2.2.2.2.2.2.2.1.2 k).trans hncMono⟩,
      ⟨hs10.2.2.2.2.2.2.2.2.2.1.1.trans hlcStep, fun l hl => (hs10.2.2.2.2.2.2.2.2.2.1.2 l hl).trans hncStep⟩,
      ⟨hs10.2.2.2.2.2.2.2.2.2.2.1.trans hlcMono, fun ce hce => ⟨trivial, (hs10.2.2.2.2.2.2.2.2.2.2.2 ce hce).2.trans hncMono⟩⟩⟩

/-- Target-polymorphic `0`-work `SessOK` for the post-send `sent'` update. -/
theorem sentPostSend_poly_sessOK {q j : ℕ}
    (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
    {A : AnsPred (reSampI sBaseI (sReFn (by omega)))} {qc : QueryCode sBaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (sCE : Expr aSessOps Γ (simFullT ℓ Pt)) (qE : Expr aSessOps Γ .bool)
    (sCE1 : Expr aSessOps (fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ) (simFullT ℓ Pt))
    (sCE2 : Expr aSessOps (fsSendStT :: fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ) (simFullT ℓ Pt))
    (cVE2 : Expr aSessOps (fsSendStT :: fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ)
      (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hngS : noGrowE sCE = true) (hngQ : noGrowE qE = true)
    (hngS1 : noGrowE sCE1 = true) (hngS2 : noGrowE sCE2 = true) (hngC2 : noGrowE cVE2 = true)
    (hs1Eq : ∀ st ρ, sCE1.eval (.cons st ρ) = sCE.eval ρ)
    (hs2Eq : ∀ vs st ρ, sCE2.eval (.cons vs (.cons st ρ)) = sCE.eval ρ)
    (hpre : ∀ ρ, P ρ →
      SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (sCE.eval ρ) ∧
      ∀ vs st, SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1)))
        (cVE2.eval (.cons vs (.cons st ρ)))) :
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (.caseOpt (.fst (pGet (scKept sCE) qE)) (scSent sCE)
        (.ite (sendsInE (f8Id .v0) (.add (f8Tcur .v0) (.nat 1))) (scSent sCE1)
          (.caseOpt (f8VS .v0) (scSent sCE1) (.cons (.pair cVE2 .v0) (scSent sCE2))))))
      (fun _ sent => SatE (.list (sentEntryT ℓ Pt))
        (listCap q (j + 1), (honestFig8CtShp ℓ (natCap (j + 1)), ((1, 256), natCap (j + 1)))) sent)
      0 := by
  have hncjLt61 : natCap j < 2 ^ 61 := natCap_lt61 hq32 hj.le
  have hlcStep : listCap q j + 1 ≤ listCap q (j + 1) := by have := @listCap_step_le q j; omega
  have hlcLt64 : listCap q (j + 1) < 2 ^ 64 := listCap_succ_lt64 hq32 hj
  have hno : noOpE (.caseOpt (.fst (pGet (scKept sCE) qE)) (scSent sCE)
      (.ite (sendsInE (f8Id .v0) (.add (f8Tcur .v0) (.nat 1))) (scSent sCE1)
        (.caseOpt (f8VS .v0) (scSent sCE1) (.cons (.pair cVE2 .v0) (scSent sCE2))))) = true := by
    simp only [pGet, scKept, scSent, sendsInE, f8Id, f8Tcur, f8VS, Expr.v0, noOpE,
      noOpE_of_noGrowE _ hngS, noOpE_of_noGrowE _ hngQ, noOpE_of_noGrowE _ hngS1,
      noOpE_of_noGrowE _ hngS2, noOpE_of_noGrowE _ hngC2, Bool.and_self]
  have hstOpt : ∀ ρ, ((pGet (scKept sCE) qE).eval ρ).1 =
      (if qE.eval ρ = true then (sCE.eval ρ).2.1.2.1 else (sCE.eval ρ).2.1.1.1) := fun ρ => by
    dsimp only [pGet, scKept, eLet, Expr.eval, Expr.v0, Env.get_cons_zero]
    by_cases hq : qE.eval ρ = true <;> simp only [hq, ↓reduceIte, Bool.false_eq_true]
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hno)]
  refine SessOK.ret A _ (fun ρ hp _ => ?_) (fun ρ hp _ => ?_)
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpE _ _ hno ρ))
  · obtain ⟨hsC0, _⟩ := hpre ρ hp
    have hsentLenF : Fits w ((sCE.eval ρ).2.2.1.length + 1) := by
      have : (sCE.eval ρ).2.2.1.length ≤ listCap q j := hsC0.2.2.1.1; sess_work_arith
    refine ⟨exprFitsW_of_noGrowE w sEnc (.fst (pGet (scKept sCE) qE))
      (by simp only [pGet, scKept, Expr.v0, noGrowE, hngS, hngQ, Bool.and_self]) ρ, ?_⟩
    dsimp only [Expr.eval]; rw [hstOpt ρ]
    cases hstQ : (if qE.eval ρ = true then (sCE.eval ρ).2.1.2.1 else (sCE.eval ρ).2.1.1.1) with
    | none => exact exprFitsW_of_noGrowE w sEnc (scSent sCE) hngS ρ
    | some stQ =>
      have hstQSat : SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (keptShp q j).1 stQ := by
        have hs := prop_ite_swap hsC0.2.1.2.1 hsC0.2.1.1.1 (qE.eval ρ = true)
        rwa [hstQ] at hs
      have htcF : Fits w (stQ.2.2.2.2.2.2 + 1) := by
        have : stQ.2.2.2.2.2.2 ≤ natCap j := hstQSat.2.2.2.2.2.2; sess_work_arith
      refine ⟨⟨⟨trivial, trivial, by sess_work_arith, htcF⟩, trivial,
          ite_prop_both ⟨⟨by sess_work_arith, trivial⟩, by sess_work_arith⟩
            ⟨⟨by sess_work_arith, trivial⟩, by sess_work_arith⟩⟩,
        ite_prop_both (exprFitsW_of_noGrowE w sEnc (scSent sCE1) hngS1 (.cons stQ ρ)) ⟨trivial, ?_⟩⟩
      dsimp only [f8VS, Expr.eval, Expr.v0, Env.get_cons_zero]
      cases stQ.2.2.1 with
      | none => exact exprFitsW_of_noGrowE w sEnc (scSent sCE1) hngS1 (.cons stQ ρ)
      | some vs =>
        refine ⟨⟨exprFitsW_of_noGrowE w sEnc cVE2 hngC2 (.cons vs (.cons stQ ρ)), trivial⟩,
          exprFitsW_of_noGrowE w sEnc (scSent sCE2) hngS2 (.cons vs (.cons stQ ρ)), ?_⟩
        change Fits w ((sCE2.eval (.cons vs (.cons stQ ρ))).2.2.1.length + 1)
        rw [hs2Eq vs stQ ρ]; exact hsentLenF
  · obtain ⟨hsC0, hcV⟩ := hpre ρ hp
    have hsCUp := sat_simFullShp_succ_of_simFullShpAmb (sat_simFullShpAmb_of_simFullShp hsC0)
    dsimp only [Expr.eval]; rw [hstOpt ρ]
    have hstOptUp := prop_ite_swap hsCUp.2.1.2.1 hsCUp.2.1.1.1 (qE.eval ρ = true)
    cases hstQ : (if qE.eval ρ = true then (sCE.eval ρ).2.1.2.1 else (sCE.eval ρ).2.1.1.1) with
    | none => exact hsCUp.2.2.1
    | some stQ =>
      rw [hstQ] at hstOptUp; dsimp only [Option.elim]; split_ifs
      · dsimp only [scSent, Expr.eval]; rw [hs1Eq stQ ρ]; exact hsCUp.2.2.1
      · dsimp only [f8VS, Expr.eval, Expr.v0, Env.get_cons_zero]
        cases hvs : stQ.2.2.1 with
        | none => dsimp only [scSent, Expr.eval]; rw [hs1Eq stQ ρ]; exact hsCUp.2.2.1
        | some vs0 =>
          have hvsSat : SatE fsSendStT ((1, 256), natCap (j + 1)) vs0 := by
            have h := hstOptUp.2.2.1; rwa [hvs] at h
          dsimp only [scSent, Expr.eval]; rw [hs2Eq vs0 stQ ρ]
          exact ⟨(Nat.add_le_add_right hsC0.2.2.1.1 1).trans hlcStep, fun e he =>
            (List.mem_cons.mp he).elim (fun h => h ▸ ⟨hcV vs0 stQ, hvsSat⟩) (hsCUp.2.2.1.2 e)⟩

/-- Target-polymorphic `0`-work `SessOK` for `.add (pGet (mEpoch (ssMir sBaseE)) qBE) (.nat 1)`. -/
theorem nextEp_add1_poly_sessOK {q j : ℕ}
    (hw64 : 64 ≤ w) (hncFit : Fits w (natCap (j + 1)))
    {A : AnsPred (reSampI sBaseI (sReFn (by omega)))} {qc : QueryCode sBaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (sBaseE : Expr aSessOps Γ (simBaseT ℓ Pt)) (qBE : Expr aSessOps Γ .bool)
    (hngS : noGrowE sBaseE = true) (hngQ : noGrowE qBE = true)
    (hmSat : ∀ ρ, P ρ → SatE (simMirT ℓ Pt) (simMirShp ℓ q j) (sBaseE.eval ρ).1) :
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (.add (pGet (mEpoch (ssMir sBaseE)) qBE) (.nat 1)))
      (fun _ ep1 => ep1 ≤ natCap (j + 1)) 0 := by
  have hngP : noGrowE (pGet (mEpoch (ssMir sBaseE)) qBE) = true := by
    simp only [pGet, mEpoch, ssMir, Expr.v0, noGrowE, hngS, hngQ, Bool.and_self]
  have hnoAdd : noOpE (.add (pGet (mEpoch (ssMir sBaseE)) qBE) (.nat 1)) = true := by
    dsimp only [noOpE]; simp [noOpE_of_noGrowE _ hngP]
  have hepLe : ∀ ρ, P ρ → (pGet (mEpoch (ssMir sBaseE)) qBE).eval ρ ≤ natCap j := fun ρ hp => by
    have hm := hmSat ρ hp
    dsimp only [pGet, mEpoch, ssMir, eLet, Expr.eval, Expr.v0, Env.get_cons_zero]
    exact prop_ite_swap hm.2.2.1.2 hm.2.2.1.1 _
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hnoAdd)]
  exact SessOK.ret A _
    (fun ρ hp _ => ⟨exprFitsW_of_noGrowE w sEnc _ hngP ρ, fits64 hw64 (by norm_num),
      fits_mono ((Nat.add_le_add_right (hepLe ρ hp) 1).trans natCap_step_le) hncFit⟩)
    (fun ρ hp _ => (Nat.add_le_add_right (hepLe ρ hp) 1).trans natCap_step_le)
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpE _ _ hnoAdd ρ))

theorem u32Lit_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (v : BitVec 32) {Γ : List (Ty sSig)} {P : Env Γ → Prop} :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (sOpPure (.u32Lit v) .unit))
      (fun _ x => SatE U32 (1, 32) x) (2 ^ 16) :=
  (liftSessReE_pureOp_sessOK hw64 A qc (.u32Lit v) (Qa := fun _ _ => True) (Bp := 2 ^ 16)
    (ngT .unit) fun _ _ _ _ =>
    ⟨by change (BitCodec.encode v).length < 2 ^ w; rw [encode_bv_length]; sess_work_arith,
     by change opFitsK * w * ((1 + 1) + 1) < 2 ^ w; dsimp only [opFitsK]; sess_work_arith,
     ⟨le_rfl, by show (BitCodec.encode v).length ≤ 32; rw [encode_bv_length]⟩,
     by show 1600 * (1 + (1 + 1)) ≤ 2 ^ 16; norm_num⟩) <~ (Nat.zero_add _).le

theorem u32Sub_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} {a : Expr aSessOps Γ (.prod U32 U32)} {Ba : ℕ}
    (ha : SOKw A (WD16 (by omega) qc) P (lReE (by omega) a) (fun _ _ => True) Ba) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (sOpPure .u32Sub a))
      (fun _ y => SatE U32 (1, 32) y) (Ba + 2 ^ 16) :=
  liftSessReE_pureOp_sessOK hw64 A qc .u32Sub ha fun _ x _ _ =>
    let v : BitVec 32 := AtomicPureOp.eval ℓ Pt .u32Sub x
    ⟨by change (BitCodec.encode v).length < 2 ^ w; rw [encode_bv_length]; sess_work_arith,
     by change opFitsK * w * (((1 + 1 + 1) + 1) + 1) < 2 ^ w; dsimp only [opFitsK]; sess_work_arith,
     ⟨le_rfl, by show (BitCodec.encode v).length ≤ 32; rw [encode_bv_length]⟩,
     by show 1600 * (1 + ((1 + 1 + 1) + 1)) ≤ 2 ^ 16; norm_num⟩

theorem drawRq_poly_sessOK (hw64 : 64 ≤ w)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} {rOpt : Expr aSessOps Γ (.opt BV512)}
    (hr : noGrowE rOpt = true)
    (hdraw : SOKw A (WD16 (by omega) qc) P
      (lReC (by omega) (Comp.sample (I := withAtomicSmp I) (.base .bv512) .unit))
      (fun _ rq => SatE BV512 (2, 512) rq) 16) :
    SOKw A (WD16 (by omega) qc) P
      (lReC (by omega) (.caseOpt rOpt (Comp.sample (I := withAtomicSmp I) (.base .bv512) .unit)
        (.ret .v0)))
      (fun _ rq => SatE BV512 (2, 512) rq) 16 :=
  (liftSessReC_caseOpt_sessOK (Qa := fun _ rq => SatE BV512 (2, 512) rq)
    (Q := fun _ rq => SatE BV512 (2, 512) rq)
    (ng rOpt hr fun _ _ _ rq _ =>
      ⟨le_rfl, by change (BitCodec.encode rq).length ≤ 512; rw [encode_bv_length]⟩)
    hdraw (ng .v0 rfl (fun ρ hp _ => by simp only [eval_v0]; exact hp.2) <~ Nat.zero_le 16)) <~
    (Nat.zero_add _).le

theorem drawRcOpt_poly_sessOK (hw64 : 64 ≤ w)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} {rOpt : Expr aSessOps Γ (.opt BV512)}
    (hr : noGrowE rOpt = true)
    (hdraw : SOKw A (WD16 (by omega) qc) (fun ρ : Env (BV512 :: Γ) => P (envTl ρ) ∧ True)
      (lReC (by omega) (Comp.sample (I := withAtomicSmp I) (.base .bv256) .unit))
      (fun _ rc => SatE BV256 (1, 256) rc) 16) :
    SOKw A (WD16 (by omega) qc) P
      (lReC (by omega) (.caseOpt rOpt (.ret .none)
        (.bind (Comp.sample (I := withAtomicSmp I) (.base .bv256) .unit) (.ret (.some .v0)))))
      (fun _ rc => SatE (.opt BV256) (1, 256) rc) 16 :=
  (liftSessReC_caseOpt_sessOK (ng rOpt hr fun _ _ _ _ _ => trivial)
    (ng .none rfl (fun _ _ _ => trivial) <~ Nat.zero_le 16)
    (bindC (Qb := fun _ rc => SatE (.opt BV256) (1, 256) rc) hdraw
      (ng (.some .v0) rfl fun ρ hp _ => by simp only [Expr.eval, eval_v0]; exact hp.2) <~
      (Nat.add_zero _).le)) <~ (Nat.zero_add _).le

theorem unsafeCh_poly_sessOK {q j : ℕ} (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hj : j ≤ q) (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {chE : Expr aSessOps Γ (.opt PlainT)} {s1E : Expr aSessOps Γ (simMirT ℓ Pt)}
    {qE : Expr aSessOps Γ .bool}
    (hngCh : noGrowE chE = true) (hngS1 : noGrowE s1E = true) (hngQ : noGrowE qE = true)
    (hs1 : ∀ ρ, P ρ → SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) (s1E.eval ρ)) :
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (.and (.caseOpt chE (.bool false) (.bool true)) (.not (mSafeChE s1E qE))))
      (fun _ _ => True) 0 := by
  have hncjLt61 : natCap j < 2 ^ 61 := natCap_lt61 hq32 hj
  have hno : noOpE (.and (.caseOpt chE (.bool false) (.bool true)) (.not (mSafeChE s1E qE))) = true := by
    simp only [mSafeChE, healedByE, leN, mTL, mEpoch, pGet, Expr.v0, Expr.v1, noOpE,
      noOpE_of_noGrowE _ hngCh, noOpE_of_noGrowE _ hngS1, noOpE_of_noGrowE _ hngQ, Bool.and_self]
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hno)]
  exact SessOK.ret A _ (fun ρ hp _ => ⟨⟨exprFitsW_of_noGrowE w sEnc chE hngCh ρ,
      by cases chE.eval ρ <;> exact trivial⟩,
    mSafeChE_fits_poly hw64 s1E qE ρ (exprFitsW_of_noGrowE w sEnc s1E hngS1 ρ)
      (exprFitsW_of_noGrowE w sEnc qE hngQ ρ) fun v hv => by
        have ht : SatE (.opt .nat) (natCap j + 1) (s1E.eval ρ).2.2.2.2.1 := (hs1 ρ hp).2.2.2.2.1
        rw [hv] at ht; exact lt_of_le_of_lt ht (lt_trans (Nat.add_lt_add_right hncjLt61 1) (by norm_num))⟩)
    (fun _ _ _ => trivial) (fun ρ _ _ => le_of_eq (exprWork_of_noOpE _ _ hno ρ))

/-- Target-polymorphic `0`-work `SessOK` for the post-corrupt `simFullT` update. -/
theorem scPostCorrFull_poly_sessOK {q j capCr : ℕ} (usePSet : Bool)
    (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
    (hCapCr : capCr ≤ skCap q)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (sE : Expr aSessOps Γ (simFullT ℓ Pt)) (qE : Expr aSessOps Γ .bool)
    (stE : Expr aSessOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt)))
    (cs1E : Expr aSessOps Γ (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))))
    (ghE : Expr aSessOps Γ (GhostStT (ℓ := ℓ) (Pt := Pt)))
    (hngS : noGrowE sE = true) (hngQ : noGrowE qE = true) (hngSt : noGrowE stE = true)
    (hngCs : noGrowE cs1E = true) (hngGh : noGrowE ghE = true)
    (hpre : ∀ ρ, P ρ →
      SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (sE.eval ρ) ∧
      RawSnapsWF (sE.eval ρ).2.2.2 ∧
      SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp capCr fig8CapNat) (stE.eval ρ) ∧
      SatE (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt)))
        ((5, ghostChainShp (natCap j)), (5, ghostChainShp (natCap j))) (cs1E.eval ρ) ∧
      GhostSnapWF (ghE.eval ρ) ∧
      SatE (GhostStT (ℓ := ℓ) (Pt := Pt)) (2 ^ 25, 2 ^ 25) (ghE.eval ρ)) :
    let kept'E := if usePSet then pSet (scKept sE) qE (keptOfStAtomicE stE)
      else .ite qE (.pair (.fst (scKept sE)) (keptOfStAtomicE stE))
        (.pair (keptOfStAtomicE stE) (.snd (scKept sE)))
    let epE := if usePSet then pGet (mEpoch (ssMir (scBase sE))) qE
      else .ite qE (.snd (mEpoch (ssMir (scBase sE)))) (.fst (mEpoch (ssMir (scBase sE))))
    SOKw A (WD16 (by omega) qc) P (lReE (by omega)
      (scMk (ssMk (mAfterCorrFastE q (ssMir (scBase sE)) qE) (ssPq (scBase sE)) (ssPn (scBase sE))
          (ssUnackA (scBase sE)) (ssHonest (scBase sE)) cs1E (ssAmb (scBase sE))
          (ssStopped (scBase sE)))
        kept'E (scSent sE)
        (.cons (.pair qE (.pair epE ghE)) (scSnaps sE))))
      (fun _ s' => SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) s' ∧ RawSnapsWF s'.2.2.2) 0 := by
  intro kept'E epE
  have hncStep : natCap j ≤ natCap (j + 1) := Nat.le_of_succ_le natCap_step_le
  have hlcStep : listCap q j + q + 1 ≤ listCap q (j + 1) := listCap_step_le
  have hlcLt64 : listCap q (j + 1) < 2 ^ 64 := listCap_succ_lt64 hq32 hj
  have hngKept : noGrowE kept'E = true := by
    cases usePSet <;> simp only [kept'E, ↓reduceIte, Bool.false_eq_true, pSet, scKept,
      keptOfStAtomicE, f8VR, eLet, Expr.v0, noGrowE, hngS, hngQ, hngSt, Bool.and_self]
  have hngEp : noGrowE epE = true := by
    cases usePSet <;> simp only [epE, ↓reduceIte, Bool.false_eq_true, pGet, mEpoch, ssMir,
      scBase, Expr.v0, noGrowE, hngS, hngQ, Bool.and_self]
  have hno : noOpE (scMk (ssMk (mAfterCorrFastE q (ssMir (scBase sE)) qE) (ssPq (scBase sE))
      (ssPn (scBase sE)) (ssUnackA (scBase sE)) (ssHonest (scBase sE)) cs1E
      (ssAmb (scBase sE)) (ssStopped (scBase sE))) kept'E (scSent sE)
      (.cons (.pair qE (.pair epE ghE)) (scSnaps sE))) = true := by
    have hmNo : noOpE (mAfterCorrFastE q (ssMir (scBase sE)) qE) = true := by
      simp only [mAfterCorrFastE, compTblOfListE, compTblEmptyE, compTblInsertE, compTblGetE,
        mLeakE, mMk, mB, mWin, mEpoch, mIdx, mTL, mTrans, mChall, mComp, mMaxAcc, mLeaks, mCorrs,
        pGet, pSet, maxN, maxOptE, leN, boolEq, otherE, posSender, posEpoch, posIdx, srecPos,
        ssMir, scBase, eLet, Expr.v0, Expr.v1, Expr.v2, noOpE, noOpE_of_noGrowE _ hngS,
        noOpE_of_noGrowE _ hngQ, Bool.and_self]
    simp only [scMk, ssMk, noOpE, hmNo, noOpE_of_noGrowE _ hngKept, noOpE_of_noGrowE _ hngEp,
      noOpE_of_noGrowE _ hngQ, noOpE_of_noGrowE _ hngCs, noOpE_of_noGrowE _ hngGh, Bool.and_self]
    simp only [ssPq, ssPn, ssUnackA, ssHonest, ssAmb, ssStopped, scSent, scSnaps, scBase,
      noOpE, noOpE_of_noGrowE _ hngS, Bool.and_self]
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hno)]
  refine SessOK.ret A _ (fun ρ hp _ => ?_) (fun ρ hp _ => ?_)
    (fun ρ _ _ => le_of_eq (exprWork_of_noOpE _ _ hno ρ))
  · obtain ⟨hsJ, -, -, -, -, -⟩ := hpre ρ hp
    have hsnapsL : Fits w ((sE.eval ρ).2.2.2.length + 1) := by
      have : (sE.eval ρ).2.2.2.length ≤ listCap q j := hsJ.2.2.2.1; sess_work_arith
    have hfS := exprFitsW_of_noGrowE w sEnc sE hngS ρ
    have hfQ := exprFitsW_of_noGrowE w sEnc qE hngQ ρ
    refine ⟨⟨mAfterCorrFastE_fitsW hw64 hq32 hj _ _ ρ hfS hfQ hsJ.1.1,
        hfS, hfS, hfS, hfS, exprFitsW_of_noGrowE w sEnc cs1E hngCs ρ, hfS, hfS⟩,
      exprFitsW_of_noGrowE w sEnc kept'E hngKept ρ, hfS,
      ⟨⟨hfQ, ⟨exprFitsW_of_noGrowE w sEnc epE hngEp ρ,
        exprFitsW_of_noGrowE w sEnc ghE hngGh ρ⟩⟩, hfS, hsnapsL⟩⟩
  · obtain ⟨hsJ, hraw, hf8Sat, hcsSat, hghWF, hghSat⟩ := hpre ρ hp
    have hfull1 := sat_simFullShp_succ_of_simFullShpAmb (sat_simFullShpAmb_of_simFullShp hsJ)
    have hmirOut := mAfterCorrFastE_sat (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) (ssMir (scBase sE)) qE ρ hsJ.1.1 hfull1.1.1
    have hchLe : Shp.Le (ghostChainT ℓ Pt) (ghostChainShp (natCap j))
        (ghostChainShp (natCap (j + 1))) := ⟨⟨le_rfl, le_rfl⟩, hncStep, hncStep, le_rfl, hncStep⟩
    have hkeptNew := keptOfSt_corr_sat (j := j) hCapCr (stE.eval ρ) hf8Sat
    have hkeptPair : SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt))
        (keptShp q (j + 1), keptShp q (j + 1)) (kept'E.eval ρ) := by
      cases usePSet <;> (
        simp only [kept'E, ↓reduceIte, Bool.false_eq_true, pSet, scKept, keptOfStAtomicE, f8VR,
          eLet, Expr.eval, Expr.v0, Env.get_cons_zero]
        exact prop_ite_swap ⟨hfull1.2.1.1, hkeptNew⟩ ⟨hkeptNew, hfull1.2.1.2⟩ _)
    have hepEval : epE.eval ρ =
        if qE.eval ρ = true then (sE.eval ρ).1.1.2.2.1.2 else (sE.eval ρ).1.1.2.2.1.1 := by
      cases usePSet <;> (
        simp only [epE, ↓reduceIte, Bool.false_eq_true, pGet, mEpoch, ssMir,
          scBase, Expr.eval, Expr.v0, Env.get_cons_zero]
        try rfl)
    have hsnapsSat : SatE (.list (snapT ℓ Pt))
        (listCap q (j + 1), ((), (natCap (j + 1), (2 ^ 25, 2 ^ 25))))
        ((qE.eval ρ, (epE.eval ρ, ghE.eval ρ)) :: (sE.eval ρ).2.2.2) := by
      have hsn0 : (sE.eval ρ).2.2.2.length ≤ listCap q j := hsJ.2.2.2.1
      refine ⟨by simp only [List.length_cons]; omega, fun sn hsn => ?_⟩
      rcases List.mem_cons.mp hsn with rfl | hm
      · rw [hepEval]; exact ⟨trivial, prop_ite_swap hfull1.1.1.2.2.1.2 hfull1.1.1.2.2.1.1 _, hghSat⟩
      · exact hfull1.2.2.2.2 sn hm
    dsimp only [scMk, ssMk, ssPq, ssPn, ssUnackA, ssHonest, ssAmb, ssStopped, scSent, scSnaps,
      mEpoch, ssMir, scBase, Expr.eval]
    exact ⟨⟨⟨hmirOut, hfull1.1.2.1, hfull1.1.2.2.1, hfull1.1.2.2.2.1, hfull1.1.2.2.2.2.1,
        ⟨⟨hcsSat.1.1, fun c hc => sat_mono sEnc _ _ _ c hchLe (hcsSat.1.2 c hc)⟩,
         ⟨hcsSat.2.1, fun c hc => sat_mono sEnc _ _ _ c hchLe (hcsSat.2.2 c hc)⟩⟩,
        hfull1.1.2.2.2.2.2.2.1, hfull1.1.2.2.2.2.2.2.2⟩,
      hkeptPair, hfull1.2.2.1, hsnapsSat⟩,
      fun sn hsn => (List.mem_cons.mp hsn).elim (fun h => h ▸ hghWF) (hraw sn)⟩

/-- Target-polymorphic `SessOK` for the post-send `simFullT` update. -/
theorem scPostSendFull_poly_sessOK {q j Bkept : ℕ}
    (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (sCE : Expr aSessOps Γ (simFullT ℓ Pt)) (s1E : Expr aSessOps Γ (simMirT ℓ Pt))
    (qBE : Expr aSessOps Γ .bool) (m0E : Expr aSessOps Γ PlainT) (chBE : Expr aSessOps Γ .bool)
    (pq'E : Expr aSessOps Γ (B 32)) (pnE : Expr aSessOps Γ U32)
    (cVE : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))) (wE : Expr aSessOps Γ (B 32))
    (keptValE : Expr aSessOps Γ (keptT ℓ Pt))
    (sC1 : Expr aSessOps (fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ) (simFullT ℓ Pt))
    (sC2 : Expr aSessOps (fsSendStT (ℓ := ℓ) (Pt := Pt) :: fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ)
      (simFullT ℓ Pt))
    (c2 : Expr aSessOps (fsSendStT (ℓ := ℓ) (Pt := Pt) :: fig8StT (ℓ := ℓ) (Pt := Pt) :: Γ)
      (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hng0 : noGrowE sCE = true ∧ noGrowE s1E = true ∧ noGrowE qBE = true ∧ noGrowE m0E = true ∧
      noGrowE chBE = true ∧ noGrowE pq'E = true ∧ noGrowE pnE = true ∧ noGrowE cVE = true ∧
      noGrowE wE = true)
    (hng1 : noGrowE sC1 = true ∧ noGrowE sC2 = true ∧ noGrowE c2 = true)
    (hEq1 : ∀ st ρ, sC1.eval (.cons st ρ) = sCE.eval ρ)
    (hEq2 : ∀ vs st ρ, sC2.eval (.cons vs (.cons st ρ)) = sCE.eval ρ ∧
      c2.eval (.cons vs (.cons st ρ)) = cVE.eval ρ)
    (hpre : ∀ ρ, P ρ →
      SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (sCE.eval ρ) ∧
      RawSnapsWF (sCE.eval ρ).2.2.2 ∧
      SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) (s1E.eval ρ) ∧
      SatE PlainT (ℓ / 32 + 1, 8 * ℓ) (m0E.eval ρ) ∧
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (pq'E.eval ρ) ∧
      SatE U32 (1, 32) (pnE.eval ρ) ∧
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (cVE.eval ρ) ∧
      SatE (B 32) (honestBytesShp ℓ) (wE.eval ρ))
    (hkeptVal : SOKw A (WD16 (by omega) qc) P (lReE (by omega) keptValE)
      (fun _ k => SatE (keptT ℓ Pt) (keptShp q (j + 1)) k) Bkept) :
    let posE := Expr.pair qBE (.pair (pGet (mEpoch s1E) qBE) (.add (pGet (mIdx s1E) qBE) (.nat 1)))
    let base' := ssMk (mRecordE s1E qBE (.pair posE (.pair m0E wE)) chBE)
      (pSet (ssPq (scBase sCE)) qBE pq'E) (pSet (ssPn (scBase sCE)) qBE pnE)
      (ssUnackA (scBase sCE)) (.cons (.pair wE cVE) (ssHonest (scBase sCE)))
      (ssChains (scBase sCE)) (ssAmb (scBase sCE)) (ssStopped (scBase sCE))
    let sent' : Expr aSessOps Γ (.list (sentEntryT ℓ Pt)) :=
      .caseOpt (.fst (pGet (scKept sCE) qBE)) (scSent sCE)
        (.ite (sendsInE (f8Id .v0) (.add (f8Tcur .v0) (.nat 1))) (scSent sC1)
          (.caseOpt (f8VS .v0) (scSent sC1) (.cons (.pair c2 .v0) (scSent sC2))))
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (scMk base' (pSet (scKept sCE) qBE keptValE) sent' (scSnaps sCE)))
      (fun _ s' => SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) s' ∧ RawSnapsWF s'.2.2.2)
      Bkept := by
  intro posE base' sent'
  have hlcStep : listCap q j + 1 ≤ listCap q (j + 1) := by have := @listCap_step_le q j; omega
  have hlcLt64 : listCap q (j + 1) < 2 ^ 64 := listCap_succ_lt64 hq32 hj
  obtain ⟨hngS, hngS1, hngQ, hngM, hngCh, hngPq, hngPn, hngC, hngW⟩ := hng0
  obtain ⟨hngS1', hngS2', hngC2'⟩ := hng1
  have hMir' := mRecordE_poly_sessOK (q := q) (j := j) (A := A) (qc := qc) hw64 hq32 hj (P := P)
    s1E qBE m0E wE chBE hngS1 hngQ hngM hngW hngCh fun ρ hp =>
      let h := hpre ρ hp; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2⟩
  have hTailNo : noOpE (.pair (pSet (ssPq (scBase sCE)) qBE pq'E)
      (.pair (pSet (ssPn (scBase sCE)) qBE pnE) (.pair (ssUnackA (scBase sCE))
        (.pair (.cons (.pair wE cVE) (ssHonest (scBase sCE)))
          (.pair (ssChains (scBase sCE)) (.pair (ssAmb (scBase sCE)) (ssStopped (scBase sCE)))))))) = true := by
    simp only [pSet, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, scBase,
      Expr.v0, noOpE, noOpE_of_noGrowE _ hngS, noOpE_of_noGrowE _ hngQ, noOpE_of_noGrowE _ hngPq,
      noOpE_of_noGrowE _ hngPn, noOpE_of_noGrowE _ hngW, noOpE_of_noGrowE _ hngC, Bool.and_self]
  have hBaseTail : SOKw A (WD16 (by omega) qc) P (lReE (by omega)
      (.pair (pSet (ssPq (scBase sCE)) qBE pq'E) (.pair (pSet (ssPn (scBase sCE)) qBE pnE)
        (.pair (ssUnackA (scBase sCE)) (.pair (.cons (.pair wE cVE) (ssHonest (scBase sCE)))
          (.pair (ssChains (scBase sCE)) (.pair (ssAmb (scBase sCE)) (ssStopped (scBase sCE)))))))))
      (fun _ r => SatE _ (simBaseShp ℓ q (j + 1)).2 r) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hTailNo)]
    refine SessOK.ret A _ (fun ρ hp _ => ?_) (fun ρ hp _ => ?_)
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpE _ _ hTailNo ρ))
    · have hhonL : Fits w ((sCE.eval ρ).1.2.2.2.2.1.length + 1) := by
        have : (sCE.eval ρ).1.2.2.2.2.1.length ≤ listCap q j := (hpre ρ hp).1.1.2.2.2.2.1.1
        sess_work_arith
      have hfS := exprFitsW_of_noGrowE w sEnc sCE hngS ρ
      exact ⟨exprFitsW_of_noGrowE w sEnc _ (by
          simp only [pSet, ssPq, scBase, Expr.v0, noGrowE, hngS, hngQ, hngPq, Bool.and_self]) ρ,
        exprFitsW_of_noGrowE w sEnc _ (by
          simp only [pSet, ssPn, scBase, Expr.v0, noGrowE, hngS, hngQ, hngPn, Bool.and_self]) ρ,
        hfS, ⟨⟨exprFitsW_of_noGrowE w sEnc wE hngW ρ, exprFitsW_of_noGrowE w sEnc cVE hngC ρ⟩,
          hfS, hhonL⟩, hfS, hfS, hfS⟩
    · obtain ⟨hsC, -, -, -, hpq, hpn, hcV, hwV⟩ := hpre ρ hp
      have hsCUp := sat_simFullShp_succ_of_simFullShpAmb (sat_simFullShpAmb_of_simFullShp hsC)
      dsimp only [scBase, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, pSet, eLet,
        Expr.eval, Expr.v0, Env.get_cons_zero]
      exact ⟨prop_ite_swap ⟨hsCUp.1.2.1.1, hpq⟩ ⟨hpq, hsCUp.1.2.1.2⟩ _,
        prop_ite_swap ⟨hsCUp.1.2.2.1.1, hpn⟩ ⟨hpn, hsCUp.1.2.2.1.2⟩ _, trivial,
        ⟨(Nat.add_le_add_right hsC.1.2.2.2.2.1.1 1).trans hlcStep,
          fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ ⟨hwV, hcV⟩) (hsCUp.1.2.2.2.2.1.2 e)⟩,
        hsCUp.1.2.2.2.2.2.1, hsCUp.1.2.2.2.2.2.2.1, trivial⟩
  have hKept' := pSet_poly_sessOK hw64 A qc (P := P) (mE := scKept sCE) (bE := qBE)
    (ng _ hngS fun ρ hp _ => (sat_simFullShp_succ_of_simFullShpAmb (sat_simFullShpAmb_of_simFullShp (hpre ρ hp).1)).2.1)
    (ngT _ hngQ) hkeptVal
  have hSent' := sentPostSend_poly_sessOK (q := q) (j := j) (A := A) (qc := qc) hw64 hq32 hj
    (P := P) sCE qBE sC1 sC2 c2 hngS hngQ hngS1' hngS2' hngC2' hEq1 (fun vs st ρ => (hEq2 vs st ρ).1)
    fun ρ hp => ⟨(hpre ρ hp).1, fun vs st => by rw [(hEq2 vs st ρ).2]; exact (hpre ρ hp).2.2.2.2.2.2.1⟩
  have hSnaps' := ng (A := A) (qc := qc) (P := P) (scSnaps sCE) hngS
    (Q := fun _ sn => SatE (.list (snapT ℓ Pt)) (listCap q (j + 1), ((), (natCap (j + 1), (2 ^ 25, 2 ^ 25)))) sn ∧
      RawSnapsWF sn) fun ρ hp _ =>
    ⟨(sat_simFullShp_succ_of_simFullShpAmb (sat_simFullShpAmb_of_simFullShp (hpre ρ hp).1)).2.2.2, (hpre ρ hp).2.1⟩
  exact (liftSessReE_pair_sessOK (liftSessReE_pair_sessOK hMir' hBaseTail)
    (liftSessReE_pair_sessOK hKept' (liftSessReE_pair_sessOK hSent' hSnaps'))).conseq
    (fun _ h => h) (fun _ _ _ ⟨hb, hk, hs, hsn, hwf⟩ => ⟨⟨hb, hk, hs, hsn⟩, hwf⟩) (by omega)

/-! ## §3. Shared Target-Polymorphic Receive Primitives -/

/-- Target-polymorphic `SessOK` for `honestFindE` (`simFullT`) and `fwdHonestCE` (`simBaseT`). -/
theorem honestFindBase_poly_sessOK {j W_cap : ℕ} (useSenderOf : Bool := false)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (reSampI sBaseI (sReFn (by omega)))} {qc : QueryCode sBaseI}
    (L : ℕ) (hL : Fits w L) (hWio : Fits w (100 * W_cap + 2 ^ 30))
    {Γ : List (Ty sSig)} {τ : Ty sSig} {P : Env Γ → Prop} {Qs : Env Γ → τ.denote → Prop}
    {sE : Expr aSessOps Γ τ} {qBE : Expr aSessOps Γ .bool}
    {wE : Expr aSessOps Γ (B 32)} {Bs Bq Bw : ℕ}
    (getHon : Expr aSessOps (Ty.prod τ (.prod .bool (B 32)) :: Γ)
      (.list (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt)))))
    (hngHon : noGrowE getHon = true)
    (hs : SOKw A (WD16 (by omega) qc) P (lReE (by omega) sE) Qs Bs)
    (hqP : SOKw A (WD16 (by omega) qc) P (lReE (by omega) qBE) (fun _ _ => True) Bq)
    (hw : SOKw A (WD16 (by omega) qc) P (lReE (by omega) wE) (fun _ wv => wv.length ≤ W_cap) Bw)
    (hHonSat : ∀ ρ s b wv, P ρ → Qs ρ s →
      ∀ p ∈ getHon.eval (.cons (t := Ty.prod τ (.prod .bool (B 32))) (s, (b, wv)) ρ),
        SatE (.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt)))
          (honestBytesShp ℓ, honestFig8CtShp ℓ (natCap j)) p) :
    let tTop := Ty.prod τ (.prod .bool (B 32))
    let bTerm : Expr aSessOps (Ty.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: tTop :: Γ) .bool :=
      if useSenderOf then senderOfE (.fst (.fst (.snd .v0)))
      else .eqN (.modK 2 (.fst (.fst (.snd .v0)))) (.nat 0)
    let predE : Expr aSessOps (Ty.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: tTop :: Γ) .bool :=
      .and (sOpPure (.bytesEq 32 32) (.pair (.fst .v0) (.snd (.snd .v1))))
        (boolEq bTerm (.not (.fst (.snd .v1))))
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (eLet (.pair sE (.pair qBE wE))
        (.caseOpt (.findB L getHon predE) .none (.some (.snd .v0)))))
      (fun _ c? => ∀ c, c? = some c →
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)
      (Bs + Bq + Bw + L * (150 * ℓ + 2 ^ 27)) := by
  intro tTop bTerm predE
  have hw0 : 0 < w := by omega
  let hPairT := Ty.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))
  let hPairShp : Shp hPairT := (honestBytesShp ℓ, honestFig8CtShp ℓ (natCap j))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ Qs (envTl ρ₁) (envHd ρ₁).1 ∧ True ∧ (envHd ρ₁).2.2.length ≤ W_cap
  have hlst := ng (A := A) (qc := qc) (P := P1) getHon hngHon
    (Q := fun _ (xs : List hPairT.denote) => (xs.take L).length ≤ L ∧ ∀ p ∈ xs.take L, SatE hPairT hPairShp p)
    fun ρ₁ hp₁ _ => by
      rcases ρ₁ with _ | ⟨⟨s0, b0, wv⟩, ρ₀⟩
      exact ⟨List.length_take_le L _, fun p hp => hHonSat ρ₀ s0 b0 wv hp₁.1 hp₁.2.1 p (List.mem_of_mem_take hp)⟩
  have hpred : SOKw A (WD16 hw0 qc)
      (fun ρ₂ : Env (hPairT :: tTop :: Γ) => P1 (envTl ρ₂) ∧ SatE hPairT hPairShp (envHd ρ₂))
      (lReE hw0 predE) (fun _ _ => True) (150 * ℓ + 2 ^ 27) := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (by cases useSenderOf <;> rfl)]
    refine SessOK.ret A _ (fun ρ₂ hp₂ _ => ?_) (fun _ _ _ => trivial) (fun ρ₂ hp₂ _ => ?_)
    · rcases ρ₂ with _ | ⟨⟨hw0', c0⟩, _ | ⟨⟨s0, qB0, wv⟩, ρTail⟩⟩
      have h2fit : Fits w 2 := fits64 hw64 (by norm_num)
      refine ⟨⟨⟨trivial, trivial⟩, trivial,
        bytesEq_honest_ioFits Pt hw192 hℓ hWio (len_le_of_sat_bytes32 hp₂.2.1) hp₂.1.2.2.2⟩, ?_⟩
      cases useSenderOf <;> (
        dsimp only [bTerm, ↓reduceIte, Bool.false_eq_true, senderOfE, boolEq, exprFitsW]
        exact ⟨⟨⟨h2fit, trivial⟩, fits_mono (by omega) h2fit⟩, ite_prop_both trivial trivial⟩)
    · rcases ρ₂ with _ | ⟨⟨hw0', c0⟩, _ | ⟨⟨s0, qB0, wv⟩, ρTail⟩⟩
      let bEqE : Expr aSessOps (hPairT :: tTop :: Γ) .bool := boolEq bTerm (.not (.fst (.snd .v1)))
      have h0 : exprWork (WD16 hw0 qc).f bEqE
          (.cons (t := hPairT) (hw0', c0) (.cons (t := tTop) (s0, (qB0, wv)) ρTail)) = 0 :=
        exprWork_of_noOpE _ bEqE (by cases useSenderOf <;> rfl) _
      change ((0 + 0) + (WD16 hw0 qc).f (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (hw0', wv)) +
        exprWork (WD16 hw0 qc).f bEqE (.cons (t := hPairT) (hw0', c0) (.cons (t := tTop) (s0, (qB0, wv)) ρTail)) ≤
        150 * ℓ + 2 ^ 27
      rw [h0, Nat.add_zero, Nat.zero_add]
      exact bytesEq_honest_work_le hw64 qc (len_le_of_sat_bytes32 hp₂.2.1)
  have hmap := liftSessReE_caseOpt_sessOK (t := .opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (Qa := fun _ p => SatE hPairT hPairShp p)
    (Q := fun (_ : Env (tTop :: Γ)) (c? : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) => ∀ c, c? = some c →
      SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)
    ((liftSessReE_findB_sessOK L L hL hlst hpred).conseq
      (Q' := fun _ (res : Option hPairT.denote) => ∀ p, res = some p → SatE hPairT hPairShp p)
      (fun _ h => h) (fun _ _ _ h p hp => (h p hp).1) (by rw [Nat.zero_add]))
    (ng (I := I) (A := A) (qc := qc) (P := P1)
      (Q := fun _ (c? : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) => ∀ c, c? = some c →
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)
      .none rfl fun _ _ _ _ h => by simp only [Expr.eval] at h; cases h)
    (ng (I := I) (A := A) (qc := qc)
      (P := fun ρ₂ : Env (hPairT :: tTop :: Γ) => P1 (envTl ρ₂) ∧ SatE hPairT hPairShp (envHd ρ₂))
      (Q := fun _ (c? : Option (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote) => ∀ c, c? = some c →
        SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)
      (.some (.snd .v0)) rfl fun ρ₂ hp₂ _ c hc => by simp only [Expr.eval, eval_v0] at hc; cases hc; exact hp₂.2.2)
  exact (liftSessReE_letE_sessOK
    (Qb := fun (_ : Env Γ) (c? : (Ty.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))).denote) =>
      ∀ c, c? = some c → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap j)) c)
    (liftSessReE_pair_sessOK hs (liftSessReE_pair_sessOK hqP hw)) hmap) <~ (by omega)

/-- Target-polymorphic `SessOK` for `fwdMkCE` (`≤ Bh + Bt + BT + Blct + 16000`). -/
theorem mkCBase_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {A : AnsPred (reSampI sBaseI (sReFn (by omega)))} {qc : QueryCode sBaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {Qc : Env Γ → (fig8CtT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {Qt : Env Γ → ℕ → Prop} {QT : Env Γ → Option Pt → Prop}
    {Qlct : Env Γ → (lctT (ℓ := ℓ) (Pt := Pt)).denote → Prop}
    {honestCE : Expr aSessOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
    {tE : Expr aSessOps Γ .nat} {T?E : Expr aSessOps Γ (.opt PtT)}
    {lctE : Expr aSessOps Γ (lctT (ℓ := ℓ) (Pt := Pt))}
    {Bh Bt BT Blct : ℕ}
    (hhon : SOKw A (WD16 (by omega) qc) P (lReE (by omega) honestCE)
      (fun ρ c? => ∀ c, c? = some c → Qc ρ c) Bh)
    (ht : SOKw A (WD16 (by omega) qc) P (lReE (by omega) tE) Qt Bt)
    (hT : SOKw A (WD16 (by omega) qc) P (lReE (by omega) T?E) QT BT)
    (hlct : SOKw A (WD16 (by omega) qc) P (lReE (by omega) lctE) Qlct Blct)
    (hmk : ∀ ρ t T? lct, P ρ → Qt ρ t → QT ρ T? → Qlct ρ lct → Qc ρ ((t, T?), lct)) :
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (eLet (.pair honestCE (.pair tE (.pair T?E lctE)))
        (.caseOpt (.fst .v0)
          (.pair (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))) (.snd (.snd (.snd .v0))))
          (.ite (lctSaltEqOfLctAtomicE .v0 (.snd (.snd (.snd .v1)))) .v0
            (.pair (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))) (.snd (.snd (.snd .v1))))))))
      Qc (Bh + Bt + BT + Blct + 16000) := by
  let tTop := Ty.prod (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (.prod .nat (.prod (.opt PtT) (lctT (ℓ := ℓ) (Pt := Pt))))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (∀ c, (envHd ρ₁).1 = some c → Qc (envTl ρ₁) c) ∧
      Qt (envTl ρ₁) (envHd ρ₁).2.1 ∧ QT (envTl ρ₁) (envHd ρ₁).2.2.1 ∧ Qlct (envTl ρ₁) (envHd ρ₁).2.2.2
  let P2 : Env (fig8CtT (ℓ := ℓ) (Pt := Pt) :: tTop :: Γ) → Prop := fun ρ₂ =>
    P1 (envTl ρ₂) ∧ Qc (envTl (envTl ρ₂)) (envHd ρ₂)
  have hsalt := (lctSaltEqOfLctAtomicE_poly_sessOK (I := I) (A := A) (qc := qc) hw64 hw192
    (ngT (P := P2) .v0) (ngT (P := P2) (.snd (.snd (.snd .v1))))) <~T (by omega : _ ≤ 16000)
  have hsome := (liftSessReE_ite_sessOK hsalt
    (ng (Q := fun ρ₂ c' => Qc (envTl (envTl ρ₂)) c') .v0 rfl fun ρ₂ hp₂ _ => by simp only [eval_v0]; exact hp₂.2)
    (ng (Q := fun ρ₂ c' => Qc (envTl (envTl ρ₂)) c')
      (.pair (.pair (.fst (.snd .v1)) (.fst (.snd (.snd .v1)))) (.snd (.snd (.snd .v1)))) rfl fun ρ₂ hp₂ _ => by
        simp only [Expr.eval, eval_v1]; exact hmk _ _ _ _ hp₂.1.1 hp₂.1.2.2.1 hp₂.1.2.2.2.1 hp₂.1.2.2.2.2)) <~
    (by omega : _ ≤ 16000)
  have hcase := (liftSessReE_caseOpt_sessOK (Q := fun (ρ₁ : Env (tTop :: Γ)) c' => Qc (envTl ρ₁) c')
    (ng (P := P1) (.fst .v0) rfl fun ρ₁ hp₁ _ => by simp only [Expr.eval, eval_v0]; exact hp₁.2.1)
    (ng (.pair (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))) (.snd (.snd (.snd .v0)))) rfl
      (fun ρ₁ hp₁ _ => by simp only [Expr.eval, eval_v0]; exact hmk _ _ _ _ hp₁.1 hp₁.2.2.1 hp₁.2.2.2.1 hp₁.2.2.2.2) <~
      Nat.zero_le 16000) hsome) <~ (by omega : _ ≤ 16000)
  exact (liftSessReE_letE_sessOK (Qb := Qc)
    (liftSessReE_pair_sessOK hhon (liftSessReE_pair_sessOK ht (liftSessReE_pair_sessOK hT hlct)))
    hcase) <~ (by omega)

/-- Target-polymorphic `SessOK` for `orElseOpt` (`caseOpt x y (.some .v0)`). -/
theorem orElseOpt_poly_sessOK {hw0 : 0 < w}
    {A : AnsPred (reSampI sBaseI (sReFn hw0))} {WD : SiteD aSessOps (reSampI sBaseI (sReFn hw0))}
    {Γ : List (Ty sSig)} {α : Ty sSig} {P : Env Γ → Prop}
    {x y : Expr aSessOps Γ (.opt α)} {Qx : Env Γ → α.denote → Prop} {Bx By : ℕ}
    (hx : SOKw A WD P (lReE hw0 x) (fun ρ ox => ∀ v, ox = some v → Qx ρ v) Bx)
    (hy : SOKw A WD P (lReE hw0 y) (fun ρ oy => ∀ v, oy = some v → Qx ρ v) By) :
    SOKw A WD P (lReE hw0 (.caseOpt x y (.some .v0)))
      (fun ρ oz => ∀ v, oz = some v → Qx ρ v) (Bx + By) :=
  liftSessReE_caseOpt_sessOK (Q := fun (ρ : Env Γ) oz => ∀ v, oz = some v → Qx ρ v) hx hy
    ((noGrow_sessOK (.some .v0) rfl fun ρ' hp' _ v hv => by
      simp only [Expr.eval, eval_v0] at hv; cases hv; exact hp'.2) <~ (Nat.zero_le By))

/-- Target-polymorphic `SessOK` for `recvNewSaltEqE` / `fwdSaltEqE` (`≤ Bh + Bl + 16000`). -/
theorem saltEqCore_poly_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {A : AnsPred (reSampI sBaseI (sReFn (by omega)))} {qc : QueryCode sBaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {honestCE : Expr aSessOps Γ (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)))}
    {lctE : Expr aSessOps Γ (lctT (ℓ := ℓ) (Pt := Pt))} {Bh Bl : ℕ}
    (hhon : SOKw A (WD16 (by omega) qc) P (lReE (by omega) honestCE) (fun _ _ => True) Bh)
    (hlct : SOKw A (WD16 (by omega) qc) P (lReE (by omega) lctE) (fun _ _ => True) Bl) :
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (eLet (.pair honestCE lctE)
        (.caseOpt (.fst .v0) (.bool false) (lctSaltEqOfLctAtomicE .v0 (.snd .v1)))))
      (fun _ _ => True) (Bh + Bl + 16000) :=
  (liftSessReE_letE_sessOK (t := .bool) (Qb := fun _ _ => True)
    (liftSessReE_pair_sessOK hhon hlct)
    (liftSessReE_caseOpt_sessOK (t := .bool) (Q := fun _ _ => True)
      (ng (.fst .v0) rfl fun _ _ _ _ _ => trivial)
      (ngT (.bool false) <~ Nat.zero_le 16000)
      ((lctSaltEqOfLctAtomicE_poly_sessOK hw64 hw192 (ngT .v0) (ngT (.snd .v1))) <~T (by omega : _ ≤ 16000))))
    <~ (by omega)

/-- Target-polymorphic `0`-work `SessOK` for `recvNewSCAmbE` (`useAmbLet := false`) and
`fwdScAmbE` (`useAmbLet := true`). -/
theorem scAmbCore_poly_sessOK {q j : ℕ} (useAmbLet : Bool := false)
    (hw64 : 64 ≤ w) (hncFit : Fits w (natCap (j + 1)))
    {A : AnsPred (reSampI sBaseI (sReFn (by omega)))} {qc : QueryCode sBaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {sCE : Expr aSessOps Γ (simFullT ℓ Pt)} {qBE : Expr aSessOps Γ .bool} {Bs Bq : ℕ}
    (hs : SOKw A (WD16 (by omega) qc) P (lReE (by omega) sCE)
      (fun _ sC => SatE (simFullT ℓ Pt) (simFullShp ℓ q j) sC ∧ RawSnapsWF sC.2.2.2) Bs)
    (hq : SOKw A (WD16 (by omega) qc) P (lReE (by omega) qBE) (fun _ _ => True) Bq) :
    let condE : Expr aSessOps (Ty.prod (simFullT ℓ Pt) .bool :: Γ) .bool :=
      if useAmbLet then
        eLet (.pair (scBase (.fst .v0)) (.snd .v0))
          (orE (mInWinE (ssMir (.fst .v0)) (.snd .v0))
            (.and (.not (.snd .v0)) (anyChainKeyNoneE (pGet (ssChains (.fst .v0)) (.snd .v0)))))
      else
        orE (mInWinE (ssMir (scBase (.fst .v0))) (.snd .v0))
          (.and (.not (.snd .v0)) (anyChainKeyNoneE (pGet (ssChains (scBase (.fst .v0))) (.snd .v0))))
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (eLet (.pair sCE qBE)
        (.ite condE (scSetBase (.fst .v0) (ssSetAmb (scBase (.fst .v0))
          (.add (ssAmb (scBase (.fst .v0))) (.nat 1)))) (.fst .v0))))
      (fun _ sC' => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC' ∧
        RawSnapsWF sC'.2.2.2)
      (Bs + Bq) := by
  intro condE
  have hw0 : 0 < w := by omega
  let tTop := Ty.prod (simFullT ℓ Pt) .bool
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ (SatE (simFullT ℓ Pt) (simFullShp ℓ q j) (envHd ρ₁).1 ∧
      RawSnapsWF (envHd ρ₁).1.2.2.2) ∧ True
  have hcond : SOKw A (WD16 hw0 qc) P1 (lReE hw0 condE) (fun _ _ => True) 0 := by
    cases useAmbLet
    · dsimp only [condE, ↓reduceIte, Bool.false_eq_true]
      exact (liftSessReE_orE_sessOK (mInWinE_sessOK hw64 (ngT _) (ngT _))
        (liftSessReE_and_sessOK (ngT _) (anyChainKeyNoneE_sessOK hw64 (ngT _)))) <~T le_rfl
    · dsimp only [condE, ↓reduceIte, eLet]
      exact (liftSessReE_letE_sessOK (Qb := fun _ _ => True) (ngT (P := P1) _)
        ((liftSessReE_orE_sessOK (mInWinE_sessOK hw64 (ngT _) (ngT _))
          (liftSessReE_and_sessOK (ngT _) (anyChainKeyNoneE_sessOK hw64 (ngT _)))) <~T le_rfl)) <~T (by omega)
  have hinc : SOKw A (WD16 hw0 qc) P1 (lReE hw0 (scSetBase (.fst .v0)
        (ssSetAmb (scBase (.fst .v0)) (.add (ssAmb (scBase (.fst .v0))) (.nat 1)))))
      (fun _ sC' => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC' ∧
        RawSnapsWF sC'.2.2.2) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A _ (fun ρ₁ hp₁ _ => ?_) (fun ρ₁ hp₁ _ => ?_) (fun _ _ _ => le_rfl)
    · rcases ρ₁ with _ | ⟨⟨sC, _⟩, _⟩
      have hfit1 : Fits w (sC.1.2.2.2.2.2.2.1 + 1) :=
        fits_mono ((Nat.add_le_add_right hp₁.2.1.1.1.2.2.2.2.2.2.1 1).trans natCap_step_le) hncFit
      dsimp only [scSetBase, ssSetAmb, ssMk, scMk, scBase, scKept, scSent, scSnaps, ssMir, ssPq,
        ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, eLet, Expr.v0, exprFitsW,
        Expr.eval, Env.get_cons_zero]
      exact ⟨⟨trivial, ⟨trivial, trivial, fits64 hw64 (by norm_num), hfit1⟩, trivial, trivial,
        trivial, trivial, trivial, trivial, trivial, trivial⟩, trivial, trivial, trivial, trivial⟩
    · rcases ρ₁ with _ | ⟨⟨sC, _⟩, _⟩; have hs0 := hp₁.2.1.1
      dsimp only [scSetBase, ssSetAmb, ssMk, scMk, scBase, scKept, scSent, scSnaps, ssMir, ssPq,
        ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped, eLet, Expr.v0, Expr.eval,
        Env.get_cons_zero]
      exact ⟨⟨⟨hs0.1.1, hs0.1.2.1, hs0.1.2.2.1, hs0.1.2.2.2.1, hs0.1.2.2.2.2.1, hs0.1.2.2.2.2.2.1,
        (Nat.add_le_add_right hs0.1.2.2.2.2.2.2.1 1).trans natCap_step_le, hs0.1.2.2.2.2.2.2.2⟩,
        hs0.2⟩, hp₁.2.1.2⟩
  exact (liftSessReE_letE_sessOK
    (Qb := fun _ sC' => SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) sC' ∧ RawSnapsWF sC'.2.2.2)
    (liftSessReE_pair_sessOK hs hq)
    (liftSessReE_ite_sessOK hcond hinc (ng (.fst .v0) rfl fun ρ₁ hp₁ _ => by
      simp only [Expr.eval, eval_v0]; exact ⟨sat_simFullShpAmb_of_simFullShp hp₁.2.1.1, hp₁.2.1.2⟩))) <~ (by omega)

/-- Target-polymorphic `0`-work `SessOK` for `recvNewRangeBadE` / `fwdNewGuardRejectE`. -/
theorem rangeBadCore_poly_sessOK (hw64 : 64 ≤ w)
    {A : AnsPred (reSampI sBaseI (sReFn (by omega)))} {qc : QueryCode sBaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (sMirE : Expr aSessOps Γ (simMirT ℓ Pt)) (qBE : Expr aSessOps Γ .bool)
    (iE : Expr aSessOps Γ .nat)
    (hngM : noGrowE sMirE = true) (hngQ : noGrowE qBE = true) (hngI : noGrowE iE = true) :
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (orE (orE (mInWinE sMirE qBE) (.lt (.nat 25000) (.sub iE (.nat 1))))
        (.not (.lt iE (.nat (2 ^ 32))))))
      (fun _ _ => True) 0 := by
  have hw0 : 0 < w := by omega
  have hnoI := noOpE_of_noGrowE iE hngI
  have hfitI := exprFitsW_of_noGrowE w sEnc iE hngI
  have hlt1 : SOKw A (WD16 hw0 qc) P (lReE hw0 (.lt (.nat 25000) (.sub iE (.nat 1)))) (fun _ _ => True) 0 := by
    have hno1 : noOpE (.lt (.nat 25000) (.sub iE (.nat 1))) = true := by dsimp only [noOpE]; simp [hnoI]
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hno1)]
    exact SessOK.ret A _ (fun ρ _ _ => ⟨fits64 hw64 (by norm_num), hfitI ρ, fits64 hw64 (by norm_num)⟩)
      (fun _ _ _ => trivial) (fun ρ _ _ => le_of_eq (exprWork_of_noOpE _ _ hno1 ρ))
  have hlt2 : SOKw A (WD16 hw0 qc) P (lReE hw0 (.not (.lt iE (.nat (2 ^ 32))))) (fun _ _ => True) 0 := by
    have hno2 : noOpE (.not (.lt iE (.nat (2 ^ 32)))) = true := by dsimp only [noOpE]; simp [hnoI]
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hno2)]
    exact SessOK.ret A _ (fun ρ _ _ => ⟨hfitI ρ, fits64 hw64 (by norm_num)⟩)
      (fun _ _ _ => trivial) (fun ρ _ _ => le_of_eq (exprWork_of_noOpE _ _ hno2 ρ))
  exact (liftSessReE_orE_sessOK (liftSessReE_orE_sessOK
    (mInWinE_sessOK hw64 (ngT sMirE hngM) (ngT qBE hngQ)) hlt1) hlt2) <~T (by omega)

/-- Target-polymorphic `SessOK` for `inTransitHonestE` (`simFullT`) and `fwdInTE` (`simBaseT`). -/
theorem inTransitHonestCore_poly_sessOK [Inhabited Pt] {q j W_cap : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
    (L : ℕ) (hL : Fits w L) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    {Γ : List (Ty sSig)} {τ : Ty sSig} {P : Env Γ → Prop} {Qs : Env Γ → τ.denote → Prop}
    {sE : Expr aSessOps Γ τ} {qBE : Expr aSessOps Γ .bool}
    {c'E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))} {Bs Bq Bc : ℕ}
    (getBase : Expr aSessOps (Ty.prod τ (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt))) :: Γ) (simBaseT ℓ Pt))
    (hngBase : noGrowE getBase = true)
    (hs : SOKw A (WD16 (by omega) qc) P (lReE (by omega) sE) Qs Bs)
    (hq : SOKw A (WD16 (by omega) qc) P (lReE (by omega) qBE) (fun _ _ => True) Bq)
    (hc : SOKw A (WD16 (by omega) qc) P (lReE (by omega) c'E)
      (fun _ c' => c'.2.2.1.1.length ≤ W_cap) Bc)
    (hBaseSat : ∀ ρ s b c', P ρ → Qs ρ s →
      SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1)))
        (getBase.eval (.cons (t := Ty.prod τ (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt)))) (s, (b, c')) ρ))) :
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (eLet (.pair sE (.pair qBE c'E))
        (.and (.anyB L (ssHonest getBase) (eqFig8CAtomicE (.snd .v0) (.snd (.snd .v1))))
          (.caseOpt (mInTransitE L (ssMir getBase) (.not (.fst (.snd .v0)))
            (toWireAtomicE (.snd (.snd .v0)))) (.bool false) (.bool true)))))
      (fun _ _ => True) (Bs + Bq + Bc + L * (300 * ℓ + 2 ^ 29) + 100 * W_cap + 2 ^ 20) := by
  let tTop := Ty.prod τ (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt)))
  let hPairT := Ty.prod (B 32) (fig8CtT (ℓ := ℓ) (Pt := Pt))
  let P1 : Env (tTop :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ Qs (envTl ρ₁) (envHd ρ₁).1 ∧ True ∧ (envHd ρ₁).2.2.2.2.1.1.length ≤ W_cap
  have hany := liftSessReE_anyB_sessOK L L hL
    (ng (P := P1) (ssHonest getBase) (by dsimp only [ssHonest, noGrowE]; exact hngBase)
      (Q := fun _ (xs : List hPairT.denote) =>
        (xs.take L).length ≤ L ∧ ∀ p ∈ xs.take L, p.2.2.2.1.1.length ≤ L_honest ℓ) fun ρ₁ hp₁ _ => by
        rcases ρ₁ with _ | ⟨⟨s0, b0, c0⟩, ρ₀⟩
        exact ⟨List.length_take_le L _, fun p hp =>
          len_le_of_sat_bytes32 ((hBaseSat ρ₀ s0 b0 c0 hp₁.1 hp₁.2.1).2.2.2.2.1.2 p (List.mem_of_mem_take hp)).2.2.2.1.1⟩)
    ((eqFig8CAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite W_cap (fits_w100 hWio)
      (P := fun ρ₂ : Env (hPairT :: tTop :: Γ) => P1 (envTl ρ₂) ∧ (envHd ρ₂).2.2.2.1.1.length ≤ L_honest ℓ)
      (c1 := .snd .v0) (c2 := .snd (.snd .v1))
      (ng _ rfl fun ρ₂ hp₂ _ => by simp only [Expr.eval, eval_v0]; exact hp₂.2)
      (ng _ rfl fun ρ₂ hp₂ _ => by simp only [Expr.eval, eval_v1]; exact hp₂.1.2.2.2)) <~T le_rfl)
  have htw := toWireAtomicE_wire_sessOK (I := I) (A := A) (qc := qc) hw64 hw192 W_cap hWio
    (P := P1) (cE := .snd (.snd .v0)) (ng _ rfl fun ρ₁ hp₁ _ => by simp only [Expr.eval, eval_v0]; exact hp₁.2.2.2)
  have hinTr := mInTransitE_sessOK (I := I) (A := A) (qc := qc) hw64 hw192 hℓ L q j (W_cap + 8)
    hL (fits_mono (by omega) hWio) (P := P1) (sE := ssMir getBase) (qE := .not (.fst (.snd .v0)))
    (wE := toWireAtomicE (.snd (.snd .v0))) (Qw := fun _ _ => True)
    (ng _ (by dsimp only [ssMir, noGrowE]; exact hngBase) fun ρ₁ hp₁ _ => by
      rcases ρ₁ with _ | ⟨⟨s0, b0, c0⟩, ρ₀⟩; exact (hBaseSat ρ₀ s0 b0 c0 hp₁.1 hp₁.2.1).1)
    (ngT _) (htw.conseq (fun _ h => h) (fun _ _ _ h => ⟨h.1, trivial⟩) le_rfl)
  have hcase := liftSessReE_caseOpt_sessOK (t := .bool) (Qa := fun _ _ => True)
    (Q := fun (_ : Env (tTop :: Γ)) (_ : Bool) => True)
    (hinTr.conseq (Q' := fun _ opt => ∀ (r : (simRecT ℓ Pt).denote), opt = some r → True)
      (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl)
    (ngT (I := I) (A := A) (qc := qc) (P := P1) (.bool false : Expr aSessOps (tTop :: Γ) .bool))
    (ngT (I := I) (A := A) (qc := qc)
      (P := fun ρ₂ : Env (simRecT ℓ Pt :: tTop :: Γ) => P1 (envTl ρ₂) ∧ True)
      (.bool true : Expr aSessOps (simRecT ℓ Pt :: tTop :: Γ) .bool))
  have hLsum : L * (0 + 0 + 150 * ℓ + 2 ^ 28) + L * (150 * ℓ + 2 ^ 27) ≤ L * (300 * ℓ + 2 ^ 29) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left L (by omega)
  exact (liftSessReE_letE_sessOK (Qb := fun _ _ => True)
    (liftSessReE_pair_sessOK hs (liftSessReE_pair_sessOK hq hc))
    ((liftSessReE_and_sessOK hany hcase) <~T le_rfl)) <~T (by linarith)

/-- Target-polymorphic `SessOK` for `pSet (scKept sCE) qBE (keptRecvAtomicE …)`. -/
theorem scKeptRecvPair_poly_sessOK [Inhabited Pt] {T q j wLen : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (idA idB : IdentityKey) (A : AnsPred (reSampI sBaseI (sReFn (by omega))))
    (qc : QueryCode sBaseI)
    (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
    (hTMfjFit : Fits w (T + maxForwardJumps)) (hnc1 : Fits w (natCap (j + 1) + 1))
    (hTSk : T + maxForwardJumps ≤ skCap q) (hWio : Fits w (400 * wLen + 2 ^ 31))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {sCE : Expr aSessOps Γ (simFullT ℓ Pt)} {qBE : Expr aSessOps Γ .bool}
    {cE : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
    (hngS : noGrowE sCE = true) (hngQ : noGrowE qBE = true) (hngC : noGrowE cE = true)
    (hpre : ∀ ρ, P ρ →
      SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (keptShp q j, keptShp q j) (sCE.eval ρ).2.1 ∧
      (cE.eval ρ).2.2.1.1.length ≤ wLen) :
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (pSet (scKept sCE) qBE (keptRecvAtomicE idA idB T (pGet (scKept sCE) qBE) cE)))
      (fun _ kp => SatE (.prod (keptT ℓ Pt) (keptT ℓ Pt)) (keptShp q (j + 1), keptShp q (j + 1)) kp)
      (2271 * wLen + 13000 * ℓ + 2 ^ 37) := by
  have hkr := keptRecvAtomicE_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc hSuite T q j wLen
    hTMfjFit hnc1 hTSk hWio
    (ng (P := P) (pGet (scKept sCE) qBE) (by simp only [pGet, scKept, Expr.v0, noGrowE, hngS, hngQ, Bool.and_self])
      fun ρ hp _ => by
        dsimp only [pGet, scKept, eLet, Expr.eval, Expr.v0, Env.get_cons_zero]
        exact prop_ite_swap (hpre ρ hp).1.2 (hpre ρ hp).1.1 _)
    (ng cE hngC fun ρ hp _ => (hpre ρ hp).2)
  exact (pSet_poly_sessOK hw64 A qc (P := P) (mE := scKept sCE) (bE := qBE)
    (ng (scKept sCE) hngS fun ρ hp _ =>
      ⟨sat_keptShp_mono (Nat.le_succ j) (hpre ρ hp).1.1, sat_keptShp_mono (Nat.le_succ j) (hpre ρ hp).1.2⟩)
    (ngT qBE hngQ) hkr) <~ (by omega)

/-- Target-polymorphic `0`-work `SessOK` for the ghost-chain accept `caseOpt ci?E …`. -/
theorem ghostChainsAccept_poly_sessOK {j : ℕ}
    (hw64 : 64 ≤ w) (hnc1 : Fits w (natCap (j + 1) + 1))
    {A : AnsPred (reSampI sBaseI (sReFn (by omega)))} {qc : QueryCode sBaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (ci?E : Expr aSessOps Γ (.opt .nat)) (pkE : Expr aSessOps Γ PK)
    (tE iE : Expr aSessOps Γ .nat)
    (csGet1 : Expr aSessOps (ghostChainT ℓ Pt :: Γ) (.list (ghostChainT ℓ Pt)))
    (csGet2 : Expr aSessOps (.nat :: Γ) (.list (ghostChainT ℓ Pt)))
    (iE2 : Expr aSessOps (.nat :: Γ) .nat)
    (hngCi : noGrowE ci?E = true) (hngPk : noGrowE pkE = true)
    (hngT : noGrowE tE = true) (hngI : noGrowE iE = true)
    (hngCs1 : noGrowE csGet1 = true) (hngCs2 : noGrowE csGet2 = true) (hngI2 : noGrowE iE2 = true)
    (hpre : ∀ ρ, P ρ → tE.eval ρ ≤ natCap (j + 1) ∧ iE.eval ρ ≤ natCap (j + 1) ∧
      (∀ g, SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) (csGet1.eval (.cons g ρ))) ∧
      (∀ n, SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) (csGet2.eval (.cons n ρ)) ∧
        iE2.eval (.cons n ρ) ≤ natCap (j + 1))) :
    SOKw A (WD16 (by omega) qc) P
      (lReC (by omega) (.caseOpt ci?E
        (.bind (ghostAcceptC (withAtomicSmp I)
          (.pair (.some pkE) (.pair tE (.pair (.nat 0) .nil))) iE)
          (.ret (pushChainE csGet1 .v0)))
        (modifyChainAcceptC (withAtomicSmp I) csGet2 .v0 iE2)))
      (fun _ cs => SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) cs) 0 := by
  have hw0 : 0 < w := by omega
  have hnoInit : noOpE (.pair (.some pkE) (.pair tE (.pair (.nat 0) (.nil : Expr aSessOps Γ (.list .nat))))) = true := by
    simp only [noOpE, noOpE_of_noGrowE _ hngPk, noOpE_of_noGrowE _ hngT, Bool.and_self]
  have hgInit : SOKw A (WD16 hw0 qc) (fun ρ => P ρ ∧ ci?E.eval ρ = none)
      (lReE hw0 (.pair (.some pkE) (.pair tE (.pair (.nat 0) (.nil : Expr aSessOps Γ (.list .nat))))))
      (fun _ g => SatE (ghostChainT ℓ Pt) (ghostChainShp (natCap (j + 1))) g) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hnoInit)]
    exact SessOK.ret A _
      (fun ρ _ _ => ⟨exprFitsW_of_noGrowE w sEnc pkE hngPk ρ,
        exprFitsW_of_noGrowE w sEnc tE hngT ρ, fits_mono (Nat.zero_le _) hnc1, trivial⟩)
      (fun ρ hp _ => ⟨sat_pk _, (hpre ρ hp.1).1, Nat.zero_le _, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩)
      (fun ρ _ _ => le_of_eq (exprWork_of_noOpE _ _ hnoInit ρ))
  have hnone := (bindC (Qb := fun _ cs => SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) cs)
    (ghostAcceptC_sessOK hw64 (natCap (j + 1)) hnc1 hgInit (ng iE hngI fun ρ hp _ => (hpre ρ hp.1).2.1))
    (pushChainE_sessOK hw64 (natCap (j + 1))
      (ng csGet1 hngCs1 fun ρ₁ hp₁ _ => by rcases ρ₁ with _ | ⟨g, ρ⟩; exact (hpre ρ hp₁.1.1).2.2.1 g)
      (ng .v0 rfl fun ρ₁ hp₁ _ => by simp only [eval_v0]; exact hp₁.2))) <~ (by omega : _ ≤ 0)
  exact (liftSessReC_caseOpt_rel_sessOK
    (ng (Q := fun ρ o => o = ci?E.eval ρ) ci?E hngCi fun _ _ _ => rfl)
    (hnone.conseq (fun _ h => ⟨h.1, h.2.symm⟩) (fun _ _ _ h => h) le_rfl)
    ((modifyChainAcceptC_sessOK hw64 (natCap (j + 1)) hnc1
      (ng csGet2 hngCs2 fun ρ₁ hp₁ _ => by rcases ρ₁ with _ | ⟨n, ρ⟩; exact ((hpre ρ hp₁.1).2.2.2 n).1)
      (ngT .v0)
      (ng iE2 hngI2 fun ρ₁ hp₁ _ => by rcases ρ₁ with _ | ⟨n, ρ⟩; exact ((hpre ρ hp₁.1).2.2.2 n).2)) <~ le_rfl)) <~
    le_rfl

/-- Target-polymorphic `SessOK` for `ssMk mirE (pSet (ssPq sE) qE pq'E) …`. -/
theorem ssAcceptUpdate_poly_sessOK {q j Bm : ℕ} {hw0 : 0 < w}
    {A : AnsPred (reSampI sBaseI (sReFn hw0))} {qc : QueryCode sBaseI}
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (sE : Expr aSessOps Γ (simBaseT ℓ Pt)) (qE : Expr aSessOps Γ .bool)
    (mirE : Expr aSessOps Γ (simMirT ℓ Pt))
    (csE : Expr aSessOps Γ (.list (ghostChainT ℓ Pt))) (pq'E : Expr aSessOps Γ (B 32))
    (hngS : noGrowE sE = true) (hngQ : noGrowE qE = true)
    (hngCs : noGrowE csE = true) (hngPq : noGrowE pq'E = true)
    (hpre : ∀ ρ, P ρ →
      SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) (sE.eval ρ) ∧
      SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) (csE.eval ρ) ∧
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (pq'E.eval ρ))
    (hmir : SOKw A (WD16 hw0 qc) P (lReE hw0 mirE)
      (fun _ m => SatE (simMirT ℓ Pt) (simMirShp ℓ q (j + 1)) m) Bm) :
    SOKw A (WD16 hw0 qc) P
      (lReE hw0 (ssMk mirE (pSet (ssPq sE) qE pq'E) (ssPn sE) (.and (ssUnackA sE) qE)
        (ssHonest sE) (pSet (ssChains sE) qE csE) (ssAmb sE) (ssStopped sE)))
      (fun _ b' => SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) b') Bm := by
  dsimp only [ssMk]
  exact (liftSessReE_pair_sessOK hmir
    (ng (Q := fun _ r => SatE _ (simBaseShp ℓ q (j + 1)).2 r)
      (.pair (pSet (ssPq sE) qE pq'E) (.pair (ssPn sE) (.pair (.and (ssUnackA sE) qE)
        (.pair (ssHonest sE) (.pair (pSet (ssChains sE) qE csE) (.pair (ssAmb sE) (ssStopped sE)))))))
      (by simp only [pSet, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped,
            Expr.v0, noGrowE, hngS, hngQ, hngCs, hngPq, Bool.and_self]) fun ρ hp _ => by
        obtain ⟨hs0, hcs0, hpq0⟩ := hpre ρ hp
        have hs1 := sat_simBaseShp_succ_of_simBaseShpAmb hs0
        dsimp only [pSet, eLet, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb, ssStopped,
          Expr.eval, Expr.v0, Env.get_cons_zero]
        exact ⟨prop_ite_swap ⟨hs1.2.1.1, hpq0⟩ ⟨hpq0, hs1.2.1.2⟩ _, hs1.2.2.1, trivial,
          hs1.2.2.2.2.1, prop_ite_swap ⟨hs1.2.2.2.2.2.1.1, hcs0⟩ ⟨hcs0, hs1.2.2.2.2.2.1.2⟩ _,
          hs1.2.2.2.2.2.2.1, trivial⟩)) <~ (Nat.add_zero Bm).le

/-- Target-polymorphic `SessOK` for the entire post-chain-accept body shared verbatim by
`onAcceptPureAtomicC` (`#51`) and `fwdOnAcceptFinishE` (`#52`). -/
theorem onAcceptBody_poly_sessOK {qep L q j W_cap : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    {A : AnsPred (reSampI sBaseI (sReFn (by omega)))} {qc : QueryCode sBaseI}
    (hL1 : Fits w (L + 1)) (hqep : Fits w (qep + 1))
    (hnc3 : Fits w (natCap (j + 1) + 3)) (hWio : Fits w (100 * W_cap + 2 ^ 30))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (s0 : Expr aSessOps Γ (simBaseT ℓ Pt))
    (cs0 : Expr aSessOps Γ (.list (ghostChainT ℓ Pt)))
    (q0 isDel0 : Expr aSessOps Γ .bool) (w0 : Expr aSessOps Γ (B 32))
    (t0 i0 : Expr aSessOps Γ .nat) (m0 : Expr aSessOps Γ PlainT) (pq'0 : Expr aSessOps Γ (B 32))
    (s1 : Expr aSessOps (simRecT ℓ Pt :: Γ) (simBaseT ℓ Pt))
    (cs1 : Expr aSessOps (simRecT ℓ Pt :: Γ) (.list (ghostChainT ℓ Pt)))
    (q1 : Expr aSessOps (simRecT ℓ Pt :: Γ) .bool)
    (t1 i1 : Expr aSessOps (simRecT ℓ Pt :: Γ) .nat)
    (m1 : Expr aSessOps (simRecT ℓ Pt :: Γ) PlainT)
    (pq'1 : Expr aSessOps (simRecT ℓ Pt :: Γ) (B 32))
    (hng0 : noGrowE s0 = true ∧ noGrowE cs0 = true ∧ noGrowE q0 = true ∧ noGrowE isDel0 = true ∧
      noGrowE w0 = true ∧ noGrowE t0 = true ∧ noGrowE i0 = true ∧ noGrowE m0 = true ∧ noGrowE pq'0 = true)
    (hng1 : noGrowE s1 = true ∧ noGrowE cs1 = true ∧ noGrowE q1 = true ∧
      noGrowE t1 = true ∧ noGrowE i1 = true ∧ noGrowE m1 = true ∧ noGrowE pq'1 = true)
    (hpre : ∀ ρ, P ρ →
      SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1))) (s0.eval ρ) ∧
      SatE (.list (ghostChainT ℓ Pt)) (5, ghostChainShp (natCap (j + 1))) (cs0.eval ρ) ∧
      (w0.eval ρ).length ≤ W_cap ∧ t0.eval ρ ≤ natCap (j + 1) ∧ i0.eval ρ ≤ natCap (j + 1) ∧
      SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (pq'0.eval ρ))
    (h1Eq : ∀ r ρ, s1.eval (.cons r ρ) = s0.eval ρ ∧ cs1.eval (.cons r ρ) = cs0.eval ρ ∧
      q1.eval (.cons r ρ) = q0.eval ρ ∧ t1.eval (.cons r ρ) = t0.eval ρ ∧
      i1.eval (.cons r ρ) = i0.eval ρ ∧ pq'1.eval (.cons r ρ) = pq'0.eval ρ) :
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (.ite isDel0
        (.caseOpt (mInTransitE L (ssMir s0) (.not q0) w0) (.pair .none s0)
          (.pair (.some (.inr (.pair t1 (.pair i1
              (.ite (mChallContainsE L (ssMir s1) (srecPos .v0)) .none (.some m1))))))
            (ssMk (mAcceptE L (ssMir s1) q1 (srecPos .v0)) (pSet (ssPq s1) q1 pq'1) (ssPn s1)
              (.and (ssUnackA s1) q1) (ssHonest s1) (pSet (ssChains s1) q1 cs1) (ssAmb s1) (ssStopped s1))))
        (.ite (.lt (.nat (qep + 1)) t0) (.pair (.some (.inl .unit)) s0)
          (.ite (mTrivialE L (ssMir s0) (.pair (.not q0) (.pair t0 i0)))
            (.pair (.some (.inr (.pair t0 (.pair i0 (.some m0)))))
              (ssMk (mAcceptE L (ssMir s0) q0 (.pair (.not q0) (.pair t0 i0)))
                (pSet (ssPq s0) q0 pq'0) (ssPn s0) (.and (ssUnackA s0) q0) (ssHonest s0)
                (pSet (ssChains s0) q0 cs0) (ssAmb s0) (ssStopped s0)))
            (.pair (.some (.inl .unit)) (ssSetMirWin s0))))))
      (fun _ out =>
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧
        SatE (simBaseT ℓ Pt) (simBaseShp ℓ q (j + 1)) out.2)
      (L * (150 * ℓ + 2 ^ 27)) := by
  have hw0 : 0 < w := by omega
  have hL : Fits w L := fits_mono (Nat.le_succ L) hL1
  have hncLe : natCap j ≤ natCap (j + 1) := natCap_mono (Nat.le_succ j)
  have hncj3 : Fits w (natCap j + 3) := fits_mono (Nat.add_le_add_right hncLe 3) hnc3
  let rrShp : Shp (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) :=
    ((), (natCap (j + 1), (natCap (j + 1), (ℓ / 32 + 1, 8 * ℓ))))
  let outShp : Shp (.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) (simBaseT ℓ Pt)) :=
    (rrShp, simBaseShp (Pt := Pt) ℓ q (j + 1))
  let recShp : Shp (simRecT ℓ Pt) := (((), (natCap j, natCap j)), ((ℓ / 32 + 1, 8 * ℓ), honestBytesShp ℓ))
  let P2 : Env (simRecT ℓ Pt :: Γ) → Prop := fun ρ₂ => P (envTl ρ₂) ∧ SatE (simRecT ℓ Pt) recShp (envHd ρ₂)
  have hinTr := mInTransitE_sessOK (I := I) (A := A) (qc := qc) hw64 hw192 hℓ L q j W_cap hL hWio
    (P := P) (sE := ssMir s0) (qE := .not q0) (wE := w0) (Qw := fun _ _ => True)
    (ng _ hng0.1 fun ρ hp _ => (hpre ρ hp).1.1) (ngT _ hng0.2.2.1)
    (ng _ hng0.2.2.2.2.1 fun ρ hp _ => ⟨(hpre ρ hp).2.2.1, trivial⟩)
  have hrrDel := (liftSessReE_some_sessOK (liftSessReE_inr_sessOK (t₁ := .unit)
    (liftSessReE_pair_sessOK
      (ng (I := I) (A := A) (qc := qc) (P := P2) (Q := fun _ (n : ℕ) => n ≤ natCap (j + 1)) t1 hng1.2.2.2.1
        fun ρ₂ hp₂ _ => by rcases ρ₂ with _ | ⟨r, ρ⟩; rw [(h1Eq r ρ).2.2.2.1]; exact (hpre ρ hp₂.1).2.2.2.1)
      (liftSessReE_pair_sessOK
        (ng (I := I) (A := A) (qc := qc) (P := P2) (Q := fun _ (n : ℕ) => n ≤ natCap (j + 1)) i1 hng1.2.2.2.2.1
          fun ρ₂ hp₂ _ => by rcases ρ₂ with _ | ⟨r, ρ⟩; rw [(h1Eq r ρ).2.2.2.2.1]; exact (hpre ρ hp₂.1).2.2.2.2.1)
        (liftSessReE_ite_sessOK (Q := fun _ (x : Option (Plain ℓ)) => SatE (.opt PlainT) (ℓ / 32 + 1, 8 * ℓ) x)
          (mChallContainsE_sessOK L hL (P := P2)
            (ngT (I := I) (A := A) (qc := qc) (ssMir s1) hng1.1)
            (ngT (I := I) (A := A) (qc := qc) (srecPos .v0)))
          (ng (I := I) (A := A) (qc := qc) .none rfl fun _ _ _ => trivial)
          (ng (I := I) (A := A) (qc := qc) (.some m1) hng1.2.2.2.2.2.1 fun _ _ _ => sat_plain _)))))).conseq
    (Q' := fun _ rr => SatE _ rrShp rr) (fun _ h => h)
    (fun _ _ _ ⟨_, hxEq, _, hyEq, ht, hi, hm⟩ => by subst hxEq; subst hyEq; exact ⟨ht, hi, hm⟩) le_rfl
  have hdel := (liftSessReE_caseOpt_sessOK (Q := fun _ out => SatE _ outShp out)
    (hinTr.conseq (B' := L * (150 * ℓ + 2 ^ 27)) (fun _ h => h) (fun _ _ _ h r hr => (h r hr).1) (by omega))
    (ng (.pair .none s0) hng0.1 fun ρ hp _ => ⟨trivial, sat_simBaseShp_succ_of_simBaseShpAmb (hpre ρ hp).1⟩)
    ((liftSessReE_pair_sessOK hrrDel (ssAcceptUpdate_poly_sessOK s1 q1 _ cs1 pq'1
      hng1.1 hng1.2.2.1 hng1.2.1 hng1.2.2.2.2.2.2
      (fun ρ₂ hp₂ => by
        rcases ρ₂ with _ | ⟨r, ρ⟩; obtain ⟨hs, hcs, _, _, _, hpq⟩ := h1Eq r ρ
        rw [hs, hcs, hpq]; exact ⟨(hpre ρ hp₂.1).1, (hpre ρ hp₂.1).2.1, (hpre ρ hp₂.1).2.2.2.2.2⟩)
      (mAcceptE_sessOK L q j (j + 1) (Nat.le_succ j) hL1 (P := P2)
        (ng (ssMir s1) hng1.1 fun ρ₂ hp₂ _ => by rcases ρ₂ with _ | ⟨r, ρ⟩; dsimp only [ssMir, Expr.eval]; rw [(h1Eq r ρ).1]; exact (hpre ρ hp₂.1).1.1)
        (ngT q1 hng1.2.2.1)
        (ng (srecPos .v0) rfl fun ρ₂ hp₂ _ => by simp only [srecPos, Expr.eval, eval_v0]; exact ⟨trivial, hp₂.2.1.2.1.trans hncLe, hp₂.2.1.2.2.trans hncLe⟩))))
      <~ le_rfl)) <~ (Nat.add_zero _).le
  have hnoLt : noOpE (.lt (.nat (qep + 1)) t0) = true := by dsimp only [noOpE]; simp [noOpE_of_noGrowE _ hng0.2.2.2.2.2.1]
  have hltQep : SOKw A (WD16 hw0 qc) P (lReE hw0 (.lt (.nat (qep + 1)) t0)) (fun _ _ => True) 0 := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ (qFree_of_noOpE _ _ hnoLt)]
    exact SessOK.ret A _ (fun ρ _ _ => ⟨hqep, exprFitsW_of_noGrowE w sEnc t0 hng0.2.2.2.2.2.1 ρ⟩)
      (fun _ _ _ => trivial) (fun ρ _ _ => le_of_eq (exprWork_of_noOpE _ _ hnoLt ρ))
  have hposInj := ng (A := A) (qc := qc) (P := P) (.pair (.not q0) (.pair t0 i0) : Expr aSessOps Γ posTy)
    (by simp only [noGrowE, hng0.2.2.1, hng0.2.2.2.2.2.1, hng0.2.2.2.2.2.2.1, Bool.and_self])
    (Q := fun _ p => SatE posTy ((), (natCap (j + 1), natCap (j + 1))) p)
    fun ρ hp _ => ⟨trivial, (hpre ρ hp).2.2.2.1, (hpre ρ hp).2.2.2.2.1⟩
  have hinj := (liftSessReE_ite_sessOK (Q := fun _ out => SatE _ outShp out) hltQep
    (ng (.pair (.some (.inl .unit)) s0) hng0.1 fun ρ hp _ =>
      ⟨trivial, sat_simBaseShp_succ_of_simBaseShpAmb (hpre ρ hp).1⟩)
    ((liftSessReE_ite_sessOK (Q := fun _ out => SatE _ outShp out)
      (mTrivialE_sessOK L q j hL hncj3 (P := P) (ng (ssMir s0) hng0.1 fun ρ hp _ => (hpre ρ hp).1.1) (hposInj <~T le_rfl))
      ((liftSessReE_pair_sessOK
        (ng (.some (.inr (.pair t0 (.pair i0 (.some m0))) : Expr aSessOps Γ (recvResultT (ℓ := ℓ) (Pt := Pt))))
          (by simp only [noGrowE, hng0.2.2.2.2.2.1, hng0.2.2.2.2.2.2.1, hng0.2.2.2.2.2.2.2.1, Bool.and_self])
          fun ρ hp _ => ⟨(hpre ρ hp).2.2.2.1, (hpre ρ hp).2.2.2.2.1, sat_plain _⟩)
        (ssAcceptUpdate_poly_sessOK s0 q0 _ cs0 pq'0 hng0.1 hng0.2.2.1 hng0.2.1 hng0.2.2.2.2.2.2.2.2
          (fun ρ hp => ⟨(hpre ρ hp).1, (hpre ρ hp).2.1, (hpre ρ hp).2.2.2.2.2⟩)
          (mAcceptE_sessOK L q j (j + 1) (Nat.le_succ j) hL1 (P := P)
            (ng (ssMir s0) hng0.1 fun ρ hp _ => (hpre ρ hp).1.1) (ngT q0 hng0.2.2.1) hposInj))) <~ le_rfl)
      (ng (.pair (.some (.inl .unit)) (ssSetMirWin s0)) (by
          simp only [ssSetMirWin, mSetWin, ssMk, mMk, mB, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
            mMaxAcc, mLeaks, mCorrs, ssMir, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb,
            ssStopped, eLet, Expr.v0, noGrowE, hng0.1, Bool.and_self]) fun ρ hp _ => by
        have hs1 := sat_simBaseShp_succ_of_simBaseShpAmb (hpre ρ hp).1
        dsimp only [ssSetMirWin, mSetWin, ssMk, mMk, mB, mEpoch, mIdx, mTL, mTrans, mChall, mComp,
          mMaxAcc, mLeaks, mCorrs, ssMir, ssPq, ssPn, ssUnackA, ssHonest, ssChains, ssAmb,
          ssStopped, eLet, Expr.eval, Expr.v0, Env.get_cons_zero]
        exact ⟨trivial, ⟨trivial, trivial, hs1.1.2.2⟩, hs1.2⟩)) <~ le_rfl)) <~ (Nat.zero_le (L * (150 * ℓ + 2 ^ 27)))
  exact (liftSessReE_ite_sessOK (Q := fun _ out => SatE _ outShp out)
    (ngT isDel0 hng0.2.2.2.1) hdel hinj) <~ (Nat.zero_add _).le

/-- Target-polymorphic `SessOK` for `evalCKSAtomicC` (`useLet := false`) / `fwdEvalCKSC` (`useLet := true`). -/
theorem evalCKSBody_poly_sessOK [Inhabited Pt] {L B_cap T Kc q j Bkdec : ℕ} (useLet : Bool)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (idA idB : IdentityKey) (A : AnsPred (reSampI sBaseI (sReFn (by omega))))
    (qc : QueryCode sBaseI)
    (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
    (hL : Fits w L) (hB : Fits w B_cap) (hTMfjFit : Fits w (T + maxForwardJumps))
    (hnc1 : Fits w (natCap (j + 1) + 1)) (hTSk : T + maxForwardJumps ≤ skCap q)
    (hBnc : B_cap ≤ natCap (j + 1))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (sCE : Expr aSessOps Γ (simFullT ℓ Pt)) (qBE : Expr aSessOps Γ .bool)
    (wE : Expr aSessOps Γ (B 32))
    (cE c'E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (hngS : noGrowE sCE = true) (hngQ : noGrowE qBE = true)
    (hngC : noGrowE cE = true) (hngC' : noGrowE c'E = true)
    (hpre : ∀ ρ, P ρ →
      SatE (simFullT ℓ Pt) (simFullShpAmb ℓ q j (natCap (j + 1))) (sCE.eval ρ) ∧
      (cE.eval ρ).2.2.1.1.length ≤ L_honest ℓ ∧
      (c'E.eval ρ).1.1 ≤ natCap (j + 1) ∧ (c'E.eval ρ).2.2.1.1.length ≤ L_honest ℓ)
    (hkdec : SOKw A (WD16 (by omega) qc) P
      (lReC (by omega) (knownSeedDecryptAtomicFastC idA idB L Kc B_cap (withAtomicSmp I)
        (scSnaps sCE) qBE (.fst (.fst cE)) wE c'E))
      (fun _ res => ∀ inner r, res = some inner → inner = some r → r.1 ≤ B_cap ∧ r.2.1 ≤ B_cap) Bkdec) :
    let kE := keptEvalAtomicE idA idB T B_cap (pGet (scKept sCE) qBE) c'E
    let sE := sentEvalAtomicE idA idB L B_cap (scSent sCE) cE c'E
    let predE := if useLet then eLet (.pair kE sE) (orElseOptE (.fst .v0) (.snd .v0))
      else orElseOptE kE sE
    SOKw A (WD16 (by omega) qc) P
      (lReC (by omega) (.caseOpt predE
        (knownSeedDecryptAtomicFastC idA idB L Kc B_cap (withAtomicSmp I)
          (scSnaps sCE) qBE (.fst (.fst cE)) wE c'E)
        (.ret (.some .v0))))
      (fun _ res => ∀ inner r, res = some inner → inner = some r →
        r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1))
      (L * (150 * ℓ + 2 ^ 28) + 60000 * ℓ + 2 ^ 39 + Bkdec) := by
  intro kE sE predE
  have hLh400 := fits_hon400 hw64 hℓ
  let Bk : ℕ := 2271 * L_honest ℓ + 13000 * ℓ + 2 ^ 37
  let Bs : ℕ := L * (150 * ℓ + 2 ^ 28) + 2271 * L_honest ℓ + 13000 * ℓ + 2 ^ 37
  let Qinner : Option (kDecOutT ℓ Pt).denote → Prop := fun inner =>
    ∀ r, inner = some r → r.1 ≤ natCap (j + 1) ∧ r.2.1 ≤ natCap (j + 1)
  have hkept' := (keptEvalAtomicE_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc hSuite
    T B_cap q j (natCap (j + 1)) (L_honest ℓ) hTMfjFit hB hnc1 hTSk hBnc hLh400
    (P := P) (kE := pGet (scKept sCE) qBE) (cE := c'E)
    (ng _ (by simp only [pGet, scKept, Expr.v0, noGrowE, hngS, hngQ, Bool.and_self]) fun ρ hp _ => by
      dsimp only [pGet, scKept, Expr.eval]; exact prop_ite_swap (hpre ρ hp).1.2.1.2 (hpre ρ hp).1.2.1.1 _)
    (ng _ hngC' fun ρ hp _ => ⟨(hpre ρ hp).2.2.1, (hpre ρ hp).2.2.2⟩)).conseq
    (Q' := fun _ ox => ∀ v, ox = some v → Qinner v) (B' := Bk) (fun _ h => h)
    (fun _ _ _ h v hv r hr => ⟨(h v r hv hr).1, (h v r hv hr).2.trans hBnc⟩) (by dsimp only [Bk]; omega)
  have hsent' := (sentEvalAtomicE_poly_sessOK hw64 hw192 hPt hℓ idA idB A qc hSuite
    L B_cap q j (natCap (j + 1)) (L_honest ℓ) (L_honest ℓ) hL hB
    (fits_mono (Nat.le_succ _) hnc1) (fits_w100 hLh400) hLh400
    (P := P) (sentE := scSent sCE) (cE := cE) (c'E := c'E)
    (ng _ hngS fun ρ hp _ => (hpre ρ hp).1.2.2.1) (ng _ hngC fun ρ hp _ => (hpre ρ hp).2.1)
    (ng _ hngC' fun ρ hp _ => ⟨(hpre ρ hp).2.2.1, (hpre ρ hp).2.2.2⟩)).conseq
    (Q' := fun _ ox => ∀ v, ox = some v → Qinner v) (B' := Bs) (fun _ h => h)
    (fun _ _ _ h v hv r hr => ⟨(h v r hv hr).1, (h v r hv hr).2.trans hBnc⟩) (by dsimp only [Bs]; omega)
  have hpred : SOKw A (WD16 (by omega) qc) P (lReE (by omega) predE)
      (fun _ oz => ∀ v, oz = some v → Qinner v) (Bk + Bs) := by
    cases useLet
    · exact orElseOpt_poly_sessOK (α := .opt (kDecOutT ℓ Pt)) (x := kE) (y := sE) (Qx := fun _ => Qinner) hkept' hsent'
    · exact (liftSessReE_letE_sessOK (t := .opt (.opt (kDecOutT ℓ Pt)))
        (Qb := fun _ oz => ∀ v, oz = some v → Qinner v) (liftSessReE_pair_sessOK hkept' hsent')
        (orElseOpt_poly_sessOK (α := .opt (kDecOutT ℓ Pt)) (Qx := fun _ => Qinner)
          (ng (.fst .v0) rfl fun ρ hp _ => by simp only [Expr.eval, eval_v0]; exact hp.2.1)
          (ng (.snd .v0) rfl fun ρ hp _ => by simp only [Expr.eval, eval_v0]; exact hp.2.2))) <~ (Nat.add_zero _).le
  exact (liftSessReC_caseOpt_sessOK hpred
    (hkdec.conseq (fun _ h => h) (fun _ _ _ h inner r h1 h2 => ⟨(h inner r h1 h2).1.trans hBnc, (h inner r h1 h2).2.trans hBnc⟩) le_rfl)
    (ng (.some .v0) rfl (fun ρ₁ hp₁ _ inner r h1 h2 => by simp only [Expr.eval, eval_v0] at h1; cases h1; exact hp₁.2 r h2) <~ Nat.zero_le Bkdec)) <~
    (by dsimp only [Bk, Bs, L_honest]; omega)

/-- Target-polymorphic `SessOK` for the receive refuse guard (`recvRefuseE` / `fwdRefuseE`). -/
theorem recvRefuseCore_poly_sessOK [Inhabited Pt] (useLet : Bool)
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
    (Lq q j W_cap : ℕ) (hLq : Fits w Lq) (hnc3 : Fits w (natCap j + 3))
    (hWio : Fits w (100 * W_cap + 2 ^ 30))
    {Γ : List (Ty sSig)} {τ : Ty sSig} {P : Env Γ → Prop}
    (sE : Expr aSessOps Γ τ) (qBE : Expr aSessOps Γ .bool)
    (wE : Expr aSessOps Γ (B 32)) (isDelE : Expr aSessOps Γ .bool)
    (getBase : ∀ {Δ}, Expr aSessOps Δ τ → Expr aSessOps Δ (simBaseT ℓ Pt))
    (hngB : ∀ {Δ} (e : Expr aSessOps Δ τ), noGrowE e = true → noGrowE (getBase e) = true)
    (hngS : noGrowE sE = true) (hngQ : noGrowE qBE = true)
    (hngW : noGrowE wE = true) (hngD : noGrowE isDelE = true)
    (hmSat : ∀ ρ, P ρ →
      SatE (simMirT ℓ Pt) (simMirShp ℓ q j) ((getBase sE).eval ρ).1 ∧ (wE.eval ρ).length ≤ W_cap)
    (hBaseEq0 : ∀ (x : (Ty.prod τ (.prod .bool (.prod (B 32) .bool))).denote) ρ, x.1 = sE.eval ρ →
      (getBase (.fst .v0)).eval (.cons (t := Ty.prod τ (.prod .bool (.prod (B 32) .bool))) x ρ) = (getBase sE).eval ρ)
    (hBaseEq1 : ∀ (b : Bool) (x : (Ty.prod τ (.prod .bool (.prod (B 32) .bool))).denote) ρ, x.1 = sE.eval ρ →
      (getBase (.fst .v1)).eval (.cons (t := .bool) b (.cons (t := Ty.prod τ (.prod .bool (.prod (B 32) .bool))) x ρ)) = (getBase sE).eval ρ) :
    let tupT := Ty.prod τ (.prod .bool (.prod (B 32) .bool))
    let inTr0 : Expr aSessOps (tupT :: Γ) (.opt (simRecT ℓ Pt)) :=
      mInTransitE Lq (ssMir (getBase (.fst .v0))) (.not (.fst (.snd .v0))) (.fst (.snd (.snd .v0)))
    let body : Expr aSessOps (tupT :: Γ) .bool :=
      if useLet then
        eLet (isSomeE inTr0)
          (orE (orE (orE (ssStopped (getBase (.fst .v1))) (mWin (ssMir (getBase (.fst .v1)))))
              (.and (.snd (.snd (.snd .v1))) (.not .v0)))
            (.and (.not (.snd (.snd (.snd .v1))))
              (orE (orE .v0 (.not (mSafeInjE (ssMir (getBase (.fst .v1))))))
                (.not (injOKAtomicE (.fst (.snd (.snd .v1))))))))
      else
        orE (orE (ssStopped (getBase (.fst .v0))) (mWin (ssMir (getBase (.fst .v0)))))
          (orE (.and (.snd (.snd (.snd .v0))) (.caseOpt inTr0 (.bool true) (.bool false)))
            (.and (.not (.snd (.snd (.snd .v0))))
              (orE (orE (.caseOpt inTr0 (.bool false) (.bool true))
                  (.not (mSafeInjE (ssMir (getBase (.fst .v0))))))
                (.not (injOKAtomicE (.fst (.snd (.snd .v0))))))))
    SOKw A (WD16 (by omega) qc) P (lReE (by omega) (eLet (.pair sE (.pair qBE (.pair wE isDelE))) body))
      (fun ρ b => b = false → isDelE.eval ρ = true → (wE.eval ρ).length ≤ L_honest ℓ)
      ((if useLet then Lq * (150 * ℓ + 2 ^ 27) else Lq * (300 * ℓ + 2 ^ 28)) + 873 * W_cap + 2 ^ 21) := by
  intro tupT inTr0 body
  have hw0 : 0 < w := by omega
  have htup := ng (A := A) (qc := qc) (P := P) (.pair sE (.pair qBE (.pair wE isDelE)))
    (by simp only [noGrowE, hngS, hngQ, hngW, hngD, Bool.and_self])
    (Q := fun ρ (x : tupT.denote) => x = (sE.eval ρ, (qBE.eval ρ, (wE.eval ρ, isDelE.eval ρ))) ∧
      SatE (simMirT ℓ Pt) (simMirShp ℓ q j) ((getBase sE).eval ρ).1 ∧ x.2.2.1.length ≤ W_cap)
    fun ρ hp _ => ⟨rfl, (hmSat ρ hp).1, (hmSat ρ hp).2⟩
  let P1 : Env (tupT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ envHd ρ₁ = (sE.eval (envTl ρ₁), (qBE.eval (envTl ρ₁),
      (wE.eval (envTl ρ₁), isDelE.eval (envTl ρ₁)))) ∧
    SatE (simMirT ℓ Pt) (simMirShp ℓ q j) ((getBase sE).eval (envTl ρ₁)).1 ∧ (envHd ρ₁).2.2.1.length ≤ W_cap
  have hinTrOpt := (mInTransitE_sessOK (I := I) (A := A) (qc := qc) hw64 hw192 hℓ Lq q j W_cap hLq hWio (P := P1)
    (sE := ssMir (getBase (.fst .v0))) (qE := .not (.fst (.snd .v0))) (wE := .fst (.snd (.snd .v0)))
    (Qw := fun ρ₁ w0 => w0 = (envHd ρ₁).2.2.1)
    (ng _ (by dsimp only [ssMir, noGrowE]; exact hngB _ rfl) fun ρ₁ hp₁ _ => by
      rcases ρ₁ with _ | ⟨x, ρ₀⟩; dsimp only [ssMir, Expr.eval]
      rw [hBaseEq0 x ρ₀ (congrArg Prod.fst hp₁.2.1)]; exact hp₁.2.2.1)
    (ngT _) (ng _ rfl fun ρ₁ hp₁ _ => by simp only [Expr.eval, eval_v0]; exact ⟨hp₁.2.2.2, trivial⟩)).conseq
    (B' := Lq * (150 * ℓ + 2 ^ 27))
    (Q' := fun (ρ₁ : Env (tupT :: Γ)) res => ∀ r, res = some r → (envHd ρ₁).2.2.1.length ≤ L_honest ℓ)
    (fun _ h => h) (fun _ _ _ h r hr => by
      obtain ⟨hrSat, _, hwEq, hrEq⟩ := h r hr
      have hlen := len_le_of_sat_bytes32 hrSat.2.2; rwa [hrEq, hwEq] at hlen) (by omega)
  have mkRight : ∀ {Δ : List (Ty sSig)} {P' : Env Δ → Prop} {Bi : ℕ}
      (vT : Expr aSessOps Δ tupT) (inTrB : Expr aSessOps Δ .bool),
      noGrowE vT = true →
      (∀ ρ, P' ρ → SatE (simMirT ℓ Pt) (simMirShp ℓ q j) ((getBase (.fst vT)).eval ρ).1 ∧
        (vT.eval ρ).2.2.1.length ≤ W_cap) →
      SOKw A (WD16 hw0 qc) P' (lReE hw0 inTrB) (fun _ _ => True) Bi →
      SOKw A (WD16 hw0 qc) P' (lReE hw0 (.and (.not (.snd (.snd (.snd vT))))
        (orE (orE inTrB (.not (mSafeInjE (ssMir (getBase (.fst vT))))))
          (.not (injOKAtomicE (.fst (.snd (.snd vT))))))))
        (fun _ _ => True) (Bi + 873 * W_cap + 2 ^ 20) := fun {Δ P' Bi} vT inTrB hngV hP' hInB =>
    (liftSessReE_and_sessOK
      (ngT (I := I) (A := A) (qc := qc) (P := P') (.not (.snd (.snd (.snd vT)))) (by simp only [noGrowE, hngV]))
      (liftSessReE_orE_sessOK (liftSessReE_orE_sessOK hInB
        (liftSessReE_not_sessOK (Q := fun _ _ => True) (mSafeInjE_sessOK q j hnc3
          (ng (I := I) (A := A) (qc := qc) (P := P') (Q := fun _ m => SatE (simMirT ℓ Pt) (simMirShp ℓ q j) m)
            (ssMir (getBase (.fst vT))) (by simp only [ssMir, noGrowE]; exact hngB _ (by simp only [noGrowE, hngV]))
            fun ρ hp _ => (hP' ρ hp).1))))
        (liftSessReE_not_sessOK (Q := fun _ _ => True) (injOKAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite W_cap
          (ng (I := I) (A := A) (qc := qc) (P := P') (Q := fun _ (bs : Bytes) => bs.length ≤ W_cap)
            (.fst (.snd (.snd vT))) (by simp only [noGrowE, hngV]) fun ρ hp _ => (hP' ρ hp).2))))) <~T (by omega)
  have hbody : SOKw A (WD16 hw0 qc) P1 (lReE hw0 body)
      (fun ρ₁ b => b = false → isDelE.eval (envTl ρ₁) = true → (wE.eval (envTl ρ₁)).length ≤ L_honest ℓ)
      ((if useLet then Lq * (150 * ℓ + 2 ^ 27) else Lq * (300 * ℓ + 2 ^ 28)) + 873 * W_cap + 2 ^ 21) := by
    cases useLet
    · dsimp only [body, ↓reduceIte, Bool.false_eq_true]
      have hdInTrNone := (liftSessReE_and_sessOK
        (ng (P := P1) (Q := fun ρ₁ b => b = (envHd ρ₁).2.2.2) (.snd (.snd (.snd .v0))) rfl
          fun ρ₁ _ _ => by simp only [Expr.eval, eval_v0])
        (liftSessReE_caseOpt_sessOK (t := .bool)
          (Q := fun (ρ₁ : Env (tupT :: Γ)) (b : Bool) => b = false → (envHd ρ₁).2.2.1.length ≤ L_honest ℓ)
          hinTrOpt (ng (.bool true) rfl fun _ _ _ h => nomatch h) (ng (.bool false) rfl fun _ hp₂ _ _ => hp₂.2))).conseq
        (Q' := fun (ρ₁ : Env (tupT :: Γ)) b => b = false → (envHd ρ₁).2.2.2 = true → (envHd ρ₁).2.2.1.length ≤ L_honest ℓ)
        (fun _ h => h) (fun _ _ _ ⟨_, y, hbEq, hxEq, hyImp⟩ hb hd => by
          rw [hbEq, hxEq, hd] at hb; cases y; exact hyImp rfl; simp at hb) (Nat.zero_add _).le
      have hright := mkRight (P' := P1) .v0 (.caseOpt inTr0 (.bool false) (.bool true)) rfl
        (fun ρ₁ hp₁ => by
          rcases ρ₁ with _ | ⟨x, ρ₀⟩; exact ⟨by rw [hBaseEq0 x ρ₀ (congrArg Prod.fst hp₁.2.1)]; exact hp₁.2.2.1, hp₁.2.2.2⟩)
        (liftSessReE_caseOpt_sessOK (t := .bool) (Q := fun _ _ => True)
          (hinTrOpt.conseq (fun _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl) (ngT (.bool false)) (ngT (.bool true)))
      have hmid := (liftSessReE_orE_sessOK hdInTrNone hright).conseq
        (Q' := fun (ρ₁ : Env (tupT :: Γ)) b => b = false → (envHd ρ₁).2.2.2 = true → (envHd ρ₁).2.2.1.length ≤ L_honest ℓ)
        (fun _ h => h) (fun _ _ _ h hb hd => h.elim (fun h1 => by rw [h1.1] at hb; cases hb) (fun h2 => h2.1 rfl hd)) le_rfl
      have hngB0 := hngB (.fst (.v0 : Expr aSessOps (tupT :: Γ) tupT)) rfl
      exact (liftSessReE_orE_sessOK (ngT (orE (ssStopped (getBase (.fst .v0))) (mWin (ssMir (getBase (.fst .v0)))))
          (by simp only [orE, ssStopped, mWin, ssMir, noGrowE, hngB0, Bool.and_true])) hmid).conseq
        (fun _ h => h) (fun ρ₁ _ hp₁ h hb hd => h.elim (fun h1 => by rw [h1.1] at hb; cases hb) fun h2 => by
          have hEq := hp₁.2.1; have hlen := h2.2 hb (by rw [hEq]; exact hd); rwa [hEq] at hlen)
        (by simp only [↓reduceIte, Bool.false_eq_true]
            have : Lq * (150 * ℓ + 2 ^ 27) + Lq * (150 * ℓ + 2 ^ 27) ≤ Lq * (300 * ℓ + 2 ^ 28) := by
              rw [← Nat.mul_add]; exact Nat.mul_le_mul_left Lq (by omega)
            omega)
    · dsimp only [body, ↓reduceIte, eLet, isSomeE]
      have hinTrB := (liftSessReE_caseOpt_sessOK (t := .bool)
        (Q := fun (ρ₁ : Env (tupT :: Γ)) (inTr : Bool) => inTr = true → (envHd ρ₁).2.2.1.length ≤ L_honest ℓ)
        hinTrOpt (ng (.bool false) rfl fun _ _ _ h => nomatch h) (ng (.bool true) rfl fun _ hp₂ _ _ => hp₂.2)) <~
        (by omega : _ ≤ Lq * (150 * ℓ + 2 ^ 27) + 2 ^ 20)
      let P2 : Env (.bool :: tupT :: Γ) → Prop := fun ρ₂ =>
        P1 (envTl ρ₂) ∧ (envHd ρ₂ = true → (envHd (envTl ρ₂)).2.2.1.length ≤ L_honest ℓ)
      have hngB1 := hngB (.fst (.v1 : Expr aSessOps (.bool :: tupT :: Γ) tupT)) rfl
      have hleft := (liftSessReE_orE_sessOK
        (ngT (I := I) (A := A) (qc := qc) (P := P2)
          (orE (ssStopped (getBase (.fst .v1))) (mWin (ssMir (getBase (.fst .v1)))))
          (by simp only [orE, ssStopped, mWin, ssMir, noGrowE, hngB1, Bool.and_true]))
        (ng (I := I) (A := A) (qc := qc) (P := P2)
          (Q := fun ρ₂ b => b = false → (envHd (envTl ρ₂)).2.2.2 = true → envHd ρ₂ = true)
          (.and (.snd (.snd (.snd .v1))) (.not .v0)) rfl fun ρ₂ _ _ hb hd => by
            simp only [Expr.eval, eval_v0, eval_v1, hd, Bool.true_and, Bool.not_eq_false'] at hb; exact hb)).conseq
        (Q' := fun (ρ₂ : Env (.bool :: tupT :: Γ)) b => b = false → (envHd (envTl ρ₂)).2.2.2 = true → envHd ρ₂ = true)
        (fun _ h => h) (fun _ _ _ h hb hd => h.elim (fun h1 => by rw [h1.1] at hb; cases hb) (fun h2 => h2.2 hb hd)) le_rfl
      have hright := mkRight (P' := P2) .v1 .v0 rfl
        (fun ρ₂ hp₂ => by
          rcases ρ₂ with _ | ⟨b, _ | ⟨x, ρ₀⟩⟩
          exact ⟨by rw [hBaseEq1 b x ρ₀ (congrArg Prod.fst hp₂.1.2.1)]; exact hp₂.1.2.2.1, hp₂.1.2.2.2⟩) (ngT .v0)
      have hbody2 := (liftSessReE_orE_sessOK hleft hright).conseq (B' := 873 * W_cap + 2 ^ 20)
        (Q' := fun (ρ₂ : Env (.bool :: tupT :: Γ)) b =>
          b = false → isDelE.eval (envTl (envTl ρ₂)) = true → (wE.eval (envTl (envTl ρ₂))).length ≤ L_honest ℓ)
        (fun _ h => h) (fun ρ₂ _ hp₂ h hb hd => h.elim (fun h1 => by rw [h1.1] at hb; cases hb) fun h2 => by
          have hpEq := hp₂.1.2.1; have hlen := hp₂.2 (h2.1 rfl (by rw [hpEq]; exact hd)); rwa [hpEq] at hlen) (by omega)
      exact (liftSessReE_letE_sessOK (t := .bool)
        (Qb := fun (ρ₁ : Env (tupT :: Γ)) b =>
          b = false → isDelE.eval (envTl ρ₁) = true → (wE.eval (envTl ρ₁)).length ≤ L_honest ℓ)
        hinTrB hbody2) <~ (by simp only [↓reduceIte]; omega)
  exact (liftSessReE_letE_sessOK (t := .bool)
    (Qb := fun ρ b => b = false → isDelE.eval ρ = true → (wE.eval ρ).length ≤ L_honest ℓ) htup hbody) <~ (by omega)

/-! ## §4. Shared Target-Polymorphic Corrupt & Send Composite Step Functors -/

/-- Unified post-corrupt `eLet` pipeline shared by `corrSomeOutE` (`#51`) and `dfPostCorrStateE` (`#52`). -/
theorem postCorrCore_poly_sessOK [Inhabited Pt] {q j capCr : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) (idA idB : IdentityKey)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
    {Γ : List (Ty sSig)} {stT : Ty sSig} {P : Env Γ → Prop}
    {StPre StPost : stT.denote → Prop}
    (stE : Expr aSessOps Γ stT) (qE : Expr aSessOps Γ .bool)
    (f8E : Expr aSessOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt)))
    (getBase1 : Expr aSessOps
      (Ty.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt)) ::
        Ty.prod stT (.prod .bool (fig8StT (ℓ := ℓ) (Pt := Pt))) :: Γ) (simBaseT ℓ Pt))
    (chainsE : Expr aSessOps (Ty.prod stT (.prod .bool (fig8StT (ℓ := ℓ) (Pt := Pt))) :: Γ)
      (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))))
    (outStE : Expr aSessOps
      (GhostStT (ℓ := ℓ) (Pt := Pt) ::
        Ty.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt)) ::
        Ty.prod stT (.prod .bool (fig8StT (ℓ := ℓ) (Pt := Pt))) :: Γ) stT)
    (hngBase1 : noGrowE getBase1 = true)
    (hst : SOKw A (WD16 (by omega) qc) P (lReE (by omega) stE) (fun _ s => StPre s) 0)
    (hq : SOKw A (WD16 (by omega) qc) P (lReE (by omega) qE) (fun _ _ => True) 0)
    (hf8 : SOKw A (WD16 (by omega) qc) P (lReE (by omega) f8E)
      (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp capCr fig8CapNat) st) 0)
    (hChains : SOKw A (WD16 (by omega) qc)
      (fun ρ₁ : Env (Ty.prod stT (.prod .bool (fig8StT (ℓ := ℓ) (Pt := Pt))) :: Γ) =>
        P (envTl ρ₁) ∧ StPre (envHd ρ₁).1 ∧ True ∧
        SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp capCr fig8CapNat) (envHd ρ₁).2.2)
      (lReE (by omega) chainsE)
      (fun _ cs => SatE (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt)))
        ((5, ghostChainShp (natCap j)), (5, ghostChainShp (natCap j))) cs) (2 ^ 24))
    (hBase1 : ∀ ρ₂ : Env (Ty.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt)) ::
        Ty.prod stT (.prod .bool (fig8StT (ℓ := ℓ) (Pt := Pt))) :: Γ),
      (P (envTl (envTl ρ₂)) ∧ StPre (envHd (envTl ρ₂)).1 ∧ True ∧
        SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp capCr fig8CapNat) (envHd (envTl ρ₂)).2.2) →
      SatE (simBaseT ℓ Pt) (simBaseShp ℓ q j) (getBase1.eval ρ₂))
    (hOutSt : SOKw A (WD16 (by omega) qc)
      (fun ρ₃ : Env (GhostStT (ℓ := ℓ) (Pt := Pt) ::
          Ty.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt)) ::
          Ty.prod stT (.prod .bool (fig8StT (ℓ := ℓ) (Pt := Pt))) :: Γ) =>
        ((P (envTl (envTl (envTl ρ₃))) ∧ StPre (envHd (envTl (envTl ρ₃))).1 ∧ True ∧
          SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp capCr fig8CapNat) (envHd (envTl (envTl ρ₃))).2.2) ∧
         SatE (.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt)))
           ((5, ghostChainShp (natCap j)), (5, ghostChainShp (natCap j))) (envHd (envTl ρ₃))) ∧
        GhostSnapWF (envHd ρ₃) ∧ SatE (GhostStT (ℓ := ℓ) (Pt := Pt)) (2 ^ 25, 2 ^ 25) (envHd ρ₃))
      (lReE (by omega) outStE) (fun _ s' => StPost s') 0) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega)
      (eLet (.pair stE (.pair qE f8E))
        (eLet chainsE
          (eLet (toGhostE idA idB (25000 * q) (ssMk (ssMir getBase1) (ssPq getBase1) (ssPn getBase1)
              (ssUnackA getBase1) .nil .v0 (ssAmb getBase1) (ssStopped getBase1))
              (.fst (.snd .v1)) (.snd (.snd .v1)))
            (.pair (.pair (.none : Expr aSessOps _ (.opt (B 32)))
              (.pair (.none : Expr aSessOps _ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))) (.some .v0))) outStE)))))
      (fun _ res =>
        (BitCodec.encode res.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17 ∧
        (BitCodec.encode (res.1.2.1.map recvResultDec)).length ≤ 8 * ℓ + 1024 ∧
        (BitCodec.encode res.1.2.2).length ≤ 2 ^ 25 + 8 ∧ StPost res.2)
      (2 ^ 36) := by
  let arg0T := Ty.prod stT (.prod .bool (fig8StT (ℓ := ℓ) (Pt := Pt)))
  let chPairT := Ty.prod (.list (ghostChainT ℓ Pt)) (.list (ghostChainT ℓ Pt))
  let P0 : Env (arg0T :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ StPre (envHd ρ₁).1 ∧ True ∧
      SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp capCr fig8CapNat) (envHd ρ₁).2.2
  let P1 : Env (chPairT :: arg0T :: Γ) → Prop := fun ρ₂ =>
    P0 (envTl ρ₂) ∧ SatE chPairT ((5, ghostChainShp (natCap j)), (5, ghostChainShp (natCap j))) (envHd ρ₂)
  have hGhost := toGhostE_poly_sessOK hw64 hw192 hPt hℓ hq32 hj.le idA idB A qc hSuite (capCr := capCr)
    (P := P1) (sE := ssMk (ssMir getBase1) (ssPq getBase1) (ssPn getBase1)
      (ssUnackA getBase1) .nil .v0 (ssAmb getBase1) (ssStopped getBase1))
    (qE := .fst (.snd .v1)) (stE := .snd (.snd .v1))
    (ng _ (by simp only [ssMk, ssMir, ssPq, ssPn, ssUnackA, ssAmb, ssStopped, Expr.v0, noGrowE, hngBase1, Bool.and_self])
      fun ρ₂ hp₂ _ => by
        have hb := hBase1 ρ₂ hp₂.1; simp only [ssMk, ssMir, ssPq, ssPn, ssUnackA, ssAmb, ssStopped, Expr.eval, eval_v0]
        exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, ⟨Nat.zero_le _, fun _ h => by cases h⟩, hp₂.2, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2⟩)
    (ngT _) (ng _ rfl fun ρ₂ hp₂ _ => by simp only [Expr.eval, eval_v1]; exact hp₂.1.2.2.2)
  let P2 : Env (GhostStT (ℓ := ℓ) (Pt := Pt) :: chPairT :: arg0T :: Γ) → Prop := fun ρ₃ =>
    P1 (envTl ρ₃) ∧ GhostSnapWF (envHd ρ₃) ∧ SatE (GhostStT (ℓ := ℓ) (Pt := Pt)) (2 ^ 25, 2 ^ 25) (envHd ρ₃)
  have hOut := ng (A := A) (qc := qc) (P := P2)
    (.pair (.none : Expr aSessOps _ (.opt (B 32)))
      (.pair (.none : Expr aSessOps _ (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))) (.some .v0))) rfl
    (Q := fun _ (r : (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))).denote) =>
      (BitCodec.encode r.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17 ∧
      (BitCodec.encode (r.2.1.map recvResultDec)).length ≤ 8 * ℓ + 1024 ∧
      (BitCodec.encode r.2.2).length ≤ 2 ^ 25 + 8)
    fun ρ₃ hp₃ _ => by
      simp only [Expr.eval, eval_v0]
      exact ⟨by change 1 ≤ _; omega, by change 1 ≤ _; omega,
        by change (true :: BitCodec.encode (envHd ρ₃)).length ≤ 2 ^ 25 + 8
           have hgl : (BitCodec.encode (envHd ρ₃)).length ≤ 2 ^ 25 := hp₃.2.2.2
           simp only [List.length_cons]; omega⟩
  let Qres : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) stT).denote → Prop := fun res =>
    (BitCodec.encode res.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17 ∧
    (BitCodec.encode (res.1.2.1.map recvResultDec)).length ≤ 8 * ℓ + 1024 ∧
    (BitCodec.encode res.1.2.2).length ≤ 2 ^ 25 + 8 ∧ StPost res.2
  have hPost := (liftSessReE_pair_sessOK hOut hOutSt).conseq
    (Q' := fun _ res => Qres res)
    (fun _ h => h) (fun _ _ _ ⟨⟨h1, h2, h3⟩, hs⟩ => ⟨h1, h2, h3, hs⟩) le_rfl
  exact (liftSessReE_letE_sessOK (Qb := fun _ res => Qres res)
    (liftSessReE_pair_sessOK hst (liftSessReE_pair_sessOK hq hf8))
    (liftSessReE_letE_sessOK (Qb := fun _ res => Qres res) hChains
      (liftSessReE_letE_sessOK (Qb := fun _ res => Qres res) hGhost hPost))) <~ (by norm_num)

/-- Unified corrupt-step `SessOK` functor shared by `simFig8StepCorrBody` (`#51`) and `dfCorrStepC` (`#52`). -/
theorem corrStepCore_poly_sessOK {capCr Bqry : ℕ}
    (hw64 : 64 ≤ w) (hℓ : ℓ < 10 ^ 6)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (inp : (SessG ℓ).Domain) {Γ : List (Ty sSig)} {stT : Ty sSig} {P : Env Γ → Prop}
    {StPre StPost : stT.denote → Prop} (hMono : ∀ s, StPre s → StPost s)
    (stE : Expr aSessOps Γ stT) (qE : Expr aSessOps Γ .bool)
    (guardE : Expr aSessOps (Ty.prod stT .bool :: Γ) .bool)
    (qryC : Comp aSessOps (withAtomicSmp I) (Ty.prod stT .bool :: Γ)
      (.opt (fig8StT (ℓ := ℓ) (Pt := Pt))))
    (postCorrE : Expr aSessOps
      (fig8StT (ℓ := ℓ) (Pt := Pt) :: .opt (fig8StT (ℓ := ℓ) (Pt := Pt)) :: Ty.prod stT .bool :: Γ)
      (.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) stT))
    (hst : SOKw A (WD16 (by omega) qc) P (lReE (by omega) stE) (fun _ s => StPre s) 0)
    (hq : SOKw A (WD16 (by omega) qc) P (lReE (by omega) qE) (fun _ _ => True) 0)
    (hGuard : SOKw A (WD16 (by omega) qc)
      (fun ρ₁ : Env (Ty.prod stT .bool :: Γ) => P (envTl ρ₁) ∧ StPre (envHd ρ₁).1 ∧ True)
      (lReE (by omega) guardE) (fun _ _ => True) 0)
    (hQry : SOKw A (WD16 (by omega) qc)
      (fun ρ₁ : Env (Ty.prod stT .bool :: Γ) => P (envTl ρ₁) ∧ StPre (envHd ρ₁).1 ∧ True)
      (lReC (by omega) qryC)
      (fun _ y => ∀ st, y = some st → SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp capCr fig8CapNat) st) Bqry)
    (hPostCorr : SOKw A (WD16 (by omega) qc)
      (fun ρ₃ : Env (fig8StT (ℓ := ℓ) (Pt := Pt) :: .opt (fig8StT (ℓ := ℓ) (Pt := Pt)) :: Ty.prod stT .bool :: Γ) =>
        ((P (envTl (envTl (envTl ρ₃))) ∧ StPre (envHd (envTl (envTl ρ₃))).1 ∧ True) ∧
          ∀ st, envHd (envTl ρ₃) = some st → SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp capCr fig8CapNat) st) ∧
        SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp capCr fig8CapNat) (envHd ρ₃))
      (lReE (by omega) postCorrE)
      (fun _ res =>
        (BitCodec.encode res.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17 ∧
        (BitCodec.encode (res.1.2.1.map recvResultDec)).length ≤ 8 * ℓ + 1024 ∧
        (BitCodec.encode res.1.2.2).length ≤ 2 ^ 25 + 8 ∧ StPost res.2) (2 ^ 36)) :
    SOKw A (WD16 (by omega) qc) P (lReC (by omega)
      (.bind (.ret (.pair stE qE))
        (.ite guardE (.ret (.pair (.pair .none (.pair .none .none)) (.fst .v0)))
          (.bind qryC (.caseOpt .v0 (.ret (.pair (.pair .none (.pair .none .none)) (.fst .v1)))
            (.ret postCorrE))))))
      (fun _ res => smRTFitsTS ℓ Pt (outerSessTS ℓ) inp res.1 ∧ StPost res.2)
      (Bqry + 2 ^ 36) := by
  let Qcorr : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) stT).denote → Prop :=
    fun res => smRTFitsTS ℓ Pt (outerSessTS ℓ) inp res.1 ∧ StPost res.2
  have hNone0 := (ng (A := A) (qc := qc) (Q := fun _ res => Qcorr res)
    (P := fun ρ₁ : Env (Ty.prod stT .bool :: Γ) => P (envTl ρ₁) ∧ StPre (envHd ρ₁).1 ∧ True)
    (.pair (.pair .none (.pair .none .none)) (.fst .v0)) rfl fun ρ₁ hp₁ _ => by
      simp only [Expr.eval, eval_v0]; exact ⟨smRTFitsTS_none Pt inp, hMono _ hp₁.2.1⟩) <~ Nat.zero_le (Bqry + 2 ^ 36)
  have hNone1 := (ng (A := A) (qc := qc) (Q := fun _ res => Qcorr res)
    (P := fun ρ₂ : Env (.opt (fig8StT (ℓ := ℓ) (Pt := Pt)) :: Ty.prod stT .bool :: Γ) =>
      (P (envTl (envTl ρ₂)) ∧ StPre (envHd (envTl ρ₂)).1 ∧ True) ∧
      ∀ st, envHd ρ₂ = some st → SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp capCr fig8CapNat) st)
    (.pair (.pair .none (.pair .none .none)) (.fst .v1)) rfl fun ρ₂ hp₂ _ => by
      simp only [Expr.eval, eval_v1]; exact ⟨smRTFitsTS_none Pt inp, hMono _ hp₂.1.2.1⟩) <~ Nat.zero_le (2 ^ 36)
  have hSome1 := hPostCorr.conseq (Q' := fun _ res => Qcorr res) (fun _ h => h)
    (fun _ res _ h => ⟨smRTFitsTS_of_arms_lt1M hℓ inp res.1 h.1 h.2.1 h.2.2.1, h.2.2.2⟩) le_rfl
  exact (bindE (Qb := fun _ res => Qcorr res) (liftSessReE_pair_sessOK hst hq)
    (liftSessReC_ite_sessOK (Bbody := Bqry + 2 ^ 36) hGuard hNone0
      ((bindC (Qb := fun _ res => Qcorr res) hQry (liftSessReC_caseOpt_sessOK (Bbody := 2 ^ 36)
        (ng .v0 rfl fun ρ₂ hp₂ _ st hst' => by simp only [eval_v0] at hst'; exact hp₂.2 st hst')
        hNone1 hSome1)) <~ (by omega)))) <~ (by omega)

/-- Unified 8-tuple + `toWireAtomicE` `eLet` wrapper shared by `scPostSendAtomicE` (`#51`) and
`dfPostSendStateE` (`#52`). -/
theorem postSendCore_poly_sessOK {q j Bbody : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty sSig)} {stT outT : Ty sSig} {P : Env Γ → Prop}
    {StPre : stT.denote → Prop} {Qout : outT.denote → Prop}
    (stE : Expr aSessOps Γ stT) (s1E : Expr aSessOps Γ (simMirT ℓ Pt))
    (qBE : Expr aSessOps Γ .bool) (m0E : Expr aSessOps Γ PlainT) (chBE : Expr aSessOps Γ .bool)
    (pq'E : Expr aSessOps Γ (B 32)) (pnE : Expr aSessOps Γ U32)
    (cVE : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (bodyE : Expr aSessOps
      (B 32 :: Ty.prod stT (.prod (simMirT ℓ Pt) (.prod .bool (.prod PlainT (.prod .bool
        (.prod (B 32) (.prod U32 (fig8CtT (ℓ := ℓ) (Pt := Pt)))))))) :: Γ) outT)
    (hst : SOKw A (WD16 (by omega) qc) P (lReE (by omega) stE) (fun _ s => StPre s) 0)
    (hs1 : SOKw A (WD16 (by omega) qc) P (lReE (by omega) s1E)
      (fun _ s1 => SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) s1) 0)
    (hqB : SOKw A (WD16 (by omega) qc) P (lReE (by omega) qBE) (fun _ _ => True) 0)
    (hm0 : SOKw A (WD16 (by omega) qc) P (lReE (by omega) m0E) (fun _ m0 => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m0) 0)
    (hchB : SOKw A (WD16 (by omega) qc) P (lReE (by omega) chBE) (fun _ _ => True) 0)
    (hpq' : SOKw A (WD16 (by omega) qc) P (lReE (by omega) pq'E)
      (fun _ pq' => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq') 0)
    (hpn : SOKw A (WD16 (by omega) qc) P (lReE (by omega) pnE) (fun _ pn => SatE U32 (1, 32) pn) 0)
    (hcV : SOKw A (WD16 (by omega) qc) P (lReE (by omega) cVE)
      (fun _ c => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
        (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) 0)
    (hBody : SOKw A (WD16 (by omega) qc)
      (fun ρ₁ : Env (B 32 :: Ty.prod stT (.prod (simMirT ℓ Pt) (.prod .bool (.prod PlainT (.prod .bool
          (.prod (B 32) (.prod U32 (fig8CtT (ℓ := ℓ) (Pt := Pt)))))))) :: Γ) =>
        (P (envTl (envTl ρ₁)) ∧ StPre (envHd (envTl ρ₁)).1 ∧
         SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) (envHd (envTl ρ₁)).2.1 ∧ True ∧
         SatE PlainT (ℓ / 32 + 1, 8 * ℓ) (envHd (envTl ρ₁)).2.2.2.1 ∧ True ∧
         SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd (envTl ρ₁)).2.2.2.2.2.1 ∧
         SatE U32 (1, 32) (envHd (envTl ρ₁)).2.2.2.2.2.2.1 ∧
         (SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (envHd (envTl ρ₁)).2.2.2.2.2.2.2 ∧
          (sEnc (.bytes 32) (envHd (envTl ρ₁)).2.2.2.2.2.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)) ∧
        SatE (B 32) (honestBytesShp ℓ) (envHd ρ₁) ∧
        (sEnc (.bytes 32) (envHd ρ₁)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72)
      (lReE (by omega) bodyE) (fun _ out => Qout out) Bbody) :
    SOKw A (WD16 (by omega) qc) P (lReE (by omega)
      (eLet (.pair stE (.pair s1E (.pair qBE (.pair m0E (.pair chBE (.pair pq'E (.pair pnE cVE)))))))
        (eLet (toWireAtomicE (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0)))))))) bodyE)))
      (fun _ out => Qout out) (2 ^ 32 + Bbody) := by
  let tupT : Ty sSig := Ty.prod stT (.prod (simMirT ℓ Pt) (.prod .bool (.prod PlainT (.prod .bool
    (.prod (B 32) (.prod U32 (fig8CtT (ℓ := ℓ) (Pt := Pt))))))))
  let P0 : Env (tupT :: Γ) → Prop := fun ρ₀ =>
    P (envTl ρ₀) ∧ StPre (envHd ρ₀).1 ∧
    SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) (envHd ρ₀).2.1 ∧ True ∧
    SatE PlainT (ℓ / 32 + 1, 8 * ℓ) (envHd ρ₀).2.2.2.1 ∧ True ∧
    SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) (envHd ρ₀).2.2.2.2.2.1 ∧
    SatE U32 (1, 32) (envHd ρ₀).2.2.2.2.2.2.1 ∧
    (SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) (envHd ρ₀).2.2.2.2.2.2.2 ∧
      (sEnc (.bytes 32) (envHd ρ₀).2.2.2.2.2.2.2.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
  have hArgs := liftSessReE_pair_sessOK hst (liftSessReE_pair_sessOK hs1 (liftSessReE_pair_sessOK hqB
    (liftSessReE_pair_sessOK hm0 (liftSessReE_pair_sessOK hchB (liftSessReE_pair_sessOK hpq'
      (liftSessReE_pair_sessOK hpn hcV))))))
  have hWire := (toWireAtomicE_poly_sessOK hw64 hw192 hℓ A qc
    (ng (P := P0) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v0))))))) rfl fun ρ₀ hp₀ _ => by
      simp only [Expr.eval, eval_v0]; exact hp₀.2.2.2.2.2.2.2.2)) <~ (by norm_num : _ ≤ 2 ^ 32)
  exact (liftSessReE_letE_sessOK (Qb := fun _ out => Qout out) hArgs
    (liftSessReE_letE_sessOK (Qb := fun _ out => Qout out) hWire hBody)) <~ (by omega)

/-- Unified 11-level halted-send step functor shared verbatim by `simFig8HaltedSendHookC` (`#51`)
and `dfSendStepHaltedC` (`#52`). -/
theorem haltedSendCore_poly_sessOK {qep q k : ℕ}
    (hw64 : 64 ≤ w) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hk0 : 0 < k) (hkq : k ≤ q) (hqep : Fits w qep)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    {Γ : List (Ty sSig)} {stF outLhsT postLhsT : Ty sSig} {P : Env Γ → Prop}
    {StFReach : ℕ → stF.denote → Prop}
    {StHReach : ℕ → (Ty.prod stF (kemTrackT ℓ Pt)).denote → Prop}
    {PostLhs : postLhsT.denote → Prop}
    {PostOut : (Ty.prod outLhsT (Ty.prod stF (kemTrackT ℓ Pt))).denote → Prop}
    (hStFMono : ∀ sf, StFReach (q - k) sf → StFReach (q - k + 1) sf)
    (hStHTo : ∀ st, StHReach k st →
      StFReach (q - k) st.1 ∧ SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (q - k)) st.2)
    (hStHNoop : ∀ st, StHReach k st → StHReach (k - 1) st)
    (hStHFrom : ∀ sf tr, StFReach (q - k + 1) sf →
      SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (q - k + 1)) tr → StHReach (k - 1) (sf, tr))
    (noneLhsE : ∀ {Δ}, Expr aSessOps Δ outLhsT)
    (hngNone : ∀ {Δ}, noGrowE (noneLhsE (Δ := Δ)) = true)
    (hPostNone : ∀ {Δ} (ρ : Env Δ) st, StHReach (k - 1) st → PostOut ((noneLhsE (Δ := Δ)).eval ρ, st))
    (stE : Expr aSessOps Γ (.prod stF (kemTrackT ℓ Pt)))
    (qBE : Expr aSessOps Γ .bool) (m0E : Expr aSessOps Γ PlainT)
    (chalE : Expr aSessOps Γ (.opt PlainT)) (rE : Expr aSessOps Γ (.opt BV512))
    (hst : SOKw A (WD16 (by omega) qc) P (lReE (by omega) stE) (fun _ st => StHReach k st) 0)
    (hqB : SOKw A (WD16 (by omega) qc) P (lReE (by omega) qBE) (fun _ _ => True) 0)
    (hm0 : SOKw A (WD16 (by omega) qc) P (lReE (by omega) m0E) (fun _ _ => True) 0)
    (hchal : SOKw A (WD16 (by omega) qc) P (lReE (by omega) chalE) (fun _ _ => True) 0)
    (hr : SOKw A (WD16 (by omega) qc) P (lReE (by omega) rE) (fun _ _ => True) 0) :
    let inpT : Ty sSig := .prod (.prod stF (kemTrackT ℓ Pt))
       (.prod .bool (.prod PlainT (.prod (.opt PlainT) (.opt BV512))))
     let trPairT : Ty sSig := .prod (kemTrackT ℓ Pt) (kemTrackT ℓ Pt)
     let pubOutT : Ty sSig := .prod (B 32) (lpubT (ℓ := ℓ) (Pt := Pt))
     let pqShp : ℕ × ℕ := (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ)
     let lpubShp : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), ((4, 865), ((1, 256), (3, 577))))
     let Γ0 := inpT :: Γ
     let Γ1 := simMirT ℓ Pt :: Γ0
     let Γ2 := BV512 :: Γ1
     let Γ3 := trPairT :: Γ2
     let Γ4 := Ty.opt BV256 :: Γ3
     let Γ5 := U32 :: Γ4
     let Γ6 := Ty.opt pubOutT :: Γ5
     let Γ7 := pubOutT :: Γ6
     let Γ8 := Ty.opt (fig8CtT (ℓ := ℓ) (Pt := Pt)) :: Γ7
     let Γ9 := fig8CtT (ℓ := ℓ) (Pt := Pt) :: Γ8
     let P0 : Env Γ0 → Prop := fun ρ₀ => P (envTl ρ₀) ∧ StHReach k (envHd ρ₀).1
     let P1 : Env Γ1 → Prop := fun ρ₁ => P0 (envTl ρ₁) ∧ SatE (simMirT ℓ Pt) (simMirMidShp ℓ q (q - k)) (envHd ρ₁)
     let P2 : Env Γ2 → Prop := fun ρ₂ => P1 (envTl ρ₂) ∧ SatE BV512 (2, 512) (envHd ρ₂)
     let P3 : Env Γ3 → Prop := fun ρ₃ => P2 (envTl ρ₃) ∧
       SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (q - k + 1)) (envHd ρ₃).1 ∧
       SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (q - k + 1)) (envHd ρ₃).2
     let P4 : Env Γ4 → Prop := fun ρ₄ => P3 (envTl ρ₄) ∧ SatE (.opt BV256) (1, 256) (envHd ρ₄)
     let P5 : Env Γ5 → Prop := fun ρ₅ => P4 (envTl ρ₅) ∧ SatE U32 (1, 32) (envHd ρ₅)
     let P6 : Env Γ6 → Prop := fun ρ₆ => P5 (envTl ρ₆) ∧
       ∀ out, envHd ρ₆ = some out → SatE (B 32) pqShp out.1 ∧ SatE lpubT lpubShp out.2
     let P7 : Env Γ7 → Prop := fun ρ₇ => P6 (envTl ρ₇) ∧ SatE (B 32) pqShp (envHd ρ₇).1 ∧ SatE lpubT lpubShp (envHd ρ₇).2
     let P8 : Env Γ8 → Prop := fun ρ₈ => P7 (envTl ρ₈) ∧
       ∀ c, envHd ρ₈ = some c → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (q - k + 1))) c ∧
         (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16
     let P9 : Env Γ9 → Prop := fun ρ₉ => P8 (envTl ρ₉) ∧
       SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (q - k + 1))) (envHd ρ₉) ∧
       (sEnc (.bytes 32) (envHd ρ₉).2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16
     ∀ (guard0E : Expr aSessOps Γ0 .bool) (mir0E : Expr aSessOps Γ0 (simMirT ℓ Pt))
       (kemStepC : Comp aSessOps (withAtomicSmp I) Γ2 trPairT)
       (pn4E : Expr aSessOps Γ4 U32)
       (mkPubC : Comp aSessOps (withAtomicSmp I) Γ5 (.opt pubOutT))
       (sendQC : Comp aSessOps (withAtomicSmp I) Γ7 (.opt (fig8CtT (ℓ := ℓ) (Pt := Pt))))
       (postE : Expr aSessOps Γ9 (.prod postLhsT stF))
       (wrapLhsE : Expr aSessOps (.prod postLhsT stF :: Γ9) outLhsT),
       AutoSessOuterdfSimPolyBase.exprNoOpArithConsB 10 mir0E = true → noGrowE wrapLhsE = true →
       (∀ ρ₀, P0 ρ₀ → SatE (simMirT ℓ Pt) (simMirShp ℓ q (q - k)) (mir0E.eval ρ₀)) →
       (∀ (p : (Ty.prod postLhsT stF).denote) (ρ₉ : Env Γ9) tr, PostLhs p.1 →
         StFReach (q - k + 1) p.2 → SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (q - k + 1)) tr →
         PostOut (wrapLhsE.eval (.cons p ρ₉), (p.2, tr))) →
       SOKw A (WD16 (by omega) qc) P0 (lReE (by omega) guard0E) (fun _ _ => True) 0 →
       SOKw A (WD16 (by omega) qc) P1 (lReC (by omega) (Comp.sample (I := withAtomicSmp I) (.base .bv512) .unit))
         (fun _ rq => SatE BV512 (2, 512) rq) 16 →
       SOKw A (WD16 (by omega) qc) P2 (lReC (by omega) kemStepC)
         (fun _ p => SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (q - k + 1)) p.1 ∧
           SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (q - k + 1)) p.2) (2 ^ 40 + 2 ^ 38) →
       SOKw A (WD16 (by omega) qc) (fun ρ : Env (BV512 :: Γ3) => P3 (envTl ρ) ∧ True)
         (lReC (by omega) (Comp.sample (I := withAtomicSmp I) (.base .bv256) .unit))
         (fun _ rc => SatE BV256 (1, 256) rc) 16 →
       SOKw A (WD16 (by omega) qc) P4 (lReE (by omega) pn4E) (fun _ pn => SatE U32 (1, 32) pn) (2 ^ 18) →
       SOKw A (WD16 (by omega) qc) P5 (lReC (by omega) mkPubC)
         (fun _ y => ∀ out, y = some out → SatE (B 32) pqShp out.1 ∧ SatE lpubT lpubShp out.2) (2 ^ 20 + 2 ^ 40) →
       SOKw A (WD16 (by omega) qc) P7 (lReC (by omega) sendQC)
         (fun _ y => ∀ c, y = some c →
           SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (q - k + 1))) c ∧
           (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) (8192 * ℓ + 2 ^ 33) →
       SOKw A (WD16 (by omega) qc) P9 (lReE (by omega) postE)
         (fun _ out => PostLhs out.1 ∧ StFReach (q - k + 1) out.2) (2 ^ 39 + 2 ^ 34) →
       SOKw A (WD16 (by omega) qc) P (lReC (by omega)
         (.bind (.ret (.pair stE (.pair qBE (.pair m0E (.pair chalE rE)))))
           (.ite guard0E (.ret (.pair noneLhsE (.fst .v0)))
             (.caseOpt (mEpMgmtE qep mir0E (.fst (.snd .v0)) (isSomeE (.snd (.snd (.snd (.snd .v0))))))
               (.ret (.pair noneLhsE (.fst .v0)))
               (.ite (.and (isSomeE (.fst (.snd (.snd (.snd .v1))))) (.not (mSafeChE .v0 (.fst (.snd .v1)))))
                 (.ret (.pair noneLhsE (.fst .v1)))
                 (.bind (.caseOpt (.snd (.snd (.snd (.snd .v1))))
                     (Comp.sample (I := withAtomicSmp I) (.base .bv512) .unit) (.ret .v0))
                   (.bind kemStepC
                     (.ite (isSomeE (trE_cand (.fst .v0)))
                       (.ret (.pair noneLhsE (.pair (.fst (.fst .v3)) (.snd .v0))))
                       (.bind (.caseOpt (.snd (.snd (.snd (.snd .v3)))) (.ret .none)
                           (.bind (Comp.sample (I := withAtomicSmp I) (.base .bv256) .unit) (.ret (.some .v0))))
                         (.bind (.ret pn4E)
                           (.bind mkPubC
                             (.caseOpt .v0
                               (.ret (.pair noneLhsE (.pair (.fst (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.snd .v3))))
                               (.bind sendQC
                                 (.caseOpt .v0
                                   (.ret (.pair noneLhsE (.pair (.fst (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
                                     (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))))))
                                   (.ret (eLet postE (.pair wrapLhsE (.pair (.snd .v0)
                                     (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))))))))))))))
         (fun _ out => PostOut out) (8192 * ℓ + 2 ^ 41 + 2 ^ 40) := by
  intro inpT trPairT pubOutT pqShp lpubShp Γ0 Γ1 Γ2 Γ3 Γ4 Γ5 Γ6 Γ7 Γ8 Γ9 P0 P1 P2 P3 P4 P5 P6 P7 P8 P9
    guard0E mir0E kemStepC pn4E mkPubC sendQC postE wrapLhsE hngMir0 hngWrap hmir0 hPostSome
    hGuard0 hDraw512 hKemStep hDraw256 hPn4 hMkPub hSendQ hPostSend
  have hw0 : 0 < w := by omega
  let j := q - k
  have hj : j < q := by omega
  have hRetCand : ∀ {Δ} {P' : Env Δ → Prop} (eSt : Expr aSessOps Δ stF) (eTr : Expr aSessOps Δ (kemTrackT ℓ Pt)) (B0 : ℕ),
      noGrowE eSt = true → noGrowE eTr = true →
      (∀ ρ, P' ρ → StFReach j (eSt.eval ρ) ∧ SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) (eTr.eval ρ)) →
      SOKw A (WD16 hw0 qc) P' (lReC hw0 (.ret (.pair noneLhsE (.pair eSt eTr)))) (fun _ out => PostOut out) B0 :=
    fun eSt eTr B0 h1e h2e hP' =>
      (ng (.pair noneLhsE (.pair eSt eTr)) (by simp only [noGrowE, hngNone, h1e, h2e, Bool.and_self]) fun ρ hp _ =>
        let ⟨h1, h2⟩ := hP' ρ hp; hPostNone ρ _ (hStHFrom _ _ (hStFMono _ h1) h2)) <~ (Nat.zero_le B0)
  have hSomeCt := (liftSessReE_letE_sessOK (Qb := fun _ out => PostOut out) hPostSend
    (ng (.pair wrapLhsE (.pair (.snd .v0) (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
      (by simp only [noGrowE, hngWrap, Expr.v0, Bool.and_self]) fun ρ₁₀ hp₁₀ _ => by
        rcases ρ₁₀ with _ | ⟨p, ρ₉⟩
        simp only [Expr.eval, get_zero_eq_envHd, get_succ_eq_envTl]
        exact hPostSome p ρ₉ _ hp₁₀.2.1 hp₁₀.2.2 hp₁₀.1.1.1.1.1.1.1.2.1)) <~ (by norm_num : _ ≤ 2 ^ 39 + 2 ^ 35)
  have hCaseCt := (liftSessReC_caseOpt_sessOK
    (Qa := fun _ c => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
      (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (ng (P := P8) .v0 rfl fun ρ₈ hp₈ _ c hc => by simp only [eval_v0] at hc; exact hp₈.2 c hc)
    (hRetCand (.fst (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
      (.snd (.var (.succ (.succ (.succ (.succ (.succ .zero))))))) (2 ^ 39 + 2 ^ 35) rfl rfl fun ρ₈ hp₈ => by
      simp only [Expr.eval, get_zero_eq_envHd, get_succ_eq_envTl]
      exact ⟨(hStHTo _ hp₈.1.1.1.1.1.1.1.1.2).1, hp₈.1.1.1.1.1.2.2⟩) hSomeCt) <~ (Nat.zero_add _).le
  have hCasePub := (liftSessReC_caseOpt_sessOK
    (Qa := fun _ (out : pubOutT.denote) => SatE (B 32) pqShp out.1 ∧ SatE lpubT lpubShp out.2)
    (ng (P := P6) .v0 rfl fun ρ₆ hp₆ _ out hout => by simp only [eval_v0] at hout; exact hp₆.2 out hout)
    (hRetCand (.fst (.fst (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
      (.snd .v3) (8192 * ℓ + 2 ^ 33 + (2 ^ 39 + 2 ^ 35)) rfl rfl fun ρ₆ hp₆ => by
      simp only [Expr.eval, Expr.v3, get_zero_eq_envHd, get_succ_eq_envTl]
      exact ⟨(hStHTo _ hp₆.1.1.1.1.1.1.2).1, hp₆.1.1.1.2.2⟩)
    (bindC (Qb := fun _ out => PostOut out) hSendQ hCaseCt)) <~ (Nat.zero_add _).le
  let Bafter : ℕ := 8192 * ℓ + 2 ^ 40 + 2 ^ 39 + 2 ^ 36
  have hAfterKem := (liftSessReC_ite_sessOK (Bbody := Bafter)
    (ngT (P := P3) (isSomeE (trE_cand (.fst .v0))))
    (hRetCand (.fst (.fst .v3)) (.snd .v0) Bafter rfl rfl fun ρ₃ hp₃ => by
      simp only [Expr.eval, eval_v0, eval_v3]; exact ⟨(hStHTo _ hp₃.1.1.1.2).1, hp₃.2.2⟩)
    ((bindC (Qb := fun _ out => PostOut out)
        (drawRcOpt_poly_sessOK hw64 A qc (P := P3) (rOpt := .snd (.snd (.snd (.snd .v3)))) rfl hDraw256)
      (bindE (Qb := fun _ out => PostOut out) hPn4
        (bindC (Qb := fun _ out => PostOut out) hMkPub hCasePub))) <~
      (by dsimp only [Bafter]; clear * -; omega))) <~ (Nat.zero_add _).le
  let Btot : ℕ := 8192 * ℓ + 2 ^ 41 + 2 ^ 40
  have hKemAll := (bindC (Qb := fun _ out => PostOut out)
      (drawRq_poly_sessOK hw64 A qc (P := P1) (rOpt := .snd (.snd (.snd (.snd .v1)))) rfl hDraw512)
    (bindC (Qb := fun _ out => PostOut out) hKemStep hAfterKem)).conseq (B' := Btot)
    (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [Bafter, Btot]; clear * -; omega)
  have hRet0 : SOKw A (WD16 hw0 qc) P0 (lReC hw0 (.ret (.pair noneLhsE (.fst .v0)))) (fun _ out => PostOut out) Btot :=
    (ng (.pair noneLhsE (.fst .v0)) (by simp only [noGrowE, hngNone, Expr.v0, Bool.and_self]) fun ρ₀ hp₀ _ => by
      simp only [Expr.eval, eval_v0]; exact hPostNone ρ₀ _ (hStHNoop _ hp₀.2)) <~ (Nat.zero_le Btot)
  have hRet1 : SOKw A (WD16 hw0 qc) P1 (lReC hw0 (.ret (.pair noneLhsE (.fst .v1)))) (fun _ out => PostOut out) Btot :=
    (ng (.pair noneLhsE (.fst .v1)) (by simp only [noGrowE, hngNone, Expr.v1, Bool.and_self]) fun ρ₁ hp₁ _ => by
      simp only [Expr.eval, eval_v1]; exact hPostNone ρ₁ _ (hStHNoop _ hp₁.1.2)) <~ (Nat.zero_le Btot)
  have hInp0 := (liftSessReE_pair_sessOK hst (liftSessReE_pair_sessOK hqB
    (liftSessReE_pair_sessOK hm0 (liftSessReE_pair_sessOK hchal hr)))).conseq
    (Q' := fun _ (inp : inpT.denote) => StHReach k inp.1) (B' := 0) (fun _ h => h) (fun _ _ _ h => h.1) le_rfl
  exact (bindE (Qb := fun _ out => PostOut out) hInp0
    (liftSessReC_ite_sessOK (Bbody := Btot) hGuard0 hRet0
      ((liftSessReC_caseOpt_sessOK (Bbody := Btot)
        (mEpMgmtE_poly_sessOK hw64 hq32 hj hqep A qc (P := P0) mir0E (.fst (.snd .v0))
          (isSomeE (.snd (.snd (.snd (.snd .v0))))) hngMir0 rfl rfl hmir0) hRet0
        ((liftSessReC_ite_sessOK (Bbody := Btot)
          (unsafeCh_poly_sessOK (q := q) (j := j) hw64 hq32 hj.le A qc (P := P1)
            (chE := .fst (.snd (.snd (.snd .v1)))) (s1E := .v0) (qE := .fst (.snd .v1)) rfl rfl rfl
            fun ρ₁ hp₁ => by simp only [eval_v0]; exact hp₁.2) hRet1 hKemAll) <~ (Nat.zero_add _).le)) <~
        (Nat.zero_add _).le))) <~ (by dsimp only [Btot]; omega)

/-! ## §5. Shared Target-Polymorphic Receive Composite Step Functors -/

/-- Unified `caseOpt`/`caseSum` challenge-answer dispatch shared by `onAnswerPureAtomicC`,
`semResyncAtomicC` (`#51`), and `fwdAfterChal_sessOK` (`#52`). -/
theorem caseChalAns_poly_sessOK {hw0 : 0 < w} {B : ℕ}
    {A : AnsPred (reSampI sBaseI (sReFn hw0))} {qc : QueryCode sBaseI}
    {Γ : List (Ty sSig)} {outT : Ty sSig} {P : Env Γ → Prop}
    {Qrr : Env Γ → (Ty.prod .nat (.prod .nat (.opt (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)))).denote → Prop}
    {Qout : outT.denote → Prop}
    (optE : Expr aSessOps Γ (.opt (smRrT (ℓ := ℓ) (Pt := Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT))))
    (ref0E : Expr aSessOps Γ outT)
    (refLE : Expr aSessOps
      (.unit :: smRrT (ℓ := ℓ) (Pt := Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT) :: Γ) outT)
    (acceptC : Comp aSessOps (withAtomicSmp I)
      (Ty.prod .nat (.prod .nat (.opt (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT))) ::
        smRrT (ℓ := ℓ) (Pt := Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT) :: Γ) outT)
    (hopt : SOKw A (WD16 hw0 qc) P (lReE hw0 optE)
      (fun ρ opt => ∀ v, opt = some v → ∀ rr, v = .inr rr → Qrr ρ rr) 0)
    (href0 : SOKw A (WD16 hw0 qc) P (lReE hw0 ref0E) (fun _ out => Qout out) B)
    (hrefL : SOKw A (WD16 hw0 qc) (fun ρ => P (envTl (envTl ρ))) (lReE hw0 refLE) (fun _ out => Qout out) B)
    (hacc : SOKw A (WD16 hw0 qc)
      (fun ρ => P (envTl (envTl ρ)) ∧ Qrr (envTl (envTl ρ)) (envHd ρ))
      (lReC hw0 acceptC) (fun _ out => Qout out) B) :
    SOKw A (WD16 hw0 qc) P
      (lReC hw0 (.caseOpt optE (.ret ref0E) (.caseSum .v0 (.ret refLE) acceptC)))
      (fun _ out => Qout out) B := by
  let chalRrT := smRrT (ℓ := ℓ) (Pt := Pt) (.prod (lpubT (ℓ := ℓ) (Pt := Pt)) PlainT)
  let P1 : Env (chalRrT :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ ∀ rr, envHd ρ₁ = .inr rr → Qrr (envTl ρ₁) rr
  have hsum := (liftSessReC_caseSum_qFree_sessOK (Bbody := B) (Q := fun _ out => Qout out) rfl
    (ng (P := P1) (Q := fun ρ₁ (v : chalRrT.denote) =>
      (∀ u, v = .inl u → True) ∧ (∀ rr, v = .inr rr → Qrr (envTl ρ₁) rr)) .v0 rfl
      fun ρ₁ hp₁ _ => by simp only [eval_v0]; exact ⟨fun _ _ => trivial, hp₁.2⟩)
    (hrefL.conseq (fun _ h => h.1.1) (fun _ _ _ h => h) le_rfl)
    (hacc.conseq (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ h => h) le_rfl)) <~ (Nat.zero_add B).le
  exact (liftSessReC_caseOpt_sessOK (Bbody := B) (Q := fun _ out => Qout out) hopt href0 hsum) <~
    (Nat.zero_add B).le

/-- Unified `inTransitHonest` → `.dl`/`.ij` challenge switch shared by `semFwdAnswerAtomicC` (`#51`)
and `fwdAnswerC` (`#52`). -/
theorem dlIjChalSwitch_poly_sessOK [Inhabited Pt] {q j W_cap Bchal : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
    (L : ℕ) (hL : Fits w L) (hWio : Fits w (400 * W_cap + 2 ^ 31))
    {Γ : List (Ty sSig)} {τ resT : Ty sSig} {P : Env Γ → Prop}
    {Qs : Env Γ → τ.denote → Prop} {Qres : resT.denote → Prop}
    {sE : Expr aSessOps Γ τ} {qBE : Expr aSessOps Γ .bool}
    {c'E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
    (getBase : Expr aSessOps (Ty.prod τ (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt))) :: Γ) (simBaseT ℓ Pt))
    (hngBase : noGrowE getBase = true)
    (dlC ijC : Comp aSessOps (withAtomicSmp I) Γ resT)
    (hs : SOKw A (WD16 (by omega) qc) P (lReE (by omega) sE) Qs 0)
    (hq : SOKw A (WD16 (by omega) qc) P (lReE (by omega) qBE) (fun _ _ => True) 0)
    (hc : SOKw A (WD16 (by omega) qc) P (lReE (by omega) c'E) (fun _ c' => c'.2.2.1.1.length ≤ W_cap) 0)
    (hBaseSat : ∀ ρ s b c', P ρ → Qs ρ s →
      SatE (simBaseT ℓ Pt) (simBaseShpAmb ℓ q j (natCap (j + 1)))
        (getBase.eval (.cons (t := Ty.prod τ (.prod .bool (fig8CtT (ℓ := ℓ) (Pt := Pt)))) (s, (b, c')) ρ)))
    (hdl : SOKw A (WD16 (by omega) qc) P (lReC (by omega) dlC) (fun _ y => Qres y) Bchal)
    (hij : SOKw A (WD16 (by omega) qc) P (lReC (by omega) ijC) (fun _ y => Qres y) Bchal) :
    SOKw A (WD16 (by omega) qc) P (lReC (by omega)
      (.ite (eLet (.pair sE (.pair qBE c'E))
        (.and (.anyB L (ssHonest getBase) (eqFig8CAtomicE (.snd .v0) (.snd (.snd .v1))))
          (.caseOpt (mInTransitE L (ssMir getBase) (.not (.fst (.snd .v0)))
            (toWireAtomicE (.snd (.snd .v0)))) (.bool false) (.bool true))))
        dlC ijC))
      (fun _ y => Qres y) (L * (300 * ℓ + 2 ^ 29) + 100 * W_cap + 2 ^ 20 + Bchal) :=
  (liftSessReC_ite_sessOK (Bbody := Bchal)
    (inTransitHonestCore_poly_sessOK (q := q) (j := j) (W_cap := W_cap)
      hw64 hw192 hPt hℓ A qc hSuite L hL hWio getBase hngBase hs hq hc hBaseSat)
    hdl hij) <~ (by omega)

/-- Unified `¬eqFig8CAtomicE c1 c2 ∧ isDel ∧ ¬mSafeInjE mir` guard shared by `semFwdHookAtomicC` (`#51`)
and `fwdHookC` (`#52`). -/
theorem eqCDelNotSafe_poly_sessOK [Inhabited Pt] {q j W_cap : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (hSuite : PolyPrimQuerySuite C K Dh encPt encT decT lam I w (by omega) A qc)
    (hW100 : Fits w (100 * W_cap + 2 ^ 30)) (hncj3 : Fits w (natCap j + 3))
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (c1E c2E : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt)))
    (isDelE : Expr aSessOps Γ .bool) (mirE : Expr aSessOps Γ (simMirT ℓ Pt))
    (hng1 : noGrowE c1E = true) (hng2 : noGrowE c2E = true)
    (hngD : noGrowE isDelE = true) (hngM : noGrowE mirE = true)
    (hpre : ∀ ρ, P ρ → (c1E.eval ρ).2.2.1.1.length ≤ L_honest ℓ ∧
      (c2E.eval ρ).2.2.1.1.length ≤ W_cap ∧ SatE (simMirT ℓ Pt) (simMirShp ℓ q j) (mirE.eval ρ)) :
    SOKw A (WD16 (by omega) qc) P
      (lReE (by omega) (.and (.not (eqFig8CAtomicE c1E c2E)) (.and isDelE (.not (mSafeInjE mirE)))))
      (fun ρ b => b = true → isDelE.eval ρ = true) (150 * ℓ + 2 ^ 28) :=
  (liftSessReE_and_sessOK
    (liftSessReE_not_sessOK (Q := fun _ _ => True)
      (eqFig8CAtomicE_poly_sessOK hw64 hw192 hPt hℓ A qc hSuite W_cap hW100
        (ng c1E hng1 fun ρ hp _ => (hpre ρ hp).1) (ng c2E hng2 fun ρ hp _ => (hpre ρ hp).2.1)))
    (liftSessReE_and_sessOK (ng (Q := fun ρ b => b = isDelE.eval ρ) isDelE hngD fun _ _ _ => rfl)
      (liftSessReE_not_sessOK (Q := fun _ _ => True)
        (mSafeInjE_sessOK q j hncj3 (ng mirE hngM fun ρ hp _ => (hpre ρ hp).2.2))))).conseq
    (fun _ h => h) (fun _ _ _ ⟨_, _, hbEq, _, ⟨_, _, hb2Eq, h21, _⟩⟩ hb => by
      rw [hbEq] at hb; have hb2 := ((Bool.and_eq_true _ _).mp hb).2
      rw [hb2Eq] at hb2; exact h21.symm.trans ((Bool.and_eq_true _ _).mp hb2).1) (by omega)

/-- Shared arithmetic closing the `outerSessXS ℓ n q` receive-arm budget for both `#51` and `#52`. -/
theorem outerSessXS_recv_budget_le {ℓ n q Bfind Bhook Bchal Bcrypto : ℕ}
    (hℓ : ℓ < 10 ^ 6)
    (hFind : Bfind ≤ q * (150 * ℓ + 2 ^ 27) + 2 ^ 20)
    (hHook : Bhook ≤ q * (900 * ℓ + 2 ^ 31) + 4117 * L_inj ℓ n + 120000 * ℓ + Bchal + Bcrypto + 2 ^ 40 + 2 ^ 24)
    (hChal : Bchal ≤ 136 * n + 3264 * ℓ + 2 ^ 32)
    (hCrypto : Bcrypto ≤ 1800 * L_inj ℓ n + 2 ^ 40 * (q + 2)) :
    Bfind + (Bhook + 2 ^ 34) ≤ outerSessXS ℓ n q := by
  have hqLoop : q * (150 * ℓ + 2 ^ 27) + q * (900 * ℓ + 2 ^ 31) ≤ 2 ^ 32 * (q + 2) := by
    rw [← Nat.mul_add]
    exact (Nat.mul_le_mul_left q (by omega)).trans
      ((Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left (2 ^ 32) (Nat.le_add_right q 2)))
  have hLinj : 5917 * L_inj ℓ n ≤ 658 * n + 35502 * ℓ + 5917 * 2 ^ 22 := by
    dsimp only [L_inj, L_honest]; have := Nat.mul_div_le n 9; omega
  dsimp only [outerSessXS]; linarith

/-- Unified halted receive arm `SessOK` (`findRevHonestIdxE` → `callHookC` → pack `(smRT, (st', tr'))`)
shared by `simHaltedStepDispatchC_recv_opCap_sessOK` (`#51`) and `dfStepHaltedC_recv_sessOK` (`#52`). -/
theorem haltedRecvArm_poly_sessOK {n q k Bfind Bhook Bchal Bcrypto : ℕ}
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (A : AnsPred (reSampI sBaseI (sReFn (by omega)))) (qc : QueryCode sBaseI)
    (inp : (SessG ℓ).Domain) {Γ : List (Ty sSig)} {stF : Ty sSig}
    {P : Env Γ → Prop} {StFPost : stF.denote → Prop}
    {StHPost : (Ty.prod stF (kemTrackT ℓ Pt)).denote → Prop}
    (hStHPack : ∀ sf tr, StFPost sf →
      SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (q - k + 1)) tr → StHPost (sf, tr))
    (jOptE : Expr aSessOps Γ (.opt .nat))
    (callHookC : Comp aSessOps (withAtomicSmp I) (.opt .nat :: Γ)
      (.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) stF))
    (trNextE : Expr aSessOps
      (.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) stF :: .opt .nat :: Γ) (kemTrackT ℓ Pt))
    (hjOpt : SOKw A (WD16 (by omega) qc) P (lReE (by omega) jOptE) (fun _ _ => True) Bfind)
    (hHook : SOKw A (WD16 (by omega) qc) (fun ρ₁ : Env (.opt .nat :: Γ) => P (envTl ρ₁) ∧ True)
      (lReC (by omega) callHookC)
      (fun _ out => SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
        ((), (natCap (q - k + 1), (natCap (q - k + 1), (ℓ / 32 + 1, 8 * ℓ)))) out.1 ∧ StFPost out.2) Bhook)
    (htrNext : SOKw A (WD16 (by omega) qc)
      (fun ρ₂ : Env (.prod (.opt (recvResultT (ℓ := ℓ) (Pt := Pt))) stF :: .opt .nat :: Γ) =>
        (P (envTl (envTl ρ₂)) ∧ True) ∧
        SatE (.opt (recvResultT (ℓ := ℓ) (Pt := Pt)))
          ((), (natCap (q - k + 1), (natCap (q - k + 1), (ℓ / 32 + 1, 8 * ℓ)))) (envHd ρ₂).1 ∧
        StFPost (envHd ρ₂).2)
      (lReE (by omega) trNextE)
      (fun _ tr => SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (q - k + 1)) tr) (2 ^ 34))
    (hFindLe : Bfind ≤ q * (150 * ℓ + 2 ^ 27) + 2 ^ 20)
    (hHookLe : Bhook ≤ q * (900 * ℓ + 2 ^ 31) + 4117 * L_inj ℓ n + 120000 * ℓ + Bchal + Bcrypto + 2 ^ 40 + 2 ^ 24)
    (hChalLe : Bchal ≤ 136 * n + 3264 * ℓ + 2 ^ 32)
    (hCryptoLe : Bcrypto ≤ 1800 * L_inj ℓ n + 2 ^ 40 * (q + 2)) :
    SOKw A (WD16 (by omega) qc) P (lReC (by omega)
      (.bind (.ret jOptE) (.bind callHookC
        (.ret (.pair (.pair .none (.pair (.fst .v0) .none)) (.pair (.snd .v0) trNextE))))))
      (fun _ v => StHPost v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1) (outerSessXS ℓ n q) := by
  have hjLt : q - k < q := by omega
  let outT := Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) (GhostStT (ℓ := ℓ) (Pt := Pt))) (.prod stF (kemTrackT ℓ Pt))
  have hPack := (liftSessReE_pair_sessOK
    (ng (Q := fun _ v1 => smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v1)
      (.pair .none (.pair (.fst .v0) .none)) rfl fun ρ₂ hp₂ _ => by
        simp only [Expr.eval, eval_v0]; exact smRTFitsTS_recv_arm_poly hℓ hq32 hjLt inp _ hp₂.2.1)
    (liftSessReE_pair_sessOK
      (ng (Q := fun _ sf => StFPost sf) (.snd .v0) rfl fun ρ₂ hp₂ _ => by
        simp only [Expr.eval, eval_v0]; exact hp₂.2.2) htrNext)).conseq
    (Q' := fun _ (v : outT.denote) => StHPost v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
    (B' := 2 ^ 34) (fun _ h => h) (fun _ _ _ ⟨hsmR, hsf, htr⟩ => ⟨hStHPack _ _ hsf htr, hsmR⟩) (by omega)
  exact (bindE (Qb := fun _ (v : outT.denote) => StHPost v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
    hjOpt (bindC (Qb := fun _ (v : outT.denote) => StHPost v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1) hHook hPack)) <~
    outerSessXS_recv_budget_le hℓ hFindLe hHookLe hChalLe hCryptoLe

end PolyStep

end Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep
