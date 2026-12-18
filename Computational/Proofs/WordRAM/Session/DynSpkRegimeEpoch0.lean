/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module
public import Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0Kit  -- proof-setup: allow-public-import E0GsFit, SessCoinTightRuntimeBounds, and v1SessionRedsHaltedClamped appear in public #25/#26 theorems
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimHooks
import Computational.Proofs.E2E.Dsl.DrSessionSimRecv
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init
import Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step
import Computational.Proofs.Game.PromotedCostedReds.UniformStartDistinguisherProg
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.SessionCostedHalt
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Session.DynSpkRegimeKemDl
import Computational.Proofs.WordRAM.Session.OuterDFPrngOps
import Computational.Proofs.WordRAM.Session.SessLiftSOK
import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators
import Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv
import Computational.Proofs.WordRAM.Session.SpkDrSimDrSend
import Computational.Proofs.WordRAM.Session.SpkDrSimSpqr
import Computational.Proofs.WordRAM.Session.SpkEpoch0Side
import Computational.Proofs.WordRAM.Session.SpkExtCode
import Computational.Proofs.WordRAM.Session.SpkLeakSendKem
import Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
import Computational.Proofs.WordRAM.Session.SpkSessCodec
import Computational.Proofs.WordRAM.Session.SpkSessOKLib
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Mathlib.Tactic.Linarith

/-!
# `Session/DynSpkRegimeEpoch0`

**Not trusted.** Unified tight coin-RAM runtime proofs for ledger leaves `#25` (`epoch0Red`) and
`#26` (`uniformStartRed`):
1. Shared `e2eEpMgmtE` / `e2eSafeChE` / `e2eRecordE` bookkeeping (reused by `#27` `SpkLeakSendArm`).
2. Parameterized corrupt, inject, deliver, and send arm certificates sharing `e0CrArm_gen`,
   `ijArm_gen`, `e0DlArm_inner`, `DynSpkRegimeKemDl`, and `SpkLeakSendKem.ok_stepKemFailSendAtomicC`.
3. End-to-end `#25` (`epoch0Red_tightRuntime`) and `#26` (`uniformStartRed_tightRuntime`) assembly.
-/

public section

set_option autoImplicit false

open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (boolEq healedByE leN maxN maxOptE orE otherE pGet pSet posEpoch posEq posIdx
  posSender posTy sendsInE)
open CryptoVerification.E2E (Bytes v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.Costed (e2eOps e2eSig smQT)
open CryptoVerification.E2E.RAM (SessG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp B BV256 BV512 Comp Env Expr Ops PlainT Sig Ty atomicSessionOps
  atomicSig coinOnlyIface e2eSessionCodec)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drDlArmC drIjArmC e2eSamIfNec512C)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eChallContainsE
  e2eCompContainsE e2eCorrAllowedE e2eEpMgmtE e2eGsB e2eGsChall e2eGsComp e2eGsCorrs e2eGsEpoch
  e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSetWin e2eGsSt e2eGsTL e2eGsTrans e2eGsTy e2eGsWin
  e2eInTransitE e2eInWindowE e2eLeakE e2eRecComp e2eRecCt e2eRecMk e2eRecMsg e2eRecPos e2eRecTy
  e2eRecordE e2eSafeChE e2eSendOKE e2eTrivialE recvResultAccE recvResultRejE smRCorrE smRRecvE)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (gpCEps)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRecvOutT)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface coinE2ESamplers
  liftCompCoins liftCtx liftExpr liftTy liftVar sessPureOp zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.Epoch0DistinguisherProg (epoch0CorrOKE
  epoch0CrArmC epoch0IjArmC)
open Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step (dlArmTrackC epoch0HaltedStTy
  epoch0OracleStepTrackC kemSessionTrackT liftGsArmTrackC postSendE2EC postSendInTy preSendE2EC
  preSendInTy preSendOutTy sendOrChallTrackC sendReqATy smRATy)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Prog (uniformStartRedHalted
  uniformStartHaltedFinishE)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init (callSub1C noAliceBelow10E
  r1CrArmC sessionHaltedStTy sub1Ren)
open Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step (classifyQryE
  r1OracleStepTrackC sendArmC sendSomeContC)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub
  (kemOnDeliverPostAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrCost (trE_cand)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork loopX)
open Computational.Proofs.SessionCostedHalt (qepClamp)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeKemDl (e0FindStepB e0_kemOnDeliverPost
  fw_findRevHonestWiresIdx_e0 fw_findRevHonestWiresIdx_poly)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (aEnc_bytes_length)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (CtxOK GhostSnapTightW
  exprFitsW_of_trivFits exprTrivFits exprTrivFits_liftExpr exprWork_le_zero_of_noOp
  exprWork_sessPureOp_le fitsW_of_lt64 ok_bind ok_caseOpt ok_caseSum ok_ite ok_monoB ok_noOpE
  ok_pairE ok_postQ ok_pureE ok_trivE)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrRecv (ok_drReceiveC)
open Computational.Proofs.WordRAM.Session.SpkDrSimDrSend (ok_drSendC)
open Computational.Proofs.WordRAM.Session.SpkDrSimSpqr (coinE2ECompLift)
open Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0Kit (E0DlArmCert E0GsArmCert E0GsFit
  E0KemTrFit E0Reach E0RecFit E0RespFit E0StFit E0StepCert E0TrackFit e0Base e0Blob e0Cap e0CrArm_gen
  e0Ctx e0FinCert e0Grow e0IjElseB e0IjRefuseB e0IjRefuseBranch_ok e0IjRefuse_ok e0IjScanB
  e0IjScanB_le e0InitCert e0KemDlB e0KemTrFit_mono e0KemTrFit_of_trackFit e0Reach_valFitsW e0SendB
  e0SendB_le_XS e0TrackFit_blob e0TrackFit_cons e0TrackFit_post e0TrackFit_swap e0_bv256_fit
  e0_capFit e0_inTransit_mem e0_ok_call1C e0_qenc_ch e0_qenc_dl e0_qenc_ij e0_qenc_tr
  e0_qenc_valFitsW epoch0Red_tightRuntime_of_certs exprConstMax exprFitsW_of_shapeOK
  exprNoOp_of_shapeOK exprShapeOK exprTrivFits_renExpr_aops fw_e2eAcceptE fw_e2eTrivialA
  fw_inTransitScan ij_eval_liftExpr_pair)
open Computational.Proofs.WordRAM.Session.SpkEpoch0Side (e0_hnW_of_widthOK)
open Computational.Proofs.WordRAM.Session.SpkExtCode (v1SessionRedsHaltedClamped_uniformStartRed)
open Computational.Proofs.WordRAM.Session.SpkLeakSendKem (ok_stepKemFailSendAtomicC)
open Computational.Proofs.WordRAM.Session.SpkOuterCoinRedOps
  (v1SessionRedsHaltedClamped_uniformStartRed_redOps_spqrSplit)
open Computational.Proofs.WordRAM.Session.SpkSessCodec (smRBits)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (GhostSnapWFW SessCoinTightRuntimeBounds
  SpkLiftCtx ghostSnapWFW_ioW_split ghostSnapWFW_valFitsW_parts renComp_eq_renameM
  sessCoinTightRuntimeBounds_of_sessOK smRBits_length_le_spkSessRespCap)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (spkSessRespCap spkSessXF spkSessXS)

namespace Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0

private theorem fits_le40 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 40) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

private theorem fits_le41 {w x : ℕ} (hw : 64 ≤ w) (h : x ≤ 2 ^ 41) : Fits w x :=
  lt_of_le_of_lt h (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hw))

local macro "ep0_cmax" : tactic => `(tactic| (
  simp only [exprConstMax, liftExpr, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Expr.v4, smRRecvE,
    smRCorrE, recvResultRejE, recvResultAccE, e2eGsWin, e2eGsSt, e2eGsSetWin, e2eGsMk, e2eGsB,
    e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks,
    e2eGsCorrs, e2eCompContainsE, e2eChallContainsE, e2eCorrAllowedE, e2eInWindowE,
    Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eCorrOKE,
    Computational.Proofs.Game.PromotedCostedReds.UniformStartDistinguisherProg.noAliceBelow10E,
    noAliceBelow10E, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt, e2eRecComp, e2eSendOKE,
    maxOptE, maxN, leN, posEq, posEpoch, posSender, posIdx, pGet, pSet, orE, otherE, boolEq,
    sendsInE, max_le_iff, Nat.zero_le, true_and, and_true]
  first | done | omega | (norm_num; done) | (norm_num at *; omega)))

local macro "ep0_fit" h:term : term =>
  `(exprFitsW_of_shapeOK _ _ rfl (fits_le41 $h (by ep0_cmax)) _)

private abbrev EGs {ℓ : ℕ} := CryptoVerification.E2E.Costed.GhostStT (ℓ := ℓ)
private abbrev EB32 {ℓ : ℕ} := CryptoVerification.E2E.Costed.B (ℓ := ℓ) 32
private abbrev EPl {ℓ : ℕ} := CryptoVerification.E2E.Costed.PlainT (ℓ := ℓ)
private abbrev EBV256 {ℓ : ℕ} := CryptoVerification.E2E.Costed.BV256 (ℓ := ℓ)
private abbrev EBV512 {ℓ : ℕ} := CryptoVerification.E2E.Costed.BV512 (ℓ := ℓ)
private abbrev U0PreIn (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step.preSendInTy ℓ
private abbrev U0PreOut (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step.preSendOutTy ℓ

/-! ## §1. Shared `e2eEpMgmtE` / `e2eSafeChE` / `e2eRecordE` Bookkeeping (Reused by `#27`) -/

section SendGsBookkeeping

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

omit [BitCodec Pt] in
private theorem eval_ite_le {Γ : List (Ty ESig)} {t : Ty ESig}
    (c : Expr EOps Γ .bool) (a b : Expr EOps Γ t) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (LE (.ite c a b)).eval ρ = if (LE c).eval ρ = true then (LE a).eval ρ else (LE b).eval ρ := rfl

omit [BitCodec Pt] in
private theorem eval_letE_le {Γ : List (Ty ESig)} {t₁ t₂ : Ty ESig}
    (a : Expr EOps Γ t₁) (b : Expr EOps (t₁ :: Γ) t₂) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (LE (.letE a b)).eval ρ = (LE b).eval (.cons ((LE a).eval ρ) ρ) := rfl

private theorem fw_triv (hw64 : 64 ≤ w) {Γ : List (Ty ESig)} {t : Ty ESig}
    (e : Expr EOps Γ t) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (h : exprTrivFits (LE e) = true := by rfl) :
    exprFitsW w (aEnc ℓ Pt) (LE e) ρ :=
  exprFitsW_of_trivFits hw64 (aEnc ℓ Pt) (LE e) h ρ

private theorem fw_pGet {Γ : List (Ty ESig)} {t : Ty ESig}
    (m : Expr EOps Γ (.prod t t)) (p : Expr EOps Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hm : exprFitsW w (aEnc ℓ Pt) (LE m) ρ) (hp : exprFitsW w (aEnc ℓ Pt) (LE p) ρ) :
    exprFitsW w (aEnc ℓ Pt) (LE (pGet m p)) ρ := by
  unfold pGet; exact ⟨⟨hm, hp⟩, trivial, by split <;> trivial⟩

private theorem fw_pSet {Γ : List (Ty ESig)} {t : Ty ESig}
    (m : Expr EOps Γ (.prod t t)) (p : Expr EOps Γ .bool) (v : Expr EOps Γ t)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hm : exprFitsW w (aEnc ℓ Pt) (LE m) ρ) (hp : exprFitsW w (aEnc ℓ Pt) (LE p) ρ)
    (hv : exprFitsW w (aEnc ℓ Pt) (LE v) ρ) :
    exprFitsW w (aEnc ℓ Pt) (LE (pSet m p v)) ρ := by
  unfold pSet; exact ⟨⟨hm, hp, hv⟩, trivial, by split <;> exact ⟨trivial, trivial⟩⟩

private theorem fw_sendsInE (hw64 : 64 ≤ w) {Γ : List (Ty ESig)}
    (p : Expr EOps Γ .bool) (t : Expr EOps Γ .nat) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hp : exprFitsW w (aEnc ℓ Pt) (LE p) ρ) (ht : exprFitsW w (aEnc ℓ Pt) (LE t) ρ) :
    exprFitsW w (aEnc ℓ Pt) (LE (sendsInE p t)) ρ := by
  have h0 : Fits w 0 := fits_le41 hw64 (by norm_num)
  have h1 : Fits w 1 := fits_le41 hw64 (by norm_num)
  have h2 : Fits w 2 := fits_le41 hw64 (by norm_num)
  unfold sendsInE; exact ⟨⟨hp, ht⟩, trivial, by split <;> exact ⟨⟨h2, trivial⟩, by assumption⟩⟩

private theorem fw_e2eLeakE (hw64 : 64 ≤ w) {Γ : List (Ty ESig)}
    (s : Expr EOps Γ (e2eGsTy ℓ)) (l : Expr EOps Γ .nat) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hl : exprFitsW w (aEnc ℓ Pt) (LE l) ρ)
    {e N : ℕ} (hN : N < 2 ^ 40) (hg : E0GsFit ℓ Pt e N ((LE s).eval ρ))
    (hlv : (LE l).eval ρ ≤ N + 1) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eLeakE s l)) ρ ∧
      ((LE (e2eLeakE s l)).eval ρ).2.2.2.1 = ((LE s).eval ρ).2.2.2.1 ∧
      E0GsFit ℓ Pt e (N + 1) ((LE (e2eLeakE s l)).eval ρ) := by
  have hF : ∀ n, n ≤ 2 ^ 41 → Fits w n := fun n h => fits_le41 hw64 h
  set sv := (LE s).eval ρ
  set lv := (LE l).eval ρ
  have hmax_fw : exprFitsW w (aEnc ℓ Pt) (LE (maxOptE (e2eGsTL (.fst .v0)) (.snd .v0)))
      (.cons (sv, lv) ρ) := by
    unfold maxOptE maxN leN; refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
    split
    · trivial
    · exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, by split <;> trivial⟩
  have h14 := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmv : (LE (maxOptE (e2eGsTL (.fst .v0)) (.snd .v0))).eval (.cons (sv, lv) ρ) ≤ N + 1 := by
    unfold maxOptE maxN leN e2eGsTL
    simp only [liftExpr, Expr.eval, liftVar, Env.get, Expr.v0, Expr.v1]
    rcases htL : sv.2.2.2.2.2.1 with _ | x
    · exact hlv
    · have hx : x ≤ N := hg.2.2.2.2.2.2.1 x htL
      dsimp only
      split_ifs
      · exact hlv
      · exact Nat.le_trans hx (Nat.le_succ N)
  refine ⟨?_, rfl, ?_⟩
  · unfold e2eLeakE e2eGsMk
    exact ⟨⟨hs, hl⟩, hmax_fw, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, ⟨trivial, trivial, hF _ (show sv.2.2.2.2.2.2.2.2.2.2.1.length + 1 ≤ 2 ^ 41 by omega)⟩, trivial⟩
  · have hg1 := hg.mono le_rfl (Nat.le_succ N)
    obtain ⟨hA, hB, h1, h2, h3, h4, _, h6, h7, h8, h9, h10, h11, h12, h13, _, h15, h16, h17⟩ := hg1
    set m := (LE (maxOptE (e2eGsTL (.fst .v0)) (.snd .v0))).eval (.cons (sv, lv) ρ)
    change E0GsFit ℓ Pt e (N + 1) (sv.1, sv.2.1, sv.2.2.1, sv.2.2.2.1, sv.2.2.2.2.1, some m,
      sv.2.2.2.2.2.2.1, sv.2.2.2.2.2.2.2.1, sv.2.2.2.2.2.2.2.2.1, sv.2.2.2.2.2.2.2.2.2.1,
      m :: sv.2.2.2.2.2.2.2.2.2.2.1, sv.2.2.2.2.2.2.2.2.2.2.2)
    refine ⟨hA, hB, h1, h2, h3, h4, ?_, h6, h7, h8, h9, h10, h11, h12, h13, ?_, ?_, h16, h17⟩
    · intro t ht; cases Option.some.inj ht; exact hmv
    · simp only [List.length_cons]; omega
    · intro n hn; simp only [List.mem_cons] at hn
      rcases hn with rfl | hn
      · exact hmv
      · exact h15 n hn

theorem fw_e2eSafeChE (hw64 : 64 ≤ w) {Γ : List (Ty ESig)} (Δ : ℕ) (hΔ : Δ ≤ 2 ^ 39)
    (s : Expr EOps Γ (e2eGsTy ℓ)) (p : Expr EOps Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hp : exprFitsW w (aEnc ℓ Pt) (LE p) ρ)
    (htL : ∀ t, ((LE s).eval ρ).2.2.2.2.2.1 = some t → t ≤ 2 ^ 40) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eSafeChE Δ s p)) ρ := by
  unfold e2eSafeChE healedByE leN
  refine ⟨⟨hs, hp⟩, ⟨trivial, fw_pGet _ _ _ trivial trivial⟩, trivial, ?_⟩
  split
  · trivial
  · rename_i x hx
    exact ⟨trivial, trivial, fits_le41 hw64 (show Δ ≤ 2 ^ 41 by omega),
      fits_le41 hw64 (show x + Δ ≤ 2 ^ 41 from le_trans (Nat.add_le_add (htL x hx) hΔ) (by norm_num))⟩

theorem fw_e2eEpMgmtE (hw64 : 64 ≤ w) {Γ : List (Ty ESig)} (Δ qep : ℕ)
    (hΔ : Δ ≤ 2 ^ 39) (hqep : qep < 2 ^ 39)
    (s : Expr EOps Γ (e2eGsTy ℓ)) (p bad : Expr EOps Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hp : exprFitsW w (aEnc ℓ Pt) (LE p) ρ)
    (hbad : exprFitsW w (aEnc ℓ Pt) (LE bad) ρ)
    {e N : ℕ} (hN : N < 2 ^ 40) (hg : E0GsFit ℓ Pt e N ((LE s).eval ρ)) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eEpMgmtE Δ qep s p bad)) ρ ∧
      ∀ v, (LE (e2eEpMgmtE Δ qep s p bad)).eval ρ = some v → E0GsFit ℓ Pt e (N + 1) v := by
  have hF : ∀ n, n ≤ 2 ^ 41 → Fits w n := fun n h => fits_le41 hw64 h
  set sv := (LE s).eval ρ
  set pv := (LE p).eval ρ
  set bv := (LE bad).eval ρ
  set ρ₁ : Env (liftCtx (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool .bool) :: Γ)) :=
    .cons (sv, pv, bv) ρ
  have hepP : (LE (pGet (e2eGsEpoch (.fst .v0)) (.fst (.snd .v0)))).eval ρ₁ ≤ N := by
    have h1 := hg.2.2.1; have h2 := hg.2.2.2.1
    change (if pv then sv.2.2.2.1.2 else sv.2.2.2.1.1) ≤ N
    cases pv <;> [exact h1; exact h2]
  have hfw_epP : exprFitsW w (aEnc ℓ Pt) (LE (pGet (e2eGsEpoch (.fst .v0)) (.fst (.snd .v0)))) ρ₁ :=
    fw_pGet _ _ ρ₁ (fw_triv hw64 _ _) (fw_triv hw64 _ _)
  have hfw_epNext : exprFitsW w (aEnc ℓ Pt)
      (LE (.add (pGet (e2eGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))) ρ₁ :=
    ⟨hfw_epP, hF 1 (by norm_num), hF _ (Nat.le_trans (Nat.add_le_add_right hepP 1) (by omega))⟩
  have hfw_sends : exprFitsW w (aEnc ℓ Pt)
      (LE (sendsInE (.fst (.snd .v0)) (.add (pGet (e2eGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1)))) ρ₁ :=
    fw_sendsInE hw64 _ _ ρ₁ (fw_triv hw64 _ _) hfw_epNext
  have hfw_safe : exprFitsW w (aEnc ℓ Pt) (LE (e2eSafeChE Δ (.fst .v0) (.fst (.snd .v0)))) ρ₁ :=
    fw_e2eSafeChE hw64 Δ hΔ _ _ ρ₁ (fw_triv hw64 _ _) (fw_triv hw64 _ _)
      (fun t ht => (hg.2.2.2.2.2.2.1 t ht).trans (Nat.le_of_lt hN))
  have hleak := fw_e2eLeakE hw64 (.fst .v0) (.add (pGet (e2eGsEpoch (.fst .v0)) (.fst (.snd .v0))) (.nat 1))
    ρ₁ (fw_triv hw64 _ _) hfw_epNext hN hg (Nat.add_le_add_right hepP 1)
  have hstep : ∀ s1v : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote,
      s1v.2.2.2.1 = sv.2.2.2.1 → E0GsFit ℓ Pt e (N + 1) s1v →
      let ρ₂ : Env (liftCtx (Pt := Pt) (e2eGsTy ℓ :: .prod (e2eGsTy ℓ) (.prod .bool .bool) :: Γ)) :=
        .cons s1v ρ₁
      let s1E : Expr EOps _ (e2eGsTy ℓ) := .v0
      let p1E : Expr EOps _ .bool := .fst (.snd .v1)
      let ep1E : Expr EOps _ .nat := .add (pGet (e2eGsEpoch s1E) p1E) (.nat 1)
      let outE : Expr EOps _ (.opt (e2eGsTy ℓ)) :=
        .some (e2eGsMk (e2eGsSt s1E) (e2eGsB s1E) (e2eGsWin s1E)
          (pSet (e2eGsEpoch s1E) p1E ep1E) (pSet (e2eGsIdx s1E) p1E (.nat 0))
          (e2eGsTL s1E) (e2eGsTrans s1E) (e2eGsChall s1E) (e2eGsComp s1E)
          (e2eGsMaxAcc s1E) (e2eGsLeaks s1E) (e2eGsCorrs s1E))
      exprFitsW w (aEnc ℓ Pt) (LE outE) ρ₂ ∧
        ∀ v, (LE outE).eval ρ₂ = some v → E0GsFit ℓ Pt e (N + 1) v := by
    intro s1v hs1ep hs1fit ρ₂ s1E p1E ep1E outE
    have hep1 : (LE (pGet (e2eGsEpoch s1E) p1E)).eval ρ₂ ≤ N := by
      change (if pv then s1v.2.2.2.1.2 else s1v.2.2.2.1.1) ≤ N
      rw [hs1ep]; exact hepP
    have hfw_ep1 : exprFitsW w (aEnc ℓ Pt) (LE ep1E) ρ₂ :=
      ⟨fw_pGet _ _ ρ₂ (fw_triv hw64 _ _) (fw_triv hw64 _ _), hF 1 (by norm_num),
       hF _ (Nat.le_trans (Nat.add_le_add_right hep1 1) (by omega))⟩
    constructor
    · exact ⟨trivial, trivial, trivial,
        fw_pSet _ _ _ ρ₂ (fw_triv hw64 _ _) (fw_triv hw64 _ _) hfw_ep1,
        fw_pSet _ _ _ ρ₂ (fw_triv hw64 _ _) (fw_triv hw64 _ _) (hF 0 (by norm_num)),
        trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    · intro v hv
      have hv' : v = (s1v.1, s1v.2.1, s1v.2.2.1,
          (if pv then (s1v.2.2.2.1.1, (if pv then s1v.2.2.2.1.2 else s1v.2.2.2.1.1) + 1)
           else ((if pv then s1v.2.2.2.1.2 else s1v.2.2.2.1.1) + 1, s1v.2.2.2.1.2)),
          (if pv then (s1v.2.2.2.2.1.1, 0) else (0, s1v.2.2.2.2.1.2)),
          s1v.2.2.2.2.2.1, s1v.2.2.2.2.2.2.1, s1v.2.2.2.2.2.2.2.1, s1v.2.2.2.2.2.2.2.2.1,
          s1v.2.2.2.2.2.2.2.2.2.1, s1v.2.2.2.2.2.2.2.2.2.2.1, s1v.2.2.2.2.2.2.2.2.2.2.2) :=
        (Option.some.inj hv).symm
      rw [hv']
      obtain ⟨hA, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hs1fit
      refine ⟨hA, hB, ?_, ?_, ?_, ?_, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩
      · cases pv
        · dsimp only [Bool.false_eq_true, ↓reduceIte]
          have h1' := hg.2.2.1; change s1v.2.2.2.1.1 + 1 ≤ N + 1; rw [hs1ep]; exact Nat.add_le_add_right h1' 1
        · exact h1
      · cases pv
        · exact h2
        · dsimp only [↓reduceIte]
          have h2' := hg.2.2.2.1; change s1v.2.2.2.1.2 + 1 ≤ N + 1; rw [hs1ep]; exact Nat.add_le_add_right h2' 1
      · cases pv; exact Nat.zero_le _; exact h3
      · cases pv; exact h4; exact Nat.zero_le _
  unfold e2eEpMgmtE
  constructor
  · refine ⟨⟨hs, hp, hbad⟩, hfw_sends, ?_⟩
    split
    · refine ⟨⟨hF qep (by omega), hfw_epNext⟩, ?_⟩
      split
      · trivial
      · refine ⟨⟨⟨trivial, hfw_safe⟩, ?_⟩, ?_⟩
        · split
          · exact hleak.1
          · trivial
        · rw [eval_ite_le]
          split_ifs
          · exact (hstep _ hleak.2.1 hleak.2.2).1
          · exact (hstep _ rfl (hg.mono le_rfl (Nat.le_succ N))).1
    · exact ⟨⟨hF qep (by omega), hfw_epP⟩, by split <;> trivial⟩
  · intro v hv
    rw [eval_letE_le, eval_ite_le] at hv
    split_ifs at hv with h1
    · rw [eval_ite_le] at hv
      split_ifs at hv with h2
      · cases hv
      · rw [eval_letE_le, eval_ite_le] at hv
        split_ifs at hv with h3
        · exact (hstep _ hleak.2.1 hleak.2.2).2 v hv
        · exact (hstep _ rfl (hg.mono le_rfl (Nat.le_succ N))).2 v hv
    · rw [eval_ite_le] at hv
      split_ifs at hv with h2
      · cases hv
      · cases Option.some.inj hv; exact hg.mono le_rfl (Nat.le_succ N)

theorem fits_e2eRecordE (hw64 : 64 ≤ w) {Γ : List (Ty ESig)} (q Δ : ℕ) (hq : q < 2 ^ 39)
    (hΔ : Δ ≤ 2 ^ 39) (s : Expr EOps Γ (e2eGsTy ℓ)) (p : Expr EOps Γ .bool)
    (st' : Expr EOps Γ CryptoVerification.E2E.Costed.GhostStT) (pos : Expr EOps Γ posTy)
    (msg : Expr EOps Γ CryptoVerification.E2E.Costed.PlainT)
    (ct : Expr EOps Γ (CryptoVerification.E2E.Costed.B 32)) (ch : Expr EOps Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hs : exprFitsW w (aEnc ℓ Pt) (LE s) ρ) (hp : exprFitsW w (aEnc ℓ Pt) (LE p) ρ)
    (hst : exprFitsW w (aEnc ℓ Pt) (LE st') ρ) (hpos : exprFitsW w (aEnc ℓ Pt) (LE pos) ρ)
    (hmsg : exprFitsW w (aEnc ℓ Pt) (LE msg) ρ) (hct : exprFitsW w (aEnc ℓ Pt) (LE ct) ρ)
    (hch : exprFitsW w (aEnc ℓ Pt) (LE ch) ρ)
    {e N : ℕ} (hN : N ≤ 2 ^ 40) (hg : E0GsFit ℓ Pt e N ((LE s).eval ρ)) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eRecordE q Δ s p st' pos msg ct ch)) ρ := by
  have hF : ∀ n, n ≤ 2 ^ 41 → Fits w n := fun n h => fits_le41 hw64 h
  have h6 := hg.2.2.2.2.2.2.2.1; have h8 := hg.2.2.2.2.2.2.2.2.2.1
  have h10 := hg.2.2.2.2.2.2.2.2.2.2.2.1; have htL := hg.2.2.2.2.2.2.1
  unfold e2eRecordE
  refine ⟨⟨hs, hp, hst, hpos, hmsg, hct, hch⟩,
    ⟨fw_e2eSafeChE (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh) (encPt := encPt)
       (lam := lam) hw64 (Γ := _ :: Γ) Δ hΔ (.fst .v0) (.fst (.snd .v0))
       (.cons ((LE (.pair s (.pair p (.pair st' (.pair pos (.pair msg (.pair ct ch))))))).eval ρ) ρ)
      (fw_triv hw64 _ _) (fw_triv hw64 _ _) (fun t ht => (htL t ht).trans hN),
     ep0_fit hw64⟩,
    fw_pSet _ _ _ _ (fw_triv hw64 _ _) (fw_triv hw64 _ _) (fw_triv hw64 _ _),
    fw_triv hw64 _ _, fw_triv hw64 _ _, fw_triv hw64 _ _,
    fw_pSet _ _ _ _ (fw_triv hw64 _ _) (fw_triv hw64 _ _) (fw_triv hw64 _ _),
    fw_triv hw64 _ _,
    ⟨⟨trivial, trivial, trivial, trivial, by split <;> trivial⟩,
     ep0_fit hw64, ?_⟩, ?_, ?_,
    fw_triv hw64 _ _, fw_triv hw64 _ _, fw_triv hw64 _ _⟩
  · apply hF
    simp only [liftExpr, Expr.eval, e2eGsTrans, Expr.v1, liftVar, Env.get, List.length_map,
      List.length_take]; omega
  · refine ⟨fw_triv hw64 _ _, ?_⟩
    split
    · exact ⟨fw_triv hw64 _ _, fw_triv hw64 _ _, hF _ (Nat.le_trans (Nat.add_le_add_right h8 1) (by omega))⟩
    · exact fw_triv hw64 _ _
  · refine ⟨fw_triv hw64 _ _, ?_⟩
    split
    · exact fw_triv hw64 _ _
    · exact ⟨fw_triv hw64 _ _, fw_triv hw64 _ _, hF _ (Nat.le_trans (Nat.add_le_add_right h10 1) (by omega))⟩

theorem e0Fit_e2eRecordE {Γ : List (Ty ESig)} (q Δ : ℕ)
    (s : Expr EOps Γ (e2eGsTy ℓ)) (p : Expr EOps Γ .bool)
    (st' : Expr EOps Γ CryptoVerification.E2E.Costed.GhostStT) (pos : Expr EOps Γ posTy)
    (msg : Expr EOps Γ CryptoVerification.E2E.Costed.PlainT)
    (ct : Expr EOps Γ (CryptoVerification.E2E.Costed.B 32)) (ch : Expr EOps Γ .bool)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    {e N : ℕ} (hg : E0GsFit ℓ Pt e N ((LE s).eval ρ))
    (hstv : GhostSnapTightW ℓ Pt e ((LE st').eval ρ))
    (hpe : ((LE pos).eval ρ).2.1 ≤ N + 1) (hpi : ((LE pos).eval ρ).2.2 ≤ N + 1)
    (hm : (aEnc ℓ Pt .plain ((LE msg).eval ρ)).length ≤ e0Blob ℓ)
    (hc : (aEnc ℓ Pt (.bytes 32) ((LE ct).eval ρ)).length ≤ e0Blob ℓ) :
    E0GsFit ℓ Pt e (N + 1) ((LE (e2eRecordE q Δ s p st' pos msg ct ch)).eval ρ) := by
  unfold e2eRecordE
  simp only [liftExpr, Expr.eval, pSet, posIdx, orE, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt,
    e2eRecComp, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
    e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.v0, Expr.v1, Expr.v2,
    liftVar, Env.get]
  generalize (LE s).eval ρ = sv at hg ⊢; generalize (LE st').eval ρ = stv at hstv ⊢
  generalize (LE pos).eval ρ = posv at hpe hpi ⊢; generalize (LE msg).eval ρ = mv at hm ⊢
  generalize (LE ct).eval ρ = cv at hc ⊢; generalize (LE p).eval ρ = pv
  generalize (LE ch).eval ρ = chv
  rcases sv with ⟨⟨sA, sB⟩, b, win, ⟨eA, eB⟩, ⟨iA, iB⟩, tL, tr, chl, cm, ma, lk, cr⟩
  rcases posv with ⟨ps, pe, pi⟩
  obtain ⟨hA, hB, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := hg
  dsimp only at hA hB h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 hpe hpi
  have h1n : @LE.le ℕ _ eA N := h1; have h2n : @LE.le ℕ _ eB N := h2
  have h3n : @LE.le ℕ _ iA N := h3; have h4n : @LE.le ℕ _ iB N := h4
  have hpen : @LE.le ℕ _ pe (N + 1) := hpe; have hpin : @LE.le ℕ _ pi (N + 1) := hpi
  cases pv <;> cases chv
  all_goals
    simp only [↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?_, Nat.le_succ_of_le h1n, Nat.le_succ_of_le h2n, ?_, ?_,
      fun t ht => Nat.le_succ_of_le (h5 t ht), ?_, ?_, ?_, ?_, ?_, ?_,
      fun i => (h12 i).trans (Nat.add_le_add_right (Nat.le_succ N) _),
      fun i => (h13 i).trans (Nat.add_le_add_right (Nat.le_succ N) _),
      Nat.le_succ_of_le h14, fun n hn => Nat.le_succ_of_le (h15 n hn),
      Nat.le_succ_of_le h16, fun pe hpe => Nat.le_succ_of_le (h17 pe hpe)⟩
    · first | exact hstv | exact hA
    · first | exact hstv | exact hB
    · first | exact hpin | exact Nat.le_succ_of_le h3n
    · first | exact hpin | exact Nat.le_succ_of_le h4n
    · dsimp only; simp only [List.length_cons, List.length_map, List.length_take]; omega
    · dsimp only; intro r hr; simp only [List.mem_cons, List.mem_map] at hr
      rcases hr with rfl | ⟨r0, hr0, rfl⟩
      · exact ⟨hpen, hpin, hm, hc⟩
      · obtain ⟨r1, r2, r3, r4⟩ := h7 r0 (List.mem_of_mem_take hr0)
        exact ⟨r1.trans (Nat.le_succ N), r2.trans (Nat.le_succ N), r3, r4⟩
    · first | exact Nat.le_succ_of_le h8 | exact Nat.succ_le_succ h8
    · first
      | exact fun x hx => ⟨(h9 x hx).1.trans (Nat.le_succ N), (h9 x hx).2.trans (Nat.le_succ N)⟩
      | (dsimp only; intro x hx; simp only [List.mem_cons] at hx
         rcases hx with rfl | hx
         · exact ⟨hpen, hpin⟩
         · exact ⟨(h9 x hx).1.trans (Nat.le_succ N), (h9 x hx).2.trans (Nat.le_succ N)⟩)
    · dsimp only; repeat' split
      all_goals first | exact Nat.le_succ_of_le h10 | exact Nat.succ_le_succ h10
    · dsimp only; repeat' split
      all_goals first
        | exact fun x hx => ⟨(h11 x hx).1.trans (Nat.le_succ N), (h11 x hx).2.trans (Nat.le_succ N)⟩
        | (intro x hx; simp only [List.mem_cons] at hx
           rcases hx with rfl | hx
           · exact ⟨hpen, hpin⟩
           · exact ⟨(h11 x hx).1.trans (Nat.le_succ N), (h11 x hx).2.trans (Nat.le_succ N)⟩)

end SendGsBookkeeping

/-! ## §2. Unified `#25` & `#26` Arm Certificates (`Corr`, `Inj`, `Dl`, `Send`) -/

section Arms

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (hCapFit : Fits w (64 * ℓ + 2 ^ 26))
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)
local notation "ctx0" => e0Ctx ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam

variable {ℓ w Pt C K Dh encPt encT decT lam} in
private theorem ok_callSub1C (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Pa : a.denote → Prop}
    (sub : Comp AOps (withAtomicSmp ctx.I₀) [a] b) (arg : Expr AOps Γ a)
    {Qa : a.denote → b.denote → Prop} {Q : Env Γ → b.denote → Prop} {Barg Bsub B : ℕ}
    (harg : CtxOK ctx P (.ret arg) (fun _ x => Pa x) Barg)
    (hsub : CtxOK ctx (fun ρ₀ => Pa (envHd ρ₀)) sub (fun ρ₀ y => Qa (envHd ρ₀) y) Bsub)
    (hQ : ∀ ρ x y, P ρ → Pa x → Qa x y → Q ρ y) (hB : Barg + Bsub ≤ B := by omega) :
    CtxOK ctx P (callSub1C sub arg) Q B := by
  unfold callSub1C; rw [renComp_eq_renameM]
  refine ok_bind ctx (Qa := fun _ x => Pa x) harg ?_ hB
  exact ctx.ok_renameM (fun ⦃_⦄ v => sub1Ren v) hsub fun ρ' hp' hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨.cons x .nil, hp'.2, ⟨hρ'.1, trivial⟩,
      (fun ⦃_⦄ v => by rcases v with _ | w; rfl; exact nomatch w),
      fun y hy => hQ ρ x y hp'.1 hp'.2 hy⟩

/-! ### Corrupt Arms (`#25` & `#26`) -/

private theorem fw_corrSplitAnyB {epMax : ℕ} (hepFit : Fits w epMax) (hep144 : epMax ≤ 2 ^ 144)
    {Γ : List (Ty ESig)} (gE : Expr EOps Γ EGs)
    (ρ : Env (liftCtx (Pt := Pt) Γ))
    (hg : exprFitsW w (aEnc ℓ Pt) (LE gE) ρ ∧ exprWork (ctx0).W.f (LE gE) ρ ≤ 0)
    (hgwf : GhostSnapWFW epMax ((LE gE).eval ρ)) :
    let e := LE (.anyB 5 (gpCEps (e2ePureOp .ghostStateSplit gE)) (.eqN .v0 (.nat 0)))
    exprFitsW w (aEnc ℓ Pt) e ρ ∧ exprWork (ctx0).W.f e ρ ≤ 2 ^ 33 := by
  intro e
  obtain ⟨hio, hfio⟩ := ghostSnapWFW_ioW_split (ℓ := ℓ) (Pt := Pt) (ctx0).hw64 (ctx0).hw192 hep144 hgwf
  have hval := ghostSnapWFW_valFitsW_parts (ℓ := ℓ) (Pt := Pt) (ctx0).hw64 hepFit hgwf
  have hwk := exprWork_sessPureOp_le ctx0 .ghostStateSplit (LE gE) ρ
  have hcost : AtomicPureOp.cost ℓ .ghostStateSplit = 16 := rfl
  refine ⟨⟨fitsW_of_lt64 (ctx0).hw64 (by decide), ⟨hg.1, hval, hfio⟩,
      fun _ _ => ⟨trivial, fitsW_of_lt64 (ctx0).hw64 (by decide)⟩⟩, ?_⟩
  let xs : List ℕ := (LE (gpCEps (e2ePureOp .ghostStateSplit gE))).eval ρ
  have hloop : loopX 5 xs (fun x => exprWork (ctx0).W.f
      (.eqN .v0 (.nat 0) : Expr AOps (.nat :: liftCtx (Pt := Pt) Γ) .bool) (.cons x ρ)) ≤ 0 :=
    (Computational.Proofs.ReductionDsl.CostAlg.Work.loopX_le_mul 5 0 xs
      fun _ => exprWork_le_zero_of_noOp _
        (.eqN .v0 (.nat 0) : Expr AOps (.nat :: liftCtx (Pt := Pt) Γ) .bool) rfl _).trans
      (by omega)
  have h1 : exprWork (ctx0).W.f e ρ =
      exprWork (ctx0).W.f (sessPureOp .ghostStateSplit (LE gE)) ρ +
      loopX 5 xs (fun x => exprWork (ctx0).W.f
        (.eqN .v0 (.nat 0) : Expr AOps (.nat :: liftCtx (Pt := Pt) Γ) .bool) (.cons x ρ)) := rfl
  rw [h1]; rw [hcost] at hwk; have h0 := hg.2; omega

private noncomputable abbrev e0CrA (q : ℕ) :
    Comp AOps (coinOnlyIface ℓ Pt) [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
  liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl
    (epoch0CrArmC (C := C) (K := K) (decT := decT) (encT := encT)
      (I := coinE2EIface (coinOnlyIface ℓ Pt)) q (Γ := [.prod (e2eGsTy ℓ) .bool]) (.fst .v0) (.snd .v0))

private noncomputable abbrev u0CrA (q : ℕ) :
    Comp AOps (coinOnlyIface ℓ Pt) [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
  liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl
    (r1CrArmC (C := C) (K := K) (decT := decT) (encT := encT)
      (I := coinE2EIface (coinOnlyIface ℓ Pt)) q (Γ := [.prod (e2eGsTy ℓ) .bool]) (.fst .v0) (.snd .v0))

private theorem e0CrArm_cert {q : ℕ} (hq : q < 2 ^ 40) :
    E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (e0CrA ℓ Pt C K Dh encPt encT decT lam q) (fun _ => True) (2 ^ 34) := by
  intro e N hN he
  have hw64 := (ctx0).hw64
  refine e0CrArm_gen ctx0 (Bref := 2 ^ 33) hN (fun _ hP => hP.1) _ ?_ (by norm_num)
  refine ok_pureE ctx0 _ rfl rfl fun ρ hP _ => ?_
  rcases ρ with _ | ⟨⟨g, p⟩, ρ0⟩
  have hsh : ∀ {Γ' t'} (e' : Expr AOps Γ' t'), exprShapeOK e' = true →
      Fits w (exprConstMax e') → ∀ ρ', exprFitsW w (aEnc ℓ Pt) e' ρ' ∧ exprWork (ctx0).W.f e' ρ' ≤ 0 :=
    fun e' hs hc ρ' => ⟨exprFitsW_of_shapeOK _ e' hs hc ρ',
      exprWork_le_zero_of_noOp _ e' (exprNoOp_of_shapeOK e' hs) ρ'⟩
  have hsplit := fw_corrSplitAnyB ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
    (epMax := e) (fits_le40 hw64 (by omega)) (by omega)
    (Γ := [.prod (e2eGsTy ℓ) .bool, .prod (e2eGsTy ℓ) .bool])
    (.fst (e2eGsSt (.fst .v0))) (.cons (g, p) ρ0)
    (hsh _ rfl (fits_le40 hw64 (Nat.le_of_ble_eq_true rfl)) _) hP.2.1.1
  have hite : ∀ {Γ'} (a b : Expr AOps Γ' .bool) ρ' {Ba Bb},
      (exprFitsW w (aEnc ℓ Pt) a ρ' ∧ exprWork (ctx0).W.f a ρ' ≤ Ba) →
      (exprFitsW w (aEnc ℓ Pt) b ρ' ∧ exprWork (ctx0).W.f b ρ' ≤ Bb) →
      exprFitsW w (aEnc ℓ Pt) (.ite a (.bool true) b) ρ' ∧
        exprWork (ctx0).W.f (.ite a (.bool true) b) ρ' ≤ Ba + Bb := fun a b ρ' _ _ ha hb =>
    ⟨by unfold exprFitsW; exact ⟨ha.1, by cases a.eval ρ' <;> [exact hb.1; trivial]⟩,
      by simp only [exprWork]; have := ha.2; have := hb.2; omega⟩
  have hand : ∀ {Γ'} (a b : Expr AOps Γ' .bool) ρ' {Ba Bb},
      (exprFitsW w (aEnc ℓ Pt) a ρ' ∧ exprWork (ctx0).W.f a ρ' ≤ Ba) →
      (exprFitsW w (aEnc ℓ Pt) b ρ' ∧ exprWork (ctx0).W.f b ρ' ≤ Bb) →
      exprFitsW w (aEnc ℓ Pt) (.and a b) ρ' ∧ exprWork (ctx0).W.f (.and a b) ρ' ≤ Ba + Bb :=
    fun _ _ _ _ _ ha hb => ⟨by unfold exprFitsW; exact ⟨ha.1, hb.1⟩, Nat.add_le_add ha.2 hb.2⟩
  have hnot : ∀ {Γ'} (a : Expr AOps Γ' .bool) ρ' {Ba},
      (exprFitsW w (aEnc ℓ Pt) a ρ' ∧ exprWork (ctx0).W.f a ρ' ≤ Ba) →
      exprFitsW w (aEnc ℓ Pt) (.not a) ρ' ∧ exprWork (ctx0).W.f (.not a) ρ' ≤ Ba :=
    fun _ _ _ ha => ha
  have hmono : ∀ {Γ' t'} {a : Expr AOps Γ' t'} {ρ' B1 B2},
      (exprFitsW w (aEnc ℓ Pt) a ρ' ∧ exprWork (ctx0).W.f a ρ' ≤ B1) → B1 ≤ B2 →
      exprFitsW w (aEnc ℓ Pt) a ρ' ∧ exprWork (ctx0).W.f a ρ' ≤ B2 :=
    fun ha hle => ⟨ha.1, ha.2.trans hle⟩
  refine and_assoc.mp ⟨hmono (hite _ _ _ (hsh _ ?_ ?_ _)
    (hite _ _ _ (hsh _ ?_ ?_ _)
      (hite _ _ _ (hsh _ ?_ ?_ _)
        (hnot _ _ (hand _ _ _ (hsh _ ?_ ?_ _)
          (hnot _ _ (hand _ _ _ (hsh _ ?_ ?_ _) hsplit))))))) (by omega), by split <;> trivial⟩
  all_goals first | rfl | (refine fits_le40 hw64 ?_; ep0_cmax)

private theorem u0CrArm_cert {q : ℕ} (hq : q < 2 ^ 40) :
    E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (u0CrA ℓ Pt C K Dh encPt encT decT lam q) (fun _ => True) (2 ^ 34) :=
  fun _ _ hN _ => e0CrArm_gen ctx0 (Bref := 0) hN (fun _ hP => hP.1) _
    (ok_noOpE ctx0 _ rfl fun _ _ _ =>
      ⟨ep0_fit (ctx0).hw64, by split <;> trivial⟩)
    (by norm_num)

/-! ### Unified Inject Arm (`#25` & `#26`) -/

private abbrev ijInT (ℓ : ℕ) : Ty (e2eSig ℓ) :=
  .prod (e2eGsTy ℓ) (.prod .bool EB32)

private abbrev ijAccG (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  [.prod EGs
      (.prod .nat (.prod .nat (EPl (ℓ := ℓ)))),
    .opt (.prod EGs
      (.prod .nat (.prod .nat (EPl (ℓ := ℓ))))),
    EBV256 (ℓ := ℓ), ijInT ℓ, ijInT ℓ]

private theorem ijArm_gen {q qep n : ℕ} (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20)))
    (winLeaf : Expr EOps (ijAccG ℓ) (e2eGsTy ℓ))
    (hWinNoOp : Computational.Proofs.WordRAM.Session.SpkDrSimCombinators.exprNoOp (LE winLeaf) = true)
    (hWinFits : ∀ ρ, exprFitsW w (aEnc ℓ Pt) (LE winLeaf) ρ)
    (hWinRest : ∀ ρ, ((LE winLeaf).eval ρ).1 = ((LE (.fst .v3 : Expr EOps (ijAccG ℓ) _)).eval ρ).1 ∧
      ((LE winLeaf).eval ρ).2.2.2 = ((LE (.fst .v3 : Expr EOps (ijAccG ℓ) _)).eval ρ).2.2.2) :
    E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl
        (.bind (.ret (.pair (.fst (.v0 : Expr EOps [ijInT ℓ] (ijInT ℓ))) (.snd .v0)))
          (.ite (orE (e2eGsWin (.fst .v0))
              (orE (CryptoGames.SM.isSomeE (e2eInTransitE q (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0))))
                (orE (.not (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.e2eSafeInjE (2 + 1) (.fst .v0)))
                  (.not (Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.ratchetKeyAdmissibleE (.snd (.snd .v0)))))))
            (.ret (.pair (smRRecvE .none) (.fst .v0)))
            (.bind ((coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT)
                (coinOnlyIface ℓ Pt)).draw256)
              (.bind (Computational.Proofs.E2E.Dsl.DrSessionSimRecv.drReceiveC
                  (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
                  (coinE2EIface (coinOnlyIface ℓ Pt))
                  (.pair (pGet (e2eGsSt (.fst .v1)) (.fst (.snd .v1))) (.pair (.snd (.snd .v1)) .v0)))
                (.caseOpt .v0
                  (.ret (.pair (smRRecvE (.some recvResultRejE)) (.fst .v2)))
                  (.ite (.lt (.nat (qep + 1)) (.fst (.snd .v0)))
                    (.ret (.pair (smRRecvE (.some recvResultRejE)) (.fst .v3)))
                    (.ite (e2eTrivialE q (2 + 1) (.fst .v3)
                        (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))
                      (.ret (.pair (smRRecvE (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
                            (.some (.snd (.snd (.snd .v0)))))))
                          (e2eAcceptE q (.fst .v3) (.fst (.snd .v3)) (.fst .v0)
                            (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0))))))))
                      (.ret (.pair (smRRecvE (.some recvResultRejE)) winLeaf))))))))))
      (fun a => (aEnc ℓ Pt (.bytes 32) a.2).length ≤ n) (e0IjRefuseB ℓ n q + e0IjElseB ℓ n) := by
  intro e N hN he
  have hw64 := (ctx0).hw64; have hw192 := (ctx0).hw192
  have hWFit : Fits w (16 * w * (n + 64)) := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hnW
  dsimp only [liftCompCoins]
  refine ok_bind ctx0
    (Qa := fun _ (v : (liftTy (Pt := Pt) (ijInT ℓ)).denote) =>
      E0GsFit ℓ Pt e N v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n)
    (Bc := 0) (Bk := e0IjRefuseB ℓ n q + e0IjElseB ℓ n)
    (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨⟨trivial, trivial⟩, by rcases ρ with _ | ⟨⟨_, _, _⟩, _⟩; exact hP⟩)
    ?_ (by omega)
  refine ok_ite ctx0 _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := e0IjRefuseB ℓ n q) (Bbody := e0IjElseB ℓ n)
    (ok_postQ ctx0 (e0IjRefuse_ok ctx0 (n := n) (q := q) (Δ := 2 + 1) (e := e) (N := N)
        (Γ := [ijInT ℓ]) (by omega) hℓ hnW hN (by norm_num) (fun _ hP => hP.2))
      (fun _ y _ _ => by cases y <;> trivial) le_rfl)
    (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨ep0_fit hw64, by
      rcases ρ with _ | ⟨⟨_, _, _⟩, _⟩; rw [ij_eval_liftExpr_pair]
      exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
        (by intro _ h; cases h) (by intro _ h; cases h), hP.1.2.1.mono (by omega) (by omega)⟩⟩)
    ?_ (by omega)
  refine ok_bind ctx0 (Qa := fun _ _ => True) (Bc := 6) (Bk := 0 + 330 * n + 8192 * ℓ + 8 * 2 ^ 36)
    (ctx0).ok_draw256 ?_ (by simp only [e0IjElseB]; omega)
  refine ok_bind ctx0
    (Qa := fun _ (y : (liftTy (Pt := Pt) (drRecvOutT ℓ)).denote) =>
      ∀ v, y = some v → GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Bc := 0 + 330 * n + 8192 * ℓ + 8 * 2 ^ 36) (Bk := 0)
    (ok_drReceiveC ctx0 (epMax := e) (W_c := n) (fits_le40 hw64 (by omega)) (by omega) hWFit
      (coinE2ECompLift (coinOnlyIface ℓ Pt) rfl)
      (Γ := [EBV256 (ℓ := ℓ), ijInT ℓ, ijInT ℓ])
      ((pGet (e2eGsSt Expr.v1.fst) Expr.v1.snd.fst).pair (Expr.v1.snd.snd.pair Expr.v0))
      (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨ep0_fit hw64, by
        rcases ρ with _ | ⟨_, _ | ⟨⟨g, p, _⟩, _⟩⟩
        exact ⟨by cases p <;> [exact hP.1.1.2.1.1; exact hP.1.1.2.1.2.1], hP.1.1.2.2⟩⟩))
    ?_ (by omega)
  refine ok_caseOpt ctx0 _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : (liftTy (Pt := Pt) (.prod EGs
        (.prod .nat (.prod .nat (EPl (ℓ := ℓ)))))).denote) =>
      GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Be := 0) (Bbody := 0)
    (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨trivial, by
      rcases ρ with _ | ⟨y, _⟩; cases y with | none => trivial | some v => exact hP.2 v rfl⟩)
    (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨ep0_fit hw64, by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩; rw [ij_eval_liftExpr_pair]
      exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
        (by intro _ h; cases h) (by intro _ h; cases h), hP.1.1.1.1.2.1.mono (by omega) (by omega)⟩⟩)
    ?_ (by omega)
  refine ok_ite ctx0 _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True) (Bb := 0) (Bbody := 0)
    (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨ep0_fit hw64,
      by split <;> trivial⟩)
    (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨ep0_fit hw64, by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; rw [ij_eval_liftExpr_pair]
      exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
        (by intro _ h; cases h) (by intro _ h; cases h), hP.1.1.1.1.1.2.1.mono (by omega) (by omega)⟩⟩)
    ?_ (by omega)
  refine ok_ite ctx0 _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True) (Bb := 0) (Bbody := 0)
    (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨by
      rcases ρ with _ | ⟨v, _ | ⟨y, _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩⟩⟩
      exact fw_e2eTrivialA (Γ := ijAccG ℓ) hw64 q (2 + 1) (by omega) (by norm_num) (.fst .v3)
        (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
        (.cons v (.cons y (.cons r (.cons (g, p, c) ρ0)))) trivial
        (ep0_fit hw64)
        (fun t ht => (hP.1.1.1.1.1.2.1.2.2.2.2.2.2.1 t ht).trans (Nat.le_of_lt hN)),
      by split <;> trivial⟩) ?_ ?_ (by omega)
  · refine ok_noOpE ctx0 _ rfl fun ρ hP hEnv => ?_
    rcases ρ with _ | ⟨⟨st', t', i', m'⟩, _ | ⟨y, _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩⟩⟩
    have hAcc := fw_e2eAcceptE ctx0 (Γ := ijAccG ℓ) q (by omega) (.fst .v3) (.fst (.snd .v3)) (.fst .v0)
      (.pair (otherE (.fst (.snd .v3))) (.pair (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))))
      (.cons (st', t', i', m') (.cons y (.cons r (.cons (g, p, c) ρ0)))) trivial trivial trivial
      (ep0_fit hw64) (Nat.le_succ e)
      (hP.1.1.1.1.1.1.2.1.mono le_rfl (by omega)) hP.1.1.2.1
      (le_trans hP.1.1.2.2.1 (Nat.add_le_add_right he 1)) (le_trans hP.1.1.2.2.2 (Nat.le_add_left _ _))
    refine ⟨⟨ep0_fit hw64, hAcc.1⟩, ?_⟩
    rw [ij_eval_liftExpr_pair]
    exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _
        ⟨trivial, ⟨hEnv.1.2.1, hEnv.1.2.2.1, hEnv.1.2.2.2⟩, trivial⟩
        (by intro _ h; cases h) (by intro _ h; cases h),
      E0GsFit.mono (Pt := Pt) le_rfl (by simp only [e0Grow]; omega) hAcc.2⟩
  · refine ok_noOpE ctx0 _ (by
        simp only [liftExpr, Computational.Proofs.WordRAM.Session.SpkDrSimCombinators.exprNoOp,
          hWinNoOp, Bool.and_true]; rfl) fun ρ hP _ => ?_
    refine ⟨⟨ep0_fit hw64, hWinFits ρ⟩, ?_⟩
    have hW := hWinRest ρ
    rcases ρ with _ | ⟨v, _ | ⟨y, _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩⟩⟩
    have hG' : E0GsFit ℓ Pt (e + 1) (N + e0Grow) g := hP.1.1.1.1.1.1.2.1.mono (by omega) (by omega)
    rw [ij_eval_liftExpr_pair]
    refine ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
      (by intro _ h; cases h) (by intro _ h; cases h), ?_⟩
    unfold E0GsFit at hG' ⊢; rw [hW.1, hW.2]; exact hG'

private noncomputable abbrev e0IjA (q qep : ℕ) :
    Comp AOps (coinOnlyIface ℓ Pt) [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
  liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl
    (epoch0IjArmC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
      (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt))
      q (2 + 1) qep (Γ := [ijInT ℓ]) (.fst .v0) (.snd .v0))

private noncomputable abbrev u0IjA (q qep : ℕ) :
    Comp AOps (coinOnlyIface ℓ Pt) [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
  liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl
    (drIjArmC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
      (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt))
      q (2 + 1) qep (Γ := [ijInT ℓ]) (.fst .v0) (.snd .v0))

private theorem e0IjArm_cert {q qep n : ℕ} (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39)
    (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (e0IjA ℓ Pt C K Dh encPt encT decT lam q qep)
      (fun a => (aEnc ℓ Pt (.bytes 32) a.2).length ≤ n) (e0IjRefuseB ℓ n q + e0IjElseB ℓ n) :=
  ijArm_gen ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hq hqep hℓ hnW
    (.ite (.eqN (.fst (.snd .v0)) (.nat 0)) (e2eGsSetWin (.fst .v3) (.bool true)) (.fst .v3))
    rfl (fun _ => ep0_fit (ctx0).hw64) fun ρ => by
      change (if (LE (.eqN (.fst (.snd .v0)) (.nat 0) : Expr EOps (ijAccG ℓ) .bool)).eval ρ = true
        then (LE (e2eGsSetWin (.fst .v3) (.bool true) : Expr EOps (ijAccG ℓ) _)).eval ρ
        else (LE (.fst .v3 : Expr EOps (ijAccG ℓ) _)).eval ρ).1 = _ ∧
        (if (LE (.eqN (.fst (.snd .v0)) (.nat 0) : Expr EOps (ijAccG ℓ) .bool)).eval ρ = true
        then (LE (e2eGsSetWin (.fst .v3) (.bool true) : Expr EOps (ijAccG ℓ) _)).eval ρ
        else (LE (.fst .v3 : Expr EOps (ijAccG ℓ) _)).eval ρ).2.2.2 = _
      cases (LE (.eqN (.fst (.snd .v0)) (.nat 0) : Expr EOps (ijAccG ℓ) .bool)).eval ρ <;>
        exact ⟨rfl, rfl⟩

private theorem u0IjArm_cert {q qep n : ℕ} (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39)
    (hℓ : ℓ < 10 ^ 6) (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (u0IjA ℓ Pt C K Dh encPt encT decT lam q qep)
      (fun a => (aEnc ℓ Pt (.bytes 32) a.2).length ≤ n) (e0IjRefuseB ℓ n q + e0IjElseB ℓ n) :=
  ijArm_gen ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hq hqep hℓ hnW
    (e2eGsSetWin (.fst .v3) (.bool true)) rfl
    (fun _ => ep0_fit (ctx0).hw64)
    (fun _ => ⟨rfl, rfl⟩)

private theorem e0IjB_le_XS {n q : ℕ} (hq1 : 1 ≤ q) (hℓ : ℓ < 10 ^ 6) :
    e0IjRefuseB ℓ n q + e0IjElseB ℓ n ≤ spkSessXS ℓ q n := by
  have hs := e0IjScanB_le ℓ (q := q) hℓ
  show e0IjScanB ℓ q + (97 * n + 2 ^ 21) + (6 + (330 * n + 8192 * ℓ + 8 * 2 ^ 36)) ≤
    640 * n + 2 ^ 17 * ℓ + 2 ^ 39 * (q + 1)
  generalize e0IjScanB ℓ q = S at hs ⊢; omega

/-! ### Shared Deliver Arm (`#25` & `#26`) -/

private noncomputable abbrev e0DlArmA (q : ℕ) :
    Comp AOps (coinOnlyIface ℓ Pt) [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))) :=
  liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl
    (drDlArmC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
      (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt)) q
      (Γ := [ijInT ℓ]) (.fst .v0) (.snd .v0))

private abbrev e0DlInB (ℓ n q : ℕ) : ℕ := e0IjScanB ℓ q + e0IjElseB ℓ n
private abbrev e0DlB (ℓ n q : ℕ) : ℕ := q * e0FindStepB ℓ + e0DlInB ℓ n q + e0KemDlB

private theorem e0DlB_le_XS {n q : ℕ} (hq1 : 1 ≤ q) (hℓ : ℓ < 10 ^ 6) :
    e0DlB ℓ n q ≤ spkSessXS ℓ q n := by
  have hs := e0IjScanB_le ℓ (q := q) hℓ
  have hf : q * e0FindStepB ℓ ≤ q * 2 ^ 38 :=
    Nat.mul_le_mul_left q (by simp only [e0FindStepB, DynSpkRegimeEpoch0Kit.e0FindStepB, e0Blob]; omega)
  calc e0DlB ℓ n q ≤ q * 2 ^ 38 + (2 ^ 29 * q + e0IjElseB ℓ n) + e0KemDlB :=
        Nat.add_le_add_right (Nat.add_le_add hf (Nat.add_le_add_right hs _)) _
    _ ≤ spkSessXS ℓ q n := by clear hf hs; unfold e0IjElseB e0KemDlB spkSessXS; omega

private abbrev dlRecvG (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  [EBV256, e2eRecTy ℓ, ijInT ℓ, ijInT ℓ]

private abbrev dlAccG (ℓ : ℕ) : List (Ty (e2eSig ℓ)) :=
  .prod EGs (.prod .nat (.prod .nat EPl)) ::
    drRecvOutT ℓ :: dlRecvG ℓ

private theorem e0DlAccept_ok {q e N n : ℕ} (hq : q < 2 ^ 40) :
    CtxOK ctx0
      (fun (ρ' : Env (liftCtx (Pt := Pt) (dlAccG ℓ))) =>
        ((((((E0GsFit ℓ Pt e N (envHd (envTl (envTl (envTl (envTl (envTl ρ')))))).1 ∧
          (aEnc ℓ Pt (.bytes 32) (envHd (envTl (envTl (envTl (envTl (envTl ρ')))))).2.2).length ≤ n) ∧
          E0GsFit ℓ Pt e N (envHd (envTl (envTl (envTl (envTl ρ'))))).1 ∧
          (aEnc ℓ Pt (.bytes 32) (envHd (envTl (envTl (envTl (envTl ρ'))))).2.2).length ≤ n) ∧
          True) ∧ E0RecFit ℓ Pt N (envHd (envTl (envTl (envTl ρ'))))) ∧ True) ∧
          ∀ (v : (liftTy (Pt := Pt) (.prod EGs
              (.prod .nat (.prod .nat EPl)))).denote),
            envHd (envTl ρ') = some v →
              GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32) ∧
        GhostSnapTightW ℓ Pt (e + 1) (envHd ρ').1 ∧ (envHd ρ').2.1 ≤ e + 1 ∧
          (envHd ρ').2.2.1 ≤ 2 ^ 32)
      (.ret (LE (.pair (smRRecvE (stT := EGs)
          (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
            (.ite (e2eChallContainsE q (.fst .v4) (e2eRecPos .v3)) .none
              (.some (.snd (.snd (.snd .v0))))))))
          (e2eAcceptE q (.fst .v4) (.fst (.snd .v4)) (.fst .v0) (e2eRecPos .v3))
          : Expr EOps (dlAccG ℓ) _)))
      (fun _ y => E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2) 0 := by
  have hw64 := (ctx0).hw64; have hw192 := (ctx0).hw192
  set ctx := ctx0
  refine ok_noOpE ctx _ rfl fun ρ hP hρ => ?_
  rcases ρ with _ | ⟨v, _ | ⟨y, _ | ⟨coin, _ | ⟨r, _ | ⟨⟨g, p, c⟩, ρ0⟩⟩⟩⟩⟩
  obtain ⟨⟨⟨⟨⟨⟨-, hG, -⟩, -⟩, hR⟩, -⟩, -⟩, hv⟩ := hP
  have hfr := exprFitsW_of_shapeOK (w := w) (aEnc ℓ Pt)
    (LE (smRRecvE (stT := EGs)
      (.some (recvResultAccE (.fst (.snd .v0)) (.fst (.snd (.snd .v0)))
        (.ite (e2eChallContainsE q (.fst .v4) (e2eRecPos .v3)) .none
          (.some (.snd (.snd (.snd .v0))))))) : Expr EOps (dlAccG ℓ) _))
    rfl (fits_le40 hw64 (by ep0_cmax))
    (.cons v (.cons y (.cons coin (.cons r (.cons (g, p, c) ρ0)))))
  have hacc := fw_e2eAcceptE ctx (Γ := dlAccG ℓ) q (by omega) (.fst .v4) (.fst (.snd .v4)) (.fst .v0)
    (e2eRecPos .v3) (.cons v (.cons y (.cons coin (.cons r (.cons (g, p, c) ρ0)))))
    (ep0_fit hw64)
    (ep0_fit hw64)
    (ep0_fit hw64)
    (ep0_fit hw64)
    (Nat.le_succ e) hG hv.1 hR.1 (hR.2.1.trans (Nat.le_add_right _ _))
  exact ⟨⟨hfr, hacc.1⟩, fun t => smRBits_length_le_spkSessRespCap hw192 t _
      (exprFitsW_val w (aEnc ℓ Pt) _ _ hρ hfr) (by intro _ h; cases h) (by intro _ h; cases h),
    hacc.2.mono le_rfl (by omega)⟩

private theorem e0DlArm_inner {n q : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
      (e0DlArmA ℓ Pt C K Dh encPt encT decT lam q)
      (fun a => (aEnc ℓ Pt (.bytes 32) a.2).length ≤ n) (e0DlInB ℓ n q) := by
  intro e N hN he
  have hw64 := (ctx0).hw64; have hw192 := (ctx0).hw192
  set ctx := ctx0
  have hWFit : Fits w (16 * w * (n + 64)) := lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) hnW
  dsimp only [e0DlArmA, drDlArmC, liftCompCoins]
  refine ok_bind ctx
    (Qa := fun _ (v : (liftTy (Pt := Pt) (ijInT ℓ)).denote) =>
      E0GsFit ℓ Pt e N v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n)
    (Bc := 0) (Bk := e0DlInB ℓ n q)
    (ok_noOpE ctx _ rfl fun ρ hP _ => ⟨⟨trivial, trivial⟩, by rcases ρ with _ | ⟨⟨_, _, _⟩, _⟩; exact hP⟩)
    ?_ (by omega)
  refine ok_ite ctx _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := e0DlInB ℓ n q)
    (ok_noOpE ctx _ rfl fun _ _ _ => ⟨ep0_fit hw64,
      by split <;> trivial⟩)
    (ok_monoB ctx (e0IjRefuseBranch_ok ctx (e := e) (N := N) (Γ := [ijInT ℓ]) fun _ hP => hP.1.2.1)
      (Nat.zero_le _)) ?_ (by omega)
  refine ok_caseOpt ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (r : (liftTy (Pt := Pt) (e2eRecTy ℓ)).denote) => E0RecFit ℓ Pt N r)
    (Be := e0IjScanB ℓ q) (Bbody := e0IjElseB ℓ n) ?_
    (ok_monoB ctx (e0IjRefuseBranch_ok ctx (e := e) (N := N) (Γ := [ijInT ℓ]) fun _ hP => hP.1.1.2.1)
      (Nat.zero_le _)) ?_ (by simp only [e0DlInB]; omega)
  · refine ok_pureE ctx _ rfl rfl fun ρ hP _ => ?_
    obtain ⟨⟨_, hG, hcl⟩, -⟩ := hP; rcases ρ with _ | ⟨⟨g, p, c⟩, ρ0⟩
    have hs := fw_inTransitScan ctx hq hℓ hnW (Bg := 0) (Bp := 0) (Bc := 0) (Γ := [ijInT ℓ, ijInT ℓ])
      (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) (.cons (g, p, c) ρ0)
      ⟨ep0_fit hw64, exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨ep0_fit hw64, exprWork_le_zero_of_noOp _ _ rfl _⟩
      ⟨ep0_fit hw64, exprWork_le_zero_of_noOp _ _ rfl _⟩
      (fun r hr => (hG.2.2.2.2.2.2.2.2.1 r hr).2.2.2) hcl
    refine ⟨hs.1, hs.2.trans (by omega), ?_⟩
    split
    · trivial
    · rename_i r hr
      exact hG.2.2.2.2.2.2.2.2.1 r (e0_inTransit_mem q (Γ := [ijInT ℓ, ijInT ℓ])
        (.fst .v0) (otherE (.fst (.snd .v0))) (.snd (.snd .v0)) (.cons (g, p, c) ρ0) r hr)
  refine ok_bind ctx (Qa := fun _ _ => True) (Bc := 6) (Bk := 0 + 330 * n + 8192 * ℓ + 8 * 2 ^ 36)
    ctx.ok_draw256 ?_ (by simp only [e0IjElseB]; omega)
  refine ok_bind ctx
    (Qa := fun _ (y : (liftTy (Pt := Pt) (drRecvOutT ℓ)).denote) =>
      ∀ v, y = some v → GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Bc := 0 + 330 * n + 8192 * ℓ + 8 * 2 ^ 36) (Bk := 0)
    (ok_drReceiveC ctx (epMax := e) (W_c := n) (fits_le40 hw64 (by omega)) (by omega) hWFit
      (coinE2ECompLift _ rfl) (Γ := dlRecvG ℓ)
      (.pair (pGet (e2eGsSt (.fst .v2)) (.fst (.snd .v2))) (.pair (.snd (.snd .v2)) .v0)) (Be := 0)
      (ok_noOpE ctx _ rfl fun ρ hP _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨g, p, _⟩, _⟩⟩⟩
        exact ⟨ep0_fit hw64,
          by cases p <;> [exact hP.1.1.1.2.1.1; exact hP.1.1.1.2.1.2.1], hP.1.1.1.2.2⟩)) ?_ (by omega)
  exact ok_caseOpt ctx _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : (liftTy (Pt := Pt) (.prod EGs
        (.prod .nat (.prod .nat EPl)))).denote) =>
      GhostSnapTightW ℓ Pt (e + 1) v.1 ∧ v.2.1 ≤ e + 1 ∧ v.2.2.1 ≤ 2 ^ 32)
    (Be := 0) (Bbody := 0)
    (ok_noOpE ctx _ rfl fun ρ hP _ => ⟨ep0_fit hw64, by
      rcases ρ with _ | ⟨y, _⟩; cases y with | none => trivial | some v => exact hP.2 v rfl⟩)
    (ok_noOpE ctx _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
      exact ⟨ep0_fit hw64,
        fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
          (by intro _ h; cases h) (by intro _ h; cases h), hP.1.1.1.1.1.2.1.mono (by omega) (by omega)⟩)
    (e0DlAccept_ok ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hq) (by omega)

private theorem e0DlArmCert {n q : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) :
    E0DlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q (e0DlB ℓ n q) := by
  intro e N hN he
  have hw64 := (ctx0).hw64
  dsimp only [dlArmTrackC]
  refine ok_bind ctx0
    (Qa := fun _ (v : (Ty.prod (epoch0HaltedStTy ℓ Pt) (.prod .bool (B 32))).denote) =>
      E0StFit ℓ Pt w e N v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n)
    (Bc := 0) (Bk := e0DlB ℓ n q)
    (ok_trivE ctx0 _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp)
    ?_ (by omega)
  refine ok_bind ctx0 (Qa := fun _ (j : Option ℕ) => ∀ i, j = some i → i < q)
    (Bc := 0 + 0 + 0 + q * e0FindStepB ℓ) (Bk := e0DlInB ℓ n q + e0KemDlB)
    (ok_pureE ctx0 _ rfl rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨v, ρ0⟩
      exact fw_findRevHonestWiresIdx_e0 ctx0 (q := q) (n := n) hq hℓ hnW (Bl := 0) (Bq := 0) (Bw := 0)
        (.snd (.snd (.fst .v0))) (.fst (.snd .v0)) (.snd (.snd .v0)) (.cons v ρ0)
        ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _, e0TrackFit_blob hp.2.1.2⟩
        ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _⟩
        ⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprWork_le_zero_of_noOp _ _ rfl _, hp.2.2⟩)
    ?_ (by simp only [e0DlB]; omega)
  refine ok_bind ctx0
    (Qa := fun _ (y : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
      E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2)
    (Bc := 0 + e0DlInB ℓ n q) (Bk := e0KemDlB)
    (e0_ok_call1C ctx0 (e0DlArmA ℓ Pt C K Dh encPt encT decT lam q) _
      (Pa := fun (v : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))).denote) =>
        E0GsFit ℓ Pt e N v.1 ∧ (aEnc ℓ Pt (.bytes 32) v.2.2).length ≤ n)
      (Qc := fun _ (y : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2)
      (ok_trivE ctx0 _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.1.2.1.1, hp.1.2.2⟩)
      (e0DlArm_inner ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hq hℓ hnW e N hN he)
      (fun _ _ _ _ _ h => h)) ?_ (by omega)
  exact ok_postQ ctx0
    (ok_pairE ctx0 _ _ (ok_trivE ctx0 _ rfl (B := 0) (Q := fun _ x => E0RespFit ℓ Pt x)
        fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.2.1)
      (ok_pairE ctx0 _ _
        (ok_trivE ctx0 _ rfl (B := 0) (Q := fun _ x => E0GsFit ℓ Pt (e + 1) (N + e0Grow) x)
          fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.2.2)
        (ok_pairE ctx0 _ _
          (e0_kemOnDeliverPost ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
            q N _ _ _ _ hq hN
            (ok_trivE ctx0 _ rfl (B := 0) (Q := fun _ _ => True) fun _ _ _ => trivial)
            (ok_trivE ctx0 _ rfl (B := 0) (Q := fun _ _ => True) fun _ _ _ => trivial)
            (ok_trivE ctx0 _ rfl (B := 0) (Q := fun _ _ => True) fun _ _ _ => trivial)
            (ok_trivE ctx0 _ rfl (B := 0) (Q := fun _ t => E0KemTrFit ℓ w Pt N t)
              fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact e0KemTrFit_of_trackFit hp.1.1.2.1.2))
          (ok_trivE ctx0 _ rfl (B := 0) (Q := fun _ ws => ∃ tr : (kemSessionTrackT ℓ Pt).denote,
            E0TrackFit ℓ Pt w N tr ∧ ws = tr.2)
            fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨_, hp.1.1.2.1.2, rfl⟩))))
    (fun _ _ _ ⟨hr, hg, hk, _, htr, hws⟩ => ⟨hr, hg, (e0TrackFit_post htr hk hws).mono (by omega)⟩)
    (by omega)

private abbrev u0DlEnvT (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  [.prod .bool (B 32), .sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool),
   sessionHaltedStTy ℓ Pt, liftTy (Pt := Pt) smQT]

private theorem u0DlArm_cert {n q e N : ℕ} (hq : q < 2 ^ 40) (hℓ : ℓ < 10 ^ 6)
    (hnW : Fits w (16 * w * (n + 2 ^ 20))) (hN : N < 2 ^ 40) (he : e ≤ N) :
    CtxOK ctx0 (Γ := u0DlEnvT ℓ Pt)
      (fun ρ => E0StFit ℓ Pt w e N (envHd (envTl (envTl ρ))) ∧ (aEnc ℓ Pt (.bytes 32) (envHd ρ).2).length ≤ n)
      (.bind (.ret (Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init.findRevHonestWiresIdxE
          (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
          q (.snd (.snd .v2)) (.fst .v0) (.snd .v0)))
        (.bind (callSub1C (e0DlArmA ℓ Pt C K Dh encPt encT decT lam q) (.pair (.fst .v3) .v1))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.pair
            (kemOnDeliverPostAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
              (encT := encT) (decT := decT) (lam := lam) q (.fst .v2) .v1 (.fst (.snd (.fst .v0))) (.fst (.snd .v4)))
            (.snd (.snd .v4))))))))
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (sessionHaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (e + 1) (N + e0Grow) y.2) (e0DlB ℓ n q) := by
  refine ok_bind ctx0 (Qa := fun _ _ => True) (Bc := q * e0FindStepB ℓ) (Bk := e0DlInB ℓ n q + e0KemDlB)
    (ok_pureE ctx0 _ rfl rfl fun ρ hP _ => by
      have hF := fw_findRevHonestWiresIdx_poly ctx0 hq hℓ hnW (.snd (.snd .v2)) (.fst .v0) (.snd .v0) ρ
        (Bl := 0) (Bq := 0) (Bw := 0)
        ⟨trivial, le_rfl, by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩; exact e0TrackFit_blob hP.1.2⟩
        ⟨trivial, le_rfl⟩ ⟨trivial, le_rfl, by rcases ρ with _ | ⟨⟨_, _⟩, _⟩; exact hP.2⟩
      exact ⟨hF.1, hF.2.1.trans (by omega), trivial⟩) ?_ (by simp only [e0DlB]; omega)
  refine ok_bind ctx0
    (Qa := fun _ (y : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
      E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2)
    (Bc := e0DlInB ℓ n q) (Bk := e0KemDlB)
    (ok_callSub1C ctx0
      (Pa := fun (p : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))).denote) =>
        E0GsFit ℓ Pt e N p.1 ∧ (aEnc ℓ Pt (.bytes 32) p.2.2).length ≤ n)
      (e0DlArmA ℓ Pt C K Dh encPt encT decT lam q) (.pair (.fst .v3) .v1) (Barg := 0) (Bsub := e0DlInB ℓ n q)
      (ok_trivE ctx0 _ rfl fun ρ' hP' _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact ⟨hP'.1.1.1, hP'.1.2⟩)
      (e0DlArm_inner ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hq hℓ hnW e N hN he)
      (fun _ _ _ _ _ hy => hy) (by omega)) ?_ (by omega)
  exact ok_postQ ctx0
    (ok_pairE ctx0 (.fst .v0) _
      (ok_trivE (B := 0) (Q := fun _ r => E0RespFit ℓ Pt r) ctx0 _ rfl fun ρ'' hP'' _ => by
        rcases ρ'' with _ | ⟨⟨_, _⟩, _⟩; exact hP''.2.1)
      (ok_pairE ctx0 (.snd .v0) _
        (ok_trivE (B := 0) (Q := fun _ g' => E0GsFit ℓ Pt (e + 1) (N + e0Grow) g') ctx0 _ rfl
          fun ρ'' hP'' _ => by rcases ρ'' with _ | ⟨⟨_, _⟩, _⟩; exact hP''.2.2)
        (ok_pairE ctx0 _ (.snd (.snd .v4))
          (e0_kemOnDeliverPost ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam q N
            (.fst .v2) .v1 (.fst (.snd (.fst .v0))) (.fst (.snd .v4)) (Bq := 0) (Bj := 0) (Br := 0) (Bt := 0) hq hN
            (ok_trivE ctx0 _ rfl fun _ _ _ => trivial) (ok_trivE ctx0 _ rfl fun _ _ _ => trivial)
            (ok_trivE ctx0 _ rfl fun _ _ _ => trivial)
            (ok_trivE ctx0 _ rfl fun ρ'' hP'' _ => by
              rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩⟩⟩
              exact e0KemTrFit_of_trackFit hP''.1.1.1.2))
          (ok_trivE (B := 0) (Q := fun _ ws => ∃ tr : (kemSessionTrackT ℓ Pt).denote,
            E0TrackFit ℓ Pt w N tr ∧ ws = tr.2) ctx0 _ rfl fun ρ'' hP'' _ => by
              rcases ρ'' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩⟩⟩
              exact ⟨_, hP''.1.1.1.2, rfl⟩))))
    (fun _ _ _ ⟨hr, hg, hk, _, htr, hws⟩ => ⟨hr, hg, (e0TrackFit_post htr hk hws).mono (by omega)⟩)
    (by omega)

/-! ### Send Arms (`#25` & `#26`) -/

private noncomputable abbrev e0PreSendA (qep : ℕ) :
    Comp AOps (coinOnlyIface ℓ Pt) [liftTy (Pt := Pt) (preSendInTy ℓ)] (liftTy (Pt := Pt) (preSendOutTy ℓ)) :=
  liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl
    (preSendE2EC (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt))
      (2 + 1) qep (Γ := [preSendInTy ℓ]) .v0)

private noncomputable abbrev e0PostSendA (q : ℕ) :
    Comp AOps (coinOnlyIface ℓ Pt) [liftTy (Pt := Pt) (postSendInTy ℓ)]
      (liftTy (Pt := Pt) (.prod EB32 (e2eGsTy ℓ))) :=
  liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl
    (postSendE2EC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT) (coinE2EIface (coinOnlyIface ℓ Pt))
      q (2 + 1) (Γ := [postSendInTy ℓ]) .v0)

private theorem ok_preSendE2EA {qep e N : ℕ} (hqep : qep < 2 ^ 39) (hN : N < 2 ^ 40) :
    CtxOK ctx0 (Γ := [liftTy (Pt := Pt) (preSendInTy ℓ)]) (fun ρ => E0GsFit ℓ Pt e N (envHd ρ).1)
      (e0PreSendA ℓ Pt C K Dh encPt encT decT lam qep)
      (fun _ out => ∀ v, out = some v → E0GsFit ℓ Pt e (N + 1) v.1) 6 := by
  have hw64 := (ctx0).hw64
  dsimp only [e0PreSendA, preSendE2EC, liftCompCoins]
  refine ok_bind ctx0 (Qa := fun _ (v : (liftTy (Pt := Pt) (preSendInTy ℓ)).denote) => E0GsFit ℓ Pt e N v.1)
    (Bc := 0) (Bk := 6) (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨trivial, by rcases ρ with _ | ⟨_, _⟩; exact hP⟩)
    ?_ (by omega)
  refine ok_ite ctx0 _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True) (Bb := 0) (Bbody := 6)
    (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨ep0_fit hw64,
      by split <;> trivial⟩)
    (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨trivial, fun _ hv => nomatch hv⟩) ?_ (by omega)
  refine ok_bind ctx0 (Qa := fun _ _ => True) (Bc := 6) (Bk := 0)
    (ok_caseOpt ctx0 _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := 6)
      (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨ep0_fit hw64,
        by split <;> trivial⟩)
      (ok_bind ctx0 (Qa := fun _ _ => True) (Bc := 6) (Bk := 0) (ctx0).ok_draw512
        (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨ep0_fit hw64, trivial⟩)
        (by omega))
      (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨ep0_fit hw64, trivial⟩)
      (by omega)) ?_ (by omega)
  refine ok_caseOpt ctx0 _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (g : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) => E0GsFit ℓ Pt e (N + 1) g)
    (Be := 0) (Bbody := 0)
    (ok_noOpE ctx0 _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨r, _ | ⟨a, ρ0⟩⟩
      obtain ⟨hF, hE⟩ := fw_e2eEpMgmtE (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh)
        (encPt := encPt) (lam := lam) hw64
        (Γ := [.prod EBV512 .bool, preSendInTy ℓ, preSendInTy ℓ]) (2 + 1) qep
        (by norm_num) hqep (.fst .v1) (.fst (.snd .v1)) (.snd .v0) (.cons r (.cons a ρ0))
        (ep0_fit hw64)
        (ep0_fit hw64)
        (ep0_fit hw64) hN hP.1.1.2
      exact ⟨hF, by
        cases hEv : (LE (e2eEpMgmtE (O' := EOps) (2 + 1) qep
            (.fst .v1) (.fst (.snd .v1)) (.snd .v0)
            : Expr EOps [.prod EBV512 .bool, preSendInTy ℓ,
                preSendInTy ℓ] _)).eval (.cons r (.cons a ρ0)) with
        | none => trivial
        | some x => exact hE x hEv⟩)
    (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨trivial, fun _ hv => nomatch hv⟩) ?_ (by omega)
  refine ok_ite ctx0 _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True) (Bb := 0) (Bbody := 0)
    (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨by
      rcases ρ with _ | ⟨g, _ | ⟨r, _ | ⟨a, ρ0⟩⟩⟩
      exact ⟨ep0_fit hw64,
        fw_e2eSafeChE (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh) (encPt := encPt)
          (lam := lam) hw64
          (Γ := [e2eGsTy ℓ, .prod EBV512 .bool, preSendInTy ℓ, preSendInTy ℓ])
          (2 + 1) (by norm_num) .v0 (.fst (.snd .v2)) (.cons g (.cons r (.cons a ρ0))) trivial
          (ep0_fit hw64)
          (fun t ht => (hP.2.2.2.2.2.2.2.1 t ht).trans (Nat.succ_le_of_lt hN))⟩, by split <;> trivial⟩)
    (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨trivial, fun _ hv => nomatch hv⟩)
    (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨ep0_fit hw64, by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; intro _ hv; cases hv; exact hP.1.2⟩) (by omega)

private theorem ok_postSendE2EA {q e N : ℕ} (hq : q < 2 ^ 39) (hN : N < 2 ^ 40) (he : e ≤ N) :
    CtxOK ctx0 (Γ := [liftTy (Pt := Pt) (postSendInTy ℓ)]) (fun ρ => E0GsFit ℓ Pt e (N + 1) (envHd ρ).1)
      (e0PostSendA ℓ Pt C K Dh encPt encT decT lam q)
      (fun _ out => (aEnc ℓ Pt (.bytes 32) out.1).length ≤ 18 * ℓ + 2 ^ 20 ∧
        E0GsFit ℓ Pt (e + 1) (N + e0Grow) out.2) (16384 * ℓ + 5 * 2 ^ 36) := by
  have hw64 := (ctx0).hw64
  dsimp only [e0PostSendA, postSendE2EC, liftCompCoins]
  refine ok_bind ctx0 (Qa := fun _ (v : (liftTy (Pt := Pt) (postSendInTy ℓ)).denote) => E0GsFit ℓ Pt e (N + 1) v.1)
    (Bc := 0) (Bk := 16384 * ℓ + 5 * 2 ^ 36)
    (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨trivial, by rcases ρ with _ | ⟨_, _⟩; exact hP⟩) ?_ (by omega)
  refine ok_bind ctx0
    (Qa := fun _ (y : (liftTy (Pt := Pt) (.prod EGs
        EB32)).denote) =>
      GhostSnapTightW ℓ Pt (e + 1) y.1 ∧ (aEnc ℓ Pt (.bytes 32) y.2).length ≤ 18 * ℓ + 2 ^ 20)
    (Bc := 0 + 16384 * ℓ + 5 * 2 ^ 36) (Bk := 0)
    (ok_drSendC ctx0 (epMax := e) (fits_le41 hw64 (by omega)) (by omega) (coinE2ECompLift (coinOnlyIface ℓ Pt) rfl)
      (Γ := [postSendInTy ℓ, postSendInTy ℓ])
      ((pGet (e2eGsSt Expr.v0.fst) Expr.v0.snd.fst).pair (Expr.v0.snd.snd.fst.pair Expr.v0.snd.snd.snd.fst))
      (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨ep0_fit hw64, by
        rcases ρ with _ | ⟨⟨_, p, _, _, _⟩, _⟩; cases p <;> [exact hP.2.1; exact hP.2.2.1]⟩)) ?_ (by omega)
  refine ok_noOpE ctx0 _ rfl fun ρ hP _ => ?_
  rcases ρ with _ | ⟨⟨st', ct'⟩, _ | ⟨⟨g, p, m, r, ic⟩, ρ0⟩⟩
  have hG1 := hP.1.2.mono (Nat.le_succ e) le_rfl
  have hm : (aEnc ℓ Pt .plain m).length ≤ e0Blob ℓ := by
    rw [Computational.Proofs.WordRAM.Session.OuterDFPrngOps.aEnc_plain_len]; simp only [e0Blob]; omega
  have h1 : @LE.le ℕ _ g.2.2.2.1.1 (N + 1) := hP.1.2.2.2.1; have h2 : @LE.le ℕ _ g.2.2.2.1.2 (N + 1) := hP.1.2.2.2.2.1
  have h3 : @LE.le ℕ _ g.2.2.2.2.1.1 (N + 1) := hP.1.2.2.2.2.2.1; have h4 : @LE.le ℕ _ g.2.2.2.2.1.2 (N + 1) := hP.1.2.2.2.2.2.2.1
  let Γp : List (Ty ESig) := [.prod EGs EB32, postSendInTy ℓ, postSendInTy ℓ]
  let posE : Expr EOps Γp posTy :=
    .pair (.fst (.snd .v1)) (.pair (pGet (e2eGsEpoch (.fst .v1)) (.fst (.snd .v1))) (.add (pGet (e2eGsIdx (.fst .v1)) (.fst (.snd .v1))) (.nat 1)))
  refine ⟨⟨ep0_fit hw64,
    fits_e2eRecordE (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh) (encPt := encPt) (lam := lam)
      hw64 (Γ := Γp) q (2 + 1) hq (by norm_num) (.fst .v1) (.fst (.snd .v1)) (.fst .v0) posE
      (.fst (.snd (.snd .v1))) (.snd .v0) (.snd (.snd (.snd (.snd .v1)))) (.cons (st', ct') (.cons (g, p, m, r, ic) ρ0))
      (ep0_fit hw64)
      (ep0_fit hw64)
      (ep0_fit hw64)
      ⟨ep0_fit hw64,
        ep0_fit hw64,
        ep0_fit hw64,
        ep0_fit hw64,
        by cases p <;> exact fits_le41 hw64 (Nat.le_trans (Nat.add_le_add_right ‹_› 1) (by omega))⟩
      (ep0_fit hw64)
      (ep0_fit hw64)
      (ep0_fit hw64) (N := N + 1) (by omega) hG1⟩, hP.2.2, ?_⟩
  exact E0GsFit.mono (Pt := Pt) le_rfl (show N + 1 + 1 ≤ N + e0Grow by simp only [e0Grow]; omega)
    (e0Fit_e2eRecordE (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh) (encPt := encPt) (lam := lam)
      (Γ := Γp) q (2 + 1) (.fst .v1) (.fst (.snd .v1)) (.fst .v0) posE (.fst (.snd (.snd .v1))) (.snd .v0)
      (.snd (.snd (.snd (.snd .v1)))) (.cons (st', ct') (.cons (g, p, m, r, ic) ρ0)) (N := N + 1) hG1 hP.2.1
      (by cases p; exacts [Nat.le_succ_of_le h1, Nat.le_succ_of_le h2])
      (by cases p; exacts [Nat.succ_le_succ h3, Nat.succ_le_succ h4]) hm
      (le_trans hP.2.2 (by simp only [e0Blob]; omega)))

private theorem e0SendArm_cert {q qep : ℕ} (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39)
    {e N : ℕ} (hN : N < 2 ^ 40) (he : e ≤ N) {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (stE : Expr AOps Γ (epoch0HaltedStTy ℓ Pt)) (reqE : Expr AOps Γ (sendReqATy ℓ Pt))
    (hst : exprTrivFits stE = true) (hreq : exprTrivFits reqE = true)
    (hP : ∀ ρ, P ρ → E0StFit ℓ Pt w e N (stE.eval ρ)) :
    CtxOK ctx0 P (sendOrChallTrackC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) q (2 + 1) qep stE reqE)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (epoch0HaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (e + 1) (N + e0Grow) y.2) (e0SendB ℓ) := by
  have hw64 := (ctx0).hw64; have hw192 := (ctx0).hw192; have hG : e0Grow = 4 := rfl
  dsimp only [sendOrChallTrackC]
  refine ok_bind ctx0 (Qa := fun _ (v : (Ty.prod (epoch0HaltedStTy ℓ Pt) (sendReqATy ℓ Pt)).denote) => E0StFit ℓ Pt w e N v.1)
    (Bc := 0 + 0) (Bk := e0SendB ℓ)
    (ok_postQ ctx0 (ok_pairE ctx0 _ _ (ok_trivE ctx0 stE hst (B := 0) (Q := fun _ s => E0StFit ℓ Pt w e N s) fun ρ hp _ => hP ρ hp)
      (ok_trivE ctx0 reqE hreq (B := 0) (Q := fun _ _ => True) fun _ _ _ => trivial)) (fun _ _ _ h => h.1) le_rfl)
    ?_ (by omega)
  refine ok_bind ctx0 (Qa := fun _ out => ∀ v, out = some v → E0GsFit ℓ Pt e (N + 1) v.1)
    (Bc := 0 + 6) (Bk := 2 ^ 36 + (16384 * ℓ + 5 * 2 ^ 36))
    (e0_ok_call1C ctx0 (e0PreSendA ℓ Pt C K Dh encPt encT decT lam qep) _
      (Pa := fun v => E0GsFit ℓ Pt e N v.1) (Qc := fun _ out => ∀ v, out = some v → E0GsFit ℓ Pt e (N + 1) v.1)
      (ok_trivE ctx0 _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact hp.2.1)
      (ok_preSendE2EA ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hqep hN) (fun _ _ _ _ _ h => h))
    ?_ (by simp only [e0SendB]; omega)
  refine ok_caseOpt ctx0 _ _ _ (Pn := fun _ => True)
    (Qa := fun _ (x : (liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod EPl
        EBV512))).denote) => E0GsFit ℓ Pt e (N + 1) x.1)
    (Be := 0) (Bbody := 2 ^ 36 + (16384 * ℓ + 5 * 2 ^ 36))
    (ok_trivE ctx0 _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨o, _ | ⟨_, _⟩⟩; cases o with | none => trivial | some x => exact hp.2 x rfl)
    (ok_trivE ctx0 _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩
      exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
          (by intro _ h; cases h) (by intro _ h; cases h), hp.1.1.2.mono (by omega) (by omega)⟩) ?_ (by omega)
  refine ok_bind ctx0 (Qa := fun _ (y : (kemTrackT ℓ Pt).denote × (kemTrackT ℓ Pt).denote) =>
      E0KemTrFit ℓ w Pt (N + 1) y.1 ∧ E0KemTrFit ℓ w Pt (N + 1) y.2)
    (Bc := 0 + 0 + 0 + 2 ^ 36) (Bk := 0 + (0 + (16384 * ℓ + 5 * 2 ^ 36) + 0))
    (ok_stepKemFailSendAtomicC ℓ w Pt C K Dh encPt encT decT lam hLaw hWin hPt768 hCapFit q N _ _ _ (by omega) hN
      (ok_trivE ctx0 _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact e0KemTrFit_of_trackFit hp.1.1.2.2)
      (ok_trivE ctx0 _ rfl fun _ _ _ => trivial) (ok_trivE ctx0 _ rfl fun _ _ _ => trivial)) ?_ (by omega)
  refine ok_ite ctx0 _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True)
    (Bb := 0) (Bbody := 0 + (0 + (16384 * ℓ + 5 * 2 ^ 36) + 0))
    (ok_trivE ctx0 _ rfl fun _ _ _ => by split <;> trivial)
    (ok_trivE ctx0 _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
      obtain ⟨⟨⟨⟨⟨-, hst⟩, -⟩, -⟩, -, hk2⟩, -⟩ := hp
      exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
          (by intro _ h; cases h) (by intro _ h; cases h),
        hst.1.mono (by omega) (by omega), e0TrackFit_swap hst.2 (e0KemTrFit_mono (by omega) hk2) (by omega)⟩) ?_ (by omega)
  refine ok_bind ctx0
    (Qa := fun _ (out : (liftTy (Pt := Pt) (.prod EB32 (e2eGsTy ℓ))).denote) =>
      (aEnc ℓ Pt (.bytes 32) out.1).length ≤ 18 * ℓ + 2 ^ 20 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) out.2)
    (Bc := 0 + (16384 * ℓ + 5 * 2 ^ 36)) (Bk := 0)
    (e0_ok_call1C ctx0 (e0PostSendA ℓ Pt C K Dh encPt encT decT lam q) _
      (Pa := fun a => E0GsFit ℓ Pt e (N + 1) a.1)
      (Qc := fun _ (out : (liftTy (Pt := Pt) (.prod EB32 (e2eGsTy ℓ))).denote) =>
        (aEnc ℓ Pt (.bytes 32) out.1).length ≤ 18 * ℓ + 2 ^ 20 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) out.2)
      (ok_trivE ctx0 _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp.1.1.2)
      (ok_postSendE2EA ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hq hN he) (fun _ _ _ _ _ h => h))
    ?_ (by omega)
  refine ok_pureE ctx0 _ rfl rfl fun ρ hp hρ => ?_
  rcases ρ with _ | ⟨out, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨v, _⟩⟩⟩⟩⟩
  obtain ⟨⟨⟨⟨⟨⟨-, hst⟩, -⟩, -⟩, hk1, -⟩, -⟩, hct, hgs⟩ := hp
  have hlenN : v.1.2.2.length ≤ N := hst.2.2.2.1
  have hctV : Fits w (aEnc ℓ Pt (.bytes 32) out.1).length := hρ.1.1
  have hct' : (aEnc ℓ Pt (.bytes 32) out.1).length ≤ 18 * ℓ + 2 ^ 20 := hct
  have hraw := aEnc_bytes_length ℓ Pt 32 out.1
  refine ⟨⟨exprFitsW_of_trivFits hw64 _ _ rfl _, exprFitsW_of_trivFits hw64 _ _ rfl _,
    exprFitsW_of_trivFits hw64 _ _ rfl _, exprFitsW_of_trivFits hw64 _ _ rfl _,
    exprFitsW_of_trivFits hw64 _ _ rfl _, fits_le40 hw64 ((Nat.add_le_add_right hlenN 1).trans (by omega))⟩,
    le_of_eq rfl, fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨hctV, trivial, trivial⟩
      (fun wire hw => by
        have hw' : wire = out.1 := (Option.some.inj hw).symm
        rw [hw']; omega)
      (by intro _ h; cases h), hgs,
    e0TrackFit_cons hst.2 (e0KemTrFit_mono (by omega) hk1) (by omega) hctV
      (le_trans hct' (by simp only [e0Blob]; omega)) (fits_le40 hw64 ((Nat.add_le_add_right hlenN 1).trans (by omega)))⟩

private theorem u0PreSend_cert {qep e N : ℕ} (hqep : qep < 2 ^ 39) (hN : N < 2 ^ 40) :
    CtxOK ctx0 (fun (ρ : Env [liftTy (Pt := Pt) (U0PreIn ℓ)]) =>
        E0GsFit ℓ Pt e N (envHd ρ).1)
      (liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl
        (Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step.preSendE2EC
          (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT) (2 + 1) qep))
      (fun _ (y : (Ty.opt (liftTy (Pt := Pt) (U0PreOut ℓ))).denote) =>
        ∀ v, y = some v → E0GsFit ℓ Pt e (N + 1) v.1) 6 := by
  have hw64 := (ctx0).hw64
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step.preSendE2EC, e2eSamIfNec512C, liftCompCoins]
  refine ok_ite ctx0 _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True) (Bb := 0) (Bbody := 6)
    (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨ep0_fit hw64, by split <;> trivial⟩)
    (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨trivial, fun _ h => nomatch h⟩) ?_ (by omega)
  refine ok_bind ctx0 (Qa := fun _ _ => True) (Bc := 6) (Bk := 0)
    (ok_caseOpt ctx0 _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := 6)
      (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨trivial, by split <;> trivial⟩)
      (ok_bind ctx0 (Qa := fun _ _ => True) (Bc := 6) (Bk := 0) (ctx0).ok_draw512
        (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial⟩) (by omega))
      (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨⟨trivial, trivial⟩, trivial⟩) (by omega)) ?_ (by omega)
  refine ok_caseOpt ctx0 _ _ _ (Pn := fun _ => True) (Qa := fun _ g1 => E0GsFit ℓ Pt e (N + 1) g1) (Be := 0) (Bbody := 0)
    (ok_noOpE ctx0 _ rfl fun ρ hP _ => by
      let Γe : List (Ty ESig) := [.prod EBV512 .bool,
        U0PreIn ℓ]
      have hep := fw_e2eEpMgmtE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)
        hw64 (Γ := Γe) (2 + 1) qep (by norm_num) hqep (.fst .v1) (.fst (.snd .v1)) (.snd .v0) ρ
        (ep0_fit hw64)
        (ep0_fit hw64)
        (ep0_fit hw64)
        hN (by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hP.1.1)
      exact ⟨hep.1, by
        cases hEv : (LE (e2eEpMgmtE (O' := EOps) (2 + 1) qep
            (.fst .v1) (.fst (.snd .v1)) (.snd .v0) : Expr EOps Γe _)).eval ρ with
        | none => exact trivial
        | some g1 => exact hep.2 g1 hEv⟩)
    (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨trivial, fun _ h => nomatch h⟩) ?_ (by omega)
  refine ok_caseOpt ctx0 _ _ _ (Pn := fun _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := 0)
    (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨trivial, by split <;> trivial⟩)
    (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨ep0_fit hw64,
      by rcases ρ with _ | ⟨_, _⟩; exact fun _ hv => by cases hv; exact hP.1.2⟩) ?_ (by omega)
  exact ok_ite ctx0 _ _ _ (Pt_true := fun _ => True) (Pf_false := fun _ => True) (Bb := 0) (Bbody := 0)
    (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨by
      let Γs : List (Ty ESig) := [EPl, e2eGsTy ℓ,
        .prod EBV512 .bool,
        U0PreIn ℓ]
      have hG1 : E0GsFit ℓ Pt e (N + 1) ((LE (.v1 : Expr EOps Γs (e2eGsTy ℓ))).eval ρ) := by
        rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP.1.2
      exact fw_e2eSafeChE (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh) (encPt := encPt) (lam := lam)
        hw64 (Γ := Γs) (2 + 1) (by norm_num) .v1 (.fst (.snd .v3)) ρ trivial trivial
        (fun t ht => (hG1.2.2.2.2.2.2.1 t ht).trans hN), by split <;> trivial⟩)
    (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨trivial, fun _ h => nomatch h⟩)
    (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨ep0_fit hw64,
      by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact fun _ hv => by cases hv; exact hP.1.1.2⟩) (by omega)

private theorem u0PostSend_cert {q e N : ℕ} (hq : q < 2 ^ 39) (hN : N < 2 ^ 40) (he : e ≤ N) :
    CtxOK ctx0 (fun (ρ : Env [liftTy (Pt := Pt) (U0PreOut ℓ)]) =>
        E0GsFit ℓ Pt e (N + 1) (envHd ρ).1)
      (liftCompCoins (I' := coinOnlyIface ℓ Pt) rfl
        (Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step.postSendE2EC
          (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (decT := decT) (encT := encT) q (2 + 1)))
      (fun _ (y : (Ty.prod (B 32) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
        (aEnc ℓ Pt (.bytes 32) y.1).length ≤ 18 * ℓ + 2 ^ 20 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2)
      (16384 * ℓ + 5 * 2 ^ 36) := by
  have hw64 := (ctx0).hw64
  dsimp only [Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Step.postSendE2EC, liftCompCoins]
  refine ok_bind ctx0
    (Qa := fun _ (out : (liftTy (Pt := Pt) (.prod EGs EB32)).denote) =>
      GhostSnapTightW ℓ Pt (e + 1) out.1 ∧ (aEnc ℓ Pt (.bytes 32) out.2).length ≤ 18 * ℓ + 2 ^ 20)
    (Bc := 0 + 16384 * ℓ + 5 * 2 ^ 36) (Bk := 0)
    (ok_drSendC ctx0 (epMax := e) (fits_le40 hw64 (by omega)) (by omega) (coinE2ECompLift (coinOnlyIface ℓ Pt) rfl)
      (Γ := [U0PreOut ℓ])
      (.pair (pGet (e2eGsSt (.fst .v0)) (.fst (.snd .v0))) (.pair (.fst (.snd (.snd .v0))) (.fst (.snd (.snd (.snd .v0)))))) (Be := 0)
      (ok_noOpE ctx0 _ rfl fun ρ hG _ => ⟨ep0_fit hw64,
        by rcases ρ with _ | ⟨⟨_, p, _⟩, _⟩; cases p <;> [exact hG.1; exact hG.2.1]⟩)) ?_ (by omega)
  refine ok_noOpE ctx0 _ rfl fun ρ hP _ => ?_
  rcases ρ with _ | ⟨⟨st', ct'⟩, _ | ⟨⟨g, p, m, r, ic⟩, ρ0⟩⟩
  have hG1 := hP.1.mono (Nat.le_succ e) le_rfl
  have hm : (aEnc ℓ Pt .plain m).length ≤ e0Blob ℓ := by
    change (BitCodec.encode m).length ≤ e0Blob ℓ; rw [encode_plain_len]; simp only [e0Blob]; omega
  have h1 : @LE.le ℕ _ g.2.2.2.1.1 (N + 1) := hP.1.2.2.1; have h2 : @LE.le ℕ _ g.2.2.2.1.2 (N + 1) := hP.1.2.2.2.1
  have h3 : @LE.le ℕ _ g.2.2.2.2.1.1 (N + 1) := hP.1.2.2.2.2.1; have h4 : @LE.le ℕ _ g.2.2.2.2.1.2 (N + 1) := hP.1.2.2.2.2.2.1
  let Γp : List (Ty ESig) := [.prod EGs EB32,
    U0PreOut ℓ]
  let posE : Expr EOps Γp posTy :=
    .pair (.fst (.snd .v1)) (.pair (pGet (e2eGsEpoch (.fst .v1)) (.fst (.snd .v1))) (.add (pGet (e2eGsIdx (.fst .v1)) (.fst (.snd .v1))) (.nat 1)))
  refine ⟨⟨trivial, fits_e2eRecordE (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh) (encPt := encPt) (lam := lam)
      hw64 (Γ := Γp) q (2 + 1) hq (by norm_num) (.fst .v1) (.fst (.snd .v1)) (.fst .v0) posE
      (.fst (.snd (.snd .v1))) (.snd .v0) (.snd (.snd (.snd (.snd .v1)))) (.cons (st', ct') (.cons (g, p, m, r, ic) ρ0))
      trivial trivial trivial
      ⟨trivial, ep0_fit hw64,
        ep0_fit hw64, fits_le41 hw64 (by norm_num),
        by cases p <;> exact fits_le41 hw64 (Nat.le_trans (Nat.add_le_add_right ‹_› 1) (by omega))⟩
      trivial trivial trivial (N := N + 1) (by omega) hG1⟩, ?_⟩
  rw [ij_eval_liftExpr_pair]
  exact ⟨hP.2.2, E0GsFit.mono (Pt := Pt) le_rfl (show N + 1 + 1 ≤ N + e0Grow by simp only [e0Grow]; omega)
    (e0Fit_e2eRecordE (C := C) (K := K) (encT := encT) (decT := decT) (Dh := Dh) (encPt := encPt) (lam := lam)
      (Γ := Γp) q (2 + 1) (.fst .v1) (.fst (.snd .v1)) (.fst .v0) posE (.fst (.snd (.snd .v1))) (.snd .v0)
      (.snd (.snd (.snd (.snd .v1)))) (.cons (st', ct') (.cons (g, p, m, r, ic) ρ0)) (N := N + 1) hG1 hP.2.1
      (by cases p; exacts [Nat.le_succ_of_le h1, Nat.le_succ_of_le h2])
      (by cases p; exacts [Nat.succ_le_succ h3, Nat.succ_le_succ h4]) hm
      (le_trans hP.2.2 (by simp only [e0Blob]; omega)))⟩

private abbrev u0SendEnvT (ℓ : ℕ) (Pt : Type) : List (Ty (atomicSig ℓ Pt)) :=
  [.prod .bool (.prod PlainT (.prod (.opt PlainT) (.opt BV512))), sessionHaltedStTy ℓ Pt, liftTy (Pt := Pt) smQT]

private theorem u0SendArm_cert {q qep e N : ℕ} (hq : q < 2 ^ 39) (hqep : qep < 2 ^ 39) (hN : N < 2 ^ 40) (he : e ≤ N) :
    CtxOK ctx0 (Γ := u0SendEnvT ℓ Pt) (fun ρ => E0StFit ℓ Pt w e N (envHd (envTl ρ)))
      (sendArmC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) q (2 + 1) qep)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (sessionHaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (e + 1) (N + e0Grow) y.2) (e0SendB ℓ) := by
  have hw64 := (ctx0).hw64; have hw192 := (ctx0).hw192
  unfold sendArmC sendSomeContC
  refine ok_bind ctx0
    (Qa := fun _ (y : (Ty.opt (liftTy (Pt := Pt) (U0PreOut ℓ))).denote) =>
      ∀ v, y = some v → E0GsFit ℓ Pt e (N + 1) v.1) (Bc := 6) (Bk := 2 ^ 36 + (16384 * ℓ + 5 * 2 ^ 36))
    (ok_callSub1C ctx0
      (Pa := fun (p : (liftTy (Pt := Pt) (U0PreIn ℓ)).denote) =>
        E0GsFit ℓ Pt e N p.1) _ (.pair (.fst .v1) .v0) (Barg := 0) (Bsub := 6)
      (ok_trivE ctx0 _ rfl fun ρ hP _ => by rcases ρ with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; exact hP.1)
      (u0PreSend_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hqep hN)
      (fun _ _ _ _ _ hy => hy) (by omega)) ?_ (by unfold e0SendB; omega)
  refine ok_caseOpt ctx0 .v0 _ _ (Pn := fun _ => True)
    (Qa := fun _ (v : (liftTy (Pt := Pt) (U0PreOut ℓ)).denote) =>
      E0GsFit ℓ Pt e (N + 1) v.1) (Be := 0) (Bbody := 2 ^ 36 + (16384 * ℓ + 5 * 2 ^ 36))
    (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨trivial, by rcases ρ with _ | ⟨y, _⟩; cases y with | none => trivial | some v => exact hP.2 v rfl⟩)
    (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨⟨⟨trivial, trivial, trivial⟩, trivial⟩, by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
      exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
        (by intro _ h; cases h) (by intro _ h; cases h), hP.1.1.mono (by omega) (by omega)⟩⟩) ?_ (by omega)
  refine ok_bind ctx0
    (Qa := fun _ (out : (kemTrackT ℓ Pt).denote × (kemTrackT ℓ Pt).denote) =>
      E0KemTrFit ℓ w Pt (N + 1) out.1 ∧ E0KemTrFit ℓ w Pt (N + 1) out.2)
    (Bc := 0 + 0 + 0 + 2 ^ 36) (Bk := 16384 * ℓ + 5 * 2 ^ 36)
    (ok_stepKemFailSendAtomicC ℓ w Pt C K Dh encPt encT decT lam hLaw hWin hPt768 hCapFit q N
      (.fst (.snd .v3)) (.fst (.snd .v0)) (.fst (.snd (.snd (.snd .v0)))) (by omega) hN
      (ok_trivE ctx0 _ rfl fun ρ' hP' _ => by
        rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩⟩; exact e0KemTrFit_of_trackFit hP'.1.1.2)
      (ok_trivE ctx0 _ rfl fun _ _ _ => trivial) (ok_trivE ctx0 _ rfl fun _ _ _ => trivial)) ?_ (by omega)
  refine ok_caseOpt ctx0 (trE_cand (.fst .v0)) _ _
    (Pn := fun _ => True) (Qa := fun _ _ => True) (Be := 0) (Bbody := 16384 * ℓ + 5 * 2 ^ 36)
    (ok_noOpE ctx0 _ rfl fun _ _ _ => ⟨trivial, by split <;> trivial⟩) ?_
    (ok_noOpE ctx0 _ rfl fun ρ'' hP'' _ => ⟨⟨⟨trivial, trivial, trivial⟩, trivial, trivial, trivial⟩, by
      rcases ρ'' with _ | ⟨_, _ | ⟨⟨_, trC⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, _⟩, _⟩⟩⟩⟩⟩⟩
      exact ⟨fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨trivial, trivial, trivial⟩
        (by intro _ h; cases h) (by intro _ h; cases h), hP''.1.1.1.1.1.mono (by omega) (by omega),
        e0TrackFit_swap hP''.1.1.1.1.2 (e0KemTrFit_mono (by simp only [e0Grow]; omega) hP''.1.2.2) (by omega)⟩⟩)
    (by omega)
  refine ok_bind ctx0
    (Qa := fun _ (y : (Ty.prod (B 32) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
      (aEnc ℓ Pt (.bytes 32) y.1).length ≤ 18 * ℓ + 2 ^ 20 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2)
    (Bc := 16384 * ℓ + 5 * 2 ^ 36) (Bk := 0)
    (ok_callSub1C ctx0
      (Pa := fun (p : (liftTy (Pt := Pt) (U0PreOut ℓ)).denote) =>
        E0GsFit ℓ Pt e (N + 1) p.1) _ .v1 (Barg := 0) (Bsub := 16384 * ℓ + 5 * 2 ^ 36)
      (ok_trivE ctx0 _ rfl fun ρ'' hP'' _ => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP''.1.1.2)
      (u0PostSend_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam hq hN he)
      (fun _ _ _ _ _ hy => hy) (by omega)) ?_ (by omega)
  refine ok_noOpE ctx0 _ rfl fun ρ''' hP''' hEnv''' => ?_
  rcases ρ''' with _ | ⟨⟨ct', g'⟩, _ | ⟨⟨trF, _⟩, _ | ⟨v1, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _, hwL⟩, _⟩⟩⟩⟩⟩⟩
  have hT0 := hP'''.1.1.1.1.1.2
  have hHw1Fit := fits_le41 hw64 ((Nat.add_le_add_right hT0.2.2.1 1).trans (hN.trans (by norm_num)))
  have hctLen : (aEnc ℓ Pt (.bytes 32) ct').length ≤ 18 * ℓ + 2 ^ 20 := hP'''.2.1
  have hl := aEnc_bytes_length ℓ Pt 32 ct'
  refine ⟨⟨⟨trivial, trivial, trivial⟩, trivial, trivial, ⟨trivial, trivial⟩, trivial, hHw1Fit⟩,
    fun t => smRBits_length_le_spkSessRespCap hw192 t _ ⟨hEnv'''.1.1, trivial, trivial⟩
      (fun wire hw => by have hw' : wire = ct' := (Option.some.inj hw).symm; rw [hw']; omega)
      (by intro _ h; cases h),
    hP'''.2.2, e0TrackFit_cons hT0 (e0KemTrFit_mono (by simp only [e0Grow]; omega) hP'''.1.1.2.1)
      (by simp only [e0Grow]; omega) hEnv'''.1.1 (le_trans hctLen (by simp only [e0Blob]; omega)) hHw1Fit⟩

/-! ## §3. Step Dispatchers & Final `#25` / `#26` Assembly -/

private theorem e0_ok_liftGsArm {argT : Ty (atomicSig ℓ Pt)}
    (cArm : Comp AOps (coinOnlyIface ℓ Pt) [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) argT]
      (.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))))
    (ArgOK : argT.denote → Prop) (B : ℕ)
    (hcert : E0GsArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam cArm ArgOK B)
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (stE : Expr AOps Γ (epoch0HaltedStTy ℓ Pt)) (argE : Expr AOps Γ argT)
    {e N : ℕ} (hN : N < 2 ^ 40) (he : e ≤ N)
    (hst : exprTrivFits stE = true) (harg : exprTrivFits argE = true)
    (hP : ∀ ρ, P ρ → E0StFit ℓ Pt w e N (stE.eval ρ) ∧ ArgOK (argE.eval ρ)) :
    CtxOK ctx0 P (liftGsArmTrackC cArm stE argE)
      (fun _ (y : (Ty.prod (smRATy ℓ Pt) (epoch0HaltedStTy ℓ Pt)).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (e + 1) (N + e0Grow) y.2) B := by
  have hpair : exprTrivFits (Expr.pair stE argE) = true := by
    show (exprTrivFits stE && exprTrivFits argE) = true; rw [hst, harg]; rfl
  unfold liftGsArmTrackC
  refine ok_bind ctx0 (Qa := fun _ (v : (Ty.prod (epoch0HaltedStTy ℓ Pt) argT).denote) => E0StFit ℓ Pt w e N v.1 ∧ ArgOK v.2)
    (Bc := 0) (Bk := B) (ok_trivE ctx0 _ hpair fun ρ hp _ => hP ρ hp) ?_ (by omega)
  refine ok_bind ctx0
    (Qa := fun _ (y : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
      E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2) (Bc := 0 + B) (Bk := 0)
    (e0_ok_call1C ctx0 cArm _ (Pa := fun (v : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) argT).denote) =>
        E0GsFit ℓ Pt e N v.1 ∧ ArgOK v.2)
      (Qc := fun _ (y : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2)
      (ok_trivE ctx0 _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _⟩; exact ⟨hp.2.1.1, hp.2.2⟩)
      (hcert e N hN he) (fun _ _ _ _ _ h => h))
    (ok_trivE ctx0 _ rfl fun ρ hp _ => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.2.1, hp.2.2, hp.1.2.1.2.mono (Nat.le_add_right _ _)⟩) (by omega)

private theorem e0StepCert_closed {n q qep : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    E0StepCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam n q (min qep (q + 4)) := by
  intro x k t hk ht
  have hq1 : 1 ≤ q := by omega
  have hnW := e0_hnW_of_widthOK hℓ hq32 hW
  have hN : e0Cap (q - (k + 1)) < 2 ^ 40 := by show 8 + 4 * (q - (k + 1)) < 2 ^ 40; omega
  have he : q - (k + 1) ≤ e0Cap (q - (k + 1)) := by show q - (k + 1) ≤ 8 + 4 * (q - (k + 1)); omega
  have hpost : ∀ (y : (Ty.prod (smRATy ℓ Pt) (epoch0HaltedStTy ℓ Pt)).denote),
      E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (q - (k + 1) + 1) (e0Cap (q - (k + 1)) + e0Grow) y.2 →
      (smRBits t y.1).length ≤ spkSessRespCap ℓ ∧ E0Reach ℓ Pt w q x k y.2 := fun y h => by
    have h1 : q - (k + 1) + 1 = q - k := by omega
    have h2 : e0Cap (q - (k + 1)) + e0Grow = e0Cap (q - k) := by show 8 + 4 * (q - (k + 1)) + 4 = 8 + 4 * (q - k); omega
    rw [h1, h2] at h; exact ⟨h.1 t, by omega, h.2⟩
  dsimp only [epoch0OracleStepTrackC]
  refine ok_bind ctx0 (Qa := fun _ (v : (Ty.prod (epoch0HaltedStTy ℓ Pt) (liftTy (Pt := Pt) smQT)).denote) =>
      E0StFit ℓ Pt w (q - (k + 1)) (e0Cap (q - (k + 1))) v.1 ∧ v.2 = (e2eSessionCodec ℓ Pt).qenc t)
    (Bc := 0) (Bk := spkSessXS ℓ q n)
    (ok_trivE ctx0 _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.1.2, hp.2⟩) ?_ (by omega)
  refine ok_caseSum ctx0 _ _ _ (Qa := fun _ a => (e2eSessionCodec ℓ Pt).qenc t = .inl a)
    (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr b) (Be := 0) (Bbody := spkSessXS ℓ q n)
    (ok_trivE ctx0 _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨⟨_, _ | _⟩, _⟩ <;> exact hp.2.2.symm)
    (ok_postQ ctx0 (e0SendArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
        (by omega) (by omega) hN he _ _ rfl rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.2.1)
      (fun _ y _ h => hpost y h) (e0SendB_le_XS ℓ hq1 hℓ)) ?_ (by omega)
  refine ok_caseSum ctx0 _ _ _ (Qa := fun _ a => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inl a))
    (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr b)) (Be := 0) (Bbody := spkSessXS ℓ q n)
    (ok_trivE ctx0 _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_ | _, _⟩ <;> exact hp.2)
    (ok_postQ ctx0 (e0SendArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam
        (by omega) (by omega) hN he _ _ rfl rfl fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp.1.1.2.1)
      (fun _ y _ h => hpost y h) (e0SendB_le_XS ℓ hq1 hℓ)) ?_ (by omega)
  refine ok_caseSum ctx0 _ _ _ (Qa := fun _ a => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inl a)))
    (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr b))) (Be := 0) (Bbody := spkSessXS ℓ q n)
    (ok_trivE ctx0 _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_ | _, _⟩ <;> exact hp.2)
    (SessOK.conseq (e0DlArmCert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega) hℓ hnW _ _ hN he)
      (fun ρ hp => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨hp.1.1.1.2.1, (e0_qenc_dl t hp.2).trans ht⟩)
      (fun _ y _ h => hpost y h) (e0DlB_le_XS ℓ hq1 hℓ)) ?_ (by omega)
  exact ok_caseSum ctx0 _ _ _ (Qa := fun _ a => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inl a))))
    (Qb := fun _ b => (e2eSessionCodec ℓ Pt).qenc t = .inr (.inr (.inr (.inr b)))) (Be := 0) (Bbody := spkSessXS ℓ q n)
    (ok_trivE ctx0 _ rfl fun ρ hp _ => by rcases ρ with _ | ⟨_ | _, _⟩ <;> exact hp.2)
    (ok_postQ ctx0 (e0_ok_liftGsArm ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam _ _ _
        (e0IjArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega) (by omega) hℓ hnW)
        _ _ hN he rfl rfl fun ρ hp => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact ⟨hp.1.1.1.1.2.1, (e0_qenc_ij t hp.2).trans ht⟩)
      (fun _ y _ h => hpost y h) (e0IjB_le_XS ℓ hq1 hℓ))
    (ok_postQ ctx0 (e0_ok_liftGsArm ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam _ _ _
        (e0CrArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega))
        _ _ hN he rfl rfl fun ρ hp => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact ⟨hp.1.1.1.1.2.1, trivial⟩)
      (fun _ y _ h => hpost y h) (by unfold spkSessXS; omega)) (by omega)

private theorem u0StepCert_closed {n q qep : ℕ} (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    ∀ (x : (Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))).denote)
      (k : ℕ) (t : (SessG ℓ).Domain), k < q → (BitCodec.encode t).length ≤ n →
      CtxOK ctx0 (fun ρ => E0Reach ℓ Pt w q x (k + 1) (ρ.get .zero) ∧ ρ.get (.succ .zero) = (e2eSessionCodec ℓ Pt).qenc t)
        (r1OracleStepTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) q (2 + 1) (min qep (q + 4)))
        (fun _ (v : (Ty.prod (smRATy ℓ Pt) (sessionHaltedStTy ℓ Pt)).denote) =>
          (smRBits t v.1).length ≤ spkSessRespCap ℓ ∧ E0Reach ℓ Pt w q x k v.2) (spkSessXS ℓ q n) := by
  intro x k t hk ht
  have hq1 : 1 ≤ q := by omega
  have hnW := e0_hnW_of_widthOK hℓ hq32 hW
  let e := q - (k + 1); let N := e0Cap e
  have hN : N < 2 ^ 40 := by dsimp only [N, e0Cap, e0Base, e0Grow, e]; omega
  have he : e ≤ N := by dsimp only [N, e0Cap, e0Base, e0Grow]; omega
  let PostStep : (Ty.prod (smRATy ℓ Pt) (sessionHaltedStTy ℓ Pt)).denote → Prop :=
    fun y => E0RespFit ℓ Pt y.1 ∧ E0StFit ℓ Pt w (e + 1) (N + e0Grow) y.2
  have hPost : ∀ y, PostStep y → (smRBits t y.1).length ≤ spkSessRespCap ℓ ∧ E0Reach ℓ Pt w q x k y.2 := by
    rintro ⟨r, st'⟩ ⟨hR, hS⟩
    have he1 : e + 1 = q - k := by dsimp only [e]; omega
    have hN1 : N + e0Grow = e0Cap (q - k) := by dsimp only [N, e, e0Cap, e0Base, e0Grow]; omega
    rw [he1, hN1] at hS; exact ⟨hR t, Nat.le_of_lt hk, hS⟩
  refine ok_postQ ctx0 (Q := fun _ y => PostStep y) ?_ (fun _ y _ hy => hPost y hy) le_rfl
  unfold r1OracleStepTrackC
  refine ok_caseSum ctx0 (classifyQryE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) .v1)
    _ _ (Qa := fun _ _ => True)
    (Qb := fun _ (r3 : (Ty.sum (.prod .bool (B 32)) (.sum (.prod .bool (B 32)) .bool) : Ty (atomicSig ℓ Pt)).denote) =>
      match r3 with
      | .inl a => (aEnc ℓ Pt (.bytes 32) a.2).length ≤ n
      | .inr (.inl a) => (aEnc ℓ Pt (.bytes 32) a.2).length ≤ n
      | .inr (.inr _) => True)
    (Be := 0) (Bbody := spkSessXS ℓ q n)
    (ok_trivE ctx0 _ rfl fun ρ hP _ => by
      rcases ρ with _ | ⟨_, _ | ⟨qry, _⟩⟩; have hqenc : qry = (e2eSessionCodec ℓ Pt).qenc t := hP.2; subst hqenc
      rcases t with ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨p, c⟩) | ⟨p, c⟩) | _)
      · exact trivial
      · exact trivial
      · exact (e0_qenc_dl (Pt := Pt) (.inl (.inl (.inr (p, c)))) rfl).trans ht
      · exact (e0_qenc_ij (Pt := Pt) (.inl (.inr (p, c))) rfl).trans ht
      · exact trivial)
    (ok_monoB ctx0 (SessOK.conseq (u0SendArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega) (by omega) hN he)
      (fun ρ hP => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hP.1.1.2) (fun _ _ _ hy => hy) le_rfl)
      (e0SendB_le_XS ℓ hq1 hℓ)) ?_ (by omega)
  refine ok_caseSum ctx0 .v0 _ _
    (Qa := fun _ (dlArg : (Ty.prod .bool (B 32) : Ty (atomicSig ℓ Pt)).denote) => (aEnc ℓ Pt (.bytes 32) dlArg.2).length ≤ n)
    (Qb := fun _ (r2 : (Ty.sum (.prod .bool (B 32)) .bool : Ty (atomicSig ℓ Pt)).denote) =>
      match r2 with | .inl ijArg => (aEnc ℓ Pt (.bytes 32) ijArg.2).length ≤ n | .inr _ => True)
    (Be := 0) (Bbody := spkSessXS ℓ q n)
    (ok_trivE ctx0 _ rfl fun ρ hP _ => by rcases ρ with _ | ⟨_ | (_ | _), _⟩; exact hP.2; exact hP.2; exact trivial)
    (ok_monoB ctx0 (SessOK.conseq (u0DlArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega) hℓ hnW hN he)
      (fun ρ hP => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨hP.1.1.1.2, hP.2⟩) (fun _ _ _ hy => hy) le_rfl)
      (e0DlB_le_XS ℓ hq1 hℓ)) ?_ (by omega)
  refine ok_caseSum ctx0 .v0 _ _
    (Qa := fun _ (ijArg : (Ty.prod .bool (B 32) : Ty (atomicSig ℓ Pt)).denote) => (aEnc ℓ Pt (.bytes 32) ijArg.2).length ≤ n)
    (Qb := fun _ _ => True) (Be := 0) (Bbody := spkSessXS ℓ q n)
    (ok_trivE ctx0 _ rfl fun ρ hP _ => by rcases ρ with _ | ⟨_ | _, _⟩; exact hP.2; exact trivial) ?_ ?_ (by omega)
  · refine ok_bind ctx0
      (Qa := fun _ (y : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2)
      (Bc := e0IjRefuseB ℓ n q + e0IjElseB ℓ n) (Bk := 0)
      (ok_callSub1C ctx0
        (Pa := fun (p : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (B 32))).denote) =>
          E0GsFit ℓ Pt e N p.1 ∧ (aEnc ℓ Pt (.bytes 32) p.2.2).length ≤ n)
        (u0IjA ℓ Pt C K Dh encPt encT decT lam q (min qep (q + 4))) (.pair (.fst .v3) .v0)
        (Barg := 0) (Bsub := e0IjRefuseB ℓ n q + e0IjElseB ℓ n)
        (ok_trivE ctx0 _ rfl fun ρ hP _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact ⟨hP.1.1.1.1.2.1, hP.2⟩)
        (u0IjArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega) (by omega) hℓ hnW e N hN he)
        (fun _ _ _ _ _ hy => hy) (Nat.zero_add _).le)
      (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨⟨trivial, trivial, trivial⟩, by
        rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩
        exact ⟨hP.2.1, hP.2.2, hP.1.1.1.1.1.2.2.mono (Nat.le_add_right N e0Grow)⟩⟩)
      (by rw [Nat.add_zero]; exact e0IjB_le_XS ℓ hq1 hℓ)
  · refine ok_bind ctx0
      (Qa := fun _ (y : (Ty.prod (smRATy ℓ Pt) (liftTy (Pt := Pt) (e2eGsTy ℓ))).denote) =>
        E0RespFit ℓ Pt y.1 ∧ E0GsFit ℓ Pt (e + 1) (N + e0Grow) y.2) (Bc := 2 ^ 34) (Bk := 0)
      (ok_callSub1C ctx0
        (Pa := fun (p : (Ty.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool).denote) => E0GsFit ℓ Pt e N p.1 ∧ True)
        (u0CrA ℓ Pt C K Dh encPt encT decT lam q) (.pair (.fst .v3) .v0) (Barg := 0) (Bsub := 2 ^ 34)
        (ok_trivE ctx0 _ rfl fun ρ hP _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩; exact ⟨hP.1.1.1.1.2.1, trivial⟩)
        (u0CrArm_cert ℓ w Pt hLaw hWin hPt768 hCapFit C K Dh encPt encT decT lam (by omega) e N hN he)
        (fun _ _ _ _ _ hy => hy) (by omega))
      (ok_noOpE ctx0 _ rfl fun ρ hP _ => ⟨⟨trivial, trivial, trivial⟩, by
        rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩⟩
        exact ⟨hP.2.1, hP.2.2, hP.1.1.1.1.1.2.2.mono (Nat.le_add_right N e0Grow)⟩⟩)
      (by unfold spkSessXS; omega)

end Arms

section Final

variable (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (hLaw : LawfulBitCodec Pt) (hWin : RAMWordWindow w)
  (hPt768 : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)

/-- **`#25`**: tight coin-RAM runtime bounds for `v1SessionRedsHaltedClamped.epoch0Red`. -/
def epoch0Red_tightRuntime (idA idB : IdentityKey) {n qep q : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    SessCoinTightRuntimeBounds n q hLaw hWin
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).epoch0Red :=
  have hCF := e0_capFit (ℓ := ℓ) (w := w) hWin.1 hℓ
  epoch0Red_tightRuntime_of_certs ℓ w Pt hLaw hWin hPt768 hCF C K Dh encPt encT decT lam idA idB hℓ hq32 hW
    (e0InitCert ℓ w Pt hLaw hWin hPt768 hCF C K Dh encPt encT decT lam idA idB)
    (e0StepCert_closed ℓ w Pt hLaw hWin hPt768 hCF C K Dh encPt encT decT lam hℓ hq32 hW)
    (e0FinCert ℓ w Pt hLaw hWin hPt768 hCF C K Dh encPt encT decT lam (by omega))

/-- **`#26`**: tight coin-RAM runtime bounds for `v1SessionRedsHaltedClamped.uniformStartRed`. -/
def uniformStartRed_tightRuntime (idA idB : IdentityKey) {n qep q : ℕ}
    (hℓ : ℓ < 10 ^ 6) (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    SessCoinTightRuntimeBounds n q hLaw hWin
      (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).uniformStartRed := by
  have hCF := e0_capFit (ℓ := ℓ) (w := w) hWin.1 hℓ
  have hOps := v1SessionRedsHaltedClamped_uniformStartRed_redOps_spqrSplit (ℓ := ℓ) (Pt := Pt)
    C K idA idB Dh encPt encT decT lam qep q
  rw [v1SessionRedsHaltedClamped_uniformStartRed] at hOps ⊢
  unfold uniformStartRedHalted at hOps ⊢; simp only [hℓ, ↓reduceIte] at hOps ⊢
  unfold qepClamp at hOps ⊢
  have hFinTriv : exprTrivFits (uniformStartHaltedFinishE C K (Pt := Pt) Dh encPt encT decT lam ℓ) = true := by
    unfold uniformStartHaltedFinishE; rw [exprTrivFits, exprTrivFits_renExpr_aops]
    exact Bool.and_eq_true_iff.mpr ⟨rfl, exprTrivFits_liftExpr _ rfl⟩
  have hIn : ∀ x : (Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))).denote,
      ValFitsW w (aEnc ℓ Pt)
        (Ty.prod (BV256 (ℓ := ℓ) (Pt := Pt)) (BV256 (ℓ := ℓ) (Pt := Pt))) x :=
    fun x => ⟨e0_bv256_fit ℓ w Pt hWin.1 x.1, e0_bv256_fit ℓ w Pt hWin.1 x.2⟩
  exact sessCoinTightRuntimeBounds_of_sessOK hLaw hWin hIn
    (fun t ht => e0_qenc_valFitsW ℓ w Pt hWin.1 hW t ht) _ hOps (E0Reach ℓ Pt w q)
    (fun x k _ _ hR => e0Reach_valFitsW ℓ w Pt hCF hWin.1 (by omega) x k hR)
    (e0InitCert ℓ w Pt hLaw hWin hPt768 hCF C K Dh encPt encT decT lam idA idB)
    (u0StepCert_closed ℓ w Pt hLaw hWin hPt768 hCF C K Dh encPt encT decT lam hℓ hq32 hW)
    (fun _ _ _ _ => ok_trivE (e0Ctx ℓ w Pt hLaw hWin hPt768 hCF C K Dh encPt encT decT lam) _
      hFinTriv fun _ _ _ => trivial)

end Final

end Computational.Proofs.WordRAM.Session.DynSpkRegimeEpoch0
