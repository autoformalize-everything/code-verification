/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted  -- proof-setup: allow-public-import simFig8StepCorrC, simFig8HaltedStepSendC, simFig8HaltedSendHookC, stepKemFailSendFig8C, callSub2C, and simHaltedT appear in exported signatures
public import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimSendCorr  -- proof-setup: allow-public-import exprNoOpArithCons and sessOK_liftSessReE_noOpArithCons re-exported for SimFig8QPredSend51
public import Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase  -- proof-setup: allow-public-import F8QuerySuite, F8Reach, f8ReachShp, f8TightChalWeight, spqrSiteD1600, and liftSessReC appear in exported signatures
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8State
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr
import Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionWalker
import Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep

/-!
# `SessOK` Certificates for Halted `Corrupt` & `Send` Arms of `simFig8` (`OuterDFSimF8SOKSendCorr`)

**Not trusted.** Proves `SessOK` at `spqrSiteD1600` under `F8QuerySuite` for the halted **Corrupt**
and **Send** arms of `#51` (`simFig8`), delegating shared step engines to `OuterDFRegimeSimStep`
and `AutoSessOuterdfSimSendCorr`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (boolEq isSomeE orE otherE pGet pSet posEpoch posIdx posSender posTy sendsInE)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G SessG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (B BV256 BV512 Comp Env Expr GhostStT Iface PlainT PtT SMTag Ty U32 Var
  atomicSessionOps atomicSig fig8CtT fig8SmIface fig8StT lpubT recvResultDec smQT smRT)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKSendCorr

open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessSpqrKemOp)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (boolEqE ekSideIsAE
  encRandBvAtomicE honestExchangeFailsAtomicC isHeaderReceivedV1E issue1275FixEsC
  issue1275ScanStepE nextKemCandAtomicC stepKemFailSendAtomicC swapPairsStepE trE_c trE_cand
  trE_e trE_st)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (mkPubAtomicC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (callSub2C haltedSendInpT
  isHaltedSendOrChallE liftCoinToFig8C simFig8HaltedSendHookC simFig8HaltedStepSendC simHaltedT
  stepKemFailSendFig8C)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT
  simBaseT simFullT simMirT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (compTblEmptyE compTblGetE
  compTblInsertE compTblOfListE eLet mChall mComp mCorrAllowedFastE mEpoch mIdx mInWinE
  mNoBobEpoch0E mNoSpkCorrE mTrans mWin sOpPure scBase scKept scSnaps srecPos ssAmb ssChains
  ssHonest ssMir ssMk ssPn ssPq ssStopped ssUnackA)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepCorr (corrBlockedE corrChainsUpdE
  corrNoneReplyE corrSomeOutE simFig8StepCorrBody simFig8StepCorrC)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8StepSend (scPostSendAtomicE simSendQueryC
  unpackSendQE)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux (bytesCat_poly_sessOK
  bytesDrop_poly_sessOK bytesLen_poly_sessOK bytesLit_poly_sessOK bytesTakeK_poly_sessOK
  u32OfNat_poly_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (bytes_len_le_of_sat
  exprNoOpArithCons exprNoOpArithConsB liftSessReC_caseOpt_sessOK liftSessReC_ite_sessOK
  noGrow_sessOK pure_mem_gsupp_poly sessOK_poly_pure sessOK_poly_pureB)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimSendCorr (encRandBvAtomicE_poly_sessOK
  honestExchangeFails_gen_sessOK issue1275ScanStepPolyE_poly_sessOK keptSendAtomicE_poly_sessOK
  nextKemCand_gen_sessOK simMirMidShp stepPostKemSendE_poly_sessOK)
open Computational.Proofs.WordRAM.Session.ChallSimQueryCerts (f8TightChalWeight)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (smRTFitsTS)
open Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep (corrChainsReveal_poly_sessOK
  corrStepCore_poly_sessOK eval_v0 eval_v1 eval_v2 fits64 get_succ_eq_envTl get_zero_eq_envHd
  haltedSendCore_poly_sessOK natCap_lt61 outerPrimCap_le postCorrCore_poly_sessOK
  postSendCore_poly_sessOK scPostCorrFull_poly_sessOK scPostSendFull_poly_sessOK sendAnsPost_poly)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (RawSnapsWF fig8CrAnsShp
  honestBytesShp honestFig8CtShp keptShp listCap natCap outerPrimCap outerSessTS outerSessXS
  primAnsShp simFullShp skCap smRTFitsTS_none spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (kemTrackReachShp
  liftSessReE_ite_sessOK liftSessReE_letE_sessOK liftSessReE_pair_sessOK smRTFitsTS_of_arms_lt1M)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReC_caseSum_qFree liftSessReC_iter_qFree liftSessReC_renameM liftSessReE
  liftSessReE_of_qFree liftSessReE_renameM)
open Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKBase (F8QuerySuite F8Reach
  f8QuerySuite_toPolyPrim f8ReachShp_mono liftSessReC_chalQuery_f8_sessOK
  liftSessReC_draw256_f8_sessOK liftSessReC_draw512_f8_sessOK)

local notation:25 h:25 " <~ " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)
local notation:25 h:25 " <~T " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ _ => trivial) hB)

/-- Interface contract for `OuterDFSimCryptoSOK.mkPubAtomicC_sessOK` on `fig8SmIface ℓ Pt`. -/
@[expose] def MkPubF8SessOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (idA idB : IdentityKey) (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w hw0)))
    (qc : QueryCode
      (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))) : Prop :=
  ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (sBaseE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ (simBaseT ℓ Pt))
    (qBE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ .bool)
    (rqE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ BV512)
    (pnE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ U32),
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 sBaseE)
      (fun _ sb => sb.2.1.1.length ≤ 3000000 ∧ sb.2.1.2.length ≤ 3000000) 0 →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 qBE)
      (fun _ _ => True) 0 →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 rqE)
      (fun _ _ => True) 0 →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0 pnE)
      (fun _ _ => True) 0 →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) hw0
        (mkPubAtomicC (fig8SmIface ℓ Pt) idA idB sBaseE qBE rqE pnE))
      (fun _ y => ∀ out, y = some out →
        Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
        Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      (2 ^ 40)

private abbrev f8FullReach (ℓ q j : ℕ) {Pt : Type} [BitCodec Pt]
    (s : (simFullT ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (simFullT ℓ Pt) (simFullShp ℓ q j) s ∧ RawSnapsWF s.2.2.2

section AutoVars

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "f8BaseI" =>
  sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "f8ReFn" =>
  sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
local notation "lF8E" => liftSessReE C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "lF8C" => liftSessReC C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem p0 {hw0 : 0 < w}
    {A : AnsPred (reSampI f8BaseI (f8ReFn hw0))} {qc : QueryCode f8BaseI}
    (hw64 : 64 ≤ w) {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop}
    {e : Expr aSessOps Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hno : exprNoOpArithCons 10 e) (hQ : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → Q ρ (e.eval ρ)) :
    SOKw A (WD16 hw0 qc) P (lF8E hw0 e) Q B :=
  sessOK_poly_pure hw64 (fits64 hw64 (by norm_num)) hno hQ

private theorem pB {hw0 : 0 < w}
    {A : AnsPred (reSampI f8BaseI (f8ReFn hw0))} {qc : QueryCode f8BaseI}
    (hw64 : 64 ≤ w) {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop}
    {e : Expr aSessOps Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hno : exprNoOpArithConsB 10 e = true := by rfl)
    (hQ : ∀ ρ, P ρ → EnvFitsW w sEnc ρ → Q ρ (e.eval ρ)) :
    SOKw A (WD16 hw0 qc) P (lF8E hw0 e) Q B :=
  sessOK_poly_pureB hw64 (fits64 hw64 (by norm_num)) hno hQ

private theorem pT {hw0 : 0 < w}
    {A : AnsPred (reSampI f8BaseI (f8ReFn hw0))} {qc : QueryCode f8BaseI}
    (hw64 : 64 ≤ w) {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop}
    {e : Expr aSessOps Γ t} {B : ℕ} (hno : exprNoOpArithCons 10 e) :
    SOKw A (WD16 hw0 qc) P (lF8E hw0 e) (fun _ _ => True) B :=
  p0 hw64 hno fun _ _ _ => trivial

private theorem callSub2C_sessOK {ιW : Type} {W : OracleSpec ιW}
    {I : Iface sSig (unifSpec + W)} {hw0 : 0 < w}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {WD : SiteD aSessOps (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty sSig)} {Ta Tb R : Ty sSig}
    {P : Env Γ → Prop} {Qa : Ta.denote → Prop} {Qb : Tb.denote → Prop}
    {Q : R.denote → Prop} {Ba Bb Bc : ℕ}
    {c : Comp aSessOps (withAtomicSmp I) [Ta, Tb] R}
    {aE : Expr aSessOps Γ Ta} {bE : Expr aSessOps Γ Tb}
    (ha : SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 aE) (fun _ va => Qa va) Ba)
    (hb : SOKw A WD P (liftSessReE C K Dh encPt encT decT lam I hw0 bE) (fun _ vb => Qb vb) Bb)
    (hc : SOKw A WD (fun ρ₂ : Env [Ta, Tb] => Qa (envHd ρ₂) ∧ Qb (envHd (envTl ρ₂)))
      (liftSessReC C K Dh encPt encT decT lam I hw0 c) (fun _ r => Q r) Bc) :
    SOKw A WD P (liftSessReC C K Dh encPt encT decT lam I hw0 (callSub2C c aE bE))
      (fun _ r => Q r) (Bb + Ba + Bc) := by
  dsimp only [callSub2C, Comp.wkTop2]
  rw [liftSessReC_bind, liftSessReC_bind,
    show liftSessReC C K Dh encPt encT decT lam I hw0 (.ret (aE.renameM (fun ⦃_⦄ v => .succ v))) =
      liftSessReE C K Dh encPt encT decT lam I hw0 (aE.renameM (fun ⦃_⦄ v => .succ v)) from rfl,
    liftSessReE_renameM, liftSessReC_renameM]
  have ha' := ha.renameM (P' := fun ρ₁ : Env (Tb :: Γ) => P (envTl ρ₁) ∧ Qb (envHd ρ₁))
    (Q' := fun _ x => Qa x) (fun ⦃_⦄ v => .succ v) fun ρ₁ hp₁ hρ₁ => by
      rcases ρ₁ with _ | ⟨_, ρ₀⟩; exact ⟨ρ₀, hp₁.1, hρ₁.2, fun _ _ => rfl, fun _ h => h⟩
  refine (SessOK.bind hb (SessOK.bind ha' ?_)) <~ (Nat.add_assoc Bb Ba Bc).symm.le
  exact hc.renameM _ fun ρ₂ hp₂ hρ₂ => by
    rcases ρ₂ with _ | ⟨va, _ | ⟨vb, _⟩⟩
    exact ⟨.cons va (.cons vb .nil), ⟨hp₂.2, hp₂.1.2⟩, ⟨hρ₂.1, hρ₂.2.1, trivial⟩,
      (fun ⦃_⦄ v => by
        cases v with | zero => rfl | succ v => cases v with | zero => rfl | succ v => nomatch v),
      fun _ h => h⟩

private theorem swapPairsStepE_f8_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI f8BaseI (f8ReFn (by omega)))) (qc : QueryCode f8BaseI)
    {Γ : List (Ty sSig)} {P : Env (.prod (B 2048) (B 2048) :: Γ) → Prop}
    (hP : ∀ ρ, P ρ → (envHd ρ).1.length ≤ 2048 ∧ (envHd ρ).2.length ≤ 2048) :
    SOKw A (WD16 (by omega) qc) P (lF8E (by omega) swapPairsStepE)
      (fun _ out => out.1.length ≤ 2048 ∧ out.2.length ≤ 2048) (2 ^ 27) := by
  have hRem : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) (.fst .v0))
      (fun _ bs => bs.length ≤ 2048) 0 :=
    p0 hw64 trivial fun ρ hp _ => by simp only [Expr.eval, eval_v0]; exact (hP ρ hp).1
  have hAcc : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) (.snd .v0))
      (fun _ bs => bs.length ≤ 2048) 0 :=
    p0 hw64 trivial fun ρ hp _ => by simp only [Expr.eval, eval_v0]; exact (hP ρ hp).2
  have hLen := bytesLen_poly_sessOK hw64 hw192 A qc 2048 (by decide) (L := 2048) (by norm_num) hRem
  have hCond : SOKw A (WD16 (by omega) qc) P
      (lF8E (by omega) (.lt (.nat 1) (sOpPure (.bytesLen 2048) (.fst .v0))))
      (fun _ _ => True) (2 ^ 22) := by
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl] at hLen ⊢
    exact SessOK.ret A _ (fun ρ hp hρ => ⟨fits64 hw64 (by norm_num), hLen.fits ρ hp hρ⟩)
      (fun _ _ _ => trivial) fun ρ hp hρ => by
        change 0 + exprWork _ _ ρ ≤ 2 ^ 22; rw [Nat.zero_add]
        exact (hLen.dyn ρ hp hρ).trans (by norm_num)
  have hDrop : ∀ k : ℕ, k < 10 →
      SOKw A (WD16 (by omega) qc) P
        (lF8E (by omega) (sOpPure (.bytesDrop 2048) (.pair (.nat k) (.fst .v0))))
        (fun _ bs => bs.length ≤ 2048) (2 ^ 24) := fun k hk =>
    (bytesDrop_poly_sessOK hw64 hw192 A qc 2048 (by decide) (L := 2048) (by norm_num)
      (p0 (P := P) (e := .pair (.nat k) (.fst .v0))
        (Q := fun _ p => p.1 < 2 ^ 60 ∧ p.2.length ≤ 2048) (B := 0) hw64
        ⟨hk.le, trivial⟩ fun ρ hp _ => by
          simp only [Expr.eval, eval_v0]; exact ⟨lt_trans hk (by norm_num), (hP ρ hp).1⟩)).conseq
      (B' := 2 ^ 24) (fun _ h => h) (fun _ _ _ h => h.1) (by norm_num)
  have hb0 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2048 1 (by decide) (by decide)
    (L := 2048) (by norm_num) hRem).conseq (B' := 2 ^ 24) (fun _ h => h) (fun _ _ _ h => h.1)
    (by norm_num)
  have hb1 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2048 1 (by decide) (by decide)
    (L := 2048) (by norm_num) (hDrop 1 (by decide))).conseq (B' := 2 ^ 25) (fun _ h => h)
    (fun _ _ _ h => h.1) (by norm_num)
  have hSwap2 := (bytesCat_poly_sessOK hw64 hw192 A qc 1 1 (by decide) (by decide)
    (L₁ := 1) (L₂ := 1) (by decide) (by decide) (liftSessReE_pair_sessOK hb1 hb0)).conseq
    (B' := 2 ^ 26) (fun _ h => h) (fun _ _ _ h => h.1) (by norm_num)
  have hCatAcc := (bytesCat_poly_sessOK hw64 hw192 A qc 2048 2 (by decide) (by decide)
    (L₁ := 2048) (L₂ := 2) (by decide) (by decide) (liftSessReE_pair_sessOK hAcc hSwap2)).conseq
    (B' := 2 ^ 26 + 2 ^ 24) (fun _ h => h) (fun _ _ _ h => h.1) (by norm_num)
  have hAcc' := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2050 2048 (by decide) (by decide)
    (L := 2050) (by norm_num) hCatAcc).conseq (Q' := fun _ (bs : Bytes) => bs.length ≤ 2048)
    (B' := 2 ^ 26 + 2 ^ 25) (fun _ h => h) (fun _ _ _ h => h.1) (by norm_num)
  exact (liftSessReE_ite_sessOK hCond
    ((liftSessReE_pair_sessOK (hDrop 2 (by decide)) hAcc') <~
      (by norm_num : _ ≤ 2 ^ 26 + 2 ^ 25 + 2 ^ 24))
    (pB (B := 2 ^ 26 + 2 ^ 25 + 2 ^ 24) hw64 rfl fun ρ hp _ => by
      simp only [eval_v0]; exact hP ρ hp)) <~ (by norm_num)

private theorem issue1275FixEsC_f8_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192) (hℓ : ℓ < 10 ^ 6)
    (A : AnsPred (reSampI f8BaseI (f8ReFn (by omega)))) (qc : QueryCode f8BaseI)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} {esE : Expr aSessOps Γ (B 2080)} {Bes : ℕ}
    (hes : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) esE)
      (fun _ bs => SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) bs) Bes) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (liftCoinToFig8C (issue1275FixEsC esE)))
      (fun _ out => SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) out)
      (Bes + (2 ^ 38 + 2 ^ 37)) := by
  have h2048 : Fits w 2048 := fits64 hw64 (by norm_num)
  have hCapGe : 9 * 2080 + 1 ≤ outerPrimCap ℓ := le_trans (by norm_num) (Nat.le_add_left _ _)
  have hPrimLen : ∀ bs : Bytes, SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) bs →
      bs.length ≤ 2 ^ 22 := fun bs hbs =>
    (bytes_len_le_of_sat (m := 2080) hbs).trans
      ((Nat.div_le_div_right (c := 9) (Nat.sub_le_sub_right (outerPrimCap_le hℓ) 1)).trans
        (by norm_num))
  dsimp only [issue1275FixEsC, liftCoinToFig8C]
  rw [liftSessReC_bind, liftSessReC_bind, liftSessReC_iter_qFree _ _ _ _ _ _ _ _ _ 256 _ _ rfl]
  let P1 : Env (B 2080 :: Γ) → Prop := fun ρ₁ =>
    P (envTl ρ₁) ∧ SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) (envHd ρ₁)
  have hDrop1536 := (bytesDrop_poly_sessOK hw64 hw192 A qc 2080 (by decide) (L := 2 ^ 22)
    (by norm_num)
    (sessOK_poly_pureB (P := P1) (e := .pair (.nat 1536) .v0)
      (Q := fun _ p => p.1 < 2 ^ 60 ∧ p.2.length ≤ 2 ^ 22) (B := 0) hw64 h2048 rfl
      fun ρ₁ hp₁ _ => by simp only [Expr.eval, eval_v0]; exact ⟨by norm_num, hPrimLen _ hp₁.2⟩)).conseq
    (B' := 2 ^ 34) (fun _ h => h) (fun _ _ _ h => h.1) (by norm_num)
  have hErrSlice := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2080 512 (by decide) (by decide)
    (L := 2 ^ 22) (by norm_num) hDrop1536).conseq (B' := 2 ^ 35) (fun _ h => h)
    (fun _ _ _ h => h.1) (by norm_num)
  have hInitScan := (liftSessReE_pair_sessOK hErrSlice
    (pT (P := P1) (e := (.none : Expr aSessOps _ (.opt .bool))) (B := 0) hw64 trivial)).conseq
    (Q' := fun _ (out : Bytes × Option Bool) => out.1.length ≤ 512) (B' := 2 ^ 35)
    (fun _ h => h) (fun _ _ _ h => h.1) (Nat.add_zero _).le
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl] at hInitScan
  have hScanIter : SOKw A (WD16 (by omega) qc) P1
      (.iter 256 _ (lF8E (by omega) issue1275ScanStepE))
      (fun _ (out : Bytes × Option Bool) => out.1.length ≤ 512) (2 ^ 35 + 256 * 2 ^ 29) :=
    SessOK.iter 256 _ _ (fun _ _ (out : Bytes × Option Bool) => out.1.length ≤ 512)
      (fits64 hw64 (by norm_num))
      (fun ρ₁ hp₁ hρ₁ => ⟨hInitScan.fits ρ₁ hp₁ hρ₁, hInitScan.dyn ρ₁ hp₁ hρ₁,
        hInitScan.post ρ₁ hp₁ hρ₁ _ (pure_mem_gsupp_poly _)⟩)
      fun _ _ => issue1275ScanStepPolyE_poly_sessOK hw64 hw192 A qc fun _ hp' => hp'.2
  let P2 : Env (.prod (B 512) (.opt .bool) :: B 2080 :: Γ) → Prop :=
    fun ρ₂ => P1 (envTl ρ₂) ∧ (envHd ρ₂).1.length ≤ 512
  have hFlipBr : SOKw A (WD16 (by omega) qc) P2 (lF8C (by omega) (.bind
        (.iter 1024 (.pair (sOpPure (.bytesTakeK 2080 2048) .v1)
          (sOpPure (.bytesLit 2048 []) .unit)) (.ret swapPairsStepE))
        (.ret (sOpPure (.bytesCat 2048 32) (.pair (.snd .v0)
          (sOpPure (.bytesTakeK 2080 32) (sOpPure (.bytesDrop 2080) (.pair (.nat 2048) .v2))))))))
      (fun _ out => SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) out)
      (2 ^ 37 + 2 ^ 36 + 2 ^ 34) := by
    rw [liftSessReC_bind, liftSessReC_iter_qFree _ _ _ _ _ _ _ _ _ 1024 _ _ rfl]
    have hTake2048 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2080 2048 (by decide) (by decide)
      (L := 2 ^ 22) (by norm_num) (p0 (P := P2) (e := .v1) (Q := fun _ bs => bs.length ≤ 2 ^ 22)
        (B := 0) hw64 trivial fun ρ₂ hp₂ _ => by simp only [eval_v1]; exact hPrimLen _ hp₂.1.2)).conseq
      (B' := 2 ^ 33) (fun _ h => h) (fun _ _ _ h => h.1) (by norm_num)
    have hLitNil := (bytesLit_poly_sessOK hw64 hw192 A qc 2048 [] (by decide) (by decide)
      (P := P2)).conseq (Q' := fun _ (bs : Bytes) => bs.length ≤ 2048) (fun _ h => h)
      (fun _ _ _ h => by rw [h.1]; decide) le_rfl
    have hInitSwap := (liftSessReE_pair_sessOK hTake2048 hLitNil) <~ (by norm_num : _ ≤ 2 ^ 34)
    rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl] at hInitSwap
    have hSwapIter : SOKw A (WD16 (by omega) qc) P2 (.iter 1024 _ (lF8E (by omega) swapPairsStepE))
        (fun _ (out : Bytes × Bytes) => out.1.length ≤ 2048 ∧ out.2.length ≤ 2048)
        (2 ^ 34 + 1024 * 2 ^ 27) :=
      SessOK.iter 1024 _ _
        (fun _ _ (out : Bytes × Bytes) => out.1.length ≤ 2048 ∧ out.2.length ≤ 2048)
        (fits64 hw64 (by norm_num))
        (fun ρ₂ hp₂ hρ₂ => ⟨hInitSwap.fits ρ₂ hp₂ hρ₂, hInitSwap.dyn ρ₂ hp₂ hρ₂,
          hInitSwap.post ρ₂ hp₂ hρ₂ _ (pure_mem_gsupp_poly _)⟩)
        fun _ _ => swapPairsStepE_f8_sessOK hw64 hw192 A qc fun _ hp' => hp'.2
    let P3 : Env (.prod (B 2048) (B 2048) :: .prod (B 512) (.opt .bool) :: B 2080 :: Γ) → Prop :=
      fun ρ₃ => P2 (envTl ρ₃) ∧ ((envHd ρ₃).1.length ≤ 2048 ∧ (envHd ρ₃).2.length ≤ 2048)
    have hDrop2048 := (bytesDrop_poly_sessOK hw64 hw192 A qc 2080 (by decide) (L := 2 ^ 22)
      (by norm_num)
      (sessOK_poly_pureB (P := P3) (e := .pair (.nat 2048) .v2)
        (Q := fun _ p => p.1 < 2 ^ 60 ∧ p.2.length ≤ 2 ^ 22) (B := 0) hw64 h2048 rfl
        fun ρ₃ hp₃ _ => by simp only [Expr.eval, eval_v2]; exact ⟨by norm_num, hPrimLen _ hp₃.1.1.2⟩)).conseq
      (B' := 2 ^ 34) (fun _ h => h) (fun _ _ _ h => h.1) (by norm_num)
    have hTail32 := (bytesTakeK_poly_sessOK hw64 hw192 A qc 2080 32 (by decide) (by decide)
      (L := 2 ^ 22) (by norm_num) hDrop2048).conseq (B' := 2 ^ 35) (fun _ h => h)
      (fun _ _ _ h => h.1) (by norm_num)
    have hCatFinal := (bytesCat_poly_sessOK hw64 hw192 A qc 2048 32 (by decide) (by decide)
      (L₁ := 2048) (L₂ := 32) (by decide) (by decide)
      (liftSessReE_pair_sessOK (pB (P := P3) (e := .snd .v0) (Q := fun _ bs => bs.length ≤ 2048)
        (B := 0) hw64 rfl fun ρ₃ hp₃ _ => by simp only [Expr.eval, eval_v0]; exact hp₃.2.2)
        hTail32)).conseq
      (Q' := fun _ (out : Bytes) => SatE (B 2080) (primAnsShp ℓ (outerPrimCap ℓ) 0 (B 2080)) out)
      (B' := 2 ^ 36) (fun _ h => h)
      (fun _ out _ h => ⟨(Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2080)).mpr
          (by have hlen : out.length ≤ 2080 := h.1; change out.length + 2080 - 1 < 2 * 2080; omega))).trans
          (Nat.le_add_left 1 _),
        by rw [SessLiftSOK.aEnc_bytes_length]
           exact (Nat.add_le_add_right (Nat.mul_le_mul_left 9 h.1) 1).trans hCapGe⟩) (by norm_num)
    exact (SessOK.bind hSwapIter hCatFinal) <~ (by norm_num)
  exact (SessOK.bind hes (SessOK.bind hScanIter (liftSessReC_ite_sessOK
    (pB (P := P2) (e := .caseOpt (.snd .v0) (.bool false) .v0) (Q := fun _ _ => True)
      (B := 0) hw64 rfl fun _ _ _ => trivial) hFlipBr
    (pB (B := 2 ^ 37 + 2 ^ 36 + 2 ^ 34) hw64 rfl fun ρ₂ hp₂ _ => by
      simp only [eval_v1]; exact hp₂.1.2)))) <~
    (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (by norm_num) Bes)

/-! ## §1. Internal Corrupt & Send Step Engines (Instantiations of `OuterDFRegimeSimStep`) -/

section PrivF8

variable [Inhabited Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
  (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
  (capTag : SMTag → ℕ)
  (A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt) w
      (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 63) hw64))))
  (qc : QueryCode
    (sessBaseIface ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)))
  (hSuite : F8QuerySuite C K Dh encPt encT decT lam w
    (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 63) hw64) capTag A qc)

include hw64 hw192 hPt hℓ capTag A qc hSuite

private theorem corrSomeOutE_f8_sessOK {q j : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
    (idA idB : IdentityKey) (hCapCr : capTag .cr ≤ skCap q)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {sE : Expr aSessOps Γ (simFullT ℓ Pt)} {qE : Expr aSessOps Γ .bool}
    {stE : Expr aSessOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt))}
    (hs : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) sE) (fun _ s => f8FullReach ℓ q j s) 0)
    (hq : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) qE) (fun _ _ => True) 0)
    (hst : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) stE)
      (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp (capTag .cr) fig8CapNat) st) 0) :
    SOKw A (WD16 (by omega) qc) P (lF8E (by omega) (corrSomeOutE idA idB q sE qE stE))
      (fun _ res =>
        (BitCodec.encode res.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17 ∧
        (BitCodec.encode (res.1.2.1.map recvResultDec)).length ≤ 8 * ℓ + 1024 ∧
        (BitCodec.encode res.1.2.2).length ≤ 2 ^ 25 + 8 ∧ f8FullReach ℓ q (j + 1) res.2)
      (2 ^ 36) := by
  dsimp only [corrSomeOutE]
  refine postCorrCore_poly_sessOK (q := q) (j := j) (capCr := capTag .cr)
    (StPre := f8FullReach ℓ q j) (StPost := f8FullReach ℓ q (j + 1))
    hw64 hw192 hPt hℓ hq32 hj idA idB A qc (f8QuerySuite_toPolyPrim hPt hSuite)
    sE qE stE (scBase (.fst .v1)) _ _ rfl hs hq hst ?_
    (fun ρ₂ hp₂ => by simp only [scBase, Expr.eval, eval_v1]; exact hp₂.2.1.1.1) ?_
  · dsimp only [corrChainsUpdE, eLet]
    exact (liftSessReE_letE_sessOK
      (liftSessReE_pair_sessOK
        (pB hw64 (e := .fst .v0) (B := 0) rfl fun ρ₁ hp₁ _ => by simp only [Expr.eval, eval_v0]; exact hp₁.2.1.1)
        (liftSessReE_pair_sessOK (pB hw64 (e := .fst (.snd .v0)) (Q := fun _ _ => True) (B := 0) rfl fun _ _ _ => trivial)
          (pB hw64 (e := .snd (.snd .v0)) (B := 0) rfl fun ρ₁ hp₁ _ => by
            simp only [Expr.eval, eval_v0]; exact hp₁.2.2.2)))
      (corrChainsReveal_poly_sessOK (j := j) (capCr := capTag .cr) hw64 hw192 hPt hℓ A qc
        (f8QuerySuite_toPolyPrim hPt hSuite)
        (.and (.fst (.snd .v0)) (.eqN (.snd (mEpoch (ssMir (scBase (.fst .v0))))) (.nat 0)))
        (ssChains (scBase (.fst .v0))) (.snd (.snd .v0))
        (ssChains (scBase (.fst .v1))) (ssChains (scBase (.fst .v1)))
        (pB hw64 (B := 0) rfl fun _ _ _ => trivial) rfl rfl rfl rfl
        (fun ρ hp => by simp only [ssChains, scBase, Expr.eval, eval_v0]; exact hp.2.1.1.2.2.2.2.2.1)
        (fun ρ hp => by simp only [Expr.eval, eval_v0]; exact hp.2.2.2)
        (fun _ _ => rfl) (fun _ _ => rfl))) <~ (by norm_num)
  · exact scPostCorrFull_poly_sessOK (q := q) (j := j) (capCr := capTag .cr) false
      hw64 hq32 hj hCapCr A qc (.fst .v2) (.fst (.snd .v2)) (.snd (.snd .v2)) .v1 .v0
      rfl rfl rfl rfl rfl fun ρ₃ hp₃ => by
        simp only [Expr.eval, eval_v0, eval_v1, eval_v2]
        exact ⟨hp₃.1.1.2.1.1, hp₃.1.1.2.1.2, hp₃.1.1.2.2.2, hp₃.1.2, hp₃.2.1, hp₃.2.2⟩

private theorem simFig8StepCorrBody_sessOK {q k : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (idA idB : IdentityKey) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hCapCr : capTag .cr ≤ skCap q)
    (inp : (SessG ℓ).Domain) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (sE : Expr aSessOps Γ (simFullT ℓ Pt)) (qE : Expr aSessOps Γ .bool)
    (hs : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) sE) (fun _ s => f8FullReach ℓ q (q - k) s) 0)
    (hq : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) qE) (fun _ _ => True) 0) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (simFig8StepCorrBody idA idB q sE qE))
      (fun _ res => smRTFitsTS ℓ Pt (outerSessTS ℓ) inp res.1 ∧ f8FullReach ℓ q (q - (k - 1)) res.2)
      (2 ^ 37 + f8TightChalWeight w capTag .cr) := by
  have hjEq : q - (k - 1) = (q - k) + 1 := by omega
  have hq10 : Fits w (q + 10) := by sess_work_arith
  dsimp only [simFig8StepCorrBody, corrNoneReplyE]
  refine (corrStepCore_poly_sessOK (capCr := capTag .cr)
    (Bqry := 2 ^ 36 + f8TightChalWeight w capTag .cr)
    (StPre := f8FullReach ℓ q (q - k)) (StPost := f8FullReach ℓ q (q - (k - 1))) hw64 hℓ A qc inp
    (fun s hs => ⟨by rw [hjEq]; exact sat_mono sEnc _ _ _ s (f8ReachShp_mono (Nat.le_succ _)).1 hs.1, hs.2⟩)
    sE qE _ _ _ hs hq
    (sessOK_poly_pure hw64 hq10 (by
      dsimp only [corrBlockedE, orE, mCorrAllowedFastE, compTblOfListE, compTblEmptyE,
        compTblInsertE, compTblGetE, mInWinE, mNoSpkCorrE, sendsInE, pGet, pSet, boolEq, otherE,
        posSender, posEpoch, posIdx, srecPos, mChall, mTrans, mComp, mEpoch, mWin, ssMir,
        ssStopped, scBase, eLet, exprNoOpArithCons]
      repeat' first | refine ⟨?_, ?_⟩ | trivial | omega) fun _ _ _ => trivial)
    ((liftSessReC_chalQuery_f8_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .cr () rfl
      (SessOK.ret A (WD16 (by omega) qc) (e := .snd .v0)
        (fun ρ _ _ => AutoSessOuterdfSimPolyBase.exprFitsW_of_noGrowE w sEnc (.snd .v0) rfl ρ)
        (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))).conseq
      (fun _ h => h) (fun _ y _ hy st hst' => by rw [hst'] at hy; exact hy)
      (by dsimp only [tyDomBits, f8TightChalWeight]; omega))
    ((corrSomeOutE_f8_sessOK (q := q) (j := q - k) hw64 hw192 hPt hℓ capTag A qc hSuite
      hq32 (by omega) idA idB hCapCr
      (pB hw64 (e := .fst .v2) rfl fun ρ₃ hp₃ _ => by simp only [Expr.eval, eval_v2]; exact hp₃.1.1.2.1)
      (pB hw64 (e := .snd .v2) rfl fun _ _ _ => trivial)
      (pB hw64 (e := .v0) rfl fun ρ₃ hp₃ _ => by simp only [eval_v0]; exact hp₃.2)).conseq
      (fun _ h => h) (fun _ _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, by rwa [hjEq]⟩) le_rfl)) <~
    (by omega)

private theorem simFig8StepCorrC_sessOK {q k : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (idA idB : IdentityKey) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hCapCr : capTag .cr ≤ skCap q)
    (inp : (SessG ℓ).Domain) :
    SOKw A (WD16 (by omega) qc)
      (fun ρ : Env [simFullT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] => f8FullReach ℓ q (q - k) (envHd ρ))
      (lF8C (by omega) (simFig8StepCorrC idA idB q))
      (fun _ res => smRTFitsTS ℓ Pt (outerSessTS ℓ) inp res.1 ∧ f8FullReach ℓ q (q - (k - 1)) res.2)
      (2 ^ 37 + f8TightChalWeight w capTag .cr) := by
  have hjEq : q - (k - 1) = (q - k) + 1 := by omega
  let Qout : (Ty.prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (simFullT ℓ Pt)).denote → Prop := fun res =>
    smRTFitsTS ℓ Pt (outerSessTS ℓ) inp res.1 ∧ f8FullReach ℓ q (q - (k - 1)) res.2
  let Btot := 2 ^ 37 + f8TightChalWeight w capTag .cr
  have hStep : ∀ {Δ a b} {PΔ : Env Δ → Prop} (v : Var Δ (.sum a b))
      (sVar : Var (a :: Δ) (simFullT ℓ Pt))
      (cr : Comp aSessOps (withAtomicSmp (fig8SmIface ℓ Pt)) (b :: Δ) _),
      (∀ ρ : Env (a :: Δ), (PΔ (envTl ρ) ∧ True) → f8FullReach ℓ q (q - k) (ρ.get sVar)) →
      SOKw A (WD16 (by omega) qc) (fun ρ => PΔ (envTl ρ) ∧ True) (lF8C (by omega) cr)
        (fun _ res => Qout res) Btot →
      SOKw A (WD16 (by omega) qc) PΔ
        (lF8C (by omega) (.caseSum (.var v) (.ret (.pair corrNoneReplyE (.var sVar))) cr))
        (fun _ res => Qout res) Btot := by
    intro Δ a b PΔ v sVar cr hsV hcr
    rw [liftSessReC_caseSum_qFree _ _ _ _ _ _ _ _ _ _ _ _ rfl]
    refine (SessOK.caseSum (e := .var v) (Qa := fun _ _ => True) (Qb := fun _ _ => True)
      (Be := 0) (Bbody := Btot)
      (fun _ _ _ => ⟨trivial, le_rfl, fun _ _ => trivial, fun _ _ => trivial⟩)
      (p0 hw64 ⟨⟨trivial, trivial, trivial⟩, trivial⟩ fun ρ hp _ =>
        ⟨smRTFitsTS_none Pt inp, by
          rw [hjEq]; exact sat_mono sEnc (simFullT ℓ Pt) _ _ _
            (f8ReachShp_mono (Nat.le_succ _)).1 (hsV ρ hp).1,
         (hsV ρ hp).2⟩) hcr) <~ (Nat.zero_add Btot).le
  dsimp only [simFig8StepCorrC]
  refine hStep (.succ .zero) (.succ .zero) _
    (fun ρ hp => by simp only [get_zero_eq_envHd, get_succ_eq_envTl]; exact hp.1)
    (hStep .zero (.succ (.succ .zero)) _
      (fun ρ hp => by simp only [get_zero_eq_envHd, get_succ_eq_envTl]; exact hp.1.1)
      (hStep .zero (.succ (.succ (.succ .zero))) _
        (fun ρ hp => by simp only [get_zero_eq_envHd, get_succ_eq_envTl]; exact hp.1.1.1)
        (hStep .zero (.succ (.succ (.succ (.succ .zero)))) _
          (fun ρ hp => by simp only [get_zero_eq_envHd, get_succ_eq_envTl]; exact hp.1.1.1.1)
          (simFig8StepCorrBody_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite
            hq32 hk0 hkq idA idB hcapTag hCapCr inp _ _
            (p0 hw64 trivial fun ρ hp _ => by
              simp only [Expr.eval, get_zero_eq_envHd, get_succ_eq_envTl]; exact hp.1.1.1.1)
            (pT hw64 trivial)))))

private theorem simHaltedStepDispatchC_corr_sessOK {q k : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (idA idB : IdentityKey) (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hCapCr : capTag .cr ≤ skCap q)
    (inp : (SessG ℓ).Domain) {P : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
    (hP : ∀ ρ, P ρ → F8Reach ℓ q k (envHd ρ)) :
    SOKw A (WD16 (by omega) qc) P
      (lF8C (by omega) (.bind (callSub2C (simFig8StepCorrC idA idB q) (.fst .v0) .v1)
        (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1))))))
      (fun _ v => F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (2 ^ 37 + f8TightChalWeight w capTag .cr) := by
  have hjEq : q - (k - 1) = (q - k) + 1 := by omega
  rw [liftSessReC_bind]
  exact (SessOK.bind (callSub2C_sessOK (Qa := f8FullReach ℓ q (q - k)) (Qb := fun _ => True)
      (pB (P := P) (e := .fst .v0) (B := 0) hw64 rfl fun ρ hp _ => by
        simp only [Expr.eval, eval_v0]; exact ⟨(hP ρ hp).1.1, (hP ρ hp).2⟩)
      (pB (P := P) (e := .v1) (B := 0) hw64 rfl fun _ _ _ => trivial)
      ((simFig8StepCorrC_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite
        hq32 hk0 hkq idA idB hcapTag hCapCr inp).conseq
        (fun _ hp => hp.1) (fun _ _ _ h => h) le_rfl))
    (pB (B := 0) hw64 rfl fun ρ' hp' _ => by
      simp only [Expr.eval, eval_v0, eval_v1]
      exact ⟨⟨⟨hp'.2.2.1, by
        rw [hjEq]; exact (sat_mono sEnc _ _ _ _ (f8ReachShp_mono (Nat.le_succ _)) (hP _ hp'.1).1).2⟩,
        hp'.2.2.2⟩, hp'.2.1⟩)) <~ (by omega)

private theorem honestExchangeFailsAtomicC_f8_sessOK {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {seedE : Expr aSessOps Γ BV512} {randE : Expr aSessOps Γ BV256} {Bs Br : ℕ}
    (hseed : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) seedE) (fun _ s => SatE BV512 (2, 512) s) Bs)
    (hrand : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) randE) (fun _ r => SatE BV256 (1, 256) r) Br) :
    SOKw A (WD16 (by omega) qc) P
      (lF8C (by omega) (liftCoinToFig8C (honestExchangeFailsAtomicC seedE randE)))
      (fun _ _ => True) (Bs + Br + (2 ^ 39 + 2 ^ 36)) := by
  rw [show liftCoinToFig8C (honestExchangeFailsAtomicC seedE randE) =
      .bind (.ret (.pair (sessSpqrKemOp .kem768FromSeed seedE) randE))
        (.caseOpt (sessSpqrKemOp .kem768Encaps1 (.pair (.fst (.fst .v0)) (.snd .v0))) (.ret (.bool true))
          (.ite (.not (sessSpqrKemOp .kem768ValidPk (.pair (.fst (.fst .v1)) (.fst (.snd (.fst .v1))))))
            (.ret (.bool true))
            (.bind (liftCoinToFig8C (issue1275FixEsC (.fst (.snd .v0))))
              (.ret (.caseOpt (sessSpqrKemOp .kem768Encaps2 (.pair .v0 (.fst (.snd (.fst .v2))))) (.bool true)
                (.caseOpt (sessSpqrKemOp .kem768Decaps (.pair (.snd (.snd (.fst .v3))) (.pair (.fst .v2) .v0)))
                  (.bool true) (.not (sOpPure .bv256Eq (.pair .v0 (.snd (.snd .v3))))))))))) from rfl]
  exact (honestExchangeFails_gen_sessOK hw64 hw192 hPt hℓ A qc (f8QuerySuite_toPolyPrim hPt hSuite)
    seedE randE hseed hrand (liftCoinToFig8C (issue1275FixEsC (.fst (.snd .v0))))
    (Bfix := 2 ^ 38 + 2 ^ 37)
    fun hP1 => (issue1275FixEsC_f8_sessOK hw64 hw192 hℓ A qc
      (pB (e := .fst (.snd .v0)) (B := 0) hw64 rfl fun ρ₁ hp₁ _ => by
        simp only [Expr.eval, eval_v0]; exact hP1 ρ₁ hp₁)) <~ (Nat.zero_add _).le) <~T
    (Nat.add_le_add_left (by norm_num) (Bs + Br))

private theorem stepKemFailSendFig8C_sessOK {q j : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {trE : Expr aSessOps Γ (kemTrackT ℓ Pt)} {qBE : Expr aSessOps Γ .bool}
    {rqE : Expr aSessOps Γ BV512}
    (htr : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) trE)
      (fun _ tr => SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) tr) 0)
    (hqB : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) qBE) (fun _ _ => True) 0)
    (hrq : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) rqE) (fun _ rq => SatE BV512 (2, 512) rq) 0) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (stepKemFailSendFig8C q trE qBE rqE))
      (fun _ p => SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) p.1 ∧
        SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q (j + 1)) p.2) (2 ^ 40) := by
  dsimp only [stepKemFailSendFig8C, stepKemFailSendAtomicC, liftCoinToFig8C]
  rw [liftSessReC_bind, liftSessReC_bind]
  let inpT : Ty sSig := .prod (kemTrackT ℓ Pt) (.prod .bool BV512)
  let P0 : Env (inpT :: Γ) → Prop := fun ρ₀ => P (envTl ρ₀) ∧
    (SatE (kemTrackT ℓ Pt) (kemTrackReachShp ℓ q j) (envHd ρ₀).1 ∧ True ∧ SatE BV512 (2, 512) (envHd ρ₀).2.2)
  have hCand : SOKw A (WD16 (by omega) qc) P0
      (lF8C (by omega) (liftCoinToFig8C (nextKemCandAtomicC (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0)))))
      (fun _ cand => SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) cand) (2 ^ 39 + 2 ^ 38) := by
    rw [show liftCoinToFig8C (nextKemCandAtomicC (.fst .v0) (.fst (.snd .v0)) (.snd (.snd .v0))) =
        .bind (.ret (.pair (.fst .v0) (.pair (.fst (.snd .v0)) (.snd (.snd .v0)))))
          (.caseOpt (trE_cand (.fst .v0))
            (.ite (.and (boolEqE (ekSideIsAE (trE_e (.fst .v0))) (.fst (.snd .v0)))
                (isHeaderReceivedV1E (pGet (trE_st (.fst .v0)) (.fst (.snd .v0)))))
              (.caseSum (trE_c (.fst .v0)) (.ret .none) (.caseSum .v0
                (.bind (liftCoinToFig8C (honestExchangeFailsAtomicC .v0 (encRandBvAtomicE (.snd (.snd .v2)))))
                  (.ret (.ite .v0 (.some (.pair .v1 (encRandBvAtomicE (.snd (.snd .v3))))) .none)))
                (.ret .none)))
              (.ret .none)) (.ret (.some .v0))) from rfl]
    exact (nextKemCand_gen_sessOK hw64 hw192 hℓ A qc
      (pB hw64 (e := .fst .v0) (B := 0) rfl fun ρ₀ hp₀ _ => by simp only [Expr.eval, eval_v0]; exact hp₀.2.1)
      (pB hw64 (e := .fst (.snd .v0)) (B := 0) rfl fun _ _ _ => trivial)
      (pB hw64 (e := .snd (.snd .v0)) (B := 0) rfl fun ρ₀ hp₀ _ => by
        simp only [Expr.eval, eval_v0]; exact hp₀.2.2.2)
      (liftCoinToFig8C (honestExchangeFailsAtomicC .v0 (encRandBvAtomicE (.snd (.snd .v2)))))
      fun hPRL => honestExchangeFailsAtomicC_f8_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite
        (pB (B := 0) (e := .v0) hw64 rfl fun ρL hpL _ => by simp only [eval_v0]; exact hPRL ρL hpL)
        (encRandBvAtomicE_poly_sessOK hw64 hw192 A qc
          (pB (B := 0) (e := .snd (.snd .v2)) hw64 rfl fun _ _ _ => trivial))) <~
      (by norm_num)
  let P1 : Env (.opt (.prod BV512 BV256) :: inpT :: Γ) → Prop := fun ρ₁ =>
    P0 (envTl ρ₁) ∧ SatE (.opt (.prod BV512 BV256)) ((2, 512), (1, 256)) (envHd ρ₁)
  have hPost := stepPostKemSendE_poly_sessOK hw64 hw192 hPt hℓ hq32 hj.le A qc
    (f8QuerySuite_toPolyPrim hPt hSuite) (P := P1) (trE := .fst .v1) (qBE := .fst (.snd .v1))
    (rqE := .snd (.snd .v1)) (candE := .v0)
    (pB hw64 (e := .fst .v1) (B := 0) rfl fun ρ₁ hp₁ _ => by simp only [Expr.eval, eval_v1]; exact hp₁.1.2.1)
    (pB hw64 (e := .fst (.snd .v1)) (B := 0) rfl fun _ _ _ => trivial)
    (pB hw64 (e := .snd (.snd .v1)) (B := 0) rfl fun ρ₁ hp₁ _ => by
      simp only [Expr.eval, eval_v1]; exact hp₁.1.2.2.2)
    (pB hw64 (e := .v0) (B := 0) rfl fun ρ₁ hp₁ _ => by simp only [eval_v0]; exact hp₁.2)
  exact (SessOK.bind (liftSessReE_pair_sessOK htr (liftSessReE_pair_sessOK hqB hrq))
    (SessOK.bind hCand hPost)) <~ (by norm_num)

private theorem scPostSendAtomicE_f8_sessOK {q j : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) (idA idB : IdentityKey)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {sCE : Expr aSessOps Γ (simFullT ℓ Pt)} {s1E : Expr aSessOps Γ (simMirT ℓ Pt)}
    {qBE : Expr aSessOps Γ .bool} {m0E : Expr aSessOps Γ PlainT}
    {chBE : Expr aSessOps Γ .bool} {pq'E : Expr aSessOps Γ (B 32)}
    {pnE : Expr aSessOps Γ U32} {cVE : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
    (hsC : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) sCE) (fun _ sC => f8FullReach ℓ q j sC) 0)
    (hs1 : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) s1E)
      (fun _ s1 => SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) s1) 0)
    (hqB : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) qBE) (fun _ _ => True) 0)
    (hm0 : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) m0E)
      (fun _ m0 => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m0) 0)
    (hchB : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) chBE) (fun _ _ => True) 0)
    (hpq' : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) pq'E)
      (fun _ pq' => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq') 0)
    (hpn : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) pnE) (fun _ pn => SatE U32 (1, 32) pn) 0)
    (hcV : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) cVE)
      (fun _ c => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
        (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) 0) :
    SOKw A (WD16 (by omega) qc) P
      (lF8E (by omega) (scPostSendAtomicE idA idB sCE s1E qBE m0E chBE pq'E pnE cVE))
      (fun _ out => (sEnc (.bytes 32) out.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72 ∧
        f8FullReach ℓ q (j + 1) out.2)
      (2 ^ 39 + 2 ^ 34) := by
  dsimp only [scPostSendAtomicE]
  refine (postSendCore_poly_sessOK (q := q) (j := j) (Bbody := 2 ^ 39 + 2 ^ 30)
    (outT := .prod (B 32) (simFullT ℓ Pt))
    (StPre := f8FullReach ℓ q j)
    (Qout := fun out => (sEnc (.bytes 32) out.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72 ∧
      f8FullReach ℓ q (j + 1) out.2)
    hw64 hw192 hℓ A qc sCE s1E qBE m0E chBE pq'E pnE cVE _ hsC hs1 hqB hm0 hchB hpq' hpn hcV ?_) <~
    (by omega)
  refine (liftSessReE_letE_sessOK
    ((keptSendAtomicE_poly_sessOK hw64 hw192 hPt hℓ hq32 hj idA idB A qc
      (f8QuerySuite_toPolyPrim hPt hSuite)
      (pB (e := pGet (scKept (.fst .v1)) (.fst (.snd (.snd .v1)))) (B := 0) hw64 rfl
        fun ρ₁ hp₁ _ => by
          simp only [pGet, scKept, Expr.eval, eval_v0, eval_v1]
          cases (envHd (envTl ρ₁)).2.2.1 <;> [exact hp₁.1.2.1.1.2.1.1; exact hp₁.1.2.1.1.2.1.2])) <~
      (Nat.zero_add _).le)
    (liftSessReE_pair_sessOK
      (pB (e := .v1) (Q := fun _ w0 => (sEnc (.bytes 32) w0).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72)
        (B := 0) hw64 rfl fun ρ₂ hp₂ _ => by simp only [eval_v1]; exact hp₂.1.2.2)
      (scPostSendFull_poly_sessOK (q := q) (j := j) hw64 hq32 hj A qc
        (.fst .v2) (.fst (.snd .v2)) (.fst (.snd (.snd .v2))) (.fst (.snd (.snd (.snd .v2))))
        (.fst (.snd (.snd (.snd (.snd .v2))))) (.fst (.snd (.snd (.snd (.snd (.snd .v2))))))
        (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v2)))))))
        (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v2))))))) .v1 .v0
        (.fst .v3) (.fst .v4) (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v4)))))))
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
        (fun _ _ => rfl) (fun _ _ _ => ⟨rfl, rfl⟩)
        (fun ρ₂ hp₂ => by
          simp only [Expr.eval, eval_v1, eval_v2]
          exact ⟨hp₂.1.1.2.1.1, hp₂.1.1.2.1.2, hp₂.1.1.2.2.1, hp₂.1.1.2.2.2.2.1,
            hp₂.1.1.2.2.2.2.2.2.1, hp₂.1.1.2.2.2.2.2.2.2.1, hp₂.1.1.2.2.2.2.2.2.2.2.1, hp₂.1.2.1⟩)
        (pB (e := .v0) (B := 0) hw64 rfl fun ρ₂ hp₂ _ => by simp only [eval_v0]; exact hp₂.2)))) <~
    (by norm_num)

private theorem simSendQueryC_f8_sessOK {nc : ℕ} (hnc : fig8CapNat ≤ nc)
    (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hCapSend : capTag .tr ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ch ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {qBE : Expr aSessOps Γ .bool} {pubVE : Expr aSessOps Γ (lpubT (ℓ := ℓ) (Pt := Pt))}
    {m0E : Expr aSessOps Γ PlainT} {chalE : Expr aSessOps Γ (.opt PlainT)}
    {rcOptE : Expr aSessOps Γ (.opt BV256)}
    (hqB : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) qBE) (fun _ _ => True) 0)
    (hpub : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) pubVE)
      (fun _ pub => SatE lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) pub) 0)
    (hm0 : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) m0E)
      (fun _ m0 => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m0) 0)
    (hchal : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) chalE)
      (fun _ ch => SatE (.opt PlainT) (ℓ / 32 + 1, 8 * ℓ) ch) 0)
    (hrc : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) rcOptE)
      (fun _ rc => SatE (.opt BV256) (1, 256) rc) 0) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (simSendQueryC qBE pubVE m0E chalE rcOptE))
      (fun _ y => ∀ c, y = some c → SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ nc) c ∧
        (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
      (8192 * ℓ + 2 ^ 33) := by
  let lpubShp : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), ((4, 865), ((1, 256), (3, 577))))
  let tupT : Ty sSig := .prod (.opt PlainT) (.prod .bool (.prod lpubT (.prod PlainT (.opt BV256))))
  dsimp only [simSendQueryC]; rw [liftSessReC_bind]
  let P₀ : Env (tupT :: Γ) → Prop := fun ρ₀ => P (envTl ρ₀) ∧
    (SatE (.opt PlainT) (ℓ / 32 + 1, 8 * ℓ) (envHd ρ₀).1 ∧ True ∧ SatE lpubT lpubShp (envHd ρ₀).2.2.1 ∧
     SatE PlainT (ℓ / 32 + 1, 8 * ℓ) (envHd ρ₀).2.2.2.1 ∧ SatE (.opt BV256) (1, 256) (envHd ρ₀).2.2.2.2)
  let shTr : Shp ((fig8SmIface ℓ Pt).dom .tr) := ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256)))
  have hTrArg := pB (A := A) (qc := qc) (P := P₀) (B := 0)
    (e := .pair (.fst (.snd .v0)) (.pair (.pair (.fst (.snd (.snd .v0)))
      (.fst (.snd (.snd (.snd .v0))))) (.snd (.snd (.snd (.snd .v0))))))
    (Q := fun _ ve => SatE ((fig8SmIface ℓ Pt).dom .tr) shTr ve) hw64 rfl fun ρ₀ hp₀ _ => by
      simp only [Expr.eval, eval_v0]; exact ⟨trivial, ⟨hp₀.2.2.2.1, hp₀.2.2.2.2.1⟩, hp₀.2.2.2.2.2⟩
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl] at hTrArg
  let P₁ : Env (PlainT :: tupT :: Γ) → Prop :=
    fun ρ₁ => P₀ (envTl ρ₁) ∧ SatE PlainT (ℓ / 32 + 1, 8 * ℓ) (envHd ρ₁)
  let shCh : Shp ((fig8SmIface ℓ Pt).dom .ch) :=
    ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256))))
  have hChArg := pB (A := A) (qc := qc) (P := P₁) (B := 0)
    (e := .pair (.fst (.snd .v1)) (.pair (.pair (.fst (.snd (.snd .v1)))
      (.fst (.snd (.snd (.snd .v1))))) (.pair (.pair (.fst (.snd (.snd .v1))) .v0)
        (.snd (.snd (.snd (.snd .v1)))))))
    (Q := fun _ ve => SatE ((fig8SmIface ℓ Pt).dom .ch) shCh ve) hw64 rfl fun ρ₁ hp₁ _ => by
      simp only [Expr.eval, eval_v0, eval_v1]
      exact ⟨trivial, ⟨hp₁.1.2.2.2.1, hp₁.1.2.2.2.2.1⟩, ⟨hp₁.1.2.2.2.1, hp₁.2⟩, hp₁.1.2.2.2.2.2⟩
  rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl] at hChArg
  exact (SessOK.bind
    (liftSessReE_pair_sessOK hchal (liftSessReE_pair_sessOK hqB (liftSessReE_pair_sessOK hpub
      (liftSessReE_pair_sessOK hm0 hrc))))
    (liftSessReC_caseOpt_sessOK (Qa := fun _ m1 => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m1)
      (pB (P := P₀) (e := .fst .v0) (B := 0) hw64 rfl fun ρ₀ hp₀ _ m1 hm1 => by
        simp only [Expr.eval, eval_v0] at hm1; have hs := hp₀.2.1; rw [hm1] at hs; exact hs)
      ((liftSessReC_chalQuery_f8_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .tr shTr rfl hTrArg).conseq
        (B' := 8192 * ℓ + 2 ^ 33) (fun _ h => h) (fun _ y _ hy => sendAnsPost_poly hnc hCapSend.1 y hy)
        (by dsimp only [f8TightChalWeight, tyDomBits, shTr, lpubShp, fig8SmIface]
            clear * - hw192 hCapSend; omega))
      ((liftSessReC_chalQuery_f8_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .ch shCh rfl hChArg).conseq
        (B' := 8192 * ℓ + 2 ^ 33) (fun _ h => h) (fun _ y _ hy => sendAnsPost_poly hnc hCapSend.2 y hy)
        (by dsimp only [f8TightChalWeight, tyDomBits, shCh, lpubShp, fig8SmIface]
            clear * - hw192 hCapSend; omega)))) <~ (by rw [Nat.zero_add, Nat.zero_add])

private theorem simFig8HaltedSendHookC_sessOK {qep q k : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q) (hqep : Fits w qep)
    (idA idB : IdentityKey) (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hCapSend : capTag .tr ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ch ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hMkPub : MkPubF8SessOK C K Dh encPt encT decT lam idA idB w (by omega) A qc)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {stE : Expr aSessOps Γ (simHaltedT ℓ Pt)} {qBE : Expr aSessOps Γ .bool}
    {m0E : Expr aSessOps Γ PlainT} {chalE : Expr aSessOps Γ (.opt PlainT)}
    {rE : Expr aSessOps Γ (.opt BV512)}
    (hst : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) stE) (fun _ st => F8Reach ℓ q k st) 0)
    (hqB : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) qBE) (fun _ _ => True) 0)
    (hm0 : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) m0E) (fun _ _ => True) 0)
    (hchal : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) chalE) (fun _ _ => True) 0)
    (hr : SOKw A (WD16 (by omega) qc) P (lF8E (by omega) rE) (fun _ _ => True) 0) :
    SOKw A (WD16 (by omega) qc) P
      (lF8C (by omega) (simFig8HaltedSendHookC idA idB qep q stE qBE m0E chalE rE))
      (fun _ out =>
        (∀ w0, out.1 = some w0 → (sEnc (.bytes 32) w0).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72) ∧
        F8Reach ℓ q (k - 1) out.2)
      (8192 * ℓ + 2 ^ 41 + 2 ^ 40) := by
  let j := q - k
  have hj : j < q := by omega
  have hjEq : q - (k - 1) = j + 1 := by omega
  have hncjLt62 : natCap j < 2 ^ 62 := lt_trans (natCap_lt61 hq32 hj.le) (by norm_num)
  dsimp only [simFig8HaltedSendHookC]
  refine haltedSendCore_poly_sessOK (qep := qep) (q := q) (k := k)
    (stF := simFullT ℓ Pt) (outLhsT := .opt (B 32)) (postLhsT := B 32)
    (StFReach := fun m s => f8FullReach ℓ q m s) (StHReach := F8Reach ℓ q)
    (PostLhs := fun w0 => (sEnc (.bytes 32) w0).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72)
    (PostOut := fun out =>
      (∀ w0, out.1 = some w0 → (sEnc (.bytes 32) w0).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72) ∧
      F8Reach ℓ q (k - 1) out.2)
    hw64 hq32 hk0 hkq hqep A qc
    (fun sf h => ⟨sat_mono sEnc _ _ _ sf (f8ReachShp_mono (Nat.le_succ j)).1 h.1, h.2⟩)
    (fun st hR => ⟨⟨hR.1.1, hR.2⟩, hR.1.2⟩)
    (fun st hR => ⟨by rw [hjEq]; exact sat_mono sEnc _ _ _ st (f8ReachShp_mono (Nat.le_succ j)) hR.1, hR.2⟩)
    (fun sf tr hsf htr => ⟨by rw [hjEq]; exact ⟨hsf.1, htr⟩, hsf.2⟩)
    (fun {_} => .none) (fun {_} => rfl) (fun _ _ hR => ⟨(fun _ h => nomatch h), hR⟩)
    stE qBE m0E chalE rE hst hqB hm0 hchal hr
    _ (ssMir (scBase (.fst (.fst .v0)))) _ _ _ _ _ (.some (.fst .v0)) rfl rfl
    (fun ρ₀ hp₀ => by simp only [ssMir, scBase, Expr.eval, eval_v0]; exact hp₀.2.1.1.1.1)
    (fun p _ tr hL hsf htr =>
      ⟨fun _ hw' => by injection hw' with h'; subst h'; exact hL,
        ⟨by rw [hjEq]; exact ⟨hsf.1, htr⟩, hsf.2⟩⟩)
    (p0 hw64 (by
      dsimp only [orE, mNoBobEpoch0E, mEpoch, mWin, ssMir, ssStopped, scBase, eLet,
        exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | trivial) fun _ _ _ => trivial)
    (liftSessReC_draw512_f8_sessOK hw64 C K Dh encPt encT decT lam A qc)
    ((stepKemFailSendFig8C_sessOK (q := q) (j := j) hw64 hw192 hPt hℓ capTag A qc hSuite hq32 hj
      (pB hw64 (e := .snd (.fst .v2)) (B := 0) rfl fun ρ₂ hp₂ _ => by
        simp only [Expr.eval, eval_v2]; exact hp₂.1.1.2.1.2)
      (pB hw64 (e := .fst (.snd .v2)) (B := 0) rfl fun _ _ _ => trivial)
      (pB hw64 (e := .v0) (B := 0) rfl fun ρ₂ hp₂ _ => by simp only [eval_v0]; exact hp₂.2)) <~
      (by omega : _ ≤ 2 ^ 40 + 2 ^ 38))
    (liftSessReC_draw256_f8_sessOK hw64 C K Dh encPt encT decT lam A qc) ?_ ?_ ?_ ?_
  · exact (liftSessReE_ite_sessOK
      (pB hw64 (B := 0) rfl fun _ _ _ => trivial)
      ((u32OfNat_poly_sessOK hw64 hw192 A qc
        (pB hw64 (B := 0) rfl fun ρ₄ hp₄ _ => by
          rcases ρ₄ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩⟩
          change (if x.2.1 = true then x.1.1.1.1.2.2.2.1.2 else x.1.1.1.1.2.2.2.1.1) - 1 < 2 ^ 62
          cases x.2.1
          · exact lt_of_le_of_lt ((Nat.sub_le _ 1).trans hp₄.1.1.1.1.2.1.1.1.1.2.2.2.1.1) hncjLt62
          · exact lt_of_le_of_lt ((Nat.sub_le _ 1).trans hp₄.1.1.1.1.2.1.1.1.1.2.2.2.1.2) hncjLt62)) <~
        (by norm_num : _ ≤ 2 ^ 18))
      (pB hw64 (B := 2 ^ 18) rfl fun ρ₄ hp₄ _ => by
        rcases ρ₄ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩⟩
        change SatE U32 (1, 32) (if x.2.1 = true then x.1.1.1.2.2.1.2 else x.1.1.1.2.2.1.1)
        cases x.2.1
        · exact hp₄.1.1.1.1.2.1.1.1.2.2.1.1
        · exact hp₄.1.1.1.1.2.1.1.1.2.2.1.2)) <~ (Nat.zero_add _).le
  · exact (hMkPub _ _ _ _
      (pB hw64 rfl fun ρ₅ hp₅ _ => by
        have hdiv : (outerPrimCap ℓ - 1) / 9 ≤ 3000000 :=
          (Nat.div_le_div_right (c := 9) (Nat.sub_le_sub_right (outerPrimCap_le hℓ) 1)).trans
            (by norm_num)
        rcases ρ₅ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩⟩⟩
        exact ⟨(bytes_len_le_of_sat (m := 32) hp₅.1.1.1.1.1.2.1.1.1.2.1.1).trans hdiv,
          (bytes_len_le_of_sat (m := 32) hp₅.1.1.1.1.1.2.1.1.1.2.1.2).trans hdiv⟩)
      (pB hw64 rfl fun _ _ _ => trivial) (pB hw64 rfl fun _ _ _ => trivial)
      (pB hw64 rfl fun _ _ _ => trivial)) <~ (by omega)
  · exact simSendQueryC_f8_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite
      (by dsimp only [fig8CapNat, natCap]; omega : fig8CapNat ≤ natCap (j + 1)) hcapTag hCapSend
      (pB hw64 rfl fun _ _ _ => trivial)
      (pB hw64 rfl fun ρ₇ hp₇ _ => by rcases ρ₇ with _ | ⟨_, _⟩; exact hp₇.2.2)
      (pB hw64 rfl fun _ _ _ => ⟨le_rfl, (encode_plain_len ℓ _).le⟩)
      (pB hw64 rfl fun ρ₇ _ _ => by
        rcases ρ₇ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩⟩⟩⟩⟩
        change SatE PlainT.opt (ℓ / 32 + 1, 8 * ℓ) x.2.2.2.1
        cases x.2.2.2.1 with
        | none => exact trivial
        | some m1 => exact ⟨le_rfl, (encode_plain_len ℓ m1).le⟩)
      (pB hw64 rfl fun ρ₇ hp₇ _ => by
        rcases ρ₇ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact hp₇.1.1.1.2)
  · exact scPostSendAtomicE_f8_sessOK (q := q) (j := j) hw64 hw192 hPt hℓ capTag A qc hSuite
      hq32 hj idA idB
      (pB hw64 rfl fun ρ₉ hp₉ _ => by
        rcases ρ₉ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
        exact ⟨hp₉.1.1.1.1.1.1.1.1.1.2.1.1, hp₉.1.1.1.1.1.1.1.1.1.2.2⟩)
      (pB hw64 rfl fun ρ₉ hp₉ _ => by
        rcases ρ₉ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩
        exact hp₉.1.1.1.1.1.1.1.1.2)
      (pB hw64 rfl fun _ _ _ => trivial) (pB hw64 rfl fun _ _ _ => ⟨le_rfl, (encode_plain_len ℓ _).le⟩)
      (pB hw64 rfl fun _ _ _ => trivial)
      (pB hw64 rfl fun ρ₉ hp₉ _ => by rcases ρ₉ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact hp₉.1.1.2.1)
      (pB hw64 rfl fun ρ₉ hp₉ _ => by
        rcases ρ₉ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩; exact hp₉.1.1.1.1.2)
      (pB hw64 rfl fun ρ₉ hp₉ _ => by rcases ρ₉ with _ | ⟨_, _⟩; exact hp₉.2)

end PrivF8

/-! ## §2. Public Halted Send & Combined Send/Corrupt Dispatch Theorems -/

/-- **`SessOK` certificate for `simFig8HaltedStepSendC`** (`≤ 8192 * ℓ + 2 ^ 41 + 2 ^ 40`). -/
theorem simFig8HaltedStepSendC_sessOK {qep q k : ℕ} [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q) (hqep : Fits w qep)
    (idA idB : IdentityKey) (capTag : SMTag → ℕ)
    (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hCapSend : capTag .tr ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ch ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (A : AnsPred (reSampI f8BaseI (f8ReFn (by omega)))) (qc : QueryCode f8BaseI)
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (hMkPub : MkPubF8SessOK C K Dh encPt encT decT lam idA idB w (by omega) A qc)
    (inp : (SessG ℓ).Domain) {P : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
    (hP : ∀ ρ, P ρ → F8Reach ℓ q k (envHd ρ)) :
    SOKw A (WD16 (by omega) qc) P (lF8C (by omega) (simFig8HaltedStepSendC idA idB qep q))
      (fun _ v => F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (8192 * ℓ + 2 ^ 41 + 2 ^ 40) := by
  have hjEq : q - (k - 1) = (q - k) + 1 := by omega
  dsimp only [simFig8HaltedStepSendC]
  let sendArgsT : Ty sSig := .prod .bool (.prod PlainT (.prod (.opt PlainT) (.opt BV512)))
  let P₁ : Env (sendArgsT :: simHaltedT ℓ Pt :: smQT (ℓ := ℓ) (Pt := Pt) :: []) → Prop :=
    fun ρ₁ => P (envTl ρ₁) ∧ True
  have hSomeBr : SOKw A (WD16 (by omega) qc) P₁
      (lF8C (by omega) (.bind
        (simFig8HaltedSendHookC idA idB qep q .v1 (.fst .v0) (.fst (.snd .v0))
          (.fst (.snd (.snd .v0))) (.snd (.snd (.snd .v0))))
        (.ret (.pair (.pair (.fst .v0) (.pair .none .none)) (.snd .v0)))))
      (fun _ v => F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (8192 * ℓ + 2 ^ 41 + 2 ^ 40) := by
    rw [liftSessReC_bind]
    have hHook := simFig8HaltedSendHookC_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite
      hq32 hk0 hkq hqep idA idB hcapTag hCapSend hMkPub (P := P₁) (stE := .v1)
      (qBE := .fst .v0) (m0E := .fst (.snd .v0)) (chalE := .fst (.snd (.snd .v0)))
      (rE := .snd (.snd (.snd .v0)))
      (p0 hw64 trivial fun ρ₁ hp₁ _ => by simp only [eval_v1]; exact hP _ hp₁.1)
      (pT hw64 trivial) (pT hw64 trivial) (pT hw64 trivial) (pT hw64 trivial)
    exact (SessOK.bind hHook (p0 (B := 0) hw64 ⟨⟨trivial, trivial, trivial⟩, trivial⟩ fun ρ₂ hp₂ _ => by
      rcases ρ₂ with _ | ⟨⟨wOpt, _⟩, _⟩
      refine ⟨hp₂.2.2, smRTFitsTS_of_arms_lt1M hℓ inp (wOpt, (none, none)) ?_
        (by change 1 ≤ _; omega) (by change 1 ≤ _; decide)⟩
      cases hw : wOpt with
      | none => change 1 ≤ _; omega
      | some w0 =>
        have hw0 := hp₂.2.1 w0 hw; change (true :: BitCodec.encode w0).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17
        rw [List.length_cons]
        have hae : (BitCodec.encode w0).length = (sEnc (.bytes 32) w0).length := rfl
        omega)) <~ (Nat.add_zero _).le
  exact (liftSessReC_caseOpt_sessOK
    (pB (P := P) (e := unpackSendQE .v1) (Q := fun _ y => ∀ _ : sendArgsT.denote, y = some _ → True)
      (B := 0) hw64 rfl fun _ _ _ _ _ => trivial)
    (p0 (B := 8192 * ℓ + 2 ^ 41 + 2 ^ 40) hw64 ⟨⟨trivial, trivial, trivial⟩, trivial⟩ fun ρ hp _ => by
      simp only [Expr.eval, eval_v0]; have hR := hP _ hp
      exact ⟨⟨by rw [hjEq]; exact sat_mono sEnc _ _ _ _ (f8ReachShp_mono (Nat.le_succ _)) hR.1, hR.2⟩,
        smRTFitsTS_none Pt inp⟩)
    hSomeBr) <~ (Nat.zero_add _).le

/-- **Combined `Send` + `Corrupt` `SessOK` certificate on `simHaltedStepDispatchC`'s
`extractHaltedRecvOptE = none` branch** (`≤ outerSessXS ℓ n q`). -/
theorem simHaltedStepDispatchC_sendCorr_sessOK {n qep q k : ℕ} [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q) (hqep : Fits w qep)
    (idA idB : IdentityKey) (capTag : SMTag → ℕ)
    (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hCapSend : capTag .tr ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ch ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hCapCr : capTag .cr ≤ skCap q)
    (A : AnsPred (reSampI f8BaseI (f8ReFn (by omega)))) (qc : QueryCode f8BaseI)
    (hSuite : F8QuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (hMkPub : MkPubF8SessOK C K Dh encPt encT decT lam idA idB w (by omega) A qc)
    (inp : (SessG ℓ).Domain) {P : Env [simHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)] → Prop}
    (hP : ∀ ρ, P ρ → F8Reach ℓ q k (envHd ρ)) :
    SOKw A (WD16 (by omega) qc) P
      (lF8C (by omega) (.ite (isHaltedSendOrChallE (ℓ := ℓ) (Pt := Pt))
        (simFig8HaltedStepSendC idA idB qep q)
        (.bind (callSub2C (simFig8StepCorrC idA idB q) (.fst .v0) .v1)
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) (.snd .v1)))))))
      (fun _ v => F8Reach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (outerSessXS ℓ n q) :=
  (liftSessReC_ite_sessOK
    (pB (P := P) (e := isHaltedSendOrChallE (ℓ := ℓ) (Pt := Pt)) (Q := fun _ _ => True)
      (B := 0) hw64 rfl fun _ _ _ => trivial)
    ((simFig8HaltedStepSendC_sessOK hw64 hw192 hPt hℓ hq32 hk0 hkq hqep idA idB capTag hcapTag
      hCapSend A qc hSuite hMkPub inp hP) <~ (by dsimp only [outerSessXS]; omega))
    ((simHaltedStepDispatchC_corr_sessOK hw64 hw192 hPt hℓ capTag A qc hSuite hq32 hk0 hkq
      idA idB hcapTag hCapCr inp hP) <~
      (by dsimp only [outerSessXS, f8TightChalWeight, skCap] at hCapCr ⊢; omega))) <~
    (Nat.zero_add _).le

end AutoVars

export AutoSessOuterdfSimPolyBase (exprNoOpArithCons)
abbrev sessOK_liftSessReE_noOpArithCons := @AutoSessOuterdfSimPolyBase.sessOK_liftSessReE_noOpArithCons

end Computational.Proofs.WordRAM.Session.OuterDFSimF8SOKSendCorr
