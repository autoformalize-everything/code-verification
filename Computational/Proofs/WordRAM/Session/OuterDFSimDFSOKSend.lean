/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimSendCorr  -- proof-setup: allow-public-import dfStepHaltedC, dfSendStepHaltedC, DFQuerySuite, DFReach, smRTFitsTS, spqrSiteD1600, and shared polymorphic Corrupt/Send SOK theorems
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto
import Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap
import Computational.Proofs.WordRAM.Abstract.ShortAnsWitness
import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionWalker
import Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift
import Computational.Proofs.WordRAM.Session.OuterDFPhaseCap
import Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep
import Mathlib.Tactic.NormNum

/-!
# `SessOK` Certificates for Halted `Corrupt` & `Send` Arms of `simDeliverForge` (`OuterDFSimDFSOKSend`)

**Not trusted.** Proves `SessOK` at `spqrSiteD1600` under `DFQuerySuite` for the halted **Corrupt**
(`dfStepHaltedC_corr_sessOK`) and **Send** (`WireSnapMkPubDFSessOK`, `dfStepHaltedC_send_sessOK`)
arms of `dfStepHaltedC`, delegating shared step engines to `OuterDFRegimeSimStep` and
`AutoSessOuterdfSimSendCorr`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoGames.SM (boolEq otherE pGet pSet posEpoch posIdx posSender posTy sendsInE)
open CryptoVerification.E2E (Bytes paramsV1)
open CryptoVerification.E2E.RAM (Fig8DFG SessG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (B BV256 BV512 Comp Env Expr GhostStT PK PlainT PtT SMTagDF Ty U32
  atomicSessionOps atomicSig fig8CtT fig8SmIfaceDF fig8StT lpubT recvResultDec recvResultT smQT smRT)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend

open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedSendCorrSub (trE_cand)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase (dfDrawRcOptC
  dfDrawRqC dfHaltedT dfRecvArgTH dfSendArgTH dfSendHaltedInpT dfSendStepHaltedC dfStepHaltedC)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle (dfFullT)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (simDeliverForgeSendCorrSpec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorrCost (dfCorrStepC
  dfIdxPredU32E dfIsSomeE dfNatNeE dfOrE dfPostCorrStateE dfPostSendArgT dfPostSendStateE
  dfSendCorrStateT dfSmRCorrSomeE dfSmRNoneE dfSmRSendSomeE)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Crypto (serializedPartyAddresses_len_le_36)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost (ghostChainT keptT
  simBaseT simFullT simMirT snapT)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8State (compTblEmptyE compTblGetE
  compTblInsertE compTblOfListE eLet mChall mComp mCorrAllowedFastE mEpoch mInWinE mIdx
  mNoBobEpoch0E mNoSpkCorrE mSafeChE mTrans mWin scBase scKept scSnaps srecPos ssAmb ssChains
  ssHonest ssMir ssMk ssPn ssPq ssStopped ssUnackA)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap (mkPubAtomicC optBytesLitE)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Abstract.ShortAnsWitness (encode_plain_len)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp sat_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyAux (u32OfNat_poly_sessOK)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimPolyBase (bytes_len_le_of_sat
  dfQuerySuite_toPolyPrim exprNoOpArithCons exprNoOpArithConsB exprWork_of_exprNoOp
  liftSessReC_caseOpt_sessOK liftSessReC_ite_sessOK noGrowE noGrow_sessOK sat_ex_mono
  sessOK_poly_pure sessOK_poly_pureB)
open Computational.Proofs.WordRAM.Session.AutoSessOuterdfSimSendCorr (keptSendAtomicE_poly_sessOK
  simMirMidShp stepKemFailSendPolyC_poly_sessOK)
open Computational.Proofs.WordRAM.Session.Fig8ChallCodecs (fig8CapNat)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.OuterDFDeliverForgeLift (dfTightChalWeight)
open Computational.Proofs.WordRAM.Session.OuterDFPhaseCap (smRTFitsTS)
open Computational.Proofs.WordRAM.Session.OuterDFRegimeSimStep (corrChainsReveal_poly_sessOK
  corrStepCore_poly_sessOK eval_v0 eval_v1 eval_v2 fits64 get_succ_eq_envTl get_zero_eq_envHd
  haltedSendCore_poly_sessOK listCap_step_le listCap_succ_lt64 natCap_lt61 outerPrimCap_le
  postCorrCore_poly_sessOK postSendCore_poly_sessOK scPostCorrFull_poly_sessOK
  scPostSendFull_poly_sessOK sendAnsPost_poly u32Lit_poly_sessOK u32Sub_poly_sessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (RawSnapsWF fig8CrAnsShp
  honestBytesShp honestFig8CtShp listCap natCap outerPrimCap outerSessTS simBaseShp simFullShp
  skCap smRTFitsTS_none spqrSiteD1600 tyDomBits)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKInit (DFQuerySuite DFReach
  dfReachShp dfReachShp_mono kemTrackReachShp liftSessReC_chalQuery_sessOK
  liftSessReC_draw256_sessOK liftSessReC_draw512_sessOK liftSessReE_ite_sessOK
  liftSessReE_letE_sessOK liftSessReE_pair_sessOK optBytesLitE_sessOK smRTFitsTS_of_arms_lt1M)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift (liftSessReC liftSessReC_bind
  liftSessReE liftSessReE_of_qFree)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (GhostSnapWF)

local notation:25 h:25 " <~ " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)

abbrev bytes_len_le_of_sat := @AutoSessOuterdfSimPolyBase.bytes_len_le_of_sat
abbrev liftSessReC_caseOpt_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReC_caseOpt_sessOK
abbrev liftSessReC_ite_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReC_ite_sessOK
abbrev liftSessReE_not_sessOK := @AutoSessOuterdfSimPolyBase.liftSessReE_not_sessOK

/-- Interface contract for `OuterDFSimCryptoSOK.wireSnapMkPubAtomicC_sessOK` on
`fig8SmIfaceDF ℓ Pt`. -/
@[expose] def WireSnapMkPubDFSessOK {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (w : ℕ) (hw0 : 0 < w)
    (A : AnsPred (reSampI
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
      (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w hw0)))
    (qc : QueryCode
      (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))) : Prop :=
  ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
      (.prod (B 32) (.prod BV512 (.prod U32 (.opt (B 32))))))
    {Be : ℕ}, SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0 inpE)
      (fun _ p => p.1.length ≤ 3000000 ∧ ∀ addr, p.2.2.2 = some addr → addr.length ≤ 64) Be →
    SessOK w (aEnc ℓ Pt) A (spqrSiteD1600 (w := w) hw0 qc) P
      (liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) hw0
        (mkPubAtomicC (fig8SmIfaceDF ℓ Pt) inpE))
      (fun _ y => ∀ out, y = some out →
        Sat (aEnc ℓ Pt) (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) out.1 ∧
        Sat (aEnc ℓ Pt) lpubT ((1, 32), ((4, 865), ((1, 256), (3, 577)))) out.2)
      (Be + 2 ^ 40)

private abbrev dfStShp (ℓ q j : ℕ) {Pt : Type} [BitCodec Pt] :
    Shp (dfSendCorrStateT ℓ Pt) :=
  (simFullShp ℓ q j, (listCap q j, honestFig8CtShp ℓ (natCap j)))

private abbrev dfStReach (ℓ q j : ℕ) {Pt : Type} [BitCodec Pt]
    (s : (dfSendCorrStateT ℓ Pt).denote) : Prop :=
  Sat (aEnc ℓ Pt) (dfSendCorrStateT ℓ Pt) (dfStShp ℓ q j) s ∧ RawSnapsWF s.1.2.2.2

section AutoVars

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "dfBaseI" =>
  sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "dfReFn" =>
  sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
local notation "lDFE" => liftSessReE C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "lDFC" => liftSessReC C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)
local notation "SOKw" => SessOK w (aEnc ℓ Pt)
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "SatE" => Sat (aEnc ℓ Pt)
local notation "sSig" => atomicSig ℓ Pt
local notation "sEnc" => aEnc ℓ Pt

private theorem p0 (hw64 : 64 ≤ w)
    {A : AnsPred (reSampI dfBaseI (dfReFn (by omega)))} {qc : QueryCode dfBaseI}
    {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop}
    {e : Expr aSessOps Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hno : exprNoOpArithCons 10 e)
    (hQ : ∀ ρ, P ρ → Compile.Interface.EnvFitsW w sEnc ρ → Q ρ (e.eval ρ)) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) e) Q B :=
  sessOK_poly_pure hw64 (fits64 hw64 (by norm_num)) hno hQ

private theorem pB (hw64 : 64 ≤ w)
    {A : AnsPred (reSampI dfBaseI (dfReFn (by omega)))} {qc : QueryCode dfBaseI}
    {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop}
    {e : Expr aSessOps Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hno : exprNoOpArithConsB 10 e = true := by rfl)
    (hQ : ∀ ρ, P ρ → Compile.Interface.EnvFitsW w sEnc ρ → Q ρ (e.eval ρ)) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) e) Q B :=
  sessOK_poly_pureB hw64 (fits64 hw64 (by norm_num)) hno hQ

private theorem dfIdxPredU32E_df_sessOK (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (A : AnsPred (reSampI dfBaseI (dfReFn (by omega)))) (qc : QueryCode dfBaseI)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop} {idxE : Expr aSessOps Γ .nat} {Bi : ℕ}
    (hi : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) idxE) (fun _ n => n < 2 ^ 62) Bi) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (dfIdxPredU32E idxE))
      (fun _ y => SatE U32 (1, 32) y) (Bi + 2 ^ 18) := by
  dsimp only [dfIdxPredU32E, eLet]
  let P₁ : Env (.nat :: Γ) → Prop := fun ρ₁ => P (envTl ρ₁) ∧ envHd ρ₁ < 2 ^ 62
  have hSub := (u32Sub_poly_sessOK hw64 hw192 A qc ((liftSessReE_pair_sessOK
    (u32OfNat_poly_sessOK hw64 hw192 A qc (pB hw64 (P := P₁) (e := .v0) (B := 0) rfl (by sess_sat_proj)))
    (u32Lit_poly_sessOK hw64 hw192 A qc 1#32)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) le_rfl)) <~
    (by norm_num : _ ≤ 2 ^ 18)
  exact (liftSessReE_letE_sessOK hi (liftSessReE_ite_sessOK (Bbody := 2 ^ 18)
    (pB hw64 (P := P₁) (B := 0) rfl fun _ _ _ => trivial)
    ((u32Lit_poly_sessOK hw64 hw192 A qc 0#32 (P := P₁)) <~ (by norm_num : _ ≤ 2 ^ 18)) hSub)) <~ (by omega)

/-! ## §1. Halted Corrupt & Send Engines (Instantiations of `OuterDFRegimeSimStep`) -/

section PrivHelpers

variable [Inhabited Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
  (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
  (idA idB : IdentityKey) (capTag : SMTagDF → ℕ)
  (A : AnsPred (reSampI
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt))
    (sessReSampFn ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt) w
      (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 63) hw64))))
  (qc : QueryCode
    (sessBaseIface ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam (fig8SmIfaceDF ℓ Pt)))
  (hSuite : DFQuerySuite C K Dh encPt encT decT lam w
    (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 63) hw64) capTag A qc)

include hw64 hw192 hPt hℓ idA idB capTag A qc hSuite

private theorem dfPostCorrStateE_sessOK {q j : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) (hCapCr : capTag .cr ≤ skCap q)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {stE : Expr aSessOps Γ (dfSendCorrStateT ℓ Pt)} {qE : Expr aSessOps Γ .bool}
    {fig8stE : Expr aSessOps Γ (fig8StT (ℓ := ℓ) (Pt := Pt))}
    (hst : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) stE) (fun _ s => dfStReach ℓ q j s) 0)
    (hq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qE) (fun _ _ => True) 0)
    (hf8 : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) fig8stE)
      (fun _ st => SatE (fig8StT (ℓ := ℓ) (Pt := Pt)) (fig8CrAnsShp (capTag .cr) fig8CapNat) st) 0) :
    SOKw A (WD16 (by omega) qc) P (lDFE (by omega) (dfPostCorrStateE idA idB q stE qE fig8stE))
      (fun _ res =>
        (BitCodec.encode res.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17 ∧
        (BitCodec.encode (res.1.2.1.map recvResultDec)).length ≤ 8 * ℓ + 1024 ∧
        (BitCodec.encode res.1.2.2).length ≤ 2 ^ 25 + 8 ∧ dfStReach ℓ q (j + 1) res.2)
      (2 ^ 36) := by
  dsimp only [dfPostCorrStateE, dfSmRCorrSomeE]
  refine postCorrCore_poly_sessOK (q := q) (j := j) (capCr := capTag .cr)
    (StPre := dfStReach ℓ q j) (StPost := dfStReach ℓ q (j + 1))
    hw64 hw192 hPt hℓ hq32 hj idA idB A qc (dfQuerySuite_toPolyPrim hPt hSuite)
    stE qE fig8stE (scBase (.fst (.fst .v1))) _ _ rfl hst hq hf8
    (corrChainsReveal_poly_sessOK (j := j) (capCr := capTag .cr) hw64 hw192 hPt hℓ A qc
      (dfQuerySuite_toPolyPrim hPt hSuite)
      (.and (.fst (.snd .v0)) (.lt (.snd (mEpoch (ssMir (scBase (.fst (.fst .v0)))))) (.nat 1)))
      (ssChains (scBase (.fst (.fst .v0)))) (.snd (.snd .v0))
      (ssChains (scBase (.fst (.fst .v1)))) (ssChains (scBase (.fst (.fst .v1))))
      (pB hw64 (B := 0) rfl fun _ _ _ => trivial) rfl rfl rfl rfl
      (fun ρ hp => by simp only [ssChains, scBase, Expr.eval, eval_v0]; exact hp.2.1.1.1.1.2.2.2.2.2.1)
      (fun ρ hp => by simp only [Expr.eval, eval_v0]; exact hp.2.2.2) (fun _ _ => rfl) (fun _ _ => rfl))
    (fun ρ₂ hp₂ => by simp only [scBase, Expr.eval, eval_v1]; exact hp₂.2.1.1.1.1) ?_
  exact (liftSessReE_pair_sessOK
    (scPostCorrFull_poly_sessOK (q := q) (j := j) (capCr := capTag .cr) true
      hw64 hq32 hj hCapCr A qc (.fst (.fst .v2)) (.fst (.snd .v2)) (.snd (.snd .v2)) .v1 .v0
      rfl rfl rfl rfl rfl fun ρ₃ hp₃ => by
        simp only [Expr.eval, eval_v0, eval_v1, eval_v2]
        exact ⟨hp₃.1.1.2.1.1.1, hp₃.1.1.2.1.2, hp₃.1.1.2.2.2, hp₃.1.2, hp₃.2.1, hp₃.2.2⟩)
    (noGrow_sessOK (.snd (.fst .v2)) rfl fun ρ₃ hp₃ _ => by
      simp only [Expr.eval, eval_v2]; exact sat_ex_mono (Nat.le_succ j) hp₃.1.1.2.1.1.2)).conseq
    (fun _ h => h) (fun _ _ _ ⟨⟨hs, hwf⟩, hex⟩ => ⟨⟨hs, hex⟩, hwf⟩) (Nat.add_zero 0).le

private theorem dfCorrStepC_sessOK {q k : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hCapCr : capTag .cr ≤ skCap q)
    (inp : (SessG ℓ).Domain) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    (stE : Expr aSessOps Γ (dfSendCorrStateT ℓ Pt)) (qE : Expr aSessOps Γ .bool)
    (hst : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) stE) (fun _ s => dfStReach ℓ q (q - k) s) 0)
    (hq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qE) (fun _ _ => True) 0) :
    SOKw A (WD16 (by omega) qc) P (lDFC (by omega) (dfCorrStepC idA idB q stE qE))
      (fun _ res => smRTFitsTS ℓ Pt (outerSessTS ℓ) inp res.1 ∧ dfStReach ℓ q (q - (k - 1)) res.2)
      (2 ^ 37 + dfTightChalWeight w capTag .cr) := by
  have hjEq : q - (k - 1) = (q - k) + 1 := by omega
  have hq10 : Fits w (q + 10) := by sess_work_arith
  dsimp only [dfCorrStepC, dfSmRNoneE]
  refine (corrStepCore_poly_sessOK (capCr := capTag .cr) (Bqry := 2 ^ 36 + dfTightChalWeight w capTag .cr)
    (StPre := dfStReach ℓ q (q - k)) (StPost := dfStReach ℓ q (q - (k - 1))) hw64 hℓ A qc inp
    (fun s hs => ⟨by rw [hjEq]; exact sat_mono sEnc _ _ _ s (dfReachShp_mono (Nat.le_succ _)).1 hs.1, hs.2⟩)
    stE qE _ _ _ hst hq
    (sessOK_poly_pure hw64 hq10 (by
      dsimp only [dfOrE, mCorrAllowedFastE, compTblOfListE, compTblEmptyE, compTblInsertE,
        compTblGetE, mInWinE, mNoSpkCorrE, sendsInE, pGet, pSet, boolEq, otherE, posSender,
        posEpoch, posIdx, srecPos, mChall, mTrans, mComp, mEpoch, mWin, ssMir, ssStopped,
        scBase, eLet, exprNoOpArithCons]; repeat' first | refine ⟨?_, ?_⟩ | trivial | omega)
      fun _ _ _ => trivial)
    ((liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .cr () rfl
      (SessOK.ret A (WD16 (by omega) qc) (e := .snd .v0)
        (fun ρ _ _ => AutoSessOuterdfSimPolyBase.exprFitsW_of_noGrowE w sEnc (.snd .v0) rfl ρ)
        (fun _ _ _ => trivial) (fun _ _ _ => le_rfl))).conseq
      (fun _ h => h) (fun _ y _ hy st hst' => by rw [hst'] at hy; exact hy)
      (by dsimp only [tyDomBits, dfTightChalWeight]; omega))
    ((dfPostCorrStateE_sessOK (q := q) (j := q - k) hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hq32 (by omega) hCapCr
      (pB hw64 (e := .fst .v2) rfl fun ρ₃ hp₃ _ => by simp only [Expr.eval, eval_v2]; exact hp₃.1.1.2.1)
      (pB hw64 (e := .snd .v2) rfl fun _ _ _ => trivial)
      (pB hw64 (e := .v0) rfl fun ρ₃ hp₃ _ => by simp only [eval_v0]; exact hp₃.2)).conseq
      (fun _ h => h) (fun _ _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, by rwa [hjEq]⟩) le_rfl)) <~ (by omega)

private theorem dfPostSendStateE_df_sessOK {q j : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hj : j < q) (inp : (SessG ℓ).Domain)
    {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {stE : Expr aSessOps Γ (dfSendCorrStateT ℓ Pt)} {s1E : Expr aSessOps Γ (simMirT ℓ Pt)}
    {qE : Expr aSessOps Γ .bool} {m0E : Expr aSessOps Γ PlainT}
    {isChallE : Expr aSessOps Γ .bool} {pq'E : Expr aSessOps Γ (B 32)}
    {pnE : Expr aSessOps Γ U32} {cE : Expr aSessOps Γ (fig8CtT (ℓ := ℓ) (Pt := Pt))}
    (hst : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) stE) (fun _ st => dfStReach ℓ q j st) 0)
    (hs1 : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) s1E)
      (fun _ s1 => SatE (simMirT ℓ Pt) (simMirMidShp ℓ q j) s1) 0)
    (hq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qE) (fun _ _ => True) 0)
    (hm0 : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) m0E)
      (fun _ m0 => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m0) 0)
    (hisCh : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) isChallE) (fun _ _ => True) 0)
    (hpq' : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pq'E)
      (fun _ pq' => SatE (B 32) (outerPrimCap ℓ / 9 + 1, outerPrimCap ℓ) pq') 0)
    (hpn : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) pnE) (fun _ pn => SatE U32 (1, 32) pn) 0)
    (hc : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) cE)
      (fun _ c => SatE (fig8CtT (ℓ := ℓ) (Pt := Pt)) (honestFig8CtShp ℓ (natCap (j + 1))) c ∧
        (sEnc (.bytes 32) c.2.2.1.1).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16) 0) :
    SOKw A (WD16 (by omega) qc) P
      (lDFE (by omega) (dfPostSendStateE idA idB stE s1E qE m0E isChallE pq'E pnE cE))
      (fun _ out => smRTFitsTS ℓ Pt (outerSessTS ℓ) inp out.1 ∧ dfStReach ℓ q (j + 1) out.2)
      (2 ^ 39 + 2 ^ 34) := by
  have hlcStep : listCap q j + 1 ≤ listCap q (j + 1) := by have := @listCap_step_le q j; omega
  have hlcLt64 : listCap q (j + 1) < 2 ^ 64 := listCap_succ_lt64 hq32 hj
  dsimp only [dfPostSendStateE]
  refine (postSendCore_poly_sessOK (q := q) (j := j) (Bbody := 2 ^ 39 + 2 ^ 30)
    (outT := .prod (smRT (ℓ := ℓ) (Pt := Pt) GhostStT) (dfSendCorrStateT ℓ Pt))
    (StPre := dfStReach ℓ q j)
    (Qout := fun out => smRTFitsTS ℓ Pt (outerSessTS ℓ) inp out.1 ∧ dfStReach ℓ q (j + 1) out.2)
    hw64 hw192 hℓ A qc stE s1E qE m0E isChallE pq'E pnE cE _ hst hs1 hq hm0 hisCh hpq' hpn hc ?_) <~
    (by omega)
  refine (liftSessReE_pair_sessOK (Ba := 0) ?_
    (liftSessReE_pair_sessOK (Ba := 2 ^ 39 + 2 ^ 30) (Bb := 0)
      (Qa := fun _ s' => SatE (simFullT ℓ Pt) (simFullShp ℓ q (j + 1)) s' ∧ RawSnapsWF s'.2.2.2)
      ?_ ?_)).conseq
    (fun _ h => h) (fun _ _ _ h => ⟨h.1, ⟨h.2.1.1, h.2.2⟩, h.2.1.2⟩) (by norm_num)
  · exact pB hw64 (e := dfSmRSendSomeE .v0) (B := 0)
      (by dsimp only [dfSmRSendSomeE, Expr.v0, noGrowE]; rfl) fun ρ₁ hp₁ _ => by
        simp only [dfSmRSendSomeE, Expr.eval, eval_v0]
        refine smRTFitsTS_of_arms_lt1M hℓ inp (some (envHd ρ₁), (none, none)) ?_
          (by change 1 ≤ _; omega) (by change 1 ≤ _; decide)
        change (true :: BitCodec.encode (envHd ρ₁)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 17
        have hw : (BitCodec.encode (envHd ρ₁)).length ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 + 72 := hp₁.2.2
        simp only [List.length_cons]; omega
  · exact scPostSendFull_poly_sessOK (q := q) (j := j) hw64 hq32 hj A qc
      (.fst (.fst .v1)) (.fst (.snd .v1)) (.fst (.snd (.snd .v1))) (.fst (.snd (.snd (.snd .v1))))
      (.fst (.snd (.snd (.snd (.snd .v1))))) (.fst (.snd (.snd (.snd (.snd (.snd .v1))))))
      (.fst (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))))
      (.snd (.snd (.snd (.snd (.snd (.snd (.snd .v1))))))) .v0 _
      (.fst (.fst .v2)) (.fst (.fst (.var (.succ (.succ (.succ .zero))))))
      (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var (.succ (.succ (.succ .zero)))))))))))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ (fun _ _ => rfl) (fun _ _ _ => ⟨rfl, rfl⟩)
      (fun ρ₁ hp₁ => by
        simp only [Expr.eval, eval_v0, eval_v1]
        exact ⟨hp₁.1.2.1.1.1, hp₁.1.2.1.2, hp₁.1.2.2.1, hp₁.1.2.2.2.2.1, hp₁.1.2.2.2.2.2.2.1,
          hp₁.1.2.2.2.2.2.2.2.1, hp₁.1.2.2.2.2.2.2.2.2.1, hp₁.2.1⟩)
      ((keptSendAtomicE_poly_sessOK hw64 hw192 hPt hℓ hq32 hj idA idB A qc (dfQuerySuite_toPolyPrim hPt hSuite)
        (pB hw64 (e := pGet (scKept (.fst (.fst .v1))) (.fst (.snd (.snd .v1)))) (B := 0) rfl
          fun ρ₁ hp₁ _ => by
            rcases ρ₁ with _ | ⟨_, _ | ⟨x, _⟩⟩
            change SatE _ _ (if x.2.2.1 = true then x.1.1.2.1.2 else x.1.1.2.1.1)
            cases x.2.2.1 <;> [exact hp₁.1.2.1.1.1.2.1.1; exact hp₁.1.2.1.1.1.2.1.2])) <~
        (Nat.zero_add _).le)
  · rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ rfl]
    refine SessOK.ret A _ (fun ρ₁ hp₁ _ =>
        ⟨trivial, trivial, by
          simp only [Expr.eval, eval_v1]
          have : (envHd (envTl ρ₁)).1.2.length ≤ listCap q j := hp₁.1.2.1.1.2.1
          sess_work_arith⟩)
      (fun ρ₁ hp₁ _ => by
        simp only [Expr.eval, eval_v1]
        have hexUp := sat_ex_mono (Nat.le_succ j) hp₁.1.2.1.1.2
        exact ⟨(Nat.add_le_add_right hp₁.1.2.1.1.2.1 1).trans hlcStep, fun e he =>
          (List.mem_cons.mp he).elim (fun h => h ▸ hp₁.1.2.2.2.2.2.2.2.2.1) (hexUp.2 e)⟩)
      (fun ρ₁ _ _ => le_of_eq (exprWork_of_exprNoOp _ _ rfl ρ₁))

private theorem dfSendStepHaltedC_sessOK {qep q k : ℕ}
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q) (hqep : Fits w qep)
    (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hCapSend : capTag .tr ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ch ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hMkPub : WireSnapMkPubDFSessOK C K Dh encPt encT decT lam w (by omega) A qc)
    (inp : (SessG ℓ).Domain) {Γ : List (Ty sSig)} {P : Env Γ → Prop}
    {stHaltedE : Expr aSessOps Γ (dfHaltedT ℓ Pt)} {qE : Expr aSessOps Γ .bool}
    {m0E : Expr aSessOps Γ PlainT} {chalE : Expr aSessOps Γ (.opt PlainT)}
    {rE : Expr aSessOps Γ (.opt BV512)}
    (hst : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) stHaltedE) (fun _ st => DFReach ℓ q k st) 0)
    (hq : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) qE) (fun _ _ => True) 0)
    (hm0 : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) m0E) (fun _ _ => True) 0)
    (hchal : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) chalE) (fun _ _ => True) 0)
    (hr : SOKw A (WD16 (by omega) qc) P (lDFE (by omega) rE) (fun _ _ => True) 0) :
    SOKw A (WD16 (by omega) qc) P
      (lDFC (by omega) (dfSendStepHaltedC idA idB qep q stHaltedE qE m0E chalE rE))
      (fun _ v => DFReach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (8192 * ℓ + 2 ^ 41 + 2 ^ 40) := by
  let j := q - k
  have hj : j < q := by omega
  have hjEq : q - (k - 1) = j + 1 := by omega
  have hncjLt61 : natCap j < 2 ^ 61 := natCap_lt61 hq32 hj.le
  have hDomLe : outerPrimCap ℓ ≤ 18 * 10 ^ 6 + 2 ^ 23 := outerPrimCap_le hℓ
  have hncGeCap : fig8CapNat ≤ natCap (j + 1) := by dsimp only [fig8CapNat, natCap]; omega
  dsimp only [dfSendStepHaltedC, dfDrawRqC, dfDrawRcOptC, dfIsSomeE]
  refine haltedSendCore_poly_sessOK (qep := qep) (q := q) (k := k)
    (stF := dfSendCorrStateT ℓ Pt)
    (outLhsT := smRT (ℓ := ℓ) (Pt := Pt) GhostStT)
    (postLhsT := smRT (ℓ := ℓ) (Pt := Pt) GhostStT)
    (StFReach := fun m s => dfStReach ℓ q m s) (StHReach := DFReach ℓ q)
    (PostLhs := smRTFitsTS ℓ Pt (outerSessTS ℓ) inp)
    (PostOut := fun v => DFReach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
    hw64 hq32 hk0 hkq hqep A qc
    (fun sf h => ⟨sat_mono sEnc _ _ _ sf (dfReachShp_mono (Nat.le_succ j)).1 h.1, h.2⟩)
    (fun st hR => ⟨⟨hR.1.1, hR.2⟩, hR.1.2⟩)
    (fun st hR => ⟨by rw [hjEq]; exact sat_mono sEnc _ _ _ st (dfReachShp_mono (Nat.le_succ j)) hR.1, hR.2⟩)
    (fun sf tr hsf htr => ⟨by rw [hjEq]; exact ⟨hsf.1, htr⟩, hsf.2⟩)
    (fun {_} => dfSmRNoneE) (fun {_} => rfl) (fun _ _ hR => ⟨hR, smRTFitsTS_none Pt inp⟩)
    stHaltedE qE m0E chalE rE hst hq hm0 hchal hr
    _ (ssMir (scBase (.fst (.fst (.fst .v0))))) _ _ _ _ _ (.fst .v0) rfl rfl
    (fun ρ₀ hp₀ => by simp only [ssMir, scBase, Expr.eval, eval_v0]; exact hp₀.2.1.1.1.1.1)
    (fun p _ tr hL hsf htr => ⟨⟨by rw [hjEq]; exact ⟨hsf.1, htr⟩, hsf.2⟩, hL⟩)
    (p0 hw64 (by
      dsimp only [dfOrE, mNoBobEpoch0E, mEpoch, mWin, ssMir, ssStopped, scBase, eLet, exprNoOpArithCons]
      repeat' first | refine ⟨?_, ?_⟩ | trivial) fun _ _ _ => trivial)
    (liftSessReC_draw512_sessOK hw64 C K Dh encPt encT decT lam A qc)
    ((stepKemFailSendPolyC_poly_sessOK (j := j) hw64 hw192 hPt hℓ hq32 hj.le
      A qc (dfQuerySuite_toPolyPrim hPt hSuite) (Btr := 0) (Bq := 0) (Br := 0)
      (.snd (.fst .v2)) (.fst (.snd .v2)) .v0
      (pB hw64 (e := .snd (.fst .v2)) rfl fun ρ₂ hp₂ _ => by
        simp only [Expr.eval, eval_v2]; exact hp₂.1.1.2.1.2)
      (pB hw64 (e := .fst (.snd .v2)) rfl fun _ _ _ => trivial)
      (pB hw64 (e := .v0) rfl fun ρ₂ hp₂ _ => by simp only [eval_v0]; exact hp₂.2)) <~
      (by norm_num : _ ≤ 2 ^ 40 + 2 ^ 38))
    (liftSessReC_draw256_sessOK hw64 C K Dh encPt encT decT lam A qc) ?_ ?_ ?_ ?_
  · exact (liftSessReE_ite_sessOK
      (p0 hw64 (B := 0) (by
        dsimp only [dfNatNeE, dfOrE, pGet, mEpoch, ssMir, scBase, eLet, exprNoOpArithCons]
        repeat' first | refine ⟨?_, ?_⟩ | trivial) fun _ _ _ => trivial)
      (dfIdxPredU32E_df_sessOK hw64 hw192 A qc (pB hw64 (B := 0) rfl fun ρ₄ hp₄ _ => by
        rcases ρ₄ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩⟩
        change (if x.2.1 = true then x.1.1.1.1.1.2.2.2.1.2 else x.1.1.1.1.1.2.2.2.1.1) < 2 ^ 62
        cases x.2.1
        · exact lt_of_le_of_lt hp₄.1.1.1.1.2.1.1.1.1.1.2.2.2.1.1 (lt_trans hncjLt61 (by norm_num))
        · exact lt_of_le_of_lt hp₄.1.1.1.1.2.1.1.1.1.1.2.2.2.1.2 (lt_trans hncjLt61 (by norm_num))))
      (pB hw64 (B := 2 ^ 18) rfl fun ρ₄ hp₄ _ => by
        rcases ρ₄ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩⟩
        change SatE U32 (1, 32) (if x.2.1 = true then x.1.1.1.1.2.2.1.2 else x.1.1.1.1.2.2.1.1)
        cases x.2.1
        · exact hp₄.1.1.1.1.2.1.1.1.1.2.2.1.1
        · exact hp₄.1.1.1.1.2.1.1.1.1.2.2.1.2)) <~ (by omega)
  · have hOptLit : ∀ {Δ : List (Ty sSig)} {P' : Env Δ → Prop},
        SOKw A (WD16 (by omega) qc) P' (lDFE (by omega) (optBytesLitE (paramsV1 C K idA idB).addrAB))
          (fun _ y => ∀ addr, y = some addr → addr.length ≤ 64) (2 ^ 20) := fun {Δ P'} => by
      have hqfLit : qFree (sessTblL ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam)
          (optBytesLitE (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (Γ := Δ) (paramsV1 C K idA idB).addrAB) = true := by
        cases (paramsV1 C K idA idB).addrAB <;> rfl
      rw [liftSessReE_of_qFree _ _ _ _ _ _ _ _ _ _ hqfLit]
      have hBaseLit := optBytesLitE_sessOK hw64 hw192 hPt A qc (Γ := Δ)
        (paramsV1 C K idA idB).addrAB (fun v hv => (serializedPartyAddresses_len_le_36 .A .B v hv).trans (by decide))
      exact SessOK.ret A _ (fun ρ₅ _ hρ₅ => hBaseLit.fits ρ₅ trivial hρ₅)
        (fun _ _ _ addr haddr => by
          rw [Computational.Proofs.Game.PromotedCostedReds.SimFig8WireSnap.optBytesLitE_eval] at haddr
          exact (serializedPartyAddresses_len_le_36 .A .B addr haddr).trans (by decide))
        (fun ρ₅ _ hρ₅ => hBaseLit.dyn ρ₅ trivial hρ₅)
    refine hMkPub _ ((liftSessReE_pair_sessOK
      (pB hw64 (Q := fun _ (b : (B 32).denote) => b.length ≤ 3000000) (B := 0) rfl fun ρ₅ hp₅ _ => by
        have hdiv : (outerPrimCap ℓ - 1) / 9 ≤ 3000000 :=
          (Nat.div_le_div_right (c := 9) (Nat.sub_le_sub_right hDomLe 1)).trans (by norm_num)
        rcases ρ₅ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨x, _⟩⟩⟩⟩⟩⟩
        change (if x.2.1 = true then x.1.1.1.1.2.1.2 else x.1.1.1.1.2.1.1).length ≤ 3000000
        cases x.2.1
        · exact (bytes_len_le_of_sat (m := 32) hp₅.1.1.1.1.1.2.1.1.1.1.2.1.1).trans hdiv
        · exact (bytes_len_le_of_sat (m := 32) hp₅.1.1.1.1.1.2.1.1.1.1.2.1.2).trans hdiv)
      (liftSessReE_pair_sessOK (pB hw64 (Q := fun _ _ => True) (B := 0) rfl fun _ _ _ => trivial)
        (liftSessReE_pair_sessOK (pB hw64 (Q := fun _ _ => True) (B := 0) rfl fun _ _ _ => trivial)
          (liftSessReE_ite_sessOK (Bbody := 2 ^ 20)
            (pB hw64 (Q := fun _ _ => True) (B := 0) rfl fun _ _ _ => trivial) hOptLit
            (pB hw64 (B := 2 ^ 20) rfl fun _ _ _ _ h => by cases h))))).conseq
      (B' := 2 ^ 20) (fun _ h => h) (fun _ _ _ h => ⟨h.1, h.2.2.2⟩) (by omega))
  · let lpubShp : Shp (lpubT (ℓ := ℓ) (Pt := Pt)) := ((1, 32), ((4, 865), ((1, 256), (3, 577))))
    let shTr : Shp ((fig8SmIfaceDF ℓ Pt).dom .tr) := ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256)))
    let shCh : Shp ((fig8SmIfaceDF ℓ Pt).dom .ch) :=
      ((), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), ((lpubShp, (ℓ / 32 + 1, 8 * ℓ)), (1, 256))))
    refine (liftSessReC_caseOpt_sessOK (Qa := fun _ m1 => SatE PlainT (ℓ / 32 + 1, 8 * ℓ) m1)
      (Bbody := 8192 * ℓ + 2 ^ 33)
      (pB hw64 rfl fun _ _ _ m1 _ => ⟨le_rfl, (encode_plain_len ℓ m1).le⟩)
      ((liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .tr shTr rfl
        (SessOK.ret A (WD16 (by omega) qc)
          (fun ρ _ _ => AutoSessOuterdfSimPolyBase.exprFitsW_of_noGrowE w sEnc _ rfl ρ)
          (fun ρ₇ hp₇ _ => by
            rcases ρ₇ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩
            exact ⟨trivial, ⟨hp₇.2.2, ⟨le_rfl, (encode_plain_len ℓ _).le⟩⟩, hp₇.1.1.1.2⟩)
          (fun _ _ _ => le_rfl))).conseq
        (B' := 8192 * ℓ + 2 ^ 33) (fun _ h => h) (fun _ y _ hy => sendAnsPost_poly hncGeCap hCapSend.1 y hy)
        (by dsimp only [dfTightChalWeight, fig8SmIfaceDF, lpubT, PlainT, BV256, U32, B, shTr, lpubShp, tyDomBits]
            have h1 := hCapSend.1; clear * - h1 hℓ hw192; omega))
      ((liftSessReC_chalQuery_sessOK hw64 hPt hℓ capTag hcapTag A qc hSuite .ch shCh rfl
        (SessOK.ret A (WD16 (by omega) qc)
          (fun ρ _ _ => AutoSessOuterdfSimPolyBase.exprFitsW_of_noGrowE w sEnc _ rfl ρ)
          (fun ρC hpC _ => by
            rcases ρC with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩
            exact ⟨trivial, ⟨hpC.1.2.2, ⟨le_rfl, (encode_plain_len ℓ _).le⟩⟩, ⟨hpC.1.2.2, hpC.2⟩, hpC.1.1.1.1.2⟩)
          (fun _ _ _ => le_rfl))).conseq
        (B' := 8192 * ℓ + 2 ^ 33) (fun _ h => h) (fun _ y _ hy => sendAnsPost_poly hncGeCap hCapSend.2 y hy)
        (by dsimp only [dfTightChalWeight, fig8SmIfaceDF, lpubT, PlainT, BV256, U32, B, shCh, lpubShp, tyDomBits]
            have h2 := hCapSend.2; clear * - h2 hℓ hw192; omega))) <~ (Nat.zero_add _).le
  · exact dfPostSendStateE_df_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hq32 hj inp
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

end PrivHelpers

/-! ## §2. Public Halted `Corrupt` & `Send` Arm Theorems -/

/-- **`SessOK` certificate for the halted Corrupt arm of `dfStepHaltedC`**. -/
theorem dfStepHaltedC_corr_sessOK {q k : ℕ} [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (idA idB : IdentityKey) (qep : ℕ) (capTag : SMTagDF → ℕ)
    (hcapTag : ∀ g₀, Fits w (capTag g₀)) (hCapCr : capTag .cr ≤ 2 ^ 28 * (q + 2))
    (A : AnsPred (reSampI dfBaseI (dfReFn (by omega)))) (qc : QueryCode dfBaseI)
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (inp : (SessG ℓ).Domain) :
    let sc := simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q
    let Γ_corr : List (Ty sSig) :=
      [.bool, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
    SOKw A (WD16 (by omega) qc) (fun ρ : Env Γ_corr => DFReach ℓ q k (envHd (envTl (envTl ρ))))
      (lDFC (by omega) (.bind (sc.corrC (.fst (.var (.succ (.succ .zero)))) (.var .zero))
          (.ret (.pair (.fst (.var .zero)) (.pair (.snd (.var .zero))
              (.snd (.var (.succ (.succ (.succ .zero))))))))))
      (fun _ v => DFReach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (3 * 2 ^ 40 * (q + 2)) := by
  intro sc Γ_corr
  have hCapSk : capTag .cr ≤ skCap q := hCapCr.trans (by dsimp only [skCap]; omega)
  have hjEq : q - (k - 1) = (q - k) + 1 := by omega
  dsimp only [sc, simDeliverForgeSendCorrSpec]; rw [liftSessReC_bind]
  refine (SessOK.bind
    (dfCorrStepC_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite hq32 hk0 hkq hcapTag hCapSk inp
      (.fst (.var (.succ (.succ .zero)))) (.var .zero)
      (pB hw64 rfl fun ρ hR _ => by simp only [Expr.eval, get_zero_eq_envHd, get_succ_eq_envTl]; exact ⟨hR.1.1, hR.2⟩)
      (pB hw64 rfl fun _ _ _ => trivial))
    (pB hw64 (e := .pair (.fst (.var .zero)) (.pair (.snd (.var .zero))
        (.snd (.var (.succ (.succ (.succ .zero))))))) (B := 0) rfl fun ρ' hp' _ => by
      simp only [Expr.eval, get_zero_eq_envHd, get_succ_eq_envTl]
      exact ⟨⟨⟨hp'.2.2.1, by
        rw [hjEq]; exact (sat_mono sEnc _ _ _ _ (dfReachShp_mono (Nat.le_succ _)) hp'.1.1).2⟩,
        hp'.2.2.2⟩, hp'.2.1⟩)) <~ ?_
  change 2 ^ 37 + (9000 * capTag .cr + w + 60000) + 0 ≤ 3 * 2 ^ 40 * (q + 2); omega

/-- **`SessOK` certificate for the halted `Send` (`.inl`) arm of `dfStepHaltedC`**. -/
theorem dfStepHaltedC_send_sessOK {qep q k : ℕ} [Inhabited Pt]
    (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 512) (hℓ : ℓ < 10 ^ 6)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) (hk0 : 0 < k) (hkq : k ≤ q)
    (hqep : Fits w qep) (idA idB : IdentityKey) (capTag : SMTagDF → ℕ)
    (hcapTag : ∀ g₀, Fits w (capTag g₀))
    (hCapSend : capTag .tr ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16 ∧ capTag .ch ≤ 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (A : AnsPred (reSampI dfBaseI (dfReFn (by omega)))) (qc : QueryCode dfBaseI)
    (hSuite : DFQuerySuite C K Dh encPt encT decT lam w (by omega) capTag A qc)
    (hMkPub : WireSnapMkPubDFSessOK C K Dh encPt encT decT lam w (by omega) A qc)
    (inp : (SessG ℓ).Domain) :
    let Γ_send : List (Ty sSig) := [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
    SOKw A (WD16 (by omega) qc) (fun ρ : Env Γ_send => DFReach ℓ q k (envHd (envTl ρ)))
      (lDFC (by omega) (dfSendStepHaltedC idA idB qep q (.var (.succ .zero)) (.fst (.var .zero))
          (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero))))
          (.snd (.snd (.snd (.var .zero))))))
      (fun _ v => DFReach ℓ q (k - 1) v.2 ∧ smRTFitsTS ℓ Pt (outerSessTS ℓ) inp v.1)
      (2 ^ 19 * ℓ + 2 ^ 41 * (q + 2)) := by
  intro Γ_send
  exact (dfSendStepHaltedC_sessOK hw64 hw192 hPt hℓ idA idB capTag A qc hSuite
    hq32 hk0 hkq hqep hcapTag hCapSend hMkPub inp
    (stHaltedE := .var (.succ .zero)) (qE := .fst (.var .zero)) (m0E := .fst (.snd (.var .zero)))
    (chalE := .fst (.snd (.snd (.var .zero)))) (rE := .snd (.snd (.snd (.var .zero))))
    (pB hw64 rfl (by sess_sat_proj)) (pB hw64 rfl fun _ _ _ => trivial)
    (pB hw64 rfl fun _ _ _ => trivial) (pB hw64 rfl fun _ _ _ => trivial)
    (pB hw64 rfl fun _ _ _ => trivial)) <~ (by omega)

end AutoVars

end Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKSend
