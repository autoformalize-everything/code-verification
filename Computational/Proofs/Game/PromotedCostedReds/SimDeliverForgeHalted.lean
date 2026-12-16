/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedCost
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedEval
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedShort
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedCoupling
public import Computational.Proofs.CryptoGames.SM.Theorem8.DeliverForgePaperCKA -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.DeliverForgePaperChallSim -- proof-setup: allow-public-import
public import Computational.Proofs.HeadlineV1.HiddenSaltLazyFirstNECell -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitness
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanCoupling
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem

/-!
# Online-Halted Costed `simDeliverForge` Reduction

Packages the tracker-halted costed reduction `simDeliverForgeRedProgHalted`, proves its
`GRedBounded`, query-bound, shortness, and guardedness properties, and couples its `DeliverForge`
cell and bucket advantages directly to `simDeliverForgeTrackHalted`.-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted

open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.SM (partyEnc RecvResult)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState Params)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lFig8)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C kemTrackEnc SimCStateBounded deliverForgeSemHook)
open _root_.CryptoGames.Ratchet.LibsignalSimC (LibsignalToModularSchemeSimState initSimC)
open _root_.CryptoGames.SM.Construction.DeliverForge
  (AdversaryCompDF MakesAtMostQueriesDF sameHdrScheme challSimDF'Paper
   forgeGuessedAdvantageCellPaper forgeBucketAdvantagePaper)
open _root_.CryptoGames.LibsignalSM.Proofs.Refinement
  (KemFailTrackState initKemFailTrack stepKemFailDeliver simDeliverForgeTrackHalted)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoVerification.LibsignalSession (GRedBounded ratchetCostBudget)
open _root_.CryptoVerification.LibsignalSession.HeadlineV1 (SendMsgsOkDF GuardedSMDFShort)
open _root_.CryptoVerification.E2E (Bytes idsOf paramsV1)
open _root_.ReductionDsl
  (Sig Ops Ty Env Expr Comp Iface CostedReduction handlerImpl atomicSig atomicSessionOps
   e2eSessionCodec fig8SmIfaceDF smQT smQenc smRdec partyToBool recvResultEnc recvResultDec)
open Computational.Proofs.ReductionDsl.Fig8Atomic (atomicShortPubB)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
  (atomicDraw256_eval eval_sessSpqrKemOp)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore (semRecvHookS)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon
  (comp_eval_ret comp_eval_bind eval_eq_simulateQ_of_enc isQueryBoundP_of_makesAtMostQueries)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit
  (initKemTrackAtomicE_eval kemTrackEnc_initKemFailTrack)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitnessSub (findRevHonestIdxE_eval)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitness
  (KemTrackDeliverInv kemTrackDeliverInv_init kemTrackDeliverInv_step kemTrackDeliverInv_stepSend
   kemOnDeliverPostAtomicE_eval)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (eval_initSimCE atomicSpqrV1InitOp_lossless simFullDec_simFullEnc fig8CtOfV_fig8CtV)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling
  (SanSnapExtra sanSnapExtra_init)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepSendCorr
  (simDeliverForgeSendCorrSpec dfSendCorrStateDec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwdCost
  (dfRecvOutT dfRecvOutDec)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeStepRecvFwd
  (dfRecvHookC dfRecvHookC_eval)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanOracle
  (dfFullEnc DFStateInv dfStateInv_initSimC simDeliverForgeOracleSan
   simDeliverForgeOracleSan_preserves_dfStateInv simDeliverForgeOracleSan_send_run
   simDeliverForgeOracleSan_chall_run simDeliverForgeOracleSan_deliver_run
   simDeliverForgeOracleSan_inject_run simDeliverForgeOracleSan_corrupt_run)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanSem (sanSnapExtra_step_df)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeSanCoupling (idsOf_eq_paramsV1_id)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedBase
  (dfHaltedT wkTop1CompH smRRecvPackEH dfSendArgTH dfRecvArgTH classifySmQEH
   dfSendStepHaltedC dfStepHaltedC simDeliverForgeInitHaltedC simDeliverForgeFinishHaltedC
   simDeliverForgeOracleSanTrackHalted simDeliverForgeOracleSanQTrackHalted
   simDeliverForgeClampSanTrackHalted simDeliverForgeClampSanQTrackHalted
   semSendTrackHalted_support)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedEval
  (dfHaltedEnc partyToBool_eq_partyEnc dfFullEnc_dfFullDec dfSendStepHaltedC_eval)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedShort
  (simDeliverForgeClampSanTrackHalted_sendAtomicShortDF
   simDeliverForgeClampSanTrackHalted_guardedSMDFShort)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHaltedCoupling
  (forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeClampSanQTrackHalted_eq
   forgeBucketAdvantagePaper_challSimDF'Paper_simDeliverForgeClampSanQTrackHalted_eq)

abbrev simDeliverForgeRedProgHalted {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) :=
  SimDeliverForgeHaltedBase.simDeliverForgeRedProgHalted
    (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q

theorem simDeliverForgeRedProgHalted_makesAtMostQueriesDF
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    MakesAtMostQueriesDF
      ((simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q).eval
        (fun _ => A) ()) q :=
  SimDeliverForgeHaltedCost.simDeliverForgeRedProgHalted_makesAtMostQueriesDF
    C K idA idB Dh encPt encT decT lam qep q A hq

theorem simDeliverForgeRedProgHalted_gRedBounded
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt] {ℓ : ℕ}
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hqep : qep ≤ q + 10) :
    GRedBounded (simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q)
      (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q (qep + 1)) :=
  SimDeliverForgeHaltedCost.simDeliverForgeRedProgHalted_gRedBounded
    C K idA idB Dh encPt encT decT lam qep q hqep

/-! ## Operational `.eval` bridge -/

section StepAndInitEval

private def dfRecvOutEnc {ℓ : ℕ} {Pt : Type}
    (p : Option (RecvResult (Plain ℓ)) ×
      (LibsignalToModularSchemeSimState Bytes Pt ℓ × List (Fig8C Pt))) :
    (dfRecvOutT ℓ Pt).denote :=
  (p.1.map (recvResultEnc (ℓ := ℓ) (Pt := Pt)), dfFullEnc p.2)

private theorem dfRecvHookC_eval_enc {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) (ex : List (Fig8C Pt))
    (Q : Party) (w : Bytes) (isDel : Bool)
    (hbnd : SimCStateBounded q sC) (hex : ex.length ≤ q) (hextra : SanSnapExtra C K sC) :
    (dfRecvHookC C K idA idB Dh encPt encT decT lam qep q).eval
      (.cons (dfFullEnc (sC, ex), (partyEnc Q, (w, isDel))) .nil) =
    dfRecvOutEnc <$> semRecvHookS (paramsV1 C K idA idB) Dh encPt encT decT lam
      (50000 * q) (25001 * q + 25000)
      (deliverForgeSemHook (PQC := BitVec 512) (Pt := Pt) (ℓ := ℓ))
      qep (2 ^ 32) sC ex Q w isDel := by
  have hdec : ∀ v : (dfRecvOutT ℓ Pt).denote, dfRecvOutEnc (dfRecvOutDec v) = v := by
    rintro ⟨_ | r, st⟩
    · exact Prod.ext rfl (dfFullEnc_dfFullDec st)
    · refine Prod.ext (congrArg some ?_) (dfFullEnc_dfFullDec st)
      rcases r with ⟨⟩ | ⟨t, i, _ | m⟩ <;> rfl
  have hrecv0 := dfRecvHookC_eval C K idA idB Dh encPt encT decT lam qep q hℓ
    (dfFullEnc (sC, ex)) Q w isDel (by simpa [dfFullEnc] using hbnd)
    (by simpa [dfFullEnc] using hex) (by simpa [dfFullEnc] using hextra)
  simp only [dfFullEnc, simFullDec_simFullEnc, List.map_map, Function.comp_def,
    fig8CtOfV_fig8CtV, List.map_id'] at hrecv0
  rw [← hrecv0, Functor.map_map, show (fun a => dfRecvOutEnc (dfRecvOutDec a)) = id from
    funext hdec, id_map]

private theorem wkTop1CompH_eval {S : Sig} {O : Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a t : Ty S} (c : Comp O I [a] t) (x : a.denote) (ρ : Env Γ) :
    (wkTop1CompH c).eval (.cons x ρ) = c.eval (.cons x .nil) :=
  Comp.renameM_eval c fun ⦃_⦄ v => by cases v with | zero => rfl | succ w => nomatch w

private theorem dfStepHaltedC_eval
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6)
    (t : (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) (ex : List (Fig8C Pt))
    (tr : KemFailTrackState C.F) (hbnd : SimCStateBounded q sC) (hex : ex.length ≤ q)
    (hextra : SanSnapExtra C K sC) (htr : KemTrackDeliverInv C.F K q (kemTrackEnc tr)) :
    ((handlerImpl (C := e2eSessionCodec ℓ Pt)
      (dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q) (.inr t)).run
      (dfHaltedEnc ((sC, ex), tr))) =
    Prod.map id dfHaltedEnc <$>
      (simDeliverForgeOracleSanQTrackHalted (paramsV1 C K idA idB) K Dh encPt encT decT lam
        qep q (.inr t)).run ((sC, ex), tr) := by
  let s_raw : (dfHaltedT ℓ Pt).denote := dfHaltedEnc ((sC, ex), tr)
  let Γs : List (Ty (atomicSig ℓ Pt)) := [dfSendArgTH ℓ Pt, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  let Γc : List (Ty (atomicSig ℓ Pt)) :=
    [.bool, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
  have hrr : ∀ r : RecvResult (Plain ℓ), recvResultDec (ℓ := ℓ) (Pt := Pt) (recvResultEnc r) = r := by
    rintro (_ | ⟨_, _, _ | _⟩) <;> rfl
  have hres_eq : ∀ res : Option (RecvResult (Plain ℓ)),
      (res.map (recvResultEnc (ℓ := ℓ) (Pt := Pt))).map (recvResultDec (ℓ := ℓ) (Pt := Pt)) = res
    | none => rfl
    | some r => congrArg some (hrr r)
  have hSend : ∀ (Q : Party) (chal : Option (Plain ℓ)) (m : Plain ℓ) (r : Option (BitVec 512))
      (qVal : (smQT (ℓ := ℓ) (Pt := Pt)).denote),
      (fun a => (a.1.1, a.2)) <$>
        (dfSendStepHaltedC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
          (decT := decT) (lam := lam) idA idB qep q (.var (.succ .zero)) (.fst (.var .zero))
          (.fst (.snd (.var .zero))) (.fst (.snd (.snd (.var .zero))))
          (.snd (.snd (.snd (.var .zero))))).eval
          (.cons (t := dfSendArgTH ℓ Pt) (partyToBool Q, (m, (chal, r)))
            (.cons s_raw (.cons (t := smQT (ℓ := ℓ) (Pt := Pt)) qVal .nil))) =
      Prod.map id dfHaltedEnc <$>
        SimDeliverForgeHaltedBase.semSendTrackHalted (paramsV1 C K idA idB) K Dh encPt encT lam qep
          sC ex tr Q m chal r := fun Q chal m r qVal => by
    rw [dfSendStepHaltedC_eval ℓ C K idA idB Dh encPt encT decT lam qep q (Γ := Γs)
      (.var (.succ .zero)) (.fst (.var .zero)) (.fst (.snd (.var .zero)))
      (.fst (.snd (.snd (.var .zero)))) (.snd (.snd (.snd (.var .zero))))
      (.cons (t := dfSendArgTH ℓ Pt) (partyToBool Q, (m, (chal, r)))
        (.cons s_raw (.cons (t := smQT (ℓ := ℓ) (Pt := Pt)) qVal .nil)))
      sC ex tr Q rfl (by simp [Expr.eval])
      hextra (htr.bOk Q) htr.sentB_len, Functor.map_map]; rfl
  rcases t with (((⟨Q, m, r⟩ | ⟨Q, m0, m1, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q <;>
    simp only [StateT.run, StateT.mk, handlerImpl, e2eSessionCodec, smQenc, dfStepHaltedC,
      classifySmQEH, smRRecvPackEH, Comp.eval, Expr.eval, Env.get, pure_bind, wkTop1CompH_eval,
      bind_pure_comp, smRdec, Bool.false_eq_true, ↓reduceIte,
      simDeliverForgeOracleSanQTrackHalted, simDeliverForgeOracleSanTrackHalted]
  · exact hSend Q none m r (.inl (partyToBool Q, (m, r)))
  · exact hSend Q (some m1) m0 r (.inr (.inl (partyToBool Q, (m0, (m1, r)))))
  · let Γr0 : List (Ty (atomicSig ℓ Pt)) :=
      [dfRecvArgTH ℓ Pt, .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
    let ρr0 : Env Γr0 := .cons (partyToBool Q, (w, true))
      (.cons (.inl (partyToBool Q, (w, true)))
        (.cons s_raw (.cons (t := smQT (ℓ := ℓ) (Pt := Pt)) (.inr (.inr (.inl (partyToBool Q, w)))) .nil)))
    have hfnd := findRevHonestIdxE_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) q (Γ := Γr0)
      (SimFig8State.ssHonest (SimFig8State.scBase (.fst (.fst (.var (.succ (.succ .zero)))))))
      (.fst (.var .zero)) (.fst (.snd (.var .zero))) ρr0 sC.base.honest Q w rfl rfl rfl hbnd.base.honest_le
    dsimp only [ρr0] at hfnd; rw [hfnd, partyToBool_eq_partyEnc Q]; dsimp only [s_raw, dfHaltedEnc]
    rw [dfRecvHookC_eval_enc C K idA idB Dh encPt encT decT lam qep q hℓ sC ex Q w true hbnd hex hextra]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    refine bind_congr fun ⟨res, s'⟩ => ?_
    let j? := sC.base.honest.reverse.findIdx? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other)
    let Γr2 : List (Ty (atomicSig ℓ Pt)) := [dfRecvOutT ℓ Pt, .opt .nat, dfRecvArgTH ℓ Pt,
      .sum (dfRecvArgTH ℓ Pt) .bool, dfHaltedT ℓ Pt, smQT (ℓ := ℓ) (Pt := Pt)]
    let ρr2 : Env Γr2 := .cons (dfRecvOutEnc (res, s')) (.cons j? (.cons (partyToBool Q, (w, true))
      (.cons (.inl (partyToBool Q, (w, true))) (.cons s_raw
        (.cons (t := smQT (ℓ := ℓ) (Pt := Pt)) (.inr (.inr (.inl (partyToBool Q, w)))) .nil)))))
    have hpost := kemOnDeliverPostAtomicE_eval (C := C) (K := K) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) q (Γ := Γr2)
      (.fst (.var (.succ (.succ .zero)))) (.var (.succ .zero)) (.fst (.var .zero))
      (.snd (.var (.succ (.succ (.succ (.succ .zero)))))) ρr2 Q j? res tr rfl rfl rfl rfl htr
    dsimp only [Prod.map]; congr 1
    refine Prod.ext (hres_eq res) ?_
    dsimp only [ρr2, dfRecvOutEnc, s_raw, dfHaltedEnc] at hpost ⊢
    rw [partyToBool_eq_partyEnc] at hpost; exact Prod.ext rfl hpost
  · rw [partyToBool_eq_partyEnc Q]; dsimp only [s_raw, dfHaltedEnc]
    rw [dfRecvHookC_eval_enc C K idA idB Dh encPt encT decT lam qep q hℓ sC ex Q w false hbnd hex hextra]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    refine bind_congr fun ⟨res, s'⟩ => ?_; dsimp only [Prod.map, dfRecvOutEnc]
    exact congrArg pure (Prod.ext (hres_eq res) rfl)
  · let ρc : Env Γc := .cons (partyToBool Q)
      (.cons (t := .sum (dfRecvArgTH ℓ Pt) .bool) (.inr (partyToBool Q))
        (.cons s_raw (.cons (t := smQT (ℓ := ℓ) (Pt := Pt))
          (.inr (.inr (.inr (.inr (partyToBool Q))))) .nil)))
    have hcorr := (simDeliverForgeSendCorrSpec ℓ C K idA idB Dh encPt encT decT lam qep q).hcorr_eval
      hℓ (Γ := Γc) (.fst (.var (.succ (.succ .zero)))) (.var .zero) ρc Q (partyToBool_eq_partyEnc Q)
      (by simpa [dfSendCorrStateDec, ρc, s_raw, dfHaltedEnc, Env.get, Expr.eval, dfFullEnc] using hbnd)
      (by simpa [dfSendCorrStateDec, ρc, s_raw, dfHaltedEnc, Env.get, Expr.eval, dfFullEnc] using hextra)
    conv at hcorr =>
      rhs
      simp only [ρc, s_raw, dfHaltedEnc, Env.get, Expr.eval, dfFullEnc, simFullDec_simFullEnc,
        List.map_map, Function.comp_def, fig8CtOfV_fig8CtV, List.map_id']
    dsimp only [ρc, s_raw, dfHaltedEnc] at hcorr ⊢; rw [← hcorr]
    simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_def, pure_bind]
    refine bind_congr fun ⟨r1, s_raw'⟩ => ?_; dsimp only [Prod.map, dfHaltedEnc]
    congr 1; exact Prod.ext Option.map_id' (Prod.ext (dfFullEnc_dfFullDec s_raw').symm rfl)

/-- Under `ℓ < 10 ^ 6` and `MakesAtMostQueries A q`, evaluating `simDeliverForgeRedProgHalted`
equals `simDeliverForgeClampSanQTrackHalted` at `paramsV1 C K idA idB`. -/
theorem simDeliverForgeRedProgHalted_eval_sanQ
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (ℓ : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hℓ : ℓ < 10 ^ 6)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    (simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q).eval
      (fun _ => A) () =
    simDeliverForgeClampSanQTrackHalted (paramsV1 C K idA idB) K ℓ Dh encPt encT decT lam
      qep q A := by
  let P := paramsV1 C K idA idB
  let R0 : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (fig8SmIfaceDF ℓ Pt)
      (CryptoGames.SM.spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
      (e2eSessionCodec ℓ Pt) .unit .unit .bool .bool :=
    { σ := dfHaltedT ℓ Pt, init := simDeliverForgeInitHaltedC C K Dh encPt encT decT lam
      handle := dfStepHaltedC ℓ C K idA idB Dh encPt encT decT lam qep q
      finish := simDeliverForgeFinishHaltedC C K Dh encPt encT decT lam }
  have hRed : simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q = R0 := by
    unfold simDeliverForgeRedProgHalted SimDeliverForgeHaltedBase.simDeliverForgeRedProgHalted
    simp [R0]; omega
  rw [hRed]
  let Inv : ℕ →
      (LibsignalToModularSchemeSimState Bytes Pt ℓ × List (Fig8C Pt)) × KemFailTrackState C.F →
      Prop := fun m s =>
    m ≤ q ∧ DFStateInv q m s.1 ∧ SanSnapExtra C K s.1.1 ∧
      KemTrackDeliverInv C.F K (q - m) (kemTrackEnc s.2)
  let initImpl : Unit → AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt)
      (Unit × ((LibsignalToModularSchemeSimState Bytes Pt ℓ × List (Fig8C Pt)) ×
        KemFailTrackState C.F)) := fun _ => do
    let pqrKey ← (liftM ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) :
      AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt) (BitVec 256))
    return ((), ((initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey), []),
      initKemFailTrack C.F pqrKey))
  have hInit : (simDeliverForgeInitHaltedC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam).eval
      (.cons () .nil) = Prod.map id dfHaltedEnc <$> initImpl () := by
    have hlift : ∀ {α : Type} (p : ProbComp α), (fig8SmIfaceDF ℓ Pt).liftP p =
        (liftM p : AdversaryCompDF (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
          (BitVec 256) (Fig8C Pt) α) := fun _ => rfl
    dsimp only [simDeliverForgeInitHaltedC, initImpl]
    rw [comp_eval_bind, atomicDraw256_eval, hlift]
    simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine bind_congr fun pqrKey => ?_; rw [comp_eval_ret]; refine congrArg pure ?_
    have hp : ∀ {Γ a b} (e₁ : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ a)
        (e₂ : Expr _ Γ b) (ρ : Env Γ), (Expr.pair e₁ e₂).eval ρ = (e₁.eval ρ, e₂.eval ρ) :=
      fun _ _ _ => rfl
    rw [hp, hp, hp, eval_initSimCE, eval_sessSpqrKemOp, eval_sessSpqrKemOp, initKemTrackAtomicE_eval]
    dsimp only [Expr.eval, Env.get, _root_.ReductionDsl.AtomicSpqrKemOp.eval,
      Prod.map, dfHaltedEnc, dfFullEnc]
    rw [atomicSpqrV1InitOp_lossless C K true, atomicSpqrV1InitOp_lossless C K false,
      ← kemTrackEnc_initKemFailTrack]; rfl
  let so := simDeliverForgeOracleSanQTrackHalted (ℓ := ℓ) P K Dh encPt encT decT lam qep q
  have hDFSan : ∀ m t (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) ex
      (hdf : DFStateInv q (m + 1) (sC, ex)) (hextra : SanSnapExtra C K sC)
      x (hx : x ∈ support ((simDeliverForgeOracleSan (ℓ := ℓ) P Dh encPt encT decT lam qep (2 ^ 32)
        (50000 * q) (25001 * q + 25000) (25000 * q) (.inr t)).run (sC, ex))),
      DFStateInv q m x.2 ∧ SanSnapExtra C K x.2.1 := fun m t sC ex hdf hextra x hx =>
    ⟨simDeliverForgeOracleSan_preserves_dfStateInv P Dh encPt encT decT lam q m qep (2 ^ 32)
        (50000 * q) (25001 * q + 25000) (25000 * q) t (sC, ex) hdf x hx,
      sanSnapExtra_step_df C K idA idB Dh encPt encT decT lam qep (2 ^ 32) (50000 * q)
        (25001 * q + 25000) (25000 * q) t (sC, ex) hextra x hx⟩
  have hSendInv : ∀ m sC ex tr (hmq : m + 1 ≤ q) (hdf : DFStateInv q (m + 1) (sC, ex))
      (hextra : SanSnapExtra C K sC) (htr : KemTrackDeliverInv C.F K (q - (m + 1)) (kemTrackEnc tr))
      Q m₀ chal rCoins rr sC' ex' tr_out
      (hr : (rr, ((sC', ex'), tr_out)) ∈ support
        (SimDeliverForgeHaltedBase.semSendTrackHalted P K Dh encPt encT lam qep
          sC ex tr Q m₀ chal rCoins)),
      Inv m ((sC', ex'), tr_out) := by
    intro m sC ex tr hmq hdf hextra htr Q m₀ chal rCoins rr sC' ex' tr_out hr
    rcases semSendTrackHalted_support P K Dh encPt encT lam qep sC ex tr Q m₀ chal rCoins hr with
      ⟨rfl, rfl, rfl, rfl | ⟨rq, rfl⟩⟩ | ⟨rq, hmem0, htr'⟩
    · exact ⟨by omega, hdf.mono (Nat.le_succ m), hextra, htr.mono (by omega)⟩
    · exact ⟨by omega, hdf.mono (Nat.le_succ m), hextra,
        ⟨le_trans htr.sentB_len (by omega), htr.bOk, htr.sentB_deser⟩⟩
    · have htr1 := kemTrackDeliverInv_stepSend C.F K (q - (m + 1)) tr Q rq htr
      change tr_out = CryptoGames.LibsignalSM.Proofs.Refinement.stepKemFailSend C.F K tr Q rq at htr'
      rw [← htr', show q - (m + 1) + 1 = q - m by omega] at htr1
      rcases chal with _ | m₁
      · obtain ⟨h1, h2⟩ := hDFSan m (.inl (.inl (.inl (.inl (Q, m₀, rCoins))))) sC ex hdf hextra _
          (by rw [simDeliverForgeOracleSan_send_run]; exact hmem0)
        exact ⟨by omega, h1, h2, htr1⟩
      · obtain ⟨h1, h2⟩ := hDFSan m (.inl (.inl (.inl (.inr (Q, m₀, m₁, rCoins))))) sC ex hdf hextra _
          (by rw [simDeliverForgeOracleSan_chall_run]; exact hmem0)
        exact ⟨by omega, h1, h2, htr1⟩
  have hev := eval_eq_simulateQ_of_enc R0 dfHaltedEnc Inv initImpl so (fun _ b => pure b) q () hInit
    (fun r hr => by
      simp only [initImpl, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
      obtain ⟨pqrKey, -, rfl⟩ := hr
      exact ⟨le_rfl, dfStateInv_initSimC le_rfl _ _, sanSnapExtra_init C K idA idB pqrKey,
        kemTrackDeliverInv_init C.F K (q - q) pqrKey⟩)
    (fun _ _ => rfl)
    (fun m t ⟨⟨sC, ex⟩, tr⟩ ⟨hmq, hdf, hextra, htr⟩ => by
      have hbnd := hdf.toBounded
      refine ⟨dfStepHaltedC_eval ℓ C K idA idB Dh encPt encT decT lam qep q hℓ
        t sC ex tr hbnd.1 hbnd.2 hextra (htr.mono (Nat.sub_le q (m + 1))), ?_⟩
      rintro ⟨rr, ⟨sC', ex'⟩, tr_out⟩ hr
      rcases t with (((⟨Q, m₀, rCoins⟩ | ⟨Q, m₀, m₁, rCoins⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q
      · exact hSendInv m sC ex tr hmq hdf hextra htr Q m₀ none rCoins rr sC' ex' tr_out hr
      · exact hSendInv m sC ex tr hmq hdf hextra htr Q m₀ (some m₁) rCoins rr sC' ex' tr_out hr
      all_goals
        dsimp only [so, simDeliverForgeOracleSanQTrackHalted, simDeliverForgeOracleSanTrackHalted,
          StateT.run, StateT.mk] at hr
        obtain ⟨⟨res, s'⟩, hmem0, hr⟩ := Iff.mp (mem_support_bind_iff _ _ _) hr; cases hr
      · obtain ⟨h1, h2⟩ := hDFSan m (.inl (.inl (.inr (Q, w)))) sC ex hdf hextra _
          (by rw [simDeliverForgeOracleSan_deliver_run]; exact hmem0)
        refine ⟨by omega, h1, h2, ?_⟩
        rcases res with _ | (_ | ⟨_, _, _⟩)
        · exact htr.mono (by omega)
        · exact htr.mono (by omega)
        · cases sC.base.honest.reverse.findIdx? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) with
          | none => exact htr.mono (by omega)
          | some j => exact (kemTrackDeliverInv_step C.F K (q - (m + 1)) tr Q j htr).mono (by omega)
      · obtain ⟨h1, h2⟩ := hDFSan m (.inl (.inr (Q, w))) sC ex hdf hextra _
          (by rw [simDeliverForgeOracleSan_inject_run]; exact hmem0)
        exact ⟨by omega, h1, h2, htr.mono (by omega)⟩
      · obtain ⟨h1, h2⟩ := hDFSan m (.inr Q) sC ex hdf hextra _
          (by rw [simDeliverForgeOracleSan_corrupt_run]; exact hmem0)
        exact ⟨by omega, h1, h2, htr.mono (by omega)⟩)
    (fun _ _ _ => rfl)
    (fun {_ _} _ hmn ⟨hnq, hdf, hextra, htr⟩ =>
      ⟨le_trans hmn hnq, hdf.mono hmn, hextra, htr.mono (by omega)⟩)
    (fun _ => A) (fun _ => isQueryBoundP_of_makesAtMostQueries hq)
  rw [hev]
  simp only [initImpl, simDeliverForgeClampSanQTrackHalted, simDeliverForgeClampSanTrackHalted,
    StateT.run'_eq, bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def, P, so]
  refine bind_congr fun pqrKey => bind_congr fun ⟨b, s₁⟩ => rfl

end StepAndInitEval

/-! ## Shortness, guardedness, and `DeliverForge` advantage coupling -/

section ShortAndGuarded

theorem simDeliverForgeRedProgHalted_sendAtomicShortDF
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    SendMsgsOkDF (fun m : LibsignalMsgPublicPart × Plain ℓ => atomicShortPubB m.1)
      ((simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q).eval
        (fun _ => A) ()) := by
  rw [simDeliverForgeRedProgHalted_eval_sanQ ℓ C K idA idB Dh encPt encT decT lam qep q hℓ A hq]
  exact simDeliverForgeClampSanTrackHalted_sendAtomicShortDF hℓ C K idA idB Dh encPt encT decT lam
    qep (2 ^ 32) (50000 * q) (25001 * q + 25000) (25000 * q) A

theorem simDeliverForgeRedProgHalted_guardedSMDFShort
    {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ℓ : ℕ} (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    GuardedSMDFShort
      ((simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q).eval
        (fun _ => A) ()) := by
  rw [simDeliverForgeRedProgHalted_eval_sanQ ℓ C K idA idB Dh encPt encT decT lam qep q hℓ A hq]
  exact simDeliverForgeClampSanTrackHalted_guardedSMDFShort (paramsV1 C K idA idB) K
    Dh encPt encT decT lam qep (2 ^ 32) (50000 * q) (25001 * q + 25000) (25000 * q) A

/-- Couples `simDeliverForgeRedProgHalted.eval` to `simDeliverForgeTrackHalted` in
`forgeGuessedAdvantageCellPaper`. -/
theorem forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeRedProgHalted_eq
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (t : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    let P := paramsV1 C K idA idB
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT (idsOf idA idB) 25000 lam
    forgeGuessedAdvantageCellPaper fig (qep + 1) sameHdrScheme tL t
        (challSimDF'Paper (2 + 1) (qep + 1)
          ((simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q).eval
            (fun _ => A) ())) =
      forgeGuessedAdvantageCellPaper fig (qep + 1) sameHdrScheme tL t
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeTrackHalted P K ℓ Dh encPt encT decT (idsOf idA idB) lam qep A)) := by
  dsimp only []
  rw [simDeliverForgeRedProgHalted_eval_sanQ ℓ C K idA idB Dh encPt encT decT lam qep q hℓ A hq]
  exact forgeGuessedAdvantageCellPaper_challSimDF'Paper_simDeliverForgeClampSanQTrackHalted_eq
    (paramsV1 C K idA idB) K Dh encPt encT decT lam qep q tL t (idsOf idA idB)
    (idsOf_eq_paramsV1_id C K idA idB) A hq hq32

/-- Couples `simDeliverForgeRedProgHalted.eval` to `simDeliverForgeTrackHalted` in
`forgeBucketAdvantagePaper`. -/
theorem forgeBucketAdvantagePaper_challSimDF'Paper_simDeliverForgeRedProgHalted_eq
    {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hℓ : ℓ < 10 ^ 6) (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep q : ℕ) (tL : Option ℕ) (par : Bool)
    (A : CryptoGames.SM.Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes)
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (hq32 : 2 * (q + 1) + 25002 < 2 ^ 32) :
    let P := paramsV1 C K idA idB
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT (idsOf idA idB) 25000 lam
    forgeBucketAdvantagePaper fig 1 (qep + 1) sameHdrScheme tL par
        (challSimDF'Paper (2 + 1) (qep + 1)
          ((simDeliverForgeRedProgHalted ℓ C K idA idB Dh encPt encT decT lam qep q).eval
            (fun _ => A) ())) =
      forgeBucketAdvantagePaper fig 1 (qep + 1) sameHdrScheme tL par
        (challSimDF'Paper (2 + 1) (qep + 1)
          (simDeliverForgeTrackHalted P K ℓ Dh encPt encT decT (idsOf idA idB) lam qep A)) := by
  dsimp only []
  rw [simDeliverForgeRedProgHalted_eval_sanQ ℓ C K idA idB Dh encPt encT decT lam qep q hℓ A hq]
  exact forgeBucketAdvantagePaper_challSimDF'Paper_simDeliverForgeClampSanQTrackHalted_eq
    (paramsV1 C K idA idB) K Dh encPt encT decT lam qep q tL par (idsOf idA idB)
    (idsOf_eq_paramsV1_id C K idA idB) A hq hq32

end ShortAndGuarded

end Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted
