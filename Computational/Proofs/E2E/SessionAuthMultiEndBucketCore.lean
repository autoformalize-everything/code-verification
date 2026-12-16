/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.SM.DeliverForgePaperBucketFS -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SessionAuthMultiEndBase -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.IndexRestrictions
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.PubToAD
import Computational.Proofs.CryptoGames.SM.Theorem1.Queries
import Computational.Proofs.E2E.SpkHop2A
import Computational.Proofs.ReductionDsl.SM.Theorem1
import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeForgedShallow

/-!
# Core Bucket Engine & Invariant Proofs for `DeliverForgePaperMultiBucket`

Consolidates the `la = true`, `q = 0`, and `la = false` (`1 ≤ q`, `2 ≤ Δbucket`) ideal-cutoff
invariant preservation proofs for both `redFSAuthDFPaperMultiBucket` and
`redFSAuthDFPaperMultiBucketMode`. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.E2E.SessionAuthMultiEndBucketCore

public section

open OracleSpec OracleComp
open _root_.CryptoGames (Party)
open _root_.CryptoGames.FSAEAD (ReceiveResult withPub)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.SM (GameState Pos Record healedBy maxOpt ltOpt lastLeakGuessAdmissible
  authLosingConditionsAvoided)
open _root_.CryptoGames.SM.Construction (
  Header FSMultiSpec FSMultiDFBucketState FSMultiBook
  liftFSMultiDFBucket lookupMultiDFBucketF
  regSessMultiDFBucket regSessOptMultiDFBucket
  rootFSMultiDFBucketPaper hooksFSMultiDFBucketPaper hooksFSMultiDFBucketPaperMode
  initFSMultiDFBucketPaper redFSAuthDFPaperMultiBucket redFSAuthDFPaperMultiBucketMode
  isHonestHdrFSMultiDFBucket inStage2BucketGen bucketAuthCfgGen postLeakDFBucket healEpoch)
open _root_.CryptoGames.SM.Construction.DeliverForge (
  AdversaryDF MakesAtMostQueriesDF
  deliverForgeE corrEPaperBucket transmitEBucket challEBucket
  implEDFPaperBucketRaw implEDFPaperBucket implEDFPaperBucketMode
  engRunDFPaperBucket engRunDFPaperBucketMode withWinEpDF withWinEpDFMode
  dfQueryTargetEpoch authOutBucket)
open _root_.CryptoGames.SM.Engine (
  Ctx VP EState Hooks HM EM liftH abortE vSend vRecv commitE deliverE injectE coinsE authOut)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open _root_.CryptoGames.Ratchet.LibsignalInst (
  LibsignalMsgPublicPart LibsignalCiphertextWithSalt32 lFS lIdeal lAeadR lChainPRG lPubOf)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoGames.LibsignalSM.Proofs.IndexRestrictions (stateT_lift_run)
open _root_.CryptoVerification.E2E.Signed.SessionWire (hpIdeal)
open _root_.CryptoGames.FSAEAD.Thm5 (HState DG transmitHWith corruptSenderH deliverH injectH hInit)
open Computational.Proofs.E2E.SessionAuthMultiEnd (
  SS256 RS256 CT32 MsgPub IdealHSt FSPubSpec PubMultiSpec EndVP EndCtx
  BucketHState BucketEState EndDFSpec EndAdv EndFS
  isCompromised_of_senderCorruptedAt_none
  injectH_hpIdeal_false_step_spec deliverH_hpIdeal_false_step_spec
  transmitHWith_hpIdeal_false_step_spec corruptSenderH_hpIdeal_false_step_spec
  healedBy_of_leak tL_mem_of_leak healedBy_of_safeInj_next inTransit_isSome_of_mem
  IdleSessInv SessStInv IdleSessInv.of_hInit SessStInv.of_idle SessStInv.of_meta_eq
  SessStInv.of_corruptSender SessStInv.of_transmit_record SessStInv.of_record_ne
  SessStInv.of_accept_ne SessStInv.of_leak_comp
  idealLazyImpl runPubIdeal runPubIdeal_bind_support_false runPubIdeal_liftH_bind_support
  runPubIdeal_coinsE_support PubLaSafe idealLazyImpl_support_cases
  liftFSMultiDFBucket_run_query_eq pubQuery_inject_not_accepted_la CoinOnly
  runPubIdeal_query_bind_tr runPubIdeal_query_bind_cs
  runPubIdeal_query_bind_dl runPubIdeal_query_bind_ij)

abbrev BucketHooks (Pt : Type) (ℓ : ℕ) :=
  Hooks (FSMultiSpec SS256 RS256 Pt (MsgPub ℓ) CT32) (BucketHState Pt)
    (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256) SS256 RS256
    (MsgPub ℓ) CT32 (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt) (BitVec 256)
    (SS256 ⊕ ℕ) (RS256 ⊕ ℕ)

section BucketCore

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable (C : Crypto) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

abbrev mkBucketHk (L Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par la : Bool) :
    BucketHooks Pt ℓ :=
  hooksFSMultiDFBucketPaper L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
    (EndFS Pt C ℓ encT idOf) Δcka Δbucket qep tL par la

abbrev mkBucketModeHk (L Δcka Δbucket qep : ℕ) (gMain : Bool) (tL : Option ℕ)
    (par la : Bool) : BucketHooks Pt ℓ :=
  hooksFSMultiDFBucketPaperMode L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
    (EndFS Pt C ℓ encT idOf) Δcka Δbucket qep gMain tL par la

abbrev hkOfMode (L Δcka Δbucket qep : ℕ) (mode : Option Bool) (tL : Option ℕ)
    (par la : Bool) : BucketHooks Pt ℓ :=
  match mode with
  | none => mkBucketHk C ℓ Dh encPt encT idOf L Δcka Δbucket qep tL par la
  | some gMain => mkBucketModeHk C ℓ Dh encPt encT idOf L Δcka Δbucket qep gMain tL par la

abbrev mkBucketImpl (q Δcka Δbucket qep : ℕ) (mode : Option Bool) (tL : Option ℕ)
    (par la : Bool) : QueryImpl (EndDFSpec Pt ℓ)
      (StateT (BucketEState Pt ℓ × Option ℕ) (OracleComp (PubMultiSpec Pt ℓ))) :=
  match mode with
  | none =>
    implEDFPaperBucket (mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par la)
      (2 + Δcka) qep maxForwardJumps (bucketAuthCfgGen Δbucket tL par)
  | some gMain =>
    implEDFPaperBucketMode (mkBucketModeHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep gMain tL par la)
      (2 + Δcka) qep maxForwardJumps (bucketAuthCfgGen Δbucket tL par) gMain isHonestHdrFSMultiDFBucket

/-! ## 1. `la = true` and `q = 0` Zero-Output Helpers (`Bucket` and `BucketMode`) -/

section BucketLaAndQZero

private theorem pubQuery_bucket_any_eq_hs_la (N sIdx : ℕ) (q₀ : (FSPubSpec Pt ℓ).Domain)
    {Sig K I : Type} (hs : FSMultiDFBucketState Pt Sig K I CT32) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2 = hs)
      ((liftFSMultiDFBucket sIdx (query (spec := unifSpec + FSPubSpec Pt ℓ) (Sum.inr q₀))).run hs) := by
  erw [liftFSMultiDFBucket_run_query_eq]
  exact (PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ => PubLaSafe.pure rfl

private theorem hooksFSMultiDFBucketPaper_fsRecv_lfWin_la
    (L N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (ctx : EndCtx Pt ℓ) (P : Party) (t0 : ℕ) (rsv : RS256 ⊕ ℕ) (hdr : Header Pt) (e : CT32)
    (rec : Option (Record (MsgPub ℓ) (Fig8C Pt))) (hs : BucketHState Pt) (hlf : hs.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      (((mkBucketHk C ℓ Dh encPt encT idOf L Δcka Δbucket qep tL par true).fsRecv
        ctx P t0 rsv hdr e rec).run hs) := by
  dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper]
  rcases rsv with _ | sIdx
  · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
  · simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    on_goal 2 => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    on_goal 1 =>
      simp only [StateT.run_bind, CryptoGames.FSAEAD.corruptSenderQuery]
      refine (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx (.inl (.inl (.inl (.inr ())))) hs).bind ?_
      rintro ⟨_ | _, _⟩ rfl
      · simp only [StateT.run_pure, Bool.not_false, ↓reduceIte]; exact PubLaSafe.pure hlf
      simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    all_goals
      generalize List.find? _ _ = matched
      cases matched with
      | some _ =>
        simp only [Option.isSome_some, ↓reduceIte, StateT.run_bind, CryptoGames.FSAEAD.deliverQuery]
        refine (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx (.inl (.inr (hdr, e))) _).bind ?_
        rintro ⟨res, _⟩ rfl
        rcases res with _ | (_ | ⟨_, mo'⟩)
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        · simp only [StateT.run_bind, StateT.run_get, StateT.run_modify, pure_bind,
            Option.isNone_some, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rcases mo' with _ | _
          · rcases rec with _ | _ <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf)
          · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_bind,
          CryptoGames.FSAEAD.injectQuery]
        erw [liftFSMultiDFBucket_run_query_eq]
        refine (pubQuery_inject_not_accepted_la C ℓ encT idOf N sIdx hdr e _).bind ?_
        rintro ⟨res, _⟩ ⟨rfl, hnotacc⟩
        rcases res with _ | (_ | ⟨i, mo'⟩)
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        · exact (hnotacc i mo' rfl).elim

private theorem rootFSMultiDFBucketPaper_lfWin_la
    (N Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : Pt) (σ0 : BitVec 256) (hs : BucketHState Pt)
    (hlf : hs.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      ((rootFSMultiDFBucketPaper (SS := SS256) (RS := RS256) (T := Pt) (M := MsgPub ℓ) (E := CT32)
        (CryptoGames.Ratchet.rootPRNG C.F encPt) Δbucket qep tL par t0 pl ik0 σ0).run hs) := by
  unfold rootFSMultiDFBucketPaper
  dsimp only
  split_ifs
  · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
  · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    exact (PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ =>
      (PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ => by
        simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
  · simp only [StateT.run_bind, lookupMultiDFBucketF, StateT.run_get, pure_bind]
    cases (hs.fTable t0).lookup ik0 with
    | some _ => simp only [StateT.run_pure, pure_bind]; exact PubLaSafe.pure hlf
    | none =>
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      exact (PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ => by
        simp only [StateT.run_modify, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf
  · simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
    exact (PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ =>
      (PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ => by
        simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
  · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf

private theorem hooksFSMultiDFBucketPaper_nonRecv_lfWin_la
    (L N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (hs : BucketHState Pt) (hlf : hs.lfWin = false) :
    let hk := mkBucketHk C ℓ Dh encPt encT idOf L Δcka Δbucket qep tL par true
    (∀ ctx P t0 γ σr r, PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false) ((hk.startSend ctx P t0 γ σr r).run hs)) ∧
    (∀ ctx P t0 γ σr Tn, PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false) ((hk.startRecv ctx P t0 γ σr Tn).run hs)) ∧
    (∀ ctx P t0 ssv hdr m pair, PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false) ((hk.fsSend ctx P t0 ssv hdr m pair).run hs)) ∧
    (∀ ctx P vp, PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false) ((hk.reveal ctx P vp).run hs)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ctx P t0 γ σr r
    dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper]
    rcases r with _ | coins
    on_goal 1 =>
      simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
      refine (PubLaSafe.any C ℓ encT idOf N _).bind fun coins _ => ?_
    on_goal 2 => simp only [StateT.run_bind, pure_bind]
    all_goals
      refine (rootFSMultiDFBucketPaper_lfWin_la C ℓ encPt encT idOf N Δbucket qep tL par t0
        (postLeakDFBucket tL ctx) ((dhScheme Dh).send γ coins).2.2 σr hs hlf).bind
        fun ⟨⟨_, _, sid⟩, _⟩ hlf₂ => ?_
      simp only [StateT.run_get, pure_bind, StateT.run_set, StateT.run_pure]
      cases sid with
      | none => exact PubLaSafe.pure hlf₂
      | some _ => dsimp only [regSessOptMultiDFBucket, regSessMultiDFBucket]; split_ifs <;> exact PubLaSafe.pure hlf₂
  · intro ctx P t0 γ σr Tn
    dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper]
    rw [StateT.run_bind, StateT.run_get, pure_bind]
    rcases hs.cache t0 with _ | ⟨tCached, _, _, _⟩
    on_goal 2 =>
      by_cases heq : tCached = Tn
      · simp only [heq, ↓reduceIte, StateT.run_pure]; exact PubLaSafe.pure hlf
      simp only [heq, ↓reduceIte]
    all_goals
      try dsimp only
      split_ifs <;> try (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf)
      simp only [StateT.run_bind, lookupMultiDFBucketF, StateT.run_get, pure_bind]
      cases (hs.fTable t0).lookup ((dhScheme Dh).receive γ Tn).2 with
      | some _ =>
        simp only [StateT.run_pure, pure_bind, StateT.run_set]
        dsimp only [regSessMultiDFBucket]
        split_ifs <;> exact PubLaSafe.pure hlf
      | none =>
        simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
        exact (PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ => by
          simp only [StateT.run_modify, pure_bind, StateT.run_pure, StateT.run_set]
          dsimp only [regSessMultiDFBucket]
          split_ifs <;> exact PubLaSafe.pure hlf
  · intro ctx P t0 ssv hdr m pair
    dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper]
    rcases ssv with _ | sIdx
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · simp only [StateT.run_bind, StateT.run_get, pure_bind]
      split
      on_goal 2 => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      on_goal 1 =>
        simp only [StateT.run_bind, CryptoGames.FSAEAD.corruptSenderQuery]
        refine (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx (.inl (.inl (.inl (.inr ())))) hs).bind ?_
        rintro ⟨_ | _, _⟩ rfl
        · simp only [StateT.run_pure, Bool.not_false, ↓reduceIte]; exact PubLaSafe.pure hlf
        simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      all_goals
        rcases pair with _ | ⟨m₀, m₁⟩
        · simp only [StateT.run_bind, CryptoGames.FSAEAD.transmitQuery]
          refine (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx
            (.inl (.inl (.inl (.inl (.inl (hdr, m)))))) _).bind ?_
          rintro ⟨_ | _, _⟩ rfl <;>
            (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubLaSafe.pure hlf)
        · simp only [StateT.run_bind, CryptoGames.FSAEAD.challengeQuery]
          refine (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx
            (.inl (.inl (.inl (.inl (.inr (hdr, m₀, m₁)))))) _).bind ?_
          rintro ⟨_ | _, _⟩ rfl <;>
            (simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]; exact PubLaSafe.pure hlf)
  · intro ctx P vp
    dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper]
    rcases vp.vS with _ | (_ | sIdx)
    · simp only [pure_bind]; split_ifs <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf)
    · simp only [pure_bind]; split_ifs <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf)
    · simp only [StateT.run_bind, CryptoGames.FSAEAD.corruptSenderQuery]
      refine (pubQuery_bucket_any_eq_hs_la C ℓ encT idOf N sIdx (.inl (.inl (.inl (.inr ())))) hs).bind ?_
      rintro ⟨o, _⟩ rfl
      rcases o with _ | _
      · simp only [StateT.run_pure, pure_bind]; exact PubLaSafe.pure hlf
      · simp only [StateT.run_bind, StateT.run_modify, pure_bind]
        split_ifs <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf)

private theorem implEDFPaperBucketRaw_step_lfWin_la
    (L N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (hk : BucketHooks Pt ℓ)
    (hss_eq : hk.startSend = (mkBucketHk C ℓ Dh encPt encT idOf L Δcka Δbucket qep tL par true).startSend)
    (hfs_eq : hk.fsSend = (mkBucketHk C ℓ Dh encPt encT idOf L Δcka Δbucket qep tL par true).fsSend)
    (hfr_eq : hk.fsRecv = (mkBucketHk C ℓ Dh encPt encT idOf L Δcka Δbucket qep tL par true).fsRecv)
    (hcm_eq : hk.commit = (mkBucketHk C ℓ Dh encPt encT idOf L Δcka Δbucket qep tL par true).commit)
    (hsr_lf : ∀ hs, hs.lfWin = false → ∀ ctx P t0 γ0 σ0 tn0,
      PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false) ((hk.startRecv ctx P t0 γ0 σ0 tn0).run hs))
    (hrv_lf : ∀ hs, hs.lfWin = false → ∀ ctx P vp,
      PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false) ((hk.reveal ctx P vp).run hs))
    (q_in : _) (es : BucketEState Pt ℓ) (hlf : es.h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false)
      ((implEDFPaperBucketRaw hk (2 + Δcka) qep maxForwardJumps (bucketAuthCfgGen Δbucket tL par) q_in).run es) := by
  have hliftH : ∀ {α : Type} (m : HM _ (BucketHState Pt) α) (es₀ : BucketEState Pt ℓ),
      PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false) (m.run es₀.h) →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false) ((liftH m).run es₀) :=
    fun _ _ hm => hm.bind fun ⟨_, _⟩ hh' => PubLaSafe.pure hh'
  have hvSend : ∀ s₁ P vp m pair r (es₀ : BucketEState Pt ℓ), es₀.h.lfWin = false →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false) ((liftH (vSend hk s₁ P vp m pair r)).run es₀) :=
    fun s₁ P vp m pair r es₀ hlf₀ => by
      apply hliftH
      unfold vSend
      dsimp only
      split_ifs
      · simp only [StateT.run_bind, pure_bind, hss_eq]
        refine ((hooksFSMultiDFBucketPaper_nonRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep
          tL par es₀.h hlf₀).1 s₁ P _ _ _ r).bind fun ⟨o, h₁⟩ hlf₁ => ?_
        rcases o with _ | ⟨_, _, _, ss⟩
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁
        · simp only [StateT.run_bind, hfs_eq]
          refine ((hooksFSMultiDFBucketPaper_nonRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep
            tL par h₁ hlf₁).2.2.1 s₁ P _ ss _ m pair).bind fun ⟨res, _⟩ hlf₂ => ?_
          rcases res with _ | ⟨_, _⟩ <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₂)
      · simp only [pure_bind]
        rcases vp.vS with _ | v
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₀
        · simp only [StateT.run_bind, hfs_eq]
          refine ((hooksFSMultiDFBucketPaper_nonRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep
            tL par es₀.h hlf₀).2.2.1 s₁ P _ v _ m pair).bind fun ⟨res, _⟩ hlf₂ => ?_
          rcases res with _ | ⟨_, _⟩ <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₂)
  have hvRecv : ∀ s₁ P vp c rec (es₀ : BucketEState Pt ℓ), es₀.h.lfWin = false →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false) ((liftH (vRecv hk s₁ P vp c rec)).run es₀) :=
    fun s₁ P vp c rec es₀ hlf₀ => by
      apply hliftH
      unfold vRecv
      dsimp only
      split
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₀
      · split
        · cases c.1.2 with
          | none => simp only [StateT.run_pure, pure_bind]; exact PubLaSafe.pure hlf₀
          | some Tn =>
            simp only [StateT.run_bind, pure_bind]
            refine (hsr_lf es₀.h hlf₀ s₁ P c.1.1 vp.γ vp.root Tn).bind fun ⟨o, h₁⟩ hlf₁ => ?_
            rcases o with _ | (_ | ⟨_, _, rs⟩) <;> try (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁)
            simp only [Function.update_self, StateT.run_bind, hfr_eq]
            refine (hooksFSMultiDFBucketPaper_fsRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep
              tL par s₁ P c.1.1 rs c.1 c.2 rec h₁ hlf₁).bind fun ⟨res, _⟩ hlf₂ => ?_
            rcases res with _ | (_ | ⟨_, _, _⟩) <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₂)
        · simp only [pure_bind]
          rcases vp.vR c.1.1 with _ | v
          · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₀
          · simp only [StateT.run_bind, hfr_eq]
            refine (hooksFSMultiDFBucketPaper_fsRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep
              tL par s₁ P c.1.1 v c.1 c.2 rec es₀.h hlf₀).bind fun ⟨res, _⟩ hlf₂ => ?_
            rcases res with _ | (_ | ⟨_, _, _⟩) <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₂)
  have hcommit : ∀ s₁ P old new pos (es₀ : BucketEState Pt ℓ), es₀.h.lfWin = false →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.h.lfWin = false) ((commitE hk s₁ P old new pos).run es₀) :=
    fun s₁ P old new pos es₀ hlf₀ => by
      unfold commitE
      rw [StateT.run_bind]
      refine (hliftH _ es₀ (by
        rw [hcm_eq]; dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper]
        simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₀)).bind ?_
      rintro ⟨o, _⟩ hlf₁
      cases o <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁)
  rcases q_in with n | ((((⟨P, m, r⟩ | q2) | ⟨P, c⟩) | ⟨P, c⟩) | q5) | ⟨P, c, c'⟩
  · change PubLaSafe _ _ _ _ _ _ ((coinsE n).run es)
    unfold coinsE
    rw [StateT.run_lift]
    exact (PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ => PubLaSafe.pure hlf
  · change PubLaSafe _ _ _ _ _ _ ((transmitEBucket _ (2 + Δcka) qep (P, m, r)).run es)
    unfold transmitEBucket
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · cases es.g.epMgmt (2 + Δcka) qep P r.isSome with
      | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | some s₁ =>
        dsimp only
        rw [StateT.run_bind]
        refine (hvSend s₁ P (s₁.st P) m none r es hlf).bind fun ⟨res, _⟩ hlf₁ => ?_
        cases res <;> simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;>
          exact PubLaSafe.pure hlf₁
  · change PubLaSafe _ _ _ _ _ _ ((challEBucket q2).run es)
    unfold challEBucket
    simp only [StateT.run_pure]
    exact PubLaSafe.pure hlf
  · change PubLaSafe _ _ _ _ _ _ ((deliverE _ maxForwardJumps (bucketAuthCfgGen Δbucket tL par) (P, c)).run es)
    unfold deliverE
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · cases es.g.inTransit P.other c with
      | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | some r =>
        dsimp only
        rw [StateT.run_bind]
        refine (hvRecv es.g P (es.g.st P) c (some r) es hlf).bind fun ⟨res, es₁⟩ hlf₁ => ?_
        rcases res with _ | (_ | ⟨st', _, _, _⟩)
        · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf₁
        · dsimp only; split <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;> exact PubLaSafe.pure hlf₁
        · dsimp only
          rw [StateT.run_bind]
          refine (hcommit es.g P (es.g.st P) st' r.pos es₁ hlf₁).bind fun ⟨s1?, _⟩ hlf₂ => ?_
          cases s1? <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;> exact PubLaSafe.pure hlf₂
  · change PubLaSafe _ _ _ _ _ _ ((injectE _ (2 + Δcka) qep (bucketAuthCfgGen Δbucket tL par) (P, c)).run es)
    unfold injectE
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · rw [StateT.run_bind]
      refine (hvRecv es.g P (es.g.st P) c none es hlf).bind fun ⟨res, es₁⟩ hlf₁ => ?_
      rcases res with _ | (_ | ⟨st', t', i', _⟩)
      · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf₁
      · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁
      · dsimp only
        split
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁
        · split
          · rw [StateT.run_bind]
            refine (hcommit es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ es₁ hlf₁).bind fun ⟨s1?, _⟩ hlf₂ => ?_
            cases s1? <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;> exact PubLaSafe.pure hlf₂
          · split <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;> exact PubLaSafe.pure hlf₁
  · change PubLaSafe _ _ _ _ _ _ ((corrEPaperBucket _ q5).run es)
    unfold corrEPaperBucket
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · rw [StateT.run_bind]
      refine (hliftH _ es (hrv_lf es.h hlf es.g q5 (es.g.st q5))).bind fun ⟨res, _⟩ hlf₁ => ?_
      cases res <;> simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;> exact PubLaSafe.pure hlf₁
  · change PubLaSafe _ _ _ _ _ _ ((deliverForgeE _ (2 + Δcka) qep (bucketAuthCfgGen Δbucket tL par) (P, c, c')).run es)
    unfold deliverForgeE
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    split
    · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
    · cases es.g.inTransit P.other c with
      | none => simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
      | some _ =>
        dsimp only
        split
        · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf
        · rw [StateT.run_bind]
          refine (hvRecv es.g P (es.g.st P) c' none es hlf).bind fun ⟨res, es₁⟩ hlf₁ => ?_
          rcases res with _ | (_ | ⟨st', t', i', _⟩)
          · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; exact PubLaSafe.pure hlf₁
          · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁
          · dsimp only
            split
            · simp only [StateT.run_pure]; exact PubLaSafe.pure hlf₁
            · split
              · rw [StateT.run_bind]
                refine (hcommit es.g P (es.g.st P) st' ⟨P.other, t', i'⟩ es₁ hlf₁).bind fun ⟨s1?, _⟩ hlf₂ => ?_
                cases s1? <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;> exact PubLaSafe.pure hlf₂
              · split <;> simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure] <;> exact PubLaSafe.pure hlf₁

private theorem initFSMultiDFBucketPaper_lfWin_la
    (lam : Pt) (L N Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.lfWin = false)
      ((initFSMultiDFBucketPaper L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (EndFS Pt C ℓ encT idOf) lam Δbucket qep tL par).run {}) := by
  unfold initFSMultiDFBucketPaper
  simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
  refine (PubLaSafe.any C ℓ encT idOf N _).bind fun kr _ =>
    (PubLaSafe.any C ℓ encT idOf N _).bind fun _ _ =>
      (rootFSMultiDFBucketPaper_lfWin_la C ℓ encPt encT idOf N Δbucket qep tL par 0 false lam
        ((CryptoGames.Ratchet.rootPRNG C.F encPt).init kr) {} rfl).bind fun ⟨⟨_, _, sid⟩, _⟩ hlf₁ => ?_
  simp only [StateT.run_get, pure_bind, StateT.run_set, StateT.run_pure]
  cases sid with
  | none => exact PubLaSafe.pure hlf₁
  | some _ => dsimp only [regSessOptMultiDFBucket, regSessMultiDFBucket]; split_ifs <;> exact PubLaSafe.pure hlf₁

private theorem simulateQ_bucket_lfWin_la (N : ℕ)
    (impl : QueryImpl (EndDFSpec Pt ℓ) (StateT (BucketEState Pt ℓ × Option ℕ) (OracleComp (PubMultiSpec Pt ℓ))))
    (hstep : ∀ q st, st.1.h.lfWin = false → PubLaSafe C ℓ encT idOf N (fun p => p.2.1.h.lfWin = false) ((impl q).run st))
    (m : EndAdv Pt ℓ) (st : BucketEState Pt ℓ × Option ℕ) (hlf : st.1.h.lfWin = false) :
    PubLaSafe C ℓ encT idOf N (fun p => p.2.1.h.lfWin = false) ((simulateQ impl m).run st) := by
  induction m using OracleComp.inductionOn generalizing st with
  | pure _ => simp only [simulateQ_pure, StateT.run_pure]; exact PubLaSafe.pure hlf
  | query_bind q k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind]
    exact (hstep q st hlf).bind fun ⟨a, st'⟩ hlf' => ih a st' hlf'

theorem redFSAuthDFPaperMultiBucketAny_la_true_zero
    (lam : Pt) (L N Δcka Δbucket qep : ℕ) (mode : Option Bool) (tL : Option ℕ) (par : Bool)
    (A : EndAdv Pt ℓ) :
    ∀ w ∈ support (runPubIdeal C ℓ encT idOf N true
      (match mode with
        | none => redFSAuthDFPaperMultiBucket L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (EndFS Pt C ℓ encT idOf) lam Δcka Δbucket qep true tL par A
        | some gMain => redFSAuthDFPaperMultiBucketMode L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (EndFS Pt C ℓ encT idOf) lam Δcka Δbucket qep gMain true tL par A)
      (fun _ => false) (fun _ => none)), w.1.1 = false := by
  have hstep_all : ∀ (m : Option Bool) (q : (EndDFSpec Pt ℓ).Domain) (st : BucketEState Pt ℓ × Option ℕ),
      st.1.h.lfWin = false →
      PubLaSafe C ℓ encT idOf N (fun p => p.2.1.h.lfWin = false)
        (((match m with
          | none => implEDFPaperBucket (mkBucketHk C ℓ Dh encPt encT idOf L Δcka Δbucket qep tL par true)
              (2 + Δcka) qep maxForwardJumps (bucketAuthCfgGen Δbucket tL par)
          | some gMain => implEDFPaperBucketMode (mkBucketModeHk C ℓ Dh encPt encT idOf L Δcka Δbucket qep gMain tL par true)
              (2 + Δcka) qep maxForwardJumps (bucketAuthCfgGen Δbucket tL par) gMain isHonestHdrFSMultiDFBucket :
          QueryImpl (EndDFSpec Pt ℓ) (StateT (BucketEState Pt ℓ × Option ℕ) (OracleComp (PubMultiSpec Pt ℓ)))) q).run st) := by
    intro m q ⟨es, _⟩ hlf
    cases m with
    | none =>
      unfold implEDFPaperBucket withWinEpDF
      simp only [StateT.run_mk]
      exact (implEDFPaperBucketRaw_step_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par _
        rfl rfl rfl rfl
        (fun hs h => (hooksFSMultiDFBucketPaper_nonRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par hs h).2.1)
        (fun hs h => (hooksFSMultiDFBucketPaper_nonRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par hs h).2.2.2)
        q es hlf).bind fun ⟨_, _⟩ hlf' => PubLaSafe.pure hlf'
    | some gMain =>
      have hraw := implEDFPaperBucketRaw_step_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par
        (mkBucketModeHk C ℓ Dh encPt encT idOf L Δcka Δbucket qep gMain tL par true)
        rfl rfl rfl rfl
        (fun hs h ctx P t0 γ0 σ0 tn0 => by
          dsimp only [mkBucketModeHk, hooksFSMultiDFBucketPaperMode]
          cases gMain
          · exact (hooksFSMultiDFBucketPaper_nonRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par hs h).2.1 ctx P t0 γ0 σ0 tn0
          · simp only [↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
            cases hs.cache t0 with
            | none => split_ifs <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure h)
            | some quad =>
              rcases quad with ⟨Tc, _, _, optIdx⟩
              by_cases hT : Tc = tn0
              · subst hT; cases optIdx <;> (simp only [↓reduceIte, StateT.run_pure]; exact PubLaSafe.pure h)
              · simp only [hT, ↓reduceIte]; split_ifs <;> (simp only [StateT.run_pure]; exact PubLaSafe.pure h))
        (fun hs h ctx P vp => by
          dsimp only [mkBucketModeHk, hooksFSMultiDFBucketPaperMode]
          cases gMain
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · simp only [StateT.run_pure]; exact PubLaSafe.pure h
            · exact (hooksFSMultiDFBucketPaper_nonRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par hs h).2.2.2 ctx P vp
          · exact (hooksFSMultiDFBucketPaper_nonRecv_lfWin_la C ℓ Dh encPt encT idOf L N Δcka Δbucket qep tL par hs h).2.2.2 ctx P vp)
        q es hlf
      unfold implEDFPaperBucketMode withWinEpDFMode
      cases gMain <;>
        (simp only [Bool.false_eq_true, ↓reduceIte, withWinEpDF, StateT.run_mk];
         exact hraw.bind fun ⟨_, _⟩ hlf' => PubLaSafe.pure hlf')
  have hfull : PubLaSafe C ℓ encT idOf N (fun b => b = false)
      (match mode with
        | none => redFSAuthDFPaperMultiBucket L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (EndFS Pt C ℓ encT idOf) lam Δcka Δbucket qep true tL par A
        | some gMain => redFSAuthDFPaperMultiBucketMode L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (EndFS Pt C ℓ encT idOf) lam Δcka Δbucket qep gMain true tL par A) := by
    have hms : (EndFS Pt C ℓ encT idOf).maxSkip = maxForwardJumps := rfl
    cases mode with
    | none =>
      dsimp only [redFSAuthDFPaperMultiBucket, CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketGen,
        engRunDFPaperBucket]
      rw [hms, bind_assoc]
      refine (initFSMultiDFBucketPaper_lfWin_la C ℓ Dh encPt encT idOf lam L N Δbucket qep tL par).bind
        fun ⟨vs, h₁⟩ hlf₁ => ?_
      rcases vs with _ | ⟨vA, vB⟩
      · simp only [pure_bind]; exact PubLaSafe.pure rfl
      · simp only [bind_assoc, pure_bind]
        refine (simulateQ_bucket_lfWin_la C ℓ encT idOf N _ (hstep_all none) A
          ({ g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h₁ }, none) hlf₁).bind ?_
        rintro ⟨_, _⟩ hlf'; simp only [↓reduceIte]; exact PubLaSafe.pure hlf'
    | some gMain =>
      dsimp only [redFSAuthDFPaperMultiBucketMode, CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeGen,
        engRunDFPaperBucketMode]
      rw [hms, bind_assoc]
      refine (initFSMultiDFBucketPaper_lfWin_la C ℓ Dh encPt encT idOf lam L N Δbucket qep tL par).bind
        fun ⟨vs, h₁⟩ hlf₁ => ?_
      rcases vs with _ | ⟨vA, vB⟩
      · simp only [pure_bind]; exact PubLaSafe.pure rfl
      · simp only [bind_assoc, pure_bind]
        refine (simulateQ_bucket_lfWin_la C ℓ encT idOf N _ (hstep_all (some gMain)) A
          ({ g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h₁ }, none) hlf₁).bind ?_
        rintro ⟨_, _⟩ hlf'; simp only [↓reduceIte]; exact PubLaSafe.pure hlf'
  exact fun w hw => (hfull (fun _ => false) (fun _ => none) (fun _ _ h => by simp at h) w hw).1

theorem redFSAuthDFPaperMultiBucketAny_la_false_q_zero
    (lam : Pt) (L N Δcka Δbucket qep : ℕ) (mode : Option Bool) (tL : Option ℕ) (par : Bool)
    (A : EndAdv Pt ℓ) (hq0 : MakesAtMostQueriesDF A 0) :
    ∀ w ∈ support (runPubIdeal C ℓ encT idOf N false
      (match mode with
        | none => redFSAuthDFPaperMultiBucket L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (EndFS Pt C ℓ encT idOf) lam Δcka Δbucket qep false tL par A
        | some gMain => redFSAuthDFPaperMultiBucketMode L (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
            (EndFS Pt C ℓ encT idOf) lam Δcka Δbucket qep gMain false tL par A)
      (fun _ => false) (fun _ => none)), w.1.1 = false := by
  have hq0' : A.IsQueryBoundP (fun x => x.isRight = true) 0 := by
    unfold MakesAtMostQueriesDF at hq0
    convert hq0 using 1; funext x; rcases x with _ | _ <;> rfl
  have hsim : ∀ (impl : QueryImpl (EndDFSpec Pt ℓ) (StateT (BucketEState Pt ℓ × Option ℕ) (OracleComp (PubMultiSpec Pt ℓ)))),
      (∀ (n : ℕ) (es : BucketEState Pt ℓ) rc σ u,
        u ∈ support (runPubIdeal C ℓ encT idOf N false ((impl (.inl n)).run (es, none)) rc σ) → u.1.1.2 = (es, none)) →
      ∀ {α : Type} (oa : OracleComp (EndDFSpec Pt ℓ) α), oa.IsQueryBoundP (fun x => x.isRight = true) 0 →
      ∀ (es : BucketEState Pt ℓ) rc σ z,
        z ∈ support (runPubIdeal C ℓ encT idOf N false ((simulateQ impl oa).run (es, none)) rc σ) →
        z.1.1.2.2 = none := by
    intro impl hCoins α oa
    induction oa using OracleComp.inductionOn with
    | pure _ =>
      intro _ _ _ _ z hz
      simp only [simulateQ_pure, StateT.run_pure, runPubIdeal, support_pure, Set.mem_singleton_iff] at hz
      subst hz; rfl
    | query_bind t _ ih =>
      intro h0 es rc σ z hz
      rw [isQueryBoundP_query_bind_iff] at h0
      rcases t with n | _
      · simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, StateT.run_bind] at hz
        rcases runPubIdeal_bind_support_false _ _ rc σ hz with ⟨u, hu, hzu⟩
        rw [hCoins n es rc σ u hu] at hzu
        exact ih u.1.1.1 (h0.2 u.1.1.1) es u.1.2 u.2 z hzu
      · simp at h0
  have hcoins : ∀ (n : ℕ) (es : BucketEState Pt ℓ) rc σ u,
      u ∈ support (runPubIdeal C ℓ encT idOf N false
        (((match mode with
          | none => implEDFPaperBucket (mkBucketHk C ℓ Dh encPt encT idOf L Δcka Δbucket qep tL par false)
              (2 + Δcka) qep maxForwardJumps (bucketAuthCfgGen Δbucket tL par)
          | some gMain => implEDFPaperBucketMode (mkBucketModeHk C ℓ Dh encPt encT idOf L Δcka Δbucket qep gMain tL par false)
              (2 + Δcka) qep maxForwardJumps (bucketAuthCfgGen Δbucket tL par) gMain isHonestHdrFSMultiDFBucket :
          QueryImpl (EndDFSpec Pt ℓ) (StateT (BucketEState Pt ℓ × Option ℕ) (OracleComp (PubMultiSpec Pt ℓ)))) (.inl n)).run (es, none)) rc σ) →
      u.1.1.2 = (es, none) := by
    intro n es rc σ u hu
    have hnw : (!es.g.win && es.g.win) = false := by cases es.g.win <;> rfl
    rcases mode with _ | (_ | _) <;> (
      simp only [implEDFPaperBucket, implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF,
        Bool.false_eq_true, ↓reduceIte, StateT.run_mk] at hu
      rcases runPubIdeal_bind_support_false _ _ rc σ hu with ⟨v, hv, huv⟩
      rcases runPubIdeal_coinsE_support C ℓ encT idOf N n es rc σ hv with ⟨hve, _, _⟩
      rw [hve] at huv
      simp only [hnw, Bool.false_eq_true, ↓reduceIte, runPubIdeal, simulateQ_pure, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at huv
      subst huv; rfl)
  have hms : (EndFS Pt C ℓ encT idOf).maxSkip = maxForwardJumps := rfl
  intro w hw
  cases mode <;> (
    dsimp only [redFSAuthDFPaperMultiBucket, CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketGen,
      redFSAuthDFPaperMultiBucketMode, CryptoGames.SM.Construction.redFSAuthDFPaperMultiBucketModeGen,
      engRunDFPaperBucket, engRunDFPaperBucketMode] at hw
    rw [hms, bind_assoc] at hw
    rcases runPubIdeal_bind_support_false _ _ (fun _ => false) (fun _ => none) hw with
      ⟨⟨⟨⟨vs, h₀⟩, rc₀⟩, σ₀⟩, _, hw₁⟩
    rcases vs with _ | ⟨vA, vB⟩
    · simp only [pure_bind, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw₁
      subst hw₁; rfl
    · simp only [bind_assoc, pure_bind] at hw₁
      rcases runPubIdeal_bind_support_false _ _ rc₀ σ₀ hw₁ with ⟨z₁, hz₁, hw₂⟩
      have hnone := hsim _ hcoins A hq0' { g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := h₀ } rc₀ σ₀ z₁ hz₁
      simp only [authOutBucket, hnone, Bool.false_eq_true, ↓reduceIte, runPubIdeal, simulateQ_pure,
        StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw₂
      subst hw₂; rfl)

end BucketLaAndQZero

/-! ## 2. Bucket Arithmetic, Coin-Only `startSend`/`startRecv`, & Global/Epoch Invariants -/

section BucketStepsAndInvs

theorem healEpoch_le_of_inStage2BucketGen {Δbucket u : ℕ} {tL : Option ℕ} {par : Bool}
    (hΔb : 2 ≤ Δbucket) (hb : inStage2BucketGen Δbucket tL par u = true) :
    healEpoch tL ≤ u := by
  simp only [inStage2BucketGen, Bool.and_eq_true] at hb
  have h1 := hb.1
  cases tL with
  | none => exact Nat.zero_le _
  | some _ => simp only [healEpoch, lastLeakGuessAdmissible, healedBy, decide_eq_true_eq] at h1 ⊢; omega

theorem block_eq_imp_epoch_eq {q Δbucket : ℕ} {tL : Option ℕ} {par : Bool} {u t sIdx : ℕ}
    (hΔb : 2 ≤ Δbucket) (hb_u : inStage2BucketGen Δbucket tL par u = true)
    (hb_t : inStage2BucketGen Δbucket tL par t = true)
    (hdiv_u : sIdx / q = u - healEpoch tL) (hdiv_t : sIdx / q = t - healEpoch tL) : u = t := by
  have := healEpoch_le_of_inStage2BucketGen hΔb hb_u
  have := healEpoch_le_of_inStage2BucketGen hΔb hb_t
  omega

private theorem sessBlock_div {q b r : ℕ} (hq : 1 ≤ q) (hr : r < q) : (q * b + r) / q = b := by
  have hpos : 0 < q := by omega
  induction b with
  | zero => simpa using Nat.div_eq_of_lt hr
  | succ b ih =>
    have heq : q * (b + 1) + r = (q * b + r) + q := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [heq, Nat.add_div_right _ hpos, ih]

private theorem regSessMultiDFBucket_spec {T RSt K I E : Type} [DecidableEq I]
    {q u : ℕ} {tL : Option ℕ} {ik : I} {hs : FSMultiDFBucketState T RSt K I E}
    (hq : 1 ≤ q) (hlen : (hs.sessions u).length < q) :
    let p := regSessMultiDFBucket (q + 1) tL u ik hs
    p.1 / q = u - healEpoch tL ∧ p.2.cache = hs.cache ∧ p.2.book = hs.book ∧ p.2.lfWin = hs.lfWin ∧
    (p.2.sessions u).length ≤ (hs.sessions u).length + 1 ∧
    (∀ u', u' ≠ u → p.2.sessions u' = hs.sessions u') := by
  dsimp only [regSessMultiDFBucket]
  simp only [Nat.add_sub_cancel]
  split_ifs with hmem
  · exact ⟨sessBlock_div hq (Nat.lt_trans (List.idxOf_lt_length_iff.mpr hmem) hlen),
      rfl, rfl, rfl, Nat.le_succ _, fun _ _ => rfl⟩
  · exact ⟨sessBlock_div hq hlen, rfl, rfl, rfl, by simp [Function.update_self],
      fun u' hu' => Function.update_of_ne hu' _ _⟩

private theorem lookupMultiDFBucketF_coinOnly (N t0 : ℕ) (ik : Pt) (hs : BucketHState Pt) :
    CoinOnly (fun p => p.2.cache = hs.cache ∧ p.2.sessions = hs.sessions ∧
      p.2.book = hs.book ∧ p.2.lfWin = hs.lfWin) C ℓ encT idOf N
      ((lookupMultiDFBucketF (T := Pt) (RSt := BitVec 256) (K := BitVec 256)
        (SS := SS256) (RS := RS256) (M := MsgPub ℓ) (E := CT32) t0 ik).run hs) := by
  unfold lookupMultiDFBucketF
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases (hs.fTable t0).lookup ik with
  | some _ => simpa only [StateT.run_pure] using CoinOnly.pure ⟨rfl, rfl, rfl, rfl⟩
  | none =>
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
    exact (CoinOnly.sampleT C ℓ encT idOf N).bind fun _ _ => by
      simp only [StateT.run_modify, pure_bind, StateT.run_pure]
      exact CoinOnly.pure ⟨rfl, rfl, rfl, rfl⟩

private theorem rootFSMultiDFBucketPaper_coinOnly (N Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t0 : ℕ) (pl : Bool) (ik0 : Pt) (σ0 : BitVec 256) (hs : BucketHState Pt) :
    CoinOnly (fun p =>
      p.2.cache = hs.cache ∧ p.2.sessions = hs.sessions ∧ p.2.book = hs.book ∧ p.2.lfWin = hs.lfWin ∧
      ((pl = false ∧ t0 ≤ qep + 1 ∧ inStage2BucketGen Δbucket tL par t0 = true ∧ p.1.2.2.isSome = true) ∨
       ((pl = true ∨ qep + 1 < t0 ∨ inStage2BucketGen Δbucket tL par t0 = false) ∧ p.1.2.2 = none)))
      C ℓ encT idOf N
      ((rootFSMultiDFBucketPaper (SS := SS256) (RS := RS256) (T := Pt) (M := MsgPub ℓ) (E := CT32)
        (CryptoGames.Ratchet.rootPRNG C.F encPt) Δbucket qep tL par t0 pl ik0 σ0).run hs) := by
  unfold rootFSMultiDFBucketPaper
  by_cases h1 : (pl || decide (qep + 1 < t0)) = true
  · simp only [h1, ↓reduceIte, StateT.run_pure]
    refine CoinOnly.pure ⟨rfl, rfl, rfl, rfl, Or.inr ⟨?_, rfl⟩⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    exact h1.elim Or.inl (fun h => Or.inr (Or.inl h))
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h1
    rcases h1 with ⟨hpl, hle⟩
    by_cases h2 : inStage2BucketGen Δbucket tL par t0 = true
    · simp only [h2, ↓reduceIte]
      split_ifs
      · simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
        exact (CoinOnly.sampleT C ℓ encT idOf N).bind fun _ _ =>
          (CoinOnly.sampleT C ℓ encT idOf N).bind fun _ _ => by
            simpa only [StateT.run_pure] using CoinOnly.pure ⟨rfl, rfl, rfl, rfl, Or.inl ⟨hpl, hle, trivial, rfl⟩⟩
      · simp only [StateT.run_bind]
        exact (lookupMultiDFBucketF_coinOnly C ℓ encT idOf N t0 ik0 hs).bind
          fun ⟨_, _⟩ ⟨hc, hse, hbk, hlf⟩ => by
            simpa only [StateT.run_pure] using CoinOnly.pure ⟨hc, hse, hbk, hlf, Or.inl ⟨hpl, hle, trivial, rfl⟩⟩
    · simp only [Bool.not_eq_true] at h2
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
        exact (CoinOnly.sampleT C ℓ encT idOf N).bind fun _ _ =>
          (CoinOnly.sampleT C ℓ encT idOf N).bind fun _ _ => by
            simpa only [StateT.run_pure] using CoinOnly.pure ⟨rfl, rfl, rfl, rfl, Or.inr ⟨Or.inr (Or.inr trivial), rfl⟩⟩
      · simpa only [StateT.run_pure] using CoinOnly.pure ⟨rfl, rfl, rfl, rfl, Or.inr ⟨Or.inr (Or.inr trivial), rfl⟩⟩

private theorem startSend_bucket_coinOnly
    (q N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (hq : 1 ≤ q) (t_next : ℕ) (P : Party)
    (ctx : EndCtx Pt ℓ) (γ : CryptoGames.CKA.DDH.State (BitVec 256) Pt)
    (σr : BitVec 256) (r : Option (BitVec 256)) (hs : BucketHState Pt)
    (hlen : (hs.sessions t_next).length < q) :
    CoinOnly (fun p =>
      ∃ γ' T' σr' ssv,
        p.1 = some (γ', T', σr', ssv) ∧ p.2.book = hs.book ∧
        (p.2.sessions t_next).length ≤ (hs.sessions t_next).length + 1 ∧
        (∀ u', u' ≠ t_next → p.2.sessions u' = hs.sessions u') ∧
        (∀ u', u' ≠ t_next → p.2.cache u' = hs.cache u') ∧
        ((postLeakDFBucket tL ctx = false ∧ t_next ≤ qep + 1 ∧ inStage2BucketGen Δbucket tL par t_next = true ∧
          ∃ s₀ k, ssv = .inr s₀ ∧ s₀ / q = t_next - healEpoch tL ∧ p.2.cache t_next = some (T', σr', k, some s₀)) ∨
         ((postLeakDFBucket tL ctx = true ∨ qep + 1 < t_next ∨ inStage2BucketGen Δbucket tL par t_next = false) ∧
          (∃ ss, ssv = .inl ss) ∧ ∃ k, p.2.cache t_next = some (T', σr', k, none))))
      C ℓ encT idOf N
      (((mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).startSend
        ctx P t_next γ σr r).run hs) := by
  dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper]
  rcases r with _ | coins
  on_goal 1 =>
    simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
    refine (CoinOnly.sampleT C ℓ encT idOf N).bind fun coins _ => ?_
  on_goal 2 => simp only [StateT.run_bind, pure_bind]
  all_goals
    set cOut := (dhScheme Dh).send γ coins
    refine (rootFSMultiDFBucketPaper_coinOnly C ℓ encPt encT idOf N Δbucket qep tL par
      t_next (postLeakDFBucket tL ctx) cOut.2.2 σr hs).bind
      fun ⟨⟨σ', kVal, sid⟩, hs₁⟩ ⟨hc₁, hse₁, hbk₁, _, hsid⟩ => ?_
    dsimp only at hc₁ hse₁ hbk₁ hsid
    simp only [StateT.run_get, pure_bind, StateT.run_set, StateT.run_pure]
    rcases hsid with ⟨hpl, hle, hbuck, hsome⟩ | ⟨hnot, rfl⟩
    · rcases Option.isSome_iff_exists.mp hsome with ⟨ik, rfl⟩
      rcases regSessMultiDFBucket_spec (q := q) (u := t_next) (tL := tL) (ik := ik) (hs := hs₁) hq
        (hse₁ ▸ hlen) with ⟨hdiv, hc₂, hbk₂, _, hlen₂, hse₂⟩
      dsimp only [regSessOptMultiDFBucket]
      exact CoinOnly.pure ⟨cOut.1, cOut.2.1, σ', .inr (regSessMultiDFBucket (q + 1) tL t_next ik hs₁).1,
        rfl, hbk₂.trans hbk₁, hse₁ ▸ hlen₂, fun u' hu' => (hse₂ u' hu').trans (congrFun hse₁ u'),
        fun u' hu' => by simp [Function.update_of_ne hu', hc₂, hc₁],
        Or.inl ⟨hpl, hle, hbuck, _, kVal, rfl, hdiv, by simp⟩⟩
    · dsimp only [regSessOptMultiDFBucket]
      exact CoinOnly.pure ⟨cOut.1, cOut.2.1, σ', .inl _, rfl, hbk₁, by rw [hse₁]; exact Nat.le_succ _,
        fun u' _ => congrFun hse₁ u', fun u' hu' => by simp [Function.update_of_ne hu', hc₁],
        Or.inr ⟨hnot, ⟨_, rfl⟩, kVal, by simp⟩⟩

private abbrev StartRecvPost {ℓ : ℕ} (q Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t_recv : ℕ) (ctx : EndCtx Pt ℓ) (Tn : Pt) (hs : BucketHState Pt)
    (p : Option (Option (CryptoGames.CKA.DDH.State (BitVec 256) Pt × BitVec 256 × (RS256 ⊕ ℕ))) ×
      BucketHState Pt) : Prop :=
  p.2.cache = hs.cache ∧ p.2.book = hs.book ∧
  (p.2.sessions t_recv).length ≤ (hs.sessions t_recv).length + 1 ∧
  (∀ u', u' ≠ t_recv → p.2.sessions u' = hs.sessions u') ∧
  (p.1 = none ∨ p.1 = some none ∨
    ∃ γ' σr' rsv, p.1 = some (some (γ', σr', rsv)) ∧
      ((∃ σc k optIdx, hs.cache t_recv = some (Tn, σc, k, optIdx) ∧
          ((optIdx = none ∧ ∃ rs, rsv = .inl rs) ∨ (∃ s₀, optIdx = some s₀ ∧ rsv = .inr s₀))) ∨
       ((∀ σc k optIdx, hs.cache t_recv ≠ some (Tn, σc, k, optIdx)) ∧
          t_recv ≤ qep + 1 ∧ inStage2BucketGen Δbucket tL par t_recv = true ∧
          ((postLeakDFBucket tL ctx = true ∧ ∃ rs, rsv = .inl rs) ∨
           (postLeakDFBucket tL ctx = false ∧ ∃ sIdx, rsv = .inr sIdx ∧ sIdx / q = t_recv - healEpoch tL)))))

private theorem startRecv_bucketAny_coinOnly
    (q N Δcka Δbucket qep : ℕ) (mode : Option Bool) (tL : Option ℕ) (par : Bool)
    (hq : 1 ≤ q) (t_recv : ℕ) (P : Party) (ctx : EndCtx Pt ℓ)
    (γ : CryptoGames.CKA.DDH.State (BitVec 256) Pt) (σr : BitVec 256) (Tn : Pt)
    (hs : BucketHState Pt) (hlen : (hs.sessions t_recv).length < q) :
    CoinOnly (StartRecvPost q Δbucket qep tL par t_recv ctx Tn hs) C ℓ encT idOf N
      (((hkOfMode C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep mode tL par false).startRecv
        ctx P t_recv γ σr Tn).run hs) := by
  have hplain : CoinOnly (StartRecvPost q Δbucket qep tL par t_recv ctx Tn hs) C ℓ encT idOf N
      (((mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).startRecv
        ctx P t_recv γ σr Tn).run hs) := by
    dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rcases hct : hs.cache t_recv with _ | ⟨Tc, σc, kVal, optIdx⟩
    on_goal 1 =>
      have hne_c : ∀ (σc k : BitVec 256) (optIdx : Option ℕ),
          (none : Option (Pt × BitVec 256 × BitVec 256 × Option ℕ)) ≠ some (Tn, σc, k, optIdx) :=
        fun _ _ _ h => nomatch h
    on_goal 2 =>
      by_cases hT : Tc = Tn
      · subst hT
        simp only [↓reduceIte, StateT.run_pure]
        cases optIdx with
        | none => exact CoinOnly.pure ⟨rfl, rfl, Nat.le_succ _, fun _ _ => rfl,
            Or.inr (Or.inr ⟨_, σc, _, rfl, Or.inl ⟨σc, kVal, none, hct, Or.inl ⟨rfl, _, rfl⟩⟩⟩)⟩
        | some s₀ => exact CoinOnly.pure ⟨rfl, rfl, Nat.le_succ _, fun _ _ => rfl,
            Or.inr (Or.inr ⟨_, σc, _, rfl, Or.inl ⟨σc, kVal, some s₀, hct, Or.inr ⟨s₀, rfl, rfl⟩⟩⟩)⟩
      simp only [hT, ↓reduceIte]
      have hne_c : ∀ σc' k' optIdx', some (Tc, σc, kVal, optIdx) ≠ some (Tn, σc', k', optIdx') :=
        fun _ _ _ h => hT (by injection h with hq; exact (Prod.mk.inj hq).1)
    all_goals
      try dsimp only
      by_cases hcond : (!(decide (qep + 1 < t_recv)) && inStage2BucketGen Δbucket tL par t_recv) = true
      · simp only [hcond, ↓reduceIte]
        have ⟨hle, hbuck⟩ : t_recv ≤ qep + 1 ∧ inStage2BucketGen Δbucket tL par t_recv = true := by
          simpa [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] using hcond
        split_ifs with htH hpl
        · simp only [StateT.run_pure]; exact CoinOnly.pure ⟨rfl, rfl, Nat.le_succ _, fun _ _ => rfl, Or.inl rfl⟩
        · simp only [StateT.run_pure]
          exact CoinOnly.pure ⟨rfl, rfl, Nat.le_succ _, fun _ _ => rfl,
            Or.inr (Or.inr ⟨_, _, _, rfl, Or.inr ⟨fun σc k opt h => hne_c σc k opt (hct ▸ h), hle, hbuck, Or.inl ⟨hpl, _, rfl⟩⟩⟩)⟩
        · simp only [Bool.not_eq_true] at hpl
          simp only [StateT.run_bind]
          set kk := (dhScheme Dh).receive γ Tn
          refine (lookupMultiDFBucketF_coinOnly C ℓ encT idOf N t_recv kk.2 hs).bind
            fun ⟨_, hs₁⟩ ⟨hc₁, hse₁, hbk₁, _⟩ => ?_
          simp only [StateT.run_get, pure_bind, StateT.run_set, StateT.run_pure]
          rcases regSessMultiDFBucket_spec (q := q) (u := t_recv) (tL := tL) (ik := kk.2) (hs := hs₁) hq
            (hse₁ ▸ hlen) with ⟨hdiv, hc₂, hbk₂, _, hlen₂, hse₂⟩
          exact CoinOnly.pure ⟨hc₂.trans hc₁, hbk₂.trans hbk₁, hse₁ ▸ hlen₂,
            fun u' hu' => (hse₂ u' hu').trans (congrFun hse₁ u'),
            Or.inr (Or.inr ⟨_, _, _, rfl, Or.inr ⟨fun σc k opt h => hne_c σc k opt (hct ▸ h), hle, hbuck, Or.inr ⟨hpl, _, rfl, hdiv⟩⟩⟩)⟩
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_pure]
        exact CoinOnly.pure ⟨rfl, rfl, Nat.le_succ _, fun _ _ => rfl, Or.inr (Or.inl rfl)⟩
  rcases mode with _ | (_ | _)
  · exact hplain
  · exact hplain
  · dsimp only [hkOfMode, mkBucketModeHk, hooksFSMultiDFBucketPaperMode]
    simp only [↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind]
    cases hct : hs.cache t_recv with
    | none =>
      split_ifs <;> simpa only [StateT.run_pure] using
        CoinOnly.pure ⟨rfl, rfl, Nat.le_succ _, fun _ _ => rfl, by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)⟩
    | some quad =>
      rcases quad with ⟨Tc, σc, kVal, optIdx⟩
      by_cases hT : Tc = Tn
      · subst hT
        simp only [↓reduceIte, StateT.run_pure]
        cases optIdx with
        | none => exact CoinOnly.pure ⟨rfl, rfl, Nat.le_succ _, fun _ _ => rfl,
            Or.inr (Or.inr ⟨_, σc, _, rfl, Or.inl ⟨σc, kVal, none, hct, Or.inl ⟨rfl, _, rfl⟩⟩⟩)⟩
        | some s₀ => exact CoinOnly.pure ⟨rfl, rfl, Nat.le_succ _, fun _ _ => rfl,
            Or.inr (Or.inr ⟨_, σc, _, rfl, Or.inl ⟨σc, kVal, some s₀, hct, Or.inr ⟨s₀, rfl, rfl⟩⟩⟩)⟩
      · simp only [hT, ↓reduceIte]
        split_ifs <;> simpa only [StateT.run_pure] using
          CoinOnly.pure ⟨rfl, rfl, Nat.le_succ _, fun _ _ => rfl, by first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)⟩

@[expose] def IsTargetEpoch (Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t : ℕ) : Prop :=
  inStage2BucketGen Δbucket tL par t = true ∧ lastLeakGuessAdmissible (2 + Δcka) tL t = true ∧ t ≤ qep + 1

@[expose] def EpochBad {St Msg C : Type} (tL : Option ℕ) (t : ℕ) (g : GameState St Msg C) : Prop :=
  ∃ lk ∈ g.leaks, ltOpt tL lk = true ∧ lk < t

private theorem EpochBad.of_sub_leaks {St₁ St₂ Msg C₁ C₂ : Type}
    {tL : Option ℕ} {t : ℕ} {g₁ : GameState St₁ Msg C₁} {g₂ : GameState St₂ Msg C₂}
    (h : EpochBad tL t g₁) (hsub : ∀ lk ∈ g₁.leaks, lk ∈ g₂.leaks) : EpochBad tL t g₂ :=
  let ⟨lk, hlk, hlt, hlt_t⟩ := h; ⟨lk, hsub lk hlk, hlt, hlt_t⟩

@[expose] def EpochCompEntry {ℓ : ℕ} (q : ℕ) (tL : Option ℕ) (t : ℕ) (es : BucketEState Pt ℓ) : Prop :=
  t ≤ es.g.epoch (Party.senderOf t) ∧ (∃ cur, es.g.tL = some cur ∧ t ≤ cur) ∧
  (∀ r ∈ es.g.trans, r.pos.epoch = t → r.pos ∈ es.g.comp) ∧
  (∀ P sIdx, sIdx / q = t - healEpoch tL → (es.g.st P).vS ≠ some (.inr sIdx)) ∧
  (∀ P sIdx, (es.g.st P).vR t ≠ some (.inr sIdx)) ∧
  (∀ Tc σc k optIdx, es.h.cache t = some (Tc, σc, k, optIdx) → optIdx = none)

@[expose] def EpochPre {ℓ : ℕ} (q : ℕ) (tL : Option ℕ) (t : ℕ)
    (es : BucketEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  (∀ P, es.g.epoch P < t) ∧ (∀ cur, es.g.tL = some cur → cur < t) ∧
  postLeakDFBucket tL es.g = false ∧ (∀ P, (es.g.st P).vR t = none) ∧
  (∀ P sIdx, sIdx / q = t - healEpoch tL → (es.g.st P).vS ≠ some (.inr sIdx)) ∧
  es.h.cache t = none ∧
  (∀ sIdx st, sIdx / q = t - healEpoch tL → σ sIdx = some st → IdleSessInv st)

@[expose] def EpochIdealAt {ℓ : ℕ} (q Δcka : ℕ) (tL : Option ℕ) (t s₀ : ℕ)
    (es : BucketEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  s₀ / q = t - healEpoch tL ∧ t ≤ es.g.epoch (Party.senderOf t) ∧
  (∀ r ∈ es.g.trans, r.pos.epoch = t → r.ct.2.1 = r.pos.idx) ∧
  (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).vS = some (.inr s₀)) ∧
  (∀ P sIdx, sIdx / q = t - healEpoch tL → (es.g.st P).vS = some (.inr sIdx) →
    P = Party.senderOf t ∧ sIdx = s₀ ∧
    ((Party.senderOf t).sendsIn (es.g.epoch (Party.senderOf t)) = true →
      es.g.epoch (Party.senderOf t) = t ∧
      ((σ s₀ = none ∧ es.g.idx (Party.senderOf t) = 0) ∨
        ∃ st, σ s₀ = some st ∧ st.1.lastSentIdx = es.g.idx (Party.senderOf t)))) ∧
  (∀ sIdx st, sIdx / q = t - healEpoch tL → sIdx ≠ s₀ → σ sIdx = some st → IdleSessInv st) ∧
  (σ s₀ = none → ∀ r ∈ es.g.trans, r.pos.epoch ≠ t) ∧
  (∀ st, σ s₀ = some st → SessStInv Δcka t es.g st) ∧
  (∀ P v, (es.g.st P).vR t = some v → v = .inr s₀) ∧
  (t ≤ es.g.epoch (Party.receiverOf t) → (es.g.st (Party.receiverOf t)).vR t = some (.inr s₀)) ∧
  (0 < t → ∃ Tc σc k, es.h.cache t = some (Tc, σc, k, some s₀) ∧
    (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).curCkaMsg = some Tc) ∧
    (∀ r ∈ es.g.trans, r.pos.epoch = t → r.ct.1.2 = some Tc))

@[expose] def EpochIdeal {ℓ : ℕ} (q Δcka : ℕ) (tL : Option ℕ) (t : ℕ)
    (es : BucketEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  ∃ s₀, EpochIdealAt q Δcka tL t s₀ es σ

@[expose] def EpochInv {ℓ : ℕ} (q Δcka : ℕ) (tL : Option ℕ) (t : ℕ)
    (es : BucketEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  EpochBad tL t es.g ∨ EpochCompEntry q tL t es ∨ EpochPre q tL t es σ ∨ EpochIdeal q Δcka tL t es σ

private theorem EpochIdealAt.congr_block {ℓ : ℕ} {q Δcka : ℕ} {tL : Option ℕ} {t s₀ : ℕ}
    {es : BucketEState Pt ℓ} {hs' : BucketHState Pt} {σ σ' : ℕ → Option (IdealHSt Pt ℓ)}
    (h : EpochIdealAt q Δcka tL t s₀ es σ) (hc : hs'.cache t = es.h.cache t)
    (hσ : ∀ sIdx, sIdx / q = t - healEpoch tL → σ' sIdx = σ sIdx) :
    EpochIdealAt q Δcka tL t s₀ { es with h := hs' } σ' := by
  rcases h with ⟨hdiv, hep, hct_idx, hvS_eq, hvS_all, hunused, hnone_tr, hsome, hvR, hvR_ge, hpin⟩
  have hs₀_eq : σ' s₀ = σ s₀ := hσ s₀ hdiv
  exact ⟨hdiv, hep, hct_idx, hvS_eq,
    fun P sIdx hblk hvS => let ⟨hP, hsIdx, hsends⟩ := hvS_all P sIdx hblk hvS; ⟨hP, hsIdx, hs₀_eq ▸ hsends⟩,
    fun sIdx st hblk hne hst => hunused sIdx st hblk hne ((hσ sIdx hblk) ▸ hst),
    hs₀_eq ▸ hnone_tr, hs₀_eq ▸ hsome, hvR, hvR_ge, fun hpos => by simpa only [hc] using hpin hpos⟩

private theorem EpochInv.congr_block {ℓ : ℕ} {q Δcka : ℕ} {tL : Option ℕ} {t : ℕ}
    {es : BucketEState Pt ℓ} {hs' : BucketHState Pt} {σ σ' : ℕ → Option (IdealHSt Pt ℓ)}
    (h : EpochInv q Δcka tL t es σ) (hc : hs'.cache t = es.h.cache t)
    (hσ : ∀ sIdx, sIdx / q = t - healEpoch tL → σ' sIdx = σ sIdx) :
    EpochInv q Δcka tL t { es with h := hs' } σ' := by
  rcases h with hbad | hcomp | hpre | ⟨s₀, hidl⟩
  · exact Or.inl hbad
  · exact Or.inr (Or.inl ⟨hcomp.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2.1, hcomp.2.2.2.2.1,
      by simpa only [hc] using hcomp.2.2.2.2.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1,
      hc.trans hpre.2.2.2.2.2.1, fun sIdx st hblk hst => hpre.2.2.2.2.2.2 sIdx st hblk ((hσ sIdx hblk) ▸ hst)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨s₀, hidl.congr_block hc hσ⟩))

private theorem healedBy_iff_postLeakDFBucket_false {St Msg C : Type} {Δcka t : ℕ}
    {tL : Option ℕ} {g : GameState St Msg C}
    (hadm : lastLeakGuessAdmissible (2 + Δcka) tL t = true)
    (htL_mem : ∀ cur, g.tL = some cur → cur ∈ g.leaks) (hnot_bad : ¬ EpochBad tL t g) :
    healedBy g.tL (2 + Δcka) t = true ↔ postLeakDFBucket tL g = false := by
  unfold postLeakDFBucket
  cases hcur : g.tL with
  | none => simp [healedBy]
  | some cur =>
    dsimp only
    constructor
    · intro hheal
      by_contra hlt_ne
      simp only [Bool.not_eq_false] at hlt_ne
      simp only [healedBy, decide_eq_true_eq] at hheal
      exact hnot_bad ⟨cur, htL_mem cur hcur, hlt_ne, by omega⟩
    · intro hlt_f
      cases tL with
      | none => simp [ltOpt] at hlt_f
      | some _ =>
        simp only [ltOpt, decide_eq_false_iff_not, not_lt] at hlt_f
        simp only [lastLeakGuessAdmissible, healedBy, decide_eq_true_eq] at hadm ⊢
        omega

structure GlobalBucketWF {ℓ : ℕ} (q Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (rem : ℕ)
    (es : BucketEState Pt ℓ) : Prop where
  habort : es.abort = false
  hwin : es.g.win = false
  hid : ∀ P, (es.g.st P).id = P
  htcur : ∀ P, (es.g.st P).tcur = es.g.epoch P
  htL_mem : ∀ cur, es.g.tL = some cur → cur ∈ es.g.leaks
  hsess_zero : ∀ ik ∈ es.h.sessions 0, inStage2BucketGen Δbucket tL par 0 = true ∧ (es.h.sessions 0).length = 1
  hsess_pos : ∀ u, 1 ≤ u → (es.h.sessions u).length + rem ≤ q
  hcache_blk : ∀ u Tc σc k sIdx, es.h.cache u = some (Tc, σc, k, some sIdx) →
    1 ≤ u ∧ inStage2BucketGen Δbucket tL par u = true ∧ u ≤ qep + 1 ∧ sIdx / q = u - healEpoch tL
  hvR_blk : ∀ P u sIdx, (es.g.st P).vR u = some (.inr sIdx) →
    inStage2BucketGen Δbucket tL par u = true ∧ u ≤ qep + 1 ∧ sIdx / q = u - healEpoch tL
  hvS_blk : ∀ P sIdx, (es.g.st P).vS = some (.inr sIdx) →
    ∃ u, u ≤ es.g.epoch P ∧ (P.sendsIn (es.g.epoch P) = true → u = es.g.epoch P) ∧
      P = Party.senderOf u ∧ inStage2BucketGen Δbucket tL par u = true ∧ u ≤ qep + 1 ∧ sIdx / q = u - healEpoch tL
  htrans_wf : ∀ r ∈ es.g.trans,
    r.pos.epoch = r.ct.1.1 ∧ r.pos.sender = Party.senderOf r.pos.epoch ∧
    r.pos.epoch ≤ es.g.epoch r.pos.sender ∧ (r.pos.epoch = es.g.epoch r.pos.sender → r.pos.idx ≤ es.g.idx r.pos.sender)

private theorem GlobalBucketWF.mono_rem {ℓ q Δbucket qep rem₁ rem₂ : ℕ} {tL : Option ℕ} {par : Bool}
    {es : BucketEState Pt ℓ} (h : GlobalBucketWF q Δbucket qep tL par rem₂ es) (hle : rem₁ ≤ rem₂) :
    GlobalBucketWF q Δbucket qep tL par rem₁ es :=
  { h with hsess_pos := fun u hu => by have := h.hsess_pos u hu; omega }

private theorem GlobalBucketWF.of_h_eq {ℓ q Δbucket qep rem : ℕ} {tL : Option ℕ} {par : Bool}
    {es : BucketEState Pt ℓ} {hs₁ hs₂ : BucketHState Pt}
    (h : GlobalBucketWF q Δbucket qep tL par rem { es with h := hs₁ })
    (hc : hs₂.cache = hs₁.cache) (hse : hs₂.sessions = hs₁.sessions) :
    GlobalBucketWF q Δbucket qep tL par rem { es with h := hs₂ } :=
  { h with
    hsess_zero := hse ▸ h.hsess_zero
    hsess_pos := fun u hu => hse ▸ h.hsess_pos u hu
    hcache_blk := fun u Tc σc k idx h1 => h.hcache_blk u Tc σc k idx (hc ▸ h1) }

@[expose] def BucketWon {ℓ : ℕ} (Δcka : ℕ) (tL : Option ℕ) (es : BucketEState Pt ℓ) (winEp : Option ℕ) : Prop :=
  es.g.win = true ∧ ∀ tWin, winEp = some tWin → lastLeakGuessAdmissible (2 + Δcka) tL tWin = false ∨ EpochBad tL tWin es.g

@[expose] def BucketActive {ℓ : ℕ} (q Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (rem : ℕ)
    (st : BucketEState Pt ℓ × Option ℕ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  st.2 = none ∧ GlobalBucketWF q Δbucket qep tL par rem st.1 ∧
  (∀ t, IsTargetEpoch Δcka Δbucket qep tL par t → EpochInv q Δcka tL t st.1 σ)

@[expose] def BucketInv {ℓ : ℕ} (q Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (rem : ℕ)
    (st : BucketEState Pt ℓ × Option ℕ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  st.1.abort = true ∨ BucketWon Δcka tL st.1 st.2 ∨ BucketActive q Δcka Δbucket qep tL par rem st σ

theorem authOutBucket_eq_false_of_bucketInv {ℓ : ℕ} {q Δcka Δbucket qep : ℕ} {tL : Option ℕ} {par : Bool} {rem : ℕ}
    {st : BucketEState Pt ℓ × Option ℕ} {σ : ℕ → Option (IdealHSt Pt ℓ)}
    (hinv : BucketInv q Δcka Δbucket qep tL par rem st σ) :
    authOutBucket (2 + Δcka) tL st = false := by
  rcases st with ⟨es, winEp⟩
  dsimp only [BucketInv, BucketWon, BucketActive] at hinv
  rcases hinv with hab | ⟨_, hbad_win⟩ | ⟨rfl, _, _⟩
  · cases winEp <;> simp [authOutBucket, authOut, hab]
  · cases winEp with
    | none => rfl
    | some tWin =>
      rcases hbad_win tWin rfl with hadm_f | ⟨lk, hlk_mem, hlt, hlt_t⟩
      · simp [authOutBucket, authOut, authLosingConditionsAvoided, hadm_f]
      · have hall_f : (es.g.leaks.all fun l => !(ltOpt tL l && decide (l < tWin))) = false :=
          Bool.eq_false_iff.mpr fun hall => by
            have := List.all_eq_true.mp hall lk hlk_mem; simp [hlt, hlt_t] at this
        simp only [authOutBucket, authOut, authLosingConditionsAvoided, hall_f, Bool.and_false, Bool.false_and]
  · rfl

theorem initFSMultiDFBucketPaper_bucketInv
    (lam : Pt) (q N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (hq : 1 ≤ q) (hΔb : 2 ≤ Δbucket) :
    CoinOnly (fun p =>
      ∀ vA vB, p.1 = some (vA, vB) →
        BucketInv q Δcka Δbucket qep tL par q
          ({ g := { st := fun P => match P with | .A => vA | .B => vB, b := false }, h := p.2 }, none)
          (fun _ => (none : Option (IdealHSt Pt ℓ))))
      C ℓ encT idOf N
      ((initFSMultiDFBucketPaper (q + 1) (dhScheme Dh) (CryptoGames.Ratchet.rootPRNG C.F encPt)
        (EndFS Pt C ℓ encT idOf) lam Δbucket qep tL par).run {}) := by
  unfold initFSMultiDFBucketPaper
  simp only [StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind]
  refine (CoinOnly.sampleT C ℓ encT idOf N).bind fun kr _ =>
    (CoinOnly.sampleT C ℓ encT idOf N).bind fun _ _ =>
      (rootFSMultiDFBucketPaper_coinOnly C ℓ encPt encT idOf N Δbucket qep tL par 0 false lam
        ((CryptoGames.Ratchet.rootPRNG C.F encPt).init kr) {}).bind
        fun ⟨⟨_, _, sid⟩, hs₁⟩ ⟨hc₁, hse₁, _, _, hsid⟩ => ?_
  have hs1_s : ∀ u, hs₁.sessions u = [] := congrFun hse₁
  have hs1_c : ∀ u, hs₁.cache u = none := congrFun hc₁
  simp only [StateT.run_get, pure_bind, StateT.run_set, StateT.run_pure]
  rcases hsid with ⟨_, _, hbuck0, hsome⟩ | ⟨hnot0, rfl⟩
  · rcases Option.isSome_iff_exists.mp hsome with ⟨ik, rfl⟩
    have htH0 : healEpoch tL = 0 := Nat.eq_zero_of_le_zero (healEpoch_le_of_inStage2BucketGen hΔb hbuck0)
    have hdiv0 : 0 / q = 0 := Nat.div_eq_of_lt (by omega)
    dsimp only [regSessOptMultiDFBucket, regSessMultiDFBucket]
    simp only [hs1_s, List.not_mem_nil, ↓reduceIte, List.length_nil, Nat.add_zero, htH0, Nat.sub_self, Nat.mul_zero]
    refine CoinOnly.pure fun vA vB hv => ?_
    injection hv with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    refine Or.inr (Or.inr ⟨rfl,
      { habort := rfl, hwin := rfl, hid := fun P => by cases P <;> rfl, htcur := fun P => by cases P <;> rfl,
        htL_mem := fun _ h => by simp at h, hsess_zero := fun _ _ => ⟨hbuck0, rfl⟩,
        hsess_pos := fun u hu => by simp [Function.update_of_ne (show u ≠ 0 by omega), hs1_s],
        hcache_blk := fun _ _ _ _ _ h => by simp [hs1_c] at h,
        hvR_blk := fun P _ _ hvR => by cases P <;> simp at hvR; rcases hvR with ⟨rfl, rfl⟩; exact ⟨hbuck0, Nat.zero_le _, by rw [hdiv0, htH0]⟩,
        hvS_blk := fun P _ hvS => by cases P <;> simp at hvS; subst hvS; exact ⟨0, le_rfl, fun _ => rfl, rfl, hbuck0, Nat.zero_le _, by rw [hdiv0, htH0]⟩,
        htrans_wf := fun _ h => by simp at h }, fun t ht => ?_⟩)
    by_cases ht0 : t = 0
    · subst ht0
      exact Or.inr (Or.inr (Or.inr ⟨0, by rw [hdiv0, htH0], le_rfl, fun _ h => by simp at h, fun _ => rfl,
        fun P _ _ hvS => by cases P <;> simp at hvS; subst hvS; exact ⟨rfl, rfl, fun _ => ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩,
        fun _ _ _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ h => by simp at h,
        fun P _ hvR => by cases P <;> simp at hvR; exact hvR.symm, fun _ => rfl, fun h => by omega⟩))
    · have hpos : 0 < t := Nat.pos_of_ne_zero ht0
      exact Or.inr (Or.inr (Or.inl ⟨fun _ => hpos, fun _ h => by simp at h, rfl, fun P => by cases P <;> simp [Nat.ne_of_gt hpos],
        fun P _ hblk hvS => by cases P <;> simp at hvS; subst hvS; rw [hdiv0, htH0, Nat.sub_zero] at hblk; omega,
        by simp [hs1_c], fun _ _ _ h => by simp at h⟩))
  · dsimp only [regSessOptMultiDFBucket]
    refine CoinOnly.pure fun vA vB hv => ?_
    injection hv with hpair
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    refine Or.inr (Or.inr ⟨rfl,
      { habort := rfl, hwin := rfl, hid := fun P => by cases P <;> rfl, htcur := fun P => by cases P <;> rfl,
        htL_mem := fun _ h => by simp at h, hsess_zero := fun _ h => by simp [hs1_s] at h,
        hsess_pos := fun _ _ => by simp [hs1_s], hcache_blk := fun _ _ _ _ _ h => by simp [hs1_c] at h,
        hvR_blk := fun P _ _ hvR => by cases P <;> simp at hvR, hvS_blk := fun P _ hvS => by cases P <;> simp at hvS,
        htrans_wf := fun _ h => by simp at h }, fun t ht => ?_⟩)
    have hpos : 0 < t := by
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · rcases hnot0 with hpl | hgt | hfb <;> [cases hpl; omega; (rw [ht.1] at hfb; cases hfb)]
      · exact hpos
    exact Or.inr (Or.inr (Or.inl ⟨fun _ => hpos, fun _ h => by simp at h, rfl, fun P => by cases P <;> simp [Nat.ne_of_gt hpos],
      fun P _ _ hvS => by cases P <;> simp at hvS, by simp [hs1_c], fun _ _ _ h => by simp at h⟩))

end BucketStepsAndInvs

/-! ## 3. Bucket Hook Step Lemmas (`fsSend`, `fsRecv`, `corruptSender`) -/

section BucketHookSteps

private theorem liftBucket_tr {Sig K I β : Type} (N sIdx : ℕ) (hdr : Header Pt) (pm : MsgPub ℓ)
    (hs : FSMultiDFBucketState Pt Sig K I CT32)
    (k : Option CT32 × FSMultiDFBucketState Pt Sig K I CT32 → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) (w : _)
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMultiDFBucket sIdx (CryptoGames.FSAEAD.transmitQuery hdr pm)).run hs >>= k) rc σ)) :
    ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false
        (.inl (.inl (.inl (.inl (.inl ((hdr, pm.1), pm.2))))))).run (σ sIdx)),
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1, hs)) rc (Function.update σ sIdx u.2)) :=
  runPubIdeal_query_bind_tr C ℓ encT idOf N sIdx hdr pm hs k rc σ (by erw [← liftFSMultiDFBucket_run_query_eq]; exact hw)

private theorem liftBucket_cs {Sig K I β : Type} (N sIdx : ℕ)
    (hs : FSMultiDFBucketState Pt Sig K I CT32)
    (k : Option SS256 × FSMultiDFBucketState Pt Sig K I CT32 → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) (w : _)
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMultiDFBucket sIdx CryptoGames.FSAEAD.corruptSenderQuery).run hs >>= k) rc σ)) :
    ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inl (.inl (.inl (.inr ()))))).run (σ sIdx)),
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1, hs)) rc (Function.update σ sIdx u.2)) :=
  runPubIdeal_query_bind_cs C ℓ encT idOf N sIdx hs k rc σ (by erw [← liftFSMultiDFBucket_run_query_eq]; exact hw)

private theorem liftBucket_dl {Sig K I β : Type} (N sIdx : ℕ) (hdr : Header Pt) (e : CT32)
    (hs : FSMultiDFBucketState Pt Sig K I CT32)
    (k : Option (ReceiveResult (MsgPub ℓ)) × FSMultiDFBucketState Pt Sig K I CT32 → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) (w : _)
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMultiDFBucket sIdx (CryptoGames.FSAEAD.deliverQuery hdr e)).run hs >>= k) rc σ)) :
    (lPubOf protoSignalCodec e.2 = none ∧ w ∈ support (runPubIdeal C ℓ encT idOf N false (k (none, hs)) rc σ)) ∨
    ∃ p, lPubOf protoSignalCodec e.2 = some p ∧
      ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inl (.inr ((hdr, p), e)))).run (σ sIdx)),
        w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1.map (withPub p), hs)) rc (Function.update σ sIdx u.2)) :=
  runPubIdeal_query_bind_dl C ℓ encT idOf N sIdx hdr e hs k rc σ (by erw [← liftFSMultiDFBucket_run_query_eq]; exact hw)

private theorem liftBucket_ij {Sig K I β : Type} (N sIdx : ℕ) (hdr : Header Pt) (e : CT32)
    (hs : FSMultiDFBucketState Pt Sig K I CT32)
    (k : Option (ReceiveResult (MsgPub ℓ)) × FSMultiDFBucketState Pt Sig K I CT32 → OracleComp (PubMultiSpec Pt ℓ) β)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ)) (w : _)
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMultiDFBucket sIdx (CryptoGames.FSAEAD.injectQuery hdr e)).run hs >>= k) rc σ)) :
    (lPubOf protoSignalCodec e.2 = none ∧
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k (if rc sIdx then none else some .rejected, hs)) rc σ)) ∨
    ∃ p, lPubOf protoSignalCodec e.2 = some p ∧
      ∃ u ∈ support ((idealLazyImpl C ℓ encT idOf N false (.inr ((hdr, p), e))).run (σ sIdx)),
        w ∈ support (runPubIdeal C ℓ encT idOf N false (k (u.1.map (withPub p), hs)) rc (Function.update σ sIdx u.2)) :=
  runPubIdeal_query_bind_ij C ℓ encT idOf N sIdx hdr e hs k rc σ (by erw [← liftFSMultiDFBucket_run_query_eq]; exact hw)

private abbrev SafeOrPinBucket {ℓ : ℕ} (Δcka t sIdx : ℕ) (es : BucketEState Pt ℓ) : Prop :=
  healedBy es.g.tL (2 + Δcka) t = true ∨ (∃ Q, (es.g.st Q).vR t = some (.inr sIdx)) ∨
  (0 < t ∧ (∃ r_hdr ∈ es.g.trans, r_hdr.pos.epoch = t) ∧ ∃ Tc σc k, es.h.cache t = some (Tc, σc, k, some sIdx))

private abbrev EpochCleanAt {ℓ : ℕ} (q Δcka : ℕ) (tL : Option ℕ) (t : ℕ)
    (es : BucketEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
  EpochPre q tL t es σ ∨ EpochIdeal q Δcka tL t es σ

private theorem fsSend_inr_bucket_any_support
    (q N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (P : Party) (u sIdx : ℕ) (ctx : EndCtx Pt ℓ) (hdr : Header Pt) (pm : MsgPub ℓ)
    (hs₁ : BucketHState Pt) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (w : ((Option ((SS256 ⊕ ℕ) × CT32) × BucketHState Pt) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      (((mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).fsSend
        ctx P u (.inr sIdx) hdr pm none).run hs₁) rc σ)) :
    w.1.1.2.cache = hs₁.cache ∧ w.1.1.2.sessions = hs₁.sessions ∧
    (∀ j, j ≠ sIdx → w.2 j = σ j) ∧ (w.1.1.1 = none ∨ ∃ e, w.1.1.1 = some (.inr sIdx, e)) := by
  dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper] at hw
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hw
  have htr_tail : ∀ hs_mid rc_mid (σ_mid : ℕ → Option (IdealHSt Pt ℓ)),
      hs_mid.cache = hs₁.cache → hs_mid.sessions = hs₁.sessions → (∀ j, j ≠ sIdx → σ_mid j = σ j) →
      ∀ (k_tr : Option CT32 × BucketHState Pt → OracleComp (PubMultiSpec Pt ℓ) (Option ((SS256 ⊕ ℕ) × CT32) × BucketHState Pt)),
      (∀ hs_k, k_tr (none, hs_k) = pure (none, hs_k)) →
      (∀ e hs_k, ∃ hs_k', k_tr (some e, hs_k) = pure (some (.inr sIdx, e), hs_k') ∧ hs_k'.cache = hs_k.cache ∧ hs_k'.sessions = hs_k.sessions) →
      w ∈ support (runPubIdeal C ℓ encT idOf N false ((liftFSMultiDFBucket sIdx (CryptoGames.FSAEAD.transmitQuery hdr pm)).run hs_mid >>= k_tr) rc_mid σ_mid) →
      w.1.1.2.cache = hs₁.cache ∧ w.1.1.2.sessions = hs₁.sessions ∧ (∀ j, j ≠ sIdx → w.2 j = σ j) ∧ (w.1.1.1 = none ∨ ∃ e, w.1.1.1 = some (.inr sIdx, e)) := by
    intro hs_mid rc_mid σ_mid hc_m hse_m hσ_m k_tr hk_none hk_some hw_tr
    rcases liftBucket_tr C ℓ encT idOf N sIdx hdr pm hs_mid k_tr rc_mid σ_mid w hw_tr with ⟨v, _, hwv⟩
    cases hv1 : v.1 with
    | none =>
      simp only [hv1, hk_none, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hwv
      subst hwv; exact ⟨hc_m, hse_m, fun j hj => by simp [Function.update_of_ne hj, hσ_m j hj], Or.inl rfl⟩
    | some e =>
      rcases hk_some e hs_mid with ⟨hs_k', hk_eq, hc_k', hse_k'⟩
      simp only [hv1, hk_eq, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hwv
      subst hwv; exact ⟨hc_k'.trans hc_m, hse_k'.trans hse_m, fun j hj => by simp [Function.update_of_ne hj, hσ_m j hj], Or.inr ⟨e, rfl⟩⟩
  by_cases hcond : (!(ctx.safeCh (2 + Δcka) P) && !((hs₁.book sIdx).getD {}).sCorr) = true
  · simp only [hcond, ↓reduceIte, StateT.run_bind] at hw
    rcases liftBucket_cs C ℓ encT idOf N sIdx hs₁ _ rc σ w hw with ⟨v, _, hwv⟩
    cases hv1 : v.1 with
    | none =>
      simp only [hv1, StateT.run_pure, Bool.not_false, ↓reduceIte, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hwv
      subst hwv; exact ⟨rfl, rfl, fun j hj => Function.update_of_ne hj v.2 σ, Or.inl rfl⟩
    | some _ =>
      simp only [hv1, StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hwv
      refine htr_tail _ rc (Function.update σ sIdx v.2) ?_ ?_ (fun j hj => Function.update_of_ne hj v.2 σ) _ (fun _ => rfl) ?_ hwv
      · rfl
      · rfl
      · intro e hs_k; simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; exact ⟨_, rfl, rfl, rfl⟩
  · simp only [Bool.not_eq_true] at hcond
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, Bool.not_true] at hw
    refine htr_tail hs₁ rc σ rfl rfl (fun _ _ => rfl) _ (fun _ => rfl) ?_ hw
    intro e hs_k; simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]; exact ⟨_, rfl, rfl, rfl⟩

private theorem fsRecv_inr_bucket_any_support
    (q N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (P : Party) (u sIdx : ℕ) (ctx : EndCtx Pt ℓ) (hdr : Header Pt) (e : CT32)
    (rec : Option (Record (MsgPub ℓ) (Fig8C Pt)))
    (hs₁ : BucketHState Pt) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (w : ((Option (Option ((RS256 ⊕ ℕ) × ℕ × MsgPub ℓ)) × BucketHState Pt) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      (((mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).fsRecv
        ctx P u (.inr sIdx) hdr e rec).run hs₁) rc σ)) :
    w.1.1.2.cache = hs₁.cache ∧ w.1.1.2.sessions = hs₁.sessions ∧
    (∀ j, j ≠ sIdx → w.2 j = σ j) ∧
    (w.1.1.1 = none ∨ w.1.1.1 = some none ∨ ∃ i' m', w.1.1.1 = some (some (.inr sIdx, i', m'))) := by
  dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper] at hw
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hw
  generalize ((hs₁.book sIdx).getD {}).fsTrans.find? _ = matched at hw
  let KFin := Option (ReceiveResult (MsgPub ℓ)) × BucketHState Pt →
    OracleComp (PubMultiSpec Pt ℓ) (Option (Option ((RS256 ⊕ ℕ) × ℕ × MsgPub ℓ)) × BucketHState Pt)
  let KGood (k_fin : KFin) : Prop :=
    (∀ hs_0, k_fin (none, hs_0) = pure (none, hs_0)) ∧ (∀ hs_0, k_fin (some .rejected, hs_0) = pure (some none, hs_0)) ∧
    (∀ i mo' hs_0, ∃ hs_0', k_fin (some (.accepted i mo'), hs_0) =
      pure (match mo', rec with | some m, _ => some (some (.inr sIdx, i, m)) | none, some r => some (some (.inr sIdx, i, r.msg)) | none, none => none, hs_0') ∧
      hs_0'.cache = hs_0.cache ∧ hs_0'.sessions = hs_0.sessions)
  let Goal : Prop := w.1.1.2.cache = hs₁.cache ∧ w.1.1.2.sessions = hs₁.sessions ∧
    (∀ j, j ≠ sIdx → w.2 j = σ j) ∧
    (w.1.1.1 = none ∨ w.1.1.1 = some none ∨ ∃ i' m', w.1.1.1 = some (some (.inr sIdx, i', m')))
  show Goal
  have hfin_k : ∀ res hs_k rc_k (σ_k : ℕ → Option (IdealHSt Pt ℓ)) (k_fin : KFin),
      hs_k.cache = hs₁.cache → hs_k.sessions = hs₁.sessions → (∀ j, j ≠ sIdx → σ_k j = σ j) →
      KGood k_fin → w ∈ support (runPubIdeal C ℓ encT idOf N false (k_fin (res, hs_k)) rc_k σ_k) → Goal := by
    rintro (_ | (_ | ⟨i, mo'⟩)) hs_k rc_k σ_k k_fin hc_k hse_k hσ_k ⟨hk_none, hk_rej, hk_acc⟩ hw_k
    · simp only [hk_none, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw_k
      subst hw_k; exact ⟨hc_k, hse_k, hσ_k, Or.inl rfl⟩
    · simp only [hk_rej, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw_k
      subst hw_k; exact ⟨hc_k, hse_k, hσ_k, Or.inr (Or.inl rfl)⟩
    · rcases hk_acc i mo' hs_k with ⟨hs_0', hk_eq, hc_0', hse_0'⟩
      rw [hk_eq] at hw_k
      rcases mo' with _ | m <;> [rcases rec with _ | r; skip] <;>
        (simp only [runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw_k; subst hw_k)
      · exact ⟨hc_0'.trans hc_k, hse_0'.trans hse_k, hσ_k, Or.inl rfl⟩
      · exact ⟨hc_0'.trans hc_k, hse_0'.trans hse_k, hσ_k, Or.inr (Or.inr ⟨i, r.msg, rfl⟩)⟩
      · exact ⟨hc_0'.trans hc_k, hse_0'.trans hse_k, hσ_k, Or.inr (Or.inr ⟨i, m, rfl⟩)⟩
  cases matched with
  | some _ =>
    simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, Bool.not_true, Option.isSome_some] at hw
    have hdl_run : ∀ (k_fin : KFin), KGood k_fin →
        w ∈ support (runPubIdeal C ℓ encT idOf N false ((liftFSMultiDFBucket sIdx (CryptoGames.FSAEAD.deliverQuery hdr e)).run hs₁ >>= k_fin) rc σ) → Goal := by
      intro k_fin hkg hw_dl
      rcases liftBucket_dl C ℓ encT idOf N sIdx hdr e hs₁ k_fin rc σ w hw_dl with ⟨_, hw_none⟩ | ⟨p, _, v, _, hwv⟩
      · exact hfin_k none hs₁ rc σ k_fin rfl rfl (fun _ _ => rfl) hkg hw_none
      · exact hfin_k (v.1.map (withPub p)) hs₁ rc (Function.update σ sIdx v.2) k_fin rfl rfl
          (fun j hj => Function.update_of_ne hj v.2 σ) hkg hwv
    refine hdl_run _ ⟨fun _ => rfl, fun _ => rfl, fun i mo' hs_0 => ?_⟩ hw
    cases mo' <;> cases rec <;> simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_modify, StateT.run_pure] <;> exact ⟨_, rfl, rfl, rfl⟩
  | none =>
    have hij_run : ∀ hs_m rc_m (σ_m : ℕ → Option (IdealHSt Pt ℓ)) (k_fin : KFin),
        hs_m.cache = hs₁.cache → hs_m.sessions = hs₁.sessions → (∀ j, j ≠ sIdx → σ_m j = σ j) → KGood k_fin →
        w ∈ support (runPubIdeal C ℓ encT idOf N false ((liftFSMultiDFBucket sIdx (CryptoGames.FSAEAD.injectQuery hdr e)).run hs_m >>= k_fin) rc_m σ_m) → Goal := by
      intro hs_m rc_m σ_m k_fin hc_m hse_m hσ_m hkg hw_ij
      rcases liftBucket_ij C ℓ encT idOf N sIdx hdr e hs_m k_fin rc_m σ_m w hw_ij with ⟨_, hw_none⟩ | ⟨p, _, v, _, hwv⟩
      · exact hfin_k (if rc_m sIdx then none else some .rejected) hs_m rc_m σ_m k_fin hc_m hse_m hσ_m hkg hw_none
      · exact hfin_k (v.1.map (withPub p)) hs_m rc_m (Function.update σ_m sIdx v.2) k_fin hc_m hse_m
          (fun j hj => by simp [Function.update_of_ne hj, hσ_m j hj]) hkg hwv
    by_cases hcond : (!(healedBy ctx.tL (2 + Δcka) u) && !((hs₁.book sIdx).getD {}).sCorr) = true
    · simp only [Option.isNone_none, Bool.true_and, hcond, ↓reduceIte, StateT.run_bind] at hw
      rcases liftBucket_cs C ℓ encT idOf N sIdx hs₁ _ rc σ w hw with ⟨v, _, hwv⟩
      cases hv1 : v.1 with
      | none =>
        simp only [hv1, StateT.run_pure, Bool.not_false, ↓reduceIte, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hwv
        subst hwv; exact ⟨rfl, rfl, fun j hj => Function.update_of_ne hj v.2 σ, Or.inl rfl⟩
      | some _ =>
        simp only [hv1, StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hwv
        refine hij_run _ rc (Function.update σ sIdx v.2) _ ?_ ?_ (fun j hj => Function.update_of_ne hj v.2 σ) ⟨fun _ => rfl, fun _ => rfl, ?_⟩ hwv
        · rfl
        · rfl
        · intro i mo' hs_0; cases mo' <;> cases rec <;> simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_modify, StateT.run_pure] <;> exact ⟨_, rfl, rfl, rfl⟩
    · simp only [Bool.not_eq_true] at hcond
      simp only [Option.isNone_none, Bool.true_and, hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, Bool.not_true, Option.isSome_none] at hw
      refine hij_run hs₁ rc σ _ rfl rfl (fun _ _ => rfl) ⟨fun _ => rfl, fun _ => rfl, ?_⟩ hw
      intro i mo' hs_0; cases mo' <;> cases rec <;> simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_modify, StateT.run_pure] <;> exact ⟨_, rfl, rfl, rfl⟩

private theorem corruptSender_fsRecv_bucket_clean
    (q N Δcka : ℕ) (tL : Option ℕ) (t sIdx : ℕ) (es : BucketEState Pt ℓ)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hcl : EpochCleanAt q Δcka tL t es σ) (hnot_heal : healedBy es.g.tL (2 + Δcka) t = false)
    (hsafe_or_pin : SafeOrPinBucket Δcka t sIdx es) {Sig K I β : Type}
    (hs : FSMultiDFBucketState Pt Sig K I CT32)
    (k_cont : Option SS256 × FSMultiDFBucketState Pt Sig K I CT32 → OracleComp (PubMultiSpec Pt ℓ) β)
    (w : (β × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((liftFSMultiDFBucket sIdx CryptoGames.FSAEAD.corruptSenderQuery).run hs >>= k_cont) rc σ)) :
    ∃ ss_out st₁,
      EpochCleanAt q Δcka tL t es (Function.update σ sIdx (some st₁)) ∧
      w ∈ support (runPubIdeal C ℓ encT idOf N false (k_cont (some ss_out, hs)) rc (Function.update σ sIdx (some st₁))) := by
  rcases hcl with hpre | ⟨s₀, hidl⟩
  · rcases hsafe_or_pin with hheal | ⟨P, hvR⟩ | ⟨_, _, _, _, _, hcache⟩
    · rw [hnot_heal] at hheal; cases hheal
    · rw [hpre.2.2.2.1 P] at hvR; cases hvR
    · rw [hpre.2.2.2.2.2.1] at hcache; cases hcache
  · rcases hidl with ⟨hdiv, hep, hct_idx, hvS_eq, hvS_all, hunused, hnone_tr, hsome, hvR, hvR_ge, hpin⟩
    have hsIdx_eq : sIdx = s₀ := by
      rcases hsafe_or_pin with hheal | ⟨P, hvRp⟩ | ⟨hpos, _, _, _, _, hcache⟩
      · rw [hnot_heal] at hheal; cases hheal
      · exact Sum.inr.inj (hvR P (.inr sIdx) hvRp)
      · rcases hpin hpos with ⟨_, _, _, hcache', _⟩; rw [hcache] at hcache'
        injection hcache' with hq; exact Option.some.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hq).2).2).2
    subst hsIdx_eq
    rcases liftBucket_cs C ℓ encT idOf N sIdx hs k_cont rc σ w hw with ⟨u, hu, hwu⟩
    rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ sIdx) hu with ⟨st₀, st₁, hu2, hst₀, hu_cs⟩
    rw [hu2] at hwu
    have hst0_inv : SessStInv Δcka t es.g st₀ ∧
        (σ sIdx = none → st₀.1.lastSentIdx = 0) ∧ (∀ st_ex, σ sIdx = some st_ex → st₀ = st_ex) := by
      rcases hst₀ with ⟨hn, b, rfl⟩ | hsm
      · exact ⟨SessStInv.of_idle (IdleSessInv.of_hInit b) (hnone_tr hn), fun _ => rfl, fun _ h => by rw [hn] at h; cases h⟩
      · exact ⟨hsome st₀ hsm, (fun h => by rw [hsm] at h; cases h), fun _ h => Option.some.inj (hsm.symm.trans h)⟩
    rcases corruptSenderH_hpIdeal_false_step_spec (lChainPRG C.F) N st₀ st₁ u.1 hst0_inv.1.1 hu_cs with
      ⟨hsome_res, hend₁, hsc₁, hls₁, hit₁⟩
    rcases Option.isSome_iff_exists.mp hsome_res with ⟨ss_out, hu1⟩
    refine ⟨ss_out, st₁, Or.inr ⟨sIdx, hdiv, hep, hct_idx, hvS_eq, ?_, ?_, (by intro h; simp at h), ?_, hvR, hvR_ge, hpin⟩, hu1 ▸ hwu⟩
    · intro Q idx hblk hvSQ
      rcases hvS_all Q idx hblk hvSQ with ⟨rfl, rfl, hsendQ⟩
      refine ⟨rfl, rfl, fun hsIn => ?_⟩
      rcases hsendQ hsIn with ⟨hep_t, ⟨hnone, hidx0⟩ | ⟨st_ex, hsome_ex, hls_ex⟩⟩
      · exact ⟨hep_t, Or.inr ⟨st₁, by simp, hls₁.trans ((hst0_inv.2.1 hnone).trans hidx0.symm)⟩⟩
      · cases hst0_inv.2.2 st_ex hsome_ex
        exact ⟨hep_t, Or.inr ⟨st₁, by simp, hls₁.trans hls_ex⟩⟩
    · intro idx st hblk hne_idx hst_j; rw [Function.update_of_ne hne_idx] at hst_j; exact hunused idx st hblk hne_idx hst_j
    · intro st hst
      simp only [Function.update_self, Option.some.injEq] at hst
      subst hst
      exact hst0_inv.1.of_corruptSender rfl (fun _ h => h) hnot_heal hend₁ hsc₁ hls₁ hit₁

private abbrev FsRecvAccPost {ℓ : ℕ} (q Δcka : ℕ) (tL : Option ℕ) (t sIdx : ℕ)
    (es : BucketEState Pt ℓ) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hdr : Header Pt) (e : CT32) (hs₁ : BucketHState Pt)
    (w : ((Option (Option ((RS256 ⊕ ℕ) × ℕ × MsgPub ℓ)) × BucketHState Pt) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))) : Prop :=
  w.1.1.1 = none ∨
  (w.1.1.1 = some none ∧ w.1.1.2.cache = hs₁.cache ∧ w.1.1.2.sessions = hs₁.sessions ∧
    (∀ j, j ≠ sIdx → w.2 j = σ j) ∧ ∀ hs', hs'.cache t = es.h.cache t → EpochCleanAt q Δcka tL t { es with h := hs' } w.2) ∨
  (∃ i' m' s₀, ∃ st₀ st' : IdealHSt Pt ℓ,
    w.1.1.1 = some (some (.inr s₀, i', m')) ∧ w.1.1.2.cache = hs₁.cache ∧ w.1.1.2.sessions = hs₁.sessions ∧
    sIdx = s₀ ∧ s₀ / q = t - healEpoch tL ∧ t ≤ es.g.epoch (Party.senderOf t) ∧
    (∀ r ∈ es.g.trans, r.pos.epoch = t → r.ct.2.1 = r.pos.idx) ∧
    (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).vS = some (.inr s₀)) ∧
    (∀ Q idx, idx / q = t - healEpoch tL → (es.g.st Q).vS = some (.inr idx) →
      Q = Party.senderOf t ∧ idx = s₀ ∧
      ((Party.senderOf t).sendsIn (es.g.epoch (Party.senderOf t)) = true →
        es.g.epoch (Party.senderOf t) = t ∧ st₀.1.lastSentIdx = es.g.idx (Party.senderOf t))) ∧
    (∀ idx st, idx / q = t - healEpoch tL → idx ≠ s₀ → σ idx = some st → IdleSessInv st) ∧
    (∀ Q v, (es.g.st Q).vR t = some v → v = .inr s₀) ∧
    (t ≤ es.g.epoch (Party.receiverOf t) → (es.g.st (Party.receiverOf t)).vR t = some (.inr s₀)) ∧
    (0 < t → ∃ Tc σc k, es.h.cache t = some (Tc, σc, k, some s₀) ∧
      (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).curCkaMsg = some Tc) ∧
      (∀ r ∈ es.g.trans, r.pos.epoch = t → r.ct.1.2 = some Tc)) ∧
    SessStInv Δcka t es.g st₀ ∧
    w.2 = Function.update σ s₀ (some st') ∧ st'.1.ended = false ∧
    st'.1.lastSentIdx = st₀.1.lastSentIdx ∧ st'.1.senderCorruptedAt = st₀.1.senderCorruptedAt ∧
    (∀ r_fs ∈ st'.1.inTransit, r_fs ∈ st₀.1.inTransit) ∧
    (healedBy es.g.tL (2 + Δcka) t = true →
      ∃ r_fs ∈ st₀.1.inTransit, r_fs.ad.1 = hdr ∧ r_fs.ct = e ∧ st'.1.inTransit = st₀.1.inTransit.filter (·.idx != r_fs.idx)) ∧
    ((∃ r_fs ∈ st₀.1.inTransit, r_fs.idx = i' ∧ r_fs.ad.1 = hdr ∧ r_fs.ct = e) ∨ st₀.1.isCompromised i' = true))

private theorem fsRecv_inr_bucket_step_post_core
    (q N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool)
    (t sIdx : ℕ) (P : Party) (es : BucketEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hblk : sIdx / q = t - healEpoch tL) (hcl : EpochCleanAt q Δcka tL t es σ)
    (hsafe_or_pin : SafeOrPinBucket Δcka t sIdx es) (hdr : Header Pt) (e : CT32)
    (rec : Option (Record (MsgPub ℓ) (Fig8C Pt))) (hs₁ : BucketHState Pt)
    (w : ((Option (Option ((RS256 ⊕ ℕ) × ℕ × MsgPub ℓ)) × BucketHState Pt) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      (((mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).fsRecv
        es.g P t (.inr sIdx) hdr e rec).run hs₁) rc σ)) :
    FsRecvAccPost q Δcka tL t sIdx es σ hdr e hs₁ w := by
  have hrej_pres : ∀ (σ_cur : ℕ → Option (IdealHSt Pt ℓ)), EpochCleanAt q Δcka tL t es σ_cur →
      ∀ st₀ st', ((σ_cur sIdx = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σ_cur sIdx = some st₀) →
      st'.1.senderCorruptedAt = st₀.1.senderCorruptedAt → st'.1.lastSentIdx = st₀.1.lastSentIdx →
      st'.1.ended = st₀.1.ended → st'.1.inTransit = st₀.1.inTransit →
      ∀ hs', hs'.cache t = es.h.cache t → EpochCleanAt q Δcka tL t { es with h := hs' } (Function.update σ_cur sIdx (some st')) := by
    intro σ_cur hcl_cur st₀ st' hst₀ hsc hls hend hit hs' hcache
    rcases hcl_cur with hpre | ⟨s₀, hdiv, hep, hct_idx, hvS_eq, hvS_all, hunused, hnone_tr, hsome_s₀, hvR, hvR_ge, hpin⟩
    · refine Or.inl ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1, hcache.trans hpre.2.2.2.2.2.1, fun j st hj_blk hj => ?_⟩
      by_cases heq : j = sIdx
      · subst heq; simp only [Function.update_self, Option.some.injEq] at hj; subst hj
        rcases hst₀ with ⟨_, _, rfl⟩ | hsome
        · exact ⟨hend, hsc, hit, hls⟩
        · rcases hpre.2.2.2.2.2.2 j st₀ hj_blk hsome with ⟨he, hc, hi, hl⟩
          exact ⟨hend.trans he, hsc.trans hc, hit.trans hi, hls.trans hl⟩
      · rw [Function.update_of_ne heq] at hj; exact hpre.2.2.2.2.2.2 j st hj_blk hj
    · refine Or.inr ⟨s₀, hdiv, hep, hct_idx, hvS_eq, ?_, ?_, ?_, ?_, hvR, hvR_ge, fun hpos => by simpa only [hcache] using hpin hpos⟩
      · intro Q idx hj_blk hvS
        rcases hvS_all Q idx hj_blk hvS with ⟨hQ, hidx, hsend⟩
        refine ⟨hQ, hidx, fun hsIn => ?_⟩
        rcases hsend hsIn with ⟨hep_t, ⟨hnone, hidx0⟩ | ⟨st, hsome, hl⟩⟩
        · refine ⟨hep_t, ?_⟩
          by_cases heq : s₀ = sIdx
          · subst heq; rcases hst₀ with ⟨_, _, rfl⟩ | hsome
            · exact Or.inr ⟨st', by simp, hls.trans hidx0.symm⟩
            · rw [hnone] at hsome; cases hsome
          · exact Or.inl ⟨by simp [Function.update_of_ne heq, hnone], hidx0⟩
        · refine ⟨hep_t, ?_⟩
          by_cases heq : s₀ = sIdx
          · subst heq; rcases hst₀ with ⟨hnone, _⟩ | hsome'
            · rw [hsome] at hnone; cases hnone
            · rw [hsome] at hsome'; injection hsome' with hst_eq; subst hst_eq; exact Or.inr ⟨st', by simp, hls.trans hl⟩
          · exact Or.inr ⟨st, by simp [Function.update_of_ne heq, hsome], hl⟩
      · intro j st hj_blk hj_ne hj
        by_cases heq : j = sIdx
        · subst heq; simp only [Function.update_self, Option.some.injEq] at hj; subst hj
          rcases hst₀ with ⟨_, _, rfl⟩ | hsome
          · exact ⟨hend, hsc, hit, hls⟩
          · rcases hunused j st₀ hj_blk hj_ne hsome with ⟨he, hc, hi, hl⟩
            exact ⟨hend.trans he, hsc.trans hc, hit.trans hi, hls.trans hl⟩
        · rw [Function.update_of_ne heq] at hj; exact hunused j st hj_blk hj_ne hj
      · intro hnone
        by_cases heq : s₀ = sIdx
        · subst heq; simp at hnone
        · rw [Function.update_of_ne heq] at hnone; exact hnone_tr hnone
      · intro st hst
        by_cases heq : s₀ = sIdx
        · subst heq; simp only [Function.update_self, Option.some.injEq] at hst; subst hst
          rcases hst₀ with ⟨hnone, b, rfl⟩ | hsome
          · exact (SessStInv.of_idle (IdleSessInv.of_hInit b) (hnone_tr hnone)).of_meta_eq hsc hls hend hit
          · exact (hsome_s₀ st₀ hsome).of_meta_eq hsc hls hend hit
        · rw [Function.update_of_ne heq] at hst; exact hsome_s₀ st hst
  have hmust_s₀ : ∀ (σ_cur : ℕ → Option (IdealHSt Pt ℓ)), EpochCleanAt q Δcka tL t es σ_cur →
      (∀ idx, idx ≠ sIdx → σ_cur idx = σ idx) → ∀ st₀,
      ((σ_cur sIdx = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σ_cur sIdx = some st₀) →
      ((∃ r_fs, r_fs ∈ st₀.1.inTransit) ∨ (∃ i', st₀.1.isCompromised i' = true)) →
      ∃ s₀, sIdx = s₀ ∧ s₀ / q = t - healEpoch tL ∧ t ≤ es.g.epoch (Party.senderOf t) ∧
        (∀ r ∈ es.g.trans, r.pos.epoch = t → r.ct.2.1 = r.pos.idx) ∧
        (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).vS = some (.inr s₀)) ∧
        (∀ Q idx, idx / q = t - healEpoch tL → (es.g.st Q).vS = some (.inr idx) →
          Q = Party.senderOf t ∧ idx = s₀ ∧ ((Party.senderOf t).sendsIn (es.g.epoch (Party.senderOf t)) = true →
            es.g.epoch (Party.senderOf t) = t ∧ st₀.1.lastSentIdx = es.g.idx (Party.senderOf t))) ∧
        (∀ idx st, idx / q = t - healEpoch tL → idx ≠ s₀ → σ idx = some st → IdleSessInv st) ∧
        (∀ Q v, (es.g.st Q).vR t = some v → v = .inr s₀) ∧
        (t ≤ es.g.epoch (Party.receiverOf t) → (es.g.st (Party.receiverOf t)).vR t = some (.inr s₀)) ∧
        (0 < t → ∃ Tc σc k, es.h.cache t = some (Tc, σc, k, some s₀) ∧
          (es.g.epoch (Party.senderOf t) = t → (es.g.st (Party.senderOf t)).curCkaMsg = some Tc) ∧
          (∀ r ∈ es.g.trans, r.pos.epoch = t → r.ct.1.2 = some Tc)) ∧
        SessStInv Δcka t es.g st₀ := by
    intro σ_cur hcl_cur hσ_ne st₀ hst₀ hact_ev
    rcases hst₀ with ⟨_, _, rfl⟩ | hsome
    · rcases hact_ev with ⟨_, hr⟩ | ⟨_, hc⟩
      · simp [hInit] at hr
      · simp [hInit, HState.isCompromised] at hc
    · rcases hcl_cur with hpre | ⟨s₀, hdiv, hep, hct_idx, hvS_eq, hvS_all, hunused, _, hsome_s₀, hvR, hvR_ge, hpin⟩
      · rcases hpre.2.2.2.2.2.2 sIdx st₀ hblk hsome with ⟨_, hsc, hit, _⟩
        rcases hact_ev with ⟨_, hr⟩ | ⟨i', hc⟩
        · simp [hit] at hr
        · rw [isCompromised_of_senderCorruptedAt_none st₀.1 hsc i'] at hc; cases hc
      · by_cases heq : sIdx = s₀
        · subst heq
          refine ⟨sIdx, rfl, hdiv, hep, hct_idx, hvS_eq, fun Q idx hj_blk hvS => ?_,
            fun idx st hj_blk hne hst => hunused idx st hj_blk hne ((hσ_ne idx hne).trans hst), hvR, hvR_ge, hpin, hsome_s₀ st₀ hsome⟩
          rcases hvS_all Q idx hj_blk hvS with ⟨hQ, hidx, hsend⟩
          refine ⟨hQ, hidx, fun hsIn => ?_⟩
          rcases hsend hsIn with ⟨hep_t, ⟨hnone, _⟩ | ⟨st_s, hst_s, hls_s⟩⟩
          · rw [hsome] at hnone; cases hnone
          · rw [hsome] at hst_s; injection hst_s with hst_eq; subst hst_eq; exact ⟨hep_t, hls_s⟩
        · rcases hunused sIdx st₀ hblk heq hsome with ⟨_, hsc, hit, _⟩
          rcases hact_ev with ⟨_, hr⟩ | ⟨i', hc⟩
          · simp [hit] at hr
          · rw [isCompromised_of_senderCorruptedAt_none st₀.1 hsc i'] at hc; cases hc
  have hct_idx_at : ∀ st₀, ((σ sIdx = none ∧ ∃ b, st₀ = hInit b .unknown) ∨ σ sIdx = some st₀) →
      ∀ r_fs ∈ st₀.1.inTransit, r_fs.ct.1 = r_fs.idx := by
    intro st₀ hst₀
    rcases hst₀ with ⟨_, _, rfl⟩ | hsome
    · simp [hInit]
    · rcases hcl with hpre | ⟨s₀, hidl⟩
      · rcases hpre.2.2.2.2.2.2 sIdx st₀ hblk hsome with ⟨_, _, hit, _⟩; simp [hit]
      · by_cases heq : sIdx = s₀
        · subst heq; exact fun r hr => ((hidl.2.2.2.2.2.2.2.1 st₀ hsome).2.1 r hr).1
        · rcases hidl.2.2.2.2.2.1 sIdx st₀ hblk heq hsome with ⟨_, _, hit, _⟩; simp [hit]
  dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper] at hw
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hw
  generalize ((hs₁.book sIdx).getD {}).fsTrans.find? _ = matched at hw
  cases matched with
  | some _ =>
    simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      StateT.run_bind, Bool.not_true, Option.isSome_some] at hw
    rcases liftBucket_dl C ℓ encT idOf N sIdx hdr e hs₁ _ rc σ w hw with ⟨_, hw_none⟩ | ⟨p, _, u, hu, hwu⟩
    · simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_none
      subst hw_none; exact Or.inl rfl
    · rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ sIdx) hu with ⟨st₀, st', hu2, hst₀, hu_dl⟩
      rw [hu2] at hwu
      rcases deliverH_hpIdeal_false_step_spec _ _ maxForwardJumps N ((hdr, p), e) st₀ st' u.1
          (hct_idx_at st₀ hst₀) hu_dl with
        ⟨hu1, _⟩ | ⟨r_fs, hr_fs, had, hct, hsc, hls, hend, ⟨hu1, hit⟩ | ⟨mo', hu1, hit_f⟩⟩
      · simp only [hu1, Option.map_none, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hwu
        subst hwu; exact Or.inl rfl
      · simp only [hu1, Option.map_some, withPub, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hwu
        subst hwu
        exact Or.inr (Or.inl ⟨rfl, rfl, rfl, fun j hj => Function.update_of_ne hj (some st') σ,
          hrej_pres σ hcl st₀ st' hst₀ hsc hls hend hit⟩)
      · rcases hmust_s₀ σ hcl (fun _ _ => rfl) st₀ hst₀ (Or.inl ⟨r_fs, hr_fs⟩) with
          ⟨s₀, rfl, hdiv, hle, hct_idx, heqvS, hvS, hne, hvR, hvR_ge, hpin₀, h5₀⟩
        simp only [hu1, Option.map_some, withPub, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_modify] at hwu
        have hsub : ∀ r' ∈ st'.1.inTransit, r' ∈ st₀.1.inTransit := fun r' hr' => by rw [hit_f, List.mem_filter] at hr'; exact hr'.1
        have hsrc : (∃ r_fs' ∈ st₀.1.inTransit, r_fs'.idx = r_fs.idx ∧ r_fs'.ad.1 = hdr ∧ r_fs'.ct = e) ∨ st₀.1.isCompromised r_fs.idx = true :=
          Or.inl ⟨r_fs, hr_fs, rfl, congrArg Prod.fst had, hct⟩
        rcases mo' with _ | m_raw
        · rcases rec with _ | r_rec <;> simp only [Option.map_none, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hwu <;> subst hwu
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨r_fs.idx, r_rec.msg, sIdx, st₀, st', rfl, rfl, rfl, rfl, hdiv, hle, hct_idx, heqvS, hvS, hne, hvR, hvR_ge, hpin₀, h5₀, rfl,
              hend.trans h5₀.1, hls, hsc, hsub, fun _ => ⟨r_fs, hr_fs, congrArg Prod.fst had, hct, hit_f⟩, hsrc⟩)
        · simp only [Option.map_some, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hwu
          subst hwu
          exact Or.inr (Or.inr ⟨r_fs.idx, (p, m_raw), sIdx, st₀, st', rfl, rfl, rfl, rfl, hdiv, hle, hct_idx, heqvS, hvS, hne, hvR, hvR_ge, hpin₀, h5₀, rfl,
            hend.trans h5₀.1, hls, hsc, hsub, fun _ => ⟨r_fs, hr_fs, congrArg Prod.fst had, hct, hit_f⟩, hsrc⟩)
  | none =>
    have hij_tail : ∀ hs_cur (σ_cur : ℕ → Option (IdealHSt Pt ℓ)),
        hs_cur.cache = hs₁.cache → hs_cur.sessions = hs₁.sessions → EpochCleanAt q Δcka tL t es σ_cur →
        (∀ idx, idx ≠ sIdx → σ_cur idx = σ idx) → (∀ v_up, Function.update σ_cur sIdx v_up = Function.update σ sIdx v_up) →
        ∀ (k_ij : Option (ReceiveResult (MsgPub ℓ)) × BucketHState Pt →
          OracleComp (PubMultiSpec Pt ℓ) (Option (Option ((RS256 ⊕ ℕ) × ℕ × MsgPub ℓ)) × BucketHState Pt)),
        (∀ idx0 mo0 hs_k, ∃ hs_k', k_ij (some (.accepted idx0 mo0), hs_k) =
          pure (match mo0, rec with | some m, _ => some (some (.inr sIdx, idx0, m)) | none, some r => some (some (.inr sIdx, idx0, r.msg)) | none, none => none, hs_k') ∧
          hs_k'.cache = hs_k.cache ∧ hs_k'.sessions = hs_k.sessions) →
        (∀ hs_k, k_ij (none, hs_k) = pure (none, hs_k)) → (∀ hs_k, k_ij (some .rejected, hs_k) = pure (some none, hs_k)) →
        w ∈ support (runPubIdeal C ℓ encT idOf N false ((liftFSMultiDFBucket sIdx (CryptoGames.FSAEAD.injectQuery hdr e)).run hs_cur >>= k_ij) rc σ_cur) →
        FsRecvAccPost q Δcka tL t sIdx es σ hdr e hs₁ w := by
      intro hs_cur σ_cur hc_cur hse_cur hcl_cur hσ_ne hσ_up k_ij hk_acc hk_none hk_rej hw_ij
      rcases liftBucket_ij C ℓ encT idOf N sIdx hdr e hs_cur k_ij rc σ_cur w hw_ij with ⟨_, hw_none⟩ | ⟨p, _, u, hu, hwu⟩
      · cases hrc : rc sIdx with
        | false =>
          simp only [hrc, Bool.false_eq_true, ↓reduceIte, hk_rej, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw_none
          subst hw_none
          exact Or.inr (Or.inl ⟨rfl, hc_cur, hse_cur, hσ_ne, fun hs' hcache => by
            rcases hcl_cur with hpre | ⟨s₀, hidl⟩
            · exact Or.inl ⟨hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1, hcache.trans hpre.2.2.2.2.2.1, hpre.2.2.2.2.2.2⟩
            · exact Or.inr ⟨s₀, hidl.congr_block hcache (fun _ _ => rfl)⟩⟩)
        | true =>
          simp only [hrc, ↓reduceIte, hk_none, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw_none
          subst hw_none; exact Or.inl rfl
      · rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ_cur sIdx) hu with ⟨st₀, st', hu2, hst₀, hu_ij⟩
        rw [hu2] at hwu
        have hspec := injectH_hpIdeal_false_step_spec _ _ maxForwardJumps N ((hdr, p), e) st₀ st' u.1 hu_ij
        rcases hu1 : u.1 with _ | (_ | ⟨idx0, mo0⟩)
        · simp only [hu1, Option.map_none, hk_none, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hwu
          subst hwu; exact Or.inl rfl
        · have hit := hspec.2.2.2.2.2 (by intro _ _ h; rw [hu1] at h; simp at h)
          simp only [hu1, Option.map_some, withPub, hk_rej, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hwu
          subst hwu
          exact Or.inr (Or.inl ⟨rfl, hc_cur, hse_cur, fun j hj => by simp [Function.update_of_ne hj, hσ_ne j hj],
            hrej_pres σ_cur hcl_cur st₀ st' hst₀ hspec.1 hspec.2.1 hspec.2.2.1 hit⟩)
        · have hcomp := (hspec.2.2.2.2.1 idx0 mo0 hu1).2
          rcases hmust_s₀ σ_cur hcl_cur hσ_ne st₀ hst₀ (Or.inr ⟨idx0, hcomp⟩) with
            ⟨s₀, rfl, hdiv, hle, hct_idx, heqvS, hvS, hne, hvR, hvR_ge, hpin₀, h5₀⟩
          have hnot_heal : healedBy es.g.tL (2 + Δcka) t = true → False := fun hheal => by
            rw [isCompromised_of_senderCorruptedAt_none st₀.1 (h5₀.2.2.2.1 hheal).1 idx0] at hcomp; cases hcomp
          simp only [hu1, Option.map_some, withPub] at hwu
          rcases mo0 with _ | m_raw
          · rcases hk_acc idx0 none hs_cur with ⟨hs_k', hk_eq, hc_k', hse_k'⟩
            rcases rec with _ | r_rec <;> simp only [Option.map_none, hk_eq, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hwu <;> subst hwu
            · exact Or.inl rfl
            · exact Or.inr (Or.inr ⟨idx0, r_rec.msg, sIdx, st₀, st', rfl, hc_k'.trans hc_cur, hse_k'.trans hse_cur, rfl, hdiv, hle, hct_idx, heqvS, hvS, hne, hvR, hvR_ge, hpin₀, h5₀,
                hσ_up _, hspec.2.2.1.trans h5₀.1, hspec.2.1, hspec.1, hspec.2.2.2.1, fun hheal => (hnot_heal hheal).elim, Or.inr hcomp⟩)
          · rcases hk_acc idx0 (some (p, m_raw)) hs_cur with ⟨hs_k', hk_eq, hc_k', hse_k'⟩
            simp only [Option.map_some, hk_eq, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hwu
            subst hwu
            exact Or.inr (Or.inr ⟨idx0, (p, m_raw), sIdx, st₀, st', rfl, hc_k'.trans hc_cur, hse_k'.trans hse_cur, rfl, hdiv, hle, hct_idx, heqvS, hvS, hne, hvR, hvR_ge, hpin₀, h5₀,
              hσ_up _, hspec.2.2.1.trans h5₀.1, hspec.2.1, hspec.1, hspec.2.2.2.1, fun hheal => (hnot_heal hheal).elim, Or.inr hcomp⟩)
    by_cases hguard_cs : (!(healedBy es.g.tL (2 + Δcka) t) && !((hs₁.book sIdx).getD {}).sCorr) = true
    · have hnot_heal : healedBy es.g.tL (2 + Δcka) t = false := Bool.not_eq_true' _ |>.mp (Bool.and_eq_true_iff.mp hguard_cs).1
      simp only [Option.isNone_none, Bool.true_and, hguard_cs, ↓reduceIte, StateT.run_bind] at hw
      rcases corruptSender_fsRecv_bucket_clean C ℓ encT idOf q N Δcka tL t sIdx es rc σ hcl hnot_heal hsafe_or_pin hs₁ _ w hw with
        ⟨_, st₁, hcl₁, hw_cs⟩
      simp only [StateT.run_bind, StateT.run_modify, pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hw_cs
      refine hij_tail _ _ ?_ ?_ hcl₁ (fun idx hne => Function.update_of_ne hne (some st₁) σ) (fun _ => by simp) _ ?_ (fun _ => rfl) (fun _ => rfl) hw_cs
      · rfl
      · rfl
      · intro idx0 mo0 hs_k; cases mo0 <;> cases rec <;> simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_modify, StateT.run_pure] <;> exact ⟨_, rfl, rfl, rfl⟩
    · simp only [Bool.not_eq_true] at hguard_cs
      simp only [Option.isNone_none, Bool.true_and, hguard_cs, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, Bool.not_true, Option.isSome_none] at hw
      refine hij_tail hs₁ σ rfl rfl hcl (fun _ _ => rfl) (fun _ => rfl) _ ?_ (fun _ => rfl) (fun _ => rfl) hw
      intro idx0 mo0 hs_k; cases mo0 <;> cases rec <;> simp only [StateT.run_bind, StateT.run_get, pure_bind, Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_modify, StateT.run_pure] <;> exact ⟨_, rfl, rfl, rfl⟩

private theorem fsSend_inr_bucket_step_post
    (q N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (t s₀ : ℕ)
    (s₁ : EndCtx Pt ℓ) (hdr : Header Pt) (pm : MsgPub ℓ) (hs₁ : BucketHState Pt)
    (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hep_s₁ : s₁.epoch (Party.senderOf t) = t)
    (hs₀_pre : (σ s₀ = none ∧ s₁.idx (Party.senderOf t) = 0 ∧ (∀ r ∈ s₁.trans, r.pos.epoch ≠ t)) ∨
      ∃ st₀, σ s₀ = some st₀ ∧ st₀.1.lastSentIdx = s₁.idx (Party.senderOf t) ∧ SessStInv Δcka t s₁ st₀)
    (w : ((Option ((SS256 ⊕ ℕ) × CT32) × BucketHState Pt) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      (((mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).fsSend
        s₁ (Party.senderOf t) t (.inr s₀) hdr pm none).run hs₁) rc σ)) :
    w.1.1.1 = none ∨
    ∃ rawCt st₂, let e := (s₁.idx (Party.senderOf t) + 1, rawCt)
      w.1.1.1 = some (.inr s₀, e) ∧ w.1.1.2.cache = hs₁.cache ∧ w.1.1.2.sessions = hs₁.sessions ∧
      w.2 = Function.update σ s₀ (some st₂) ∧ st₂.1.lastSentIdx = s₁.idx (Party.senderOf t) + 1 ∧
      ∀ st', SessStInv Δcka t
        (s₁.record (2 + Δcka) (Party.senderOf t) st' ⟨⟨Party.senderOf t, t, s₁.idx (Party.senderOf t) + 1⟩, pm, (hdr, e)⟩ false) st₂ := by
  let Pre (σ_m : ℕ → Option (IdealHSt Pt ℓ)) : Prop :=
    (σ_m s₀ = none ∧ s₁.idx (Party.senderOf t) = 0 ∧ (∀ r ∈ s₁.trans, r.pos.epoch ≠ t)) ∨
    ∃ st₁, σ_m s₀ = some st₁ ∧ st₁.1.lastSentIdx = s₁.idx (Party.senderOf t) ∧ SessStInv Δcka t s₁ st₁
  have hpre_st : ∀ σ_m st₁, Pre σ_m → ((σ_m s₀ = none ∧ ∃ b, st₁ = hInit b .unknown) ∨ σ_m s₀ = some st₁) →
      st₁.1.lastSentIdx = s₁.idx (Party.senderOf t) ∧ SessStInv Δcka t s₁ st₁ := by
    rintro σ_m st₁ (⟨hn, hidx0, hno_t⟩ | ⟨st', hsm, hls, hinv⟩) (⟨_, b, rfl⟩ | hsm')
    · exact ⟨hidx0.symm, SessStInv.of_idle (IdleSessInv.of_hInit b) hno_t⟩
    · rw [hn] at hsm'; cases hsm'
    · rw [hsm] at *; cases ‹_ = none›
    · rw [hsm] at hsm'; injection hsm' with heq; subst heq; exact ⟨hls, hinv⟩
  dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper] at hw
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hw
  suffices ∃ hs_mid rc_mid σ_mid,
      hs_mid.cache = hs₁.cache ∧ hs_mid.sessions = hs₁.sessions ∧ (∀ j, j ≠ s₀ → σ_mid j = σ j) ∧ Pre σ_mid ∧
      w ∈ support (runPubIdeal C ℓ encT idOf N false
        ((liftFSMultiDFBucket s₀ (CryptoGames.FSAEAD.transmitQuery hdr pm)).run hs_mid >>= fun p =>
          StateT.run (match p.1 with
          | none => pure none
          | some e => do
            modify fun (s : BucketHState Pt) =>
              let b := (s.book s₀).getD {}; let cnt' := b.fsCount + 1
              { s with book := Function.update s.book s₀ (some ({ b with fsCount := cnt', fsTrans := (cnt', hdr, e) :: b.fsTrans } : FSMultiBook Pt _)) }
            pure (some ((Sum.inr s₀ : SS256 ⊕ ℕ), e))) p.2) rc_mid σ_mid) by
    rcases this with ⟨hs_mid, rc_mid, σ_mid, hcache_mid, hse_mid, hσ_ne, hst₁_pre, hw_tr⟩
    rcases liftBucket_tr C ℓ encT idOf N s₀ hdr pm hs_mid _ rc_mid σ_mid w hw_tr with ⟨u, hu, hwu⟩
    rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ_mid s₀) hu with ⟨st₁, st₂, hu2, hst₁, hu_spec⟩
    rw [hu2] at hwu
    rcases hpre_st σ_mid st₁ hst₁_pre hst₁ with ⟨hls₁, hinv₁⟩
    rcases transmitHWith_hpIdeal_false_step_spec _ _ _ N ((hdr, pm.1), pm.2) st₁ st₂ u.1 hinv₁.1 hu_spec with
      ⟨rawCt, hu1, hend₂, hsc₂, hls₂, hit₂⟩
    simp only [hu1, hls₁, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal,
      simulateQ_pure, support_pure, Set.mem_singleton_iff] at hwu
    subst hwu
    have hupd_eq : Function.update σ_mid s₀ (some st₂) = Function.update σ s₀ (some st₂) := by
      ext j; by_cases hj : j = s₀
      · subst hj; simp
      · simp [Function.update_of_ne hj, hσ_ne j hj]
    exact Or.inr ⟨rawCt, st₂, rfl, hcache_mid, hse_mid, hupd_eq, hls₂.trans (congrArg (· + 1) hls₁),
      fun st' => hinv₁.of_transmit_record hep_s₁ hls₁ hend₂ hsc₂ hls₂ hit₂ st'⟩
  by_cases hcond : (!(s₁.safeCh (2 + Δcka) (Party.senderOf t)) && !((hs₁.book s₀).getD {}).sCorr) = true
  · have hnot_heal : healedBy s₁.tL (2 + Δcka) t = false := by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond; simpa [GameState.safeCh, hep_s₁] using hcond.1
    simp only [hcond, ↓reduceIte, StateT.run_bind] at hw
    rcases liftBucket_cs C ℓ encT idOf N s₀ hs₁ _ rc σ w hw with ⟨u, hu, hwu⟩
    rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ s₀) hu with ⟨st₀, st₁, hu2, hst₀, hu_cs⟩
    rw [hu2] at hwu
    rcases hpre_st σ st₀ hs₀_pre hst₀ with ⟨hls₀, hinv₀⟩
    rcases corruptSenderH_hpIdeal_false_step_spec (lChainPRG C.F) N st₀ st₁ u.1 hinv₀.1 hu_cs with
      ⟨hsome_res, hend₁, hsc₁, hls₁, hit₁⟩
    rcases Option.isSome_iff_exists.mp hsome_res with ⟨_, hu1⟩
    simp only [hu1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_modify, pure_bind] at hwu
    refine ⟨{ hs₁ with book := Function.update hs₁.book s₀ (some { (hs₁.book s₀).getD {} with sCorr := true }) },
      rc, Function.update σ s₀ (some st₁), rfl, rfl, (fun j hj => by simp [Function.update_of_ne hj]),
      Or.inr ⟨st₁, by simp, hls₁.trans hls₀, hinv₀.of_corruptSender rfl (fun _ h => h) hnot_heal hend₁ hsc₁ hls₁ hit₁⟩, ?_⟩
    refine Eq.mp (congrArg (fun k => w ∈ support (runPubIdeal C ℓ encT idOf N false k rc (Function.update σ s₀ (some st₁)))) ?_) hwu
    congr 1; funext p; rcases p with ⟨_ | _, _⟩ <;> simp [StateT.run_map, StateT.run_modify, StateT.run_pure]
  · simp only [Bool.not_eq_true] at hcond
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, Bool.not_true] at hw
    rw [StateT.run_bind] at hw
    refine ⟨hs₁, rc, σ, rfl, rfl, (fun _ _ => rfl), hs₀_pre, ?_⟩
    refine Eq.mp (congrArg (fun k => w ∈ support (runPubIdeal C ℓ encT idOf N false k rc σ)) ?_) hw
    congr 1; funext p; rcases p with ⟨_ | _, _⟩ <;> simp [StateT.run_map, StateT.run_modify, StateT.run_pure]

end BucketHookSteps

/-! ## 4. Oracle-Step Preservation (`vRecv`, `corrEPaperBucket`, `transmitEBucket`) -/

section BucketOracleSteps

private theorem EpochInv.accept_ne {q Δcka : ℕ} {tL : Option ℕ} {t u : ℕ} {P : Party}
    {es : BucketEState Pt ℓ} {st' : EndVP Pt} {pos : Pos} {hs' : BucketHState Pt}
    {σ σ' : ℕ → Option (IdealHSt Pt ℓ)}
    (hne : t ≠ u) (hpos_ep : pos.epoch = u) (hle_ep1 : u ≤ es.g.epoch P + 1) (hnot_sends : P.sendsIn u = false)
    (hvS : st'.vS = (es.g.st P).vS) (hvR_t : st'.vR t = (es.g.st P).vR t)
    (hcur : u ≤ es.g.epoch P → st'.curCkaMsg = (es.g.st P).curCkaMsg)
    (hc : hs'.cache t = es.h.cache t) (hσ : ∀ j, j / q = t - healEpoch tL → σ' j = σ j)
    (hinv : EpochInv q Δcka tL t es σ) :
    EpochInv q Δcka tL t { es with g := es.g.accept P st' pos, h := hs' } σ' := by
  have hpos_ne_t : ∀ r : Record (MsgPub ℓ) (Fig8C Pt), r.pos.epoch = t → r.pos ≠ pos :=
    fun r hr_ep hp => hne (by rw [← hr_ep, hp, hpos_ep])
  have hvS_acc : ∀ Q, ((es.g.accept P st' pos).st Q).vS = (es.g.st Q).vS := fun Q => by
    by_cases hQ : Q = P <;> [ (rw [hQ]; simp [GameState.accept, GameState.delete, hvS]); simp [GameState.accept, GameState.delete, Function.update_of_ne hQ] ]
  have hvR_acc : ∀ Q, ((es.g.accept P st' pos).st Q).vR t = (es.g.st Q).vR t := fun Q => by
    by_cases hQ : Q = P <;> [ (rw [hQ]; simp [GameState.accept, GameState.delete, hvR_t]); simp [GameState.accept, GameState.delete, Function.update_of_ne hQ] ]
  rcases hinv.congr_block hc hσ with hbad | hcomp | hpre | ⟨s₀, hdiv, hep, hct_idx, hvS_eq, hvS_all, hunused, hnone_tr, hsome, hvR, hvR_ge, hpin⟩
  · exact Or.inl hbad
  · refine Or.inr (Or.inl ⟨?_, hcomp.2.1, ?_, (fun Q idx hblk => by rw [hvS_acc]; exact hcomp.2.2.2.1 Q idx hblk),
      (fun Q idx => by rw [hvR_acc]; exact hcomp.2.2.2.2.1 Q idx), hcomp.2.2.2.2.2⟩)
    · have h1 := hcomp.1; dsimp only at h1; by_cases hS : Party.senderOf t = P
      · simp only [GameState.accept, GameState.delete, hS, Function.update_self]; rw [hS] at h1; omega
      · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using h1
    · intro r hr hep; simp only [GameState.accept, GameState.delete, List.mem_filter, bne_iff_ne] at hr ⊢
      exact ⟨hcomp.2.2.1 r hr.1 hep, hpos_ne_t r hep⟩
  · refine Or.inr (Or.inr (Or.inl ⟨fun Q => ?_, hpre.2.1, hpre.2.2.1, (fun Q => by rw [hvR_acc]; exact hpre.2.2.2.1 Q),
      (fun Q idx hblk => by rw [hvS_acc]; exact hpre.2.2.2.2.1 Q idx hblk), hpre.2.2.2.2.2.1, hpre.2.2.2.2.2.2⟩))
    have h1 := hpre.1 Q; dsimp only at h1; by_cases hQ : Q = P
    · rw [hQ] at h1 ⊢; simp only [GameState.accept, GameState.delete, Function.update_self, hpos_ep]; omega
    · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using h1
  · dsimp only at hep hct_idx hvS_eq hvS_all hnone_tr hsome hvR hvR_ge hpin
    refine Or.inr (Or.inr (Or.inr ⟨s₀, hdiv, ?_, fun r hr hr_ep => hct_idx r (List.mem_filter.mp hr).1 hr_ep, ?_, ?_, hunused,
      fun hnone r hr hr_ep => hnone_tr hnone r (List.mem_filter.mp hr).1 hr_ep,
      fun st hst => (hsome st hst).of_accept_ne (fun he => hne (he.symm.trans hpos_ep)),
      fun Q v0 hv0 => hvR Q v0 (hvR_acc Q ▸ hv0), ?_, ?_⟩))
    · by_cases hS : Party.senderOf t = P
      · simp only [GameState.accept, GameState.delete, hS, Function.update_self]; rw [hS] at hep; omega
      · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using hep
    · intro hep_acc; rw [hvS_acc]; by_cases hS : Party.senderOf t = P
      · simp only [GameState.accept, GameState.delete, hS, Function.update_self, hpos_ep] at hep_acc; rw [hS] at hep
        exact hvS_eq (by rw [hS]; omega)
      · exact hvS_eq (by simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using hep_acc)
    · intro Q idx hblk hvSQ; rw [hvS_acc] at hvSQ
      rcases hvS_all Q idx hblk hvSQ with ⟨rfl, rfl, hsend⟩
      refine ⟨rfl, rfl, fun hsIn => ?_⟩
      by_cases hS : Party.senderOf t = P
      · simp only [GameState.accept, GameState.delete, hS, Function.update_self, hpos_ep] at hsIn ⊢
        have heq_ep : max (es.g.epoch P) u = es.g.epoch P := by
          rcases Nat.le_total (es.g.epoch P) u with hle | hle
          · rw [Nat.max_eq_right hle, hnot_sends] at hsIn; cases hsIn
          · exact Nat.max_eq_left hle
        rw [heq_ep] at hsIn ⊢; simpa [hS] using hsend (by simpa [hS] using hsIn)
      · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using
          hsend (by simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using hsIn)
    · intro hge; rw [hvR_acc]; by_cases hR : Party.receiverOf t = P
      · simp only [GameState.accept, GameState.delete, hR, Function.update_self, hpos_ep] at hge; exact hvR_ge (by rw [hR]; omega)
      · exact hvR_ge (by simpa [GameState.accept, GameState.delete, Function.update_of_ne hR] using hge)
    · intro ht_pos; rcases hpin ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
      refine ⟨Tc, σc, k, hc_Tc, fun hep_acc => ?_, fun r hr hr_ep => htr_Tc r (List.mem_filter.mp hr).1 hr_ep⟩
      by_cases hS : Party.senderOf t = P
      · simp only [GameState.accept, GameState.delete, hS, Function.update_self, hpos_ep] at hep_acc ⊢; rw [hS] at hep
        rw [hcur (by omega)]; exact hS ▸ hcur_Tc (by rw [hS]; omega)
      · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using
          hcur_Tc (by simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using hep_acc)

private theorem vRecv_bucket_step
    (q N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (hq : 1 ≤ q) (hΔb : 2 ≤ Δbucket)
    (hk : BucketHooks Pt ℓ)
    (hfr_eq : hk.fsRecv = (mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).fsRecv)
    (hsr_spec : ∀ t_recv P ctx γ σr Tn hs, (hs.sessions t_recv).length < q →
      CoinOnly (StartRecvPost q Δbucket qep tL par t_recv ctx Tn hs) C ℓ encT idOf N
        ((hk.startRecv ctx P t_recv γ σr Tn).run hs))
    (rem' : ℕ) (P : Party) (es : BucketEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : BucketActive q Δcka Δbucket qep tL par (rem' + 1) (es, none) σ)
    (c : Fig8C Pt) (rec : Option (Record (MsgPub ℓ) (Fig8C Pt)))
    (hcall : es.g.safeInj (2 + Δcka) = true ∨ ∃ r_hdr ∈ es.g.trans, r_hdr.ct.1 = c.1)
    (w : ((Option (Option (EndVP Pt × ℕ × ℕ × MsgPub ℓ)) × BucketHState Pt) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false ((vRecv hk es.g P (es.g.st P) c rec).run es.h) rc σ)) :
    w.1.1.1 = none ∨
    (w.1.1.1 = some none ∧ BucketActive q Δcka Δbucket qep tL par rem' ({ es with h := w.1.1.2 }, none) w.2) ∨
    ∃ st' i' m',
      w.1.1.1 = some (some (st', c.1.1, i', m')) ∧
      (rec = none → (es.g.inTransit P.other c).isSome = false →
        IsTargetEpoch Δcka Δbucket qep tL par c.1.1 → ¬ EpochBad tL c.1.1 es.g →
        es.g.trivial (2 + Δcka) ⟨P.other, c.1.1, i'⟩ = true) ∧
      (rec = none → (es.g.inTransit P.other c).isSome = false →
        BucketActive q Δcka Δbucket qep tL par rem' ({ es with h := w.1.1.2 }, none) w.2) ∧
      (∀ pos : Pos, pos.epoch = c.1.1 →
        ((rec = none ∧ (es.g.inTransit P.other c).isSome = false) ∨
          (∃ r ∈ es.g.trans, rec = some r ∧ r.pos = pos ∧ r.ct = c)) →
        BucketActive q Δcka Δbucket qep tL par rem' ({ es with g := es.g.accept P st' pos, h := w.1.1.2 }, none) w.2) := by
  have _ := hq
  rcases hact with ⟨_, hwf, hep_inv⟩
  dsimp only at hwf hep_inv
  unfold vRecv at hw
  have hidP := hwf.hid P; have htcurP := hwf.htcur P
  set u := c.1.1 with hu_def
  by_cases hguard : (P.sendsIn u || decide (es.g.epoch P + 1 < u)) = true
  · simp only [hidP, htcurP, hguard, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw; exact Or.inr (Or.inl ⟨rfl, ⟨rfl, hwf.mono_rem (Nat.le_succ rem'), hep_inv⟩⟩)
  · simp only [hidP, htcurP] at hw
    rcases Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hguard) with ⟨hnot_sends, hnot_gt⟩
    have hle_ep1 : u ≤ es.g.epoch P + 1 := Nat.le_of_not_lt (of_decide_eq_false hnot_gt)
    have hP_recv : P = Party.receiverOf u ∧ P.other = Party.senderOf u := by
      rcases Nat.mod_two_eq_zero_or_one u with hmod | hmod <;> cases P <;>
        simp [Party.sendsIn, Party.receiverOf, Party.senderOf, Party.other, hmod] at hnot_sends ⊢
    have hP_ne_send : P ≠ Party.senderOf u := by
      rw [hP_recv.1]; rcases Nat.mod_two_eq_zero_or_one u with hmod | hmod <;> simp [Party.receiverOf, Party.senderOf, hmod]
    simp only [hnot_sends, Bool.false_or, hnot_gt, Bool.false_eq_true, ↓reduceIte] at hw
    have hwf_accept_base : ∀ (st' : EndVP Pt) (pos : Pos) (hs' : BucketHState Pt),
        pos.epoch = u → GlobalBucketWF q Δbucket qep tL par rem' { es with h := hs' } →
        st'.id = P → st'.tcur = max (es.g.epoch P) u → st'.vS = (es.g.st P).vS →
        (∀ u', u' ≠ u → st'.vR u' = (es.g.st P).vR u') →
        (∀ sIdx, st'.vR u = some (.inr sIdx) → inStage2BucketGen Δbucket tL par u = true ∧ u ≤ qep + 1 ∧ sIdx / q = u - healEpoch tL) →
        GlobalBucketWF q Δbucket qep tL par rem' { es with g := es.g.accept P st' pos, h := hs' } := by
      intro st' pos hs' hpos_ep hwf' hid' htcur' hvS' hvR_ne' hvR_u'
      exact { hwf' with
        hid := fun Q => by
          by_cases hQ : Q = P <;> [ (subst hQ; simp [GameState.accept, GameState.delete, hid']);
            (simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ]; exact hwf'.hid Q) ]
        htcur := fun Q => by
          by_cases hQ : Q = P <;> [ (subst hQ; simp [GameState.accept, GameState.delete, htcur', hpos_ep]);
            (simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ]; exact hwf'.htcur Q) ]
        hvR_blk := fun Q u' sIdx hvR => by
          by_cases hQ : Q = P
          · rw [hQ] at hvR; simp only [GameState.accept, GameState.delete, Function.update_self] at hvR
            by_cases hu' : u' = u
            · rw [hu'] at hvR ⊢; exact hvR_u' sIdx hvR
            · rw [hvR_ne' u' hu'] at hvR; exact hwf'.hvR_blk P u' sIdx hvR
          · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ] at hvR; exact hwf'.hvR_blk Q u' sIdx hvR
        hvS_blk := fun Q sIdx hvSQ => by
          have hvS_old : (es.g.st Q).vS = some (.inr sIdx) := by
            by_cases hQ : Q = P
            · rw [hQ] at hvSQ ⊢; simpa [GameState.accept, GameState.delete, hvS'] using hvSQ
            · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hvSQ
          rcases hwf'.hvS_blk Q sIdx hvS_old with ⟨u0, hle0, hsends0, hP0, hbk0, hqep0, hdiv0⟩
          dsimp only at hle0 hsends0
          refine ⟨u0, ?_, ?_, hP0, hbk0, hqep0, hdiv0⟩
          · by_cases hQ : Q = P
            · rw [hQ] at hle0 ⊢; simp only [GameState.accept, GameState.delete, Function.update_self]; omega
            · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hle0
          · intro hsIn; by_cases hQ : Q = P
            · rw [hQ] at hsIn hsends0 ⊢; simp only [GameState.accept, GameState.delete, Function.update_self, hpos_ep] at hsIn ⊢
              have hle_ep : u ≤ es.g.epoch P := by by_contra hgt; rw [show max (es.g.epoch P) u = u by omega, hnot_sends] at hsIn; cases hsIn
              rw [Nat.max_eq_left hle_ep] at hsIn ⊢; exact hsends0 hsIn
            · simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using
                hsends0 (by simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hsIn)
        htrans_wf := fun r hr => by
          simp only [GameState.accept, GameState.delete, List.mem_filter] at hr
          rcases hwf'.htrans_wf r hr.1 with ⟨h1, h2, h3, h4⟩; dsimp only at h1 h2 h3 h4
          refine ⟨h1, h2, ?_, ?_⟩
          · by_cases hS : r.pos.sender = P
            · rw [hS] at h3; simp only [GameState.accept, GameState.delete, hS, Function.update_self]; omega
            · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using h3
          · by_cases hS : r.pos.sender = P
            · intro hmax; rw [hS] at h4; simp only [GameState.accept, GameState.delete, hS, Function.update_self, hpos_ep] at hmax ⊢
              have hr_sends : P.sendsIn r.pos.epoch = true := by
                rw [← hS, h2]; rcases Nat.mod_two_eq_zero_or_one r.pos.epoch with hmod | hmod <;> simp [Party.senderOf, Party.sendsIn, hmod]
              have : r.pos.epoch ≠ u := fun he => by rw [he, hnot_sends] at hr_sends; cases hr_sends
              exact h4 (by omega)
            · simpa [GameState.accept, GameState.delete, Function.update_of_ne hS] using h4 }
    have hcont : ∀ (s₁ : EndVP Pt) (hs₁ : BucketHState Pt),
        GlobalBucketWF q Δbucket qep tL par rem' { es with h := hs₁ } → hs₁.cache = es.h.cache →
        s₁.id = P → s₁.tcur = max (es.g.epoch P) u → s₁.vS = (es.g.st P).vS →
        (u ≤ es.g.epoch P → s₁.curCkaMsg = (es.g.st P).curCkaMsg) →
        (∀ u', u' ≠ u → s₁.vR u' = (es.g.st P).vR u') →
        (∀ rs, s₁.vR u = some (.inl rs) → IsTargetEpoch Δcka Δbucket qep tL par u → ¬ EpochBad tL u es.g → EpochCompEntry q tL u es) →
        (∀ sIdx, s₁.vR u = some (.inr sIdx) →
          inStage2BucketGen Δbucket tL par u = true ∧ u ≤ qep + 1 ∧ sIdx / q = u - healEpoch tL ∧
          (IsTargetEpoch Δcka Δbucket qep tL par u → ¬ EpochBad tL u es.g →
            EpochCleanAt q Δcka tL u es σ ∧ SafeOrPinBucket Δcka u sIdx es)) →
        w ∈ support (runPubIdeal C ℓ encT idOf N false
          ((show HM _ _ _ from do
            match s₁.vR u with
            | none => return some none
            | some v =>
              match ← hk.fsRecv es.g P u v c.1 c.2 rec with
              | none => return none | some none => return some none
              | some (some (v', i, m)) => return some (some ({ s₁ with vR := Function.update s₁.vR u (some v') }, u, i, m))).run hs₁) rc σ) →
        w.1.1.1 = none ∨
        (w.1.1.1 = some none ∧ BucketActive q Δcka Δbucket qep tL par rem' ({ es with h := w.1.1.2 }, none) w.2) ∨
        ∃ st' i' m',
          w.1.1.1 = some (some (st', u, i', m')) ∧
          (rec = none → (es.g.inTransit P.other c).isSome = false →
            IsTargetEpoch Δcka Δbucket qep tL par u → ¬ EpochBad tL u es.g →
            es.g.trivial (2 + Δcka) ⟨P.other, u, i'⟩ = true) ∧
          (rec = none → (es.g.inTransit P.other c).isSome = false →
            BucketActive q Δcka Δbucket qep tL par rem' ({ es with h := w.1.1.2 }, none) w.2) ∧
          (∀ pos : Pos, pos.epoch = u →
            ((rec = none ∧ (es.g.inTransit P.other c).isSome = false) ∨
              (∃ r ∈ es.g.trans, rec = some r ∧ r.pos = pos ∧ r.ct = c)) →
            BucketActive q Δcka Δbucket qep tL par rem' ({ es with g := es.g.accept P st' pos, h := w.1.1.2 }, none) w.2) := by
      intro s₁ hs₁ hwf₁ hc₁ hid₁ htcur₁ hvS₁ hcur₁ hvR₁_ne hvR₁_inl hvR₁_inr hw_fs
      have hact₁ : BucketActive q Δcka Δbucket qep tL par rem' ({ es with h := hs₁ }, none) σ :=
        ⟨rfl, hwf₁, fun t ht => (hep_inv t ht).congr_block (congrFun hc₁ t) (fun _ _ => rfl)⟩
      cases hvRu : s₁.vR u with
      | none =>
        rw [hvRu] at hw_fs; simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fs
        subst hw_fs; exact Or.inr (Or.inl ⟨rfl, hact₁⟩)
      | some v =>
        cases v with
        | inl rs =>
          rw [hvRu, hfr_eq] at hw_fs; dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper] at hw_fs
          cases hdec : (EndFS Pt C ℓ encT idOf).receive rs c.1 c.2 with
          | none =>
            simp only [hdec, Option.map_none, StateT.run_pure, pure_bind, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fs
            subst hw_fs; exact Or.inr (Or.inl ⟨rfl, hact₁⟩)
          | some out =>
            rcases out with ⟨rs', i', m'⟩
            simp only [hdec, Option.map_some, StateT.run_pure, pure_bind, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fs
            subst hw_fs
            refine Or.inr (Or.inr ⟨_, i', m', rfl, ?_, fun _ _ => hact₁, ?_⟩)
            · intro _ _ htarg hnbad
              have hcomp := hvR₁_inl rs hvRu htarg hnbad
              rcases hcomp.2.1 with ⟨cur, htL_cur, hle_cur⟩
              have hnot_heal : healedBy es.g.tL (2 + Δcka) u = false := by simp only [healedBy, htL_cur, decide_eq_false_iff_not]; omega
              by_cases hany : (es.g.trans.any (fun r => r.pos == ⟨P.other, u, i'⟩)) = true
              · rcases List.any_eq_true.mp hany with ⟨r, hr_mem, hr_eq⟩
                rw [beq_iff_eq] at hr_eq
                unfold GameState.trivial
                rw [List.contains_iff_exists_mem_beq.mpr ⟨_, hr_eq ▸ hcomp.2.2.1 r hr_mem (congrArg Pos.epoch hr_eq), beq_self_eq_true _⟩, Bool.true_or]
              · simp only [Bool.not_eq_true] at hany; unfold GameState.trivial; rw [hany, hnot_heal]; simp
            · intro pos hpos_ep _
              refine ⟨rfl, hwf_accept_base _ pos hs₁ hpos_ep hwf₁ hid₁ htcur₁ hvS₁
                (fun u' hu' => by simp [Function.update_of_ne hu', hvR₁_ne u' hu']) (fun _ h => by simp at h), fun t ht => ?_⟩
              by_cases htu : t = u
              · rw [htu] at ht ⊢; by_cases hbad : EpochBad tL u es.g
                · exact Or.inl hbad
                · have hcomp := hvR₁_inl rs hvRu ht hbad
                  refine Or.inr (Or.inl ⟨by simpa [GameState.accept, GameState.delete, Function.update_of_ne hP_ne_send.symm] using hcomp.1, hcomp.2.1,
                    fun r hr hr_ep => by simp only [GameState.accept, GameState.delete, List.mem_filter, bne_iff_ne] at hr ⊢; exact ⟨hcomp.2.2.1 r hr.1 hr_ep, hr.2⟩,
                    fun Q idx hblk => by by_cases hQ : Q = P <;> [rw [hQ]; skip] <;> simpa [GameState.accept, GameState.delete, hvS₁, Function.update_of_ne, hQ] using hcomp.2.2.2.1 Q idx hblk,
                    fun Q idx => by by_cases hQ : Q = P <;> [ (rw [hQ]; simp [GameState.accept, GameState.delete]); simpa [GameState.accept, GameState.delete, Function.update_of_ne hQ] using hcomp.2.2.2.2.1 Q idx ],
                    fun Tc σc k optIdx hc => hcomp.2.2.2.2.2 Tc σc k optIdx (hc₁ ▸ hc)⟩)
              · exact EpochInv.accept_ne ℓ htu hpos_ep hle_ep1 hnot_sends hvS₁ (by dsimp only; rw [Function.update_of_ne htu]; exact hvR₁_ne t htu) hcur₁ (congrFun hc₁ t) (fun _ _ => rfl) (hep_inv t ht)
        | inr sIdx =>
          rcases hvR₁_inr sIdx hvRu with ⟨hbuck_u, hqep_u, hdiv_u, hclean_u⟩
          have hblk_ne : ∀ t, IsTargetEpoch Δcka Δbucket qep tL par t → t ≠ u →
              ∀ (σ' : ℕ → Option (IdealHSt Pt ℓ)), (∀ j, j ≠ sIdx → σ' j = σ j) → ∀ j, j / q = t - healEpoch tL → σ' j = σ j := fun t ht htu σ' hσ_ne j hj_div =>
            hσ_ne j fun hjeq => htu (block_eq_imp_epoch_eq hΔb ht.1 hbuck_u (hjeq ▸ hj_div) hdiv_u)
          rw [hvRu, hfr_eq] at hw_fs
          simp only [StateT.run_bind, runPubIdeal, simulateQ_bind, MonadAttach.mem_support_bind] at hw_fs
          rcases hw_fs with ⟨w_r, hw_r, hfin⟩
          by_cases hclean_cond : IsTargetEpoch Δcka Δbucket qep tL par u ∧ ¬ EpochBad tL u es.g
          · rcases hclean_cond with ⟨htarg_u, hnbad_u⟩
            rcases hclean_u htarg_u hnbad_u with ⟨hcl_u, hsp_u⟩
            rcases fsRecv_inr_bucket_step_post_core C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par
                u sIdx P es rc σ hdiv_u hcl_u hsp_u c.1 c.2 rec hs₁ w_r hw_r with
              hr_none | ⟨hr_rej, hc_r, hse_r, hσ_ne_r, hr_cl⟩ |
              ⟨i', m', s₀, st₀, st'_fs, hr_acc, hc_r, hse_r, rfl, hdiv_s₀, hle_s₀, hct_idx, hvS_eq, hvS_all, hunused, hvR_s₀, hvR_ge_s₀, hpin_s₀,
               h5₀, hσ_upd, hend', hls', hsc', hsub', hheal_f, hsrc⟩
            · simp only [hr_none, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hfin; subst hfin; exact Or.inl rfl
            · simp only [hr_rej, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hfin; subst hfin
              have hc_fin : w_r.1.1.2.cache = es.h.cache := hc_r.trans hc₁
              refine Or.inr (Or.inl ⟨rfl, rfl, hwf₁.of_h_eq hc_r hse_r, fun t ht => ?_⟩)
              by_cases htu : t = u
              · rw [htu] at ht ⊢; rcases hr_cl w_r.1.1.2 (congrFun hc_fin u) with hpre' | hidl'
                · exact Or.inr (Or.inr (Or.inl hpre'))
                · exact Or.inr (Or.inr (Or.inr hidl'))
              · exact (hep_inv t ht).congr_block (congrFun hc_fin t) (hblk_ne t ht htu w_r.2 hσ_ne_r)
            · simp only [hr_acc, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hfin; subst hfin
              have hc_fin : w_r.1.1.2.cache = es.h.cache := hc_r.trans hc₁
              have hwf_r := hwf₁.of_h_eq hc_r hse_r
              have hσ_ne_upd : ∀ j, j ≠ sIdx → w_r.2 j = σ j := fun j hj => by rw [hσ_upd, Function.update_of_ne hj]
              refine Or.inr (Or.inr ⟨_, i', m', rfl, ?_, ?_, ?_⟩)
              · intro _ hnot_tr _ _
                have hcontra_tr : ∀ r ∈ es.g.trans, r.pos.sender = Party.senderOf u → r.ct = c → False := fun r hr hsr hct => by
                  have := inTransit_isSome_of_mem hr (hP_recv.2.symm ▸ hsr) hct; rw [hnot_tr] at this; cases this
                have hnot_heal : healedBy es.g.tL (2 + Δcka) u = false := Bool.eq_false_iff.mpr fun hheal => by
                  rcases hheal_f hheal with ⟨r_fs, hr_fs, had, hct, _⟩
                  rcases (h5₀.2.2.2.1 hheal).2 r_fs hr_fs with ⟨_, hm⟩
                  exact hcontra_tr _ hm rfl (Prod.ext had hct)
                rw [hP_recv.2]
                by_cases hex : ∃ r ∈ es.g.trans, r.pos = ⟨Party.senderOf u, u, i'⟩
                · rcases hex with ⟨r, hr_mem, hr_pos⟩
                  by_cases hcomp : r.pos ∈ es.g.comp
                  · simp [GameState.trivial, hr_pos ▸ hcomp]
                  · rcases h5₀.2.2.2.2 r hr_mem (by rw [hr_pos]) hcomp with ⟨hc_f, hct_m⟩
                    rcases hsrc with ⟨r_fs, hr_fs, hidx, had, hct⟩ | hc_t
                    · exact (hcontra_tr r hr_mem (by rw [hr_pos]) ((hct_m r_fs hr_fs (by rw [hr_pos, hidx])).symm.trans (Prod.ext had hct))).elim
                    · rw [hr_pos] at hc_f; dsimp only at hc_f; rw [hc_f] at hc_t; cases hc_t
                · simp only [GameState.trivial, hnot_heal, Bool.not_false, Bool.and_true, Bool.or_eq_true]
                  right; rw [Bool.not_eq_true', List.any_eq_false]
                  intro r hr_mem; simp only [beq_iff_eq]; exact fun hr_pos => hex ⟨r, hr_mem, hr_pos⟩
              · intro _ hnot_tr; refine ⟨rfl, hwf_r, fun t ht => ?_⟩
                by_cases htu : t = u
                · rw [htu] at ht ⊢; rw [hσ_upd]
                  refine Or.inr (Or.inr (Or.inr ⟨sIdx, hdiv_s₀, hle_s₀, hct_idx, hvS_eq, ?_,
                    fun idx st hblk hne_idx hst_j => hunused idx st hblk hne_idx (by rwa [Function.update_of_ne hne_idx] at hst_j),
                    by intro hnone; simp at hnone, ?_, hvR_s₀, hvR_ge_s₀, fun hpos => by dsimp only; rw [hc_fin]; exact hpin_s₀ hpos⟩))
                  · intro Q idx hblk hvSQ; rcases hvS_all Q idx hblk hvSQ with ⟨rfl, rfl, hsend⟩
                    exact ⟨rfl, rfl, fun hsIn => let ⟨hep_t, hls_s⟩ := hsend hsIn; ⟨hep_t, Or.inr ⟨st'_fs, by simp, hls'.trans hls_s⟩⟩⟩
                  · intro st hst; simp only [Function.update_self, Option.some.injEq] at hst; subst hst
                    refine ⟨hend', fun r_fs hr_fs => let ⟨h1, h2⟩ := h5₀.2.1 r_fs (hsub' r_fs hr_fs); ⟨h1, hls' ▸ h2⟩,
                      fun r hr hep => hls' ▸ h5₀.2.2.1 r hr hep, ?_, fun r hr hep hnc => ?_⟩
                    · intro hheal; rcases hheal_f hheal with ⟨r_fs₀, hr_fs₀, had₀, hct₀, _⟩
                      rcases (h5₀.2.2.2.1 hheal).2 r_fs₀ hr_fs₀ with ⟨_, hm_c⟩
                      have := inTransit_isSome_of_mem hm_c hP_recv.2.symm (Prod.ext had₀ hct₀); rw [hnot_tr] at this; cases this
                    · rcases h5₀.2.2.2.2 r hr hep hnc with ⟨hc_f, hct_m⟩
                      exact ⟨by simpa [HState.isCompromised, hsc'] using hc_f, fun r_fs hr_fs => hct_m r_fs (hsub' r_fs hr_fs)⟩
                · exact (hep_inv t ht).congr_block (congrFun hc_fin t) (hblk_ne t ht htu w_r.2 hσ_ne_upd)
              · intro pos hpos_ep hcase_u
                refine ⟨rfl, hwf_accept_base _ pos w_r.1.1.2 hpos_ep hwf_r hid₁ htcur₁ hvS₁
                  (fun u' hu' => by simp [Function.update_of_ne hu', hvR₁_ne u' hu'])
                  (fun idx h => by simp only [Function.update_self, Option.some.injEq, Sum.inr.injEq] at h; subst h; exact ⟨hbuck_u, hqep_u, hdiv_u⟩), fun t ht => ?_⟩
                by_cases htu : t = u
                · rw [htu] at ht ⊢; rw [hσ_upd]
                  refine Or.inr (Or.inr (Or.inr ⟨sIdx, hdiv_s₀,
                    by simpa [GameState.accept, GameState.delete, Function.update_of_ne hP_ne_send.symm] using hle_s₀,
                    fun r hr hr_ep => hct_idx r (List.mem_filter.mp hr).1 hr_ep,
                    (fun hep_acc => by
                      simpa [GameState.accept, GameState.delete, Function.update_of_ne hP_ne_send.symm] using
                        hvS_eq (by simpa [GameState.accept, GameState.delete, Function.update_of_ne hP_ne_send.symm] using hep_acc)),
                    ?_, fun idx st hblk hne_idx hst_j => hunused idx st hblk hne_idx (by rwa [Function.update_of_ne hne_idx] at hst_j),
                    by intro hnone; simp at hnone, ?_, ?_, fun _ => by simp [← hP_recv.1, GameState.accept, GameState.delete], ?_⟩))
                  · intro Q idx hblk hvSQ
                    have hvS_old : (es.g.st Q).vS = some (.inr idx) := by
                      by_cases hQ : Q = P <;> [rw [hQ] at hvSQ ⊢; skip] <;> simpa [GameState.accept, GameState.delete, hvS₁, Function.update_of_ne, hQ] using hvSQ
                    rcases hvS_all Q idx hblk hvS_old with ⟨rfl, rfl, hsend⟩
                    refine ⟨rfl, rfl, fun hsIn => ?_⟩
                    simp only [GameState.accept, GameState.delete, Function.update_of_ne hP_ne_send.symm] at hsIn ⊢
                    rcases hsend hsIn with ⟨hep_t, hls_s⟩; exact ⟨hep_t, Or.inr ⟨st'_fs, by simp, hls'.trans hls_s⟩⟩
                  · intro st hst; simp only [Function.update_self, Option.some.injEq] at hst; subst hst
                    refine ⟨hend', fun r_fs hr_fs => let ⟨h1, h2⟩ := h5₀.2.1 r_fs (hsub' r_fs hr_fs); ⟨h1, hls' ▸ h2⟩,
                      fun r hr hr_ep => hls' ▸ h5₀.2.2.1 r (List.mem_filter.mp hr).1 hr_ep, ?_, ?_⟩
                    · intro hheal; rcases h5₀.2.2.2.1 hheal with ⟨hsc0, htr0⟩; rcases hheal_f hheal with ⟨r_fs₀, hr_fs₀, had₀, hct₀, hit_filt⟩
                      refine ⟨hsc'.trans hsc0, fun r_fs hr_fs => ?_⟩
                      rw [hit_filt, List.mem_filter, bne_iff_ne] at hr_fs; rcases htr0 r_fs hr_fs.1 with ⟨m0, hm0⟩
                      rcases hcase_u with ⟨_, hnot_tr⟩ | ⟨r_rec, hr_rec_mem, _, rfl, hct_rec⟩
                      · rcases htr0 r_fs₀ hr_fs₀ with ⟨_, hm_c⟩
                        have := inTransit_isSome_of_mem hm_c hP_recv.2.symm (Prod.ext had₀ hct₀); rw [hnot_tr] at this; cases this
                      · have hidx_rec : r_fs₀.idx = r_rec.pos.idx :=
                          ((h5₀.2.1 r_fs₀ hr_fs₀).1.symm.trans (congrArg Prod.fst hct₀)).trans
                            ((congrArg (fun x => x.2.1) hct_rec).symm.trans (hct_idx r_rec hr_rec_mem hpos_ep))
                        exact ⟨m0, List.mem_filter.mpr ⟨hm0, bne_iff_ne.mpr fun hp_eq => hr_fs.2 ((congrArg Pos.idx hp_eq).trans hidx_rec.symm)⟩⟩
                    · intro r hr hr_ep hnc; simp only [GameState.accept, GameState.delete, List.mem_filter, bne_iff_ne] at hr
                      rcases h5₀.2.2.2.2 r hr.1 hr_ep (fun hc0 => hnc (by simp [GameState.accept, GameState.delete, hc0, hr.2])) with ⟨hc_f, hct_m⟩
                      exact ⟨by simpa [HState.isCompromised, hsc'] using hc_f, fun r_fs hr_fs => hct_m r_fs (hsub' r_fs hr_fs)⟩
                  · intro Q v0 hv0; by_cases hQ : Q = P
                    · rw [hQ] at hv0; simp [GameState.accept, GameState.delete] at hv0; exact hv0.symm
                    · simp only [GameState.accept, GameState.delete, Function.update_of_ne hQ] at hv0; exact hvR_s₀ Q v0 hv0
                  · intro ht_pos; rcases hpin_s₀ ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
                    exact ⟨Tc, σc, k, (congrFun hc_fin u) ▸ hc_Tc,
                      (fun hep_acc => by
                        simpa [GameState.accept, GameState.delete, Function.update_of_ne hP_ne_send.symm] using
                          hcur_Tc (by simpa [GameState.accept, GameState.delete, Function.update_of_ne hP_ne_send.symm] using hep_acc)),
                      fun r hr hr_ep => htr_Tc r (List.mem_filter.mp hr).1 hr_ep⟩
                · exact EpochInv.accept_ne ℓ htu hpos_ep hle_ep1 hnot_sends hvS₁ (by dsimp only; rw [Function.update_of_ne htu]; exact hvR₁_ne t htu) hcur₁
                    (congrFun hc_fin t) (hblk_ne t ht htu w_r.2 hσ_ne_upd) (hep_inv t ht)
          · rcases fsRecv_inr_bucket_any_support C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par P u sIdx es.g c.1 c.2 rec hs₁ rc σ w_r hw_r with
              ⟨hc_r, hse_r, hσ_ne_r, hr_res⟩
            have hc_fin : w_r.1.1.2.cache = es.h.cache := hc_r.trans hc₁
            have hwf_r := hwf₁.of_h_eq hc_r hse_r
            have hact_r : BucketActive q Δcka Δbucket qep tL par rem' ({ es with h := w_r.1.1.2 }, none) w_r.2 :=
              ⟨rfl, hwf_r, fun t ht => if htu : t = u then htu ▸ Or.inl (Classical.byContradiction fun hnb => hclean_cond ⟨htu ▸ ht, hnb⟩)
                else (hep_inv t ht).congr_block (congrFun hc_fin t) (hblk_ne t ht htu w_r.2 hσ_ne_r)⟩
            rcases hr_res with hr_none | hr_rej | ⟨i', m', hr_acc⟩
            · simp only [hr_none, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hfin; subst hfin; exact Or.inl rfl
            · simp only [hr_rej, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hfin; subst hfin; exact Or.inr (Or.inl ⟨rfl, hact_r⟩)
            · simp only [hr_acc, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hfin; subst hfin
              refine Or.inr (Or.inr ⟨_, i', m', rfl, fun _ _ ht hnb => (hclean_cond ⟨ht, hnb⟩).elim, fun _ _ => hact_r, fun pos hpos_ep _ => ?_⟩)
              refine ⟨rfl, hwf_accept_base _ pos w_r.1.1.2 hpos_ep hwf_r hid₁ htcur₁ hvS₁
                (fun u' hu' => by simp [Function.update_of_ne hu', hvR₁_ne u' hu'])
                (fun idx h => by simp only [Function.update_self, Option.some.injEq, Sum.inr.injEq] at h; subst h; exact ⟨hbuck_u, hqep_u, hdiv_u⟩), fun t ht => ?_⟩
              by_cases htu : t = u
              · rw [htu] at ht ⊢; exact Or.inl (Classical.byContradiction fun hnb => hclean_cond ⟨ht, hnb⟩)
              · exact EpochInv.accept_ne ℓ htu hpos_ep hle_ep1 hnot_sends hvS₁ (by dsimp only; rw [Function.update_of_ne htu]; exact hvR₁_ne t htu) hcur₁
                  (congrFun hc_fin t) (hblk_ne t ht htu w_r.2 hσ_ne_r) (hep_inv t ht)
    by_cases hnext : u = es.g.epoch P + 1
    · simp only [hnext, ↓reduceIte] at hw
      cases hc2 : c.1.2 with
      | none =>
        simp only [hc2, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
        subst hw; exact Or.inr (Or.inl ⟨rfl, ⟨rfl, hwf.mono_rem (Nat.le_succ rem'), hep_inv⟩⟩)
      | some Tn =>
        simp only [hc2, StateT.run_bind, runPubIdeal, simulateQ_bind, MonadAttach.mem_support_bind] at hw
        rcases hw with ⟨w_sr, hw_sr, hw_tail⟩
        have hu_pos : 1 ≤ es.g.epoch P + 1 := by omega
        have hlen_u : (es.h.sessions (es.g.epoch P + 1)).length < q := by have := hwf.hsess_pos (es.g.epoch P + 1) hu_pos; omega
        rcases hsr_spec (es.g.epoch P + 1) P es.g (es.g.st P).γ (es.g.st P).root Tn es.h hlen_u rc σ w_sr hw_sr with
          ⟨⟨hc_sr, _, hlen_sr, hse_sr, hres_sr⟩, hrc_sr, hσ_sr⟩
        rw [hrc_sr, hσ_sr] at hw_tail
        have hwf₁ : GlobalBucketWF q Δbucket qep tL par rem' { es with h := w_sr.1.1.2 } :=
          { hwf with
            hsess_zero := by rw [hse_sr 0 (by omega)]; exact hwf.hsess_zero
            hsess_pos := fun u' hu' => by
              dsimp only; by_cases heq : u' = es.g.epoch P + 1
              · rw [heq]; have := hwf.hsess_pos (es.g.epoch P + 1) hu_pos; omega
              · rw [hse_sr u' heq]; have := hwf.hsess_pos u' hu'; omega
            hcache_blk := fun u' Tc σc k idx hc => hwf.hcache_blk u' Tc σc k idx (hc_sr ▸ hc) }
        rcases hres_sr with hr_none | hr_snone | ⟨γ', σr', rsv, hr_ok, hr_cases⟩
        · simp only [hr_none, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_tail; subst hw_tail; exact Or.inl rfl
        · simp only [hr_snone, StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_tail; subst hw_tail
          exact Or.inr (Or.inl ⟨rfl, ⟨rfl, hwf₁, fun t ht => (hep_inv t ht).congr_block (congrFun hc_sr t) (fun _ _ => rfl)⟩⟩)
        · simp only [hr_ok, pure_bind] at hw_tail
          let s₁' : EndVP Pt :=
            { id := P, root := σr', vS := (es.g.st P).vS, vR := Function.update (es.g.st P).vR (es.g.epoch P + 1) (some rsv),
              γ := γ', curCkaMsg := (es.g.st P).curCkaMsg, tcur := es.g.epoch P + 1 }
          refine hcont s₁' w_sr.1.1.2 hwf₁ hc_sr rfl (by dsimp [s₁']; rw [hnext]; omega) rfl (fun hle => absurd hle (by omega))
            (fun u' hu' => by dsimp [s₁']; simp [Function.update_of_ne (hnext ▸ hu')]) ?_ ?_ (by
              dsimp only [runPubIdeal, s₁']; rw [hnext]
              refine Eq.mp (congrArg (fun k => w ∈ support (runPubIdeal C ℓ encT idOf N false k rc σ)) ?_) hw_tail
              cases Function.update (es.g.st P).vR (es.g.epoch P + 1) (some rsv) (es.g.epoch P + 1) with
              | none => simp [StateT.run_pure]
              | some v => simp only [StateT.run_bind]; congr 1; funext r; rcases r with ⟨_ | ⟨_ | ⟨_, _, _⟩⟩, _⟩ <;> simp [StateT.run_pure])
          · intro rs hvRu htarg_u hnbad_u; simp only [s₁', hnext, Function.update_self, Option.some.injEq] at hvRu; subst hvRu
            rcases hep_inv u htarg_u with hbad | hcomp | hpre | ⟨s₀, hidl⟩
            · exact (hnbad_u hbad).elim
            · exact hcomp
            · exfalso; rcases hr_cases with ⟨_, _, _, hc_hit, _⟩ | ⟨_, _, _, ⟨hpl_t, _⟩ | ⟨_, _, h_eq, _⟩⟩
              · rw [← hnext, hpre.2.2.2.2.2.1] at hc_hit; cases hc_hit
              · rw [hpre.2.2.1] at hpl_t; cases hpl_t
              · cases h_eq
            · exfalso; rcases hidl.2.2.2.2.2.2.2.2.2.2 (by omega) with ⟨Tc, σc_i, k_i, hc_Tc, _, htr_Tc⟩
              rcases hr_cases with ⟨_, _, _, hc_hit, ⟨hnone_opt, _⟩ | ⟨_, _, h_eq⟩⟩ | ⟨hne_c, _, _, ⟨hpl_t, _⟩ | ⟨_, _, h_eq, _⟩⟩
              · rw [← hnext, hc_Tc] at hc_hit; injection hc_hit with hq_eq
                have := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hq_eq).2).2).2; rw [hnone_opt] at this; cases this
              · cases h_eq
              · rcases hcall with hsafe | ⟨r_hdr, hr_mem, hr_ct1⟩
                · have hpl_f := (healedBy_iff_postLeakDFBucket_false htarg_u.2.1 hwf.htL_mem hnbad_u).mp (hnext ▸ healedBy_of_safeInj_next hsafe)
                  rw [hpl_f] at hpl_t; cases hpl_t
                · have hr_ep : r_hdr.pos.epoch = u := (hwf.htrans_wf r_hdr hr_mem).1.trans (congrArg Prod.fst hr_ct1)
                  have hTc_eq : Tn = Tc := Option.some.inj (((congrArg Prod.snd hr_ct1).trans hc2).symm.trans (htr_Tc r_hdr hr_mem hr_ep))
                  subst hTc_eq; exact hne_c σc_i k_i (some s₀) (hnext ▸ hc_Tc)
              · cases h_eq
          · intro sIdx hvRu; simp only [s₁', hnext, Function.update_self, Option.some.injEq] at hvRu; subst hvRu
            rcases hr_cases with ⟨σc, k, _, hc_hit, ⟨_, _, h_eq⟩ | ⟨_, rfl, h_eq⟩⟩ | ⟨_, hle_q, hbk_q, ⟨_, _, h_eq⟩ | ⟨hpl_f, _, h_eq, hdiv_q⟩⟩
            · cases h_eq
            · injection h_eq with hs_eq; subst hs_eq
              rcases hwf.hcache_blk (es.g.epoch P + 1) Tn σc k sIdx hc_hit with ⟨_, hbk_c, hqep_c, hdiv_c⟩
              refine ⟨hnext ▸ hbk_c, hnext ▸ hqep_c, hnext ▸ hdiv_c, fun htarg_u hnbad_u => ⟨?_, ?_⟩⟩
              · rcases hep_inv u htarg_u with hbad | hcomp | hpre | hidl
                · exact (hnbad_u hbad).elim
                · cases hcomp.2.2.2.2.2 Tn σc k (some sIdx) (hnext ▸ hc_hit)
                · exact Or.inl hpre
                · exact Or.inr hidl
              · rcases hcall with hsafe | ⟨r_hdr, hr_mem, hr_ct1⟩
                · exact Or.inl (hnext ▸ healedBy_of_safeInj_next hsafe)
                · exact Or.inr (Or.inr ⟨by omega, ⟨r_hdr, hr_mem, (hwf.htrans_wf r_hdr hr_mem).1.trans (congrArg Prod.fst hr_ct1)⟩, Tn, σc, k, hnext ▸ hc_hit⟩)
            · cases h_eq
            · injection h_eq with hs_eq; subst hs_eq
              refine ⟨hnext ▸ hbk_q, hnext ▸ hle_q, hnext ▸ hdiv_q, fun htarg_u hnbad_u => ?_⟩
              have hheal_u := (healedBy_iff_postLeakDFBucket_false htarg_u.2.1 hwf.htL_mem hnbad_u).mpr hpl_f
              refine ⟨?_, Or.inl hheal_u⟩
              rcases hep_inv u htarg_u with hbad | hcomp | hpre | hidl
              · exact (hnbad_u hbad).elim
              · rcases hcomp.2.1 with ⟨_, htL_cur, _⟩; simp only [healedBy, htL_cur, decide_eq_true_eq] at hheal_u; omega
              · exact Or.inl hpre
              · exact Or.inr hidl
    · have hle_cur : u ≤ es.g.epoch P := by omega
      simp only [hnext, ↓reduceIte, pure_bind] at hw
      refine hcont (es.g.st P) es.h (hwf.mono_rem (Nat.le_succ rem')) rfl hidP
        (htcurP.trans (Nat.max_eq_left hle_cur).symm) rfl (fun _ => rfl) (fun _ _ => rfl) ?_ ?_ (by
          dsimp only; refine Eq.mp (congrArg (fun k => w ∈ support (runPubIdeal C ℓ encT idOf N false k rc σ)) ?_) hw
          cases (es.g.st P).vR u with
          | none => simp [StateT.run_pure]
          | some v => simp only [StateT.run_bind]; congr 1; funext r; rcases r with ⟨_ | ⟨_ | ⟨_, _, _⟩⟩, _⟩ <;> simp [StateT.run_pure])
      · intro rs hvRu htarg_u hnbad_u; rcases hep_inv u htarg_u with hbad | hcomp | hpre | ⟨_, hidl⟩
        · exact (hnbad_u hbad).elim
        · exact hcomp
        · rw [hpre.2.2.2.1 P] at hvRu; cases hvRu
        · cases hidl.2.2.2.2.2.2.2.2.1 P (.inl rs) hvRu
      · intro sIdx hvRu; rcases hwf.hvR_blk P u sIdx hvRu with ⟨hbk_u, hqep_u, hdiv_u⟩
        refine ⟨hbk_u, hqep_u, hdiv_u, fun htarg_u hnbad_u => ?_⟩
        rcases hep_inv u htarg_u with hbad | hcomp | hpre | hidl
        · exact (hnbad_u hbad).elim
        · exact (hcomp.2.2.2.2.1 P sIdx hvRu).elim
        · exact ⟨Or.inl hpre, Or.inr (Or.inl ⟨P, hvRu⟩)⟩
        · exact ⟨Or.inr hidl, Or.inr (Or.inl ⟨P, hvRu⟩)⟩

private theorem corrEPaperBucket_bucket_step
    (q N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (hq : 1 ≤ q) (hΔb : 2 ≤ Δbucket)
    (hk : BucketHooks Pt ℓ)
    (hrv_spec : ∀ ctx P vp hs rc σ w,
      w ∈ support (runPubIdeal C ℓ encT idOf N false ((hk.reveal ctx P vp).run hs) rc σ) →
      w.1.1.1 = none ∨
      w ∈ support (runPubIdeal C ℓ encT idOf N false
        (((mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).reveal ctx P vp).run hs) rc σ))
    (rem' : ℕ) (P : Party) (es : BucketEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : BucketActive q Δcka Δbucket qep tL par (rem' + 1) (es, none) σ)
    (w : ((Option (Fig8St Pt) × BucketEState Pt ℓ) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false ((corrEPaperBucket hk P).run es) rc σ)) :
    w.1.1.2.abort = true ∨
    (w.1.1.2.g.win = false ∧ BucketActive q Δcka Δbucket qep tL par rem' (w.1.1.2, none) w.2) := by
  let _ := hq
  dsimp only [BucketActive] at hact
  rcases hact with ⟨_, hwf, hep_inv⟩
  simp only [corrEPaperBucket, StateT.run_bind, StateT.run_get, pure_bind] at hw
  split_ifs at hw with hguard
  · simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw; exact Or.inr ⟨hwf.hwin, rfl, hwf.mono_rem (Nat.le_succ rem'), hep_inv⟩
  · rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw with ⟨w_h, hw_h, hw_fin⟩
    rcases hrv_spec es.g P (es.g.st P) es.h rc σ w_h hw_h with hnone_rv | hw_h_std
    · simp only [hnone_rv, abortE, StateT.run_bind, StateT.run_modify, pure_bind,
        StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
      subst hw_fin; exact Or.inl rfl
    · dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper] at hw_h_std
      let l_corr := max (es.g.epoch .A) (es.g.epoch .B)
      have hwf_after : ∀ hs' : BucketHState Pt, hs'.cache = es.h.cache → hs'.sessions = es.h.sessions →
          GlobalBucketWF q Δbucket qep tL par rem' { es with g := es.g.afterCorr P, h := hs' } := fun hs' hc hse =>
        { hwf with
          htL_mem := fun cur hcur => tL_mem_of_leak l_corr cur hcur
          hsess_zero := hse ▸ hwf.hsess_zero
          hsess_pos := fun u hu => by dsimp only; rw [hse]; have := hwf.hsess_pos u hu; omega
          hcache_blk := fun u Tc σc k idx h1 => hwf.hcache_blk u Tc σc k idx (hc ▸ h1) }
      have hpres_untouched : ∀ (hs' : BucketHState Pt) (σ' : ℕ → Option (IdealHSt Pt ℓ)) (t : ℕ),
          IsTargetEpoch Δcka Δbucket qep tL par t → hs'.cache = es.h.cache →
          (∀ sIdx, sIdx / q = t - healEpoch tL → σ' sIdx = σ sIdx) →
          EpochInv q Δcka tL t { es with g := es.g.afterCorr P, h := hs' } σ' := by
        intro hs' σ' t ht hc_eq hσ_blk
        rcases hep_inv t ht with hbad | hcomp | hpre | ⟨s₀, hidl⟩
        · exact Or.inl (EpochBad.of_sub_leaks hbad fun lk hlk => by simp [GameState.afterCorr, GameState.leak, hlk])
        · refine Or.inr (Or.inl ⟨hcomp.1, ?_, fun r0 hr0 hep0 => by simp [GameState.afterCorr, GameState.leak, hcomp.2.2.1 r0 hr0 hep0],
            hcomp.2.2.2.1, hcomp.2.2.2.2.1, by simpa only [hc_eq] using hcomp.2.2.2.2.2⟩)
          rcases hcomp.2.1 with ⟨cur0, hcur0, hle0⟩
          exact ⟨max cur0 l_corr, by simp [GameState.afterCorr, GameState.leak, maxOpt, hcur0, l_corr], le_trans hle0 (Nat.le_max_left _ _)⟩
        · have hl_lt_t : l_corr < t := Nat.max_lt.mpr ⟨hpre.1 .A, hpre.1 .B⟩
          have hlk'_lt_t : maxOpt es.g.tL l_corr < t := by
            cases htL_es : es.g.tL with
            | none => simpa [maxOpt] using hl_lt_t
            | some cur0 => simpa [maxOpt] using Nat.max_lt.mpr ⟨hpre.2.1 cur0 htL_es, hl_lt_t⟩
          cases hlt_c : ltOpt tL (maxOpt es.g.tL l_corr) with
          | true => exact Or.inl ⟨maxOpt es.g.tL l_corr, by simp [GameState.afterCorr, GameState.leak, l_corr], hlt_c, hlk'_lt_t⟩
          | false =>
            refine Or.inr (Or.inr (Or.inl ⟨hpre.1, fun cur' hcur' => by
              simp only [GameState.afterCorr, GameState.leak, Option.some.injEq] at hcur'; subst hcur'; exact hlk'_lt_t,
              by simpa [postLeakDFBucket, GameState.afterCorr, GameState.leak, l_corr] using hlt_c,
              hpre.2.2.2.1, hpre.2.2.2.2.1, by simpa only [hc_eq] using hpre.2.2.2.2.2.1,
              fun sIdx st hblk hst => hpre.2.2.2.2.2.2 sIdx st hblk ((hσ_blk sIdx hblk) ▸ hst)⟩))
        · rcases hidl with ⟨hdiv, hep, hct_idx, hvS_eq, hvS_all, hunused, hnone_tr, hsome, hvR, hvR_ge, hpin⟩
          have hs₀_eq : σ' s₀ = σ s₀ := hσ_blk s₀ hdiv
          refine Or.inr (Or.inr (Or.inr ⟨s₀, hdiv, hep, hct_idx, hvS_eq,
            fun Q sIdx hblk hvS => let ⟨hQ, hsIdx, hsends⟩ := hvS_all Q sIdx hblk hvS; ⟨hQ, hsIdx, hs₀_eq ▸ hsends⟩,
            fun sIdx st hblk hne hst => hunused sIdx st hblk hne ((hσ_blk sIdx hblk) ▸ hst),
            hs₀_eq ▸ hnone_tr,
            fun st hst => (hsome st (hs₀_eq ▸ hst)).of_leak_comp rfl
              (fun _ hc => by simp [GameState.afterCorr, GameState.leak, hc])
              (fun hh => healedBy_of_leak _ l_corr (2 + Δcka) t hh),
            hvR, hvR_ge, fun hpos => by simpa only [hc_eq, GameState.afterCorr, GameState.leak] using hpin hpos⟩))
      cases hvSP : (es.g.st P).vS with
      | none =>
        simp only [hvSP, pure_bind] at hw_h_std
        split at hw_h_std <;> simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_h_std <;> subst hw_h_std
        · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
          subst hw_fin; exact Or.inl rfl
        · simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
          subst hw_fin; exact Or.inr ⟨hwf.hwin, rfl, hwf_after es.h rfl rfl, fun t ht => hpres_untouched es.h σ t ht rfl (fun _ _ => rfl)⟩
      | some vS0 =>
        cases vS0 with
        | inl _ =>
          simp only [hvSP, pure_bind] at hw_h_std
          split at hw_h_std <;> simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_h_std <;> subst hw_h_std
          · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
            subst hw_fin; exact Or.inl rfl
          · simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
            subst hw_fin; exact Or.inr ⟨hwf.hwin, rfl, hwf_after es.h rfl rfl, fun t ht => hpres_untouched es.h σ t ht rfl (fun _ _ => rfl)⟩
        | inr sIdx =>
          rcases hwf.hvS_blk P sIdx hvSP with ⟨u_P, huP_le, _, _, hbuck_uP, _, hdiv_uP⟩
          simp only [hvSP, StateT.run_bind] at hw_h_std
          rcases liftBucket_cs C ℓ encT idOf N sIdx es.h _ rc σ w_h hw_h_std with ⟨u, hu, hwu⟩
          rcases idealLazyImpl_support_cases C ℓ encT idOf N false _ (σ sIdx) hu with ⟨st₀, st_new, hu2, hst₀, hu_cs⟩
          rcases u with ⟨res_cs, st_cs⟩
          dsimp only at hu2; subst hu2
          cases res_cs with
          | none =>
            simp only [StateT.run_pure, pure_bind, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hwu
            subst hwu
            simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
            subst hw_fin; exact Or.inl rfl
          | some ss_out =>
            simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hwu
            split at hwu <;> simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hwu <;> subst hwu
            · simp only [abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
              subst hw_fin; exact Or.inl rfl
            · simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
              subst hw_fin; dsimp only
              refine Or.inr ⟨hwf.hwin, rfl, hwf_after _ rfl rfl, fun t ht => ?_⟩
              by_cases heq_ut : u_P = t
              · subst heq_ut
                rcases hep_inv u_P ht with hbad | hcomp | hpre | ⟨s₀, hdiv, hep, hct_idx, hvS_eq, hvS_all, hunused, hnone_tr, hsome, hvR, hvR_ge, hpin⟩
                · exact Or.inl (EpochBad.of_sub_leaks hbad fun lk hlk => by simp [GameState.afterCorr, GameState.leak, hlk])
                · exact (hcomp.2.2.2.1 P sIdx hdiv_uP hvSP).elim
                · exact (hpre.2.2.2.2.1 P sIdx hdiv_uP hvSP).elim
                · rcases hvS_all P sIdx hdiv_uP hvSP with ⟨_, rfl, _⟩
                  have hnot_heal_after : healedBy (es.g.afterCorr P).tL (2 + Δcka) u_P = false := by
                    have hle_c : u_P ≤ l_corr := le_trans huP_le (by cases P <;> [exact Nat.le_max_left _ _; exact Nat.le_max_right _ _])
                    cases htL_es : es.g.tL <;> simp [GameState.afterCorr, GameState.leak, maxOpt, htL_es, healedBy] <;> omega
                  have hst0_inv : SessStInv Δcka u_P es.g st₀ ∧
                      (σ sIdx = none → st₀.1.lastSentIdx = 0) ∧ (∀ st_ex, σ sIdx = some st_ex → st₀ = st_ex) := by
                    rcases hst₀ with ⟨hn, b, rfl⟩ | hsm
                    · exact ⟨SessStInv.of_idle (IdleSessInv.of_hInit b) (hnone_tr hn), fun _ => rfl, fun _ h => by rw [hn] at h; cases h⟩
                    · exact ⟨hsome st₀ hsm, (fun h => by rw [hsm] at h; cases h), fun _ h => Option.some.inj (hsm.symm.trans h)⟩
                  rcases corruptSenderH_hpIdeal_false_step_spec (lChainPRG C.F) N st₀ st_new (some ss_out) hst0_inv.1.1 hu_cs with
                    ⟨_, hend₁, hsc₁, hls₁, hit₁⟩
                  refine Or.inr (Or.inr (Or.inr ⟨sIdx, hdiv, hep, hct_idx, hvS_eq, ?_, ?_, by intro h; simp at h, ?_, hvR, hvR_ge,
                    fun hpos => by simpa only [GameState.afterCorr, GameState.leak] using hpin hpos⟩))
                  · intro Q idx hblkQ hvSQ; rcases hvS_all Q idx hblkQ hvSQ with ⟨rfl, rfl, hsendQ⟩
                    refine ⟨rfl, rfl, fun hsIn => ?_⟩
                    rcases hsendQ hsIn with ⟨hep_t, ⟨hnone, hidx0⟩ | ⟨st_ex, hsome_ex, hls_ex⟩⟩
                    · exact ⟨hep_t, Or.inr ⟨st_new, by simp, hls₁.trans ((hst0_inv.2.1 hnone).trans hidx0.symm)⟩⟩
                    · cases hst0_inv.2.2 st_ex hsome_ex
                      exact ⟨hep_t, Or.inr ⟨st_new, by simp, hls₁.trans hls_ex⟩⟩
                  · intro idx st hblk_i hne_i hst_i; rw [Function.update_of_ne hne_i] at hst_i; exact hunused idx st hblk_i hne_i hst_i
                  · intro st hst; simp only [Function.update_self, Option.some.injEq] at hst; subst hst
                    exact hst0_inv.1.of_corruptSender rfl (fun _ hc => by simp [GameState.afterCorr, GameState.leak, hc])
                      hnot_heal_after hend₁ hsc₁ hls₁ hit₁
              · exact hpres_untouched _ _ t ht rfl fun j hj_blk =>
                  Function.update_of_ne (fun h : j = sIdx => heq_ut (block_eq_imp_epoch_eq hΔb hbuck_uP ht.1 hdiv_uP (h ▸ hj_blk))) _ _

private theorem globalBucketWF_of_record
    {ℓ q Δcka Δbucket qep rem' u : ℕ} {tL : Option ℕ} {par : Bool} {P : Party}
    {es : BucketEState Pt ℓ} {s₁ : EndCtx Pt ℓ} {st' : EndVP Pt} {pm : MsgPub ℓ} {c : Fig8C Pt}
    {hs' : BucketHState Pt}
    (hwf : GlobalBucketWF q Δbucket qep tL par (rem' + 1) es)
    (hs₁_win : s₁.win = false) (hs₁_st : s₁.st = es.g.st) (hs₁_tr : s₁.trans = es.g.trans)
    (hs₁_epP : s₁.epoch P = u) (hs₁_epQ : ∀ Q, Q ≠ P → s₁.epoch Q = es.g.epoch Q)
    (hs₁_ep_mono : ∀ Q, es.g.epoch Q ≤ s₁.epoch Q) (hs₁_idxQ : ∀ Q, Q ≠ P → s₁.idx Q = es.g.idx Q)
    (hs₁_tL_mem : ∀ cur, s₁.tL = some cur → cur ∈ s₁.leaks) (hP_sender : P = Party.senderOf u)
    (hidx_rec : ∀ r0 ∈ es.g.trans, r0.pos.sender = P → r0.pos.epoch = u → r0.pos.idx ≤ s₁.idx P + 1)
    (hc_ep : c.1.1 = u) (hid' : st'.id = P) (htcur' : st'.tcur = u) (hvR' : st'.vR = (es.g.st P).vR)
    (hvS' : ∀ sIdx, st'.vS = some (.inr sIdx) → inStage2BucketGen Δbucket tL par u = true ∧ u ≤ qep + 1 ∧ sIdx / q = u - healEpoch tL)
    (hse0 : hs'.sessions 0 = es.h.sessions 0)
    (hse_pos : ∀ u', 1 ≤ u' → (hs'.sessions u').length ≤ (es.h.sessions u').length + 1)
    (hcache' : ∀ u' Tc σc k sIdx, hs'.cache u' = some (Tc, σc, k, some sIdx) →
      1 ≤ u' ∧ inStage2BucketGen Δbucket tL par u' = true ∧ u' ≤ qep + 1 ∧ sIdx / q = u' - healEpoch tL) :
    GlobalBucketWF q Δbucket qep tL par rem'
      { es with g := s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, pm, c⟩ false, h := hs' } where
  habort := hwf.habort
  hwin := hs₁_win
  hid Q := by
    by_cases hQ : Q = P <;> [ (rw [hQ]; simp [GameState.record, hid']); simp [GameState.record, Function.update_of_ne hQ, hs₁_st, hwf.hid Q] ]
  htcur Q := by
    by_cases hQ : Q = P <;> [ (rw [hQ]; simp [GameState.record, htcur', hs₁_epP]); simp [GameState.record, Function.update_of_ne hQ, hs₁_st, hs₁_epQ Q hQ, hwf.htcur Q] ]
  htL_mem := hs₁_tL_mem
  hsess_zero := by rw [hse0]; exact hwf.hsess_zero
  hsess_pos u' hu' := by dsimp only; have := hwf.hsess_pos u' hu'; have := hse_pos u' hu'; omega
  hcache_blk := hcache'
  hvR_blk Q u' sIdx hvR := by
    by_cases hQ : Q = P
    · rw [hQ] at hvR; simp only [GameState.record, Function.update_self, hvR'] at hvR; exact hwf.hvR_blk P u' sIdx hvR
    · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st] at hvR; exact hwf.hvR_blk Q u' sIdx hvR
  hvS_blk Q sIdx hvS := by
    by_cases hQ : Q = P
    · rw [hQ] at hvS ⊢; simp only [GameState.record, Function.update_self] at hvS
      rcases hvS' sIdx hvS with ⟨hb, hq, hd⟩
      exact ⟨u, by simp [GameState.record, hs₁_epP], fun _ => by simp [GameState.record, hs₁_epP], hP_sender, hb, hq, hd⟩
    · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st] at hvS
      rcases hwf.hvS_blk Q sIdx hvS with ⟨u0, hle0, hs0, hP0, hb0, hq0, hd0⟩
      exact ⟨u0, by simpa [GameState.record, hs₁_epQ Q hQ] using hle0,
        by simpa [GameState.record, hs₁_epQ Q hQ] using hs0, hP0, hb0, hq0, hd0⟩
  htrans_wf r0 hr0 := by
    simp only [GameState.record, List.mem_cons] at hr0
    rcases hr0 with rfl | hr_old
    · exact ⟨hs₁_epP.trans hc_ep.symm, hs₁_epP ▸ hP_sender, le_rfl, fun _ => by simp [GameState.record]⟩
    · rw [hs₁_tr] at hr_old; rcases hwf.htrans_wf r0 hr_old with ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, le_trans h3 (hs₁_ep_mono _), ?_⟩
      by_cases hS : r0.pos.sender = P
      · intro hEq; simp only [GameState.record, hS, hs₁_epP, Function.update_self] at hEq ⊢; exact hidx_rec r0 hr_old hS hEq
      · simpa [GameState.record, Function.update_of_ne hS, hs₁_epQ _ hS, hs₁_idxQ _ hS] using h4

private theorem record_ne_maxOpt
    {ℓ q Δcka Δbucket qep : ℕ} {tL : Option ℕ} {par : Bool} {u t : ℕ} {P : Party}
    {es : BucketEState Pt ℓ} {s₁ : EndCtx Pt ℓ} {st' : EndVP Pt} {pm : MsgPub ℓ} {c : Fig8C Pt}
    {hs' : BucketHState Pt} {σ σ' : ℕ → Option (IdealHSt Pt ℓ)}
    (ht : IsTargetEpoch Δcka Δbucket qep tL par t) (hne_ut : u ≠ t)
    (hinv : EpochInv q Δcka tL t es σ)
    (hs₁_st : s₁.st = es.g.st) (hs₁_tr : s₁.trans = es.g.trans) (hs₁_cp : s₁.comp = es.g.comp)
    (hs₁_epP : s₁.epoch P = u) (hs₁_epQ : ∀ Q, Q ≠ P → s₁.epoch Q = es.g.epoch Q)
    (hs₁_ep_mono : ∀ Q, es.g.epoch Q ≤ s₁.epoch Q) (hs₁_ep_le_succ : s₁.epoch P ≤ es.g.epoch P + 1)
    (hs₁_idxQ : ∀ Q, Q ≠ P → s₁.idx Q = es.g.idx Q)
    (hs₁_leak_cases : (s₁.leaks = es.g.leaks ∧ s₁.tL = es.g.tL) ∨
      (s₁.leaks = maxOpt es.g.tL u :: es.g.leaks ∧ s₁.tL = some (maxOpt es.g.tL u)))
    (hvR' : st'.vR = (es.g.st P).vR)
    (hvS'_blk : ∀ sIdx, sIdx / q = t - healEpoch tL → st'.vS ≠ some (.inr sIdx))
    (hc_t : hs'.cache t = es.h.cache t)
    (hσ_t : ∀ sIdx, sIdx / q = t - healEpoch tL → σ' sIdx = σ sIdx) :
    EpochInv q Δcka tL t
      { es with g := s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, pm, c⟩ false, h := hs' } σ' := by
  let _ := ht
  have hne_ep : s₁.epoch P ≠ t := hs₁_epP ▸ hne_ut
  have hleaks_sub : ∀ lk ∈ es.g.leaks, lk ∈ s₁.leaks := fun lk hlk => by
    rcases hs₁_leak_cases with ⟨hL, _⟩ | ⟨hL, _⟩ <;> simp [hL, hlk]
  have hs₁_heal : healedBy s₁.tL (2 + Δcka) t = true → healedBy es.g.tL (2 + Δcka) t = true := by
    rcases hs₁_leak_cases with ⟨_, htL_eq⟩ | ⟨_, htL_eq⟩
    · rw [htL_eq]; exact id
    · rw [htL_eq]; exact fun hh => healedBy_of_leak es.g u (2 + Δcka) t hh
  rcases hinv with hbad | hcomp | hpre | ⟨s₀, hidl⟩
  · exact Or.inl (EpochBad.of_sub_leaks hbad fun lk hlk => by simp [GameState.record, hleaks_sub lk hlk])
  · refine Or.inr (Or.inl ⟨by simp only [GameState.record]; exact le_trans hcomp.1 (hs₁_ep_mono _), ?_, ?_, ?_, ?_,
      by simpa only [hc_t] using hcomp.2.2.2.2.2⟩)
    · rcases hcomp.2.1 with ⟨cur0, hcur0, hle0⟩
      rcases hs₁_leak_cases with ⟨_, htL_eq⟩ | ⟨_, htL_eq⟩
      · exact ⟨cur0, by simp [GameState.record, htL_eq, hcur0], hle0⟩
      · exact ⟨max cur0 u, by simp [GameState.record, htL_eq, maxOpt, hcur0], le_trans hle0 (Nat.le_max_left _ _)⟩
    · intro r0 hr0 hep0; simp only [GameState.record, List.mem_cons] at hr0
      rcases hr0 with rfl | hr_old
      · exact (hne_ep hep0).elim
      · have hc_old := hcomp.2.2.1 r0 (hs₁_tr ▸ hr_old) hep0; simp only [GameState.record, hs₁_cp]; split_ifs <;> simp [hc_old]
    · intro Q sIdx hblk hvS; by_cases hQ : Q = P
      · subst hQ; simp only [GameState.record, Function.update_self] at hvS; exact hvS'_blk sIdx hblk hvS
      · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st] at hvS; exact hcomp.2.2.2.1 Q sIdx hblk hvS
    · intro Q sIdx; by_cases hQ : Q = P
      · rw [hQ]; simp only [GameState.record, Function.update_self, hvR']; exact hcomp.2.2.2.2.1 P sIdx
      · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st]; exact hcomp.2.2.2.2.1 Q sIdx
  · have hu_lt_t : u < t := by have := hpre.1 P; omega
    have hep'_lt : ∀ Q, (s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, pm, c⟩ false).epoch Q < t := fun Q => by
      simp only [GameState.record]; by_cases hQ : Q = P <;> [ (subst hQ; rw [hs₁_epP]; exact hu_lt_t); (rw [hs₁_epQ Q hQ]; exact hpre.1 Q) ]
    have hvR'_none : ∀ Q, ((s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, pm, c⟩ false).st Q).vR t = none := fun Q => by
      by_cases hQ : Q = P <;> [subst hQ; skip] <;> simp [GameState.record, *, hpre.2.2.2.1]
    have hvS'_ne : ∀ Q sIdx, sIdx / q = t - healEpoch tL →
        ((s₁.record (2 + Δcka) P st' ⟨⟨P, s₁.epoch P, s₁.idx P + 1⟩, pm, c⟩ false).st Q).vS ≠ some (.inr sIdx) := fun Q sIdx hblk hvS => by
      by_cases hQ : Q = P
      · subst hQ; simp only [GameState.record, Function.update_self] at hvS; exact hvS'_blk sIdx hblk hvS
      · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st] at hvS; exact hpre.2.2.2.2.1 Q sIdx hblk hvS
    have hσ'_clean : ∀ sIdx st, sIdx / q = t - healEpoch tL → σ' sIdx = some st → IdleSessInv st :=
      fun sIdx st hblk hst => hpre.2.2.2.2.2.2 sIdx st hblk ((hσ_t sIdx hblk) ▸ hst)
    rcases hs₁_leak_cases with ⟨_, htL_eq⟩ | ⟨hL_eq, htL_eq⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hep'_lt, by simpa only [GameState.record, htL_eq] using hpre.2.1,
        by simpa only [postLeakDFBucket, GameState.record, htL_eq] using hpre.2.2.1,
        hvR'_none, hvS'_ne, hc_t.trans hpre.2.2.2.2.2.1, hσ'_clean⟩))
    · cases hlt_u : ltOpt tL u with
      | true =>
        have hle_max : u ≤ maxOpt es.g.tL u := by cases es.g.tL <;> simp [maxOpt]
        refine Or.inl ⟨maxOpt es.g.tL u, by simp [GameState.record, hL_eq], ?_, ?_⟩
        · cases tL with
          | none => rfl
          | some _ => simp only [ltOpt, decide_eq_true_eq] at hlt_u ⊢; exact lt_of_lt_of_le hlt_u hle_max
        · cases htL_es : es.g.tL with
          | none => simpa [maxOpt] using hu_lt_t
          | some cur0 => have := hpre.2.1 cur0 htL_es; simp only [maxOpt]; omega
      | false =>
        refine Or.inr (Or.inr (Or.inl ⟨hep'_lt, ?_, ?_, hvR'_none, hvS'_ne, hc_t.trans hpre.2.2.2.2.2.1, hσ'_clean⟩))
        · intro cur' hcur'; simp only [GameState.record, htL_eq, Option.some.injEq] at hcur'; subst hcur'
          cases htL_es : es.g.tL with
          | none => simpa [maxOpt] using hu_lt_t
          | some cur0 => have := hpre.2.1 cur0 htL_es; simp only [maxOpt]; omega
        · cases tL with
          | none => simp [ltOpt] at hlt_u
          | some _ =>
            simp only [ltOpt, decide_eq_false_iff_not, not_lt] at hlt_u
            cases htL_es : es.g.tL with
            | none => simp [postLeakDFBucket, GameState.record, htL_eq, htL_es, maxOpt, ltOpt, Nat.not_lt.mpr hlt_u]
            | some cur0 =>
              have hpl0 := hpre.2.2.1
              simp only [postLeakDFBucket, htL_es, ltOpt, decide_eq_false_iff_not, not_lt] at hpl0
              simp only [postLeakDFBucket, GameState.record, htL_eq, htL_es, maxOpt, ltOpt, decide_eq_false_iff_not, not_lt]; omega
  · rcases hidl with ⟨hdiv, hep, hct_idx, hvS_eq, hvS_all, hunused, hnone_tr, hsome, hvR, hvR_ge, hpin⟩
    have hs₀_eq : σ' s₀ = σ s₀ := hσ_t s₀ hdiv
    refine Or.inr (Or.inr (Or.inr ⟨s₀, hdiv, by simp only [GameState.record]; exact le_trans hep (hs₁_ep_mono _),
      ?_, ?_, ?_, fun sIdx st hblk hne hst => hunused sIdx st hblk hne ((hσ_t sIdx hblk) ▸ hst), ?_,
      fun st hst => (hsome st (hs₀_eq ▸ hst)).of_record_ne hne_ep hs₁_tr hs₁_cp hs₁_heal, ?_, ?_, ?_⟩))
    · intro r0 hr0 hep0; simp only [GameState.record, List.mem_cons] at hr0
      rcases hr0 with rfl | hr_old <;> [exact (hne_ep hep0).elim; exact hct_idx r0 (hs₁_tr ▸ hr_old) hep0]
    · intro hep_rec; simp only [GameState.record] at hep_rec
      by_cases hS : Party.senderOf t = P
      · exfalso; rw [hS] at hep_rec; exact hne_ep hep_rec
      · simp only [GameState.record, Function.update_of_ne hS, hs₁_st]; rw [hs₁_epQ _ hS] at hep_rec; exact hvS_eq hep_rec
    · intro Q sIdx hblk hvS; by_cases hQ : Q = P
      · subst hQ; simp only [GameState.record, Function.update_self] at hvS; exact (hvS'_blk sIdx hblk hvS).elim
      · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st] at hvS
        rcases hvS_all Q sIdx hblk hvS with ⟨rfl, rfl, hsends⟩
        refine ⟨rfl, rfl, fun hsIn => ?_⟩
        simp only [GameState.record, Function.update_of_ne hQ, hs₁_epQ _ hQ, hs₁_idxQ _ hQ, hs₀_eq] at hsIn ⊢; exact hsends hsIn
    · intro hnone r0 hr0 hep0; simp only [GameState.record, List.mem_cons] at hr0
      rcases hr0 with rfl | hr_old <;> [exact hne_ep hep0; exact hnone_tr (hs₀_eq ▸ hnone) r0 (hs₁_tr ▸ hr_old) hep0]
    · intro Q v0 hv0; by_cases hQ : Q = P
      · rw [hQ] at hv0; simp only [GameState.record, Function.update_self, hvR'] at hv0; exact hvR P v0 hv0
      · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st] at hv0; exact hvR Q v0 hv0
    · intro hle_rec; simp only [GameState.record] at hle_rec
      by_cases hR : Party.receiverOf t = P
      · have hle_old : t ≤ es.g.epoch P := by have h1 : t ≤ s₁.epoch P := hR ▸ hle_rec; omega
        simpa [GameState.record, hR, hvR'] using hvR_ge (hR.symm ▸ hle_old)
      · simpa [GameState.record, Function.update_of_ne hR, hs₁_st] using hvR_ge ((hs₁_epQ _ hR) ▸ hle_rec)
    · intro ht_pos; rcases hpin ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
      refine ⟨Tc, σc, k, hc_t ▸ hc_Tc, ?_, ?_⟩
      · intro hep_rec; simp only [GameState.record] at hep_rec
        by_cases hS : Party.senderOf t = P
        · exfalso; rw [hS] at hep_rec; exact hne_ep hep_rec
        · simp only [GameState.record, Function.update_of_ne hS, hs₁_st]; rw [hs₁_epQ _ hS] at hep_rec; exact hcur_Tc hep_rec
      · intro r0 hr0 hep0; simp only [GameState.record, List.mem_cons] at hr0
        rcases hr0 with rfl | hr_old <;> [exact (hne_ep hep0).elim; exact htr_Tc r0 (hs₁_tr ▸ hr_old) hep0]

private theorem epochInv_same_ep_nonInr {ℓ q Δcka u : ℕ} {tL : Option ℕ} {P : Party}
    {es : BucketEState Pt ℓ} {st' : EndVP Pt} {pm : MsgPub ℓ} {c : Fig8C Pt} {σ : ℕ → Option (IdealHSt Pt ℓ)}
    (hu_def : u = es.g.epoch P) (hP_sender : P = Party.senderOf u)
    (hvSP_not_inr : ∀ sIdx, (es.g.st P).vS ≠ some (.inr sIdx))
    (hvS'_not_inr : ∀ sIdx, st'.vS ≠ some (.inr sIdx))
    (hvR' : st'.vR = (es.g.st P).vR) (hinv : EpochInv q Δcka tL u es σ) :
    EpochInv q Δcka tL u
      { es with g := es.g.record (2 + Δcka) P st' ⟨⟨P, es.g.epoch P, es.g.idx P + 1⟩, pm, c⟩ false } σ := by
  rcases hinv with hbad | hcomp | hpre | ⟨s₀, hidl⟩
  · exact Or.inl (EpochBad.of_sub_leaks hbad fun lk hlk => by simp [GameState.record, hlk])
  · rcases hcomp.2.1 with ⟨cur_u, hcur_u, hu_le_cur⟩
    have hnot_heal_u : healedBy es.g.tL (2 + Δcka) u = false := by simp only [hcur_u, healedBy, decide_eq_false_iff_not]; omega
    refine Or.inr (Or.inl ⟨hcomp.1, ⟨cur_u, hcur_u, hu_le_cur⟩, ?_, ?_, ?_, hcomp.2.2.2.2.2⟩)
    · intro r0 hr0 hep0; simp only [GameState.record, List.mem_cons] at hr0
      rcases hr0 with rfl | hr_old
      · simp [GameState.record, GameState.safeCh, ← hu_def, hnot_heal_u]
      · have hc0 := hcomp.2.2.1 r0 hr_old hep0; simp only [GameState.record]; split_ifs <;> simp [hc0]
    · intro Q sIdx hblk hvS; by_cases hQ : Q = P
      · subst hQ; simp only [GameState.record, Function.update_self] at hvS; exact hvS'_not_inr sIdx hvS
      · simp only [GameState.record, Function.update_of_ne hQ] at hvS; exact hcomp.2.2.2.1 Q sIdx hblk hvS
    · intro Q sIdx; by_cases hQ : Q = P
      · rw [hQ]; simp [GameState.record, hvR', hcomp.2.2.2.2.1 P]
      · simp [GameState.record, Function.update_of_ne hQ, hcomp.2.2.2.2.1 Q]
  · exfalso; have := hpre.1 P; omega
  · exfalso; have hvS_s₀ := hidl.2.2.2.1 (by rw [← hP_sender]; exact hu_def.symm)
    rw [← hP_sender] at hvS_s₀; exact hvSP_not_inr s₀ hvS_s₀

private theorem transmitEBucket_bucket_step
    (q N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (hq : 1 ≤ q) (hΔb : 2 ≤ Δbucket)
    (hk : BucketHooks Pt ℓ)
    (hss_eq : hk.startSend = (mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).startSend)
    (hfs_eq : hk.fsSend = (mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).fsSend)
    (rem' : ℕ) (P : Party) (pm : MsgPub ℓ) (r : Option (BitVec 256))
    (es : BucketEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : BucketActive q Δcka Δbucket qep tL par (rem' + 1) (es, none) σ)
    (w : ((Option (Fig8C Pt) × BucketEState Pt ℓ) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false ((transmitEBucket hk (2 + Δcka) qep ⟨P, pm, r⟩).run es) rc σ)) :
    w.1.1.2.abort = true ∨
    (w.1.1.2.g.win = false ∧ BucketActive q Δcka Δbucket qep tL par rem' (w.1.1.2, none) w.2) := by
  dsimp only [BucketActive] at hact
  rcases hact with ⟨_, hwf, hep_inv⟩
  simp only [transmitEBucket, StateT.run_bind, StateT.run_get, pure_bind,
    hwf.habort, hwf.hwin, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hw
  cases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with
  | none =>
    simp only [hep, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw; exact Or.inr ⟨hwf.hwin, rfl, hwf.mono_rem (Nat.le_succ rem'), hep_inv⟩
  | some s₁ =>
    simp only [hep] at hw; unfold GameState.epMgmt at hep
    by_cases hsIn1 : P.sendsIn (es.g.epoch P + 1) = true
    · simp only [hsIn1, ↓reduceIte] at hep
      generalize hu_eq : es.g.epoch P + 1 = u at hep hsIn1
      have hu_def : u = es.g.epoch P + 1 := hu_eq.symm
      have hu_pos : 1 ≤ u := by omega
      have hP_sender : P = Party.senderOf u := by cases P <;> simp [Party.senderOf, Party.sendsIn] at hsIn1 ⊢ <;> exact hsIn1
      have hu_le_qep0 : u ≤ qep := by
        by_cases hlt : qep < u
        · simp [hlt] at hep
        · omega
      have hu_le_qep : u ≤ qep + 1 := Nat.le_succ_of_le hu_le_qep0
      have hs₁_def : s₁ = if r.isSome && !(es.g.safeCh (2 + Δcka) P) then
          { es.g.leak u with epoch := Function.update (es.g.leak u).epoch P u, idx := Function.update (es.g.leak u).idx P 0 }
        else { es.g with epoch := Function.update es.g.epoch P u, idx := Function.update es.g.idx P 0 } := by
        have hnot_lt : ¬ qep < u := by omega
        simp only [hnot_lt] at hep
        by_cases hc : (r.isSome && !es.g.safeCh (2 + Δcka) P) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at hep ⊢; simpa [GameState.leak, ← hu_def] using hep.symm
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hep ⊢; simpa [← hu_def] using hep.symm
      have hs₁_st : s₁.st = es.g.st := by subst hs₁_def; split_ifs <;> rfl
      have hs₁_tr : s₁.trans = es.g.trans := by subst hs₁_def; split_ifs <;> rfl
      have hs₁_cp : s₁.comp = es.g.comp := by subst hs₁_def; split_ifs <;> rfl
      have hs₁_win : s₁.win = false := by subst hs₁_def; split_ifs <;> exact hwf.hwin
      have hs₁_epP : s₁.epoch P = u := by subst hs₁_def; split_ifs <;> simp [GameState.leak]
      have hs₁_epQ : ∀ Q, Q ≠ P → s₁.epoch Q = es.g.epoch Q := fun Q hQ => by subst hs₁_def; split_ifs <;> simp [GameState.leak, Function.update_of_ne hQ]
      have hs₁_ep_mono : ∀ Q, es.g.epoch Q ≤ s₁.epoch Q := fun Q => by by_cases hQ : Q = P <;> [ (rw [hQ, hs₁_epP]; omega); rw [hs₁_epQ Q hQ] ]
      have hs₁_idxP : s₁.idx P = 0 := by subst hs₁_def; split_ifs <;> simp [GameState.leak]
      have hs₁_idxQ : ∀ Q, Q ≠ P → s₁.idx Q = es.g.idx Q := fun Q hQ => by subst hs₁_def; split_ifs <;> simp [GameState.leak, Function.update_of_ne hQ]
      have hs₁_tL_mem : ∀ cur, s₁.tL = some cur → cur ∈ s₁.leaks := by
        subst hs₁_def; split_ifs <;> [exact tL_mem_of_leak u; exact hwf.htL_mem]
      have hs₁_leak_cases : (s₁.leaks = es.g.leaks ∧ s₁.tL = es.g.tL) ∨
          (s₁.leaks = maxOpt es.g.tL u :: es.g.leaks ∧ s₁.tL = some (maxOpt es.g.tL u)) := by
        subst hs₁_def; split_ifs <;> [ (dsimp only [GameState.leak]; exact Or.inr ⟨rfl, rfl⟩); exact Or.inl ⟨rfl, rfl⟩ ]
      have hidx_rec_T1 : ∀ r0 ∈ es.g.trans, r0.pos.sender = P → r0.pos.epoch = u → r0.pos.idx ≤ s₁.idx P + 1 := fun r0 hr0 hS hrep => by
        have := (hwf.htrans_wf r0 hr0).2.2.1; rw [hS, hrep] at this; omega
      have hlen_u : (es.h.sessions u).length < q := by have := hwf.hsess_pos u hu_pos; omega
      rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw with ⟨w_v, hw_v, hw_fin⟩
      dsimp only [runPubIdeal] at hw_fin; unfold vSend at hw_v; rw [hss_eq, hfs_eq] at hw_v
      simp only [hs₁_st, hwf.hid P, hwf.htcur P, ← hu_def, hsIn1, ↓reduceIte, StateT.run_bind] at hw_v
      rcases runPubIdeal_bind_support_false _ _ rc σ hw_v with ⟨w_ss, hw_ss, hw_fs⟩; dsimp only [runPubIdeal] at hw_fs
      rcases startSend_bucket_coinOnly C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par
          hq u P s₁ (es.g.st P).γ (es.g.st P).root r es.h hlen_u rc σ w_ss hw_ss with
        ⟨⟨γ', T', σr', ssv, hss_ok, _, hse_u_ss, hse_ne_ss, hc_ne_ss, hss_branch⟩, hrc_ss, hσ_ss⟩
      rw [hrc_ss, hσ_ss] at hw_fs; simp only [hss_ok, pure_bind] at hw_fs
      have hse_pos_ss : ∀ u', 1 ≤ u' → (w_ss.1.1.2.sessions u').length ≤ (es.h.sessions u').length + 1 := fun u' _ => by
        by_cases hEq : u' = u <;> [ (subst hEq; omega); (rw [hse_ne_ss u' hEq]; omega) ]
      rcases hss_branch with ⟨_, _, hbuck_u, s₀, k_u, rfl, hdiv_s₀, hc_u_ss⟩ | ⟨hnot_buck, ⟨_, rfl⟩, _, hc_u_ss⟩
      · have hcache_ss : ∀ u' Tc σc k sIdx, w_ss.1.1.2.cache u' = some (Tc, σc, k, some sIdx) →
            1 ≤ u' ∧ inStage2BucketGen Δbucket tL par u' = true ∧ u' ≤ qep + 1 ∧ sIdx / q = u' - healEpoch tL := fun u' Tc σc k sIdx hc => by
          by_cases hEq : u' = u
          · subst hEq; rw [hc_u_ss] at hc; injection hc with hq
            have hsIdx := Option.some.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hq).2).2).2; subst hsIdx
            exact ⟨hu_pos, hbuck_u, hu_le_qep, hdiv_s₀⟩
          · rw [hc_ne_ss u' hEq] at hc; exact hwf.hcache_blk u' Tc σc k sIdx hc
        by_cases htarget_u : IsTargetEpoch Δcka Δbucket qep tL par u ∧ ¬ EpochBad tL u s₁
        · rcases htarget_u with ⟨ht_u, hnot_bad_s₁⟩
          have hnot_bad_es : ¬ EpochBad tL u es.g := fun hb =>
            hnot_bad_s₁ (EpochBad.of_sub_leaks hb fun lk hlk => by rcases hs₁_leak_cases with ⟨hL, _⟩ | ⟨hL, _⟩ <;> simp [hL, hlk])
          have hpre_u : EpochPre q tL u es σ := by
            rcases hep_inv u ht_u with hbad | hcomp | hpre | ⟨_, hidl⟩
            · exact (hnot_bad_es hbad).elim
            · exfalso; have := hcomp.1; rw [← hP_sender] at this; omega
            · exact hpre
            · exfalso; have := hidl.2.1; rw [← hP_sender] at this; omega
          have hno_u_tr : ∀ r0 ∈ s₁.trans, r0.pos.epoch ≠ u := fun r0 hr0 hep0 => by
            rw [hs₁_tr] at hr0; have := (hwf.htrans_wf r0 hr0).2.2.1; have := hpre_u.1 r0.pos.sender; omega
          simp only [StateT.run_bind, simulateQ_bind, MonadAttach.mem_support_bind] at hw_fs
          rcases hw_fs with ⟨w_sd, hw_sd, hw_ret⟩
          rcases fsSend_inr_bucket_step_post C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par
              u s₀ s₁ (u, some T') pm w_ss.1.1.2 rc σ (hP_sender ▸ hs₁_epP)
              (by cases hσ0 : σ s₀ with
                | none => exact Or.inl ⟨rfl, hP_sender ▸ hs₁_idxP, hno_u_tr⟩
                | some st₀ =>
                  have hidle := hpre_u.2.2.2.2.2.2 s₀ st₀ hdiv_s₀ hσ0
                  exact Or.inr ⟨st₀, rfl, hidle.2.2.2.trans (hP_sender ▸ hs₁_idxP).symm, SessStInv.of_idle hidle hno_u_tr⟩)
              w_sd (by convert hw_sd using 5; exact hP_sender.symm) with hsd_none |
            ⟨rawCt, st₂, hsd_ok, hc_sd, hse_sd, hσ_upd, hls₂, hrec₂⟩
          · simp only [hsd_none, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ret; subst hw_ret
            simp only [pure_bind, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl
          · simp only [hsd_ok, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ret; subst hw_ret
            simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; dsimp only
            subst hP_sender
            refine Or.inr ⟨hs₁_win, rfl,
              globalBucketWF_of_record hwf hs₁_win hs₁_st hs₁_tr hs₁_epP hs₁_epQ hs₁_ep_mono hs₁_idxQ hs₁_tL_mem rfl hidx_rec_T1 rfl
                rfl rfl rfl (fun sIdx h => by simp only [Option.some.injEq, Sum.inr.injEq] at h; subst h; exact ⟨hbuck_u, hu_le_qep, hdiv_s₀⟩)
                (hse_sd ▸ hse_ne_ss 0 (by omega)) (fun u' hu' => hse_sd ▸ hse_pos_ss u' hu') (fun u' Tc σc k idx hc => hcache_ss u' Tc σc k idx (hc_sd ▸ hc)), ?_⟩
            intro t ht; by_cases heq_ut : u = t
            · subst heq_ut; rw [hσ_upd]
              refine Or.inr (Or.inr (Or.inr ⟨s₀, hdiv_s₀, by simp [GameState.record, hs₁_epP], ?_, fun _ => by simp [GameState.record], ?_, ?_, by intro h; simp at h, ?_, ?_, ?_, ?_⟩))
              · intro r0 hr0 hep0; simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old <;> [rfl; exact (hno_u_tr r0 hr_old hep0).elim]
              · intro Q idx hblkQ hvSQ; by_cases hQ : Q = Party.senderOf u
                · rw [hQ] at hvSQ ⊢; simp only [GameState.record, Function.update_self, Option.some.injEq, Sum.inr.injEq] at hvSQ; subst hvSQ
                  exact ⟨rfl, rfl, fun _ => ⟨by simp [GameState.record, hs₁_epP], Or.inr ⟨st₂, by simp, by simp [GameState.record, hls₂]⟩⟩⟩
                · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st] at hvSQ; exact (hpre_u.2.2.2.2.1 Q idx hblkQ hvSQ).elim
              · intro idx st hblk_i hne_i hst_i; rw [Function.update_of_ne hne_i] at hst_i; exact hpre_u.2.2.2.2.2.2 idx st hblk_i hst_i
              · intro st hst; simp only [Function.update_self, Option.some.injEq] at hst; subst hst; simpa only [hs₁_epP] using hrec₂ _
              · intro Q v0 hv0; by_cases hQ : Q = Party.senderOf u
                · rw [hQ] at hv0; simp only [GameState.record, Function.update_self] at hv0; rw [hpre_u.2.2.2.1] at hv0; cases hv0
                · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st] at hv0; rw [hpre_u.2.2.2.1 Q] at hv0; cases hv0
              · intro hle_rec; exfalso
                have hne_rs : Party.receiverOf u ≠ Party.senderOf u := by cases h : Party.senderOf u <;> simp [Party.receiverOf, Party.other, h]
                simp only [GameState.record, hs₁_epQ _ hne_rs] at hle_rec; have := hpre_u.1 (Party.receiverOf u); omega
              · intro _; refine ⟨T', σr', k_u, hc_sd ▸ hc_u_ss, fun _ => by simp [GameState.record], ?_⟩
                intro r0 hr0 hep0; simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old <;> [rfl; exact (hno_u_tr r0 hr_old hep0).elim]
            · refine record_ne_maxOpt ht heq_ut (hep_inv t ht) hs₁_st hs₁_tr hs₁_cp
                hs₁_epP hs₁_epQ hs₁_ep_mono (by rw [hs₁_epP]; omega) hs₁_idxQ hs₁_leak_cases rfl
                (fun sIdx hblk_t hvS => by simp only [Option.some.injEq, Sum.inr.injEq] at hvS; subst hvS; exact heq_ut (block_eq_imp_epoch_eq hΔb hbuck_u ht.1 hdiv_s₀ hblk_t))
                ((congrFun hc_sd t).trans (hc_ne_ss t (Ne.symm heq_ut)))
                (fun sIdx hblk_t => by rw [hσ_upd]; exact Function.update_of_ne (fun h : sIdx = s₀ => heq_ut (block_eq_imp_epoch_eq hΔb hbuck_u ht.1 hdiv_s₀ (h ▸ hblk_t))) _ _)
        · simp only [StateT.run_bind, simulateQ_bind, MonadAttach.mem_support_bind] at hw_fs
          rcases hw_fs with ⟨w_sd, hw_sd, hw_ret⟩
          rcases fsSend_inr_bucket_any_support C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par
              P u s₀ s₁ (u, some T') pm w_ss.1.1.2 rc σ w_sd hw_sd with ⟨hc_sd, hse_sd, hσ_ne, hsd_none | ⟨_, hsd_ok⟩⟩
          · simp only [hsd_none, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ret; subst hw_ret
            simp only [pure_bind, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl
          · simp only [hsd_ok, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ret; subst hw_ret
            simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; dsimp only
            refine Or.inr ⟨hs₁_win, rfl,
              globalBucketWF_of_record hwf hs₁_win hs₁_st hs₁_tr hs₁_epP hs₁_epQ hs₁_ep_mono hs₁_idxQ hs₁_tL_mem hP_sender hidx_rec_T1 rfl
                rfl rfl rfl (fun sIdx h => by simp only [Option.some.injEq, Sum.inr.injEq] at h; subst h; exact ⟨hbuck_u, hu_le_qep, hdiv_s₀⟩)
                (hse_sd ▸ hse_ne_ss 0 (by omega)) (fun u' hu' => hse_sd ▸ hse_pos_ss u' hu') (fun u' Tc σc k idx hc => hcache_ss u' Tc σc k idx (hc_sd ▸ hc)), ?_⟩
            intro t ht; by_cases heq_ut : u = t
            · subst heq_ut
              exact Or.inl (EpochBad.of_sub_leaks (Classical.byContradiction fun hnb => htarget_u ⟨ht, hnb⟩) fun lk hlk => by simp [GameState.record, hlk])
            · refine record_ne_maxOpt ht heq_ut (hep_inv t ht) hs₁_st hs₁_tr hs₁_cp
                hs₁_epP hs₁_epQ hs₁_ep_mono (by rw [hs₁_epP]; omega) hs₁_idxQ hs₁_leak_cases rfl
                (fun sIdx hblk_t hvS => by simp only [Option.some.injEq, Sum.inr.injEq] at hvS; subst hvS; exact heq_ut (block_eq_imp_epoch_eq hΔb hbuck_u ht.1 hdiv_s₀ hblk_t))
                ((congrFun hc_sd t).trans (hc_ne_ss t (Ne.symm heq_ut)))
                (fun sIdx hblk_t => hσ_ne sIdx (fun h : sIdx = s₀ => heq_ut (block_eq_imp_epoch_eq hΔb hbuck_u ht.1 hdiv_s₀ (h ▸ hblk_t))))
      · dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper] at hw_fs
        simp only [StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fs; subst hw_fs
        simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; dsimp only
        refine Or.inr ⟨hs₁_win, rfl,
          globalBucketWF_of_record hwf hs₁_win hs₁_st hs₁_tr hs₁_epP hs₁_epQ hs₁_ep_mono hs₁_idxQ hs₁_tL_mem hP_sender hidx_rec_T1 rfl
            rfl rfl rfl (fun _ h => by simp at h) (hse_ne_ss 0 (by omega)) hse_pos_ss
            (fun u' Tc σc k idx hc => by by_cases hEq : u' = u <;> [ (subst hEq; rw [hc_u_ss] at hc; simp at hc); (rw [hc_ne_ss u' hEq] at hc; exact hwf.hcache_blk u' Tc σc k idx hc) ]), ?_⟩
        intro t ht; by_cases heq_ut : u = t
        · subst heq_ut
          have hpl_true : postLeakDFBucket tL s₁ = true := by rcases hnot_buck with hpl | hgt | hfb <;> [exact hpl; omega; (rw [ht.1] at hfb; cases hfb)]
          rcases hep_inv u ht with hbad | hcomp | hpre | ⟨_, hidl⟩
          · exact Or.inl (EpochBad.of_sub_leaks hbad fun lk hlk => by rcases hs₁_leak_cases with ⟨hL, _⟩ | ⟨hL, _⟩ <;> simp [GameState.record, hL, hlk])
          · exfalso; have := hcomp.1; rw [← hP_sender] at this; omega
          · have hs₁_tL_u : ∃ cur, s₁.tL = some cur ∧ u ≤ cur := by
              rcases hs₁_leak_cases with ⟨_, htL_eq⟩ | ⟨_, htL_eq⟩
              · exfalso; have hpl0 := hpre.2.2.1; simp only [postLeakDFBucket, htL_eq] at hpl_true; simp only [postLeakDFBucket] at hpl0; rw [hpl0] at hpl_true; cases hpl_true
              · exact ⟨maxOpt es.g.tL u, htL_eq, by cases es.g.tL <;> simp [maxOpt]⟩
            rcases hs₁_tL_u with ⟨cur_u, hs₁_tL_eq, hu_le_cur⟩
            have hnot_heal_u : healedBy s₁.tL (2 + Δcka) u = false := by simp only [hs₁_tL_eq, healedBy, decide_eq_false_iff_not]; omega
            refine Or.inr (Or.inl ⟨by simp [GameState.record, ← hP_sender, hs₁_epP], ⟨cur_u, by simp [GameState.record, hs₁_tL_eq], hu_le_cur⟩, ?_, ?_, ?_, ?_⟩)
            · intro r0 hr0 hep0; simp only [GameState.record, List.mem_cons] at hr0
              rcases hr0 with rfl | hr_old
              · simp [GameState.record, GameState.safeCh, hs₁_epP, hnot_heal_u]
              · exfalso; rw [hs₁_tr] at hr_old; have := (hwf.htrans_wf r0 hr_old).2.2.1; have := hpre.1 r0.pos.sender; omega
            · intro Q sIdx hblk hvS; by_cases hQ : Q = P
              · rw [hQ] at hvS; simp [GameState.record] at hvS
              · simp only [GameState.record, Function.update_of_ne hQ, hs₁_st] at hvS; exact hpre.2.2.2.2.1 Q sIdx hblk hvS
            · intro Q sIdx; by_cases hQ : Q = P
              · rw [hQ]; simp [GameState.record, hpre.2.2.2.1 P]
              · simp [GameState.record, Function.update_of_ne hQ, hs₁_st, hpre.2.2.2.1 Q]
            · intro Tc σc k optIdx hc; rw [hc_u_ss] at hc; injection hc with hq; exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hq).2).2).2.symm
          · exfalso; have := hidl.2.1; rw [← hP_sender] at this; omega
        · exact record_ne_maxOpt ht heq_ut (hep_inv t ht) hs₁_st hs₁_tr hs₁_cp
            hs₁_epP hs₁_epQ hs₁_ep_mono (by rw [hs₁_epP]; omega) hs₁_idxQ hs₁_leak_cases rfl
            (fun _ _ h => by simp at h) (hc_ne_ss t (Ne.symm heq_ut)) (fun _ _ => rfl)
    · simp only [Bool.not_eq_true] at hsIn1; simp only [hsIn1, Bool.false_eq_true, ↓reduceIte] at hep
      generalize hu_eq : es.g.epoch P = u at hep hsIn1; have hu_def : u = es.g.epoch P := hu_eq.symm
      have hsIn0 : P.sendsIn u = true := by cases P <;> simp [Party.sendsIn] at hsIn1 ⊢ <;> omega
      have hP_sender : P = Party.senderOf u := by cases P <;> simp [Party.senderOf, Party.sendsIn] at hsIn0 ⊢ <;> exact hsIn0
      have hs₁_eq : s₁ = es.g := by
        by_cases hlt : qep < u <;> [ (simp only [hlt, ↓reduceIte] at hep; cases hep); (simp only [hlt, ↓reduceIte, Option.some.injEq] at hep; exact hep.symm) ]
      subst hs₁_eq
      have hidx_rec_T2 : ∀ r0 ∈ es.g.trans, r0.pos.sender = P → r0.pos.epoch = u → r0.pos.idx ≤ es.g.idx P + 1 := fun r0 hr0 hS hEq => by
        have h4 := (hwf.htrans_wf r0 hr0).2.2.2; rw [hS] at h4; have := h4 (hEq.trans hu_def); omega
      rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw with ⟨w_sd, hw_sd, hw_fin⟩
      dsimp only [runPubIdeal] at hw_sd hw_fin; unfold vSend at hw_sd; rw [hfs_eq] at hw_sd
      simp only [pure_bind, hwf.hid P, hwf.htcur P, ← hu_def, hsIn1, Bool.false_eq_true, ↓reduceIte] at hw_sd
      cases hvSP : (es.g.st P).vS with
      | none =>
        simp only [hvSP, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_sd; subst hw_sd
        simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; dsimp only
        refine Or.inr ⟨hwf.hwin, rfl,
          globalBucketWF_of_record hwf hwf.hwin rfl rfl hu_def.symm (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ => rfl)
            hwf.htL_mem hP_sender hidx_rec_T2 rfl (hwf.hid P) ((hwf.htcur P).trans hu_def.symm) rfl
            (fun _ h => by simp [hvSP] at h) rfl (fun _ _ => Nat.le_succ _) hwf.hcache_blk, fun t ht => ?_⟩
        by_cases heq_ut : u = t
        · subst heq_ut; exact epochInv_same_ep_nonInr hu_def hP_sender (fun _ h => by simp [hvSP] at h) (fun _ h => by simp [hvSP] at h) rfl (hep_inv u ht)
        · exact record_ne_maxOpt ht heq_ut (hep_inv t ht) rfl rfl rfl hu_def.symm (fun _ _ => rfl) (fun _ => le_rfl) (Nat.le_succ _) (fun _ _ => rfl) (Or.inl ⟨rfl, rfl⟩) rfl (fun _ _ h => by simp [hvSP] at h) rfl (fun _ _ => rfl)
      | some vS0 =>
        cases vS0 with
        | inl _ =>
          rw [hvSP] at hw_sd; dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper] at hw_sd
          simp only [StateT.run_pure, pure_bind, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_sd; subst hw_sd
          simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; dsimp only
          refine Or.inr ⟨hwf.hwin, rfl,
            globalBucketWF_of_record hwf hwf.hwin rfl rfl hu_def.symm (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ => rfl)
              hwf.htL_mem hP_sender hidx_rec_T2 rfl rfl rfl rfl
              (fun _ h => by simp at h) rfl (fun _ _ => Nat.le_succ _) hwf.hcache_blk, fun t ht => ?_⟩
          by_cases heq_ut : u = t
          · subst heq_ut; exact epochInv_same_ep_nonInr hu_def hP_sender (fun _ h => by simp [hvSP] at h) (fun _ h => by simp at h) rfl (hep_inv u ht)
          · exact record_ne_maxOpt ht heq_ut (hep_inv t ht) rfl rfl rfl hu_def.symm (fun _ _ => rfl) (fun _ => le_rfl) (Nat.le_succ _) (fun _ _ => rfl) (Or.inl ⟨rfl, rfl⟩) rfl (fun _ _ h => by simp at h) rfl (fun _ _ => rfl)
        | inr sIdx =>
          rcases hwf.hvS_blk P sIdx hvSP with ⟨u0, _, hs0, _, hbuck_u, hu_le_qep, hdiv_sIdx⟩
          have hu0_eq : u0 = u := (hs0 (hu_def ▸ hsIn0)).trans hu_def.symm; subst u0
          by_cases htarget_u : IsTargetEpoch Δcka Δbucket qep tL par u ∧ ¬ EpochBad tL u es.g
          · rcases htarget_u with ⟨ht_u, hnot_bad_u⟩
            have hidl_u : EpochIdeal q Δcka tL u es σ := by
              rcases hep_inv u ht_u with hbad | hcomp | hpre | hidl
              · exact (hnot_bad_u hbad).elim
              · exact (hcomp.2.2.2.1 P sIdx hdiv_sIdx hvSP).elim
              · exfalso; have := hpre.1 P; omega
              · exact hidl
            rcases hidl_u with ⟨s₀, _, hep_s₀, hct_idx, _, hvS_all, hunused, hnone_tr, hsome, hvR, hvR_ge, hpin⟩
            rcases hvS_all P sIdx hdiv_sIdx hvSP with ⟨_, rfl, hsends⟩
            rcases hsends (by rw [← hP_sender, ← hu_def]; exact hsIn0) with ⟨_, hpre_idx⟩
            simp only [hvSP, StateT.run_bind, simulateQ_bind, MonadAttach.mem_support_bind] at hw_sd
            rcases hw_sd with ⟨w_fs, hw_fs, hw_ret⟩
            rcases fsSend_inr_bucket_step_post C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par
                u sIdx es.g (u, (es.g.st P).curCkaMsg) pm es.h rc σ (by rw [← hP_sender]; exact hu_def.symm)
                (hpre_idx.elim (fun ⟨hnone, hidx0⟩ => Or.inl ⟨hnone, hidx0, hnone_tr hnone⟩)
                  (fun ⟨st₀, hsome0, hls0⟩ => Or.inr ⟨st₀, hsome0, hls0, hsome st₀ hsome0⟩))
                w_fs (by convert hw_fs using 5; exact hP_sender.symm) with hsd_none |
              ⟨rawCt, st₂, hsd_ok, hc_sd, hse_sd, hσ_upd, hls₂, hrec₂⟩
            · simp only [hsd_none, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ret; subst hw_ret
              simp only [pure_bind, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl
            · simp only [hsd_ok, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ret; subst hw_ret
              simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; dsimp only
              subst hP_sender
              refine Or.inr ⟨hwf.hwin, rfl,
                globalBucketWF_of_record hwf hwf.hwin rfl rfl hu_def.symm (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ => rfl)
                  hwf.htL_mem rfl hidx_rec_T2 rfl rfl rfl rfl
                  (fun idx h => by simp only [Option.some.injEq, Sum.inr.injEq] at h; subst h; exact ⟨hbuck_u, hu_le_qep, hdiv_sIdx⟩)
                  (congrFun hse_sd 0) (fun u' _ => by rw [hse_sd]; exact Nat.le_succ _) (fun u' Tc σc k idx hc => hwf.hcache_blk u' Tc σc k idx (hc_sd ▸ hc)), ?_⟩
              intro t ht; by_cases heq_ut : u = t
              · subst heq_ut; rw [hσ_upd]
                refine Or.inr (Or.inr (Or.inr ⟨sIdx, hdiv_sIdx, hep_s₀, ?_, fun _ => by simp [GameState.record], ?_, ?_, by intro h; simp at h, ?_, ?_, ?_, ?_⟩))
                · intro r0 hr0 hep0; simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old <;> [rfl; exact hct_idx r0 hr_old hep0]
                · intro Q idx hblkQ hvSQ; by_cases hQ : Q = Party.senderOf u
                  · rw [hQ] at hvSQ ⊢; simp only [GameState.record, Function.update_self, Option.some.injEq, Sum.inr.injEq] at hvSQ; subst hvSQ
                    exact ⟨rfl, rfl, fun _ => ⟨hu_def.symm, Or.inr ⟨st₂, by simp, by simp [GameState.record, hls₂]⟩⟩⟩
                  · simp only [GameState.record, Function.update_of_ne hQ] at hvSQ; exact ((hvS_all Q idx hblkQ hvSQ).1 |> hQ).elim
                · intro idx st hblk_i hne_i hst_i; rw [Function.update_of_ne hne_i] at hst_i; exact hunused idx st hblk_i hne_i hst_i
                · intro st hst; simp only [Function.update_self, Option.some.injEq] at hst; subst hst; simpa only [← hu_def] using hrec₂ _
                · intro Q v0 hv0; by_cases hQ : Q = Party.senderOf u
                  · rw [hQ] at hv0; simp only [GameState.record, Function.update_self] at hv0; exact hvR _ v0 hv0
                  · simp only [GameState.record, Function.update_of_ne hQ] at hv0; exact hvR Q v0 hv0
                · intro hle_rec
                  have hne_rs : Party.receiverOf u ≠ Party.senderOf u := by cases h : Party.senderOf u <;> simp [Party.receiverOf, Party.other, h]
                  simp only [GameState.record] at hle_rec; simpa only [GameState.record, Function.update_of_ne hne_rs] using hvR_ge hle_rec
                · intro ht_pos; rcases hpin ht_pos with ⟨Tc, σc, k, hc_Tc, hcur_Tc, htr_Tc⟩
                  refine ⟨Tc, σc, k, hc_sd ▸ hc_Tc, fun _ => by simpa [GameState.record] using hcur_Tc hu_def.symm, ?_⟩
                  intro r0 hr0 hep0; simp only [GameState.record, List.mem_cons] at hr0; rcases hr0 with rfl | hr_old <;> [exact hcur_Tc hu_def.symm; exact htr_Tc r0 hr_old hep0]
              · exact record_ne_maxOpt ht heq_ut (hep_inv t ht) rfl rfl rfl hu_def.symm
                  (fun _ _ => rfl) (fun _ => le_rfl) (Nat.le_succ _) (fun _ _ => rfl) (Or.inl ⟨rfl, rfl⟩) rfl
                  (fun idx hblk_t hvS => by simp only [Option.some.injEq, Sum.inr.injEq] at hvS; subst hvS; exact heq_ut (block_eq_imp_epoch_eq hΔb hbuck_u ht.1 hdiv_sIdx hblk_t))
                  (congrFun hc_sd t) (fun idx hblk_t => by rw [hσ_upd]; exact Function.update_of_ne (fun h : idx = sIdx => heq_ut (block_eq_imp_epoch_eq hΔb hbuck_u ht.1 hdiv_sIdx (h ▸ hblk_t))) _ _)
          · simp only [hvSP, StateT.run_bind, simulateQ_bind, MonadAttach.mem_support_bind] at hw_sd
            rcases hw_sd with ⟨w_fs, hw_fs, hw_ret⟩
            rcases fsSend_inr_bucket_any_support C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par
                P u sIdx es.g (u, (es.g.st P).curCkaMsg) pm es.h rc σ w_fs hw_fs with ⟨hc_sd, hse_sd, hσ_ne, hsd_none | ⟨_, hsd_ok⟩⟩
            · simp only [hsd_none, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ret; subst hw_ret
              simp only [pure_bind, abortE, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl rfl
            · simp only [hsd_ok, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_ret; subst hw_ret
              simp only [pure_bind, StateT.run_bind, StateT.run_modify, StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; dsimp only
              refine Or.inr ⟨hwf.hwin, rfl,
                globalBucketWF_of_record hwf hwf.hwin rfl rfl hu_def.symm (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ => rfl)
                  hwf.htL_mem hP_sender hidx_rec_T2 rfl rfl rfl rfl
                  (fun idx h => by simp only [Option.some.injEq, Sum.inr.injEq] at h; subst h; exact ⟨hbuck_u, hu_le_qep, hdiv_sIdx⟩)
                  (congrFun hse_sd 0) (fun u' _ => by rw [hse_sd]; exact Nat.le_succ _) (fun u' Tc σc k idx hc => hwf.hcache_blk u' Tc σc k idx (hc_sd ▸ hc)), ?_⟩
              intro t ht; by_cases heq_ut : u = t
              · subst heq_ut; exact Or.inl (EpochBad.of_sub_leaks (Classical.byContradiction fun hnb => htarget_u ⟨ht, hnb⟩) fun lk hlk => by simp [GameState.record, hlk])
              · exact record_ne_maxOpt ht heq_ut (hep_inv t ht) rfl rfl rfl hu_def.symm
                  (fun _ _ => rfl) (fun _ => le_rfl) (Nat.le_succ _) (fun _ _ => rfl) (Or.inl ⟨rfl, rfl⟩) rfl
                  (fun idx hblk_t hvS => by simp only [Option.some.injEq, Sum.inr.injEq] at hvS; subst hvS; exact heq_ut (block_eq_imp_epoch_eq hΔb hbuck_u ht.1 hdiv_sIdx hblk_t))
                  (congrFun hc_sd t) (fun idx hblk_t => hσ_ne idx (fun h : idx = sIdx => heq_ut (block_eq_imp_epoch_eq hΔb hbuck_u ht.1 hdiv_sIdx (h ▸ hblk_t))))

end BucketOracleSteps

/-! ## 5. Unified 6-Oracle Step & `Bucket`/`BucketMode` Wrapper -/

section BucketEngineStep

private theorem implEDFPaperBucketRaw_inr_step
    (q N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (hq : 1 ≤ q) (hΔb : 2 ≤ Δbucket)
    (hk : BucketHooks Pt ℓ)
    (hss_eq : hk.startSend = (mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).startSend)
    (hfs_eq : hk.fsSend = (mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).fsSend)
    (hfr_eq : hk.fsRecv = (mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).fsRecv)
    (hcm_eq : hk.commit = (mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).commit)
    (hsr_spec : ∀ t_recv P ctx γ σr Tn hs, (hs.sessions t_recv).length < q →
      CoinOnly (StartRecvPost q Δbucket qep tL par t_recv ctx Tn hs) C ℓ encT idOf N
        ((hk.startRecv ctx P t_recv γ σr Tn).run hs))
    (hrv_spec : ∀ ctx P vp hs rc σ w,
      w ∈ support (runPubIdeal C ℓ encT idOf N false ((hk.reveal ctx P vp).run hs) rc σ) →
      w.1.1.1 = none ∨
      w ∈ support (runPubIdeal C ℓ encT idOf N false
        (((mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).reveal ctx P vp).run hs) rc σ))
    (rem' : ℕ)
    (qdf : (CryptoGames.SM.Construction.DeliverForge.specDF (Fig8St Pt) (MsgPub ℓ) (BitVec 256) (Fig8C Pt)).Domain)
    (es : BucketEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hact : BucketActive q Δcka Δbucket qep tL par (rem' + 1) (es, none) σ)
    (w : _)
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((implEDFPaperBucketRaw hk (2 + Δcka) qep maxForwardJumps (bucketAuthCfgGen Δbucket tL par) (.inr qdf)).run es) rc σ)) :
    w.1.1.2.abort = true ∨
    (w.1.1.2.g.win = false ∧ BucketActive q Δcka Δbucket qep tL par rem' (w.1.1.2, none) w.2) ∨
    (w.1.1.2.g.win = true ∧
      ∀ tWin, dfQueryTargetEpoch (St := Fig8St Pt) (fun c : Fig8C Pt => c.1.1) (.inr qdf) = some tWin →
        lastLeakGuessAdmissible (2 + Δcka) tL tWin = false ∨ EpochBad tL tWin w.1.1.2.g) := by
  dsimp only [BucketActive] at hact
  have hwf := hact.2.1; have habort_f : es.abort = false := hwf.habort; have hwin_f : es.g.win = false := hwf.hwin
  have hact_mono : BucketActive q Δcka Δbucket qep tL par rem' (es, none) σ := ⟨rfl, hwf.mono_rem (Nat.le_succ rem'), hact.2.2⟩
  have hForgeTail : ∀ (P : Party) (c_f : Fig8C Pt)
      (w_f : ((Option (CryptoGames.SM.RecvResult (MsgPub ℓ)) × BucketEState Pt ℓ) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ)))
      (w_vr : ((Option (Option (EndVP Pt × ℕ × ℕ × MsgPub ℓ)) × BucketHState Pt) × (ℕ → Bool)) × (ℕ → Option (IdealHSt Pt ℓ))),
      (dfQueryTargetEpoch (St := Fig8St Pt) (fun c : Fig8C Pt => c.1.1) (.inr qdf) = some c_f.1.1) →
      (es.g.safeInj (2 + Δcka) = true ∨ ∃ r_hdr ∈ es.g.trans, r_hdr.ct.1 = c_f.1) →
      (es.g.inTransit P.other c_f).isSome = false →
      w_vr ∈ support (runPubIdeal C ℓ encT idOf N false ((vRecv hk es.g P (es.g.st P) c_f none).run es.h) rc σ) →
      (w_vr.1.1.1 = none → w_f.1.1.2.abort = true) →
      (w_vr.1.1.1 = some none → w_f.1.1.2 = { es with h := w_vr.1.1.2 } ∧ w_f.2 = w_vr.2) →
      (∀ st' i' m', w_vr.1.1.1 = some (some (st', c_f.1.1, i', m')) →
        (w_f.1.1.2 = { es with h := w_vr.1.1.2 } ∧ w_f.2 = w_vr.2) ∨
        (w_f.1.1.2 = { es with g := es.g.accept P st' ⟨P.other, c_f.1.1, i'⟩, h := w_vr.1.1.2 } ∧ w_f.2 = w_vr.2) ∨
        (c_f.1.1 ≤ qep + 1 ∧ es.g.trivial (2 + Δcka) ⟨P.other, c_f.1.1, i'⟩ = false ∧
          inStage2BucketGen Δbucket tL par c_f.1.1 = true ∧
          w_f.1.1.2 = { es with g := { es.g with win := true }, h := w_vr.1.1.2 })) →
      w_f.1.1.2.abort = true ∨
      (w_f.1.1.2.g.win = false ∧ BucketActive q Δcka Δbucket qep tL par rem' (w_f.1.1.2, none) w_f.2) ∨
      (w_f.1.1.2.g.win = true ∧
        ∀ tWin, dfQueryTargetEpoch (St := Fig8St Pt) (fun c : Fig8C Pt => c.1.1) (.inr qdf) = some tWin →
          lastLeakGuessAdmissible (2 + Δcka) tL tWin = false ∨ EpochBad tL tWin w_f.1.1.2.g) := by
    intro P c_f w_f w_vr htarg_eq hcall hnot_tr hw_vr h_none h_rej h_acc
    rcases vRecv_bucket_step C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par hq hΔb hk hfr_eq hsr_spec rem'
        P es rc σ hact c_f none hcall w_vr hw_vr with hvr_none | ⟨hvr_rej, hact_rej⟩ | ⟨st', i', m', hvr_acc, htriv_target, hnoacc_inv, hacc_inv⟩
    · exact Or.inl (h_none hvr_none)
    · rcases h_rej hvr_rej with ⟨h1, h2⟩; rw [h1, h2]; exact Or.inr (Or.inl ⟨hwin_f, hact_rej⟩)
    · rcases h_acc st' i' m' hvr_acc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hcap_le, htriv_f, hbuck_c, h1⟩
      · rw [h1, h2]; exact Or.inr (Or.inl ⟨hwin_f, hnoacc_inv rfl hnot_tr⟩)
      · rw [h1, h2]; have hact' := hacc_inv ⟨P.other, c_f.1.1, i'⟩ rfl (Or.inl ⟨rfl, hnot_tr⟩)
        exact Or.inr (Or.inl ⟨hact'.2.1.hwin, hact'⟩)
      · rw [h1]
        refine Or.inr (Or.inr ⟨rfl, fun tWin htWin => ?_⟩)
        rw [htarg_eq, Option.some.injEq] at htWin; subst htWin
        cases hadm : lastLeakGuessAdmissible (2 + Δcka) tL c_f.1.1 with
        | false => exact Or.inl rfl
        | true =>
          exact Or.inr (Classical.byContradiction fun hnb =>
            Bool.false_ne_true (htriv_f.symm.trans (htriv_target rfl hnot_tr ⟨hbuck_c, hadm, hcap_le⟩ hnb)))
  rcases qdf with ((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · rcases transmitEBucket_bucket_step C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par hq hΔb hk hss_eq hfs_eq rem' P pm r es rc σ hact w hw with hab | hok
    · exact Or.inl hab
    · exact Or.inr (Or.inl hok)
  · change w ∈ support (runPubIdeal C ℓ encT idOf N false ((challEBucket ⟨P, m₀, m₁, r⟩).run es) rc σ) at hw
    simp only [challEBucket, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw; exact Or.inr (Or.inl ⟨hwin_f, hact_mono⟩)
  · change w ∈ support (runPubIdeal C ℓ encT idOf N false ((deliverE hk maxForwardJumps (bucketAuthCfgGen Δbucket tL par) ⟨P, c⟩).run es) rc σ) at hw
    simp only [deliverE, StateT.run_bind, StateT.run_get, pure_bind, habort_f, hwin_f, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hw
    cases hit_find : es.g.inTransit P.other c with
    | none =>
      simp only [hit_find, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
      subst hw; exact Or.inr (Or.inl ⟨hwin_f, hact_mono⟩)
    | some r_del =>
      have hr_mem := List.mem_of_find?_eq_some hit_find
      have hr_pred := List.find?_some hit_find; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_pred
      have hr_ep : r_del.pos.epoch = c.1.1 := (hwf.htrans_wf r_del hr_mem).1.trans (congrArg (fun x => x.1.1) hr_pred.2)
      simp only [hit_find] at hw
      rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw with ⟨w_vr, hw_vr, hw_fin⟩
      rcases vRecv_bucket_step C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par hq hΔb hk hfr_eq hsr_spec rem' P es rc σ hact c (some r_del)
          (Or.inr ⟨r_del, hr_mem, congrArg Prod.fst hr_pred.2⟩) w_vr hw_vr with hvr_none | ⟨hvr_rej, hact_rej⟩ | ⟨st', _, _, hvr_acc, _, _, hacc_inv⟩
      · simp only [hvr_none, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
        subst hw_fin; exact Or.inl rfl
      · simp only [hvr_rej, bucketAuthCfgGen, Bool.false_and, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
        subst hw_fin; exact Or.inr (Or.inl ⟨hwin_f, hact_rej⟩)
      · rw [hvr_acc] at hw_fin; unfold commitE at hw_fin; rw [hcm_eq] at hw_fin; dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper, liftH] at hw_fin
        simp only [bucketAuthCfgGen, StateT.run_bind, Bool.false_and, Bool.false_eq_true, ↓reduceIte, runPubIdeal] at hw_fin; subst hw_fin
        have hidem : { es.g.accept P st' r_del.pos with st := Function.update (es.g.accept P st' r_del.pos).st P st' } =
            es.g.accept P st' r_del.pos := by cases es.g; simp [GameState.accept, Function.update_idem]
        rw [hidem]; have hact' := hacc_inv r_del.pos hr_ep (Or.inr ⟨r_del, hr_mem, rfl, rfl, hr_pred.2⟩)
        exact Or.inr (Or.inl ⟨hact'.2.1.hwin, hact'⟩)
  · change w ∈ support (runPubIdeal C ℓ encT idOf N false ((injectE hk (2 + Δcka) qep (bucketAuthCfgGen Δbucket tL par) ⟨P, c⟩).run es) rc σ) at hw
    simp only [injectE, StateT.run_bind, StateT.run_get, pure_bind] at hw
    split_ifs at hw with hguard
    · simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
      subst hw; exact Or.inr (Or.inl ⟨hwin_f, hact_mono⟩)
    · have hsafe_inj : es.g.safeInj (2 + Δcka) = true := by cases hsi : es.g.safeInj (2 + Δcka) <;> [exact (hguard (by simp [hsi])).elim; rfl]
      have hnot_tr : (es.g.inTransit P.other c).isSome = false := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hguard; exact hguard.1.2
      rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw with ⟨w_vr, hw_vr, hw_fin⟩
      refine hForgeTail P c w w_vr rfl (Or.inl hsafe_inj) hnot_tr hw_vr
        (fun h => by simp only [h, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
        (fun h => by simp only [h, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact ⟨rfl, rfl⟩)
        (fun st' i' m' h => by
          simp only [h] at hw_fin
          split at hw_fin
          case isTrue _ => simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl ⟨rfl, rfl⟩
          case isFalse hcap =>
            split at hw_fin
            case isTrue _ =>
              unfold commitE at hw_fin; rw [hcm_eq] at hw_fin; dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper, liftH] at hw_fin
              simp only [StateT.run_bind, runPubIdeal] at hw_fin; subst hw_fin
              exact Or.inr (Or.inl ⟨by cases es.g; simp [GameState.accept, Function.update_idem], rfl⟩)
            case isFalse htriv =>
              simp only [bucketAuthCfgGen] at hw_fin
              cases hbuck_c : inStage2BucketGen Δbucket tL par c.1.1 with
              | false =>
                simp only [hbuck_c, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                subst hw_fin; exact Or.inl ⟨rfl, rfl⟩
              | true =>
                simp only [hbuck_c, ↓reduceIte, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                subst hw_fin; exact Or.inr (Or.inr ⟨Nat.not_lt.mp hcap, Bool.eq_false_iff.mpr htriv, rfl, rfl⟩))
  · rcases corrEPaperBucket_bucket_step C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par hq hΔb hk hrv_spec rem' P es rc σ hact w hw with hab | hok
    · exact Or.inl hab
    · exact Or.inr (Or.inl hok)
  · change w ∈ support (runPubIdeal C ℓ encT idOf N false ((deliverForgeE hk (2 + Δcka) qep (bucketAuthCfgGen Δbucket tL par) ⟨P, c, c'⟩).run es) rc σ) at hw
    simp only [deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind, habort_f, hwin_f, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hw
    cases hit_c : es.g.inTransit P.other c with
    | none =>
      simp only [hit_c, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
      subst hw; exact Or.inr (Or.inl ⟨hwin_f, hact_mono⟩)
    | some r_ref =>
      simp only [hit_c] at hw
      split_ifs at hw with hguard
      · simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
        subst hw; exact Or.inr (Or.inl ⟨hwin_f, hact_mono⟩)
      · have hr_ref_mem := List.mem_of_find?_eq_some hit_c
        have hr_ref_pred := List.find?_some hit_c; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr_ref_pred
        have hc_hdr_eq : c.1 = c'.1 := by by_contra hne; exact hguard (by simp [hne])
        have hnot_tr' : (es.g.inTransit P.other c').isSome = false := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hguard; exact hguard.1.1
        rcases runPubIdeal_liftH_bind_support _ _ es rc σ hw with ⟨w_vr, hw_vr, hw_fin⟩
        refine hForgeTail P c' w w_vr rfl
          (Or.inr ⟨r_ref, hr_ref_mem, (congrArg Prod.fst hr_ref_pred.2).trans hc_hdr_eq⟩) hnot_tr' hw_vr
          (fun h => by simp only [h, abortE, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; rfl)
          (fun h => by simp only [h, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact ⟨rfl, rfl⟩)
          (fun st' i' m' h => by
            simp only [h] at hw_fin
            split at hw_fin
            case isTrue _ => simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin; subst hw_fin; exact Or.inl ⟨rfl, rfl⟩
            case isFalse hcap =>
              have hc'_le : c'.1.1 ≤ qep + 1 := by simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at hcap; omega
              split at hw_fin
              case isTrue _ =>
                unfold commitE at hw_fin; rw [hcm_eq] at hw_fin; dsimp only [mkBucketHk, hooksFSMultiDFBucketPaper, liftH] at hw_fin
                simp only [StateT.run_bind, runPubIdeal] at hw_fin; subst hw_fin
                exact Or.inr (Or.inl ⟨by cases es.g; simp [GameState.accept, Function.update_idem], rfl⟩)
              case isFalse htriv =>
                simp only [bucketAuthCfgGen] at hw_fin
                cases hbuck_c : inStage2BucketGen Δbucket tL par c'.1.1 with
                | false =>
                  simp only [hbuck_c, Bool.false_eq_true, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                  subst hw_fin; exact Or.inl ⟨rfl, rfl⟩
                | true =>
                  simp only [hbuck_c, ↓reduceIte, StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw_fin
                  subst hw_fin; exact Or.inr (Or.inr ⟨hc'_le, Bool.eq_false_iff.mpr htriv, rfl, rfl⟩))

private theorem raw_frozen_on_abort_or_win
    (N Δcka Δbucket qep : ℕ) (tL : Option ℕ) (par : Bool) (hk : BucketHooks Pt ℓ)
    (qdf : (CryptoGames.SM.Construction.DeliverForge.specDF (Fig8St Pt) (MsgPub ℓ) (BitVec 256) (Fig8C Pt)).Domain)
    (es : BucketEState Pt ℓ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hfrozen : es.abort = true ∨ es.g.win = true) (w : _)
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((implEDFPaperBucketRaw hk (2 + Δcka) qep maxForwardJumps (bucketAuthCfgGen Δbucket tL par) (.inr qdf)).run es) rc σ)) :
    w.1.1.2 = es := by
  have hcond : (es.abort || es.g.win) = true := by rcases hfrozen with h | h <;> simp [h]
  rcases qdf with ((((⟨P, pm, r⟩ | ⟨P, m₀, m₁, r⟩) | ⟨P, c⟩) | ⟨P, c⟩) | P) | ⟨P, c, c'⟩
  · change w ∈ support (runPubIdeal C ℓ encT idOf N false ((transmitEBucket hk (2 + Δcka) qep ⟨P, pm, r⟩).run es) rc σ) at hw
    simp only [transmitEBucket, StateT.run_bind, StateT.run_get, pure_bind, hcond, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw; rfl
  · change w ∈ support (runPubIdeal C ℓ encT idOf N false ((challEBucket ⟨P, m₀, m₁, r⟩).run es) rc σ) at hw
    simp only [challEBucket, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw; rfl
  · change w ∈ support (runPubIdeal C ℓ encT idOf N false ((deliverE hk maxForwardJumps (bucketAuthCfgGen Δbucket tL par) ⟨P, c⟩).run es) rc σ) at hw
    simp only [deliverE, StateT.run_bind, StateT.run_get, pure_bind, hcond, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw; rfl
  · change w ∈ support (runPubIdeal C ℓ encT idOf N false ((injectE hk (2 + Δcka) qep (bucketAuthCfgGen Δbucket tL par) ⟨P, c⟩).run es) rc σ) at hw
    simp only [injectE, StateT.run_bind, StateT.run_get, pure_bind] at hw
    have hg : (es.abort || es.g.win || (es.g.inTransit P.other c).isSome || !(es.g.safeInj (2 + Δcka))) = true := by simp [hcond]
    simp only [hg, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw; rfl
  · change w ∈ support (runPubIdeal C ℓ encT idOf N false ((corrEPaperBucket hk P).run es) rc σ) at hw
    simp only [corrEPaperBucket, StateT.run_bind, StateT.run_get, pure_bind] at hw
    have hg : (es.abort || es.g.win || !(es.g.corrAllowedPaper P)) = true := by simp [hcond]
    simp only [hg, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw; rfl
  · change w ∈ support (runPubIdeal C ℓ encT idOf N false ((deliverForgeE hk (2 + Δcka) qep (bucketAuthCfgGen Δbucket tL par) ⟨P, c, c'⟩).run es) rc σ) at hw
    simp only [deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind, hcond, ↓reduceIte, StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw
    subst hw; rfl

theorem implEDFPaperBucketAny_coins_bucketInv
    (q N Δcka Δbucket qep : ℕ) (mode : Option Bool) (tL : Option ℕ) (par : Bool)
    (rem n : ℕ) (st : BucketEState Pt ℓ × Option ℕ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hinv : BucketInv q Δcka Δbucket qep tL par rem st σ) (w : _)
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((mkBucketImpl C ℓ Dh encPt encT idOf q Δcka Δbucket qep mode tL par false (.inl n)).run st) rc σ)) :
    BucketInv q Δcka Δbucket qep tL par rem w.1.1.2 w.2 := by
  rcases st with ⟨es, winEp⟩
  have hnw : (!es.g.win && es.g.win) = false := by cases es.g.win <;> rfl
  rcases mode with _ | (_ | _) <;> (
    simp only [mkBucketImpl, implEDFPaperBucket, implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF,
      Bool.false_eq_true, ↓reduceIte, StateT.run_mk] at hw
    rcases runPubIdeal_bind_support_false _ _ rc σ hw with ⟨v, hv, hw'⟩
    rcases runPubIdeal_coinsE_support C ℓ encT idOf N n es rc σ hv with ⟨hve, hvrc, hvσ⟩
    rw [hve, hvrc, hvσ] at hw'
    simp only [hnw, Bool.false_eq_true, ↓reduceIte, runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hw'
    subst hw'; exact hinv)

theorem implEDFPaperBucketAny_inr_bucketInv
    (q N Δcka Δbucket qep : ℕ) (mode : Option Bool) (tL : Option ℕ) (par : Bool)
    (hq : 1 ≤ q) (hΔb : 2 ≤ Δbucket) (rem' : ℕ)
    (qdf : (CryptoGames.SM.Construction.DeliverForge.specDF (Fig8St Pt) (MsgPub ℓ) (BitVec 256) (Fig8C Pt)).Domain)
    (st : BucketEState Pt ℓ × Option ℕ) (rc : ℕ → Bool) (σ : ℕ → Option (IdealHSt Pt ℓ))
    (hinv : BucketInv q Δcka Δbucket qep tL par (rem' + 1) st σ) (w : _)
    (hw : w ∈ support (runPubIdeal C ℓ encT idOf N false
      ((mkBucketImpl C ℓ Dh encPt encT idOf q Δcka Δbucket qep mode tL par false (.inr qdf)).run st) rc σ)) :
    BucketInv q Δcka Δbucket qep tL par rem' w.1.1.2 w.2 := by
  rcases st with ⟨es, winEp⟩
  let hk : BucketHooks Pt ℓ := hkOfMode C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep mode tL par false
  have hrv_spec : ∀ ctx P vp hs rc0 σ0 w0,
      w0 ∈ support (runPubIdeal C ℓ encT idOf N false ((hk.reveal ctx P vp).run hs) rc0 σ0) →
      w0.1.1.1 = none ∨
      w0 ∈ support (runPubIdeal C ℓ encT idOf N false
        (((mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).reveal ctx P vp).run hs) rc0 σ0) := by
    intro ctx P vp hs rc0 σ0 w0 hw0
    rcases mode with _ | (_ | _)
    · exact Or.inr hw0
    · dsimp only [hk, hkOfMode, mkBucketModeHk, hooksFSMultiDFBucketPaperMode] at hw0
      simp only [Bool.false_eq_true, ↓reduceIte] at hw0
      split_ifs at hw0
      · simp only [StateT.run_pure, runPubIdeal, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hw0
        subst hw0; exact Or.inl rfl
      · exact Or.inr hw0
    · exact Or.inr hw0
  have hraw_wrap : ∃ z ∈ support (runPubIdeal C ℓ encT idOf N false
        ((implEDFPaperBucketRaw hk (2 + Δcka) qep maxForwardJumps (bucketAuthCfgGen Δbucket tL par) (.inr qdf)).run es) rc σ),
      w.2 = z.2 ∧ w.1.1.2.1 = z.1.1.2 ∧
      ((!es.g.win && z.1.1.2.g.win) = false → w.1.1.2.2 = winEp) ∧
      (∀ tWin, (!es.g.win && z.1.1.2.g.win) = true → w.1.1.2.2 = some tWin →
        w.1.1.2.2 = winEp ∨ dfQueryTargetEpoch (St := Fig8St Pt) (fun c : Fig8C Pt => c.1.1) (.inr qdf) = some tWin) := by
    rcases mode with _ | (_ | _)
    · simp only [mkBucketImpl, implEDFPaperBucket, withWinEpDF, StateT.run_mk] at hw
      rcases runPubIdeal_bind_support_false _ _ rc σ hw with ⟨z, hz, hwz⟩
      simp only [runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hwz; subst hwz
      exact ⟨z, hz, rfl, rfl, fun hnw => by simp [hnw], fun _ hw_t htWin => by simp only [hw_t, ↓reduceIte] at htWin; exact Or.inr htWin⟩
    · simp only [mkBucketImpl, implEDFPaperBucketMode, withWinEpDFMode, Bool.false_eq_true, ↓reduceIte, StateT.run_mk] at hw
      rcases runPubIdeal_bind_support_false _ _ rc σ hw with ⟨z, hz, hwz⟩
      simp only [runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hwz; subst hwz
      refine ⟨z, hz, rfl, rfl, fun hnw => by simp [hnw], fun tWin hw_t htWin => ?_⟩
      rcases qdf with ((((q1 | q2) | q3) | ⟨_, _⟩) | q5) | q6
      · simp only [hw_t, ↓reduceIte]; exact Or.inl trivial
      · simp only [hw_t, ↓reduceIte]; exact Or.inl trivial
      · simp only [hw_t, ↓reduceIte]; exact Or.inl trivial
      · dsimp only at htWin ⊢; simp only [hw_t, ↓reduceIte] at htWin ⊢
        split_ifs at htWin ⊢ <;> [exact Or.inr htWin; exact Or.inl rfl]
      · simp only [hw_t, ↓reduceIte]; exact Or.inl trivial
      · simp only [hw_t, ↓reduceIte]; exact Or.inl trivial
    · simp only [mkBucketImpl, implEDFPaperBucketMode, withWinEpDFMode, ↓reduceIte, withWinEpDF, StateT.run_mk] at hw
      rcases runPubIdeal_bind_support_false _ _ rc σ hw with ⟨z, hz, hwz⟩
      simp only [runPubIdeal, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hwz; subst hwz
      exact ⟨z, hz, rfl, rfl, fun hnw => by simp [hnw], fun _ hw_t htWin => by simp only [hw_t, ↓reduceIte] at htWin; exact Or.inr htWin⟩
  rcases hraw_wrap with ⟨z, hz, hw_σ, hw_es, hno_flip, hon_flip⟩
  rw [hw_σ]
  dsimp only [BucketInv, BucketWon, BucketActive] at hinv
  rcases hinv with hab | hwon | hact
  · have heq := raw_frozen_on_abort_or_win C ℓ encT idOf N Δcka Δbucket qep tL par hk qdf es rc σ (Or.inl hab) z hz
    exact Or.inl ((congrArg EState.abort hw_es).trans (heq.symm ▸ hab))
  · have heq := raw_frozen_on_abort_or_win C ℓ encT idOf N Δcka Δbucket qep tL par hk qdf es rc σ (Or.inr hwon.1) z hz
    have hnw : (!es.g.win && z.1.1.2.g.win) = false := by simp [hwon.1]
    have hst_eq : w.1.1.2 = (es, winEp) := Prod.ext (hw_es.trans heq) (hno_flip hnw)
    rw [hst_eq]; exact Or.inr (Or.inl hwon)
  · have hwin_f : es.g.win = false := hact.2.1.hwin; have hwinEp_none : winEp = none := hact.1
    have hss_eq : hk.startSend = (mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).startSend := by rcases mode with _ | (_ | _) <;> rfl
    have hfs_eq : hk.fsSend = (mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).fsSend := by rcases mode with _ | (_ | _) <;> rfl
    have hfr_eq : hk.fsRecv = (mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).fsRecv := by rcases mode with _ | (_ | _) <;> rfl
    have hcm_eq : hk.commit = (mkBucketHk C ℓ Dh encPt encT idOf (q + 1) Δcka Δbucket qep tL par false).commit := by rcases mode with _ | (_ | _) <;> rfl
    rcases implEDFPaperBucketRaw_inr_step C ℓ Dh encPt encT idOf q N Δcka Δbucket qep tL par
        hq hΔb hk hss_eq hfs_eq hfr_eq hcm_eq
        (fun t_recv P ctx γ σr Tn hs hlen =>
          startRecv_bucketAny_coinOnly C ℓ Dh encPt encT idOf q N Δcka Δbucket qep mode tL par hq t_recv P ctx γ σr Tn hs hlen)
        hrv_spec rem' qdf es rc σ ⟨rfl, hact.2.1, hact.2.2⟩ z hz with hab' | ⟨hwin'_f, hact'⟩ | ⟨hwin'_t, hbad_win⟩
    · exact Or.inl ((congrArg EState.abort hw_es).trans hab')
    · have hnw : (!es.g.win && z.1.1.2.g.win) = false := by simp [hwin_f, hwin'_f]
      have hst_eq : w.1.1.2 = (z.1.1.2, none) := Prod.ext hw_es ((hno_flip hnw).trans hwinEp_none)
      rw [hst_eq]; exact Or.inr (Or.inr hact')
    · have hw_t : (!es.g.win && z.1.1.2.g.win) = true := by simp [hwin_f, hwin'_t]
      refine Or.inr (Or.inl ⟨(congrArg (fun x => x.g.win) hw_es).trans hwin'_t, fun tWin htWin => ?_⟩)
      rw [hw_es]
      rcases hon_flip tWin hw_t htWin with hEq | htarget
      · rw [hwinEp_none] at hEq; rw [hEq] at htWin; cases htWin
      · exact hbad_win tWin htarget

end BucketEngineStep

end BucketCore

end

end Computational.Proofs.E2E.SessionAuthMultiEndBucketCore
