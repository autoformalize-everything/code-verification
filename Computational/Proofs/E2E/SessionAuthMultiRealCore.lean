/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SessionAuthMultiRealBase -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.PubToAD
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.MsgAeadCorrect
import Computational.Proofs.SignalWireRoundTrip

/-!
# Shared Real Multi-Session Coupling Core

Generic reusable components shared across `SessionAuthMultiReal*`:
1. `OffZeroBound` + `HooksInRange`: generic off-range 0-query proofs for `SM.Engine` hooks.
2. `EqDistRel` + `HooksEqDist` + `lazyKeyImpl`: generic lazy-to-eager key-slot alignment via
   `keySlot_lazy_eq_eager`.
3. `LePhase`, `pubFsImplOpt`, `sim_liftFS_*`, `GSync`, `GameState` & `ActiveSessInv` helpers.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Computational.Proofs.E2E.SessionAuthMultiRealCore

public section

open scoped ENNReal MeasureTheory
open OracleSpec OracleComp
open _root_.CryptoGames (Party CKAScheme PRFPRNG FSAEADScheme AEADScheme)
open _root_.CryptoGames.CBC (Plain)
open _root_.CryptoGames.CKA (DHFun dhScheme)
open _root_.CryptoGames.Ratchet (rootPRNG)
open _root_.CryptoGames.FSAEAD (RatchetSenderState RatchetReceiverState ReceiveResult
  withPub fromAEADPRG transmitQuery challengeQuery corruptSenderQuery deliverQuery injectQuery
  injectImpl)
open _root_.CryptoGames.FSAEAD.Thm5 (HSt DG SpecialOps hp hInit
  transmitHWith corruptSenderH deliverH injectH)
open _root_.CryptoGames.FSAEAD.Thm5.Ends (mkRState keyAt SyncRML modifyGet_run
  receive_real_of_in_window inject_syncRML_of_lookahead_none inject_syncRML_of_not_lookahead)
open _root_.CryptoGames.FSAEAD.Thm5On (InTransitOk inTransitOk_of_injectH_lookahead_none
  inTransitOk_of_injectH_not_lookahead)
open _root_.CryptoGames.SM (GameState Pos Record RecvResult Config healedBy ltOpt maxOpt
  canon authLosingConditionsAvoided)
open _root_.CryptoGames.SM.Engine (VP EState Ctx Hooks HM EM TComp liftH
  vSend vRecv commitE transmitE deliverE injectE abortE coinsE)
open _root_.CryptoGames.SM.Construction.AuthL11 (lImpl nilSpec)
open _root_.CryptoGames.SM.Construction (PartyState Header healEpoch realParty
  FSMultiSpec FSMultiBook FSMultiDFBucketState liftFSMultiDFBucket sampleT)
open _root_.CryptoGames.SM.Construction.DeliverForge (AdversaryDF SchemeAdversaryDF
  MakesAtMostQueriesDF specDF implEDFPaperBucketRaw implEDFPaperBucketMode
  engRunDFPaperBucketMode withWinEpDF withWinEpDFMode transmitEBucket challEBucket
  corrEPaperBucket deliverForgeE postLeak)
open _root_.CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps
  rustLenBound SignalRoundTripShort)
open _root_.CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart
  LibsignalCiphertextWithSalt32 lFS lAeadR lIdeal lPubOf lChainPRG)
open _root_.CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (signalRoundTripShort_proto)
open _root_.CryptoVerification.E2E.Signed.SessionRouter (lazyInit sessLift sessLift_inl
  sessLift_inr sessLiftCore multiSessSpec sessOffRange)
open _root_.CryptoVerification.E2E.Signed.SessionFS (fsImpl)
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopShallow
open Computational.Proofs.SessionCostedFig8.BucketFSAuthBridgeHopHalt

/-! ### 1. Generic `OffZeroBound` and `HooksInRange` -/

section OffZero

inductive OffZeroBound {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (P : spec.Domain → Bool) (post : α → Prop) : OracleComp spec α → Prop where
  | pure {a : α} (ha : post a) : OffZeroBound P post (Pure.pure a)
  | query_bind {t : spec.Domain} {k : spec.Range t → OracleComp spec α}
      (ht : P t = false) (hk : ∀ y, OffZeroBound P post (k y)) :
      OffZeroBound P post (liftM (OracleSpec.query t) >>= k)

theorem OffZeroBound.bind {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    {P : spec.Domain → Bool} {mid : α → Prop} {post : β → Prop}
    {mx : OracleComp spec α} {f : α → OracleComp spec β}
    (h : OffZeroBound P mid mx) (hf : ∀ a, mid a → OffZeroBound P post (f a)) :
    OffZeroBound P post (mx >>= f) := by
  induction h with
  | pure ha => rw [pure_bind]; exact hf _ ha
  | query_bind ht _ ih => rw [bind_assoc]; exact OffZeroBound.query_bind ht ih

theorem OffZeroBound.mono {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {P : spec.Domain → Bool} {p₁ p₂ : α → Prop} {mx : OracleComp spec α}
    (h : OffZeroBound P p₁ mx) (himp : ∀ a, p₁ a → p₂ a) : OffZeroBound P p₂ mx :=
  by simpa [bind_pure] using h.bind fun a ha => OffZeroBound.pure (himp a ha)

theorem OffZeroBound.query_false {ι : Type} {spec : OracleSpec.{0, 0} ι}
    {P : spec.Domain → Bool} {t : spec.Domain} (ht : P t = false) :
    OffZeroBound P (fun _ => True) (query (spec := spec) t) := by
  have hq : (query (spec := spec) t : OracleComp spec _) =
      liftM (OracleSpec.query t) >>= Pure.pure := by
    rw [show (query (spec := spec) t : OracleComp spec _) = liftM (OracleSpec.query t) from rfl,
      bind_pure]
  rw [hq]
  exact OffZeroBound.query_bind ht fun _ => OffZeroBound.pure trivial

theorem OffZeroBound.to_isQueryBoundP {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    {P : spec.Domain → Bool} {post : α → Prop} {oa : OracleComp spec α}
    (h : OffZeroBound P post oa) : oa.IsQueryBoundP (fun x => P x = true) 0 := by
  induction h with
  | pure _ => exact isQueryBoundP_pure _ _ 0
  | query_bind ht _ ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp [ht]), fun y => by simpa [ht] using ih y⟩

theorem OffZeroBound.of_probComp {ι₀ : Type} {spec₀ : OracleSpec.{0, 0} ι₀} {α : Type}
    {P : (unifSpec + spec₀).Domain → Bool} (hInl : ∀ u, P (.inl u) = false) (oa : ProbComp α) :
    OffZeroBound P (fun _ => True) (liftM oa : OracleComp (unifSpec + spec₀) α) := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    change OffZeroBound P (fun _ => True) (Pure.pure a)
    exact OffZeroBound.pure trivial
  | query_bind t k ih =>
    change OffZeroBound P (fun _ => True)
      ((query (spec := unifSpec + spec₀) (.inl t)) >>= fun u =>
        (liftM (k u) : OracleComp (unifSpec + spec₀) α))
    exact (OffZeroBound.query_false (hInl t)).bind fun u _ => ih u

theorem off_sampleT {ι₀ : Type} {tspec : OracleSpec.{0, 0} ι₀}
    {P : (unifSpec + tspec).Domain → Bool} (hInl : ∀ u, P (.inl u) = false)
    (α : Type) [SampleableType α] :
    OffZeroBound P (fun _ => True) (sampleT (tspec := tspec) α) :=
  OffZeroBound.of_probComp hInl ($ᵗ α : ProbComp α)

theorem off_lift_sampleT {ι₀ : Type} {tspec : OracleSpec.{0, 0} ι₀} {HS : Type}
    (P : (unifSpec + tspec).Domain → Bool) (hInl : ∀ u, P (.inl u) = false)
    (α : Type) [SampleableType α] (Q : HS → Prop) (h : HS) (hQ : Q h) :
    OffZeroBound P (fun z => Q z.2) ((StateT.lift (sampleT (tspec := tspec) α)).run h) := by
  rw [StateT.run_lift]
  exact (off_sampleT hInl α).bind fun _ _ => OffZeroBound.pure hQ

theorem off_simulateQ_run_fuel {ι₁ ι₂ : Type}
    {spec₁ : OracleSpec.{0, 0} ι₁} {spec₂ : OracleSpec.{0, 0} ι₂} {S α : Type}
    (P : (unifSpec + spec₂).Domain → Bool) (Inv : ℕ → S → Prop)
    (impl : QueryImpl (unifSpec + spec₁) (StateT S (OracleComp (unifSpec + spec₂))))
    (hInl : ∀ (u : unifSpec.Domain) (st : S) (rem : ℕ),
      Inv rem st → OffZeroBound P (fun z => Inv rem z.2) ((impl (.inl u)).run st))
    (hInr : ∀ (qr : spec₁.Domain) (st : S) (rem : ℕ),
      Inv (rem + 1) st → OffZeroBound P (fun z => Inv rem z.2) ((impl (.inr qr)).run st)) :
    ∀ (rem : ℕ) (oa : OracleComp (unifSpec + spec₁) α)
      (_hq : oa.IsQueryBoundP (fun x => x.isRight = true) rem) (st : S),
      Inv rem st → OffZeroBound P (fun _ => True) ((simulateQ impl oa).run st) := by
  intro rem oa
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a =>
    intro _ st _
    change OffZeroBound P (fun _ => True) (Pure.pure (a, st))
    exact OffZeroBound.pure trivial
  | query_bind t k ih =>
    intro hq st hst
    simp only [simulateQ_query_bind, StateT.run_bind]
    rw [isQueryBoundP_query_bind_iff] at hq
    rcases t with u | qr
    · exact (hInl u st rem hst).bind fun z hz => ih z.1 rem (by simpa using hq.2 z.1) z.2 hz
    · rcases rem with _ | rem'
      · simp at hq
      · exact (hInr qr st rem' hst).bind fun z hz => ih z.1 rem' (by simpa using hq.2 z.1) z.2 hz

theorem liftH_run_eq {ι : Type} {tspec : OracleSpec.{0, 0} ι}
    {Γv T Sv SSv RSv M E HS α : Type}
    (x : HM tspec HS α) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) :
    (liftH x).run es = (x.run es.h >>= fun p => pure (p.1, { es with h := p.2 })) := rfl

section HooksInRangeLemmas

variable {ι : Type} {tspec : OracleSpec.{0, 0} ι}
  {HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type}

structure HooksInRange
    (P : (unifSpec + tspec).Domain → Bool)
    (InvH : ℕ → HS → Prop)
    (InvSS : SSv → Prop) (InvRS : RSv → Prop)
    (hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) : Prop where
  hInl : ∀ u, P (.inl u) = false
  mono : ∀ {rem₁ rem₂ h}, rem₁ ≤ rem₂ → InvH rem₂ h → InvH rem₁ h
  startSend : ∀ rem ctx Q t0 γ0 σ0 r0 h, 1 ≤ t0 → InvH (rem + 1) h →
    OffZeroBound P
      (fun z => InvH rem z.2 ∧ ∀ γ' T' σ' ssv, z.1 = some (γ', T', σ', ssv) → InvSS ssv)
      ((hk.startSend ctx Q t0 γ0 σ0 r0).run h)
  startRecv : ∀ rem ctx Q t0 γ0 σ0 tn0 h, 1 ≤ t0 → InvH (rem + 1) h →
    OffZeroBound P
      (fun z => InvH rem z.2 ∧ ∀ γ' σ' rsv, z.1 = some (some (γ', σ', rsv)) → InvRS rsv)
      ((hk.startRecv ctx Q t0 γ0 σ0 tn0).run h)
  fsSend : ∀ rem ctx Q t0 ssv hdr m pair h, InvSS ssv → InvH rem h →
    OffZeroBound P
      (fun z => InvH rem z.2 ∧ ∀ ssv' e, z.1 = some (ssv', e) → InvSS ssv')
      ((hk.fsSend ctx Q t0 ssv hdr m pair).run h)
  fsRecv : ∀ rem ctx Q t0 rsv hdr e rec h, InvRS rsv → InvH rem h →
    OffZeroBound P
      (fun z => InvH rem z.2 ∧ ∀ rsv' i m, z.1 = some (some (rsv', i, m)) → InvRS rsv')
      ((hk.fsRecv ctx Q t0 rsv hdr e rec).run h)
  commit : ∀ rem ctx Q old new h,
    (∀ s, new.vS = some s → InvSS s) → (∀ u r, new.vR u = some r → InvRS r) → InvH rem h →
    OffZeroBound P
      (fun z => InvH rem z.2 ∧
        ∀ vp', z.1 = some vp' →
          (∀ s, vp'.vS = some s → InvSS s) ∧ (∀ u r, vp'.vR u = some r → InvRS r))
      ((hk.commit ctx Q old new).run h)
  reveal : ∀ rem ctx Q vp h,
    (∀ s, vp.vS = some s → InvSS s) → (∀ u r, vp.vR u = some r → InvRS r) → InvH (rem + 1) h →
    OffZeroBound P (fun z => InvH rem z.2) ((hk.reveal ctx Q vp).run h)

@[expose] def VPInv (InvSS : SSv → Prop) (InvRS : RSv → Prop)
    (vp : VP Γv T Sv SSv RSv) : Prop :=
  (∀ s, vp.vS = some s → InvSS s) ∧ (∀ u r, vp.vR u = some r → InvRS r)

@[expose] def ESInv (InvH : ℕ → HS → Prop) (InvSS : SSv → Prop) (InvRS : RSv → Prop)
    (rem : ℕ) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) : Prop :=
  (∀ Q, VPInv InvSS InvRS (es.g.st Q)) ∧ InvH rem es.h

theorem vpInv_update {InvSS : SSv → Prop} {InvRS : RSv → Prop}
    {st : Party → VP Γv T Sv SSv RSv} (h : ∀ Q, VPInv InvSS InvRS (st Q))
    (Q : Party) {vp' : VP Γv T Sv SSv RSv} (hvp : VPInv InvSS InvRS vp') :
    ∀ R, VPInv InvSS InvRS (Function.update st Q vp' R) := fun R => by
  by_cases hR : R = Q <;> [subst hR; skip] <;> simp [Function.update_of_ne, *]

theorem HooksInRange.vSend_ok [Inhabited E]
    {P : (unifSpec + tspec).Domain → Bool}
    {InvH : ℕ → HS → Prop} {InvSS : SSv → Prop} {InvRS : RSv → Prop}
    {hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv}
    (H : HooksInRange P InvH InvSS InvRS hk)
    (rem : ℕ) (ctx : Ctx Γv T Sv SSv RSv M E) (Q : Party) (vp : VP Γv T Sv SSv RSv)
    (m : M) (pair : Option (M × M)) (r : Option CCoins) (h : HS)
    (hvp : VPInv InvSS InvRS vp) (hH : InvH (rem + 1) h) :
    OffZeroBound P
      (fun z => InvH rem z.2 ∧ ∀ vp' ct, z.1 = some (vp', ct) → VPInv InvSS InvRS vp')
      ((vSend hk ctx Q vp m pair r).run h) := by
  unfold vSend
  by_cases hs : vp.id.sendsIn (vp.tcur + 1)
  · simp only [hs, ↓reduceIte, StateT.run_bind]
    refine (H.startSend rem ctx Q (vp.tcur + 1) vp.γ vp.root r h (by omega) hH).bind ?_
    rintro ⟨out, h1⟩ ⟨hH1, hout⟩
    rcases out with _ | ⟨γ', T', σ', ssv⟩
    · exact OffZeroBound.pure ⟨hH1, fun _ _ hc => by cases hc⟩
    · simp only [StateT.run_bind]
      refine (H.fsSend rem ctx Q (vp.tcur + 1) ssv (vp.tcur + 1, some T') m pair h1
        (hout _ _ _ _ rfl) hH1).bind ?_
      rintro ⟨fsOut, h2⟩ ⟨hH2, hfs⟩
      rcases fsOut with _ | ⟨ssv', e⟩
      · exact OffZeroBound.pure ⟨hH2, fun _ _ hc => by cases hc⟩
      · exact OffZeroBound.pure ⟨hH2, fun _ _ hc => by cases hc; exact ⟨fun _ he => by cases he; exact hfs _ _ rfl, hvp.2⟩⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, pure_bind]
    cases hvs : vp.vS with
    | none =>
      simp only [StateT.run_pure]
      exact OffZeroBound.pure ⟨H.mono (Nat.le_succ rem) hH, fun _ _ hc => by cases hc; exact hvp⟩
    | some ssv =>
      simp only [StateT.run_bind]
      refine (H.fsSend rem ctx Q vp.tcur ssv (vp.tcur, vp.curCkaMsg) m pair h
        (hvp.1 ssv hvs) (H.mono (Nat.le_succ rem) hH)).bind ?_
      rintro ⟨fsOut, h1⟩ ⟨hH1, hfs⟩
      rcases fsOut with _ | ⟨ssv', e⟩ <;> simp only [StateT.run_pure]
      · exact OffZeroBound.pure ⟨hH1, fun _ _ hc => by cases hc⟩
      · exact OffZeroBound.pure ⟨hH1, fun _ _ hc => by cases hc; exact ⟨fun _ he => by cases he; exact hfs _ _ rfl, hvp.2⟩⟩

theorem HooksInRange.vRecv_ok [Inhabited E]
    {P : (unifSpec + tspec).Domain → Bool}
    {InvH : ℕ → HS → Prop} {InvSS : SSv → Prop} {InvRS : RSv → Prop}
    {hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv}
    (H : HooksInRange P InvH InvSS InvRS hk)
    (rem : ℕ) (ctx : Ctx Γv T Sv SSv RSv M E) (Q : Party) (vp : VP Γv T Sv SSv RSv)
    (c : Header T × E) (rec : Option (Record M (Header T × E))) (h : HS)
    (hvp : VPInv InvSS InvRS vp) (hH : InvH (rem + 1) h) :
    OffZeroBound P
      (fun z => InvH rem z.2 ∧ ∀ vp' t' i' m', z.1 = some (some (vp', t', i', m')) →
        VPInv InvSS InvRS vp')
      ((vRecv hk ctx Q vp c rec).run h) := by
  have hvp_upd : ∀ (ep : ℕ) (rsv' : RSv), InvRS rsv' →
      ∀ u r, Function.update vp.vR ep (some rsv') u = some r → InvRS r := fun ep rsv' hr u r hu => by
    by_cases huEq : u = ep
    · subst huEq; simp only [Function.update_self, Option.some.injEq] at hu; exact hu ▸ hr
    · simp only [Function.update_of_ne huEq] at hu; exact hvp.2 u r hu
  rcases c with ⟨⟨t_hdr, optTn⟩, e⟩; unfold vRecv
  by_cases hg : (vp.id.sendsIn t_hdr || decide (vp.tcur + 1 < t_hdr)) = true
  · simp only [hg, ↓reduceIte, StateT.run_pure]
    exact OffZeroBound.pure ⟨H.mono (Nat.le_succ rem) hH, fun _ _ _ _ hc => by cases hc⟩
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : t_hdr = vp.tcur + 1
    · subst ht; simp only [↓reduceIte]
      rcases optTn with _ | Tn
      · exact OffZeroBound.pure ⟨H.mono (Nat.le_succ rem) hH, fun _ _ _ _ hc => by cases hc⟩
      · simp only [StateT.run_bind]
        refine (H.startRecv rem ctx Q (vp.tcur + 1) vp.γ vp.root Tn h (by omega) hH).bind ?_
        rintro ⟨out, h1⟩ ⟨hH1, hout⟩
        rcases out with _ | (_ | ⟨γ', σ', rsv⟩)
        · exact OffZeroBound.pure ⟨hH1, fun _ _ _ _ hc => by cases hc⟩
        · exact OffZeroBound.pure ⟨hH1, fun _ _ _ _ hc => by cases hc⟩
        · simp only [pure_bind, StateT.run_bind, Function.update_self]
          refine (H.fsRecv rem ctx Q (vp.tcur + 1) rsv (vp.tcur + 1, some Tn) e rec h1
            (hout _ _ _ rfl) hH1).bind ?_
          rintro ⟨fsOut, h2⟩ ⟨hH2, hfs⟩
          rcases fsOut with _ | (_ | ⟨rsv', i', m'⟩) <;> simp only [StateT.run_pure]
          · exact OffZeroBound.pure ⟨hH2, fun _ _ _ _ hc => by cases hc⟩
          · exact OffZeroBound.pure ⟨hH2, fun _ _ _ _ hc => by cases hc⟩
          · exact OffZeroBound.pure ⟨hH2, fun _ _ _ _ hc => by
              cases hc; simp only [Function.update_idem]; exact ⟨hvp.1, hvp_upd _ _ (hfs _ _ _ rfl)⟩⟩
    · simp only [ht, ↓reduceIte, pure_bind]
      cases hvr : vp.vR t_hdr with
      | none =>
        simp only [StateT.run_pure]
        exact OffZeroBound.pure ⟨H.mono (Nat.le_succ rem) hH, fun _ _ _ _ hc => by cases hc⟩
      | some rsv =>
        simp only [StateT.run_bind]
        refine (H.fsRecv rem ctx Q t_hdr rsv (t_hdr, optTn) e rec h
          (hvp.2 t_hdr rsv hvr) (H.mono (Nat.le_succ rem) hH)).bind ?_
        rintro ⟨fsOut, h1⟩ ⟨hH1, hfs⟩
        rcases fsOut with _ | (_ | ⟨rsv', i', m'⟩) <;> simp only [StateT.run_pure]
        · exact OffZeroBound.pure ⟨hH1, fun _ _ _ _ hc => by cases hc⟩
        · exact OffZeroBound.pure ⟨hH1, fun _ _ _ _ hc => by cases hc⟩
        · exact OffZeroBound.pure ⟨hH1, fun _ _ _ _ hc => by cases hc; exact ⟨hvp.1, hvp_upd _ _ (hfs _ _ _ rfl)⟩⟩

section HooksInRangeDec

variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
  {P : (unifSpec + tspec).Domain → Bool}
  {InvH : ℕ → HS → Prop} {InvSS : SSv → Prop} {InvRS : RSv → Prop}
  {hk : Hooks tspec HS Γ T Sig SS RS M E CCoins Γv Sv SSv RSv}

theorem HooksInRange.commitE_ok (H : HooksInRange P InvH InvSS InvRS hk)
    (rem : ℕ) (s : Ctx Γv T Sv SSv RSv M E) (Q : Party) (old new : VP Γv T Sv SSv RSv)
    (pos : Pos) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (hs : ∀ R, VPInv InvSS InvRS (s.st R)) (hnew : VPInv InvSS InvRS new)
    (hes : ESInv InvH InvSS InvRS rem es) :
    OffZeroBound P
      (fun z => ESInv InvH InvSS InvRS rem z.2 ∧
        ∀ s', z.1 = some s' → ∀ R, VPInv InvSS InvRS (s'.st R))
      ((commitE hk s Q old new pos).run es) := by
  unfold commitE abortE
  simp only [StateT.run_bind, liftH_run_eq, bind_assoc, pure_bind]
  refine (H.commit rem (s.accept Q new pos) Q old new es.h hnew.1 hnew.2 hes.2).bind ?_
  rintro ⟨out, h1⟩ ⟨hH1, hout⟩
  rcases out with _ | new'
  · exact OffZeroBound.pure ⟨⟨hes.1, hH1⟩, fun _ hc => by cases hc⟩
  · simp only [StateT.run_pure]
    exact OffZeroBound.pure ⟨⟨hes.1, hH1⟩, fun _ hc => by cases hc; exact vpInv_update (vpInv_update hs Q hnew) Q (hout new' rfl)⟩

theorem HooksInRange.vSend_step_ok (H : HooksInRange P InvH InvSS InvRS hk) (Δ rem : ℕ)
    (s₁ : Ctx Γv T Sv SSv RSv M E) (Q : Party) (m : M) (pair : Option (M × M))
    (r : Option CCoins) (ch : Bool) (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (hst1 : s₁.st = es.g.st) (hes : ESInv InvH InvSS InvRS (rem + 1) es) :
    OffZeroBound P (fun z => ESInv InvH InvSS InvRS rem z.2)
      ((do
        match ← liftH (vSend hk s₁ Q (s₁.st Q) m pair r) with
        | none => abortE; return none
        | some (st', c) =>
          let rec_ : Record M (Header T × E) := ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m, c⟩
          modify fun es => { es with g := s₁.record Δ Q st' rec_ ch }
          return some c :
        EM tspec Γv T Sv SSv RSv M E HS (Option (Header T × E))).run es) := by
  simp only [liftH_run_eq, abortE, StateT.run_bind, bind_assoc, pure_bind]
  refine (H.vSend_ok rem s₁ Q (s₁.st Q) m pair r es.h (hst1 ▸ hes.1 Q) hes.2).bind ?_
  rintro ⟨out, h1⟩ ⟨hH1, hout⟩
  rcases out with _ | ⟨st', ct⟩
  · exact OffZeroBound.pure ⟨hes.1, hH1⟩
  · exact OffZeroBound.pure ⟨vpInv_update (hst1 ▸ hes.1) Q (hout _ _ rfl), hH1⟩

theorem HooksInRange.vRecv_inj_tail_ok (H : HooksInRange P InvH InvSS InvRS hk)
    (Δ : ℕ) (cfg : Config M) (rem : ℕ) (Q : Party)
    (badCond : ℕ → Prop) [DecidablePred badCond] (c : Header T × E)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (hes : ESInv InvH InvSS InvRS (rem + 1) es) :
    OffZeroBound P (fun z => ESInv InvH InvSS InvRS rem z.2)
      ((do
        match ← liftH (vRecv hk es.g Q (es.g.st Q) c none) with
        | none => abortE; return none
        | some none => return some .rejected
        | some (some (st', t', i', m')) =>
          if badCond t' then return some .rejected
          let pos : Pos := ⟨Q.other, t', i'⟩
          if es.g.trivial Δ pos then
            match ← commitE hk es.g Q (es.g.st Q) st' pos with
            | none => return none
            | some s₁ => modify fun es => { es with g := s₁ }; return some (.accepted t' i' (some m'))
          else
            if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
            return some .rejected :
        EM tspec Γv T Sv SSv RSv M E HS (Option (RecvResult M))).run es) := by
  simp only [liftH_run_eq, abortE, StateT.run_bind, bind_assoc, pure_bind]
  refine (H.vRecv_ok rem es.g Q (es.g.st Q) c none es.h (hes.1 Q) hes.2).bind ?_
  rintro ⟨out, h1⟩ ⟨hH1, hout⟩
  rcases out with _ | (_ | ⟨st', t', i', m'⟩)
  · exact OffZeroBound.pure ⟨hes.1, hH1⟩
  · simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨hes.1, hH1⟩
  · dsimp only; split_ifs
    · simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨hes.1, hH1⟩
    · simp only [StateT.run_bind]
      refine (H.commitE_ok rem es.g Q (es.g.st Q) st' ⟨Q.other, t', i'⟩ { es with h := h1 }
        hes.1 (hout _ _ _ _ rfl) ⟨hes.1, hH1⟩).bind ?_
      rintro ⟨cOut, es2⟩ ⟨hes2, hcOut⟩
      rcases cOut with _ | s₁
      · simp only [StateT.run_pure]; exact OffZeroBound.pure hes2
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
        exact OffZeroBound.pure ⟨hcOut s₁ rfl, hes2.2⟩
    · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
      exact OffZeroBound.pure ⟨hes.1, hH1⟩
    · simp only [StateT.run_pure]; exact OffZeroBound.pure ⟨hes.1, hH1⟩

theorem HooksInRange.implDF_step_ok (H : HooksInRange P InvH InvSS InvRS hk)
    (Δ qep maxSkip : ℕ) (cfg : Config M)
    (txImpl : QueryImpl (Party × M × Option CCoins →ₒ Option (Header T × E)) (EM tspec Γv T Sv SSv RSv M E HS))
    (chImpl : QueryImpl (Party × M × M × Option CCoins →ₒ Option (Header T × E)) (EM tspec Γv T Sv SSv RSv M E HS))
    (corrImpl : QueryImpl (Party →ₒ Option (PartyState Γ T Sig SS RS)) (EM tspec Γv T Sv SSv RSv M E HS))
    (hTx : ∀ rem x es, ESInv InvH InvSS InvRS (rem + 1) es →
      OffZeroBound P (fun z => ESInv InvH InvSS InvRS rem z.2) ((txImpl x).run es))
    (hCh : ∀ rem x es, ESInv InvH InvSS InvRS (rem + 1) es →
      OffZeroBound P (fun z => ESInv InvH InvSS InvRS rem z.2) ((chImpl x).run es))
    (hCorr : ∀ rem Q es, ESInv InvH InvSS InvRS (rem + 1) es →
      OffZeroBound P (fun z => ESInv InvH InvSS InvRS rem z.2) ((corrImpl Q).run es))
    (rem : ℕ) (qr : (specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (hes : ESInv InvH InvSS InvRS (rem + 1) es) :
    let impl : QueryImpl (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
        (EM tspec Γv T Sv SSv RSv M E HS) :=
      HAdd.hAdd (coinsE : QueryImpl unifSpec (EM tspec Γv T Sv SSv RSv M E HS)) (HAdd.hAdd
        (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd txImpl chImpl) (deliverE hk maxSkip cfg))
          (injectE hk Δ qep cfg)) corrImpl)
        (deliverForgeE hk Δ qep cfg))
    OffZeroBound P (fun z => ESInv InvH InvSS InvRS rem z.2) ((impl (.inr qr)).run es) := by
  have hmono : ESInv InvH InvSS InvRS rem es := ⟨hes.1, H.mono (Nat.le_succ rem) hes.2⟩
  rcases qr with ((((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, c⟩) | ⟨Q, c⟩) | Q) | ⟨Q, c, c'⟩
  · exact hTx rem (Q, m, r) es hes
  · exact hCh rem (Q, m₀, m₁, r) es hes
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, deliverE, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
    · rcases es.g.inTransit Q.other c with _ | r
      · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
      · simp only [liftH_run_eq, abortE, StateT.run_bind, bind_assoc, pure_bind]
        refine (H.vRecv_ok rem es.g Q (es.g.st Q) c (some r) es.h (hes.1 Q) hes.2).bind ?_
        rintro ⟨out, h1⟩ ⟨hH1, hout⟩
        rcases out with _ | (_ | ⟨st', t', i', m'⟩)
        · exact OffZeroBound.pure ⟨hes.1, hH1⟩
        · dsimp only; split_ifs <;>
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] <;>
            exact OffZeroBound.pure ⟨hes.1, hH1⟩
        · simp only [StateT.run_bind]
          refine (H.commitE_ok rem es.g Q (es.g.st Q) st' r.pos { es with h := h1 }
            hes.1 (hout _ _ _ _ rfl) ⟨hes.1, hH1⟩).bind ?_
          rintro ⟨cOut, es2⟩ ⟨hes2, hcOut⟩
          rcases cOut with _ | s₁
          · simp only [StateT.run_pure]; exact OffZeroBound.pure hes2
          · by_cases hbad : ((cfg.deliverWin && es.g.mustBeCorrect maxSkip Q r) &&
                !decide ((t', i', m') = (r.pos.epoch, r.pos.idx, r.msg))) = true <;>
              (simp only [hbad, Bool.false_eq_true, ↓reduceIte,
                StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind]
               exact OffZeroBound.pure ⟨hcOut s₁ rfl, hes2.2⟩)
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, injectE, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
    · exact H.vRecv_inj_tail_ok Δ cfg rem Q (fun t' => qep + 1 < t') c es hes
  · exact hCorr rem Q es hes
  · simp only [QueryImpl.add_apply_inr, deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
    · rcases es.g.inTransit Q.other c with _ | r
      · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
      · dsimp only; split_ifs
        · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
        · exact H.vRecv_inj_tail_ok Δ cfg rem Q
            (fun t' => (decide (qep + 1 < t') || t' != r.pos.epoch) = true) c' es hes

theorem HooksInRange.implEDFPaperBucketRaw_ok (H : HooksInRange P InvH InvSS InvRS hk)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (rem : ℕ)
    (qr : (specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS)
    (hes : ESInv InvH InvSS InvRS (rem + 1) es) :
    OffZeroBound P (fun z => ESInv InvH InvSS InvRS rem z.2)
      ((implEDFPaperBucketRaw hk Δ qep maxSkip cfg (.inr qr)).run es) :=
  H.implDF_step_ok Δ qep maxSkip cfg (transmitEBucket hk Δ qep) challEBucket (corrEPaperBucket hk)
    (fun r ⟨Q, m, rc⟩ es0 hst => by
      have hmono : ESInv InvH InvSS InvRS r es0 := ⟨hst.1, H.mono (Nat.le_succ r) hst.2⟩
      simp only [transmitEBucket, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
      · rcases hep : es0.g.epMgmt Δ qep Q rc.isSome with _ | s₁
        · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
        · have hst1 : s₁.st = es0.g.st := by
            unfold GameState.epMgmt at hep; split at hep <;> split at hep <;> cases hep <;>
              first | rfl | (split <;> rfl)
          exact H.vSend_step_ok Δ r s₁ Q m none rc false es0 hst1 hst)
    (fun r _ es0 hst => by
      simp only [challEBucket, StateT.run_pure]
      exact OffZeroBound.pure ⟨hst.1, H.mono (Nat.le_succ r) hst.2⟩)
    (fun r Q es0 hst => by
      have hmono : ESInv InvH InvSS InvRS r es0 := ⟨hst.1, H.mono (Nat.le_succ r) hst.2⟩
      simp only [corrEPaperBucket, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure]; exact OffZeroBound.pure hmono
      · simp only [liftH_run_eq, abortE, StateT.run_bind, bind_assoc, pure_bind]
        refine (H.reveal r es0.g Q (es0.g.st Q) es0.h (hst.1 Q).1 (hst.1 Q).2 hst.2).bind ?_
        rintro ⟨out, h1⟩ hH1
        rcases out with _ | _ <;>
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind] <;>
          exact OffZeroBound.pure ⟨hst.1, hH1⟩)
    rem qr es hes

theorem HooksInRange.implEDFPaperBucketMode_ok (H : HooksInRange P InvH InvSS InvRS hk)
    (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool)
    (isHonest : HS → Header T → Bool) {α : Type} (rem : ℕ)
    (oa : OracleComp (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
    (hq : oa.IsQueryBoundP (fun x => x.isRight = true) rem)
    (es : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS) (winEp : Option ℕ)
    (hes : ESInv InvH InvSS InvRS rem es) :
    OffZeroBound P (fun _ => True)
      ((simulateQ (implEDFPaperBucketMode hk Δ qep maxSkip cfg gMain isHonest) oa).run (es, winEp)) := by
  refine off_simulateQ_run_fuel P
    (fun r st => ESInv InvH InvSS InvRS r st.1)
    (implEDFPaperBucketMode hk Δ qep maxSkip cfg gMain isHonest) ?_ ?_ rem oa hq (es, winEp) hes
  · intro u ⟨es0, we0⟩ r hst
    cases gMain <;> (
      simp only [implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF,
        Bool.false_eq_true, ↓reduceIte, implEDFPaperBucketRaw, QueryImpl.add_apply_inl,
        coinsE, StateT.run_mk, StateT.run_lift, bind_assoc, pure_bind]
      exact (OffZeroBound.query_false (H.hInl u)).bind fun _ _ => OffZeroBound.pure hst)
  · intro qr ⟨es0, we0⟩ r hst
    cases gMain <;> (
      simp only [implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF,
        Bool.false_eq_true, ↓reduceIte, StateT.run_mk]
      exact (H.implEDFPaperBucketRaw_ok Δ qep maxSkip cfg r qr es0 hst).bind
        fun _ hz => OffZeroBound.pure hz)

end HooksInRangeDec

end HooksInRangeLemmas

end OffZero

/-! ### 2. Generic `EqDistRel`, `lazyKeyImpl`, and `HooksEqDist` -/

section EqDistSlot

@[expose] def EqDistRel {α β : Type} (R : α → β → Prop)
    (c₁ : ProbComp α) (c₂ : ProbComp β) : Prop :=
  ∀ (f₁ : α → ProbComp Bool) (f₂ : β → ProbComp Bool),
    (∀ a b, R a b → 𝒟[f₁ a] = 𝒟[f₂ b]) →
    𝒟[c₁ >>= f₁] = 𝒟[c₂ >>= f₂]

theorem EqDistRel.pure {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    EqDistRel R (Pure.pure a) (Pure.pure b) := fun _ _ hf => by
  simp only [pure_bind]; exact hf a b h

theorem EqDistRel.bind {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {c₁ : ProbComp α} {c₂ : ProbComp β} {g₁ : α → ProbComp γ} {g₂ : β → ProbComp δ}
    (hc : EqDistRel R c₁ c₂) (hg : ∀ a b, R a b → EqDistRel S (g₁ a) (g₂ b)) :
    EqDistRel S (c₁ >>= g₁) (c₂ >>= g₂) := fun f₁ f₂ hf => by
  simp only [bind_assoc]; exact hc _ _ fun a b hab => hg a b hab f₁ f₂ hf

theorem EqDistRel.mono {α β : Type} {R₁ R₂ : α → β → Prop} {c₁ : ProbComp α} {c₂ : ProbComp β}
    (h : EqDistRel R₁ c₁ c₂) (himp : ∀ a b, R₁ a b → R₂ a b) : EqDistRel R₂ c₁ c₂ :=
  fun f₁ f₂ hf => h f₁ f₂ fun a b hab => hf a b (himp a b hab)

theorem EqDistRel.evalDist_eq {α β : Type} {R : α → β → Prop} {c₁ : ProbComp α} {c₂ : ProbComp β}
    (h : EqDistRel R c₁ c₂) (out₁ : α → Bool) (out₂ : β → Bool)
    (hout : ∀ a b, R a b → out₁ a = out₂ b) :
    𝒟[out₁ <$> c₁] = 𝒟[out₂ <$> c₂] := by
  simp only [map_eq_bind_pure_comp, Function.comp_def]
  exact h (fun a => Pure.pure (out₁ a)) (fun b => Pure.pure (out₂ b)) fun a b hab => by
    rw [hout a b hab]

abbrev lazyKeyImpl (K : Type) [SampleableType K] :
    QueryImpl (unifSpec + multiSessSpec (keySlotSpec K)) (StateT (ℕ → Option K) ProbComp) :=
  sessLift (lazyInit ($ᵗ K : ProbComp K) (keySlotImpl K))

theorem sim_sampleT_lImpl {α : Type} [SampleableType α] :
    simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      (sampleT (tspec := _root_.CryptoGames.SM.Construction.AuthL11.nilSpec) α) =
    ($ᵗ α : ProbComp α) := by
  suffices h : ∀ oa : ProbComp α,
      simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
        (liftM oa : OracleComp (unifSpec + _root_.CryptoGames.SM.Construction.AuthL11.nilSpec) α) =
      oa from h ($ᵗ α : ProbComp α)
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    change simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
      ((liftM (OracleSpec.query
          (spec := unifSpec + _root_.CryptoGames.SM.Construction.AuthL11.nilSpec) (.inl t)) :
        OracleComp _ _) >>=
      fun u => (liftM (k u) : OracleComp _ α)) = _
    rw [simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq,
      _root_.CryptoGames.SM.Construction.AuthL11.lImpl, QueryImpl.add_apply_inl,
      QueryImpl.ofLift_apply]
    exact bind_congr fun u => ih u

theorem sim_sampleT_state_of_inl {ι : Type} {tspec : OracleSpec.{0, 0} ι} {σ α : Type}
    [SampleableType α]
    (impl : QueryImpl (unifSpec + tspec) (StateT σ ProbComp))
    (hInl : ∀ (n : ℕ) (s : σ),
      (impl (.inl n)).run s =
        ((liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= fun u => pure (u, s)))
    (s : σ) :
    (simulateQ impl (sampleT (tspec := tspec) α)).run s =
      (($ᵗ α : ProbComp α) >>= fun a => pure (a, s)) := by
  suffices h : ∀ oa : ProbComp α,
      (simulateQ impl (liftM oa : OracleComp (unifSpec + tspec) α)).run s =
        (oa >>= fun a => pure (a, s)) from h ($ᵗ α : ProbComp α)
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a =>
    change (simulateQ impl (Pure.pure a)).run s = Pure.pure a >>= fun a => pure (a, s)
    simp [simulateQ_pure]
  | query_bind t k ih =>
    change (simulateQ impl
      ((liftM (OracleSpec.query (spec := unifSpec + tspec) (.inl t)) :
        OracleComp (unifSpec + tspec) _) >>=
      fun u => (liftM (k u) : OracleComp (unifSpec + tspec) α))).run s = _
    rw [simulateQ_query_bind, StateT.run_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, liftM, monadLift]
    rw [hInl t s]
    simp only [bind_assoc, pure_bind]
    exact bind_congr fun u => ih u

theorem sim_sampleT_lazyKey {K α : Type} [SampleableType K] [SampleableType α]
    (tbl : ℕ → Option K) :
    (simulateQ (lazyKeyImpl K) (sampleT (tspec := multiSessSpec (keySlotSpec K)) α)).run tbl =
      (($ᵗ α : ProbComp α) >>= fun a => pure (a, tbl)) :=
  sim_sampleT_state_of_inl (lazyKeyImpl K) (fun n s => by
    simp [lazyKeyImpl, sessLift_inl,
      StateT.run_monadLift, monadLift_self]) tbl

theorem eqDist_sampleT_lazyKey {K HS₁ HS₂ α : Type} [SampleableType K] [SampleableType α]
    {R : HS₁ → HS₂ → (ℕ → Option K) → Prop} {h₁ : HS₁} {h₂ : HS₂} {tbl : ℕ → Option K}
    (hR : R h₁ h₂ tbl) :
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ R z₁.2 z₂.1.2 z₂.2)
      (simulateQ _root_.CryptoGames.SM.Construction.AuthL11.lImpl
        ((StateT.lift (sampleT (tspec := _root_.CryptoGames.SM.Construction.AuthL11.nilSpec) α)).run h₁))
      ((simulateQ (lazyKeyImpl K)
        ((StateT.lift (sampleT (tspec := multiSessSpec (keySlotSpec K)) α)).run h₂)).run tbl) := by
  simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    sim_sampleT_lImpl, sim_sampleT_lazyKey, bind_assoc, pure_bind]
  intro f₁ f₂ hf
  simp only [bind_assoc, pure_bind]
  exact evalDist_bind_congr ($ᵗ α : ProbComp α) _ _ fun a => hf (a, h₁) ((a, h₂), tbl) ⟨rfl, hR⟩

theorem eqDist_keySlot_fresh {K HS₁ HS₂ : Type} [SampleableType K]
    {R : HS₁ → HS₂ → (ℕ → Option K) → Prop}
    {sIdx : ℕ} {tbl : ℕ → Option K} (hnone : tbl sIdx = none)
    {f₁ : K → HS₁} {f₂ : K → HS₂}
    (hR : ∀ k, R (f₁ k) (f₂ k) (Function.update tbl sIdx (some k))) :
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ R z₁.2 z₂.1.2 z₂.2)
      (($ᵗ K : ProbComp K) >>= fun k => pure (k, f₁ k))
      ((simulateQ (lazyKeyImpl K)
        ((liftM (OracleSpec.query (spec := unifSpec + multiSessSpec (keySlotSpec K))
          (.inr ⟨sIdx, ()⟩))) >>= fun k => pure (k, f₂ k))).run tbl) := by
  have hstep : (lazyKeyImpl K (.inr ⟨sIdx, ()⟩)).run tbl =
      (($ᵗ K : ProbComp K) >>= fun k => pure (k, Function.update tbl sIdx (some k))) := by
    simp only [lazyKeyImpl, sessLift_inr, sessLiftCore, lazyInit, keySlotImpl, StateT.run_mk, hnone]
    change (fun r : K × Option K => (r.1, Function.update tbl sIdx r.2)) <$>
      (($ᵗ K : ProbComp K) >>= fun k =>
        (Pure.pure (k, k) : ProbComp (K × K)) >>= fun r =>
          Pure.pure (r.1, some r.2)) = _
    simp only [pure_bind, map_bind, map_pure]
  have hrhs : (simulateQ (lazyKeyImpl K)
      ((liftM (OracleSpec.query (spec := unifSpec + multiSessSpec (keySlotSpec K))
        (.inr ⟨sIdx, ()⟩))) >>= fun k => pure (k, f₂ k))).run tbl =
      (($ᵗ K : ProbComp K) >>= fun k => pure ((k, f₂ k), Function.update tbl sIdx (some k))) := by
    rw [simulateQ_bind, simulateQ_query, StateT.run_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_map]
    rw [hstep]
    simp only [simulateQ_pure, StateT.run_pure]
    erw [bind_assoc]
    exact bind_congr fun _ => pure_bind _ _
  rw [hrhs]
  intro g₁ g₂ hg
  erw [bind_assoc, bind_assoc]
  simp only [pure_bind]
  exact evalDist_bind_congr ($ᵗ K : ProbComp K) _ _ fun k =>
    hg (k, f₁ k) ((k, f₂ k), Function.update tbl sIdx (some k)) ⟨rfl, hR k⟩

@[expose] def keySlotFixedImpl {K : Type} (ks : ℕ → K) :
    QueryImpl (unifSpec + multiSessSpec (keySlotSpec K)) ProbComp :=
  QueryImpl.ofLift unifSpec ProbComp +
    (fun q : (multiSessSpec (keySlotSpec K)).Domain => pure (ks q.1) :
      QueryImpl (multiSessSpec (keySlotSpec K)) ProbComp)

theorem simulateQ_sessLift_keySlotImpl_run {K α : Type} (ks : ℕ → K)
    (m : OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) α) :
    (simulateQ (sessLift (keySlotImpl K)) m).run ks =
      (fun a => (a, ks)) <$> simulateQ (keySlotFixedImpl ks) m := by
  induction m using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t r ih =>
    rw [simulateQ_query_bind, simulateQ_query_bind]
    dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    rw [StateT.run_bind, map_bind]
    rcases t with n | ⟨sIdx, u⟩
    · simp only [sessLift_inl, keySlotFixedImpl, QueryImpl.add_apply_inl,
        QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply, StateT.run_monadLift,
        monadLift_self, bind_assoc, pure_bind]
      exact bind_congr fun x => ih x
    · cases u
      have hstep : (sessLift (keySlotImpl K) (.inr ⟨sIdx, ()⟩)).run ks =
          Pure.pure (ks sIdx, ks) := by
        simp only [sessLift_inr, sessLiftCore, keySlotImpl]
        change (fun r : K × K => (r.1, Function.update ks sIdx r.2)) <$>
          (Pure.pure (ks sIdx, ks sIdx) : ProbComp (K × K)) = _
        simp
      simp only [monadLift_self, hstep, keySlotFixedImpl, QueryImpl.add_apply_inr]
      exact ih (ks sIdx)

theorem simulateQ_sessLift_keySlotImpl_fst {K α : Type} (ks : ℕ → K)
    (m : OracleComp (unifSpec + multiSessSpec (keySlotSpec K)) α) :
    Prod.fst <$> (simulateQ (sessLift (keySlotImpl K)) m).run ks =
      simulateQ (keySlotFixedImpl ks) m := by
  rw [simulateQ_sessLift_keySlotImpl_run, Functor.map_map]; simp

section HooksEqDistLemmas

variable {K HS₁ HS₂ Γ T Sig SS RS M E CCoins Γv Sv SSv RSv : Type} [SampleableType K]

structure HooksEqDist
    (R : ℕ → HS₁ → HS₂ → (ℕ → Option K) → Prop)
    (hk₁ : Hooks nilSpec HS₁ Γ T Sig SS RS M E CCoins Γv Sv SSv RSv)
    (hk₂ : Hooks (multiSessSpec (keySlotSpec K)) HS₂ Γ T Sig SS RS M E CCoins Γv Sv SSv RSv) : Prop where
  mono : ∀ {rem₁ rem₂ h₁ h₂ tbl}, rem₁ ≤ rem₂ → R rem₂ h₁ h₂ tbl → R rem₁ h₁ h₂ tbl
  startSend : ∀ rem ctx Q t0 γ0 σ0 r0 h₁ h₂ tbl, 1 ≤ t0 → R (rem + 1) h₁ h₂ tbl →
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ R rem z₁.2 z₂.1.2 z₂.2)
      (simulateQ lImpl ((hk₁.startSend ctx Q t0 γ0 σ0 r0).run h₁))
      ((simulateQ (lazyKeyImpl K) ((hk₂.startSend ctx Q t0 γ0 σ0 r0).run h₂)).run tbl)
  startRecv : ∀ rem ctx Q t0 γ0 σ0 tn0 h₁ h₂ tbl, 1 ≤ t0 → R (rem + 1) h₁ h₂ tbl →
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ R rem z₁.2 z₂.1.2 z₂.2)
      (simulateQ lImpl ((hk₁.startRecv ctx Q t0 γ0 σ0 tn0).run h₁))
      ((simulateQ (lazyKeyImpl K) ((hk₂.startRecv ctx Q t0 γ0 σ0 tn0).run h₂)).run tbl)
  fsSend : ∀ rem ctx Q t0 ssv hdr m pair h₁ h₂ tbl, R rem h₁ h₂ tbl →
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ R rem z₁.2 z₂.1.2 z₂.2)
      (simulateQ lImpl ((hk₁.fsSend ctx Q t0 ssv hdr m pair).run h₁))
      ((simulateQ (lazyKeyImpl K) ((hk₂.fsSend ctx Q t0 ssv hdr m pair).run h₂)).run tbl)
  fsRecv : ∀ rem ctx Q t0 rsv hdr e rec h₁ h₂ tbl, R rem h₁ h₂ tbl →
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ R rem z₁.2 z₂.1.2 z₂.2)
      (simulateQ lImpl ((hk₁.fsRecv ctx Q t0 rsv hdr e rec).run h₁))
      ((simulateQ (lazyKeyImpl K) ((hk₂.fsRecv ctx Q t0 rsv hdr e rec).run h₂)).run tbl)
  commit_pure : ∀ ctx Q old new,
    ∃ res, hk₁.commit ctx Q old new = pure res ∧ hk₂.commit ctx Q old new = pure res
  reveal : ∀ rem ctx Q vp h₁ h₂ tbl, R (rem + 1) h₁ h₂ tbl →
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ R rem z₁.2 z₂.1.2 z₂.2)
      (simulateQ lImpl ((hk₁.reveal ctx Q vp).run h₁))
      ((simulateQ (lazyKeyImpl K) ((hk₂.reveal ctx Q vp).run h₂)).run tbl)

theorem HooksEqDist.vSend_eqDist [Inhabited E] {R : ℕ → HS₁ → HS₂ → (ℕ → Option K) → Prop}
    {hk₁ : Hooks nilSpec HS₁ Γ T Sig SS RS M E CCoins Γv Sv SSv RSv}
    {hk₂ : Hooks (multiSessSpec (keySlotSpec K)) HS₂ Γ T Sig SS RS M E CCoins Γv Sv SSv RSv}
    (H : HooksEqDist R hk₁ hk₂) (rem : ℕ) (ctx : Ctx Γv T Sv SSv RSv M E)
    (Q : Party) (vp : VP Γv T Sv SSv RSv) (m : M) (pair : Option (M × M)) (r : Option CCoins)
    (h₁ : HS₁) (h₂ : HS₂) (tbl : ℕ → Option K) (hR : R (rem + 1) h₁ h₂ tbl) :
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ R rem z₁.2 z₂.1.2 z₂.2)
      (simulateQ lImpl ((vSend hk₁ ctx Q vp m pair r).run h₁))
      ((simulateQ (lazyKeyImpl K) ((vSend hk₂ ctx Q vp m pair r).run h₂)).run tbl) := by
  unfold vSend
  by_cases hs : vp.id.sendsIn (vp.tcur + 1)
  · simp only [hs, ↓reduceIte, StateT.run_bind, simulateQ_bind]
    refine (H.startSend rem ctx Q (vp.tcur + 1) vp.γ vp.root r h₁ h₂ tbl (by omega) hR).bind ?_
    rintro ⟨o₁, s₁⟩ ⟨⟨o₂, s₂⟩, tbl'⟩ ⟨hEq, hR'⟩; subst hEq
    rcases o₁ with _ | ⟨γ', T', σ', ssv⟩
    · exact EqDistRel.pure ⟨rfl, hR'⟩
    · simp only [pure_bind, StateT.run_bind, simulateQ_bind]
      refine (H.fsSend rem ctx Q (vp.tcur + 1) ssv (vp.tcur + 1, some T') m pair s₁ s₂ tbl' hR').bind ?_
      rintro ⟨f₁, s₁'⟩ ⟨⟨f₂, s₂'⟩, tbl''⟩ ⟨hEq, hR''⟩; subst hEq
      rcases f₁ with _ | ⟨ssv', e⟩ <;> simp only [StateT.run_pure, simulateQ_pure] <;>
        exact EqDistRel.pure ⟨rfl, hR''⟩
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, pure_bind]
    have hR0 := H.mono (Nat.le_succ rem) hR
    cases vp.vS with
    | none => simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, hR0⟩
    | some ssv =>
      simp only [StateT.run_bind, simulateQ_bind]
      refine (H.fsSend rem ctx Q vp.tcur ssv (vp.tcur, vp.curCkaMsg) m pair h₁ h₂ tbl hR0).bind ?_
      rintro ⟨f₁, s₁'⟩ ⟨⟨f₂, s₂'⟩, tbl'⟩ ⟨hEq, hR'⟩; subst hEq
      rcases f₁ with _ | ⟨ssv', e⟩ <;> simp only [StateT.run_pure, simulateQ_pure] <;>
        exact EqDistRel.pure ⟨rfl, hR'⟩

theorem HooksEqDist.vRecv_eqDist [Inhabited E] {R : ℕ → HS₁ → HS₂ → (ℕ → Option K) → Prop}
    {hk₁ : Hooks nilSpec HS₁ Γ T Sig SS RS M E CCoins Γv Sv SSv RSv}
    {hk₂ : Hooks (multiSessSpec (keySlotSpec K)) HS₂ Γ T Sig SS RS M E CCoins Γv Sv SSv RSv}
    (H : HooksEqDist R hk₁ hk₂) (rem : ℕ) (ctx : Ctx Γv T Sv SSv RSv M E)
    (Q : Party) (vp : VP Γv T Sv SSv RSv) (c : Header T × E)
    (rec : Option (Record M (Header T × E)))
    (h₁ : HS₁) (h₂ : HS₂) (tbl : ℕ → Option K) (hR : R (rem + 1) h₁ h₂ tbl) :
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ R rem z₁.2 z₂.1.2 z₂.2)
      (simulateQ lImpl ((vRecv hk₁ ctx Q vp c rec).run h₁))
      ((simulateQ (lazyKeyImpl K) ((vRecv hk₂ ctx Q vp c rec).run h₂)).run tbl) := by
  rcases c with ⟨⟨t_hdr, optTn⟩, e⟩; unfold vRecv
  have hR0 := H.mono (Nat.le_succ rem) hR
  by_cases hg : (vp.id.sendsIn t_hdr || decide (vp.tcur + 1 < t_hdr)) = true
  · simp only [hg, ↓reduceIte, StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, hR0⟩
  · simp only [hg, Bool.false_eq_true, ↓reduceIte]
    by_cases ht : t_hdr = vp.tcur + 1
    · subst ht; simp only [↓reduceIte]
      rcases optTn with _ | Tn
      · exact EqDistRel.pure ⟨rfl, hR0⟩
      · simp only [StateT.run_bind, simulateQ_bind]
        refine (H.startRecv rem ctx Q (vp.tcur + 1) vp.γ vp.root Tn h₁ h₂ tbl (by omega) hR).bind ?_
        rintro ⟨o₁, s₁⟩ ⟨⟨o₂, s₂⟩, tbl'⟩ ⟨hEq, hR'⟩; subst hEq
        rcases o₁ with _ | (_ | ⟨γ', σ', rsv⟩)
        · exact EqDistRel.pure ⟨rfl, hR'⟩
        · exact EqDistRel.pure ⟨rfl, hR'⟩
        · simp only [Function.update_self, pure_bind, StateT.run_bind, simulateQ_bind]
          refine (H.fsRecv rem ctx Q (vp.tcur + 1) rsv (vp.tcur + 1, some Tn) e rec s₁ s₂ tbl' hR').bind ?_
          rintro ⟨f₁, s₁'⟩ ⟨⟨f₂, s₂'⟩, tbl''⟩ ⟨hEq, hR''⟩; subst hEq
          rcases f₁ with _ | (_ | ⟨v', i', m'⟩) <;> simp only [StateT.run_pure, simulateQ_pure] <;>
            exact EqDistRel.pure ⟨rfl, hR''⟩
    · simp only [ht, ↓reduceIte, pure_bind]
      cases vp.vR t_hdr with
      | none => simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, hR0⟩
      | some rsv =>
        simp only [StateT.run_bind, simulateQ_bind]
        refine (H.fsRecv rem ctx Q t_hdr rsv (t_hdr, optTn) e rec h₁ h₂ tbl hR0).bind ?_
        rintro ⟨f₁, s₁'⟩ ⟨⟨f₂, s₂'⟩, tbl'⟩ ⟨hEq, hR'⟩; subst hEq
        rcases f₁ with _ | (_ | ⟨v', i', m'⟩) <;> simp only [StateT.run_pure, simulateQ_pure] <;>
          exact EqDistRel.pure ⟨rfl, hR'⟩

section HooksEqDistDec

variable [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
  {R : ℕ → HS₁ → HS₂ → (ℕ → Option K) → Prop}
  {hk₁ : Hooks nilSpec HS₁ Γ T Sig SS RS M E CCoins Γv Sv SSv RSv}
  {hk₂ : Hooks (multiSessSpec (keySlotSpec K)) HS₂ Γ T Sig SS RS M E CCoins Γv Sv SSv RSv}

theorem HooksEqDist.commitE_eqDist (H : HooksEqDist R hk₁ hk₂) (rem : ℕ)
    (s : Ctx Γv T Sv SSv RSv M E) (Q : Party) (old new : VP Γv T Sv SSv RSv) (pos : Pos)
    (es₁ : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS₁)
    (es₂ : EState (VP Γv T Sv SSv RSv) M (Header T × E) HS₂) (tbl' : ℕ → Option K)
    (hg : es₁.g = es₂.g) (hab : es₁.abort = es₂.abort) (hRc : R rem es₁.h es₂.h tbl') :
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ z₁.2.g = z₂.1.2.g ∧ z₁.2.abort = z₂.1.2.abort ∧
        R rem z₁.2.h z₂.1.2.h z₂.2)
      (simulateQ lImpl ((commitE hk₁ s Q old new pos).run es₁))
      ((simulateQ (lazyKeyImpl K) ((commitE hk₂ s Q old new pos).run es₂)).run tbl') := by
  obtain ⟨res, hr1, hr2⟩ := H.commit_pure (s.accept Q new pos) Q old new
  unfold commitE abortE
  simp only [StateT.run_bind, liftH_run_eq, hr1, hr2, StateT.run_pure, pure_bind]
  rcases res with _ | new' <;> simp only [StateT.run_pure, simulateQ_pure] <;>
    exact EqDistRel.pure ⟨rfl, hg, by simp [hab], hRc⟩

theorem HooksEqDist.vRecv_inj_tail_eqDist (H : HooksEqDist R hk₁ hk₂)
    (Δ : ℕ) (cfg : Config M) (rem : ℕ) (Q : Party)
    (badCond : ℕ → Prop) [DecidablePred badCond] (c : Header T × E)
    (g : Ctx Γv T Sv SSv RSv M E) (ab : Bool) (h₁ : HS₁) (h₂ : HS₂) (tbl : ℕ → Option K)
    (hR : R (rem + 1) h₁ h₂ tbl) :
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ z₁.2.g = z₂.1.2.g ∧ z₁.2.abort = z₂.1.2.abort ∧
        R rem z₁.2.h z₂.1.2.h z₂.2)
      (simulateQ lImpl ((do
        match ← liftH (vRecv hk₁ g Q (g.st Q) c none) with
        | none => abortE; return none
        | some none => return some RecvResult.rejected
        | some (some (st', t', i', m')) =>
          if badCond t' then return some RecvResult.rejected
          let pos : Pos := ⟨Q.other, t', i'⟩
          if g.trivial Δ pos then
            match ← commitE hk₁ g Q (g.st Q) st' pos with
            | none => return none
            | some s₁ => modify fun es => { es with g := s₁ }; return some (RecvResult.accepted t' i' (some m'))
          else
            if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
            return some RecvResult.rejected : EM _ _ _ _ _ _ _ _ _ (Option (RecvResult M))).run
        { g := g, h := h₁, abort := ab }))
      ((simulateQ (lazyKeyImpl K) ((do
        match ← liftH (vRecv hk₂ g Q (g.st Q) c none) with
        | none => abortE; return none
        | some none => return some RecvResult.rejected
        | some (some (st', t', i', m')) =>
          if badCond t' then return some RecvResult.rejected
          let pos : Pos := ⟨Q.other, t', i'⟩
          if g.trivial Δ pos then
            match ← commitE hk₂ g Q (g.st Q) st' pos with
            | none => return none
            | some s₁ => modify fun es => { es with g := s₁ }; return some (RecvResult.accepted t' i' (some m'))
          else
            if cfg.injectFull t' then modify fun es => { es with g := { es.g with win := true } }
            return some RecvResult.rejected : EM _ _ _ _ _ _ _ _ _ (Option (RecvResult M))).run
        { g := g, h := h₂, abort := ab })).run tbl) := by
  simp only [liftH_run_eq, abortE, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind]
  refine (H.vRecv_eqDist rem g Q (g.st Q) c none h₁ h₂ tbl hR).bind ?_
  rintro ⟨o₁, s₁'⟩ ⟨⟨o₂, s₂'⟩, tbl'⟩ ⟨hEq, hR'⟩; subst hEq
  rcases o₁ with _ | (_ | ⟨st', t', i', m'⟩)
  · exact EqDistRel.pure ⟨rfl, rfl, rfl, hR'⟩
  · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR'⟩
  · dsimp only; split_ifs
    · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR'⟩
    · simp only [StateT.run_bind, simulateQ_bind]
      refine (H.commitE_eqDist rem g Q (g.st Q) st' ⟨Q.other, t', i'⟩ _ _ tbl' rfl rfl hR').bind ?_
      rintro ⟨co₁, es₁'⟩ ⟨⟨co₂, es₂'⟩, tbl''⟩ ⟨hEq, hg', hab', hR''⟩; subst hEq
      rcases co₁ with _ | s₁
      · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, hg', hab', hR''⟩
      · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
        exact EqDistRel.pure ⟨rfl, rfl, hab', hR''⟩
    · simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
      exact EqDistRel.pure ⟨rfl, rfl, rfl, hR'⟩
    · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR'⟩

theorem HooksEqDist.implDF_step_eqDist (H : HooksEqDist R hk₁ hk₂) (Δ qep maxSkip : ℕ) (cfg : Config M)
    (tx₁ : QueryImpl (Party × M × Option CCoins →ₒ Option (Header T × E)) (EM nilSpec Γv T Sv SSv RSv M E HS₁))
    (tx₂ : QueryImpl (Party × M × Option CCoins →ₒ Option (Header T × E)) (EM (multiSessSpec (keySlotSpec K)) Γv T Sv SSv RSv M E HS₂))
    (ch₁ : QueryImpl (Party × M × M × Option CCoins →ₒ Option (Header T × E)) (EM nilSpec Γv T Sv SSv RSv M E HS₁))
    (ch₂ : QueryImpl (Party × M × M × Option CCoins →ₒ Option (Header T × E)) (EM (multiSessSpec (keySlotSpec K)) Γv T Sv SSv RSv M E HS₂))
    (corr₁ : QueryImpl (Party →ₒ Option (PartyState Γ T Sig SS RS)) (EM nilSpec Γv T Sv SSv RSv M E HS₁))
    (corr₂ : QueryImpl (Party →ₒ Option (PartyState Γ T Sig SS RS)) (EM (multiSessSpec (keySlotSpec K)) Γv T Sv SSv RSv M E HS₂))
    (rem : ℕ) (g : Ctx Γv T Sv SSv RSv M E) (ab : Bool) (h₁ : HS₁) (h₂ : HS₂) (tbl : ℕ → Option K)
    (hR : R (rem + 1) h₁ h₂ tbl)
    (hTx : ∀ x, EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ z₁.2.g = z₂.1.2.g ∧ z₁.2.abort = z₂.1.2.abort ∧ R rem z₁.2.h z₂.1.2.h z₂.2)
      (simulateQ lImpl ((tx₁ x).run { g := g, h := h₁, abort := ab }))
      ((simulateQ (lazyKeyImpl K) ((tx₂ x).run { g := g, h := h₂, abort := ab })).run tbl))
    (hCh : ∀ x, EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ z₁.2.g = z₂.1.2.g ∧ z₁.2.abort = z₂.1.2.abort ∧ R rem z₁.2.h z₂.1.2.h z₂.2)
      (simulateQ lImpl ((ch₁ x).run { g := g, h := h₁, abort := ab }))
      ((simulateQ (lazyKeyImpl K) ((ch₂ x).run { g := g, h := h₂, abort := ab })).run tbl))
    (hCorr : ∀ Q, EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ z₁.2.g = z₂.1.2.g ∧ z₁.2.abort = z₂.1.2.abort ∧ R rem z₁.2.h z₂.1.2.h z₂.2)
      (simulateQ lImpl ((corr₁ Q).run { g := g, h := h₁, abort := ab }))
      ((simulateQ (lazyKeyImpl K) ((corr₂ Q).run { g := g, h := h₂, abort := ab })).run tbl))
    (qr : (specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain) :
    let impl₁ : QueryImpl (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
        (EM nilSpec Γv T Sv SSv RSv M E HS₁) :=
      HAdd.hAdd (coinsE : QueryImpl unifSpec (EM nilSpec Γv T Sv SSv RSv M E HS₁))
        (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd tx₁ ch₁)
          (deliverE hk₁ maxSkip cfg)) (injectE hk₁ Δ qep cfg)) corr₁) (deliverForgeE hk₁ Δ qep cfg))
    let impl₂ : QueryImpl (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E))
        (EM (multiSessSpec (keySlotSpec K)) Γv T Sv SSv RSv M E HS₂) :=
      HAdd.hAdd (coinsE : QueryImpl unifSpec (EM (multiSessSpec (keySlotSpec K)) Γv T Sv SSv RSv M E HS₂))
        (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd tx₂ ch₂)
          (deliverE hk₂ maxSkip cfg)) (injectE hk₂ Δ qep cfg)) corr₂) (deliverForgeE hk₂ Δ qep cfg))
    EqDistRel (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ z₁.2.g = z₂.1.2.g ∧ z₁.2.abort = z₂.1.2.abort ∧
        R rem z₁.2.h z₂.1.2.h z₂.2)
      (simulateQ lImpl ((impl₁ (.inr qr)).run { g := g, h := h₁, abort := ab }))
      ((simulateQ (lazyKeyImpl K) ((impl₂ (.inr qr)).run { g := g, h := h₂, abort := ab })).run tbl) := by
  have hR0 := H.mono (Nat.le_succ rem) hR
  rcases qr with ((((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, c⟩) | ⟨Q, c⟩) | Q) | ⟨Q, c, c'⟩
  · exact hTx (Q, m, r)
  · exact hCh (Q, m₀, m₁, r)
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, deliverE, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR0⟩
    · rcases g.inTransit Q.other c with _ | r
      · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR0⟩
      · simp only [liftH_run_eq, abortE, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind]
        refine (H.vRecv_eqDist rem g Q (g.st Q) c (some r) h₁ h₂ tbl hR).bind ?_
        rintro ⟨o₁, s₁'⟩ ⟨⟨o₂, s₂'⟩, tbl'⟩ ⟨hEq, hR'⟩; subst hEq
        rcases o₁ with _ | (_ | ⟨st', t', i', m'⟩)
        · exact EqDistRel.pure ⟨rfl, rfl, rfl, hR'⟩
        · dsimp only; split_ifs <;>
            simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure] <;>
            exact EqDistRel.pure ⟨rfl, rfl, rfl, hR'⟩
        · simp only [StateT.run_bind, simulateQ_bind]
          refine (H.commitE_eqDist rem g Q (g.st Q) st' r.pos _ _ tbl' rfl rfl hR').bind ?_
          rintro ⟨co₁, es₁'⟩ ⟨⟨co₂, es₂'⟩, tbl''⟩ ⟨hEq, hg', hab', hR''⟩; subst hEq
          rcases co₁ with _ | s₁
          · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, hg', hab', hR''⟩
          · by_cases hbad : ((cfg.deliverWin && g.mustBeCorrect maxSkip Q r) &&
                !decide ((t', i', m') = (r.pos.epoch, r.pos.idx, r.msg))) = true <;>
              (simp only [hbad, Bool.false_eq_true, ↓reduceIte,
                StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure]
               exact EqDistRel.pure ⟨rfl, rfl, hab', hR''⟩)
  · simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, injectE, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR0⟩
    · exact H.vRecv_inj_tail_eqDist Δ cfg rem Q (fun t' => qep + 1 < t') c g ab h₁ h₂ tbl hR
  · exact hCorr Q
  · simp only [QueryImpl.add_apply_inr, deliverForgeE, StateT.run_bind, StateT.run_get, pure_bind]
    split_ifs
    · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR0⟩
    · rcases g.inTransit Q.other c with _ | r
      · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR0⟩
      · dsimp only; split_ifs
        · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR0⟩
        · exact H.vRecv_inj_tail_eqDist Δ cfg rem Q
            (fun t' => (decide (qep + 1 < t') || t' != r.pos.epoch) = true) c' g ab h₁ h₂ tbl hR

end HooksEqDistDec

end HooksEqDistLemmas

theorem HooksEqDist.implEDFPaperBucketRaw_eqDist
    {K HS₁ HS₂ Γ T Sig SS RS M E CCoins : Type}
    [SampleableType K] [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    {R : ℕ → HS₁ → HS₂ → (ℕ → Option K) → Prop}
    {hk₁ : Hooks nilSpec HS₁ Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    {hk₂ : Hooks (multiSessSpec (keySlotSpec K)) HS₂ Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    (H : HooksEqDist R hk₁ hk₂) (Δ qep maxSkip : ℕ) (cfg : Config M) (rem : ℕ)
    (qr : (specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain)
    (g : Ctx Γ T Sig SS RS M E) (ab : Bool) (h₁ : HS₁) (h₂ : HS₂) (tbl : ℕ → Option K)
    (hR : R (rem + 1) h₁ h₂ tbl) :
    EqDistRel (fun z₁ z₂ =>
        z₁.1 = z₂.1.1 ∧ z₁.2.g = z₂.1.2.g ∧ z₁.2.abort = z₂.1.2.abort ∧
        R rem z₁.2.h z₂.1.2.h z₂.2)
      (simulateQ lImpl ((implEDFPaperBucketRaw hk₁ Δ qep maxSkip cfg (.inr qr)).run { g := g, h := h₁, abort := ab }))
      ((simulateQ (lazyKeyImpl K) ((implEDFPaperBucketRaw hk₂ Δ qep maxSkip cfg (.inr qr)).run { g := g, h := h₂, abort := ab })).run tbl) := by
  have hR0 := H.mono (Nat.le_succ rem) hR
  exact H.implDF_step_eqDist Δ qep maxSkip cfg
    (transmitEBucket hk₁ Δ qep) (transmitEBucket hk₂ Δ qep) challEBucket challEBucket
    (corrEPaperBucket hk₁) (corrEPaperBucket hk₂) rem g ab h₁ h₂ tbl hR
    (fun ⟨Q, m, r⟩ => by
      simp only [transmitEBucket, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR0⟩
      · rcases g.epMgmt Δ qep Q r.isSome with _ | s₁
        · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR0⟩
        · simp only [liftH_run_eq, abortE, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind]
          refine (H.vSend_eqDist rem s₁ Q (s₁.st Q) m none r h₁ h₂ tbl hR).bind ?_
          rintro ⟨o₁, s₁'⟩ ⟨⟨o₂, s₂'⟩, tbl'⟩ ⟨hEq, hR'⟩; subst hEq
          rcases o₁ with _ | ⟨st', ct⟩ <;> exact EqDistRel.pure ⟨rfl, rfl, rfl, hR'⟩)
    (fun _ => by simp only [challEBucket, StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR0⟩)
    (fun Q => by
      simp only [corrEPaperBucket, StateT.run_bind, StateT.run_get, pure_bind]
      split_ifs
      · simp only [StateT.run_pure, simulateQ_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, hR0⟩
      · simp only [liftH_run_eq, abortE, StateT.run_bind, bind_assoc, pure_bind, simulateQ_bind]
        refine (H.reveal rem g Q (g.st Q) h₁ h₂ tbl hR).bind ?_
        rintro ⟨o₁, s₁'⟩ ⟨⟨o₂, s₂'⟩, tbl'⟩ ⟨hEq, hR'⟩; subst hEq
        rcases o₁ with _ | _ <;>
          simp only [StateT.run_bind, StateT.run_modify, StateT.run_pure, pure_bind, simulateQ_pure] <;>
          exact EqDistRel.pure ⟨rfl, rfl, rfl, hR'⟩)
    qr

theorem HooksEqDist.implEDFPaperBucketMode_eqDist
    {K HS₁ HS₂ Γ T Sig SS RS M E CCoins : Type}
    [SampleableType K] [DecidableEq T] [DecidableEq M] [DecidableEq E] [Inhabited E]
    {R : ℕ → HS₁ → HS₂ → (ℕ → Option K) → Prop}
    {hk₁ : Hooks nilSpec HS₁ Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    {hk₂ : Hooks (multiSessSpec (keySlotSpec K)) HS₂ Γ T Sig SS RS M E CCoins Γ Sig SS RS}
    (H : HooksEqDist R hk₁ hk₂) (Δ qep maxSkip : ℕ) (cfg : Config M) (gMain : Bool)
    (isHonest₁ : HS₁ → Header T → Bool) (isHonest₂ : HS₂ → Header T → Bool)
    (hHon : ∀ rem h₁ h₂ tbl hdr, R rem h₁ h₂ tbl → isHonest₁ h₁ hdr = isHonest₂ h₂ hdr)
    {α : Type} :
    ∀ (rem : ℕ)
      (oa : OracleComp (unifSpec + specDF (PartyState Γ T Sig SS RS) M CCoins (Header T × E)) α)
      (_hq : oa.IsQueryBoundP (fun x => x.isRight = true) rem)
      (g : Ctx Γ T Sig SS RS M E) (ab : Bool) (we : Option ℕ)
      (h₁ : HS₁) (h₂ : HS₂) (tbl : ℕ → Option K),
      R rem h₁ h₂ tbl →
      EqDistRel (fun z₁ z₂ =>
          z₁.1 = z₂.1.1 ∧ z₁.2.1.g = z₂.1.2.1.g ∧ z₁.2.1.abort = z₂.1.2.1.abort ∧
          z₁.2.2 = z₂.1.2.2)
        (simulateQ lImpl
          ((simulateQ (implEDFPaperBucketMode hk₁ Δ qep maxSkip cfg gMain isHonest₁) oa).run
            ({ g := g, h := h₁, abort := ab }, we)))
        ((simulateQ (lazyKeyImpl K)
          ((simulateQ (implEDFPaperBucketMode hk₂ Δ qep maxSkip cfg gMain isHonest₂) oa).run
            ({ g := g, h := h₂, abort := ab }, we))).run tbl) := by
  intro rem oa
  induction oa using OracleComp.inductionOn generalizing rem with
  | pure a =>
    intro _ g ab we h₁ h₂ tbl _
    simp only [simulateQ_pure, StateT.run_pure]; exact EqDistRel.pure ⟨rfl, rfl, rfl, rfl⟩
  | query_bind t k ih =>
    intro hq g ab we h₁ h₂ tbl hR
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rcases t with n | qr
    · have hcont : ∀ u, (k u).IsQueryBoundP (fun x => x.isRight = true) rem := fun u => by simpa using hq.2 u
      have hUnif : EqDistRel
          (fun z₁ z₂ => z₁.1 = z₂.1.1 ∧ z₁.2.1.g = z₂.1.2.1.g ∧
            z₁.2.1.abort = z₂.1.2.1.abort ∧ z₁.2.1.h = h₁ ∧ z₂.1.2.1.h = h₂ ∧
            z₁.2.2 = z₂.1.2.2 ∧ z₂.2 = tbl)
          (simulateQ lImpl
            ((implEDFPaperBucketMode hk₁ Δ qep maxSkip cfg gMain isHonest₁ (.inl n)).run
              ({ g := g, h := h₁, abort := ab }, we)))
          ((simulateQ (lazyKeyImpl K)
            ((implEDFPaperBucketMode hk₂ Δ qep maxSkip cfg gMain isHonest₂ (.inl n)).run
              ({ g := g, h := h₂, abort := ab }, we))).run tbl) := by
        cases gMain <;> (
          simp only [implEDFPaperBucketMode, withWinEpDFMode, withWinEpDF, Bool.false_eq_true,
            ↓reduceIte, implEDFPaperBucketRaw, QueryImpl.add_apply_inl, coinsE, StateT.run_mk,
            StateT.run_lift, bind_assoc, pure_bind]
          erw [simulateQ_query_bind, simulateQ_query_bind, StateT.run_bind]
          dsimp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq]
          simp only [lImpl, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply, lazyKeyImpl,
            sessLift_inl, QueryImpl.liftTarget_apply, StateT.run_monadLift, monadLift_self,
            simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
          intro f₁ f₂ hf; simp only [bind_assoc, pure_bind]
          exact evalDist_bind_congr (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) _ _
            fun u => hf _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      refine hUnif.bind ?_
      rintro ⟨u, ⟨⟨g₁, h₁', ab₁⟩, we₁⟩⟩ ⟨⟨u', ⟨⟨g₂, h₂', ab₂⟩, we₂⟩⟩, tbl'⟩
        ⟨hu, hg, hab, hh₁, hh₂, hwe, htbl'⟩
      subst hu hg hab hh₁ hh₂ hwe htbl'
      exact ih u rem (hcont u) g₁ ab₁ we₁ h₁' h₂' tbl' hR
    · rcases rem with _ | rem'
      · simp at hq
      · have hcont : ∀ u, (k u).IsQueryBoundP (fun x => x.isRight = true) rem' := fun u => by simpa using hq.2 u
        have hStep := H.implEDFPaperBucketRaw_eqDist Δ qep maxSkip cfg rem' qr g ab h₁ h₂ tbl hR
        cases gMain
        · simp only [implEDFPaperBucketMode, withWinEpDFMode, Bool.false_eq_true, ↓reduceIte,
            StateT.run_mk, simulateQ_bind, StateT.run_bind, bind_assoc]
          refine hStep.bind ?_
          rintro ⟨u₁, ⟨g₁, h₁', ab₁⟩⟩ ⟨⟨u₂, ⟨g₂, h₂', ab₂⟩⟩, tbl'⟩ ⟨hu, hg, hab, hR'⟩
          dsimp only at hu hg hab hR'; subst hu hg hab
          simp only [StateT.run_pure, simulateQ_pure, pure_bind]
          rcases qr with ((((⟨_, _, _⟩ | ⟨_, _, _, _⟩) | ⟨_, _⟩) | ⟨Q, c⟩) | _) | ⟨_, _, _⟩ <;>
            (dsimp only; try rw [hHon (rem' + 1) h₁ h₂ tbl c.1 hR]) <;>
            exact ih u₁ rem' (hcont u₁) g₁ ab₁ _ h₁' h₂' tbl' hR'
        · simp only [implEDFPaperBucketMode, withWinEpDFMode, ↓reduceIte, withWinEpDF,
            StateT.run_mk, simulateQ_bind, StateT.run_bind, bind_assoc]
          refine hStep.bind ?_
          rintro ⟨u₁, ⟨g₁, h₁', ab₁⟩⟩ ⟨⟨u₂, ⟨g₂, h₂', ab₂⟩⟩, tbl'⟩ ⟨hu, hg, hab, hR'⟩
          dsimp only at hu hg hab hR'; subst hu hg hab
          simp only [StateT.run_pure, simulateQ_pure, pure_bind]
          exact ih u₁ rem' (hcont u₁) g₁ ab₁ _ h₁' h₂' tbl' hR'

end EqDistSlot

/-! ### 3. Shared Per-Key `LePhase`, `pubFsImplOpt`, `GSync`, and `GameState` Helpers -/

section PerKeyShared

@[expose] def LePhase (phase1 : Bool) (cLoc cM cL : ProbComp Bool) : Prop :=
  if phase1 then LeAdd cLoc cM cL else LeOne cLoc cM

theorem lePhase_of_leOne {phase1 : Bool} {cLoc cM cL : ProbComp Bool}
    (h : LeOne cLoc cM) : LePhase phase1 cLoc cM cL := by
  cases phase1
  · exact h
  · exact leAdd_of_le_main h

theorem lePhase_of_lhs_zero {phase1 : Bool} {cLoc cM cL : ProbComp Bool}
    (h0 : 𝒟[cLoc] {true} = 0) : LePhase phase1 cLoc cM cL := by
  cases phase1
  · exact leOne_of_lhs_zero h0
  · exact leAdd_of_lhs_zero h0

theorem lePhase_bind {α : Type} {phase1 : Bool} (oa : ProbComp α)
    {fLoc fM fL : α → ProbComp Bool}
    (h : ∀ a ∈ support oa, LePhase phase1 (fLoc a) (fM a) (fL a)) :
    LePhase phase1 (oa >>= fLoc) (oa >>= fM) (oa >>= fL) := by
  cases phase1
  · exact leOne_bind oa h
  · exact leAdd_bind oa h

abbrev LocVP (Pt : Type) :=
  VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
    (RatchetSenderState (BitVec 256)) (RatchetReceiverState (BitVec 256) (BitVec 256))

abbrev MultiVP (Pt : Type) :=
  VP (CryptoGames.CKA.DDH.State (BitVec 256) Pt) Pt (BitVec 256)
    (RatchetSenderState (BitVec 256) ⊕ ℕ) (RatchetReceiverState (BitVec 256) (BitVec 256) ⊕ ℕ)

abbrev pubFsImplOpt {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool) :=
  pubFsMultiImpl (Pt := Pt) (ℓ := ℓ)
    (fsImpl (lIdeal C protoSignalCodec ℓ encT) (lAeadR C protoSignalCodec ℓ encT idOf)
      (lChainPRG C.F) maxForwardJumps (hp 0 0 la))

theorem sim_sampleT_pubImpl {Pt : Type} {ℓ : ℕ} {σ α : Type} [SampleableType α]
    (impl : QueryImpl (CryptoVerification.E2E.Signed.SessionFS.fsSpec (BitVec 256) (BitVec 256)
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)
      (StateT σ ProbComp))
    (st : (ℕ → Bool) × (ℕ → σ)) :
    (simulateQ (pubFsMultiImpl impl)
      (sampleT (tspec := FSMultiSpec (RatchetSenderState (BitVec 256))
        (RatchetReceiverState (BitVec 256) (BitVec 256)) Pt
        (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) α)).run st =
    (($ᵗ α : ProbComp α) >>= fun a => pure (a, st)) :=
  sim_sampleT_state_of_inl (pubFsMultiImpl impl) (pubFsMultiImpl_inl_run impl) st

private theorem sim_liftFSBucket_inr_run {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool)
    (sIdx : ℕ) {RSt K I : Type}
    (hM : FSMultiDFBucketState Pt RSt K I (ℕ × LibsignalCiphertextWithSalt32))
    (tbl : ℕ → SessHSt Pt ℓ)
    (q : (_root_.CryptoGames.FSAEAD.spec (RatchetSenderState (BitVec 256))
      (RatchetReceiverState (BitVec 256) (BitVec 256)) (Header Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)).Domain) :
    (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      ((liftFSMultiDFBucket (SS := RatchetSenderState (BitVec 256))
        (RS := RatchetReceiverState (BitVec 256) (BitVec 256))
        (M := LibsignalMsgPublicPart × Plain ℓ) sIdx
        (query (spec := unifSpec + _root_.CryptoGames.FSAEAD.spec (RatchetSenderState (BitVec 256))
          (RatchetReceiverState (BitVec 256) (BitVec 256)) (Header Pt)
          (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)) (.inr q))).run hM)).run
      (fun _ => false, tbl) =
    ((pubFsImplOpt C ℓ encT idOf la (.inr ⟨sIdx, q⟩)).run (fun _ => false, tbl) >>=
      fun p => pure ((p.1, hM), p.2)) := rfl

theorem sim_liftFS_transmit_run {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool)
    (sIdx : ℕ) (h : Header Pt) (m : LibsignalMsgPublicPart × Plain ℓ)
    {RSt K I : Type} (hM : FSMultiDFBucketState Pt RSt K I (ℕ × LibsignalCiphertextWithSalt32))
    (tbl : ℕ → SessHSt Pt ℓ) {e : ℕ × LibsignalCiphertextWithSalt32} {s' : SessHSt Pt ℓ}
    (htx : (transmitHWith (lIdeal C protoSignalCodec ℓ encT)
        (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) (hp 0 0 la) (DG (lChainPRG C.F))
        (none : Option (SpecialOps _ _ _ ProbComp)) ((h, m.1), m.2)).run (tbl sIdx) =
      pure (some e, s')) :
    (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      ((liftFSMultiDFBucket sIdx
        (transmitQuery (SenderState := RatchetSenderState (BitVec 256))
          (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
          h m)).run hM)).run (fun _ => false, tbl) =
    pure ((some e, hM), (fun _ => false, Function.update tbl sIdx s')) := by
  erw [_root_.CryptoGames.FSAEAD.transmitQuery.eq_def, sim_liftFSBucket_inr_run,
    pubFsMultiImpl_transmit_run C ℓ encT idOf la sIdx h m tbl htx, pure_bind]; rfl

theorem sim_liftFS_corruptSender_run {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (sIdx : ℕ) {RSt K I : Type}
    (hM : FSMultiDFBucketState Pt RSt K I (ℕ × LibsignalCiphertextWithSalt32))
    (tbl : ℕ → SessHSt Pt ℓ) {ssOut : RatchetSenderState (BitVec 256)} {s' : SessHSt Pt ℓ}
    (hcorr : ((corruptSenderH (lChainPRG C.F) (hp 0 0 false) () :
      StateT (SessHSt Pt ℓ) ProbComp _)).run (tbl sIdx) = pure (some ssOut, s')) :
    (simulateQ (pubFsImplOpt C ℓ encT idOf false)
      ((liftFSMultiDFBucket sIdx
        (corruptSenderQuery (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
          (AssocData := Header Pt) (Message := LibsignalMsgPublicPart × Plain ℓ)
          (Ciphertext := ℕ × LibsignalCiphertextWithSalt32))).run hM)).run (fun _ => false, tbl) =
    pure ((some ssOut, hM), (fun _ => false, Function.update tbl sIdx s')) := by
  erw [_root_.CryptoGames.FSAEAD.corruptSenderQuery.eq_def, sim_liftFSBucket_inr_run,
    pubFsMultiImpl_corruptSender_run C ℓ encT idOf sIdx tbl hcorr, pure_bind]; rfl

theorem sim_liftFS_deliver_some_run {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool)
    (sIdx : ℕ) (h : Header Pt) (idxC : ℕ) (ctC : LibsignalCiphertextWithSalt32)
    (p : LibsignalMsgPublicPart) (hpub : lPubOf protoSignalCodec ctC = some p)
    {RSt K I : Type} (hM : FSMultiDFBucketState Pt RSt K I (ℕ × LibsignalCiphertextWithSalt32))
    (tbl : ℕ → SessHSt Pt ℓ) {res : ReceiveResult (Plain ℓ)} {s' : SessHSt Pt ℓ}
    (hdeliv : (deliverH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
        (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
        ((h, p), (idxC, ctC))).run (tbl sIdx) = pure (some res, s')) :
    (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      ((liftFSMultiDFBucket sIdx
        (deliverQuery (SenderState := RatchetSenderState (BitVec 256))
          (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
          (Message := LibsignalMsgPublicPart × Plain ℓ) h (idxC, ctC))).run hM)).run
      (fun _ => false, tbl) =
    pure ((some (withPub p res), hM), (fun _ => false, Function.update tbl sIdx s')) := by
  erw [_root_.CryptoGames.FSAEAD.deliverQuery.eq_def, sim_liftFSBucket_inr_run,
    pubFsMultiImpl_deliver_some_run C ℓ encT idOf la sIdx h idxC ctC p hpub tbl hdeliv, pure_bind]; rfl

theorem sim_liftFS_inject_none_run {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool)
    (sIdx : ℕ) (h : Header Pt) (idxC : ℕ) (ctC : LibsignalCiphertextWithSalt32)
    (hpub : lPubOf protoSignalCodec ctC = none)
    {RSt K I : Type} (hM : FSMultiDFBucketState Pt RSt K I (ℕ × LibsignalCiphertextWithSalt32))
    (tbl : ℕ → SessHSt Pt ℓ) :
    (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      ((liftFSMultiDFBucket sIdx
        (injectQuery (SenderState := RatchetSenderState (BitVec 256))
          (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
          (Message := LibsignalMsgPublicPart × Plain ℓ) h (idxC, ctC))).run hM)).run
      (fun _ => false, tbl) =
    pure ((some .rejected, hM), (fun _ => false, tbl)) := by
  erw [_root_.CryptoGames.FSAEAD.injectQuery.eq_def, sim_liftFSBucket_inr_run,
    pubFsMultiImpl_inject_none_run C ℓ encT idOf la sIdx h idxC ctC hpub tbl, pure_bind]; rfl

theorem sim_liftFS_inject_some_run {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (la : Bool)
    (sIdx : ℕ) (h : Header Pt) (idxC : ℕ) (ctC : LibsignalCiphertextWithSalt32)
    (p : LibsignalMsgPublicPart) (hpub : lPubOf protoSignalCodec ctC = some p)
    {RSt K I : Type} (hM : FSMultiDFBucketState Pt RSt K I (ℕ × LibsignalCiphertextWithSalt32))
    (tbl : ℕ → SessHSt Pt ℓ) {res : ReceiveResult (Plain ℓ)} {s' : SessHSt Pt ℓ}
    (hinj : (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
        (hp 0 0 la) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
        ((h, p), (idxC, ctC))).run (tbl sIdx) = pure (some res, s')) :
    (simulateQ (pubFsImplOpt C ℓ encT idOf la)
      ((liftFSMultiDFBucket sIdx
        (injectQuery (SenderState := RatchetSenderState (BitVec 256))
          (ReceiverState := RatchetReceiverState (BitVec 256) (BitVec 256))
          (Message := LibsignalMsgPublicPart × Plain ℓ) h (idxC, ctC))).run hM)).run
      (fun _ => false, tbl) =
    pure ((some (withPub p res), hM), (fun _ => false, Function.update tbl sIdx s')) := by
  erw [_root_.CryptoGames.FSAEAD.injectQuery.eq_def, sim_liftFSBucket_inr_run,
    pubFsMultiImpl_inject_some_run C ℓ encT idOf la sIdx h idxC ctC p hpub tbl hinj, pure_bind]; rfl

@[expose] def r0Comp {α : Type} [SampleableType α] : Option α → ProbComp α
  | some c => pure c
  | none => $ᵗ α

theorem sim_r0Comp_lImpl {α HS : Type} [SampleableType α] (r0 : Option α) (h : HS) :
    simulateQ lImpl
      (((match r0 with
        | some c => pure c
        | none => StateT.lift (sampleT (tspec := nilSpec) α)) :
        HM nilSpec HS α).run h) =
    (r0Comp r0 >>= fun c => pure (c, h)) := by
  cases r0 <;> simp [r0Comp, StateT.run_lift, StateT.run_pure, simulateQ_pure]

theorem evalDist_bool_eq_zero_of_true_not_mem {c : ProbComp Bool}
    (h : true ∉ support c) : 𝒟[c] {true} = 0 := by
  rw [← bind_pure c]
  exact _root_.CryptoGames.SM.Construction.AuthL11.evalDist_bind_eq_zero c pure fun b hb => by
    cases b
    · simp
    · exact False.elim (h hb)

theorem evalDist_singleton_true_eq_zero_of_support {oa : ProbComp Bool}
    (h : ∀ b ∈ support oa, b = false) : 𝒟[oa] {true} = 0 :=
  evalDist_bool_eq_zero_of_true_not_mem fun ht => by cases h true ht

theorem accept_epoch_eq {St Msg C : Type} (s : GameState St Msg C)
    (P : Party) (st' : St) (pos : Pos) :
    (s.accept P st' pos).epoch P = max (s.epoch P) pos.epoch ∧
    (∀ Q, Q ≠ P → (s.accept P st' pos).epoch Q = s.epoch Q) ∧
    (s.accept P st' pos).tL = s.tL ∧
    (s.accept P st' pos).leaks = s.leaks :=
  ⟨by simp [GameState.accept, GameState.delete, Function.update_self],
   fun Q hQ => by simp [GameState.accept, GameState.delete, Function.update_of_ne hQ],
   rfl, rfl⟩

theorem leak_props {St Msg C : Type} (s : GameState St Msg C) (l : ℕ) :
    (s.leak l).tL = some (maxOpt s.tL l) ∧
    maxOpt s.tL l ∈ (s.leak l).leaks ∧
    (∀ x ∈ s.leaks, x ∈ (s.leak l).leaks) ∧
    l ≤ maxOpt s.tL l ∧
    (∀ c0, s.tL = some c0 → c0 ≤ maxOpt s.tL l) := by
  refine ⟨rfl, by simp [GameState.leak], fun x hx => by simp [GameState.leak, hx], ?_, ?_⟩
  · cases s.tL <;> simp [maxOpt]
  · intro c0 hc0; rw [hc0]; simp [maxOpt]

theorem authLosing_false_of_leak_lt_tWin {St Msg C : Type}
    {tL : Option ℕ} {lk tWin : ℕ} {s : GameState St Msg C}
    (hlk_mem : lk ∈ s.leaks) (hlt : ltOpt tL lk = true) (hlt_win : lk < tWin) :
    authLosingConditionsAvoided 3 tL tWin s = false := by
  unfold authLosingConditionsAvoided canon
  rw [Bool.eq_false_iff]
  intro h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, not_lt] at h
  rcases h.1.2 lk hlk_mem with h1 | h2
  · rw [hlt] at h1; cases h1
  · omega

theorem healedBy_leak_imp {St Msg C : Type} (s : GameState St Msg C) (e Δ t0 : ℕ)
    (h : healedBy (s.leak e).tL Δ t0 = true) :
    healedBy s.tL Δ t0 = true ∧ e + Δ ≤ t0 := by
  unfold GameState.leak at h
  cases htL : s.tL with
  | none =>
    simp only [htL, maxOpt, healedBy, decide_eq_true_eq] at h ⊢
    exact ⟨trivial, h⟩
  | some c0 =>
    simp only [htL, maxOpt, healedBy, decide_eq_true_eq] at h ⊢
    omega

theorem sendsIn_iff_senderOf (P : Party) (t : ℕ) :
    P.sendsIn t = true ↔ P = Party.senderOf t := by
  cases P <;> cases hs : Party.senderOf t <;> simp_all [Party.sendsIn, Party.senderOf]

theorem not_sendsIn_iff_receiverOf (P : Party) (t : ℕ) :
    P.sendsIn t = false ↔ P = Party.receiverOf t := by
  cases P <;> cases hs : Party.senderOf t <;>
    simp_all [Party.sendsIn, Party.senderOf, Party.receiverOf, Party.other]

theorem sendsIn_of_not_sendsIn_succ (P : Party) (t : ℕ)
    (h : P.sendsIn (t + 1) = false) : P.sendsIn t = true ∧ P = Party.senderOf t := by
  have h1 : P.sendsIn t = true := by cases P <;> simp [Party.sendsIn] at h ⊢ <;> omega
  exact ⟨h1, (sendsIn_iff_senderOf P t).mp h1⟩

theorem postLeakDFBucket_eq_postLeak {St₁ St₂ Msg C : Type}
    (tL : Option ℕ) (g₁ : GameState St₁ Msg C) (g₂ : GameState St₂ Msg C)
    (htL : g₁.tL = g₂.tL) :
    _root_.CryptoGames.SM.Construction.postLeakDFBucket tL g₁ = postLeak tL g₂ := by
  unfold _root_.CryptoGames.SM.Construction.postLeakDFBucket postLeak
  rw [htL]; cases g₂.tL <;> rfl

structure GSync {St₁ St₂ Msg C : Type}
    (gLoc : GameState St₁ Msg C) (gM : GameState St₂ Msg C) : Prop where
  epoch_eq : gLoc.epoch = gM.epoch
  idx_eq : gLoc.idx = gM.idx
  tL_eq : gLoc.tL = gM.tL
  trans_eq : gLoc.trans = gM.trans
  chall_eq : gLoc.chall = gM.chall
  comp_eq : gLoc.comp = gM.comp
  maxAcc_eq : gLoc.maxAcc = gM.maxAcc
  b_eq : gLoc.b = gM.b
  win_eq : gLoc.win = gM.win
  leaks_eq : gLoc.leaks = gM.leaks
  corrs_eq : gLoc.corrs = gM.corrs

section GSyncLemmas

variable {St₁ St₂ Msg C : Type} {gLoc : GameState St₁ Msg C} {gM : GameState St₂ Msg C}

theorem GSync.safeCh_eq (h : GSync gLoc gM) (Δ : ℕ) (P : Party) :
    gLoc.safeCh Δ P = gM.safeCh Δ P := by
  unfold GameState.safeCh; rw [h.tL_eq, h.epoch_eq]

theorem GSync.trivial_eq [DecidableEq C] (h : GSync gLoc gM) (Δ : ℕ) (pos : Pos) :
    gLoc.trivial Δ pos = gM.trivial Δ pos := by
  unfold GameState.trivial; rw [h.tL_eq, h.comp_eq, h.trans_eq]

theorem GSync.corrAllowedPaper_eq (h : GSync gLoc gM) (P : Party) :
    gLoc.corrAllowedPaper P = gM.corrAllowedPaper P := by
  unfold GameState.corrAllowedPaper; rw [h.chall_eq]

theorem GSync.afterCorr_sync (h : GSync gLoc gM) (P : Party) :
    GSync (gLoc.afterCorr P) (gM.afterCorr P) := by
  unfold GameState.afterCorr GameState.leak
  exact ⟨h.epoch_eq, h.idx_eq, by dsimp; rw [h.tL_eq, h.epoch_eq], h.trans_eq,
    h.chall_eq, by dsimp; rw [h.comp_eq, h.trans_eq], h.maxAcc_eq,
    h.b_eq, h.win_eq, by dsimp; rw [h.tL_eq, h.epoch_eq, h.leaks_eq],
    by dsimp; rw [h.epoch_eq, h.corrs_eq]⟩

theorem GSync.record_sync (h : GSync gLoc gM) (Δ : ℕ) (P : Party) (stLoc' : St₁) (stM' : St₂)
    (rec : Record Msg C) (isChall : Bool) :
    GSync (gLoc.record Δ P stLoc' rec isChall) (gM.record Δ P stM' rec isChall) := by
  have hsc := h.safeCh_eq Δ P; unfold GameState.record
  exact ⟨h.epoch_eq, by dsimp; rw [h.idx_eq], h.tL_eq, by dsimp; rw [h.trans_eq],
    by dsimp; rw [h.chall_eq], by dsimp; rw [hsc, h.comp_eq], h.maxAcc_eq, h.b_eq, h.win_eq,
    h.leaks_eq, h.corrs_eq⟩

theorem GSync.accept_sync [DecidableEq C] (h : GSync gLoc gM) (P : Party) (stLoc' : St₁) (stM' : St₂) (pos : Pos) :
    GSync (gLoc.accept P stLoc' pos) (gM.accept P stM' pos) := by
  unfold GameState.accept GameState.delete
  exact ⟨by dsimp; rw [h.epoch_eq], h.idx_eq, h.tL_eq, by dsimp; rw [h.trans_eq],
    by dsimp; rw [h.chall_eq], by dsimp; rw [h.comp_eq], by dsimp; rw [h.maxAcc_eq],
    h.b_eq, h.win_eq, h.leaks_eq, h.corrs_eq⟩

theorem GSync.epMgmt_sync (h : GSync gLoc gM) (Δ qep : ℕ) (P : Party) (bad : Bool) :
    (gLoc.epMgmt Δ qep P bad = none ∧ gM.epMgmt Δ qep P bad = none) ∨
    (∃ s1Loc s1M, gLoc.epMgmt Δ qep P bad = some s1Loc ∧
      gM.epMgmt Δ qep P bad = some s1M ∧ GSync s1Loc s1M) := by
  have hsc := h.safeCh_eq Δ P; unfold GameState.epMgmt
  by_cases hs : P.sendsIn (gLoc.epoch P + 1) = true
  · have hsM : P.sendsIn (gM.epoch P + 1) = true := h.epoch_eq ▸ hs
    simp only [hs, hsM, ↓reduceIte]
    by_cases hq : qep < gLoc.epoch P + 1
    · simp [hq, h.epoch_eq ▸ hq]
    · simp only [hq, h.epoch_eq ▸ hq, ↓reduceIte]
      refine Or.inr ⟨_, _, rfl, rfl, ?_⟩
      by_cases hb : (bad && !(gLoc.safeCh Δ P)) = true
      · simp only [hb, hsc ▸ hb, ↓reduceIte, GameState.leak]
        exact ⟨by dsimp; rw [h.epoch_eq], by dsimp; rw [h.idx_eq],
          by dsimp; rw [h.tL_eq, h.epoch_eq], h.trans_eq, h.chall_eq, h.comp_eq,
          h.maxAcc_eq, h.b_eq, h.win_eq, by dsimp; rw [h.tL_eq, h.epoch_eq, h.leaks_eq], h.corrs_eq⟩
      · have hbf := Bool.eq_false_iff.mpr hb
        simp only [hbf, hsc ▸ hbf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by dsimp; rw [h.epoch_eq], by dsimp; rw [h.idx_eq],
          h.tL_eq, h.trans_eq, h.chall_eq, h.comp_eq,
          h.maxAcc_eq, h.b_eq, h.win_eq, h.leaks_eq, h.corrs_eq⟩
  · have hs' := Bool.eq_false_iff.mpr hs
    simp only [hs', h.epoch_eq ▸ hs', Bool.false_eq_true, ↓reduceIte]
    by_cases hq : qep < gLoc.epoch P
    · simp [hq, h.epoch_eq ▸ hq]
    · simp only [hq, h.epoch_eq ▸ hq, ↓reduceIte]; exact Or.inr ⟨_, _, rfl, rfl, h⟩

end GSyncLemmas

theorem postLeak_afterCorr_of_postLeak {St Msg C : Type}
    {tL : Option ℕ} {g : GameState St Msg C} (P : Party)
    (hpl : postLeak tL g = true) : postLeak tL (g.afterCorr P) = true := by
  unfold GameState.afterCorr GameState.leak
  unfold postLeak at hpl ⊢
  cases htL : g.tL with
  | none => rw [htL] at hpl; cases hpl
  | some cur =>
    rw [htL] at hpl
    dsimp only [maxOpt]
    cases tL with
    | none => rfl
    | some l => simp only [ltOpt, decide_eq_true_eq] at hpl ⊢; omega

theorem postLeak_epMgmt_of_postLeak {St Msg C : Type}
    {tL : Option ℕ} {g s1 : GameState St Msg C} {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hpl : postLeak tL g = true) (hep : g.epMgmt Δ qep P bad = some s1) :
    postLeak tL s1 = true := by
  unfold GameState.epMgmt at hep
  by_cases hs : P.sendsIn (g.epoch P + 1) = true
  · simp only [hs, ↓reduceIte] at hep; split at hep; · cases hep
    cases hep
    by_cases hb : (bad && !(g.safeCh Δ P)) = true
    · simp only [hb, ↓reduceIte]
      unfold postLeak at hpl ⊢
      cases htL : g.tL with
      | none => rw [htL] at hpl; cases hpl
      | some cur =>
        rw [htL] at hpl
        have hle := (leak_props g (g.epoch P + 1)).2.2.2.2 cur htL
        change ltOpt tL (maxOpt g.tL (g.epoch P + 1)) = true
        cases tL with
        | none => rfl
        | some l => simp only [ltOpt, decide_eq_true_eq] at hpl ⊢; omega
    · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte]; exact hpl
  · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte] at hep
    split at hep; · cases hep
    cases hep; exact hpl

theorem epMgmt_st_eq {St Msg C : Type}
    {g s1 : GameState St Msg C} {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hep : g.epMgmt Δ qep P bad = some s1) : s1.st = g.st := by
  unfold GameState.epMgmt at hep
  split at hep <;> split at hep <;> cases hep
  · split <;> rfl
  · rfl

@[expose] def CompUnhealed {St M C : Type} (g : GameState St M C) : Prop :=
  (∀ r ∈ g.trans, r.pos.epoch ≤ g.epoch r.pos.sender) ∧
  (∀ pos ∈ g.comp, healedBy g.tL 3 pos.epoch = false)

theorem epMgmt_some_props {St Msg C : Type}
    {g s1 : GameState St Msg C} {qep : ℕ} {P : Party} {bad : Bool}
    (hep : g.epMgmt 3 qep P bad = some s1)
    (hcu : CompUnhealed g)
    (htL_mem : ∀ cur, g.tL = some cur → cur ∈ g.leaks) :
    s1.st = g.st ∧ s1.trans = g.trans ∧ s1.win = g.win ∧
    s1.chall = g.chall ∧ s1.comp = g.comp ∧ s1.corrs = g.corrs ∧
    CompUnhealed s1 ∧
    (∀ cur, s1.tL = some cur → cur ∈ s1.leaks) ∧
    (∀ t0, healedBy s1.tL 3 t0 = true → healedBy g.tL 3 t0 = true) ∧
    (∀ Q, g.epoch Q ≤ s1.epoch Q) := by
  have hup_trans : ∀ r ∈ g.trans,
      r.pos.epoch ≤ Function.update g.epoch P (g.epoch P + 1) r.pos.sender := fun r hr => by
    rcases eq_or_ne r.pos.sender P with hP | hP
    · have := hcu.1 r hr; rw [hP] at this ⊢; simp; omega
    · simp [Function.update_of_ne hP]; exact hcu.1 r hr
  have hup_ep : ∀ Q, g.epoch Q ≤ Function.update g.epoch P (g.epoch P + 1) Q := fun Q => by
    rcases eq_or_ne Q P with rfl | hQ <;> simp [Function.update_of_ne, *]
  unfold GameState.epMgmt at hep
  by_cases hs : P.sendsIn (g.epoch P + 1) = true
  · simp only [hs, ↓reduceIte] at hep; split at hep; · cases hep
    by_cases hb : (bad && !(g.safeCh 3 P)) = true
    · simp only [hb, ↓reduceIte, Option.some.injEq] at hep; subst hep
      have hl := leak_props g (g.epoch P + 1)
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        ⟨hup_trans, fun pos hpos => Bool.eq_false_iff.mpr fun hh =>
          Bool.eq_false_iff.mp (hcu.2 pos hpos) (healedBy_leak_imp g (g.epoch P + 1) 3 pos.epoch hh).1⟩,
        fun cur hcur => by
          change (g.leak (g.epoch P + 1)).tL = some cur at hcur
          rw [hl.1, Option.some.injEq] at hcur; subst hcur; exact hl.2.1,
        fun t0 hh => (healedBy_leak_imp g (g.epoch P + 1) 3 t0 hh).1, hup_ep⟩
    · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hep
      subst hep
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨hup_trans, hcu.2⟩, htL_mem, fun _ hh => hh, hup_ep⟩
  · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte] at hep
    split at hep; · cases hep
    simp only [Option.some.injEq] at hep; subst hep
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hcu, htL_mem, fun _ hh => hh, fun _ => le_rfl⟩

theorem epMgmt_some_sendsIn {St Msg C : Type}
    {g s1 : GameState St Msg C} {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hep : g.epMgmt Δ qep P bad = some s1) (hs : P.sendsIn (g.epoch P + 1) = true) :
    ¬ (qep < g.epoch P + 1) ∧
    s1.epoch = Function.update g.epoch P (g.epoch P + 1) ∧
    s1.idx = Function.update g.idx P 0 := by
  unfold GameState.epMgmt at hep; simp only [hs, ↓reduceIte] at hep
  by_cases hq : qep < g.epoch P + 1
  · simp [hq] at hep
  · simp only [hq, ↓reduceIte, Option.some.injEq] at hep; subst hep
    by_cases hb : (bad && !(g.safeCh Δ P)) = true <;> simp [hq, hb, GameState.leak]

theorem epMgmt_some_not_sendsIn {St Msg C : Type}
    {g s1 : GameState St Msg C} {Δ qep : ℕ} {P : Party} {bad : Bool}
    (hep : g.epMgmt Δ qep P bad = some s1) (hs : P.sendsIn (g.epoch P + 1) = false) :
    ¬ (qep < g.epoch P) ∧ s1 = g := by
  unfold GameState.epMgmt at hep; simp only [hs, Bool.false_eq_true, ↓reduceIte] at hep
  by_cases hq : qep < g.epoch P
  · simp [hq] at hep
  · simp only [hq, ↓reduceIte, Option.some.injEq] at hep; exact ⟨hq, hep.symm⟩

theorem record_preserve_props {St Msg C : Type}
    (s1 : GameState St Msg C) (P : Party) (st' : St) (r : Record Msg C)
    (hsend_r : r.pos.sender = P) (hep_r : r.pos.epoch = s1.epoch P)
    (hcu : CompUnhealed s1) (htL_mem : ∀ cur, s1.tL = some cur → cur ∈ s1.leaks) :
    CompUnhealed (s1.record 3 P st' r false) ∧
    (∀ cur, (s1.record 3 P st' r false).tL = some cur → cur ∈ (s1.record 3 P st' r false).leaks) ∧
    (s1.record 3 P st' r false).tL = s1.tL ∧
    (s1.record 3 P st' r false).win = s1.win := by
  refine ⟨⟨fun r' hr' => ?_, fun pos hpos => ?_⟩, htL_mem, rfl, rfl⟩
  · rcases List.mem_cons.mp hr' with rfl | hr_old
    · dsimp [GameState.record]; rw [hep_r, hsend_r]
    · exact hcu.1 r' hr_old
  · dsimp [GameState.record] at hpos ⊢
    by_cases hsc : s1.safeCh 3 P = true
    · simp only [hsc, ↓reduceIte] at hpos; exact hcu.2 pos hpos
    · simp only [Bool.eq_false_iff.mpr hsc, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hpos
      rcases hpos with rfl | hpos'
      · rw [hep_r]; exact Bool.eq_false_iff.mpr hsc
      · exact hcu.2 pos hpos'

theorem accept_compUnhealed {St Msg C' : Type} [DecidableEq C']
    (g : GameState St Msg C') (P : Party) (st' : St) (pos : Pos)
    (hcu : CompUnhealed g) : CompUnhealed (g.accept P st' pos) := by
  refine ⟨fun r hr => ?_, fun p hp => ?_⟩
  · have hmem : r ∈ g.trans := (List.mem_filter.mp hr).1
    have hle := hcu.1 r hmem
    rcases eq_or_ne r.pos.sender P with hP | hP
    · rw [hP] at hle ⊢; rw [(accept_epoch_eq g P st' pos).1]; exact le_max_of_le_left hle
    · rw [(accept_epoch_eq g P st' pos).2.1 _ hP]; exact hle
  · exact hcu.2 p (List.mem_filter.mp hp).1

theorem hrt_and_len_check (ℓ : ℕ) (hℓ : ℓ < 10 ^ 6) :
    SignalRoundTripShort protoSignalCodec ∧ ℓ + 16 < rustLenBound :=
  ⟨signalRoundTripShort_proto, by unfold rustLenBound; omega⟩

theorem ct_instBEq_eq (c1 c2 : ℕ × LibsignalCiphertextWithSalt32) :
    @BEq.beq _ (@instBEqProd ℕ LibsignalCiphertextWithSalt32
      instBEqOfDecidableEq instBEqOfDecidableEq) c1 c2 =
    @BEq.beq _ instBEqOfDecidableEq c1 c2 := by
  rcases c1 with ⟨n1, x1⟩; rcases c2 with ⟨n2, x2⟩; simp [BEq.beq, Prod.mk.injEq]

theorem ct_beq_iff_local :
    ∀ (c1 c2 : ℕ × LibsignalCiphertextWithSalt32), (c1 == c2) = true ↔ c1 = c2
  | ⟨n1, s1, b1⟩, ⟨n2, s2, b2⟩ => by
    change (n1 == n2 && (s1 == s2 && b1 == b2)) = true ↔ _
    simp [Bool.and_eq_true, beq_iff_eq]

theorem hdr_beq_iff_local {Pt : Type} [DecidableEq Pt] (h1 h2 : Header Pt) :
    (h1 == h2) = true ↔ h1 = h2 := by
  rcases h1 with ⟨t1, o1⟩; rcases h2 with ⟨t2, o2⟩
  cases o1 <;> cases o2 <;> simp [BEq.beq, instBEqOption.beq]

theorem find_filter_map_trans {Pt M : Type} [DecidableEq Pt]
    (l : List (Record M (Fig8C Pt))) (t0 : ℕ) (P : Party) (c : Fig8C Pt)
    (hmeta : ∀ r ∈ l, r.ct.1.1 = r.pos.epoch ∧ r.pos.sender = Party.senderOf r.pos.epoch)
    (hP : P = Party.senderOf t0) (hc_ep : c.1.1 = t0) :
    ((l.filter (fun r => r.pos.epoch == t0)).map (fun r => (r.pos.idx, r.ct.1, r.ct.2))).find?
      (fun x => x.2 == c) =
    (l.find? (fun r => r.pos.sender == P && r.ct == c)).map
      (fun r => (r.pos.idx, r.ct.1, r.ct.2)) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have ha := hmeta a (by simp)
    have htl : ∀ r ∈ tl, r.ct.1.1 = r.pos.epoch ∧ r.pos.sender = Party.senderOf r.pos.epoch :=
      fun r hr => hmeta r (by simp [hr])
    by_cases haep : a.pos.epoch = t0
    · simp only [List.filter_cons, haep, beq_self_eq_true, ↓reduceIte, List.map_cons,
        List.find?_cons]
      have hsend : (a.pos.sender == P) = true := by rw [ha.2, haep, ← hP]; exact beq_self_eq_true _
      simp only [hsend, Bool.true_and]
      have hct : ((a.ct.1, a.ct.2) == c) = (a.ct == c) := rfl
      rw [hct]
      cases a.ct == c <;> simp [ih htl]
    · have haep_b : (a.pos.epoch == t0) = false := beq_false_of_ne haep
      have hct_f : (a.ct == c) = false := by
        rw [Bool.eq_false_iff]; intro h
        have h1 : a.ct.1 == c.1 := (Bool.and_eq_true_iff.mp h).1
        have h2 := (hdr_beq_iff_local a.ct.1 c.1).mp h1
        exact haep (by rw [← ha.1, h2, hc_ep])
      simp only [List.filter_cons, haep_b, Bool.false_eq_true, ↓reduceIte, List.find?_cons,
        hct_f, Bool.and_false, ih htl]

theorem filter_delete_pos_ne {Msg : Type} {C' : Type} [DecidableEq C']
    (l : List (Record Msg C')) (pos : Pos) (t0 : ℕ) (hne : t0 ≠ pos.epoch) :
    (l.filter (fun r => r.pos != pos)).filter (fun r => r.pos.epoch == t0) =
    l.filter (fun r => r.pos.epoch == t0) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    by_cases h1 : a.pos.epoch = t0
    · have hpne : a.pos ≠ pos := fun heq => hne (by rw [← h1, heq])
      have hb : (a.pos != pos) = true := by simp [bne_iff_ne, hpne]
      simp [hb, h1, ih]
    · have h1f : (a.pos.epoch == t0) = false := beq_false_of_ne h1
      cases h2 : (a.pos != pos) <;> simp [h1f, h2, ih]

theorem filter_map_delete_pos {Msg Pt : Type} [DecidableEq Pt]
    (l : List (Record Msg (Fig8C Pt))) (pos : Pos) (t0 : ℕ) (ht0 : pos.epoch = t0)
    (hsend : ∀ r ∈ l, r.pos.epoch = t0 → r.pos.sender = pos.sender) :
    ((l.filter (fun r => r.pos != pos)).filter (fun r => r.pos.epoch == t0)).map
      (fun r => (r.pos.idx, r.ct.1, r.ct.2)) =
    ((l.filter (fun r => r.pos.epoch == t0)).map
      (fun r => (r.pos.idx, r.ct.1, r.ct.2))).filter (fun x => x.1 != pos.idx) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have htl := ih (fun r hr => hsend r (by simp [hr]))
    by_cases ha : a.pos.epoch = t0
    · have hsender : a.pos.sender = pos.sender := hsend a (by simp) ha
      have heq_iff : (a.pos != pos) = (a.pos.idx != pos.idx) := by
        cases hpa : a.pos; cases hpp : pos
        simp only [hpa, hpp] at ha ht0 hsender
        simp [bne, BEq.beq, ha, ht0, hsender]
      simp only [List.filter_cons, ha, beq_self_eq_true, ↓reduceIte, heq_iff]
      cases hidx : (a.pos.idx != pos.idx) <;>
        simp only [List.filter_cons, ha, beq_self_eq_true, hidx, Bool.false_eq_true,
          ↓reduceIte, List.map_cons, htl]
    · have haf : (a.pos.epoch == t0) = false := beq_false_of_ne ha
      cases hp : (a.pos != pos) <;>
        simp only [List.filter_cons, haf, hp, Bool.false_eq_true, ↓reduceIte, htl]

theorem idxOf_append_singleton_of_not_mem {α : Type} [DecidableEq α]
    (l : List α) (x : α) (hx : x ∉ l) : (l ++ [x]).idxOf x = l.length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have hx_ne : a ≠ x := fun h => hx (by simp [h])
    simp [List.idxOf_cons_ne _ hx_ne, ih (fun h => hx (by simp [h]))]

theorem idxOf_append_singleton_of_mem {α : Type} [DecidableEq α]
    (l : List α) (x y : α) (hy : y ∈ l) : (l ++ [x]).idxOf y = l.idxOf y := by
  induction l with
  | nil => cases hy
  | cons a tl ih =>
    by_cases hya : a = y
    · subst hya; simp
    · simp only [List.cons_append, List.idxOf_cons_ne _ hya]
      exact congrArg Nat.succ (ih ((List.mem_cons.mp hy).resolve_left (Ne.symm hya)))

theorem realParty_eq_of_vp_sync {Pt : Type}
    {vpLoc : LocVP Pt} {vpM : MultiVP Pt}
    (hid : vpLoc.id = vpM.id) (htcur : vpLoc.tcur = vpM.tcur)
    (hγ : vpLoc.γ = vpM.γ) (hroot : vpLoc.root = vpM.root) (hcka : vpLoc.curCkaMsg = vpM.curCkaMsg)
    {vSM vSLoc : Option (RatchetSenderState (BitVec 256))}
    {vRM vRLoc : ℕ → Option (RatchetReceiverState (BitVec 256) (BitVec 256))}
    (hvS : vSM = vSLoc) (hvR : vRM = vRLoc) :
    realParty vpM vpM.γ vpM.root vSM vRM = realParty vpLoc vpLoc.γ vpLoc.root vSLoc vRLoc := by
  subst hvS; subst hvR; simp [realParty, hid, htcur, hγ, hroot, hcka]

theorem activeSessInv_inject_receive_none {Pt : Type} [DecidableEq Pt]
    (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {k : BitVec 256} {ssLoc : RatchetSenderState (BitVec 256)}
    {rsLoc : RatchetReceiverState (BitVec 256) (BitVec 256)}
    {bk : FSMultiBook Pt (ℕ × LibsignalCiphertextWithSalt32)} {sM sL : SessHSt Pt ℓ}
    (hinv : ActiveSessInv C ℓ encT idOf true k ssLoc rsLoc bk sM sL)
    (h : Header Pt) (e : ℕ × LibsignalCiphertextWithSalt32)
    (hmatch_none : bk.fsTrans.find? (fun x => x.2 == (h, e)) = none)
    (p : LibsignalMsgPublicPart) (hpub : lPubOf protoSignalCodec e.2 = some p)
    (hrecv_none : (lFS C protoSignalCodec ℓ encT idOf maxForwardJumps).receive rsLoc h e = none) :
    ∃ sM' sL',
      (injectH (lAeadR C protoSignalCodec ℓ encT idOf) (lChainPRG C.F) maxForwardJumps
        (hp 0 0 false) (DG (lChainPRG C.F)) (none : Option (SpecialOps _ _ _ ProbComp))
        ((h, p), e)).run sM = pure (some .rejected, sM') ∧
      ActiveSessInv C ℓ encT idOf true k ssLoc rsLoc bk sM' sL' := by
  let ae := lAeadR C protoSignalCodec ℓ encT idOf; let G := lChainPRG C.F
  have hiff := activeSessInv_matched_iff C ℓ encT idOf hinv h e
  rcases hinv with ⟨stR, hinv⟩; have hsyncL := hinv.syncRML rfl
  rw [hmatch_none, hpub] at hiff; dsimp only at hiff
  have hfind_none : sM.1.inTransit.find? (fun r =>
      @BEq.beq _ instBEqOfDecidableEq r.ad (h, p) &&
      @BEq.beq _ instBEqOfDecidableEq r.ct e) = none := by
    cases hf : sM.1.inTransit.find? _ with | none => rfl | some _ => rw [hf] at hiff; cases hiff
  have hany_impl : (sM.1.inTransit.any fun r =>
      @BEq.beq _ instBEqOfDecidableEq r.ad (h, p) &&
      @BEq.beq _ instBEqOfDecidableEq r.ct e) = false :=
    List.any_eq_false.mpr (List.find?_eq_none.mp hfind_none)
  have hany_false : (sM.1.inTransit.any fun r =>
      @BEq.beq _ instBEqOfDecidableEq r.ad (h, p) &&
      @BEq.beq _ (@instBEqProd ℕ LibsignalCiphertextWithSalt32
        instBEqOfDecidableEq instBEqOfDecidableEq) r.ct (e.1, e.2)) = false := by
    simp only [ct_instBEq_eq]; exact hany_impl
  have hbk_uncorr : bk.sCorr = false := by rw [hinv.bk_corr, hsyncL.uncorr]; rfl
  have hstR_mk : stR = mkRState G k sM.1 := hinv.syncRM.stR_eq
  have hrec_none : (fromAEADPRG ae G maxForwardJumps).receive stR.receiverState (h, p) e = none := by
    rw [hinv.rs_eq, lFS_receive_eq, hpub] at hrecv_none
    exact Option.map_eq_none_iff.mp hrecv_none
  have hfinish : ∀ {u : Option (ReceiveResult (Plain ℓ))} {stR' sM' sL'},
      (injectImpl (fromAEADPRG ae G maxForwardJumps) ((h, p), e)).run stR = pure (u, stR') →
      (injectH ae G maxForwardJumps (hp 0 0 false) (DG G)
        (none : Option (SpecialOps _ _ _ ProbComp)) ((h, p), e)).run sM = pure (u, sM') →
      SyncRML ae G k stR' sM' sL' →
      InTransitOk (fun hp : Header Pt × LibsignalMsgPublicPart => hp.2.shortB) sM'.1 →
      ∃ sM' sL',
        (injectH ae G maxForwardJumps (hp 0 0 false) (DG G)
          (none : Option (SpecialOps _ _ _ ProbComp)) ((h, p), e)).run sM =
          pure (some .rejected, sM') ∧
        ActiveSessInv C ℓ encT idOf true k ssLoc rsLoc bk sM' sL' := by
    intro u stR' sM' sL' hR hM hsyncL' hok'
    have hstR'_mk := hsyncL'.syncRM.stR_eq
    have hR_unf := hR; rw [hstR_mk] at hR_unf
    simp only [injectImpl, modifyGet_run, _root_.CryptoGames.FSAEAD.inject, mkRState,
      hinv.not_ended, hany_impl, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hR_unf
    have hrec_mk : (fromAEADPRG ae G maxForwardJumps).receive
        (mkRState G k sM.1).receiverState (h, p) e = none := by rw [← hstR_mk]; exact hrec_none
    dsimp only [ae, G, mkRState] at hrec_mk hR_unf; rw [hrec_mk] at hR_unf; dsimp only at hR_unf
    simp only [pure_inj, Prod.mk.injEq] at hR_unf
    rcases hR_unf with ⟨hu, hstR'⟩; subst hu; symm at hstR'
    have hinT' : sM'.1.inTransit = sM.1.inTransit := by
      have h1 : stR'.inTransit = sM'.1.inTransit := by rw [hstR'_mk]; rfl
      rw [← h1, hstR']
    have hchal' : sM'.1.challengesInTransit = [] := by
      have h1 : stR'.challengesInTransit = sM'.1.challengesInTransit := by rw [hstR'_mk]; rfl
      rw [← h1, hstR']; exact hinv.chal_nil
    have hcnt' : bk.fsCount = sM'.1.lastSentIdx := by
      have h1 : stR'.lastSentIdx = sM'.1.lastSentIdx := by rw [hstR'_mk]; rfl
      rw [hinv.bk_count, ← h1, hstR']
    refine ⟨sM', sL', hM, ⟨stR', hsyncL'.syncRM, fun _ => hsyncL',
      by rw [hinv.ss_eq, hstR', hstR_mk]; rfl, by rw [hinv.rs_eq, hstR', hstR_mk]; rfl,
      hsyncL'.not_ended, hchal', hok', by rw [hinT']; exact hinv.pub_inTransit, hcnt',
      by rw [hbk_uncorr, hsyncL'.uncorr]; rfl, by rw [hinv.bk_trans, hinT']⟩⟩
  by_cases hlook : e.1 ∉ sM.1.skipped ∧
      ¬ (e.1 ≤ sM.1.receiverIdx ∨ maxForwardJumps < e.1 - sM.1.receiverIdx - 1) ∧
      sM.1.lastSentIdx < e.1
  · rcases hlook with ⟨hcont, hout, hlt⟩
    have hdec : ae.dec (keyAt G k (e.1 - 1)) (e.1, (h, p)) e.2 = none := by
      have hr := hrec_none; rw [hstR_mk] at hr
      erw [receive_real_of_in_window ae G maxForwardJumps k
        sM.1.receiverIdx sM.1.skipped (h, p) e.1 e.2 hcont hout] at hr
      cases hd : ae.dec (keyAt G k (e.1 - 1)) (e.1, (h, p)) e.2 with
      | none => rfl | some _ => simp [hd] at hr
    rcases inject_syncRML_of_lookahead_none ae G maxForwardJumps
      hsyncL (h, p) e.1 e.2 hinv.not_ended hany_false hcont hout hlt hdec with
      ⟨_, _, _, _, hR, hM, _, hsyncL'⟩
    exact hfinish hR hM hsyncL' (inTransitOk_of_injectH_lookahead_none
      ae G maxForwardJumps (h, p) e.1 e.2 hinv.ok_inTransit hinv.not_ended hany_false
      hcont hout hlt hsyncL.uncorr hM)
  · rcases inject_syncRML_of_not_lookahead ae G maxForwardJumps hsyncL ((h, p), e)
      (by intro _ _ hc ho _; by_contra hgt; exact hlook ⟨hc, ho, Nat.lt_of_not_ge hgt⟩) with
      ⟨_, _, _, _, hR, hM, _, hsyncL'⟩
    exact hfinish hR hM hsyncL' (inTransitOk_of_injectH_not_lookahead
      ae G maxForwardJumps hinv.syncRM hinv.ok_inTransit
      (by intro _ _ hc ho _; by_contra hgt; exact hlook ⟨hc, ho, Nat.lt_of_not_ge hgt⟩) hM)

end PerKeyShared

end

end Computational.Proofs.E2E.SessionAuthMultiRealCore
