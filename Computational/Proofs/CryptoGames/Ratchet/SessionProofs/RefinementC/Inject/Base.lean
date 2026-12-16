/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliverInject
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Coupling
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Recv
import Computational.Proofs.CryptoGames.SM.Theorem8.Lemma11Aux

/-!
# Inject step: shared combinators and early rejects

Shared invariant, non-stopping step, receive-panic, `KeptInv` preservation, and early-reject
`CloseByStateCK` combinators for `closeByStateCK_inject_step`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open CryptoGames.Ratchet.LibsignalSimC
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC] {ℓ : ℕ}

local macro "BV256" : term => `(BitVec 256)
local macro "Bytes" : term => `(List (BitVec 8))
local notation "PubPlain" => LibsignalMsgPublicPart × Plain ℓ
local notation "F8GS" => SM.GameState (Fig8St Pt) PubPlain (Fig8C Pt)
local notation "GGS" => SM.GameState (GhostState PQ) (Plain ℓ) Bytes
local notation "SStC" => LibsignalToModularSchemeSimState PQ Pt ℓ
local notation:max "fUpd" => Function.update

/-! ## External-caller APIs (`recvPanicsW_eq_false_of`, `keptInv_recv_accept`) -/

theorem recvPanicsW_eq_false_of (P : Params PQ PQC) (Q : Party) (w : Bytes) (s : SimState PQ Pt ℓ)
    (hlen : ¬ w.length < 9) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (hpan : P.spqr.recvPanics (s.pq Q) h.pqRatchet = false) : recvPanicsW P Q w s = false := by
  unfold recvPanicsW; simp [hlen, hparse, hpan]

private theorem skr_receive_eq {P : Params PQ PQC} {Dh : DHFun BV256 Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {s st' : Fig8St Pt} {c' : Fig8C Pt} {res : ℕ × ℕ × PubPlain}
    (hfig : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive s c' = some (st', res)) :
    s.id.sendsIn c'.1.1 = false ∧
    ((c'.1.1 = s.tcur + 1 ∧ st'.tcur = c'.1.1 ∧ ∃ v', st'.vR = fUpd s.vR c'.1.1 (some v')) ∨
      (c'.1.1 ≤ s.tcur ∧ st'.tcur = s.tcur ∧
        ∃ v v' im, s.vR c'.1.1 = some v ∧
          (lFS P.C P.codec ℓ encT idOf 25000).receive v c'.1 c'.2 = some (v', im) ∧
          st'.vR = fUpd s.vR c'.1.1 (some v'))) := by
  change SM.Construction.receive (dhScheme Dh) (rootPRNG P.C.F encPt)
    (lFS P.C P.codec ℓ encT idOf 25000) s c' = some (st', res) at hfig
  unfold SM.Construction.receive at hfig; dsimp only at hfig
  split_ifs at hfig with hcond hnew
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, not_lt] at hcond
    refine ⟨hcond.1, Or.inl ⟨hnew, ?_⟩⟩
    cases hT : c'.1.2 with
    | none => simp [hT] at hfig
    | some Tn =>
      simp only [hT, Function.update_self] at hfig
      rcases hfs : (lFS P.C P.codec ℓ encT idOf 25000).receive
          ((lFS P.C P.codec ℓ encT idOf 25000).initReceiver
            ((rootPRNG P.C.F encPt).up s.root ((dhScheme Dh).receive s.γ Tn).2).2)
          c'.1 c'.2 with _ | ⟨v', i, m⟩
      · simp [hfs] at hfig
      · simp only [hfs, Option.some.injEq, Prod.mk.injEq] at hfig; rcases hfig with ⟨rfl, _⟩
        exact ⟨rfl, v', by funext t; by_cases ht : t = c'.1.1 <;> simp [ht]⟩
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true, not_lt] at hcond
    refine ⟨hcond.1, Or.inr ⟨by omega, ?_⟩⟩
    cases hv : s.vR c'.1.1 with
    | none => simp [hv] at hfig
    | some v =>
      simp only [hv] at hfig
      cases hfs : (lFS P.C P.codec ℓ encT idOf 25000).receive v c'.1 c'.2 with
      | none => simp [hfs] at hfig
      | some vim =>
        rcases vim with ⟨v', i, m⟩
        simp only [hfs, Option.some.injEq, Prod.mk.injEq] at hfig; rcases hfig with ⟨rfl, _⟩
        exact ⟨rfl, v, v', (i, m), rfl, hfs, rfl⟩

/-- Preserves `KeptInv` when Fig. 8 accepts `c'` at `Q` and `Q`'s `kept` advances by `Kept.recv c'`. -/
theorem keptInv_recv_accept {P : Params PQ PQC} {Dh : DHFun BV256 Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
    {sC sC' : SStC} {s_fig8 s_fig8' : F8GS}
    (h : KeptInv P Dh encPt encT idOf lam sC s_fig8) (Q : Party) (hid : (s_fig8.st Q).id = Q)
    (c' : Fig8C Pt) (st' : Fig8St Pt) (res : ℕ × ℕ × PubPlain)
    (hfig : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (s_fig8.st Q) c' = some (st', res))
    (hst : s_fig8'.st = fUpd s_fig8.st Q st')
    (hkept : sC'.kept = fUpd sC.kept Q
      (Kept.recv (fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam)
        (fs := lFS P.C P.codec ℓ encT idOf 25000) c' (sC.kept Q))) :
    KeptInv P Dh encPt encT idOf lam sC' s_fig8' where
  hfull R st hst' := by
    rw [hst]; rw [hkept] at hst'
    by_cases hR : R = Q
    · subst hR; simp only [Function.update_self, Kept.recv] at hst' ⊢
      cases hfull0 : (sC.kept R).full with
      | none => simp [hfull0] at hst'
      | some st0 => have hst0 := h.hfull R st0 hfull0; subst hst0; simp [hfull0, hfig] at hst'; exact hst'.symm
    · simp only [Function.update_of_ne hR] at hst' ⊢; exact h.hfull R st hst'
  hrs R t v hfull' hrs' := by
    rw [hst]; rw [hkept] at hfull' hrs'
    by_cases hR : R = Q
    · subst hR; simp only [Function.update_self, Kept.recv] at hfull' hrs' ⊢
      cases hfull0 : (sC.kept R).full with
      | some st0 => have hst0 := h.hfull R st0 hfull0; subst hst0; simp [hfull0, hfig] at hfull'
      | none =>
        simp only [hfull0] at hrs'; obtain ⟨_, hcase⟩ := skr_receive_eq hfig
        by_cases ht : t = c'.1.1
        · subst ht; simp only [Function.update_self, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrs'
          rcases hrs' with ⟨v₀, hrs0, ⟨v', im⟩, hfs, rfl⟩
          have hvR0 := h.hrs R c'.1.1 v₀ hfull0 hrs0
          have hle : c'.1.1 ≤ (s_fig8.st R).tcur := ((h.hvR R c'.1.1).mp (by simp [hvR0])).1
          rcases hcase with ⟨hnew, _⟩ | ⟨_, _, v₁, v₁', im₁, hvR1, hfs1, hvR'⟩
          · omega
          · rw [hvR', Function.update_self]; rw [hvR0] at hvR1; cases hvR1; rw [hfs] at hfs1; cases hfs1; rfl
        · simp only [Function.update_of_ne ht] at hrs'
          have hvR0 := h.hrs R t v hfull0 hrs'
          rcases hcase with ⟨_, _, v', hvR'⟩ | ⟨_, _, _, v', _, _, _, hvR'⟩ <;>
            simp [hvR', Function.update_of_ne ht, hvR0]
    · simp only [Function.update_of_ne hR] at hfull' hrs' ⊢; exact h.hrs R t v hfull' hrs'
  hvR R t := by
    rw [hst]
    by_cases hR : R = Q
    · subst hR; simp only [Function.update_self]
      obtain ⟨hsends, hcase⟩ := skr_receive_eq hfig; rw [hid] at hsends
      rcases hcase with ⟨hnew, htcur', v', hvR'⟩ | ⟨hle, htcur', _, v', _, _, _, hvR'⟩
      · rw [hvR', htcur']
        by_cases ht : t = c'.1.1
        · subst ht; simp [hsends]
        · have hle : (t ≤ (s_fig8.st R).tcur) ↔ (t ≤ c'.1.1) := by omega
          simp [Function.update_of_ne ht, h.hvR R t, hle]
      · rw [hvR', htcur']
        by_cases ht : t = c'.1.1
        · subst ht; simp [hle, hsends]
        · simp [Function.update_of_ne ht, h.hvR R t]
    · simp only [Function.update_of_ne hR]; exact h.hvR R t

/-! ## Intra-cluster combinators (implicit context parameters) -/

section InjectBaseIntra

variable {P : Params PQ PQC} {Inv : ℕ → PQ → Prop} {Dh : DHFun BV256 Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
  {idOf : Party → IdentityKey} {lam : Pt} {qep q r r' : ℕ} {δ : ℝ≥0∞} {x₀ : BV256}
  {Q : Party} {w : Bytes} {E : StepEnvC PQ Pt ℓ (Option (RecvResult (Plain ℓ)))}
  {s_R : SM.GameState (GhostState PQ) (Plain ℓ) Bytes}
  {sC : LibsignalToModularSchemeSimState PQ Pt ℓ}
  {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
  {ec : Party → BV256} {winBefore : ℕ → Bool} {epExp : ℕ → BV256}

local macro "p9" f:term:max : term => `($f P ℓ Dh encPt encT decT idOf lam qep)
local notation "adm" => ratchetKeyAdmissible P.codec decT encT
local notation "sms" => libsignalSessionScheme P ℓ encPt lam

theorem SimInvCX.mono_r
    (h : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (hle : r' ≤ r) :
    SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r' x₀ s_R sC s_fig8 ec winBefore epExp :=
  { h with
    hsim :=
      { h.hsim with
        hamb := by have := h.hsim.hamb; omega
        hamb_strict := fun h' => by have := h.hsim.hamb_strict h'; omega
        hidx_le := fun Q => by have := h.hsim.hidx_le Q; omega
        hhon_len := by have := h.hsim.hhon_len; omega
        hpqInv := fun Q => InvB.mono hle (h.hsim.hpqInv Q) } }

theorem simRecvStops_eq_false_of {k : Option ℕ} {isDel : Bool} {st : SimState PQ Pt ℓ × F8GS}
    (h : (p9 simRecvStep) k Q w isDel 0 st |>.2.1.stopped = false) :
    (p9 simRecvStops) k Q w isDel st = false := by
  unfold simRecvStops; rw [h, Bool.and_false]

private theorem stepSimCEager_inject_of_not_stops_core {k : Option ℕ} {x : JointC PQ Pt ℓ}
    (huse' : (simRecvUsesCoin P encT decT k Q w false x.sim && !recvPanicsW P Q w x.1.base) = false)
    (hstops : (p9 simRecvStops) k Q w false x.sim = false)
    (hev : evictStopsC P encT decT k Q w false x = false) :
    (p9 stepSimCEager) k (.inl (.inr (Q, w))) x ec =
      (let res := (p9 simRecvStepCGen) false Q w false x
       updateAllEagerCoins x.1.base.mir res.2.1.base.mir (fun _ => false) ec >>= fun ec' =>
         pure (res.1, (res.2, ec'))) := by
  change (p9 stepSimCEagerInject) k Q w x ec = _
  unfold stepSimCEagerInject; simp only [huse', hev, Bool.false_eq_true, ↓reduceIte]
  change (if (p9 simRecvStops) k Q w false x.sim then _ else (p9 stepSimCNone) (.inl (.inr (Q, w))) x) >>= _ = _
  simp only [hstops, Bool.false_eq_true, ↓reduceIte]
  rw [stepSimCNone_inject_eq, (p9 simRecvStepC_eq_gen_false) Q w false x (Or.inl rfl), pure_bind]

/-- At a receive that uses no coin, does not stop, and preserves both epochs, `stepSimCEager` on an
inject query equals `pure` of `simRecvStepCGen … false` with unchanged eager coins. -/
theorem stepSimCEager_inject_of_not_stops {k : Option ℕ} {x : JointC PQ Pt ℓ}
    (hec : ValidEagerCoins x.1.base.mir ec)
    (huse : simRecvUsesCoin P encT decT k Q w false x.sim = false)
    (hstops : (p9 simRecvStops) k Q w false x.sim = false)
    {res : Option (RecvResult (Plain ℓ)) × JointC PQ Pt ℓ}
    (hres : (p9 simRecvStepCGen) false Q w false x = res)
    (hep : res.2.1.base.mir.epoch = x.1.base.mir.epoch)
    (hev : evictStopsC P encT decT k Q w false x = false := by evict_stops_tac) :
    (p9 stepSimCEager) k (.inl (.inr (Q, w))) x ec = pure (res.1, (res.2, ec)) := by
  rw [stepSimCEager_inject_of_not_stops_core (by rw [huse, Bool.false_and]) hstops hev]; dsimp only; rw [hres]
  have hA : inReceiveOnlyEpoch res.2.1.base.mir .A = inReceiveOnlyEpoch x.1.base.mir .A := by simp [inReceiveOnlyEpoch, hep]
  have hB : inReceiveOnlyEpoch res.2.1.base.mir .B = inReceiveOnlyEpoch x.1.base.mir .B := by simp [inReceiveOnlyEpoch, hep]
  rw [updateAllEagerCoins_same_inWin x.1.base.mir res.2.1.base.mir ec hA hB hec, pure_bind]

theorem recvPanicsW_eq_true_of {s : SimState PQ Pt ℓ} (hlen : ¬ w.length < 9)
    {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    (hpan : P.spqr.recvPanics (s.pq Q) h.pqRatchet = true) : recvPanicsW P Q w s = true := by
  unfold recvPanicsW; simp [hlen, hparse, haddrs, hpan]

theorem simRecvStops_of_recvPanicsW {k : Option ℕ} {isDel : Bool} {st : SimState PQ Pt ℓ × F8GS}
    (h : recvPanicsW P Q w st.1 = true) : (p9 simRecvStops) k Q w isDel st = false := by
  unfold simRecvStops; rw [h]; rfl

theorem evictStopsC_of_recvPanicsW {k : Option ℕ} {isDel : Bool} {x : JointC PQ Pt ℓ}
    (h : recvPanicsW P Q w x.1.base = true) : evictStopsC P encT decT k Q w isDel x = false := by
  unfold evictStopsC
  have hcase : evictCaseC P encT decT Q w isDel x.1.base = false := by
    unfold recvPanicsW at h; unfold evictCaseC
    by_cases hlen : w.length < 9; · simp [hlen] at h
    cases hp : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
    | none => simp [hlen, hp] at h
    | some hb =>
      rcases hb with ⟨hd, body⟩
      by_cases haddrs : addressCheckPasses hd.addresses (P.expectedAddrs Q) = true
      · have hpan : P.spqr.recvPanics (x.1.base.pq Q) hd.pqRatchet = true := by simpa [hlen, hp, haddrs] using h
        simp [hlen, hp, haddrs, hpan]
      · simp [hlen, hp, haddrs] at h
  rw [hcase, Bool.false_and]

theorem stepSimCEager_inject_of_recvPanics {k : Option ℕ} {x : JointC PQ Pt ℓ}
    (hec : ValidEagerCoins x.1.base.mir ec) (hpanW : recvPanicsW P Q w x.1.base = true)
    (hres : (p9 simRecvStepCGen) false Q w false x = (some .rejected, x)) :
    (p9 stepSimCEager) k (.inl (.inr (Q, w))) x ec = pure (some .rejected, (x, ec)) := by
  rw [stepSimCEager_inject_of_not_stops_core (by rw [hpanW, Bool.not_true, Bool.and_false])
    (simRecvStops_of_recvPanicsW hpanW) (evictStopsC_of_recvPanicsW hpanW)]
  dsimp only; rw [hres, updateAllEagerCoins_same_inWin x.1.base.mir x.1.base.mir ec rfl rfl hec, pure_bind]

/-- Libsignal `receive` returns `none` whenever `P.spqr.recvPanics` holds on the wire's SPQR ratchet payload. -/
theorem receive_eq_none_of_spqr_panic {g_in : GhostState PQ} (hparty : g_in.party = Q)
    (hw_len : ¬ w.length < 9) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (hpan : P.spqr.recvPanics g_in.session.pqRatchetState h.pqRatchet = true) (rc : BV256) :
    P.receive g_in w rc = none := by
  have htry := tryFrom_of_parse P.codec w h body hw_len hparse
  unfold Params.receive; rw [htry, hparty]; dsimp only; unfold SessionState.tryDecryptFromRecord
  by_cases hver : g_in.session.version.toNat ≠ h.messageVersion.toNat
  · rw [ite_eq_left hver]
  · rw [ite_eq_right hver]
    unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState
      SessionState.takeRatchetState SessionState.takePqRatchetState
      TripleRatchet.decrypt TripleRatchet.onRatchet zoom
    simp only [Mut.exec_bind, Mut.exec_modifyGet, Mut.exec_get, Mut.exec_set]
    cases g_in.session.remoteIdentity with
    | none => simp [Mut.exec_throw]
    | some remote =>
      dsimp only [Mut.exec_pure]
      rcases h_ens : Mut.exec (RatchetState.ensureReceiverChain P.C h.senderRatchetKey rc)
        { rootKey := g_in.session.rootKey, senderChain := g_in.session.senderChain,
          receiverChains := g_in.session.receiverChains,
          previousCounter := g_in.session.previousCounter,
          maxForwardJumps := maxForwardJumps } with ⟨r_ens, s_ens⟩
      cases r_ens with
      | error _ => simp [h_ens, Mut.exec_liftE_error]
      | ok ck =>
        rcases h_con : Mut.exec (RatchetState.consumeMessageKey P.C.F h.senderRatchetKey ck h.counter .whisper)
          s_ens with ⟨r_con, s_con⟩
        cases r_con with
        | error _ => simp [h_ens, h_con, Mut.exec_liftE_ok, Mut.exec_liftE_error]
        | ok _ => simp [h_ens, h_con, hpan, Mut.exec_liftE_ok, Mut.exec_throw, Mut.exec_liftE_error]

/-- Closes an `inject` query when the outer guard fails, returning `none` with unchanged state. -/
theorem closeByStateCK_inject_guard_fail
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (hguard : ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) || !(adm w)) = true)
    (ih : ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
      SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' sC' s_fig8' ec' winBefore' epExp' →
      CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl' ec' winBefore') :
    (p9 CloseByStateCK) q δ (.inl (.inr (Q, w))) E s_R sC s_fig8 false ec winBefore := by
  have hmeta := hinv.hsim.hmeta
  have hguard_R : (s_R.win || (s_R.inTransit Q.other w).isSome || !(s_R.safeInj 3) ||
      !((configR1OnCurve (St := GhostState PQ) (Msg := Plain ℓ) adm).injOK w)) = true := by
    rw [hmeta.hwin_R, hmeta.inTransit_R_isSome, hmeta.safeInj_R]; simpa [configR1OnCurve] using hguard
  have hstepR : stepR sms 3 qep (configR1OnCurve adm) (.inl (.inr (Q, w))) s_R = pure (none, s_R) := by
    rw [stepR_inject_eq]; simp only [hguard_R, ↓reduceIte]
  have hresC : (p9 simRecvStepCGen) false Q w false (sC, s_fig8, false) = (none, (sC, s_fig8, false)) := by
    unfold simRecvStepCGen; simp [hmeta.hstop, hmeta.hwin_mir, hguard]
  have hstep : ∀ k, (p9 stepSimCEager) k (.inl (.inr (Q, w))) (sC, s_fig8, false) ec =
      pure (none, ((sC, s_fig8, false), ec)) := fun k =>
    stepSimCEager_inject_of_not_stops hinv.hsim.hec
      (by unfold simRecvUsesCoin; simp [JointC.sim]; intro _ _ hit hs had; simp [hit, hs, had] at hguard)
      (simRecvStops_eq_false_of (by unfold simRecvStep; simp [JointC.sim, hmeta.hstop, hmeta.hwin_mir, hguard]))
      hresC rfl ((p9 evictStopsC_of_res_amb) false k Q w false _ _ hresC rfl)
  exact (p9 closeByStateCK_inr_same_amb_pure) q δ (.inl (.inr (Q, w))) E s_R s_R sC sC s_fig8 s_fig8
    false false ec ec winBefore none
    (stepR_inject_configD0_eq_configR1OnCurve P ℓ encPt lam adm qep Q w s_R (Or.inl hguard_R))
    hstepR (hstep none) (fun idx _ => hstep (some idx)) rfl le_rfl
    (ih none s_R sC s_fig8 false ec winBefore epExp (hinv.mono_r (Nat.sub_le r 1)))

theorem closeByStateCK_inject_reject_of_step
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (hguard : ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) || !(adm w)) = false)
    (hrcv : ∀ rc, P.receive (s_R.st Q) w rc = none)
    (hstep : ∀ k, (p9 stepSimCEager) k (.inl (.inr (Q, w))) (sC, s_fig8, false) ec =
      pure (some .rejected, ((sC, s_fig8, false), ec)))
    (ih : ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
      SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' sC' s_fig8' ec' winBefore' epExp' →
      CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl' ec' winBefore') :
    (p9 CloseByStateCK) q δ (.inl (.inr (Q, w))) E s_R sC s_fig8 false ec winBefore := by
  have hmeta := hinv.hsim.hmeta
  have hguard_R : (s_R.win || (s_R.inTransit Q.other w).isSome || !(s_R.safeInj 3) ||
      !((configR1OnCurve (St := GhostState PQ) (Msg := Plain ℓ) adm).injOK w)) = false := by
    rw [hmeta.hwin_R, hmeta.inTransit_R_isSome, hmeta.safeInj_R]; simpa [configR1OnCurve] using hguard
  have hstepR : stepR sms 3 qep (configR1OnCurve adm) (.inl (.inr (Q, w))) s_R =
      (($ᵗ BV256 : ProbComp BV256) >>= fun _ => pure (some .rejected, s_R)) := by
    rw [stepR_inject_eq]; simp only [hguard_R, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext rc
    have hrcv_R : (sms).receive (s_R.st Q) w rc = none := by
      unfold libsignalSessionScheme; dsimp only; rw [hrcv rc]; rfl
    unfold injectRPure; simp only [hguard_R, Bool.false_eq_true, ↓reduceIte, hrcv_R]
  exact (p9 closeByStateCK_inr_const_rc_same_amb) q δ (.inl (.inr (Q, w))) E s_R s_R sC sC s_fig8 s_fig8
    false false ec ec winBefore (some .rejected)
    (stepR_inject_configD0_eq_configR1OnCurve P ℓ encPt lam adm qep Q w s_R
      (Or.inr fun rc _ _ _ _ h => by unfold libsignalSessionScheme at h; dsimp only at h; rw [hrcv rc] at h; cases h))
    hstepR (hstep none) (fun idx _ => hstep (some idx)) rfl le_rfl
    (ih (some .rejected) s_R sC s_fig8 false ec winBefore epExp (hinv.mono_r (Nat.sub_le r 1)))

/-- Closes an `inject` query when libsignal rejects for every receive coin and the C receive
rejects without modifying state. -/
theorem closeByStateCK_inject_reject_same
    (hinv : SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (hguard : ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) || !(adm w)) = false)
    (hrcv : ∀ rc, P.receive (s_R.st Q) w rc = none)
    (huse : ∀ k, simRecvUsesCoin P encT decT k Q w false (sC.base, s_fig8) = false)
    (hres : ∀ k, (p9 simRecvStep) k Q w false 0 (sC.base, s_fig8) = (some .rejected, (sC.base, s_fig8)))
    (hresC : (p9 simRecvStepCGen) false Q w false (sC, s_fig8, false) = (some .rejected, (sC, s_fig8, false)))
    (ih : ∀ ans s_R' sC' s_fig8' fl' ec' winBefore' epExp',
      SimInvCX P Inv ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' sC' s_fig8' ec' winBefore' epExp' →
      CloseByPostK P ℓ Dh encPt qep q δ E ans s_R' sC' s_fig8' fl' ec' winBefore') :
    (p9 CloseByStateCK) q δ (.inl (.inr (Q, w))) E s_R sC s_fig8 false ec winBefore :=
  closeByStateCK_inject_reject_of_step hinv hguard hrcv
    (fun k => stepSimCEager_inject_of_not_stops hinv.hsim.hec (huse k)
      (simRecvStops_eq_false_of (by dsimp only [JointC.sim]; rw [hres k]; exact hinv.hsim.hmeta.hstop))
      hresC rfl ((p9 evictStopsC_of_res_amb) false k Q w false _ _ hresC rfl))
    ih

end InjectBaseIntra

end CryptoGames.LibsignalSM.Proofs.Refinement
