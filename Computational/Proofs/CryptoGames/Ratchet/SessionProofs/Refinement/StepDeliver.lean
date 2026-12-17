/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepBase
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins

/-!
# Per-query `CloseByState` step lemma for `deliver`

**Checked by Lean.** No theorem of `Computational/Theorems/` unfolds a definition of this file, and
Lean's kernel checks every proof in it: you do not need to read it to trust those theorems.

Proves `closeByState_deliver_step`, preserving `CloseByState` across `deliver` queries under
`SimInv`.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC] {ℓ : ℕ}

/-! ## Public helper lemmas for `deliver` and `SimInv` -/

theorem simInv_mono_r (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (qep q r₁ r₂ : ℕ)
    (hr : r₁ ≤ r₂) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (s : SimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInv P ℓ Dh encPt encT qep q r₂ x₀ s_R s s_fig8 ec winBefore epExp) :
    SimInv P ℓ Dh encPt encT qep q r₁ x₀ s_R s s_fig8 ec winBefore epExp :=
  { hinv with
    hamb := by have := hinv.hamb; omega
    hamb_strict := fun h => by have := hinv.hamb_strict h; omega
    hidx_le := fun Q => by have := hinv.hidx_le Q; omega
    hhon_len := by have := hinv.hhon_len; omega }

theorem expectedGhost_congr_other (P : Params PQ PQC) {ℓ : ℕ}
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (spkKey : PublicKey)
    (s₁ s₂ : SimState PQ Pt ℓ) (R : Party) (st : Fig8St Pt) (c_eager : BitVec 256)
    (hep : s₁.mir.epoch R = s₂.mir.epoch R)
    (hidx : s₁.mir.idx R = s₂.mir.idx R)
    (hpq : s₁.pq R = s₂.pq R)
    (hpn : s₁.pn R = s₂.pn R)
    (hunack : (R == Party.A && s₁.unackA) = (R == Party.A && s₂.unackA))
    (hchains : s₁.chains R = s₂.chains R) :
    expectedGhost P Dh encPt spkKey s₁ R st c_eager =
      expectedGhost P Dh encPt spkKey s₂ R st c_eager := by
  have hinw : inReceiveOnlyEpoch s₁.mir R = inReceiveOnlyEpoch s₂.mir R := by
    simp [inReceiveOnlyEpoch, hep]
  have hres : (resolveSim spkKey s₁).chains R = (resolveSim spkKey s₂).chains R := by
    unfold resolveSim resolveSpkChains; dsimp only; cases R <;> simp [hchains]
  have htg : toGhost P (resolveSim spkKey s₁) R st = toGhost P (resolveSim spkKey s₂) R st := by
    unfold toGhost; simp only [resolveSim_mir, resolveSim_pq, resolveSim_pn, resolveSim_unackA,
      hep, hpq, hpn, hunack, hres]
  unfold expectedGhost; dsimp only; rw [hinw, htg, hidx]

theorem senderOf_eq_of_sendsIn {Q : Party} {t : ℕ} (h : Q.sendsIn t = true) :
    Party.senderOf t = Q := by
  cases Q <;> simp [Party.sendsIn, Party.senderOf] at h ⊢ <;> omega

theorem resolveSim_chains_map_epoch (spkKey : PublicKey) (s : SimState PQ Pt ℓ) (Q : Party) :
    ((resolveSim spkKey s).chains Q).map (·.epoch) = (s.chains Q).map (·.epoch) := by
  unfold resolveSim resolveSpkChains; dsimp only
  cases Q with
  | B => rfl
  | A =>
    simp only [beq_self_eq_true, ↓reduceIte, List.map_map]
    exact List.map_congr_left fun g _ => by dsimp only [Function.comp_apply]; split <;> rfl

theorem resolveSim_findIdx_eq_of_ne (spkKey : PublicKey) (s : SimState PQ Pt ℓ)
    (Q : Party) (srk : PublicKey) (hne : srk ≠ spkKey) :
    ((resolveSim spkKey s).chains Q).findIdx? (fun g => g.key == some srk) =
      (s.chains Q).findIdx? (fun g => g.key == some srk) := by
  unfold resolveSim resolveSpkChains; dsimp only
  cases Q with
  | B => rfl
  | A =>
    simp only [beq_self_eq_true, ↓reduceIte, List.findIdx?_map]
    refine congrArg (List.findIdx? · (s.chains .A)) (funext fun g => ?_)
    dsimp only [Function.comp_apply]
    cases hk : g.key with
    | none => simp [Option.isNone, beq_iff_eq, hne.symm]
    | some k => simp [Option.isNone, hk]

theorem resolveSim_pushChain_of_key_some (spkKey : PublicKey) (s : SimState PQ Pt ℓ)
    (Q : Party) (g_new : GhostChain) (srk : PublicKey) (hg_key : g_new.key = some srk)
    (mir' : SM.GameState Unit (Plain ℓ) (List (BitVec 8)))
    (pq' : Party → PQ) (unackA' : Bool) (amb' : ℕ) :
    resolveSim spkKey
      { s with
        mir := mir',
        pq := pq',
        unackA := unackA',
        chains := Function.update s.chains Q (pushChain (s.chains Q) g_new),
        amb := amb' } =
    { resolveSim spkKey s with
      mir := mir',
      pq := pq',
      unackA := unackA',
      chains := Function.update (resolveSim spkKey s).chains Q
        (pushChain ((resolveSim spkKey s).chains Q) g_new),
      amb := amb' } := by
  unfold resolveSim resolveSpkChains; dsimp only; congr 1; funext R
  cases Q <;> cases R <;>
    simp [Function.update_self, Function.update_of_ne (by decide : Party.A ≠ Party.B),
      Function.update_of_ne (by decide : Party.B ≠ Party.A),
      pushChain_eq_drop_append, List.map_append, List.map_drop, hg_key]

theorem stepR_deliver_D0_eq_R1Inj (P : Params PQ PQC) (ℓ : ℕ)
    (encPt : Pt → List (BitVec 8)) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (lam : Pt) (qep : ℕ) (Q : Party) (w : List (BitVec 8))
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))) :
    stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configEpoch0Distinguisher (ratchetKeyAdmissible P.codec decT encT))
        (.inl (.inl (.inr (Q, w)))) s_R =
      stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT))
        (.inl (.inl (.inr (Q, w)))) s_R :=
  rfl

theorem accept_epoch_eq_of_le {St Msg C : Type} (s : SM.GameState St Msg C)
    (Q : Party) (st' : St) (pos : SM.Pos) (hle : pos.epoch ≤ s.epoch Q) :
    (s.accept Q st' pos).epoch = s.epoch := by
  funext R; unfold SM.GameState.accept SM.GameState.delete; dsimp only
  by_cases hR : R = Q
  · subst hR; simp [Function.update_self, Nat.max_eq_left hle]
  · simp [Function.update_of_ne hR]

theorem HonestEntryInv.congr_epExp {P : Params PQ PQC} {Dh : DHFun (BitVec 256) Pt}
    {encT : Pt → PublicKey} {epExp epExp' : ℕ → BitVec 256}
    {wc : List (BitVec 8) × Fig8C Pt}
    (h : HonestEntryInv P Dh encT epExp wc)
    (heq : epExp' wc.2.1.1 = epExp wc.2.1.1) :
    HonestEntryInv P Dh encT epExp' wc := by
  unfold HonestEntryInv at h ⊢; dsimp only at h ⊢; rwa [heq]

theorem inTransit_fig8_pos_epoch_eq {ℓ : ℕ}
    {s : SimState PQ Pt ℓ}
    {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    (htrans_hon : ∀ rec_f ∈ s_fig8.trans,
      (LibsignalSim.toWire rec_f.ct, rec_f.ct) ∈ s.honest ∧
      rec_f.pos.sender = Party.senderOf rec_f.ct.1.1 ∧
      rec_f.pos.epoch = rec_f.ct.1.1 ∧
      rec_f.pos.idx = rec_f.ct.2.1)
    {P_sender : Party} {c : Fig8C Pt} {r_fig8 : SM.Record (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    (hr : s_fig8.inTransit P_sender c = some r_fig8) :
    r_fig8.pos.epoch = c.1.1 := by
  have hmem := List.mem_of_find?_eq_some hr
  have hpred := List.find?_some hr
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpred
  rw [(htrans_hon r_fig8 hmem).2.2.1, hpred.2]

theorem stepR_deliver_R1Inj_none (P : Params PQ PQC) (ℓ : ℕ)
    (encPt : Pt → List (BitVec 8)) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (lam : Pt) (qep : ℕ) (Q : Party) (w : List (BitVec 8))
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (hwin : s_R.win = false) (htr : s_R.inTransit Q.other w = none) :
    stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT))
        (.inl (.inl (.inr (Q, w)))) s_R =
      pure (none, s_R) := by
  rw [stepR_deliver_eq]; simp [hwin, htr]

theorem stepR_deliver_R1Inj_some (P : Params PQ PQC) (ℓ : ℕ)
    (encPt : Pt → List (BitVec 8)) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (lam : Pt) (qep : ℕ) (Q : Party) (w : List (BitVec 8))
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (r_R : SM.Record (Plain ℓ) (List (BitVec 8)))
    (hwin : s_R.win = false) (htr : s_R.inTransit Q.other w = some r_R) :
    stepR (libsignalSessionScheme P ℓ encPt lam) 3 qep (configR1OnCurve (ratchetKeyAdmissible P.codec decT encT))
        (.inl (.inl (.inr (Q, w)))) s_R =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
        match P.receive (s_R.st Q) w rc with
        | none => pure (some .rejected, s_R)
        | some (st', t', i', m_raw) =>
          pure (some (.accepted t' i' (if s_R.chall.contains r_R.pos then none else some (padOrTruncatePlain ℓ m_raw))),
            s_R.accept Q st' r_R.pos)) := by
  rw [stepR_deliver_eq]
  simp only [hwin, htr, Option.isNone_some, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  congr 1; funext rc
  unfold deliverRPure libsignalSessionScheme configR1OnCurve; dsimp only
  simp only [hwin, Bool.false_eq_true, ↓reduceIte, htr, Bool.false_and]
  cases P.receive (s_R.st Q) w rc with
  | none => rfl
  | some v => rcases v with ⟨st', t', i', m_raw⟩; rfl

theorem inWin_eq_false_of_senderOf_succ {ℓ : ℕ}
    (mir : SM.GameState Unit (Plain ℓ) (List (BitVec 8))) (Q : Party)
    (h : Party.senderOf (mir.epoch Q + 1) = Q.other) :
    inReceiveOnlyEpoch mir Q = false ∧ Q.sendsIn (mir.epoch Q + 1) = false := by
  cases Q <;> simp [inReceiveOnlyEpoch, Party.sendsIn, Party.senderOf, Party.other] at h ⊢ <;> omega

theorem simRecvUsesCoin_of_honestC_some (P : Params PQ PQC) {ℓ : ℕ}
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (k : Option ℕ)
    (Q : Party) (w : List (BitVec 8)) (isDel : Bool)
    (st : SimState PQ Pt ℓ × SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (c : Fig8C Pt)
    (hhonC : (st.1.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) = some c)
    (hsender : Party.senderOf c.1.1 = Q.other) :
    simRecvUsesCoin P encT decT k Q w isDel st = false := by
  unfold simRecvUsesCoin; dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · cases (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
            | none => rfl
            | some hp =>
              rcases hp with ⟨h, _⟩; dsimp only
              split
              · rfl
              · cases P.spqr.recv (st.1.pq Q) h.pqRatchet with
                | error _ => rfl
                | ok _ =>
                  dsimp only; rw [hhonC]
                  cases (st.1.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
                  | some _ => rfl
                  | none =>
                    dsimp only [Option.map]
                    by_cases hne : c.1.1 ≠ st.1.mir.epoch Q + 1
                    · simp [hne]
                    · have heq : c.1.1 = st.1.mir.epoch Q + 1 := by omega
                      have hinw_f := (inWin_eq_false_of_senderOf_succ st.1.mir Q (heq ▸ hsender)).1
                      simp only [heq, ne_eq, not_true_eq_false, decide_false, beq_iff_eq,
                        Option.some.injEq, Bool.false_eq_true, ↓reduceIte, hinw_f, Bool.not_false]
                      split
                      · rfl
                      · split <;> rfl

theorem g_init_rejects_eq (srk : Option PublicKey) (t i : ℕ) (hi1 : 1 ≤ i) (hi32 : i < 2 ^ 32) :
    (⟨srk, t, 0, []⟩ : GhostChain).rejects i = decide (25000 < i - 1) := by
  unfold GhostChain.rejects
  have h1 : ¬ i = 0 := by omega
  have h2 : ¬ 4294967296 ≤ i := by omega
  have h3 : ¬ i ≤ 0 := by omega
  simp [h1, h2, h3]

def deliverBadCoin {ℓ : ℕ} (P : Params PQ PQC) (encPt : Pt → List (BitVec 8))
    (Dh : DHFun (BitVec 256) Pt) (s : SimState PQ Pt ℓ) (epExp : ℕ → BitVec 256)
    (Q : Party) (rk : Ratchet.RootKey) (curCkaMsg : Pt) (rc : BitVec 256) : Bool :=
  let L := s.honest.map (fun wc => (wc.1, some wc.2.2.2.2, epExp wc.2.1.1))
  let pts := (List.range (s.mir.epoch Q + 2)).map (fun e => Dh.dh (epExp e) Dh.base)
  spurBadList P encPt Dh Q rk curCkaMsg L rc || decide (Dh.dh rc Dh.base ∈ pts)

theorem deliverBadCoin_prob_le {ℓ : ℕ} (P : Params PQ PQC) (encPt : Pt → List (BitVec 8))
    (Dh : DHFun (BitVec 256) Pt) (δ : ℝ≥0∞)
    (hδ : ∀ R : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = R} ≤ δ)
    (s : SimState PQ Pt ℓ) (epExp : ℕ → BitVec 256)
    (Q : Party) (rk : Ratchet.RootKey) (curCkaMsg : Pt) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))]
      {rc | deliverBadCoin P encPt Dh s epExp Q rk curCkaMsg rc = true} ≤
      (s.honest.length : ℝ≥0∞) * spurUnit P.C.F encPt Dh +
        ((s.mir.epoch Q + 2 : ℕ) : ℝ≥0∞) * δ := by
  simpa [deliverBadCoin] using badCoin_prob_le P encPt Dh δ hδ Q rk curCkaMsg
    (s.honest.map (fun wc => (wc.1, some wc.2.2.2.2, epExp wc.2.1.1)))
    ((List.range (s.mir.epoch Q + 2)).map (fun e => Dh.dh (epExp e) Dh.base))

theorem deliverBadCoin_eq_false {ℓ : ℕ} (P : Params PQ PQC) (encPt : Pt → List (BitVec 8))
    (Dh : DHFun (BitVec 256) Pt) (s : SimState PQ Pt ℓ) (epExp : ℕ → BitVec 256)
    (Q : Party) (rk : Ratchet.RootKey) (curCkaMsg : Pt) (rc : BitVec 256)
    (h : deliverBadCoin P encPt Dh s epExp Q rk curCkaMsg rc = false) :
    (∀ wc ∈ s.honest,
      spurBadSingle P encPt Dh Q rk curCkaMsg wc.1 wc.2.2.2.2 (epExp wc.2.1.1) rc = false) ∧
    (∀ e ≤ s.mir.epoch Q + 1, Dh.dh rc Dh.base ≠ Dh.dh (epExp e) Dh.base) := by
  unfold deliverBadCoin spurBadList at h
  simp only [Bool.or_eq_false_iff, List.any_eq_false, List.mem_map, decide_eq_false_iff_not,
    List.mem_range] at h
  exact ⟨fun wc hwc => Bool.eq_false_iff.mpr (h.1 _ ⟨wc, hwc, rfl⟩),
    fun e he hdh => h.2 ⟨e, by omega, hdh.symm⟩⟩

theorem bitVec_pred_eq_of_lt (n : ℕ) (hn : n < 2 ^ 32) :
    (if BitVec.ofNat 32 n = 0 then (0 : BitVec 32) else BitVec.ofNat 32 n - 1) =
      BitVec.ofNat 32 (n - 1) :=
  pn_new_eq_ofNat_sub_one n hn

/-! ## Internal context, combinators, and `SimInv` step lemmas for `deliver` -/

private structure DelCtx (Pt PQ PQC : Type) (ℓ : ℕ) where
  P : Params PQ PQC
  Dh : DHFun (BitVec 256) Pt
  encPt : Pt → List (BitVec 8)
  encT : Pt → PublicKey
  decT : PublicKey → Option Pt
  idOf : Party → IdentityKey
  lam : Pt
  qep : ℕ
  q : ℕ
  δ : ℝ≥0∞

private abbrev DelCtx.sess (c : DelCtx Pt PQ PQC ℓ) := libsignalSessionScheme c.P ℓ c.encPt c.lam
private abbrev DelCtx.cfgR1 (c : DelCtx Pt PQ PQC ℓ) :=
  configR1OnCurve (St := GhostState PQ) (Msg := Plain ℓ)
    (ratchetKeyAdmissible c.P.codec c.decT c.encT)
private abbrev DelCtx.sm (c : DelCtx Pt PQ PQC ℓ) :=
  lFig8 c.Dh c.encPt c.P.C c.P.codec ℓ c.encT c.idOf 25000 c.lam
private abbrev DelCtx.spk (c : DelCtx Pt PQ PQC ℓ) (x₀ : BitVec 256) :=
  c.encT (c.Dh.dh x₀ c.Dh.base)

private abbrev DelCtx.stpR (c : DelCtx Pt PQ PQC ℓ)
    (q_sm : (SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))).Domain)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))) :=
  stepR c.sess 3 c.qep c.cfgR1 q_sm s_R

private abbrev DelCtx.stpSim (c : DelCtx Pt PQ PQC ℓ) (k : Option ℕ)
    (q_sm : (SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))).Domain)
    (st : SimState PQ Pt ℓ × SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) :=
  stepSimEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k q_sm st ec

private abbrev DelCtx.Close (c : DelCtx Pt PQ PQC ℓ) {α : Type} (post : α → Bool)
    (comp : SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) α)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (s : SimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) :=
  CloseByState c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep c.q c.δ
    post comp s_R s s_fig8 ec winBefore

private abbrev DelCtx.Inv (c : DelCtx Pt PQ PQC ℓ) (r : ℕ) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (s : SimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256) :=
  SimInv c.P ℓ c.Dh c.encPt c.encT c.qep c.q r x₀ s_R s s_fig8 ec winBefore epExp

private theorem party_ne_other (Q : Party) : Q.other ≠ Q := by cases Q <;> decide

private theorem party_eq_other_of_ne {Q R : Party} (h : R ≠ Q) : R = Q.other := by
  cases Q <;> cases R <;> first | contradiction | rfl

private theorem evalDist_bind_const_pure {α β : Type} [SampleableType α] (v : β)
    (G : β → ProbComp Bool) :
    𝒟[(($ᵗ α : ProbComp α) >>= fun _ => pure v) >>= G] = 𝒟[G v] := by
  simp only [bind_assoc, pure_bind, OracleComp.evalDist_bind_const]

private theorem list_modify_eq_set_of_getElem? {α : Type} (L : List α) (ci : ℕ) (x : α) (f : α → α)
    (h : L[ci]? = some x) : L.modify ci f = L.set ci (f x) := by
  induction L generalizing ci with
  | nil => simp at h
  | cons a as ih =>
    cases ci with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
    | succ ci => simp only [List.getElem?_cons_succ] at h; simp [ih ci h]

private theorem delClose_same_pure {α : Type} (c : DelCtx Pt PQ PQC ℓ) (post : α → Bool)
    (Q : Party) (w : List (BitVec 8))
    (cont : Option (RecvResult (Plain ℓ)) →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) α)
    (s_R s_R' : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (s s' : SimState PQ Pt ℓ)
    (s_fig8 s_fig8' : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec ec' : Party → BitVec 256) (winBefore : ℕ → Bool)
    (ans : Option (RecvResult (Plain ℓ)))
    (hstepR : ∀ G : _ → ProbComp Bool, 𝒟[c.stpR (.inl (.inl (.inr (Q, w)))) s_R >>= G] = 𝒟[G (ans, s_R')])
    (hstepSim : ∀ k, c.stpSim k (.inl (.inl (.inr (Q, w)))) (s, s_fig8) ec = pure (ans, ((s', s_fig8'), ec')))
    (hamb : s'.amb = s.amb) (hrem : remWin c.qep s'.mir ≤ remWin c.qep s.mir)
    (hcont : c.Close post (cont ans) s_R' s' s_fig8' ec' winBefore) :
    c.Close post
      (liftM (OracleSpec.query (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)))
        (.inr (.inl (.inl (.inr (Q, w)))))) >>= cont) s_R s s_fig8 ec winBefore := by
  unfold DelCtx.Close CloseByState
  refine closeByRefines_congr_all ?_ ?_ ?_ ?_
    (closeByRefines_mono_d (stepSlack_mono c.P c.encPt c.Dh c.q c.qep c.δ hrem) hcont)
  · simp only [runRCont_inr_bind, bind_assoc]; exact hstepR _
  · simp only [runSimEager_inr_bind, hstepSim none, pure_bind]
  · intro idx _; unfold runWinAt
    cases idx with
    | zero => simp only [runSimEager_inr_bind, hstepSim none, pure_bind]
    | succ j =>
      dsimp only; rw [hamb]; split
      · rfl
      · simp only [runSimEager_inr_bind, hstepSim (some j), pure_bind]
  · simp only [runRCont_inr_bind, bind_assoc]; exact hstepR _

private theorem delClose_rej_maybeAmb {α : Type} (c : DelCtx Pt PQ PQC ℓ) (post : α → Bool)
    (spkAmb : Bool) (Q : Party) (w : List (BitVec 8))
    (cont : Option (RecvResult (Plain ℓ)) →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) α)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (r_R : SM.Record (Plain ℓ) (List (BitVec 8)))
    (s : SimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool)
    (hwin_R : s_R.win = false) (hr_R : s_R.inTransit Q.other w = some r_R)
    (hnone_R : ∀ rc, c.P.receive (s_R.st Q) w rc = none)
    (hwinBefore : ∀ j < s.amb, winBefore j = false)
    (hamb_hyp : spkAmb = true →
      (simRecvStepEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
        (some s.amb) Q w true (s, s_fig8) ec).2.1.stopped = true ∧
      (simRecvStepEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
        (some s.amb) Q w true (s, s_fig8) ec).2.2.win = false)
    (hstepSim : ∀ k, (spkAmb && (k == some s.amb)) = false →
      c.stpSim k (.inl (.inl (.inr (Q, w)))) (s, s_fig8) ec =
        pure (some .rejected, (({ s with amb := if spkAmb then s.amb + 1 else s.amb }, s_fig8), ec)))
    (hcont : ∀ wb', (∀ j < (if spkAmb then s.amb + 1 else s.amb), wb' j = false) →
      (spkAmb = false → wb' = winBefore) →
      c.Close post (cont (some .rejected)) s_R
        { s with amb := if spkAmb then s.amb + 1 else s.amb } s_fig8 ec wb') :
    c.Close post
      (liftM (OracleSpec.query (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)))
        (.inr (.inl (.inl (.inr (Q, w)))))) >>= cont) s_R s s_fig8 ec winBefore := by
  have hstepR : ∀ G : _ → ProbComp Bool,
      𝒟[c.stpR (.inl (.inl (.inr (Q, w)))) s_R >>= G] = 𝒟[G (some .rejected, s_R)] := fun G => by
    dsimp only [DelCtx.stpR, DelCtx.sess, DelCtx.cfgR1]
    rw [stepR_deliver_R1Inj_some c.P ℓ c.encPt c.decT c.encT c.lam c.qep Q w s_R r_R hwin_R hr_R]
    simp only [hnone_R, evalDist_bind_const_pure]
  cases spkAmb with
  | false =>
    exact delClose_same_pure c post Q w cont s_R s_R s s s_fig8 s_fig8 ec ec winBefore
      (some .rejected) hstepR (fun k => hstepSim k rfl) rfl le_rfl (hcont winBefore hwinBefore (fun _ => rfl))
  | true =>
    rcases hamb_hyp rfl with ⟨hstop0, hw0_f⟩
    let w0 := (simRecvStepEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
      (some s.amb) Q w true (s, s_fig8) ec).2.2.win
    let wb' : ℕ → Bool := fun j => if j = s.amb then w0 else winBefore j
    have hwb' : ∀ j < s.amb + 1, wb' j = false := fun j hj => by
      dsimp only [wb', w0]; by_cases h : j = s.amb
      · simp [h, hw0_f]
      · simp [h, hwinBefore j (by omega)]
    have hsim0 := hstepSim none rfl
    unfold DelCtx.Close CloseByState
    refine closeByRefines_congr_all ?_ ?_ ?_ ?_ (hcont wb' hwb' (fun h => Bool.noConfusion h))
    · simp only [runRCont_inr_bind, bind_assoc]; exact hstepR _
    · simp only [runSimEager_inr_bind, hsim0, pure_bind]
    · intro idx _
      exact evalDist_runWinAt_inr_deliver_amb c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
        Q w cont (s, s_fig8) ec hstop0 hsim0 winBefore idx
    · simp only [runRCont_inr_bind, bind_assoc]; exact hstepR _

private theorem delClose_badCoin_maybeAmb {α : Type} (c : DelCtx Pt PQ PQC ℓ)
    (d₁ : ℝ≥0∞) (r_win' : ℕ) (post : α → Bool) (spkAmb : Bool) (Q : Party) (w : List (BitVec 8))
    (cont : Option (RecvResult (Plain ℓ)) →
      SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) α)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (s : SimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool)
    (hwinBefore : ∀ j < s.amb, winBefore j = false)
    (bad : BitVec 256 → Bool)
    (hbad : 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | bad x = true} ≤ d₁)
    (hslack : d₁ + stepSlack c.P c.encPt c.Dh c.q c.qep c.δ r_win' ≤
      stepSlack c.P c.encPt c.Dh c.q c.qep c.δ (remWin c.qep s.mir))
    (fR : BitVec 256 → Option (RecvResult (Plain ℓ)) ×
      SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (fS : BitVec 256 → Option (RecvResult (Plain ℓ)) ×
      ((SimState PQ Pt ℓ × SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) ×
        (Party → BitVec 256)))
    (hans : ∀ x, (fR x).1 = (fS x).1)
    (hstepR : c.stpR (.inl (.inl (.inr (Q, w)))) s_R =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x => pure (fR x)))
    (hamb_hyp : spkAmb = true →
      (simRecvStepEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
        (some s.amb) Q w true (s, s_fig8) ec).2.1.stopped = true ∧
      (simRecvStepEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
        (some s.amb) Q w true (s, s_fig8) ec).2.2.win = false)
    (hstepSim : ∀ k, (spkAmb && (k == some s.amb)) = false →
      c.stpSim k (.inl (.inl (.inr (Q, w)))) (s, s_fig8) ec =
        (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x => pure (fS x)))
    (hamb : ∀ x, (fS x).2.1.1.amb = if spkAmb then s.amb + 1 else s.amb)
    (hrem : ∀ x, bad x = false → remWin c.qep (fS x).2.1.1.mir ≤ r_win')
    (hcont : ∀ (wb' : ℕ → Bool), (∀ j < (if spkAmb then s.amb + 1 else s.amb), wb' j = false) →
      ∀ x, bad x = false → c.Close post (cont (fS x).1) (fR x).2 (fS x).2.1.1 (fS x).2.1.2 (fS x).2.2 wb') :
    c.Close post
      (liftM (OracleSpec.query (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)))
        (.inr (.inl (.inl (.inr (Q, w)))))) >>= cont) s_R s s_fig8 ec winBefore := by
  have hsim0 := hstepSim none (Bool.and_false spkAmb)
  dsimp only [DelCtx.stpR, DelCtx.sess, DelCtx.cfgR1] at hstepR
  let wb' : ℕ → Bool := if spkAmb then
    let w0 := (simRecvStepEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
      (some s.amb) Q w true (s, s_fig8) ec).2.2.win
    fun j => if j = s.amb then w0 else winBefore j
  else winBefore
  have hwb' : ∀ j < (if spkAmb then s.amb + 1 else s.amb), wb' j = false := by
    cases spkAmb with
    | false => exact hwinBefore
    | true =>
      intro j hj; dsimp only [wb'] at hj ⊢; simp only [↓reduceIte] at hj ⊢
      by_cases h : j = s.amb
      · simp [h, (hamb_hyp rfl).2]
      · simp [h, hwinBefore j (by omega)]
  unfold DelCtx.Close CloseByState
  refine closeByRefines_congr_all ?_ ?_ ?_ ?_
    (closeByRefines_mono_d hslack
      (closeByRefines_bind_of_bad (c.q + 1) ($ᵗ BitVec 256) bad hbad
        (fun x hx => closeByRefines_mono_d (stepSlack_mono c.P c.encPt c.Dh c.q c.qep c.δ (hrem x hx))
          (hcont wb' hwb' x hx))))
  · simp only [runRCont_inr_bind, hstepR, bind_assoc, pure_bind, hans]
  · simp only [runSimEager_inr_bind, hsim0, bind_assoc, pure_bind]
  · intro idx _
    cases spkAmb with
    | false =>
      exact evalDist_runWinAt_inr_same_amb_bind c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
        (.inl (.inl (.inr (Q, w)))) cont (s, s_fig8) ec ($ᵗ BitVec 256) fS hamb
        (fun j _ => hstepSim (some j) rfl) winBefore idx
    | true =>
      exact evalDist_runWinAt_inr_deliver_amb_bind c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
        Q w cont (s, s_fig8) ec ($ᵗ BitVec 256) fS hamb (hamb_hyp rfl).1 hsim0 winBefore idx
  · simp only [runRCont_inr_bind, stepR_deliver_D0_eq_R1Inj, hstepR, bind_assoc, pure_bind, hans]

private theorem expectedGhost_eq_withEager_pair (c : DelCtx Pt PQ PQC ℓ) (spkKey : PublicKey)
    (s s' : SimState PQ Pt ℓ) (Q : Party) (st st' : Fig8St Pt) (c_eager : BitVec 256)
    (hep : s'.mir.epoch Q = s.mir.epoch Q) (hidx : s'.mir.idx Q = s.mir.idx Q)
    (hpn : s'.pn Q = s.pn Q) (hroot : st'.root = st.root) (hγ : st'.γ = st.γ) (hvS : st'.vS = st.vS) :
    ∃ rk sc pn,
      expectedGhost c.P c.Dh c.encPt spkKey s Q st c_eager =
        withEager (toGhost c.P (resolveSim spkKey s) Q st) rk sc pn ∧
      expectedGhost c.P c.Dh c.encPt spkKey s' Q st' c_eager =
        withEager (toGhost c.P (resolveSim spkKey s') Q st') rk sc pn := by
  have hinw : inReceiveOnlyEpoch s'.mir Q = inReceiveOnlyEpoch s.mir Q := by simp [inReceiveOnlyEpoch, hep]
  have hsc : (toGhost c.P (resolveSim spkKey s') Q st').session.senderChain =
      (toGhost c.P (resolveSim spkKey s) Q st).session.senderChain := by
    unfold toGhost; dsimp only; rw [hγ, hvS]
  unfold expectedGhost; dsimp only; rw [hinw, hroot, hγ, hidx]
  cases inReceiveOnlyEpoch s.mir Q
  · exact ⟨st.root, (toGhost c.P (resolveSim spkKey s) Q st).session.senderChain, s.pn Q, rfl, by
      unfold withEager; rw [← hsc, ← hroot, ← hpn]; rfl⟩
  · cases st.γ with
    | exp _ =>
      exact ⟨st.root, (toGhost c.P (resolveSim spkKey s) Q st).session.senderChain, s.pn Q, rfl, by
        unfold withEager; rw [← hsc, ← hroot, ← hpn]; rfl⟩
    | pub _ => exact ⟨_, _, _, rfl, rfl⟩

private theorem resolveSim_set_accept_of_key_some (spkKey : PublicKey) (s : SimState PQ Pt ℓ)
    (Q : Party) (ci : ℕ) (g : GhostChain) (srk : PublicKey) (i : ℕ) (hkey : g.key = some srk)
    (mir' : SM.GameState Unit (Plain ℓ) (List (BitVec 8))) (pq' : Party → PQ) (unackA' : Bool) :
    resolveSim spkKey
      { s with
        mir := mir', pq := pq', unackA := unackA',
        chains := Function.update s.chains Q ((s.chains Q).set ci (g.accept i)) } =
    { resolveSim spkKey s with
      mir := mir', pq := pq', unackA := unackA',
      chains := Function.update (resolveSim spkKey s).chains Q
        (((resolveSim spkKey s).chains Q).set ci (g.accept i)) } := by
  have hk : (g.accept i).key = some srk := by rw [accept_key, hkey]
  unfold resolveSim resolveSpkChains; dsimp only; congr 1; funext R
  cases Q <;> cases R <;>
    simp [Function.update_self, Function.update_of_ne (by decide : Party.A ≠ Party.B),
      Function.update_of_ne (by decide : Party.B ≠ Party.A), List.map_set, hk]

private theorem chains_nodup_epoch (c : DelCtx Pt PQ PQC ℓ) {r : ℕ} {x₀ : BitVec 256}
    {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))}
    {s : SimState PQ Pt ℓ} {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : c.Inv r x₀ s_R s s_fig8 ec winBefore epExp) (Q : Party) :
    ((s.chains Q).map (·.epoch)).Nodup := by
  cases Q with
  | A => rw [hinv.hchainsA_ep]; exact epListA_nodup _
  | B => rw [hinv.hchainsB_ep]; exact epListB_nodup _

private theorem srk_ne_spkKey_of_ge_one (c : DelCtx Pt PQ PQC ℓ) (hinj : Function.Injective c.encT)
    {r : ℕ} {x₀ : BitVec 256} {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))}
    {s : SimState PQ Pt ℓ} {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : c.Inv r x₀ s_R s s_fig8 ec winBefore epExp) {t : ℕ} (ht1 : 1 ≤ t)
    (ht_le : t ≤ max (maxActiveEp s.mir .A) (maxActiveEp s.mir .B)) :
    c.encT (c.Dh.dh (epExp t) c.Dh.base) ≠ c.spk x₀ := by
  intro heq
  have ht0 := hinv.hcoll t 0 ht_le (Nat.zero_le _) (by rw [hinv.hepExp0]; exact hinj heq)
  omega

theorem receive_evicted_expectedGhost_eq_none (P : Params PQ PQC) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (qep q : ℕ) (hinj : Function.Injective encT)
    (hX : X25519RealizesDh P.C Dh encPt encT) {r : ℕ} {x₀ : BitVec 256}
    {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))}
    {s : SimState PQ Pt ℓ} {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : SimInv P ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (Q : Party) (w : List (BitVec 8)) (cf : Fig8C Pt)
    (hc_mem : (w, cf) ∈ s.honest) (hc_sender : Party.senderOf cf.1.1 = Q.other)
    (hc_ne_succ : cf.1.1 ≠ s.mir.epoch Q + 1) (h : SignalHeader) (body : List (BitVec 8))
    (hw_len : ¬ w.length < 9)
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    (pq' : PQ) (salt : Salt) (hspqr : P.spqr.recv (s.pq Q) h.pqRatchet = .ok (pq', salt))
    (hsalt : effectiveHkdfSalt32 salt = cf.2.2.2)
    (hsrk : h.senderRatchetKey = encT (Dh.dh (epExp cf.1.1) Dh.base)) (ht1 : 1 ≤ cf.1.1)
    (hfind_none : (s.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none)
    (rc : BitVec 256) :
    P.receive (s_R.st Q) w rc = none := by
  have hM := libX25519Rel_model hX
  rcases hinv.hhon (w, cf) hc_mem with ⟨hc_hei, hc_le_M, _, hc_le_sender⟩
  have hw32 := honestEntryInv_len_lt P Dh encT epExp hc_hei
  dsimp only at hc_le_sender; rw [hc_sender] at hc_le_sender
  have hadj := (hinv.hep_adj Q.other).2
  have hQQ : Q.other.other = Q := by cases Q <;> rfl
  rw [hQQ] at hadj
  have hc_le_epQ : cf.1.1 ≤ s.mir.epoch Q := by omega
  have hnot_mem : cf.1.1 ∉ (s.chains Q).map (·.epoch) := by
    intro hm; rcases List.mem_map.mp hm with ⟨g, hg, hgep⟩
    rcases hinv.hchains_sync Q g hg with ⟨_, _, hkey, _⟩
    have hnn : g.key.isNone = false := by
      cases Q with
      | B => exact hinv.hchainsB_none g hg
      | A => rw [Bool.eq_false_iff]; intro hn; have := hinv.hchainsA.1 g hg hn; omega
    simp only [hnn, Bool.false_eq_true, ↓reduceIte, hgep, ← hsrk] at hkey
    have := List.findIdx?_eq_none_iff.mp hfind_none g hg; simp [hkey] at this
  rcases hinv.hspur Q with ⟨rk_base, T_base, hspur_inw, hspur_notinw, hspur_ev⟩
  rcases hspur_ev (w, cf) hc_mem hc_sender hc_le_epQ hnot_mem with ⟨hepQ_pos, hnot_spur⟩
  dsimp only at hnot_spur; rw [← hsalt, spurBadSingle_effSalt] at hnot_spur
  set spkKey := encT (Dh.dh x₀ Dh.base)
  set g_in := expectedGhost P Dh encPt spkKey s Q (s_fig8.st Q) (ec Q)
  rw [hinv.hst_R Q]
  have hbase : g_in.party = Q ∧
      g_in.session.sessionVersion = BitVec.ofNat 32 currentVersion.toNat ∧
      g_in.session.localIdentity = idOfP P Q ∧
      g_in.session.remoteIdentity = some (idOfP P Q.other) ∧
      g_in.session.pqRatchetState = s.pq Q ∧
      g_in.session.receiverChains = ((resolveSim spkKey s).chains Q).map (toRecvChain (s_fig8.st Q)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (unfold g_in expectedGhost; split <;> (try cases (s_fig8.st Q).γ) <;> rfl)
  rcases hbase with ⟨hparty, hver, hloc, hrem, hpq_eq, hrc_eq⟩
  have hno_none : ∀ g ∈ (resolveSim spkKey s).chains Q, g.key = none → h.senderRatchetKey ≠ dummyKey := fun g hg hgn => by
    exfalso; unfold resolveSim resolveSpkChains at hg; dsimp only at hg
    cases Q with
    | B => have := hinv.hchainsB_none g hg; simp [hgn] at this
    | A =>
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_map] at hg
      rcases hg with ⟨g₀, _, rfl⟩; cases hk : g₀.key <;> simp [hk] at hgn
  have hsrk_ne_spk : h.senderRatchetKey ≠ spkKey := fun heq => by
    have ht0 := hinv.hcoll cf.1.1 0 hc_le_M (Nat.zero_le _) (by rw [hinv.hepExp0]; exact hinj (hsrk.symm.trans heq))
    omega
  have hfind_r : g_in.session.receiverChains.findIdx? (fun ch => ch.senderRatchetKey == h.senderRatchetKey) = none := by
    rw [hrc_eq, findIdx_toRecvChain_gen _ _ _ hno_none,
      resolveSim_findIdx_eq_of_ne spkKey s Q h.senderRatchetKey hsrk_ne_spk]
    exact hfind_none
  have hy_ne0 := hM.dh_ne_zero (epExp cf.1.1) Dh.base hM.base_ne_zero
  have hrk_sc : ∃ ck idx,
      g_in.session.rootKey = (rootKdf P.C.F rk_base (encPt (Dh.dh (epExp (maxActiveEp s.mir Q)) T_base))).1 ∧
      g_in.session.senderChain = some ⟨KeyPair.generate P.C (epExp (maxActiveEp s.mir Q)), ⟨ck, idx⟩⟩ := by
    cases hinw : inReceiveOnlyEpoch s.mir Q with
    | false =>
      rcases hspur_notinw hinw with ⟨hγ, hpos_root, vS, hvS, _⟩
      rcases hpos_root hepQ_pos with ⟨hroot, _⟩
      have hg_eq : g_in = toGhost P (resolveSim spkKey s) Q (s_fig8.st Q) := by simp [g_in, expectedGhost, hinw]
      refine ⟨vS.chainKey, BitVec.ofNat 32 vS.lastIndex, ?_, ?_⟩
      · simp only [maxActiveEp, hinw, Bool.false_eq_true, ↓reduceIte, hg_eq]; exact hroot
      · simp only [maxActiveEp, hinw, Bool.false_eq_true, ↓reduceIte, hg_eq]; unfold toGhost; dsimp only; rw [hγ, hvS]; rfl
    | true =>
      rcases hspur_inw hinw with ⟨hroot, hγ, _, hepExp_ec⟩
      have hg_eq : g_in = withEager (toGhost P (resolveSim spkKey s) Q (s_fig8.st Q))
          ((rootPRNG P.C.F encPt).up rk_base (Dh.dh (ec Q) T_base)).1
          (some ⟨KeyPair.generate P.C (ec Q), ⟨((rootPRNG P.C.F encPt).up rk_base (Dh.dh (ec Q) T_base)).2, 0⟩⟩)
          (BitVec.ofNat 32 (s.mir.idx Q - 1)) := by simp [g_in, expectedGhost, hinw, hγ, hroot]
      refine ⟨((rootPRNG P.C.F encPt).up rk_base (Dh.dh (ec Q) T_base)).2, 0, ?_, ?_⟩ <;>
        (simp only [maxActiveEp, hinw, ↓reduceIte, hg_eq, hepExp_ec]; rfl)
  rcases hrk_sc with ⟨ck, idx, hrk, hsc⟩
  exact receive_evicted_honest_eq_none P Dh encPt encT hX Q g_in hparty hver hloc hrem
    rk_base T_base (epExp (maxActiveEp s.mir Q)) ck idx hrk hsc w hw_len hw32 h body hparse haddrs
    pq' salt (hpq_eq.symm ▸ hspqr) hfind_r (epExp cf.1.1) hy_ne0 hsrk.symm hnot_spur rc

private theorem simInv_deliver_amb_rej (c : DelCtx Pt PQ PQC ℓ) {r : ℕ} (hr : 0 < r) {x₀ : BitVec 256}
    {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))} {s : SimState PQ Pt ℓ}
    {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore winBefore' : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : c.Inv r x₀ s_R s s_fig8 ec winBefore epExp)
    (hpos : 0 < s.mir.epoch .A ∨ 0 < s.mir.epoch .B)
    (hwb' : ∀ j < s.amb + 1, winBefore' j = false) :
    c.Inv (r - 1) x₀ s_R { s with amb := s.amb + 1 } s_fig8 ec winBefore' epExp :=
  have hlt := hinv.hamb_strict hpos
  { hinv with
    hmeta := { hinv.hmeta with hstop := hinv.hmeta.hstop }
    hwinBefore := hwb'
    hamb := by dsimp only; omega
    hamb_strict := fun _ => by dsimp only; omega
    hidx_le := fun Q => by have := hinv.hidx_le Q; dsimp only; omega
    hhon_len := by have := hinv.hhon_len; dsimp only; omega
    hst_R := fun Q => by rw [hinv.hst_R Q]; rfl }

theorem simInv_accept_knownChain (P : Params PQ PQC) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (qep q : ℕ) {r : ℕ} {x₀ : BitVec 256}
    {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))} {s : SimState PQ Pt ℓ}
    {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : SimInv P ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (Q : Party) (ci : ℕ) (g : GhostChain) (i : ℕ) (pq' : PQ)
    (hg_get : (s.chains Q)[ci]? = some g)
    (v' : RatchetReceiverState (BitVec 256) (BitVec 256))
    (hsync' : ChainSync (g.accept i) v')
    (pos : SM.Pos) (hpos_ep : pos.epoch ≤ s.mir.epoch Q) :
    let st' : Fig8St Pt := { s_fig8.st Q with vR := Function.update (s_fig8.st Q).vR g.epoch (some v') }
    let s' : SimState PQ Pt ℓ :=
      { s with
        mir := s.mir.accept Q () pos, pq := Function.update s.pq Q pq',
        unackA := s.unackA && Q != Party.A,
        chains := Function.update s.chains Q ((s.chains Q).set ci (g.accept i)) }
    SimInv P ℓ Dh encPt encT qep q (r - 1) x₀
      (s_R.accept Q (expectedGhost P Dh encPt (encT (Dh.dh x₀ Dh.base)) s' Q st' (ec Q)) pos)
      s' (s_fig8.accept Q st' pos) ec winBefore epExp := by
  intro st' s'
  have hep_eq : s'.mir.epoch = s.mir.epoch := accept_epoch_eq_of_le s.mir Q () pos hpos_ep
  have hinw_eq : ∀ R, inReceiveOnlyEpoch s'.mir R = inReceiveOnlyEpoch s.mir R := fun R => by
    simp [inReceiveOnlyEpoch, hep_eq]
  have hmax_eq : ∀ R, maxActiveEp s'.mir R = maxActiveEp s.mir R := fun R => by
    simp [maxActiveEp, hep_eq, hinw_eq]
  have hmap_ep : ∀ R, (s'.chains R).map (·.epoch) = (s.chains R).map (·.epoch) := fun R => by
    dsimp only [s']; by_cases hRQ : R = Q
    · subst hRQ; rw [Function.update_self]; exact map_epoch_set_accept _ ci g i hg_get
    · rw [Function.update_of_ne hRQ]
  have hnodup : ∀ R, ((s.chains R).map (·.epoch)).Nodup := fun R => by
    cases R with
    | A => rw [hinv.hchainsA_ep]; exact epListA_nodup _
    | B => rw [hinv.hchainsB_ep]; exact epListB_nodup _
  refine
    { hmeta := by
        have hm := hinv.hmeta.accept_preserves Q (expectedGhost P Dh encPt (encT (Dh.dh x₀ Dh.base)) s' Q st' (ec Q))
          st' pos (Function.update s.pq Q pq') s.pn (s.unackA && Q != Party.A)
          s.honest (Function.update s.chains Q ((s.chains Q).set ci (g.accept i))) s.amb
        dsimp only [s']; rwa [hinv.hmeta.hstop]
      hcomp := comp_healedBy_false_accept s.mir 3 Q () pos hinv.hcomp
      hec := fun R hR => hinv.hec R ((hinw_eq R).symm.trans hR)
      hwinBefore := hinv.hwinBefore
      hamb := by have := hinv.hamb; dsimp only [s']; omega
      hamb_strict := fun h => by rw [hep_eq] at h; have := hinv.hamb_strict h; dsimp only [s']; omega
      hidx_le := fun R => by have := hinv.hidx_le R; dsimp only [s', SM.GameState.accept, SM.GameState.delete]; omega
      hhon_len := by have := hinv.hhon_len; dsimp only [s']; omega
      hep_le := fun R => by rw [hep_eq]; exact hinv.hep_le R
      hep_adj := fun R => by simp only [hep_eq, hinw_eq]; exact hinv.hep_adj R
      hst_R := fun R => by
        dsimp only [SM.GameState.accept, SM.GameState.delete]
        by_cases hRQ : R = Q
        · subst hRQ; simp [Function.update_self]
        · simp only [Function.update_of_ne hRQ, hinv.hst_R R]
          exact expectedGhost_congr_other P Dh encPt (encT (Dh.dh x₀ Dh.base)) s s' R (s_fig8.st R) (ec R)
            (congrFun hep_eq R).symm rfl (by dsimp only [s']; rw [Function.update_of_ne hRQ]) rfl
            (by dsimp only [s']; cases R <;> cases Q <;> simp at hRQ ⊢)
            (by dsimp only [s']; rw [Function.update_of_ne hRQ])
      hst_id := fun R => by
        dsimp only [SM.GameState.accept, SM.GameState.delete]
        by_cases hRQ : R = Q
        · subst hRQ; simp [Function.update_self, st', hinv.hst_id R]
        · simp [Function.update_of_ne hRQ, hinv.hst_id R]
      htcur := fun R => by
        dsimp only [SM.GameState.accept, SM.GameState.delete]; rw [hep_eq]
        by_cases hRQ : R = Q
        · subst hRQ; simp [Function.update_self, st', hinv.htcur R]
        · simp [Function.update_of_ne hRQ, hinv.htcur R]
      hepExp0 := hinv.hepExp0
      hspur := fun R => by
        rcases hinv.hspur R with ⟨rk_b, T_b, h1, h2, h3⟩
        have hst : ((s_fig8.accept Q st' pos).st R).root = (s_fig8.st R).root ∧
            ((s_fig8.accept Q st' pos).st R).γ = (s_fig8.st R).γ ∧
            ((s_fig8.accept Q st' pos).st R).curCkaMsg = (s_fig8.st R).curCkaMsg ∧
            ((s_fig8.accept Q st' pos).st R).vS = (s_fig8.st R).vS := by
          dsimp only [SM.GameState.accept, SM.GameState.delete]
          by_cases hRQ : R = Q
          · subst hRQ; simp [Function.update_self, st']
          · simp [Function.update_of_ne hRQ]
        exact ⟨rk_b, T_b,
          fun h => by rw [hinw_eq R] at h; rw [hst.1, hst.2.1, hep_eq]; exact h1 h,
          fun h => by rw [hinw_eq R] at h; rw [hst.1, hst.2.1, hst.2.2.1, hst.2.2.2, hep_eq]; exact h2 h,
          fun wc hwc hs hle hnm => by
            rw [hep_eq] at hle ⊢; rw [hmap_ep R] at hnm; rw [hmax_eq R]; exact h3 wc hwc hs hle hnm⟩
      hchainsA := by
        dsimp only [s']; rw [hep_eq]
        cases Q with
        | A => rw [Function.update_self]; exact chainsEpochInvA_set_accept hinv.hchainsA ci g i hg_get
        | B => rw [Function.update_of_ne (by decide : Party.A ≠ Party.B)]; exact hinv.hchainsA
      hchainsA_ep := by rw [hmap_ep .A, hep_eq]; exact hinv.hchainsA_ep
      hchainsB_ep := by rw [hmap_ep .B, hep_eq]; exact hinv.hchainsB_ep
      hchainsB_none := fun g' hg' => by
        dsimp only [s'] at hg'
        cases Q with
        | A => rw [Function.update_of_ne (by decide : Party.B ≠ Party.A)] at hg'; exact hinv.hchainsB_none g' hg'
        | B =>
          rw [Function.update_self] at hg'
          rcases List.mem_or_eq_of_mem_set hg' with hg' | rfl
          · exact hinv.hchainsB_none g' hg'
          · rw [accept_key]; exact hinv.hchainsB_none g (List.mem_of_getElem? hg_get)
      hchains_sync := fun R g' hg' => by
        rw [hep_eq]; dsimp only [s', SM.GameState.accept, SM.GameState.delete] at hg' ⊢
        by_cases hRQ : R = Q
        · subst hRQ; rw [Function.update_self] at hg' ⊢
          rcases List.mem_iff_getElem.mp hg' with ⟨j, hj, hget_j⟩; rw [List.length_set] at hj
          by_cases hjci : j = ci
          · subst hjci; rw [List.getElem_set_self hj] at hget_j; subst hget_j
            rcases hinv.hchains_sync R g (List.mem_of_getElem? hg_get) with ⟨h1, h2, h3, _⟩
            rw [accept_epoch, accept_key]
            exact ⟨h1, h2, h3, v', by simp [st', Function.update_self], hsync'⟩
          · rw [List.getElem_set_ne (Ne.symm hjci)] at hget_j
            have hgj : (s.chains R)[j]? = some g' := by rw [List.getElem?_eq_getElem hj, hget_j]
            have hne_ep := nodup_distinct_epoch (hnodup R) hg_get j hj hjci g' hgj
            rcases hinv.hchains_sync R g' (List.mem_of_getElem? hgj) with ⟨h1, h2, h3, v₀, hv₀, hs₀⟩
            exact ⟨h1, h2, h3, v₀, by simp [st', Function.update_of_ne hne_ep, hv₀], hs₀⟩
        · rw [Function.update_of_ne hRQ] at hg' ⊢; exact hinv.hchains_sync R g' hg'
      hhon := fun wc hwc => by simp only [hmax_eq, hep_eq]; exact hinv.hhon wc hwc
      htrans_hon := fun rec_f hr => hinv.htrans_hon rec_f (List.mem_of_mem_filter hr)
      hcoll := by simp only [hmax_eq]; exact hinv.hcoll
      hcorrB0 := by dsimp only [s']; exact hcorrB0_accept_set hg_get hinv.hcorrB0 }

private theorem simInv_deliver_newChain (c : DelCtx Pt PQ PQC ℓ) {r : ℕ} {x₀ : BitVec 256}
    {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))} {s : SimState PQ Pt ℓ}
    {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore winBefore' : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : c.Inv r x₀ s_R s s_fig8 ec winBefore epExp) (Q : Party)
    (hinw_Q : inReceiveOnlyEpoch s.mir Q = false) (hQ_recv : Q.sendsIn (s.mir.epoch Q + 1) = false)
    (hinw_other : inReceiveOnlyEpoch s.mir Q.other = false) (hep_other : s.mir.epoch Q.other = s.mir.epoch Q + 1)
    (i : ℕ) (pq' : PQ) (rc : BitVec 256) (amb' : ℕ)
    (hamb'_le : amb' + (r - 1) ≤ c.q) (hamb'_strict : amb' + (r - 1) < c.q)
    (hwb' : ∀ j < amb', winBefore' j = false)
    (pos : SM.Pos) (hpos_ep : pos.epoch = s.mir.epoch Q + 1)
    (v' : RatchetReceiverState (BitVec 256) (BitVec 256))
    (hsync' : ChainSync (GhostChain.accept ⟨some (c.encT (c.Dh.dh (epExp (s.mir.epoch Q + 1)) c.Dh.base)),
      s.mir.epoch Q + 1, 0, []⟩ i) v')
    (hT_ne0 : c.Dh.dh (epExp (s.mir.epoch Q + 1)) c.Dh.base ≠ 0)
    (hspur_false : ∀ wc ∈ s.honest,
      spurBadSingle c.P c.encPt c.Dh Q
        ((rootPRNG c.P.C.F c.encPt).up (s_fig8.st Q).root
          (c.Dh.dh (epExp (s.mir.epoch Q)) (c.Dh.dh (epExp (s.mir.epoch Q + 1)) c.Dh.base))).1
        (c.Dh.dh (epExp (s.mir.epoch Q + 1)) c.Dh.base) wc.1 wc.2.2.2.2 (epExp wc.2.1.1) rc = false)
    (hcoll_false : ∀ e ≤ s.mir.epoch Q + 1, c.Dh.dh rc c.Dh.base ≠ c.Dh.dh (epExp e) c.Dh.base) :
    let t := s.mir.epoch Q + 1
    let T := c.Dh.dh (epExp t) c.Dh.base
    let p₁ := (rootPRNG c.P.C.F c.encPt).up (s_fig8.st Q).root (c.Dh.dh (epExp (s.mir.epoch Q)) T)
    let p₂ := (rootPRNG c.P.C.F c.encPt).up p₁.1 (c.Dh.dh rc T)
    let g_init : GhostChain := ⟨some (c.encT T), t, 0, []⟩
    let st' : Fig8St Pt :=
      { s_fig8.st Q with root := p₁.1, vR := Function.update (s_fig8.st Q).vR t (some v'), γ := .pub T, tcur := t }
    let s' : SimState PQ Pt ℓ :=
      { s with
        mir := s.mir.accept Q () pos, pq := Function.update s.pq Q pq',
        unackA := s.unackA && Q != Party.A,
        chains := Function.update s.chains Q (pushChain (s.chains Q) (g_init.accept i)), amb := amb' }
    c.Inv (r - 1) x₀
      (s_R.accept Q (withEager (toGhost c.P (resolveSim (c.spk x₀) s') Q st') p₂.1
        (some ⟨KeyPair.generate c.P.C rc, ⟨p₂.2, 0⟩⟩) (BitVec.ofNat 32 (s.mir.idx Q - 1))) pos)
      s' (s_fig8.accept Q st' pos) (Function.update ec Q rc) winBefore'
      (Function.update epExp (s.mir.epoch Q + 2) rc) := by
  intro t T p₁ p₂ g_init st' s'
  have hep'_Q : s'.mir.epoch Q = s.mir.epoch Q + 1 := by
    dsimp only [s', SM.GameState.accept, SM.GameState.delete]
    simp [Function.update_self, hpos_ep, Nat.max_eq_right (Nat.le_succ _)]
  have hep'_other : s'.mir.epoch Q.other = s.mir.epoch Q.other := by
    dsimp only [s', SM.GameState.accept, SM.GameState.delete]
    simp [Function.update_of_ne (party_ne_other Q)]
  have hinw'_Q : inReceiveOnlyEpoch s'.mir Q = true := by unfold inReceiveOnlyEpoch; rw [hep'_Q, hQ_recv]; rfl
  have hinw'_other : inReceiveOnlyEpoch s'.mir Q.other = false := by
    unfold inReceiveOnlyEpoch at hinw_other ⊢; rwa [hep'_other]
  have hM_eq : max (maxActiveEp s.mir .A) (maxActiveEp s.mir .B) = s.mir.epoch Q + 1 := by
    cases Q with
    | A => dsimp only [Party.other] at hep_other hinw_other; simp only [maxActiveEp, hinw_Q, hinw_other, hep_other, Bool.false_eq_true, ↓reduceIte]; omega
    | B => dsimp only [Party.other] at hep_other hinw_other; simp only [maxActiveEp, hinw_Q, hinw_other, hep_other, Bool.false_eq_true, ↓reduceIte]; omega
  have hM'_eq : max (maxActiveEp s'.mir .A) (maxActiveEp s'.mir .B) = s.mir.epoch Q + 2 := by
    cases Q with
    | A => dsimp only [Party.other] at hep_other hep'_other hinw'_other; simp only [maxActiveEp, hinw'_Q, hinw'_other, hep'_Q, hep'_other, hep_other, Bool.false_eq_true, ↓reduceIte]; omega
    | B => dsimp only [Party.other] at hep_other hep'_other hinw'_other; simp only [maxActiveEp, hinw'_Q, hinw'_other, hep'_Q, hep'_other, hep_other, Bool.false_eq_true, ↓reduceIte]; omega
  have hepExp'_le : ∀ e ≤ s.mir.epoch Q + 1, Function.update epExp (s.mir.epoch Q + 2) rc e = epExp e :=
    fun e he => Function.update_of_ne (show e ≠ s.mir.epoch Q + 2 by omega) rc epExp
  have hepExp'_top : Function.update epExp (s.mir.epoch Q + 2) rc (s.mir.epoch Q + 2) = rc :=
    Function.update_self (s.mir.epoch Q + 2) rc epExp
  refine
    { hmeta := by
        have hm := hinv.hmeta.accept_preserves Q
          (withEager (toGhost c.P (resolveSim (c.spk x₀) s') Q st') p₂.1
            (some ⟨KeyPair.generate c.P.C rc, ⟨p₂.2, 0⟩⟩) (BitVec.ofNat 32 (s.mir.idx Q - 1))) st' pos
          (Function.update s.pq Q pq') s.pn (s.unackA && Q != Party.A)
          s.honest (Function.update s.chains Q (pushChain (s.chains Q) (g_init.accept i))) amb'
        dsimp only [s']; rwa [hinv.hmeta.hstop]
      hcomp := comp_healedBy_false_accept s.mir 3 Q () pos hinv.hcomp
      hec := fun R hR => by
        by_cases hRQ : R = Q
        · subst hRQ; rw [hinw'_Q] at hR; cases hR
        · rw [Function.update_of_ne hRQ, party_eq_other_of_ne hRQ]; exact hinv.hec Q.other hinw_other
      hwinBefore := hwb'
      hamb := hamb'_le
      hamb_strict := fun _ => hamb'_strict
      hidx_le := fun R => by have := hinv.hidx_le R; dsimp only [s', SM.GameState.accept, SM.GameState.delete]; omega
      hhon_len := by have := hinv.hhon_len; dsimp only [s']; omega
      hep_le := fun R => by
        by_cases hRQ : R = Q
        · subst hRQ; rw [hep'_Q, ← hep_other]; exact hinv.hep_le R.other
        · rw [party_eq_other_of_ne hRQ, hep'_other]; exact hinv.hep_le Q.other
      hep_adj := fun R => by
        by_cases hRQ : R = Q
        · subst hRQ; rw [hep'_Q, hep'_other, hep_other]; exact ⟨fun _ => le_rfl, Nat.le_succ _⟩
        · rw [party_eq_other_of_ne hRQ, hinw'_other, hep'_other,
            show Q.other.other = Q from by cases Q <;> rfl, hep'_Q, hep_other]
          exact ⟨(fun h => by cases h), Nat.le_succ _⟩
      hst_R := fun R => by
        dsimp only [SM.GameState.accept, SM.GameState.delete]
        by_cases hRQ : R = Q
        · subst hRQ; simp only [Function.update_self]
          rw [expectedGhost_of_inWin_true c.P c.Dh c.encPt (c.spk x₀) s' R st' rc T hinw'_Q rfl]; rfl
        · simp only [Function.update_of_ne hRQ, hinv.hst_R R]
          exact expectedGhost_congr_other c.P c.Dh c.encPt (c.spk x₀) s s' R (s_fig8.st R) (ec R)
            (by rw [party_eq_other_of_ne hRQ]; exact hep'_other.symm) rfl
            (by dsimp only [s']; rw [Function.update_of_ne hRQ]) rfl
            (by dsimp only [s']; cases R <;> cases Q <;> simp at hRQ ⊢)
            (by dsimp only [s']; rw [Function.update_of_ne hRQ])
      hst_id := fun R => by
        dsimp only [SM.GameState.accept, SM.GameState.delete]
        by_cases hRQ : R = Q
        · subst hRQ; simp [Function.update_self, st', hinv.hst_id R]
        · simp [Function.update_of_ne hRQ, hinv.hst_id R]
      htcur := fun R => by
        dsimp only [SM.GameState.accept, SM.GameState.delete]
        by_cases hRQ : R = Q
        · subst hRQ; simp [Function.update_self, st', t, hep'_Q]
        · rw [Function.update_of_ne hRQ, party_eq_other_of_ne hRQ, hep'_other]; exact hinv.htcur Q.other
      hepExp0 := by rw [hepExp'_le 0 (by omega)]; exact hinv.hepExp0
      hspur := fun R => by
        by_cases hRQ : R = Q
        · subst hRQ
          refine ⟨p₁.1, T, fun _ => ?_, (fun h => by rw [hinw'_Q] at h; cases h), fun wc hwc _ _ _ => ?_⟩
          · dsimp only [SM.GameState.accept, SM.GameState.delete]
            simp only [Function.update_self, st', hep'_Q, t]; exact ⟨trivial, trivial, hT_ne0, trivial⟩
          · have hwc_le : wc.2.1.1 ≤ s.mir.epoch R + 1 := by have h := (hinv.hhon wc hwc).2.1; rwa [hM_eq] at h
            have hmax'_Q : maxActiveEp s'.mir R = s.mir.epoch R + 2 := by simp [maxActiveEp, hinw'_Q, hep'_Q]
            rw [hep'_Q, hmax'_Q, hepExp'_le _ hwc_le, hepExp'_top]; exact ⟨by omega, hspur_false wc hwc⟩
        · have hRO := party_eq_other_of_ne hRQ; subst hRO
          rcases hinv.hspur Q.other with ⟨rk_b, T_b, _, hninw, hev⟩
          have hst_O : (s_fig8.accept Q st' pos).st Q.other = s_fig8.st Q.other := by
            dsimp only [SM.GameState.accept, SM.GameState.delete]; simp [Function.update_of_ne hRQ]
          have hmax_O : maxActiveEp s'.mir Q.other = maxActiveEp s.mir Q.other := by
            simp [maxActiveEp, hinw'_other, hinw_other, hep'_other]
          have hmax_O_le : maxActiveEp s.mir Q.other ≤ s.mir.epoch Q + 1 := by
            simp [maxActiveEp, hinw_other, hep_other]
          refine ⟨rk_b, T_b, (fun h => by rw [hinw'_other] at h; cases h), fun _ => ?_, fun wc hwc hs hle hnm => ?_⟩
          · rw [hst_O, hep'_other, hepExp'_le _ (by omega)]; exact hninw hinw_other
          · rw [hep'_other] at hle ⊢
            dsimp only [s'] at hnm; rw [Function.update_of_ne hRQ] at hnm
            rw [hmax_O, hepExp'_le _ (by omega), hepExp'_le _ hmax_O_le]
            exact hev wc hwc hs hle hnm
      hchainsA := by
        cases Q with
        | A =>
          rw [hep'_Q]; dsimp only [s']; rw [Function.update_self]
          exact chainsEpochInvA_pushChain hinv.hchainsA hQ_recv (g_init.accept i)
            (accept_epoch g_init i) (by rw [accept_key]; rfl)
        | B =>
          change ChainsEpochInvA (s'.mir.epoch Party.B.other) (s'.chains .A)
          rw [hep'_other]; dsimp only [s']; rw [Function.update_of_ne (by decide : Party.A ≠ Party.B)]; exact hinv.hchainsA
      hchainsA_ep := by
        cases Q with
        | A =>
          rw [hep'_Q]; dsimp only [s']; rw [Function.update_self]
          have hmod : (s.mir.epoch .A + 1) % 2 = 0 := by
            change decide ((s.mir.epoch .A + 1) % 2 = 1) = false at hQ_recv
            rw [decide_eq_false_iff_not] at hQ_recv; omega
          rw [show (s.mir.epoch .A + 1) / 2 = s.mir.epoch .A / 2 + 1 by omega]
          exact pushChain_map_epoch_epListA _ _ _ hinv.hchainsA_ep (by rw [accept_epoch]; dsimp only [g_init, t]; omega)
        | B =>
          change (s'.chains .A).map (·.epoch) = epListA (s'.mir.epoch Party.B.other / 2)
          rw [hep'_other]; dsimp only [s']; rw [Function.update_of_ne (by decide : Party.A ≠ Party.B)]; exact hinv.hchainsA_ep
      hchainsB_ep := by
        cases Q with
        | B =>
          rw [hep'_Q]; dsimp only [s']; rw [Function.update_self]
          have hmod : (s.mir.epoch .B + 1) % 2 = 1 := by
            simp only [Party.sendsIn, Bool.and_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne] at hQ_recv; omega
          rw [show (s.mir.epoch .B + 1 + 1) / 2 = (s.mir.epoch .B + 1) / 2 + 1 by omega]
          exact pushChain_map_epoch_epListB _ _ _ hinv.hchainsB_ep (by rw [accept_epoch]; dsimp only [g_init, t]; omega)
        | A =>
          change (s'.chains .B).map (·.epoch) = epListB ((s'.mir.epoch Party.A.other + 1) / 2)
          rw [hep'_other]; dsimp only [s']; rw [Function.update_of_ne (by decide : Party.B ≠ Party.A)]; exact hinv.hchainsB_ep
      hchainsB_none := fun g' hg' => by
        dsimp only [s'] at hg'
        cases Q with
        | A => rw [Function.update_of_ne (by decide : Party.B ≠ Party.A)] at hg'; exact hinv.hchainsB_none g' hg'
        | B =>
          rw [Function.update_self, pushChain_eq_drop_append, List.mem_append, List.mem_singleton] at hg'
          rcases hg' with hg' | rfl
          · exact hinv.hchainsB_none g' (List.mem_of_mem_drop hg')
          · rw [accept_key]; rfl
      hchains_sync := fun R g' hg' => by
        by_cases hRQ : R = Q
        · subst hRQ; dsimp only [s'] at hg'
          rw [Function.update_self, pushChain_eq_drop_append, List.mem_append, List.mem_singleton] at hg'
          rw [hep'_Q]; dsimp only [SM.GameState.accept, SM.GameState.delete]; simp only [Function.update_self]
          rcases hg' with hd | rfl
          · rcases hinv.hchains_sync R g' (List.mem_of_mem_drop hd) with ⟨h1, h2, h3, v₀, hv₀, hs₀⟩
            rw [hepExp'_le _ (by omega)]
            exact ⟨by omega, h2, h3, v₀, by simp [st', Function.update_of_ne (show g'.epoch ≠ t by dsimp only [t]; omega), hv₀], hs₀⟩
          · rw [accept_epoch, accept_key, hepExp'_le _ le_rfl]
            exact ⟨le_rfl, hQ_recv, rfl, v', by simp [st', g_init, t, Function.update_self], hsync'⟩
        · have hRO := party_eq_other_of_ne hRQ; subst hRO
          dsimp only [s'] at hg'; rw [Function.update_of_ne hRQ] at hg'
          rw [hep'_other]; dsimp only [SM.GameState.accept, SM.GameState.delete]; simp only [Function.update_of_ne hRQ]
          rcases hinv.hchains_sync Q.other g' hg' with ⟨h1, h2, h3, v₀, hv₀, hs₀⟩
          rw [hepExp'_le _ (by omega)]; exact ⟨h1, h2, h3, v₀, hv₀, hs₀⟩
      hhon := fun wc hwc => by
        rcases hinv.hhon wc hwc with ⟨hw, hle_M, hs, hle_ep⟩
        rw [hM_eq] at hle_M; rw [hM'_eq]
        refine ⟨hw.congr_epExp (hepExp'_le _ hle_M), by omega, hs, ?_⟩
        by_cases hSQ : Party.senderOf wc.2.1.1 = Q
        · rw [hSQ, hep'_Q]; rw [hSQ] at hle_ep; omega
        · have hSO := party_eq_other_of_ne hSQ; rw [hSO, hep'_other]; rw [hSO] at hle_ep; exact hle_ep
      htrans_hon := fun rec_f hr => hinv.htrans_hon rec_f (List.mem_of_mem_filter hr)
      hcoll := by
        rw [hM'_eq]; intro t₁ t₂ ht₁ ht₂ hdh
        by_cases h1 : t₁ = s.mir.epoch Q + 2 <;> by_cases h2 : t₂ = s.mir.epoch Q + 2
        · omega
        · subst h1; exfalso; rw [hepExp'_top, hepExp'_le t₂ (by omega)] at hdh; exact hcoll_false t₂ (by omega) hdh
        · subst h2; exfalso; rw [hepExp'_le t₁ (by omega), hepExp'_top] at hdh; exact hcoll_false t₁ (by omega) hdh.symm
        · rw [hepExp'_le t₁ (by omega), hepExp'_le t₂ (by omega)] at hdh
          exact hinv.hcoll t₁ t₂ (by rw [hM_eq]; omega) (by rw [hM_eq]; omega) hdh
      hcorrB0 := by dsimp only [s']; exact hcorrB0_accept_pushChain (by rw [accept_key]; rfl) hinv.hcorrB0 }

private theorem simRecvStep_deliver_inTransit_eq (c : DelCtx Pt PQ PQC ℓ) (k : Option ℕ)
    (Q : Party) (w : List (BitVec 8))
    (s : SimState PQ Pt ℓ) (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (hstop : s.stopped = false) (hwin : s.mir.win = false)
    (r_mir : SM.Record (Plain ℓ) (List (BitVec 8))) (htr : s.mir.inTransit Q.other w = some r_mir)
    (hw_len : ¬ w.length < 9) (h : SignalHeader) (body : List (BitVec 8))
    (hparse : (signalWireCodec c.P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (c.P.expectedAddrs Q) = true)
    (cf : Fig8C Pt) (pq' : PQ) (salt : Salt)
    (hspqr : c.P.spqr.recv (s.pq Q) h.pqRatchet = .ok (pq', salt))
    (hsalt_c : effectiveHkdfSalt32 salt = cf.2.2.2)
    (hhonC : (s.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) = some cf) :
    let i := h.counter.toNat + 1
    let T? := c.decT h.senderRatchetKey
    let spkAmb := Q == Party.A && (s.chains Q).any (·.key.isNone)
    simRecvStep c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k Q w true 0 (s, s_fig8) =
      match (s.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
      | some ci =>
        let g := (s.chains Q).getD ci ⟨none, 0, 0, []⟩
        if g.rejects i then (some .rejected, (s, s_fig8))
        else
          let z := fwdPure c.sm 3 (c.qep + 1) SM.Config.h1 s Q cf s_fig8
          let a := onAnswerPure c.qep Q w true (some ci) h.senderRatchetKey pq' z.1 s
          (a.1, (a.2, z.2))
      | none =>
        if decide (cf.1.1 ≠ s.mir.epoch Q + 1) then (some .rejected, (s, s_fig8))
        else if T? == some 0 then (some .rejected, (s, s_fig8))
        else
          let amb := inReceiveOnlyEpoch s.mir Q || spkAmb
          let s₁ := if amb then { s with amb := s.amb + 1 } else s
          if amb && k == some s.amb then
            (none, ({ s₁ with stopped := true },
              { s_fig8 with win :=
                  if simRecvUsesCoin c.P c.encT c.decT k Q w true (s, s_fig8) then
                    spurPtStep c.P c.Dh c.encPt c.decT Q w true 0 (s, s_fig8)
                  else false }))
          else if inReceiveOnlyEpoch s.mir Q || 25000 < i - 1 || 2 ^ 32 ≤ i then (some .rejected, (s₁, s_fig8))
          else match T? with
          | none => (some .rejected, (s₁, s_fig8))
          | some _ =>
            let z := fwdPure c.sm 3 (c.qep + 1) SM.Config.h1 s₁ Q cf s_fig8
            let a := onAnswerPure c.qep Q w true none h.senderRatchetKey pq' z.1 s₁
            (a.1, (a.2, z.2)) := by
  intro i T? spkAmb; unfold simRecvStep; dsimp only
  rw [ite_eq_right (by rw [hstop]; decide), ite_eq_right (by rw [hwin]; decide)]
  have hbeq : ∀ b : Bool, (some b == some true) = b := by decide
  have hsalt : (cf.2.2.2 = effectiveHkdfSalt32 salt) = True := by rw [hsalt_c]; exact eq_self _
  simp only [htr, Option.isNone_some, Bool.and_false, Bool.not_true, Bool.false_and,
    hw_len, Bool.false_eq_true, ↓reduceIte, hparse, haddrs, hspqr, hhonC, Option.map_some, hbeq, hsalt]
  rfl

/-- One-step `CloseByState` reduction for `deliver` queries. -/
theorem closeByState_deliver_step {α : Type} (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (hrt : RoundTrip.RtHyp P ℓ)
    (hinj : Function.Injective encT) (hdum : ∀ T, encT T ≠ dummyKey) (hz : ∀ x, Dh.dh x 0 = 0)
    (hS : SpqrOffCorrectLocal P.spqr)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (lam : Pt) (qep q r : ℕ) (hq32 : q < 2 ^ 32) (δ : ℝ≥0∞)
    (hδ : ∀ Q : Pt, 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {x | Dh.dh x Dh.base = Q} ≤ δ)
    (hr : 0 < r)
    (post : α → Bool)
    (Q : Party) (w : List (BitVec 8))
    (cont : Option (RecvResult (Plain ℓ)) → SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) α)
    (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (s : SimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256)
    (hinv : SimInv P ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (ih : ∀ ans s_R' s' s_fig8' ec' winBefore' epExp',
      SimInv P ℓ Dh encPt encT qep q (r - 1) x₀ s_R' s' s_fig8' ec' winBefore' epExp' →
      CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post (cont ans) s_R' s' s_fig8' ec' winBefore') :
    CloseByState P ℓ Dh encPt encT decT idOf lam qep q δ post
      (liftM (OracleSpec.query (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)))
        (.inr (.inl (.inl (.inr (Q, w)))))) >>= cont)
      s_R s s_fig8 ec winBefore := by
  letI : DecidableEq PQ := Classical.decEq PQ
  let c : DelCtx Pt PQ PQC ℓ := ⟨P, Dh, encPt, encT, decT, idOf, lam, qep, q, δ⟩
  change c.Close post _ s_R s s_fig8 ec winBefore
  have hmeta := hinv.hmeta
  have hinv_sub := simInv_mono_r P ℓ Dh encPt encT qep q (r - 1) r (Nat.sub_le r 1) x₀ s_R s s_fig8 ec winBefore epExp hinv
  cases htr_mir : s.mir.inTransit Q.other w with
  | none =>
    have htr_R : s_R.inTransit Q.other w = none :=
      Option.isNone_iff_eq_none.mp (by rw [hmeta.inTransit_R_isNone Q.other w, htr_mir]; rfl)
    have hstepSim : ∀ k, c.stpSim k (.inl (.inl (.inr (Q, w)))) (s, s_fig8) ec = pure (none, ((s, s_fig8), ec)) := fun k => by
      change stepSimEagerDeliver P ℓ Dh encPt encT decT idOf lam qep k Q w (s, s_fig8) ec = _
      rw [stepSimEager_deliver_eq_eager]
      have huse : simRecvUsesCoin P encT decT k Q w true (s, s_fig8) = false := by
        unfold simRecvUsesCoin; simp [hmeta.hstop, hmeta.hwin_mir, htr_mir]
      have hstep : simRecvStepEager P ℓ Dh encPt encT decT idOf lam qep k Q w true (s, s_fig8) ec = (none, (s, s_fig8)) := by
        unfold simRecvStepEager simRecvStep; simp [huse, hmeta.hstop, hmeta.hwin_mir, htr_mir]
      simp only [huse, hstep, Bool.false_eq_true, ↓reduceIte,
        updateAllEagerCoins_same_inWin s.mir s.mir ec rfl rfl hinv.hec, pure_bind]
    exact delClose_same_pure c post Q w cont s_R s_R s s s_fig8 s_fig8 ec ec winBefore none
      (fun G => by
        dsimp only [DelCtx.stpR, DelCtx.sess, DelCtx.cfgR1, c]
        rw [stepR_deliver_R1Inj_none P ℓ encPt decT encT lam qep Q w s_R hmeta.hwin_R htr_R, pure_bind])
      hstepSim rfl le_rfl (ih none s_R s s_fig8 ec winBefore epExp hinv_sub)
  | some r_mir =>
    have hM := libX25519Rel_model hX
    set M := max (maxActiveEp s.mir .A) (maxActiveEp s.mir .B)
    rcases deliver_inTransit_sync P Dh encT hinj epExp M hmeta
      (fun wc hwc => ⟨(hinv.hhon wc hwc).1, (hinv.hhon wc hwc).2.1⟩)
      (fun r hr => ⟨(hinv.htrans_hon r hr).1, (hinv.htrans_hon r hr).2.1⟩)
      hinv.hcoll Q w htr_mir with
      ⟨⟨r_R, hr_R, hpos_R⟩, cf, r_fig8, hc_mem, hc_sender, hr_fig8, hpos_fig8, hhonC, hfwd_eq⟩
    have hpos_mir_ep : r_mir.pos.epoch = cf.1.1 := by
      rw [← hpos_fig8]; exact inTransit_fig8_pos_epoch_eq hinv.htrans_hon hr_fig8
    rcases hinv.hhon (w, cf) hc_mem with ⟨hhon_c, hc_le_M, hsends_c, hc_le_sender⟩
    rcases hhon_c with ⟨_, hw_len, ht1, hraw_c, hi1, hi32, hT_c,
      h, body, hparse, _, hsrk, hctr, haddrs_other, hspqr_all, _⟩
    have hQQ : Q.other.other = Q := by cases Q <;> rfl
    have haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true := by
      rwa [hc_sender, hQQ] at haddrs_other
    rcases hspqr_all (s.pq Q) with ⟨pq', salt, hspqr, hsalt_c⟩
    have huse_all : ∀ k, simRecvUsesCoin P encT decT k Q w true (s, s_fig8) = false :=
      fun k => simRecvUsesCoin_of_honestC_some P encT decT k Q w true (s, s_fig8) cf hhonC hc_sender
    have hstepSim_eq : ∀ k, c.stpSim k (.inl (.inl (.inr (Q, w)))) (s, s_fig8) ec =
        let res := simRecvStep P ℓ Dh encPt encT decT idOf lam qep k Q w true 0 (s, s_fig8)
        updateAllEagerCoins s.mir res.2.1.mir (fun _ => false) ec >>= fun ec' => pure (res.1, (res.2, ec')) := fun k => by
      change stepSimEagerDeliver P ℓ Dh encPt encT decT idOf lam qep k Q w (s, s_fig8) ec = _
      rw [stepSimEager_deliver_eq_eager]; simp [simRecvStepEager, huse_all k]
    have hstep_inTransit := fun k => simRecvStep_deliver_inTransit_eq c k Q w s s_fig8
      hmeta.hstop hmeta.hwin_mir r_mir htr_mir hw_len h body hparse haddrs cf pq' salt hspqr hsalt_c hhonC
    dsimp only [c, DelCtx.sm] at hstep_inTransit
    set sm := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    set i := h.counter.toNat + 1
    have hsrk_ne_spk : h.senderRatchetKey ≠ c.spk x₀ :=
      hsrk ▸ srk_ne_spkKey_of_ge_one c hinj hinv ht1 hc_le_M
    have hT_dec : decT h.senderRatchetKey = some (Dh.dh (epExp cf.1.1) Dh.base) := by rw [hsrk, hdec]
    have hT_ne0 : Dh.dh (epExp cf.1.1) Dh.base ≠ 0 := hM.dh_ne_zero _ Dh.base hM.base_ne_zero
    have hdummy_res : ∀ g' ∈ (resolveSim (c.spk x₀) s).chains Q, g'.key = none → h.senderRatchetKey ≠ dummyKey :=
      fun _ _ _ => hsrk ▸ hdum _
    cases hfind : (s.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
    | some ci =>
      rcases List.findIdx?_eq_some_iff_getElem.mp hfind with ⟨hci_lt, hci_key, _⟩
      set g := (s.chains Q)[ci]
      have hg_get : (s.chains Q)[ci]? = some g := List.getElem?_eq_getElem hci_lt
      have hg_getD : (s.chains Q).getD ci ⟨none, 0, 0, []⟩ = g := by
        rw [List.getD_eq_getElem?_getD, hg_get, Option.getD_some]
      have hg_key : g.key = some h.senderRatchetKey := by simpa [beq_iff_eq] using hci_key
      rcases hinv.hchains_sync Q g (List.mem_of_getElem? hg_get) with ⟨hg_ep_le, hg_recv, hg_key_ep, v, hvR, hsync⟩
      have hg_ep_eq : g.epoch = cf.1.1 := by
        simp only [hg_key, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hsrk, Option.some.injEq] at hg_key_ep
        have hle1 : g.epoch ≤ M := by
          have : g.epoch ≤ maxActiveEp s.mir Q := by unfold maxActiveEp; omega
          cases Q <;> [exact le_trans this (le_max_left _ _); exact le_trans this (le_max_right _ _)]
        exact hinv.hcoll g.epoch cf.1.1 hle1 hc_le_M (hinj hg_key_ep.symm)
      have hc_eq_g : ((g.epoch, decT h.senderRatchetKey), i,
          (w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt) = cf := by
        rcases cf with ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩
        dsimp only at hg_ep_eq hT_c hctr hraw_c hT_dec hsalt_c ⊢
        rw [hg_ep_eq, hT_dec, ← hT_c, hctr, ← hraw_c, hsalt_c]
      have hfind_res : ((resolveSim (c.spk x₀) s).chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = some ci := by
        rw [resolveSim_findIdx_eq_of_ne (c.spk x₀) s Q h.senderRatchetKey hsrk_ne_spk, hfind]
      have hg_get_res : ((resolveSim (c.spk x₀) s).chains Q)[ci]? = some g := by
        unfold resolveSim resolveSpkChains; dsimp only
        cases Q with
        | B => exact hg_get
        | A => simp only [beq_self_eq_true, ↓reduceIte, List.getElem?_map, hg_get, Option.map_some]; rw [hg_key]; rfl
      have hdistinct_res := nodup_distinct_epoch
        (by rw [resolveSim_chains_map_epoch]; exact chains_nodup_epoch c hinv Q) hg_get_res
      have hpos_le_epQ : r_mir.pos.epoch ≤ s.mir.epoch Q := by rw [hpos_mir_ep, ← hg_ep_eq]; exact hg_ep_le
      have hmir'_ep := accept_epoch_eq_of_le s.mir Q () r_mir.pos hpos_le_epQ
      let vR_new := match sm.receive (s_fig8.st Q) cf with | none => (s_fig8.st Q).vR g.epoch | some (st', _, _, _) => st'.vR g.epoch
      set st'_cand : Fig8St Pt := { s_fig8.st Q with vR := Function.update (s_fig8.st Q).vR g.epoch vR_new }
      set s'_acc : SimState PQ Pt ℓ :=
        { s with
          mir := s.mir.accept Q () r_mir.pos, pq := Function.update s.pq Q pq',
          unackA := s.unackA && Q != Party.A,
          chains := Function.update s.chains Q ((s.chains Q).set ci (g.accept i)) }
      rcases expectedGhost_eq_withEager_pair c (c.spk x₀) s s'_acc Q (s_fig8.st Q) st'_cand (ec Q)
        (congrFun hmir'_ep Q) rfl rfl rfl rfl rfl with ⟨rk_e, sc_e, pn_e, hst_R_in, hst_R_out⟩
      have hknown := receive_knownChain_withEager_toGhost_eq (ℓ := ℓ) P Dh encPt encT idOf lam hid
        (resolveSim (c.spk x₀) s) Q (s_fig8.st Q) (hinv.hst_id Q) w hw_len h body hparse haddrs
        pq' salt hspqr (hS.2.2.2 _ _) ci hfind_res hdummy_res g hg_get_res (by rw [hinv.htcur Q]; exact hg_ep_le) hg_recv
        v hvR hsync (decT h.senderRatchetKey) (by rw [hT_dec, Option.map_some, Option.getD_some, hsrk])
        hdistinct_res (s.mir.accept Q () r_mir.pos) (congrFun hmir'_ep Q) rk_e sc_e pn_e
      dsimp only at hknown; rw [hc_eq_g] at hknown
      cases hrej : g.rejects i with
      | true =>
        exact delClose_rej_maybeAmb c post false Q w cont s_R r_R s s_fig8 ec winBefore
          hmeta.hwin_R hr_R (fun rc => by rw [hinv.hst_R Q, hst_R_in]; exact (hknown rc).1 hrej)
          hinv.hwinBefore (fun h => Bool.noConfusion h)
          (fun k _ => by
            rw [hstepSim_eq k, hstep_inTransit k]
            simp only [hfind, hg_getD, hrej, Bool.false_eq_true, ↓reduceIte,
              updateAllEagerCoins_same_inWin s.mir s.mir ec rfl rfl hinv.hec, pure_bind])
          (fun _ _ hwb => by rw [hwb rfl]; exact ih (some .rejected) s_R s s_fig8 ec winBefore epExp hinv_sub)
      | false =>
        cases hfig8_rcv : sm.receive (s_fig8.st Q) cf with
        | none =>
          exact delClose_rej_maybeAmb c post false Q w cont s_R r_R s s_fig8 ec winBefore
            hmeta.hwin_R hr_R
            (fun rc => by
              rw [hinv.hst_R Q, hst_R_in]; have h2 := (hknown rc).2 hrej; rwa [hfig8_rcv] at h2)
            hinv.hwinBefore (fun h => Bool.noConfusion h)
            (fun k _ => by
              rw [hstepSim_eq k, hstep_inTransit k]
              simp only [hfind, hg_getD, hrej, Bool.false_eq_true, ↓reduceIte, hc_eq_g]
              rw [hfwd_eq sm 3 (qep + 1) SM.Config.h1]
              unfold deliverPure onAnswerPure
              simp only [hmeta.hwin_fig8, Bool.false_eq_true, ↓reduceIte, hr_fig8, hfig8_rcv,
                SM.Config.h1, Bool.false_and,
                updateAllEagerCoins_same_inWin s.mir s.mir ec rfl rfl hinv.hec, pure_bind])
            (fun _ _ hwb => by rw [hwb rfl]; exact ih (some .rejected) s_R s s_fig8 ec winBefore epExp hinv_sub)
        | some val =>
          rcases val with ⟨st', t', i', pub, m⟩
          have hknown0 := (hknown 0).2 hrej
          rw [hfig8_rcv] at hknown0
          rcases hknown0 with ⟨ht', hi', _, ⟨v', hst'_eq, hsync'⟩, _, _, _⟩; subst ht' hi'
          have hst'_cand : st'_cand = st' := by
            dsimp only [st'_cand, vR_new]; rw [hfig8_rcv, hst'_eq]; simp [Function.update_idem]
          set ans : Option (RecvResult (Plain ℓ)) :=
            some (.accepted g.epoch i (if s.mir.chall.contains r_mir.pos then none else some m))
          set s_R' := s_R.accept Q (expectedGhost P Dh encPt (c.spk x₀) s'_acc Q st' (ec Q)) r_mir.pos
          set s_fig8' := s_fig8.accept Q st' r_mir.pos
          have hstepR_acc : ∀ G : _ → ProbComp Bool,
              𝒟[c.stpR (.inl (.inl (.inr (Q, w)))) s_R >>= G] = 𝒟[G (ans, s_R')] := fun G => by
            dsimp only [DelCtx.stpR, DelCtx.sess, DelCtx.cfgR1, c]
            rw [stepR_deliver_R1Inj_some P ℓ encPt decT encT lam qep Q w s_R r_R hmeta.hwin_R hr_R]
            have hrc_eq : ∀ rc,
                (match P.receive (s_R.st Q) w rc with
                 | none => pure (some RecvResult.rejected, s_R)
                 | some (st_r, t_r, i_r, m_raw) =>
                   pure (some (RecvResult.accepted t_r i_r (if s_R.chall.contains r_R.pos then none else some (padOrTruncatePlain ℓ m_raw))),
                     s_R.accept Q st_r r_R.pos)) =
                (pure (ans, s_R') : ProbComp _) := fun rc => by
              have hknown_rc := (hknown rc).2 hrej; rw [hfig8_rcv] at hknown_rc
              rcases hknown_rc with ⟨_, _, _, _, m_raw', hm_eq', hrec_rc⟩
              rw [hinv.hst_R Q, hst_R_in]
              rw [← resolveSim_set_accept_of_key_some (c.spk x₀) s Q ci g h.senderRatchetKey i hg_key] at hrec_rc
              change P.receive _ w rc =
                some (withEager (toGhost P (resolveSim (c.spk x₀) s'_acc) Q st') rk_e sc_e pn_e, g.epoch, i, m_raw') at hrec_rc
              rw [← hst'_cand, ← hst_R_out] at hrec_rc; rw [hrec_rc]
              dsimp only; rw [← hm_eq', hpos_R, hmeta.hchall_R, hst'_cand]
            simp only [hrc_eq, evalDist_bind_const_pure]
          have hstepSim_acc : ∀ k, c.stpSim k (.inl (.inl (.inr (Q, w)))) (s, s_fig8) ec =
              pure (ans, ((s'_acc, s_fig8'), ec)) := fun k => by
            rw [hstepSim_eq k, hstep_inTransit k]
            simp only [hfind, hg_getD, hrej, Bool.false_eq_true, ↓reduceIte]
            rw [hfwd_eq sm 3 (qep + 1) SM.Config.h1]
            unfold deliverPure onAnswerPure onAcceptPure
            have hmod_eq : (s.chains Q).modify ci (·.accept (h.counter.toNat + 1)) = (s.chains Q).set ci (g.accept i) :=
              list_modify_eq_set_of_getElem? (s.chains Q) ci g (·.accept i) hg_get
            have hinw_acc : ∀ R, inReceiveOnlyEpoch (s.mir.accept Q () r_mir.pos) R = inReceiveOnlyEpoch s.mir R :=
              fun R => by simp [inReceiveOnlyEpoch, hmir'_ep]
            simp only [hmeta.hwin_fig8, Bool.false_eq_true, ↓reduceIte, hr_fig8, hfig8_rcv,
              SM.Config.h1, Bool.false_and, hpos_fig8, hmeta.hchall_fig8, htr_mir, hmod_eq]
            cases hch : s.mir.chall.contains r_mir.pos <;>
              simp only [ans, s'_acc, s_fig8', hch, ↓reduceIte, Bool.false_eq_true, Option.map_none, Option.map_some,
                Option.getD_none, Option.getD_some,
                updateAllEagerCoins_same_inWin s.mir (s.mir.accept Q () r_mir.pos) ec (hinw_acc .A) (hinw_acc .B) hinv.hec,
                pure_bind] <;> rfl
          have hinv' : c.Inv (r - 1) x₀ s_R' s'_acc s_fig8' ec winBefore epExp := by
            dsimp only [s_R', s'_acc, s_fig8']; rw [hst'_eq]
            exact simInv_accept_knownChain P ℓ Dh encPt encT qep q hinv Q ci g i pq' hg_get v' hsync' r_mir.pos hpos_le_epQ
          exact delClose_same_pure c post Q w cont s_R s_R' s s'_acc s_fig8 s_fig8' ec ec winBefore ans
            hstepR_acc hstepSim_acc rfl (by unfold remWin; rw [winCount_accept_of_le s.mir Q () r_mir.pos hpos_le_epQ])
            (ih ans s_R' s'_acc s_fig8' ec winBefore epExp hinv')
    | none =>
      by_cases hne_ep : cf.1.1 ≠ s.mir.epoch Q + 1
      · have hdec_ne : decide (cf.1.1 ≠ s.mir.epoch Q + 1) = true := decide_eq_true hne_ep
        exact delClose_rej_maybeAmb c post false Q w cont s_R r_R s s_fig8 ec winBefore
          hmeta.hwin_R hr_R
          (receive_evicted_expectedGhost_eq_none P ℓ Dh encPt encT qep q hinj hX hinv Q w cf hc_mem hc_sender hne_ep
            h body hw_len hparse haddrs pq' salt hspqr hsalt_c hsrk ht1 hfind)
          hinv.hwinBefore (fun h => Bool.noConfusion h)
          (fun k _ => by
            rw [hstepSim_eq k, hstep_inTransit k]
            simp only [hfind, hdec_ne, Bool.false_eq_true, ↓reduceIte,
              updateAllEagerCoins_same_inWin s.mir s.mir ec rfl rfl hinv.hec, pure_bind])
          (fun _ _ hwb => by rw [hwb rfl]; exact ih (some .rejected) s_R s s_fig8 ec winBefore epExp hinv_sub)
      · have hdec_ne_f : decide (cf.1.1 ≠ s.mir.epoch Q + 1) = false := decide_eq_false hne_ep
        have heq_ep : cf.1.1 = s.mir.epoch Q + 1 := by omega
        rcases inWin_eq_false_of_senderOf_succ s.mir Q (heq_ep ▸ hc_sender) with ⟨hinw_Q, hQ_recv⟩
        have hep_other : s.mir.epoch Q.other = s.mir.epoch Q + 1 := by
          have h1 : s.mir.epoch Q + 1 ≤ s.mir.epoch Q.other := by rw [← heq_ep, ← hc_sender]; exact hc_le_sender
          have h2 := (hinv.hep_adj Q.other).2; rw [hQQ] at h2; omega
        have hinw_other : inReceiveOnlyEpoch s.mir Q.other = false := by
          rw [Bool.eq_false_iff]; intro hO; have := (hinv.hep_adj Q.other).1 hO; rw [hQQ] at this; omega
        have hpos_AB : 0 < s.mir.epoch .A ∨ 0 < s.mir.epoch .B := by
          cases Q <;> [exact Or.inr (by change 0 < s.mir.epoch Party.A.other; omega);
                       exact Or.inl (by change 0 < s.mir.epoch Party.B.other; omega)]
        have hamb_strict : s.amb + r < q := hinv.hamb_strict hpos_AB
        let t := s.mir.epoch Q + 1
        let T := Dh.dh (epExp t) Dh.base
        have hT_dec' : decT h.senderRatchetKey = some T := by dsimp only [T, t]; rw [← heq_ep]; exact hT_dec
        have hT_ne0' : T ≠ 0 := by dsimp only [T, t]; rw [← heq_ep]; exact hT_ne0
        have hsrk' : h.senderRatchetKey = encT T := by dsimp only [T, t]; rw [← heq_ep]; exact hsrk
        have hzero_f : (decT h.senderRatchetKey == some 0) = false := by rw [hT_dec']; simp [beq_eq_false_iff_ne, hT_ne0']
        have hzero_T : (some T == some (0 : Pt)) = false := by simp [beq_eq_false_iff_ne, hT_ne0']
        have hst_R_Q : s_R.st Q = toGhost P (resolveSim (c.spk x₀) s) Q (s_fig8.st Q) := by
          rw [hinv.hst_R Q]; simp [expectedGhost, hinw_Q, c, DelCtx.spk]
        rcases hinv.hspur Q with ⟨_, _, _, hspur_notinw, _⟩
        rcases hspur_notinw hinw_Q with ⟨hγ_Q, _, v_prev, hvS_Q, hv_last⟩
        have hfind_res : ((resolveSim (c.spk x₀) s).chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none := by
          rw [resolveSim_findIdx_eq_of_ne (c.spk x₀) s Q h.senderRatchetKey hsrk_ne_spk, hfind]
        have hchains_ep_res : ∀ g' ∈ (resolveSim (c.spk x₀) s).chains Q, g'.epoch ≠ (s_fig8.st Q).tcur + 1 := by
          intro g' hg'
          have hmem : g'.epoch ∈ (s.chains Q).map (·.epoch) := by
            rw [← resolveSim_chains_map_epoch (c.spk x₀) s Q]; exact List.mem_map_of_mem hg'
          rcases List.mem_map.mp hmem with ⟨g₀, hg₀, hgep⟩
          have := (hinv.hchains_sync Q g₀ hg₀).1; rw [hinv.htcur Q, ← hgep]; omega
        have hpos_mir_t : r_mir.pos.epoch = s.mir.epoch Q + 1 := by rw [hpos_mir_ep, heq_ep]
        have hmir'_ep_tcur : (s.mir.accept Q () r_mir.pos).epoch Q = (s_fig8.st Q).tcur + 1 := by
          dsimp only [SM.GameState.accept, SM.GameState.delete]
          simp [Function.update_self, hpos_mir_t, hinv.htcur Q, Nat.max_eq_right (Nat.le_succ _)]
        have hc_eq_new : (((s_fig8.st Q).tcur + 1, some T), i,
            (w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt) = cf := by
          rcases cf with ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩
          dsimp only [T, t] at heq_ep hT_c hctr hraw_c hsalt_c ⊢
          rw [hinv.htcur Q, ← heq_ep, ← hT_c, hctr, ← hraw_c, hsalt_c]
        have hnew := receive_newChain_toGhost_eq (ℓ := ℓ) P Dh encPt encT idOf lam hX hid
          (resolveSim (c.spk x₀) s) Q (s_fig8.st Q) (hinv.hst_id Q) (hinv.htcur Q).symm
          (by rw [hinv.htcur Q]; exact hQ_recv) (epExp (s.mir.epoch Q)) hγ_Q v_prev hvS_Q w hw_len
          h body hparse haddrs pq' salt hspqr (hS.2.2.2 _ _) hfind_res hdummy_res hchains_ep_res
          T hT_ne0' hsrk'.symm (s.mir.accept Q () r_mir.pos) hmir'_ep_tcur
        dsimp only at hnew; rw [hc_eq_new, hinv.htcur Q] at hnew
        set g_init : GhostChain := ⟨some h.senderRatchetKey, t, 0, []⟩
        have hg_rej_eq := g_init_rejects_eq (some h.senderRatchetKey) t i (by dsimp only [i]; omega) (by dsimp only [i]; omega)
        have hi32_f : decide (2 ^ 32 ≤ i) = false := decide_eq_false (by dsimp only [i]; omega)
        set spkAmb := (Q == Party.A && (s.chains Q).any (·.key.isNone))
        have hamb_hyp : spkAmb = true →
            (simRecvStepEager P ℓ Dh encPt encT decT idOf lam qep (some s.amb) Q w true (s, s_fig8) ec).2.1.stopped = true ∧
            (simRecvStepEager P ℓ Dh encPt encT decT idOf lam qep (some s.amb) Q w true (s, s_fig8) ec).2.2.win = false := fun hspk => by
          constructor <;> (
            unfold simRecvStepEager
            simp only [huse_all (some s.amb), Bool.false_eq_true, ↓reduceIte]
            rw [hstep_inTransit (some s.amb)]
            simp [hfind, hdec_ne_f, hzero_f, hinw_Q, hspk, huse_all (some s.amb), hmeta.hwin_fig8])
        have hinv_rej : ∀ wb', (∀ j < (if spkAmb then s.amb + 1 else s.amb), wb' j = false) →
            (spkAmb = false → wb' = winBefore) →
            c.Inv (r - 1) x₀ s_R { s with amb := if spkAmb then s.amb + 1 else s.amb } s_fig8 ec wb' epExp := fun wb' hwb' hfb => by
          cases hspk : spkAmb with
          | false => simp only [hspk] at hfb; rw [hfb trivial]; exact hinv_sub
          | true => simp only [hspk] at hwb'; exact simInv_deliver_amb_rej c hr hinv hpos_AB hwb'
        by_cases hjump : 25000 < i - 1
        · have hjump_t : decide (25000 < i - 1) = true := decide_eq_true hjump
          exact delClose_rej_maybeAmb c post spkAmb Q w cont s_R r_R s s_fig8 ec winBefore
            hmeta.hwin_R hr_R (fun rc => by rw [hst_R_Q]; exact (hnew rc).1 (by rw [hg_rej_eq]; exact hjump_t))
            hinv.hwinBefore hamb_hyp
            (fun k hk => by
              rw [hstepSim_eq k, hstep_inTransit k]
              simp only [hfind, hdec_ne_f, Bool.false_eq_true, ↓reduceIte, hzero_f, hinw_Q, Bool.false_or,
                hk, hjump_t, Bool.true_or]
              cases spkAmb <;> simp only [↓reduceIte, Bool.false_eq_true,
                updateAllEagerCoins_same_inWin s.mir s.mir ec rfl rfl hinv.hec, pure_bind])
            (fun wb' hwb' hfb => ih (some .rejected) s_R _ s_fig8 ec wb' epExp (hinv_rej wb' hwb' hfb))
        · have hjump_f : decide (25000 < i - 1) = false := decide_eq_false hjump
          have hrej_false : g_init.rejects i = false := by rw [hg_rej_eq]; exact hjump_f
          cases hfig8_rcv : sm.receive (s_fig8.st Q) cf with
          | none =>
            exact delClose_rej_maybeAmb c post spkAmb Q w cont s_R r_R s s_fig8 ec winBefore
              hmeta.hwin_R hr_R
              (fun rc => by
                rw [hst_R_Q]; have h2 := (hnew rc).2 hrej_false; rwa [hfig8_rcv] at h2)
              hinv.hwinBefore hamb_hyp
              (fun k hk => by
                rw [hstepSim_eq k, hstep_inTransit k]
                simp only [hfind, hdec_ne_f, Bool.false_eq_true, ↓reduceIte, hzero_f, hinw_Q, Bool.false_or,
                  hk, hjump_f, hi32_f, hT_dec', hzero_T]
                have hfwd' : fwdPure sm 3 (qep + 1) SM.Config.h1
                    (if spkAmb = true then { s with amb := s.amb + 1 } else s) Q cf s_fig8 =
                    deliverPure sm SM.Config.h1 Q cf s_fig8 := by
                  cases spkAmb <;> exact hfwd_eq sm 3 (qep + 1) SM.Config.h1
                rw [hfwd']; unfold deliverPure onAnswerPure
                simp only [hmeta.hwin_fig8, Bool.false_eq_true, ↓reduceIte, hr_fig8, hfig8_rcv,
                  SM.Config.h1, Bool.false_and]
                cases spkAmb <;> simp only [↓reduceIte, Bool.false_eq_true,
                  updateAllEagerCoins_same_inWin s.mir s.mir ec rfl rfl hinv.hec, pure_bind])
              (fun wb' hwb' hfb => ih (some .rejected) s_R _ s_fig8 ec wb' epExp (hinv_rej wb' hwb' hfb))
          | some val =>
            rcases val with ⟨st', t', i', pub, m⟩
            have hnew0 := (hnew 0).2 hrej_false
            rw [hfig8_rcv] at hnew0
            rcases hnew0 with ⟨ht', hi', _, ⟨v', hst'_eq, hsync'⟩, _, _, _⟩; subst ht' hi'
            set p₁ := (rootPRNG P.C.F encPt).up (s_fig8.st Q).root (Dh.dh (epExp (s.mir.epoch Q)) T)
            set pn_new := BitVec.ofNat 32 (s.mir.idx Q - 1)
            have hpn_eq : (if BitVec.ofNat 32 v_prev.lastIndex = 0 then (0 : BitVec 32)
                else BitVec.ofNat 32 v_prev.lastIndex - 1) = pn_new := by
              rw [hv_last]; exact bitVec_pred_eq_of_lt (s.mir.idx Q) (by have := hinv.hidx_le Q; omega)
            set ans : Option (RecvResult (Plain ℓ)) :=
              some (.accepted t i (if s.mir.chall.contains r_mir.pos then none else some m))
            set s_fig8' := s_fig8.accept Q st' r_mir.pos
            let mir' := s.mir.accept Q () r_mir.pos
            have hinw'_Q : inReceiveOnlyEpoch mir' Q = true := by
              unfold inReceiveOnlyEpoch; dsimp only [mir', SM.GameState.accept, SM.GameState.delete]
              simp [Function.update_self, hpos_mir_t, Nat.max_eq_right (Nat.le_succ _), hQ_recv]
            have hinw'_O : inReceiveOnlyEpoch mir' Q.other = inReceiveOnlyEpoch s.mir Q.other := by
              unfold inReceiveOnlyEpoch; dsimp only [mir', SM.GameState.accept, SM.GameState.delete]
              simp [Function.update_of_ne (party_ne_other Q)]
            have hupd_ec := (updateAllEagerCoins_enter_inWin Q s.mir mir' ec hinw_Q hinw'_Q hinw'_O hinv.hec).1
            have hwin_succ : winCount mir' = winCount s.mir + 1 :=
              winCount_accept_succ s.mir Q () r_mir.pos hinw_Q hpos_mir_t
            have hwin'_le_qep : winCount mir' ≤ qep := by
              refine winCount_le_of_epoch_le ?_ ?_
              · dsimp only [mir', SM.GameState.accept, SM.GameState.delete]
                cases Q with
                | A =>
                  have hB := hinv.hep_le .B; have hAB : s.mir.epoch .B = s.mir.epoch .A + 1 := hep_other
                  simp [Function.update_self, hpos_mir_t]; omega
                | B => simp [Function.update_of_ne (by decide : Party.A ≠ Party.B), hinv.hep_le .A]
              · dsimp only [mir', SM.GameState.accept, SM.GameState.delete]
                cases Q with
                | B =>
                  have hA := hinv.hep_le .A; have hBA : s.mir.epoch .A = s.mir.epoch .B + 1 := hep_other
                  simp [Function.update_self, hpos_mir_t]; omega
                | A => simp [Function.update_of_ne (by decide : Party.B ≠ Party.A), hinv.hep_le .B]
            have hrem_eq : remWin qep s.mir = remWin qep mir' + 1 := by unfold remWin; omega
            set d₁ : ℝ≥0∞ := (s.honest.length : ℝ≥0∞) * spurUnit P.C.F encPt Dh +
              ((s.mir.epoch Q + 2 : ℕ) : ℝ≥0∞) * δ
            have hslack_le : d₁ + stepSlack P encPt Dh q qep δ (remWin qep mir') ≤
                stepSlack P encPt Dh q qep δ (remWin qep s.mir) := by
              rw [hrem_eq]
              exact stepSlack_step_le P encPt Dh q qep δ (by have := hinv.hhon_len; omega) (by have := hinv.hep_le Q; omega)
            set amb' := if spkAmb then s.amb + 1 else s.amb
            set s'_new : SimState PQ Pt ℓ :=
              { s with
                mir := mir', pq := Function.update s.pq Q pq', unackA := s.unackA && Q != Party.A,
                chains := Function.update s.chains Q (pushChain (s.chains Q) (g_init.accept i)), amb := amb' }
            set fR := fun rc : BitVec 256 =>
              let p₂ := (rootPRNG P.C.F encPt).up p₁.1 (Dh.dh rc T)
              (ans, s_R.accept Q (withEager (toGhost P (resolveSim (c.spk x₀) s'_new) Q st') p₂.1
                (some ⟨KeyPair.generate P.C rc, ⟨p₂.2, 0⟩⟩) pn_new) r_mir.pos)
            set fS := fun rc : BitVec 256 => (ans, ((s'_new, s_fig8'), Function.update ec Q rc))
            have hstepR_eq : c.stpR (.inl (.inl (.inr (Q, w)))) s_R =
                (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc => pure (fR rc)) := by
              dsimp only [DelCtx.stpR, DelCtx.sess, DelCtx.cfgR1, c]
              rw [stepR_deliver_R1Inj_some P ℓ encPt decT encT lam qep Q w s_R r_R hmeta.hwin_R hr_R]
              congr 1; funext rc
              have hnew_rc := (hnew rc).2 hrej_false; rw [hfig8_rcv] at hnew_rc
              rcases hnew_rc with ⟨_, _, _, _, m_raw', hm_eq', hrec_rc, _⟩
              rw [hpn_eq] at hrec_rc; rw [hst_R_Q]
              have hres_push : toGhost P
                  { mir := mir', pq := Function.update (resolveSim (c.spk x₀) s).pq Q pq',
                    pn := (resolveSim (c.spk x₀) s).pn, unackA := (resolveSim (c.spk x₀) s).unackA && Q != Party.A,
                    honest := (resolveSim (c.spk x₀) s).honest,
                    chains := Function.update (resolveSim (c.spk x₀) s).chains Q
                      (pushChain ((resolveSim (c.spk x₀) s).chains Q) (g_init.accept i)),
                    amb := (resolveSim (c.spk x₀) s).amb, stopped := (resolveSim (c.spk x₀) s).stopped } Q st' =
                  toGhost P (resolveSim (c.spk x₀) s'_new) Q st' := by
                have h1 := (resolveSim_pushChain_of_key_some (c.spk x₀) s Q (g_init.accept i) h.senderRatchetKey
                  (accept_key g_init i) mir' (Function.update s.pq Q pq') (s.unackA && Q != Party.A) amb').symm
                rw [← h1]; rfl
              rw [hres_push] at hrec_rc; rw [hrec_rc]
              dsimp only [fR, ans]; rw [← hm_eq', hpos_R, hmeta.hchall_R]
            have hstepSim_all : ∀ k, (spkAmb && (k == some s.amb)) = false →
                c.stpSim k (.inl (.inl (.inr (Q, w)))) (s, s_fig8) ec =
                  (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc => pure (fS rc)) := fun k hk => by
              rw [hstepSim_eq k, hstep_inTransit k]
              simp only [hfind, hdec_ne_f, Bool.false_eq_true, ↓reduceIte, hzero_f, hinw_Q, Bool.false_or,
                hk, hjump_f, hi32_f, hT_dec', hzero_T]
              have hfwd' : fwdPure sm 3 (qep + 1) SM.Config.h1
                  (if spkAmb = true then { s with amb := s.amb + 1 } else s) Q cf s_fig8 =
                  deliverPure sm SM.Config.h1 Q cf s_fig8 := by
                cases spkAmb <;> exact hfwd_eq sm 3 (qep + 1) SM.Config.h1
              rw [hfwd']; unfold deliverPure onAnswerPure onAcceptPure
              simp only [hmeta.hwin_fig8, Bool.false_eq_true, ↓reduceIte, hr_fig8, hfig8_rcv,
                SM.Config.h1, Bool.false_and, hpos_fig8, hmeta.hchall_fig8]
              cases hspk : spkAmb <;> (
                simp only [hspk, ↓reduceIte, Bool.false_eq_true, htr_mir]
                rw [hupd_ec]
                cases hch : s.mir.chall.contains r_mir.pos <;>
                  simp only [fS, s'_new, s_fig8', amb', hspk, ans, hch, ↓reduceIte, Bool.false_eq_true,
                    Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, bind_assoc, pure_bind] <;> rfl)
            exact delClose_badCoin_maybeAmb c d₁ (remWin qep mir') post spkAmb Q w cont s_R s s_fig8 ec winBefore
              hinv.hwinBefore (deliverBadCoin P encPt Dh s epExp Q p₁.1 T)
              (deliverBadCoin_prob_le P encPt Dh δ hδ s epExp Q p₁.1 T) hslack_le fR fS
              (fun _ => rfl) hstepR_eq hamb_hyp hstepSim_all (fun _ => rfl) (fun _ _ => le_rfl)
              (fun wb' hwb' rc hbad_f => by
                rcases deliverBadCoin_eq_false P encPt Dh s epExp Q p₁.1 T rc hbad_f with ⟨hspur_f, hcoll_f⟩
                have hinv' : c.Inv (r - 1) x₀ (fR rc).2 s'_new s_fig8' (Function.update ec Q rc) wb'
                    (Function.update epExp (s.mir.epoch Q + 2) rc) := by
                  dsimp only [fR, s'_new, s_fig8', g_init]; rw [hst'_eq, hsrk']
                  exact simInv_deliver_newChain c hinv Q hinw_Q hQ_recv hinw_other hep_other i pq' rc amb'
                    (by dsimp only [c, amb']; cases spkAmb <;> simp <;> omega)
                    (by dsimp only [c, amb']; cases spkAmb <;> simp <;> omega)
                    hwb' r_mir.pos hpos_mir_t v' (by dsimp only [c]; exact hsrk' ▸ hsync') hT_ne0' hspur_f hcoll_f
                exact ih ans (fR rc).2 s'_new s_fig8' (Function.update ec Q rc) wb'
                  (Function.update epExp (s.mir.epoch Q + 2) rc) hinv')

end CryptoGames.LibsignalSM.Proofs.Refinement
