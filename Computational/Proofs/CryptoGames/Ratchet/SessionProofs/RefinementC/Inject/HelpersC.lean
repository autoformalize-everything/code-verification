/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Defs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliverInject
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementC.Honest
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.RefinementWeak.Inject

/-!
# Inject step: shared C helpers

Shared `SimInvC` and `SimInvCX` lemmas for the `RefinementC` inject/deliver subcases, adapting the
weak-refinement inject helpers without salt binding.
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

/-- An honest entry's header fields match those of the wire, and the entry equals the wire's raw
record at its own salt `c.2.2.2`. -/
theorem honestEntryInvC_eq_raw (P : Params PQ PQC) (Inv : PQ → Prop) (Dh : DHFun BV256 Pt)
    (encT : Pt → PublicKey) (epExp : ℕ → BV256) {w : Bytes} {c : Fig8C Pt}
    (hinv : HonestEntryInvC P Inv Dh encT epExp (w, c)) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body)) :
    h.messageVersion = currentVersion ∧ h.senderRatchetKey = encT (Dh.dh (epExp c.1.1) Dh.base) ∧
    h.counter.toNat + 1 = c.2.1 ∧
    c = ((c.1.1, some (Dh.dh (epExp c.1.1) Dh.base)),
      (h.counter.toNat + 1,
        ((w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), c.2.2.2))) := by
  rcases hinv with ⟨_, _, _, hraw, _, _, hT, h₀, body₀, hparse₀, hver, hsrk, hctr, _⟩
  rcases Prod.mk.inj (Option.some.inj (hparse.symm.trans hparse₀)) with ⟨rfl, rfl⟩
  refine ⟨hver, hsrk, hctr, ?_⟩
  rcases c with ⟨⟨_, _⟩, ⟨_, ⟨_, _⟩⟩⟩; dsimp only at hT hctr hraw ⊢; rw [hT, ← hctr, hraw]

theorem mkC_eq_raw_of_honest_epochC (P : Params PQ PQC) (Inv : PQ → Prop) (Dh : DHFun BV256 Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (hinj : Function.Injective encT)
    (epExp : ℕ → BV256) (s : SimState PQ Pt ℓ) (Q : Party)
    (w : Bytes) (h : SignalHeader) (body : Bytes) (pq_st pq' : PQ) (salt : Salt) (t : ℕ) {T : Pt}
    (hdecT : decT h.senderRatchetKey = some T) (hencT : encT T = h.senderRatchetKey)
    (hhon : ∀ wc ∈ s.honest, HonestEntryInvC P Inv Dh encT epExp wc)
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (hspqr : P.spqr.recv pq_st h.pqRatchet = .ok (pq', salt))
    (hpan : P.spqr.recvPanics pq_st h.pqRatchet = false)
    (ht : ∀ wc ∈ s.honest, wc.1 = w → Party.senderOf wc.2.1.1 = Q.other → wc.2.1.1 = t)
    (hpqInv : Inv pq_st) :
    let ser := w.take (w.length - 8)
    let tag := bytesToWord64LE (w.drop (w.length - 8))
    let i := h.counter.toNat + 1
    let honestC := (s.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
    (match honestC with
      | some c => if c.2.2.2 = effectiveHkdfSalt32 salt then c
        else ((t, decT h.senderRatchetKey), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
      | none => ((t, decT h.senderRatchetKey), (i, ((ser, tag), effectiveHkdfSalt32 salt)))) =
      ((t, decT h.senderRatchetKey), (i, ((ser, tag), effectiveHkdfSalt32 salt))) := by
  intro ser tag i honestC; dsimp only [honestC]
  cases hfind : s.honest.find? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) with
  | none => rfl
  | some wc =>
    dsimp only [Option.map]; split
    next hsalt =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      rcases wc with ⟨w₀, c₀⟩; dsimp only at hpred; rcases hpred with ⟨rfl, hsend⟩
      rcases honestEntryInvC_eq_raw P Inv Dh encT epExp (hhon (w₀, c₀) hmem) hparse with ⟨_, hsrk, _, hc₀⟩
      have hdec_eq : decT h.senderRatchetKey = some (Dh.dh (epExp c₀.1.1) Dh.base) := by
        rw [hdecT, hinj (hencT.trans hsrk)]
      rw [hdec_eq, hc₀, ht (w₀, c₀) hmem rfl hsend, hsalt]
    next => rfl

theorem hspk_corr_of_simInvC (P : Params PQ PQC) (Inv : PQ → Prop) (ℓ : ℕ)
    (Dh : DHFun BV256 Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey) (qep q r : ℕ) (x₀ : BV256)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) Bytes) (s : SimState PQ Pt ℓ)
    (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BV256) (winBefore : ℕ → Bool) (epExp : ℕ → BV256)
    (hinv : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    {g₀ : GhostChain} (hg₀ : g₀ ∈ s.chains .A) (hnone : g₀.key.isNone = true) :
    (.B, 0) ∉ s.mir.corrs := fun hcorr => by
  have hf := hinv.hcorrB0 hcorr g₀ hg₀; rw [hnone] at hf; exact Bool.noConfusion hf

section HelpersCIntra

variable {P : Params PQ PQC} {Inv : PQ → Prop} {Dh : DHFun BV256 Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
  {qep q r : ℕ} {x₀ : BV256}
  {s_R : SM.GameState (GhostState PQ) (Plain ℓ) Bytes} {s : SimState PQ Pt ℓ}
  {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
  {ec : Party → BV256} {winBefore : ℕ → Bool} {epExp : ℕ → BV256}

private theorem resolveSim_knownChainC (hinj : Function.Injective encT)
    (hinv : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (Q : Party) (k : PublicKey) (ci : ℕ)
    (hfind : (s.chains Q).findIdx? (fun g => g.key == some k) = some ci) :
    let g := (s.chains Q).getD ci ⟨none, 0, 0, []⟩
    let spkKey := encT (Dh.dh x₀ Dh.base)
    let s_res := resolveSim spkKey s
    (s.chains Q)[ci]? = some g ∧ g.key = some k ∧
    (s_res.chains Q).findIdx? (fun g => g.key == some k) = some ci ∧
    (s_res.chains Q)[ci]? = some g ∧ (s_res.chains Q).getD ci ⟨none, 0, 0, []⟩ = g ∧
    ∀ i, fUpd s_res.chains Q ((s_res.chains Q).set ci (g.accept i)) =
      resolveSpkChains spkKey (fUpd s.chains Q ((s.chains Q).set ci (g.accept i))) := by
  intro g spkKey s_res
  rcases getElem?_of_findIdx_ghost (s.chains Q) k ci hfind with ⟨g', hg_elem, hg_key⟩
  have hg'_eq : g = g' := by simp [g, List.getD, hg_elem]
  subst hg'_eq
  have hg_mem : g ∈ s.chains Q := List.mem_of_getElem? hg_elem
  have hg_none : g.key.isNone = false := by rw [hg_key]; rfl
  rcases hinv.hchains_sync Q g hg_mem with ⟨hg_ep_le, _, hg_key_sync, _⟩
  simp only [hg_none, Bool.false_eq_true, ↓reduceIte, hg_key] at hg_key_sync
  have hk_eq : k = encT (Dh.dh (epExp g.epoch) Dh.base) := Option.some.inj hg_key_sync
  cases Q with
  | B =>
    have hresB : s_res.chains .B = s.chains .B := rfl
    refine ⟨hg_elem, hg_key, by rw [hresB, hfind], by rw [hresB, hg_elem],
      by simp [List.getD, hresB, hg_elem], fun i => by
        funext R; cases R <;> simp [s_res, resolveSim, resolveSpkChains, Function.update]⟩
  | A =>
    have hnodup : ((s.chains .A).map (·.epoch)).Nodup := by
      rw [hinv.hchainsA_ep]; exact epListA_nodup (s.mir.epoch .A / 2)
    have hpred_eq : ∀ g₀ ∈ s.chains .A,
        ((if g₀.key.isNone then { g₀ with key := some spkKey } else g₀).key == some k) =
          (g₀.key == some k) := fun g₀ hg₀ => by
      by_cases hnone : g₀.key.isNone = true
      · simp only [hnone, ↓reduceIte]
        have h1 : (g₀.key == some k) = false := by
          cases hk₀ : g₀.key with | none => rfl | some _ => rw [hk₀] at hnone; cases hnone
        rw [h1, beq_eq_false_iff_ne, ne_eq, Option.some.injEq]; intro hspk
        have hdh : Dh.dh (epExp 0) Dh.base = Dh.dh (epExp g.epoch) Dh.base :=
          hinj (by rw [hinv.hepExp0]; exact hspk.trans hk_eq)
        have hle_max : g.epoch ≤ max (maxActiveEp s.mir .A) (maxActiveEp s.mir .B) :=
          le_trans hg_ep_le (le_trans (by unfold maxActiveEp; omega) (le_max_left _ _))
        have hep0 : g.epoch = 0 := (hinv.hcoll 0 g.epoch (Nat.zero_le _) hle_max hdh).symm
        rcases List.mem_iff_getElem?.mp hg₀ with ⟨j, hj⟩
        have hj_lt : j < (s.chains .A).length := (List.getElem?_eq_some_iff.mp hj).1
        by_cases hj_ci : j = ci
        · subst hj_ci; have heq_g : g₀ = g := Option.some.inj (hj.symm.trans hg_elem)
          rw [heq_g, hg_none] at hnone; cases hnone
        · exact nodup_distinct_epoch hnodup hg_elem j hj_lt hj_ci g₀ hj
            ((hinv.hchainsA.1 g₀ hg₀ hnone).trans hep0.symm)
      · simp [hnone]
    have hresA : s_res.chains .A =
        (s.chains .A).map (fun g₀ => if g₀.key.isNone then { g₀ with key := some spkKey } else g₀) := rfl
    have helem_res : (s_res.chains .A)[ci]? = some g := by
      rw [hresA, List.getElem?_map, hg_elem]; simp [Option.map, hg_none]
    refine ⟨hg_elem, hg_key, by rw [hresA, findIdx?_map_eq_of_mem _ _ _ hpred_eq, hfind],
      helem_res, by simp [List.getD, helem_res], fun i => ?_⟩
    funext R
    cases R with
    | B => simp [s_res, resolveSim, resolveSpkChains, Function.update]
    | A =>
      simp only [s_res, resolveSim, resolveSpkChains, Function.update_self, ↓reduceIte]
      rw [List.map_set]; simp [accept_key, hg_none]

theorem receive_knownChain_expectedGhost_eqC (hinj : Function.Injective encT) (lam : Pt)
    (hid : idOf .A = P.idA ∧ idOf .B = P.idB)
    (hinv : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (Q : Party) (w : Bytes) (hw_len : ¬ w.length < 9) {h : SignalHeader} {body : Bytes}
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true)
    {pq' : PQ} {salt : Salt} (hspqr : P.spqr.recv (s.pq Q) h.pqRatchet = .ok (pq', salt))
    (hpan : P.spqr.recvPanics (s.pq Q) h.pqRatchet = false) {ci : ℕ}
    (hfind : (s.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = some ci)
    (T? : Option Pt) (hT : (T?.map encT).getD dummyKey = h.senderRatchetKey)
    (mir' : SM.GameState Unit (Plain ℓ) Bytes) (hmir_ep : mir'.epoch = s.mir.epoch)
    (hmir_idx : mir'.idx = s.mir.idx) (rc : BV256) :
    let g := (s.chains Q).getD ci ⟨none, 0, 0, []⟩
    let ser := w.take (w.length - 8)
    let tag := bytesToWord64LE (w.drop (w.length - 8))
    let i := h.counter.toNat + 1
    let c : Fig8C Pt := ((g.epoch, T?), i, (ser, tag), effectiveHkdfSalt32 salt)
    (g.rejects i = true → P.receive (s_R.st Q) w rc = none) ∧
    (g.rejects i = false →
      match (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive (s_fig8.st Q) c with
      | none => P.receive (s_R.st Q) w rc = none
      | some (st', t', i', (pub, m)) =>
        t' = g.epoch ∧ i' = i ∧
        pub = ⟨h.previousCounter, h.pqRatchet, effectiveHkdfSalt32 salt, h.addresses⟩ ∧
        (∃ v', st' = { (s_fig8.st Q) with vR := fUpd (s_fig8.st Q).vR g.epoch (some v') } ∧
          ChainSync (g.accept i) v') ∧
        ∃ m_raw : Bytes, m = padOrTruncatePlain ℓ m_raw ∧
          let s' : SimState PQ Pt ℓ :=
            { s with
              mir := mir', pq := fUpd s.pq Q pq', unackA := s.unackA && Q != Party.A,
              chains := fUpd s.chains Q ((s.chains Q).modify ci (·.accept i)) }
          P.receive (s_R.st Q) w rc =
            some (expectedGhost P Dh encPt (encT (Dh.dh x₀ Dh.base)) s' Q st' (ec Q), g.epoch, i, m_raw)) := by
  intro g ser tag i c
  set spkKey := encT (Dh.dh x₀ Dh.base); set s_res := resolveSim spkKey s; set st := s_fig8.st Q
  rcases resolveSim_knownChainC hinj hinv Q h.senderRatchetKey ci hfind with
    ⟨hg_elem, _, hfind_res, helem_res, _, hchains_res⟩
  rcases hinv.hchains_sync Q g (List.mem_of_getElem? hg_elem) with ⟨hg_ep_le, hrecv, _, v, hvR, hsync⟩
  have hg_ep_tcur : g.epoch ≤ st.tcur := by rw [hinv.htcur Q]; exact hg_ep_le
  have hdummy : ∀ g₀ ∈ s_res.chains Q, g₀.key = none → h.senderRatchetKey ≠ dummyKey := fun g₀ hg₀ hnone => by
    exfalso
    cases Q with
    | B => have hb := hinv.hchainsB_none g₀ hg₀; rw [hnone] at hb; cases hb
    | A =>
      change g₀ ∈ (s.chains .A).map (fun x => if x.key.isNone then { x with key := some spkKey } else x) at hg₀
      rcases List.mem_map.mp hg₀ with ⟨x, _, rfl⟩
      by_cases hx : x.key.isNone = true
      · simp [hx] at hnone
      · simp [hx] at hnone; rw [hnone] at hx; exact hx rfl
  have hnodup_res : ((s_res.chains Q).map (·.epoch)).Nodup := by
    dsimp only [s_res, resolveSim]; rw [resolveSpkChains_map_epoch spkKey s.chains Q]
    cases Q with
    | A => rw [hinv.hchainsA_ep]; exact epListA_nodup (s.mir.epoch .A / 2)
    | B => rw [hinv.hchainsB_ep]; exact epListB_nodup ((s.mir.epoch .B + 1) / 2)
  have hdistinct : ∀ j < (s_res.chains Q).length, j ≠ ci →
      ∀ g_j, (s_res.chains Q)[j]? = some g_j → g_j.epoch ≠ g.epoch :=
    fun j hj_lt hj_ne g_j hg_j => nodup_distinct_epoch hnodup_res helem_res j hj_lt hj_ne g_j hg_j
  letI : DecidableEq PQ := Classical.decEq PQ
  set g₀ := toGhost P s_res Q st
  set rk := if inReceiveOnlyEpoch s.mir Q then
      match st.γ with | .pub T => ((rootPRNG P.C.F encPt).up st.root (Dh.dh (ec Q) T)).1 | _ => g₀.session.rootKey
    else g₀.session.rootKey
  set sc := if inReceiveOnlyEpoch s.mir Q then
      match st.γ with
      | .pub T => some ⟨KeyPair.generate P.C (ec Q), ⟨((rootPRNG P.C.F encPt).up st.root (Dh.dh (ec Q) T)).2, 0⟩⟩
      | _ => g₀.session.senderChain
    else g₀.session.senderChain
  set pn := if inReceiveOnlyEpoch s.mir Q then
      match st.γ with | .pub _ => BitVec.ofNat 32 (s.mir.idx Q - 1) | _ => g₀.session.previousCounter
    else g₀.session.previousCounter
  have hstep := receive_knownChain_withEager_toGhost_eq P Dh encPt encT idOf lam hid s_res Q st
    (hinv.hst_id Q) w hw_len h body hparse haddrs pq' salt hspqr hpan ci hfind_res hdummy
    g helem_res hg_ep_tcur hrecv v hvR hsync T? hT hdistinct mir' (congrFun hmir_ep Q) rk sc pn rc
  dsimp only at hstep
  rw [hinv.hst_R Q, expectedGhost_eq_withEager P Dh encPt spkKey s Q st (ec Q)]
  refine ⟨hstep.1, fun hacc => ?_⟩
  have h2 := hstep.2 hacc
  cases hfig : (lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam).receive st c with
  | none => rw [hfig] at h2; exact h2
  | some res =>
    rcases res with ⟨st', t', i', pub, m⟩; rw [hfig] at h2
    rcases h2 with ⟨ht', hi', hpub, ⟨v', hst', hsync'⟩, m_raw, hm_raw, hrec⟩
    refine ⟨ht', hi', hpub, ⟨v', hst', hsync'⟩, m_raw, hm_raw, ?_⟩
    refine hrec.trans ?_; congr 1; congr 1
    rw [modify_eq_set_of_getElem? (s.chains Q) ci g (·.accept i) hg_elem]
    set s' : SimState PQ Pt ℓ :=
      { s with
        mir := mir', pq := fUpd s.pq Q pq', unackA := s.unackA && Q != Party.A,
        chains := fUpd s.chains Q ((s.chains Q).set ci (g.accept i)) }
    have hs_res' :
        ({ s_res with
          mir := mir', pq := fUpd s_res.pq Q pq', unackA := s_res.unackA && Q != Party.A,
          chains := fUpd s_res.chains Q ((s_res.chains Q).set ci (g.accept i)) } : SimState PQ Pt ℓ) =
        resolveSim spkKey s' := by simp only [s_res, s', resolveSim]; congr 1; exact hchains_res i
    rw [hs_res', expectedGhost_eq_withEager P Dh encPt spkKey s' Q st' (ec Q)]
    have hinWin_eq : inReceiveOnlyEpoch mir' Q = inReceiveOnlyEpoch s.mir Q := by
      unfold inReceiveOnlyEpoch; rw [hmir_ep]
    subst hst'
    congr 1 <;> { simp [g₀, rk, sc, pn, s', s_res, st, hinWin_eq, hmir_ep, hmir_idx, toGhost, resolveSim]; try rfl }

private theorem simInvC_inject_known_accept
    (hinv : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (Q : Party) (ci : ℕ) (g : GhostChain) (i : ℕ) (pq' : PQ)
    (hg_elem : (s.chains Q)[ci]? = some g) (v' : RatchetReceiverState BV256 BV256)
    (hsync' : ChainSync (g.accept i) v') (pos : SM.Pos) (hpos_ep : pos.epoch = g.epoch)
    (hpq' : Inv pq') :
    let st' : Fig8St Pt := { (s_fig8.st Q) with vR := fUpd (s_fig8.st Q).vR g.epoch (some v') }
    let mir' := s.mir.accept Q () pos
    let s' : SimState PQ Pt ℓ :=
      { s with
        mir := mir', pq := fUpd s.pq Q pq', unackA := s.unackA && Q != Party.A,
        chains := fUpd s.chains Q ((s.chains Q).modify ci (·.accept i)) }
    let s_fig8' := s_fig8.accept Q st' pos
    let s_R' := s_R.accept Q (expectedGhost P Dh encPt (encT (Dh.dh x₀ Dh.base)) s' Q st' (ec Q)) pos
    SimInvC P Inv ℓ Dh encPt encT qep q (r - 1) x₀ s_R' s' s_fig8' ec winBefore epExp := by
  intro st' mir' s' s_fig8' s_R'
  have hg_mem : g ∈ s.chains Q := List.mem_of_getElem? hg_elem
  rcases hinv.hchains_sync Q g hg_mem with ⟨hg_ep_le, hrecv, hg_key_sync, _⟩
  have hmir_ep : mir'.epoch = s.mir.epoch :=
    WP2A.I3.accept_epoch_eq_of_le s.mir Q () pos (by rw [hpos_ep]; exact hg_ep_le)
  have hmir_idx : mir'.idx = s.mir.idx := rfl
  have hinWin_eq : ∀ R, inReceiveOnlyEpoch mir' R = inReceiveOnlyEpoch s.mir R := fun R => by
    unfold inReceiveOnlyEpoch; rw [hmir_ep]
  have hmax_ep : ∀ R, maxActiveEp mir' R = maxActiveEp s.mir R := fun R => by
    unfold maxActiveEp; rw [hmir_ep, hinWin_eq R]
  have hmod_set : (s.chains Q).modify ci (·.accept i) = (s.chains Q).set ci (g.accept i) :=
    modify_eq_set_of_getElem? (s.chains Q) ci g (·.accept i) hg_elem
  have hchains_ep : ∀ R, (s'.chains R).map (·.epoch) = (s.chains R).map (·.epoch) := fun R => by
    dsimp only [s']; by_cases hR : R = Q
    · subst hR; rw [Function.update_self, hmod_set]; exact map_epoch_set_accept (s.chains R) ci g i hg_elem
    · rw [Function.update_of_ne hR]
  have hnodup : ((s.chains Q).map (·.epoch)).Nodup := by
    cases Q with
    | A => rw [hinv.hchainsA_ep]; exact epListA_nodup (s.mir.epoch .A / 2)
    | B => rw [hinv.hchainsB_ep]; exact epListB_nodup ((s.mir.epoch .B + 1) / 2)
  have hs'_eq : s' =
      { mir := s.mir.accept Q () pos, pq := fUpd s.pq Q pq', pn := s.pn,
        unackA := s.unackA && Q != Party.A, honest := s.honest,
        chains := fUpd s.chains Q ((s.chains Q).modify ci (·.accept i)), amb := s.amb, stopped := false } := by
    dsimp only [s', mir']; rw [hinv.hmeta.hstop]
  exact
    { hmeta := by rw [hs'_eq]; exact hinv.hmeta.accept_preserves Q _ st' pos _ _ _ _ _ _
      hcomp := comp_healedBy_false_accept s.mir 3 Q () pos hinv.hcomp
      hec := fun R hR => hinv.hec R (by rwa [hinWin_eq R] at hR)
      hwinBefore := hinv.hwinBefore
      hamb := by dsimp only [s']; have := hinv.hamb; omega
      hamb_strict := fun hpos => by dsimp only [s'] at hpos ⊢; rw [hmir_ep] at hpos; have := hinv.hamb_strict hpos; omega
      hidx_le := fun R => by dsimp only [s', mir', SM.GameState.accept, SM.GameState.delete]; have := hinv.hidx_le R; omega
      hhon_len := by dsimp only [s']; have := hinv.hhon_len; omega
      hep_le := fun R => by dsimp only [s']; rw [hmir_ep]; exact hinv.hep_le R
      hep_adj := fun R => by dsimp only [s']; rw [hinWin_eq R, hmir_ep]; exact hinv.hep_adj R
      hst_R := fun R => by
        dsimp only [s_R', s_fig8', SM.GameState.accept, SM.GameState.delete]
        by_cases hR : R = Q
        · subst hR; simp [Function.update_self]
        · simp only [Function.update_of_ne hR]; rw [hinv.hst_R R]; unfold expectedGhost
          have hresolve_R : (resolveSim (encT (Dh.dh x₀ Dh.base)) s').chains R =
              (resolveSim (encT (Dh.dh x₀ Dh.base)) s).chains R := by
            unfold resolveSim resolveSpkChains; cases R <;> cases Q <;> try contradiction
            · simp [s', Function.update_of_ne (by decide : Party.A ≠ Party.B)]
            · simp [s', Function.update_of_ne (by decide : Party.B ≠ Party.A)]
          have hunack_R : (R == Party.A && s'.unackA) = (R == Party.A && s.unackA) := by
            cases R <;> cases Q <;> simp [s'] at hR ⊢
          have htoGhost_R : toGhost P (resolveSim (encT (Dh.dh x₀ Dh.base)) s') R (s_fig8.st R) =
              toGhost P (resolveSim (encT (Dh.dh x₀ Dh.base)) s) R (s_fig8.st R) := by
            unfold toGhost
            simp only [resolveSim_mir, resolveSim_pn, resolveSim_unackA, resolveSim_pq, hunack_R, hresolve_R]
            dsimp only [s']; simp [congrFun hmir_ep R, Function.update_of_ne hR]
          dsimp only [s']; rw [hinWin_eq R, hmir_idx, htoGhost_R]
      hst_id := fun R => by
        dsimp only [s_fig8', SM.GameState.accept, SM.GameState.delete]
        by_cases hR : R = Q
        · subst hR; simp [Function.update_self, st', hinv.hst_id R]
        · simp [Function.update_of_ne hR, hinv.hst_id R]
      htcur := fun R => by
        dsimp only [s_fig8', s', SM.GameState.accept, SM.GameState.delete]; rw [hmir_ep]
        by_cases hR : R = Q
        · subst hR; simp [Function.update_self, st', hinv.htcur R]
        · simp [Function.update_of_ne hR, hinv.htcur R]
      hepExp0 := hinv.hepExp0
      hspur := fun R => by
        rcases hinv.hspur R with ⟨rk_base, T_base, h1, h2, h3⟩
        refine ⟨rk_base, T_base, fun hinw => ?_, fun hnot_inw => ?_, fun wc hwc hsend hle hnot_mem => ?_⟩
        · rw [hinWin_eq R] at hinw; dsimp only [s_fig8', s', SM.GameState.accept, SM.GameState.delete]; rw [hmir_ep]
          by_cases hR : R = Q
          · subst hR; simpa [Function.update_self, st'] using h1 hinw
          · simpa [Function.update_of_ne hR] using h1 hinw
        · rw [hinWin_eq R] at hnot_inw
          dsimp only [s_fig8', s', SM.GameState.accept, SM.GameState.delete]; rw [hmir_ep, hmir_idx]
          by_cases hR : R = Q
          · subst hR; simpa [Function.update_self, st'] using h2 hnot_inw
          · simpa [Function.update_of_ne hR] using h2 hnot_inw
        · dsimp only [s'] at hwc hle hnot_mem ⊢; rw [hmir_ep] at hle ⊢
          rw [hchains_ep R] at hnot_mem; rw [hmax_ep R]; exact h3 wc hwc hsend hle hnot_mem
      hchainsA := by
        dsimp only [s']; rw [hmir_ep]
        cases Q with
        | A => rw [Function.update_self, hmod_set]; exact chainsEpochInvA_set_accept hinv.hchainsA ci g i hg_elem
        | B => rw [Function.update_of_ne (by decide : Party.A ≠ Party.B)]; exact hinv.hchainsA
      hchainsA_ep := by rw [hchains_ep .A]; dsimp only [s']; rw [hmir_ep]; exact hinv.hchainsA_ep
      hchainsB_ep := by rw [hchains_ep .B]; dsimp only [s']; rw [hmir_ep]; exact hinv.hchainsB_ep
      hchainsB_none := fun g₀ hg₀ => by
        dsimp only [s'] at hg₀
        cases Q with
        | A => rw [Function.update_of_ne (by decide : Party.B ≠ Party.A)] at hg₀; exact hinv.hchainsB_none g₀ hg₀
        | B =>
          rw [Function.update_self, hmod_set] at hg₀
          rcases List.mem_or_eq_of_mem_set hg₀ with hg₀ | rfl
          · exact hinv.hchainsB_none g₀ hg₀
          · rw [accept_key]; exact hinv.hchainsB_none g hg_mem
      hcorrB0 := by dsimp only [s', mir']; exact hcorrB0_accept_modify hinv.hcorrB0
      hchains_sync := fun R g₀ hg₀ => by
        dsimp only [s', s_fig8', SM.GameState.accept, SM.GameState.delete] at hg₀ ⊢; rw [hmir_ep]
        by_cases hR : R = Q
        · subst hR; rw [Function.update_self, hmod_set] at hg₀; simp only [Function.update_self, st']
          rcases List.mem_iff_getElem?.mp hg₀ with ⟨j, hj⟩
          have hj_lt : j < (s.chains R).length := by simpa using (List.getElem?_eq_some_iff.mp hj).1
          by_cases hj_ci : j = ci
          · subst hj_ci; rw [List.getElem?_set_self hj_lt, Option.some.injEq] at hj; subst hj
            rw [accept_epoch, accept_key]
            exact ⟨hg_ep_le, hrecv, hg_key_sync, v', by simp [Function.update_self], hsync'⟩
          · rw [List.getElem?_set_ne (Ne.symm hj_ci)] at hj
            rcases hinv.hchains_sync R g₀ (List.mem_of_getElem? hj) with ⟨h1, h2, h3, v₀, hv₀, hsync₀⟩
            exact ⟨h1, h2, h3, v₀,
              by rw [Function.update_of_ne (nodup_distinct_epoch hnodup hg_elem j hj_lt hj_ci g₀ hj), hv₀], hsync₀⟩
        · rw [Function.update_of_ne hR] at hg₀; simp only [Function.update_of_ne hR]; exact hinv.hchains_sync R g₀ hg₀
      hhon := fun wc hwc => by dsimp only [s'] at hwc ⊢; rw [hmax_ep .A, hmax_ep .B, hmir_ep]; exact hinv.hhon wc hwc
      htrans_hon := fun rec_f hrec_f => hinv.htrans_hon rec_f (List.mem_of_mem_filter hrec_f)
      hcoll := fun t₁ t₂ ht₁ ht₂ hdh => by
        dsimp only [s'] at ht₁ ht₂; rw [hmax_ep .A, hmax_ep .B] at ht₁ ht₂; exact hinv.hcoll t₁ t₂ ht₁ ht₂ hdh
      hpqInv := fun R => by
        dsimp only [s']
        by_cases hR : R = Q
        · subst hR; simp [Function.update_self, hpq']
        · simp [Function.update_of_ne hR, hinv.hpqInv R] }

theorem expectedGhost_root_senderChain_of_posC
    (hinv : SimInvC P Inv ℓ Dh encPt encT qep q r x₀ s_R s s_fig8 ec winBefore epExp)
    (Q : Party) (rk_base : Ratchet.RootKey) (T_base : Pt)
    (hinw : inReceiveOnlyEpoch s.mir Q = true →
      (s_fig8.st Q).root = rk_base ∧ (s_fig8.st Q).γ = .pub T_base ∧
      T_base ≠ 0 ∧ epExp (s.mir.epoch Q + 1) = ec Q)
    (hninw : inReceiveOnlyEpoch s.mir Q = false →
      (s_fig8.st Q).γ = .exp (epExp (s.mir.epoch Q)) ∧
      (0 < s.mir.epoch Q →
        (s_fig8.st Q).root = (rootKdf P.C.F rk_base (encPt (Dh.dh (epExp (s.mir.epoch Q)) T_base))).1 ∧
        (s_fig8.st Q).curCkaMsg = some (Dh.dh (epExp (s.mir.epoch Q)) Dh.base)) ∧
      ∃ vS, (s_fig8.st Q).vS = some vS ∧ vS.lastIndex = s.mir.idx Q)
    (hpos : 0 < s.mir.epoch Q) :
    ∃ ck_prev idx_prev,
      (s_R.st Q).session.rootKey =
        (rootKdf P.C.F rk_base (encPt (Dh.dh (epExp (maxActiveEp s.mir Q)) T_base))).1 ∧
      (s_R.st Q).session.senderChain =
        some ⟨KeyPair.generate P.C (epExp (maxActiveEp s.mir Q)), ⟨ck_prev, idx_prev⟩⟩ := by
  rw [hinv.hst_R Q]
  by_cases hw : inReceiveOnlyEpoch s.mir Q = true
  · rcases hinw hw with ⟨hroot, hγ, _, hec_eq⟩
    rw [expectedGhost_of_inWin_true P Dh encPt _ s Q (s_fig8.st Q) (ec Q) T_base hw hγ,
      show maxActiveEp s.mir Q = s.mir.epoch Q + 1 by simp [maxActiveEp, hw], hec_eq, hroot]
    exact ⟨_, 0, rfl, rfl⟩
  · have hwf : inReceiveOnlyEpoch s.mir Q = false := Bool.eq_false_iff.mpr hw
    rcases hninw hwf with ⟨hγ, hpos_rk, ⟨vS, hvS, _⟩⟩; rcases hpos_rk hpos with ⟨hroot, _⟩
    rw [expectedGhost_of_inWin_false P Dh encPt _ s Q (s_fig8.st Q) (ec Q) hwf,
      show maxActiveEp s.mir Q = s.mir.epoch Q by simp [maxActiveEp, hwf]]
    unfold toGhost; dsimp only; rw [hroot, hγ, hvS]
    exact ⟨vS.chainKey, BitVec.ofNat 32 vS.lastIndex, rfl, rfl⟩

/-- Preserves `SimInvCX` at `r - 1` after a trivial accept on a known chain. -/
theorem simInvCX_inject_known_accept {InvN : ℕ → PQ → Prop} {sC : SStC}
    (hinv : SimInvCX P InvN ℓ Dh encPt encT idOf lam qep q r x₀ s_R sC s_fig8 ec winBefore epExp)
    (Q : Party) (ci : ℕ) (g : GhostChain) (i : ℕ) (pq' : PQ)
    (hg_elem : (sC.base.chains Q)[ci]? = some g) (v' : RatchetReceiverState BV256 BV256)
    (hsync' : ChainSync (g.accept i) v') (pos : SM.Pos) (hpos_ep : pos.epoch = g.epoch)
    (hpq' : InvB InvN q r pq') (s' : SimState PQ Pt ℓ)
    (hs' : s' = { sC.base with
        mir := sC.base.mir.accept Q () pos, pq := fUpd sC.base.pq Q pq',
        unackA := sC.base.unackA && Q != Party.A,
        chains := fUpd sC.base.chains Q ((sC.base.chains Q).modify ci (·.accept i)) })
    (s_fig8' : F8GS)
    (hs_fig8' : s_fig8' = s_fig8.accept Q
        { (s_fig8.st Q) with vR := fUpd (s_fig8.st Q).vR g.epoch (some v') } pos)
    (s_R' : GGS)
    (hs_R' : s_R' = s_R.accept Q (expectedGhost P Dh encPt (encT (Dh.dh x₀ Dh.base)) s' Q
        { (s_fig8.st Q) with vR := fUpd (s_fig8.st Q).vR g.epoch (some v') } (ec Q)) pos)
    (kept' : Party → Kept Pt)
    (hkept' : KeptInv P Dh encPt encT idOf lam { sC with base := s', kept := kept' } s_fig8')
    (hsync8' : EpochSync P Dh encPt encT idOf s'.honest sC.sent sC.snaps s_fig8' epExp) :
    SimInvCX P InvN ℓ Dh encPt encT idOf lam qep q (r - 1) x₀ s_R' { sC with base := s', kept := kept' }
      s_fig8' ec winBefore epExp := by
  subst hs' hs_fig8' hs_R'
  have hsimr := simInvC_inject_known_accept hinv.hsim Q ci g i pq' hg_elem v' hsync' pos hpos_ep hpq'
  dsimp only at hsimr
  have hmir_ep : (sC.base.mir.accept Q () pos).epoch = sC.base.mir.epoch :=
    WP2A.I3.accept_epoch_eq_of_le sC.base.mir Q () pos
      (by rw [hpos_ep]; exact (hinv.hsim.hchains_sync Q g (List.mem_of_getElem? hg_elem)).1)
  exact
    { hsim := SimInvC.mono hsimr (fun R => InvB.mono (Nat.sub_le r 1) (hsimr.hpqInv R))
      huniq := hinv.huniq, hkept := hkept', hsync := hsync8'
      hidx := fun wc hwc hep => by dsimp only at hwc hep ⊢; rw [hmir_ep] at hep; exact hinv.hidx wc hwc hep }

end HelpersCIntra

end CryptoGames.LibsignalSM.Proofs.Refinement
