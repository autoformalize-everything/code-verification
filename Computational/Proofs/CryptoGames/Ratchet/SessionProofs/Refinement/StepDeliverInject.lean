/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepBase
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.StepDeliver

/-!
# Per-query `CloseByState` step lemma for `inject`

**Checked by Lean.** No theorem of `Computational/Theorems/` unfolds a definition of this file, and
Lean's kernel checks every proof in it: you do not need to read it to trust those theorems.

Proves `closeByState_inject_step`, preserving `CloseByState` across `inject` queries under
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

/-! ## Public helper lemmas for `inject` -/

theorem lOnImage_some_of_parse (P : Params PQ PQC) (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (w : List (BitVec 8)) (h : SignalHeader) (rest : List (BitVec 8))
    (hl : ratchetKeyAdmissible P.codec decT encT w = true)
    (hlen : ¬ w.length < 9)
    (hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) = some (h, rest)) :
    ∃ T, decT h.senderRatchetKey = some T ∧ encT T = h.senderRatchetKey := by
  unfold ratchetKeyAdmissible at hl
  simp only [hlen, ↓reduceIte, hparse, Bool.and_eq_true, decide_eq_true_eq] at hl
  cases hdec : decT h.senderRatchetKey with
  | none => simp [hdec] at hl
  | some T => simp only [hdec, decide_eq_true_eq] at hl; exact ⟨T, rfl, hl.2⟩

theorem ratchetKeyAdmissible_length_lt (codec : SignalMessageProtoCodec)
    (decT : PublicKey → Option Pt) [DecidableEq PublicKey]
    (encT : Pt → PublicKey) (w : List (BitVec 8)) (h : SignalHeader) (rest : List (BitVec 8))
    (hl : ratchetKeyAdmissible codec decT encT w = true)
    (hlen : ¬ w.length < 9)
    (hparse : (signalWireCodec codec).parse (w.take (w.length - 8)) = some (h, rest)) :
    w.length < 2 ^ 32 := by
  unfold ratchetKeyAdmissible at hl
  simp only [hlen, ↓reduceIte, hparse, Bool.and_eq_true, decide_eq_true_eq] at hl
  exact hl.1

theorem simRecvUsesCoin_none (P : Params PQ PQC) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (Q : Party) (w : List (BitVec 8)) (isDel : Bool)
    (st : SimState PQ Pt ℓ × SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)) :
    simRecvUsesCoin P encT decT none Q w isDel st = false := by
  have hnone : ((none : Option ℕ) == some st.1.amb) = false := rfl
  unfold simRecvUsesCoin
  simp only [hnone, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  repeat' (first | rfl | split)

theorem expectedGhost_party (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (spkKey : PublicKey) (s : SimState PQ Pt ℓ)
    (Q : Party) (st : Fig8St Pt) (ecQ : BitVec 256) :
    (expectedGhost P Dh encPt spkKey s Q st ecQ).party = Q := by
  unfold expectedGhost; split
  · cases st.γ <;> rfl
  · rfl

theorem expectedGhost_pqRatchetState (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (spkKey : PublicKey) (s : SimState PQ Pt ℓ)
    (Q : Party) (st : Fig8St Pt) (ecQ : BitVec 256) :
    (expectedGhost P Dh encPt spkKey s Q st ecQ).session.pqRatchetState = s.pq Q := by
  unfold expectedGhost; split
  · cases st.γ <;> rfl
  · rfl

theorem findIdx?_map_eq_of_mem {α : Type} (l : List α) (f : α → α) (p : α → Bool)
    (h : ∀ x ∈ l, p (f x) = p x) :
    (l.map f).findIdx? p = l.findIdx? p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.findIdx?_cons, h a List.mem_cons_self,
      ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem eps0Cond_of_inject_epoch0' {St Msg C : Type} {s : SM.GameState St Msg C}
    {st' : St} {i : ℕ}
    (hsafe : s.safeInj 3 = true)
    (htriv : s.trivial 3 ⟨.B, 0, i⟩ = true)
    (hcomp : ∀ p ∈ s.comp, SM.healedBy s.tL 3 p.epoch = false)
    (hcorr : (.B, 0) ∉ s.corrs)
    (hi : 0 < i) :
    eps0Cond (s.accept .A st' ⟨.B, 0, i⟩) := by
  have hnot_heal : SM.healedBy s.tL 3 0 = false := by
    by_cases hmem : (⟨.B, 0, i⟩ : SM.Pos) ∈ s.comp
    · exact hcomp ⟨.B, 0, i⟩ hmem
    · have hnc : s.comp.contains ⟨.B, 0, i⟩ = false := by
        rw [List.contains_eq_mem, decide_eq_false_iff_not]; exact hmem
      unfold SM.GameState.trivial at htriv; dsimp only at htriv
      rw [hnc, Bool.false_or, Bool.and_eq_true] at htriv
      exact Bool.eq_false_iff.mpr (by simpa using htriv.2)
  have hB_pos : 0 < s.epoch .B := by
    cases htL : s.tL with
    | none => rw [htL] at hnot_heal; exact Bool.noConfusion hnot_heal
    | some l => unfold SM.GameState.safeInj SM.healedBy at hsafe; rw [htL, decide_eq_true_eq] at hsafe; omega
  refine Or.inl ⟨?_, hcorr, lt_of_lt_of_le hB_pos (accept_epoch_le s .A .B st' ⟨.B, 0, i⟩)⟩
  unfold SM.GameState.accept SM.GameState.delete; dsimp only; simp only [and_self, ↓reduceIte]; omega

theorem trivial_false_of_newChain_inject {St Msg C : Type} {s : SM.GameState St Msg C}
    (hsafe : s.safeInj 3 = true)
    (hcomp : ∀ p ∈ s.comp, SM.healedBy s.tL 3 p.epoch = false)
    (Q : Party) (pos : SM.Pos)
    (hpos : s.epoch Q ≤ pos.epoch) :
    s.trivial 3 pos = false :=
  trivial_false_of_safeInj hcomp hsafe (by cases Q <;> omega)

theorem modify_eq_set_of_getElem? {α : Type} (l : List α) (i : ℕ) (a : α) (f : α → α)
    (h : l[i]? = some a) :
    l.modify i f = l.set i (f a) := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
    | succ i => simp only [List.getElem?_cons_succ] at h; change x :: xs.modify i f = x :: xs.set i (f a); rw [ih i h]

theorem expectedGhost_eq_withEager (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (spkKey : PublicKey) (s : SimState PQ Pt ℓ)
    (Q : Party) (st : Fig8St Pt) (ecQ : BitVec 256) :
    let g₀ := toGhost P (resolveSim spkKey s) Q st
    let rk := if inReceiveOnlyEpoch s.mir Q then
      match st.γ with
      | .pub T => ((rootPRNG P.C.F encPt).up st.root (Dh.dh ecQ T)).1
      | _ => g₀.session.rootKey
    else g₀.session.rootKey
    let sc := if inReceiveOnlyEpoch s.mir Q then
      match st.γ with
      | .pub T => some ⟨KeyPair.generate P.C ecQ, ⟨((rootPRNG P.C.F encPt).up st.root (Dh.dh ecQ T)).2, 0⟩⟩
      | _ => g₀.session.senderChain
    else g₀.session.senderChain
    let pn := if inReceiveOnlyEpoch s.mir Q then
      match st.γ with
      | .pub _ => BitVec.ofNat 32 (s.mir.idx Q - 1)
      | _ => g₀.session.previousCounter
    else g₀.session.previousCounter
    expectedGhost P Dh encPt spkKey s Q st ecQ = withEager g₀ rk sc pn := by
  unfold expectedGhost; split
  · cases st.γ <;> rfl
  · rfl

theorem encT_injective {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    (hrtT : ∀ T, decT (encT T) = some T) : Function.Injective encT := fun T₁ T₂ h =>
  Option.some.inj (by rw [← hrtT T₁, ← hrtT T₂, h])

theorem expectedGhost_session_fields (P : Params PQ PQC) {ℓ : ℕ}
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (spkKey : PublicKey)
    (s : SimState PQ Pt ℓ) (Q : Party) (st : Fig8St Pt) (c_eager : BitVec 256) :
    let g := expectedGhost P Dh encPt spkKey s Q st c_eager
    g.party = Q ∧
    g.session.sessionVersion = BitVec.ofNat 32 currentVersion.toNat ∧
    g.session.localIdentity = idOfP P Q ∧
    g.session.remoteIdentity = some (idOfP P Q.other) ∧
    g.session.pqRatchetState = s.pq Q ∧
    g.session.receiverChains = ((resolveSim spkKey s).chains Q).map (toRecvChain st) := by
  dsimp only; rw [expectedGhost_eq_withEager P Dh encPt spkKey s Q st c_eager]
  exact ⟨rfl, rfl, by unfold toGhost withEager idOfP; cases Q <;> rfl,
    by unfold toGhost withEager idOfP Party.other; cases Q <;> rfl, rfl, rfl⟩

theorem resolveSim_chains_no_none' (spkKey : PublicKey) (s : SimState PQ Pt ℓ) (Q : Party)
    (hB : ∀ g ∈ s.chains .B, g.key.isNone = false) :
    ∀ g ∈ (resolveSim spkKey s).chains Q, g.key.isNone = false := by
  intro g hg; unfold resolveSim resolveSpkChains at hg; dsimp only at hg
  cases Q with
  | B => exact hB g hg
  | A =>
    simp only [beq_self_eq_true, ↓reduceIte, List.mem_map] at hg
    rcases hg with ⟨g₀, _, rfl⟩; cases hk : g₀.key <;> simp [hk]

theorem expectedGhost_findIdx_none_of_ne (P : Params PQ PQC) {ℓ : ℕ}
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (spkKey : PublicKey)
    (s : SimState PQ Pt ℓ) (Q : Party) (st : Fig8St Pt) (c_eager : BitVec 256)
    (hB : ∀ g ∈ s.chains .B, g.key.isNone = false)
    (srk : PublicKey) (hne : srk ≠ spkKey)
    (hfind : (s.chains Q).findIdx? (fun g => g.key == some srk) = none) :
    (expectedGhost P Dh encPt spkKey s Q st c_eager).session.receiverChains.findIdx?
      (fun c => c.senderRatchetKey == srk) = none := by
  have hrc := (expectedGhost_session_fields P Dh encPt spkKey s Q st c_eager).2.2.2.2.2
  have hnn := resolveSim_chains_no_none' spkKey s Q hB
  rw [hrc, findIdx_toRecvChain_gen st _ srk (fun g hg hgn => by have := hnn g hg; simp [hgn] at this)]
  unfold resolveSim resolveSpkChains; dsimp only
  cases Q with
  | B => exact hfind
  | A =>
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [findIdx?_map_eq_of_mem _ _ _ (fun g _ => by
      cases hk : g.key with
      | none => simp [Option.isNone, beq_iff_eq, hne.symm]
      | some _ => simp [Option.isNone, hk]), hfind]

theorem sendsIn_succ_false_of_inWin_false {ℓ : ℕ}
    (mir : SM.GameState Unit (Plain ℓ) (List (BitVec 8))) (Q : Party)
    (h : inReceiveOnlyEpoch mir Q = false) :
    Q.sendsIn (mir.epoch Q + 1) = false := by
  unfold inReceiveOnlyEpoch at h; rw [Bool.not_eq_false'] at h
  exact sendsIn_succ_of_sendsIn Q (mir.epoch Q) h

/-! ## Internal context, shared helpers, and unified `inject` step cases -/

private structure InjCtx (Pt PQ PQC : Type) (ℓ : ℕ) where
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

private abbrev InjCtx.sess (c : InjCtx Pt PQ PQC ℓ) := libsignalSessionScheme c.P ℓ c.encPt c.lam
private abbrev InjCtx.cfgR1 (c : InjCtx Pt PQ PQC ℓ) :=
  configR1OnCurve (St := GhostState PQ) (Msg := Plain ℓ) (ratchetKeyAdmissible c.P.codec c.decT c.encT)
private abbrev InjCtx.cfgD0 (c : InjCtx Pt PQ PQC ℓ) :=
  configEpoch0Distinguisher (PQ := PQ) (ℓ := ℓ) (ratchetKeyAdmissible c.P.codec c.decT c.encT)
private abbrev InjCtx.sm (c : InjCtx Pt PQ PQC ℓ) :=
  lFig8 c.Dh c.encPt c.P.C c.P.codec ℓ c.encT c.idOf 25000 c.lam
private abbrev InjCtx.spk (c : InjCtx Pt PQ PQC ℓ) (x₀ : BitVec 256) := c.encT (c.Dh.dh x₀ c.Dh.base)

private abbrev InjCtx.Close (c : InjCtx Pt PQ PQC ℓ) {α : Type} (post : α → Bool)
    (comp : SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) α)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (s : SimState PQ Pt ℓ) (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) :=
  CloseByState c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep c.q c.δ post comp s_R s s_fig8 ec winBefore

private abbrev InjCtx.Inv (c : InjCtx Pt PQ PQC ℓ) (r : ℕ) (x₀ : BitVec 256)
    (s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (s : SimState PQ Pt ℓ) (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (winBefore : ℕ → Bool) (epExp : ℕ → BitVec 256) :=
  SimInv c.P ℓ c.Dh c.encPt c.encT c.qep c.q r x₀ s_R s s_fig8 ec winBefore epExp

private structure InjState (c : InjCtx Pt PQ PQC ℓ) (α : Type) (post : α → Bool) (r : ℕ) where
  Q : Party
  w : List (BitVec 8)
  cont : Option (RecvResult (Plain ℓ)) →
    SM.AdversaryComp (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)) α
  x₀ : BitVec 256
  s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))
  s : SimState PQ Pt ℓ
  s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)
  ec : Party → BitVec 256
  winBefore : ℕ → Bool
  epExp : ℕ → BitVec 256
  hinv : c.Inv r x₀ s_R s s_fig8 ec winBefore epExp
  ih : ∀ ans s_R' s' s_fig8' ec' winBefore' epExp',
    c.Inv (r - 1) x₀ s_R' s' s_fig8' ec' winBefore' epExp' →
    c.Close post (cont ans) s_R' s' s_fig8' ec' winBefore'

private abbrev InjState.Goal {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r) :=
  c.Close post
    (liftM (OracleSpec.query (spec := unifSpec + SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)))
      (.inr (.inl (.inr (st.Q, st.w))))) >>= st.cont)
    st.s_R st.s st.s_fig8 st.ec st.winBefore

private abbrev InjState.guardB {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r) : Bool :=
  (st.s.mir.inTransit st.Q.other st.w).isSome || !(st.s.mir.safeInj 3) ||
    !(ratchetKeyAdmissible c.P.codec c.decT c.encT st.w)

private theorem inj_guard_parts {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r) (hg : st.guardB = false) :
    (st.s.mir.inTransit st.Q.other st.w).isSome = false ∧
    st.s.mir.safeInj 3 = true ∧
    ratchetKeyAdmissible c.P.codec c.decT c.encT st.w = true := by
  unfold InjState.guardB at hg
  cases h1 : (st.s.mir.inTransit st.Q.other st.w).isSome <;>
    cases h2 : st.s.mir.safeInj 3 <;>
    cases h3 : ratchetKeyAdmissible c.P.codec c.decT c.encT st.w <;> simp_all

private theorem inj_guardR_eq {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r) :
    (st.s_R.win || (st.s_R.inTransit st.Q.other st.w).isSome || !(st.s_R.safeInj 3) ||
      !(c.cfgR1.injOK st.w)) = st.guardB := by
  rw [st.hinv.hmeta.hwin_R, st.hinv.hmeta.inTransit_R_isSome, st.hinv.hmeta.safeInj_R]; rfl

private theorem inj_guardD0_eq {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r) :
    (st.s_R.win || (st.s_R.inTransit st.Q.other st.w).isSome || !(st.s_R.safeInj 3) ||
      !(c.cfgD0.injOK st.w)) = st.guardB := inj_guardR_eq st

private theorem inj_dummy_of_no_none {cs : List GhostChain} (hnn : ∀ g ∈ cs, g.key.isNone = false)
    (k : PublicKey) : ∀ g ∈ cs, g.key = none → k ≠ dummyKey := fun g hg hgn => by
  have := hnn g hg; simp [hgn] at this

private theorem stepSimEager_inject_noCoin (c : InjCtx Pt PQ PQC ℓ) (k : Option ℕ)
    (Q : Party) (w : List (BitVec 8))
    (s : SimState PQ Pt ℓ) (s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec : Party → BitVec 256) (hec : ValidEagerCoins s.mir ec)
    (huse : simRecvUsesCoin c.P c.encT c.decT k Q w false (s, s_fig8) = false)
    (res : Option (SM.RecvResult (Plain ℓ)) ×
      (SimState PQ Pt ℓ × SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)))
    (hres : simRecvStep c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k Q w false 0 (s, s_fig8) = res)
    (hep : res.2.1.mir.epoch = s.mir.epoch) :
    stepSimEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k (.inl (.inr (Q, w))) (s, s_fig8) ec =
      pure (res.1, (res.2, ec)) := by
  change stepSimEagerInject c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k Q w (s, s_fig8) ec = _
  rw [stepSimEager_inject_eq_eager]; unfold simRecvStepEager
  simp only [huse, Bool.false_eq_true, ↓reduceIte, hres]
  rw [updateAllEagerCoins_same_inWin s.mir res.2.1.mir ec
    (by simp [inReceiveOnlyEpoch, hep]) (by simp [inReceiveOnlyEpoch, hep]) hec, pure_bind]

private theorem injClose_const_rc_same_amb {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r)
    (s_R' : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (s' : SimState PQ Pt ℓ) (s_fig8' : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ec' : Party → BitVec 256) (ans : Option (RecvResult (Plain ℓ)))
    (hD0 : stepR c.sess 3 c.qep c.cfgD0 (.inl (.inr (st.Q, st.w))) st.s_R =
      stepR c.sess 3 c.qep c.cfgR1 (.inl (.inr (st.Q, st.w))) st.s_R)
    (hR : stepR c.sess 3 c.qep c.cfgR1 (.inl (.inr (st.Q, st.w))) st.s_R =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => pure (ans, s_R')))
    (hSim : stepSimEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none
      (.inl (.inr (st.Q, st.w))) (st.s, st.s_fig8) st.ec = pure (ans, ((s', s_fig8'), ec')))
    (hSimK : ∀ idx, ¬ idx < st.s.amb →
      stepSimEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some idx)
        (.inl (.inr (st.Q, st.w))) (st.s, st.s_fig8) st.ec = pure (ans, ((s', s_fig8'), ec')))
    (hamb : s'.amb = st.s.amb) (hrem : remWin c.qep s'.mir ≤ remWin c.qep st.s.mir)
    (hcont : c.Close post (st.cont ans) s_R' s' s_fig8' ec' st.winBefore) :
    st.Goal := by
  unfold InjState.Goal InjCtx.Close CloseByState
  refine closeByRefines_congr_all ?_ ?_ ?_ ?_
    (closeByRefines_mono_d (stepSlack_mono c.P c.encPt c.Dh c.q c.qep c.δ hrem) hcont)
  · rw [runRCont_inr_bind, hR]; simp only [bind_assoc, pure_bind]; exact OracleComp.evalDist_bind_const _ _
  · simp only [runSimEager_inr_bind, hSim, pure_bind]
  · intro idx _
    exact evalDist_runWinAt_inr_same_amb_pure c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
      (.inl (.inr (st.Q, st.w))) st.cont (st.s, st.s_fig8) st.ec ans (s', s_fig8') ec' hamb hSimK st.winBefore idx
  · rw [runRCont_inr_bind, hD0, hR]; simp only [bind_assoc, pure_bind]; exact OracleComp.evalDist_bind_const _ _

private theorem injClose_both_win_const_rc {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r)
    (s_R' : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (s' : SimState PQ Pt ℓ) (s_fig8' : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt))
    (ans : Option (RecvResult (Plain ℓ)))
    (hR : stepR c.sess 3 c.qep c.cfgR1 (.inl (.inr (st.Q, st.w))) st.s_R =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => pure (ans, s_R')))
    (hSim : stepSimEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none
      (.inl (.inr (st.Q, st.w))) (st.s, st.s_fig8) st.ec = pure (ans, ((s', s_fig8'), st.ec)))
    (hwin_R : s_R'.win = true) (hwin_f : s_fig8'.win = true) :
    st.Goal := by
  unfold InjState.Goal InjCtx.Close CloseByState
  refine closeByRefines_of_both_win_eq_one (c.q + 1) _ _ _ _ _ ?_ ?_
  · rw [runRCont_inr_bind, hR]; simp only [bind_assoc, pure_bind]
    rw [congrFun (congrArg DFunLike.coe (OracleComp.evalDist_bind_const ($ᵗ BitVec 256) _)) {true}]
    exact evalDist_runRCont_win_true c.sess 3 c.qep c.cfgR1 (st.cont ans) s_R' hwin_R _ (fun _ hz => by simp [hz])
  · simp only [runSimEager_inr_bind, hSim, pure_bind]
    exact evalDist_runSimEager_win_true c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none
      (st.cont ans) (s', s_fig8') st.ec hwin_f _ (fun _ hz => by simp [hz])

private theorem injClose_eps0_const_rc {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r)
    (s_R' : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8)))
    (ans : Option (RecvResult (Plain ℓ)))
    (hD0 : stepR c.sess 3 c.qep c.cfgD0 (.inl (.inr (st.Q, st.w))) st.s_R =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => pure (ans, s_R')))
    (heps0 : eps0Cond s_R') :
    st.Goal := by
  unfold InjState.Goal InjCtx.Close CloseByState
  refine closeByRefines_of_eps0_eq_one ?_
  rw [runRCont_inr_bind, hD0]; simp only [bind_assoc, pure_bind]
  rw [congrFun (congrArg DFunLike.coe (OracleComp.evalDist_bind_const ($ᵗ BitVec 256) _)) {true}]
  exact evalDist_runRCont_eps0_true c.sess 3 c.qep c.cfgD0 (st.cont ans) s_R' heps0 _
    (fun _ hz => by rcases hz with ⟨h1, h2, _⟩ | ⟨h1, h2⟩ <;> simp [h1, h2])

private theorem injClose_win_at_amb {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r) (hr : 0 < r)
    (hstop0 : (simRecvStepEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
      (some st.s.amb) st.Q st.w false (st.s, st.s_fig8) st.ec).2.1.stopped = true)
    (hw0 : (simRecvStepEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
      (some st.s.amb) st.Q st.w false (st.s, st.s_fig8) st.ec).2.2.win = true) :
    st.Goal := by
  unfold InjState.Goal InjCtx.Close CloseByState
  refine closeByRefines_of_win_eq_one (k₀ := st.s.amb + 1)
    (Finset.mem_range.mpr (by have := st.hinv.hamb; omega)) ?_
  unfold runWinAt
  simp only [Nat.lt_irrefl, ↓reduceIte, runSimEager_inr_bind, bind_assoc]
  rw [evalDist_stepSimEager_inject_stopped c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
    (some st.s.amb) st.Q st.w st.cont (st.s, st.s_fig8) st.ec hstop0, hw0]
  simp

private theorem injClose_reject_same {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r) (hguard : st.guardB = false)
    (hrcv : ∀ rc, c.P.receive (st.s_R.st st.Q) st.w rc = none)
    (huse : ∀ k, simRecvUsesCoin c.P c.encT c.decT k st.Q st.w false (st.s, st.s_fig8) = false)
    (hres : ∀ k, simRecvStep c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k st.Q st.w false 0
      (st.s, st.s_fig8) = (some .rejected, (st.s, st.s_fig8))) :
    st.Goal := by
  have hguard_R := (inj_guardR_eq st).trans hguard
  have hstepR : stepR c.sess 3 c.qep c.cfgR1 (.inl (.inr (st.Q, st.w))) st.s_R =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => pure (some .rejected, st.s_R)) := by
    rw [stepR_inject_eq]; simp only [hguard_R, Bool.false_eq_true, ↓reduceIte]; congr 1; funext rc
    have hr : c.sess.receive (st.s_R.st st.Q) st.w rc = none := by
      unfold InjCtx.sess libsignalSessionScheme; dsimp only; rw [hrcv rc]; rfl
    unfold injectRPure; simp only [hguard_R, Bool.false_eq_true, ↓reduceIte, hr]
  exact injClose_const_rc_same_amb st st.s_R st.s st.s_fig8 st.ec (some .rejected)
    (stepR_inject_configD0_eq_configR1OnCurve c.P ℓ c.encPt c.lam
      (ratchetKeyAdmissible c.P.codec c.decT c.encT) c.qep st.Q st.w st.s_R
      (Or.inr fun rc _ _ _ _ h => by unfold libsignalSessionScheme at h; dsimp only at h; rw [hrcv rc] at h; cases h))
    hstepR
    (stepSimEager_inject_noCoin c none st.Q st.w st.s st.s_fig8 st.ec st.hinv.hec (huse none) _ (hres none) rfl)
    (fun idx _ => stepSimEager_inject_noCoin c (some idx) st.Q st.w st.s st.s_fig8 st.ec st.hinv.hec
      (huse (some idx)) _ (hres (some idx)) rfl)
    rfl le_rfl (st.ih _ st.s_R st.s st.s_fig8 st.ec st.winBefore st.epExp
      (simInv_mono_r c.P ℓ c.Dh c.encPt c.encT c.qep c.q (r - 1) r (Nat.sub_le r 1) _ _ _ _ _ _ _ st.hinv))

private theorem injClose_amb_reject {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r) (hr : 0 < r) (hguard : st.guardB = false)
    (hrcv : ∀ rc, c.P.receive (st.s_R.st st.Q) st.w rc = none)
    (hstop0 : (simRecvStepEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
      (some st.s.amb) st.Q st.w false (st.s, st.s_fig8) st.ec).2.1.stopped = true)
    (hnone : stepSimEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none
      (.inl (.inr (st.Q, st.w))) (st.s, st.s_fig8) st.ec =
      pure (some .rejected, (({ st.s with amb := st.s.amb + 1 }, st.s_fig8), st.ec))) :
    st.Goal := by
  cases hw0 : (simRecvStepEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
      (some st.s.amb) st.Q st.w false (st.s, st.s_fig8) st.ec).2.2.win with
  | true => exact injClose_win_at_amb st hr hstop0 hw0
  | false =>
    have hguard_R := (inj_guardR_eq st).trans hguard
    have hguard_D0 := (inj_guardD0_eq st).trans hguard
    have hrcv_s : ∀ rc, c.sess.receive (st.s_R.st st.Q) st.w rc = none := fun rc => by
      unfold InjCtx.sess libsignalSessionScheme; dsimp only; rw [hrcv rc]; rfl
    have hstepR : stepR c.sess 3 c.qep c.cfgR1 (.inl (.inr (st.Q, st.w))) st.s_R =
        (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => pure (some .rejected, st.s_R)) := by
      rw [stepR_inject_eq]; simp only [hguard_R, Bool.false_eq_true, ↓reduceIte]; congr 1; funext rc
      unfold injectRPure; simp [hguard_R, hrcv_s rc]
    have hstepD0 : stepR c.sess 3 c.qep c.cfgD0 (.inl (.inr (st.Q, st.w))) st.s_R =
        (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => pure (some .rejected, st.s_R)) := by
      rw [stepR_inject_eq]; simp only [hguard_D0, Bool.false_eq_true, ↓reduceIte]; congr 1; funext rc
      unfold injectRPure; simp [hguard_D0, hrcv_s rc]
    let wb' : ℕ → Bool := fun j => if j = st.s.amb then false else st.winBefore j
    have hinv' : c.Inv (r - 1) st.x₀ st.s_R { st.s with amb := st.s.amb + 1 } st.s_fig8 st.ec wb' st.epExp :=
      { st.hinv with
        hmeta := { st.hinv.hmeta with hstop := st.hinv.hmeta.hstop }
        hwinBefore := fun j hj => by
          dsimp only [wb'] at hj ⊢; by_cases h0 : j = st.s.amb
          · simp [h0]
          · simp only [h0, ↓reduceIte]; exact st.hinv.hwinBefore j (by omega)
        hamb := by have := st.hinv.hamb; dsimp only; omega
        hamb_strict := fun h => by have := st.hinv.hamb_strict h; dsimp only; omega
        hidx_le := fun R => by have := st.hinv.hidx_le R; dsimp only; omega
        hhon_len := by have := st.hinv.hhon_len; dsimp only; omega }
    have hih := st.ih (some .rejected) st.s_R { st.s with amb := st.s.amb + 1 } st.s_fig8 st.ec wb' st.epExp hinv'
    unfold InjState.Goal InjCtx.Close CloseByState at hih ⊢
    refine closeByRefines_congr_all ?_ ?_ ?_ ?_ hih
    · rw [runRCont_inr_bind, hstepR]; simp only [bind_assoc, pure_bind]; exact OracleComp.evalDist_bind_const _ _
    · rw [runSimEager_inr_bind, hnone]; simp only [pure_bind]
    · intro idx _
      have h := evalDist_runWinAt_inr_inject_amb c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep
        st.Q st.w st.cont (st.s, st.s_fig8) st.ec hstop0 hnone st.winBefore idx
      dsimp only at h; rwa [hw0] at h
    · rw [runRCont_inr_bind, hstepD0]; simp only [bind_assoc, pure_bind]; exact OracleComp.evalDist_bind_const _ _

private theorem mkC_eq_raw_of_honest_epoch (c : InjCtx Pt PQ PQC ℓ) (hinj : Function.Injective c.encT)
    (epExp : ℕ → BitVec 256) (s : SimState PQ Pt ℓ) (Q : Party) (w : List (BitVec 8))
    (h : SignalHeader) (body : List (BitVec 8)) (pq_st pq' : PQ) (salt : Salt) (t : ℕ) {T : Pt}
    (hdecT : c.decT h.senderRatchetKey = some T) (hencT : c.encT T = h.senderRatchetKey)
    (hhon : ∀ wc ∈ s.honest, HonestEntryInv c.P c.Dh c.encT epExp wc)
    (hparse : (signalWireCodec c.P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (hspqr : c.P.spqr.recv pq_st h.pqRatchet = .ok (pq', salt))
    (ht : ∀ wc ∈ s.honest, wc.1 = w → Party.senderOf wc.2.1.1 = Q.other → wc.2.1.1 = t) :
    let ser := w.take (w.length - 8); let tag := bytesToWord64LE (w.drop (w.length - 8)); let i := h.counter.toNat + 1
    let honestC := (s.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
    (match honestC with
      | some cf => if cf.2.2.2 = effectiveHkdfSalt32 salt then cf else ((t, c.decT h.senderRatchetKey), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
      | none => ((t, c.decT h.senderRatchetKey), (i, ((ser, tag), effectiveHkdfSalt32 salt)))) =
      ((t, c.decT h.senderRatchetKey), (i, ((ser, tag), effectiveHkdfSalt32 salt))) := by
  intro ser tag i honestC; dsimp only [honestC]
  cases hfind : s.honest.find? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) with
  | none => rfl
  | some wc =>
    dsimp only [Option.map]; split
    · have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind; simp only [Bool.and_eq_true, beq_iff_eq] at hpred
      rcases wc with ⟨w₀, c₀⟩; dsimp only at hpred; rcases hpred with ⟨rfl, hsend⟩
      rcases honestEntryInv_eq_raw c.P c.Dh c.encT epExp (hhon _ hmem) hparse hspqr with ⟨_, hsrk, _, _, hc₀⟩
      rw [show c.decT h.senderRatchetKey = some (c.Dh.dh (epExp c₀.1.1) c.Dh.base) by
        rw [hdecT, hinj (hencT.trans hsrk)], hc₀, ht _ hmem rfl hsend]
    · rfl

private theorem resolveSim_knownChain (c : InjCtx Pt PQ PQC ℓ) (hinj : Function.Injective c.encT)
    {r : ℕ} {x₀ : BitVec 256} {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))}
    {s : SimState PQ Pt ℓ} {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : c.Inv r x₀ s_R s s_fig8 ec winBefore epExp) (Q : Party) (k : PublicKey) (ci : ℕ)
    (hfind : (s.chains Q).findIdx? (fun g => g.key == some k) = some ci) :
    let g := (s.chains Q).getD ci ⟨none, 0, 0, []⟩
    let s_res := resolveSim (c.spk x₀) s
    (s.chains Q)[ci]? = some g ∧ g.key = some k ∧
    (s_res.chains Q).findIdx? (fun g => g.key == some k) = some ci ∧
    (s_res.chains Q)[ci]? = some g ∧ (s_res.chains Q).getD ci ⟨none, 0, 0, []⟩ = g ∧
    ∀ i, Function.update s_res.chains Q ((s_res.chains Q).set ci (g.accept i)) =
      resolveSpkChains (c.spk x₀) (Function.update s.chains Q ((s.chains Q).set ci (g.accept i))) := by
  intro g s_res
  rcases getElem?_of_findIdx_ghost (s.chains Q) k ci hfind with ⟨g', hg_elem, hg_key⟩
  have hg'_eq : g = g' := by simp [g, List.getD, hg_elem]
  subst hg'_eq
  have hg_none : g.key.isNone = false := by rw [hg_key]; rfl
  rcases hinv.hchains_sync Q g (List.mem_of_getElem? hg_elem) with ⟨hg_ep_le, _, hg_key_sync, _⟩
  simp only [hg_none, Bool.false_eq_true, ↓reduceIte, hg_key] at hg_key_sync
  have hk_eq := Option.some.inj hg_key_sync
  cases Q with
  | B =>
    exact ⟨hg_elem, hg_key, hfind, hg_elem, by simp [s_res, resolveSim, resolveSpkChains, List.getD, hg_elem], fun i => by
      funext R; cases R <;> simp [s_res, resolveSim, resolveSpkChains, Function.update]⟩
  | A =>
    have hnodup : ((s.chains .A).map (·.epoch)).Nodup := by rw [hinv.hchainsA_ep]; exact epListA_nodup _
    have hpred_eq : ∀ g₀ ∈ s.chains .A,
        ((if g₀.key.isNone then { g₀ with key := some (c.spk x₀) } else g₀).key == some k) = (g₀.key == some k) := by
      intro g₀ hg₀
      by_cases hnone : g₀.key.isNone = true
      · simp only [hnone, ↓reduceIte]
        have h1 : (g₀.key == some k) = false := by cases hk₀ : g₀.key <;> simp_all
        rw [h1, beq_eq_false_iff_ne, ne_eq, Option.some.injEq]; intro hspk
        have hep0 : g.epoch = 0 := (hinv.hcoll 0 g.epoch (Nat.zero_le _)
          (le_trans hg_ep_le (le_trans (by unfold maxActiveEp; omega) (le_max_left _ _)))
          (hinj (by rw [hinv.hepExp0]; exact hspk.trans hk_eq))).symm
        rcases List.mem_iff_getElem?.mp hg₀ with ⟨j, hj⟩
        by_cases hj_ci : j = ci
        · subst hj_ci; have := Option.some.inj (hj.symm.trans hg_elem); rw [this, hg_none] at hnone; cases hnone
        · exact nodup_distinct_epoch hnodup hg_elem j (List.getElem?_eq_some_iff.mp hj).1 hj_ci g₀ hj
            ((hinv.hchainsA.1 g₀ hg₀ hnone).trans hep0.symm)
      · simp [hnone]
    have hfind_res : (s_res.chains .A).findIdx? (fun g => g.key == some k) = some ci := by
      change ((s.chains .A).map _).findIdx? _ = _; rw [findIdx?_map_eq_of_mem _ _ _ hpred_eq, hfind]
    have helem_res : (s_res.chains .A)[ci]? = some g := by
      change ((s.chains .A).map _)[ci]? = _; rw [List.getElem?_map, hg_elem]; simp [Option.map, hg_none]
    refine ⟨hg_elem, hg_key, hfind_res, helem_res, by simp [List.getD, helem_res], fun i => ?_⟩
    funext R; cases R with
    | B => simp [s_res, resolveSim, resolveSpkChains, Function.update]
    | A =>
      simp only [s_res, resolveSim, resolveSpkChains, Function.update_self, ↓reduceIte]
      rw [List.map_set]; simp [accept_key, hg_none]

private theorem receive_knownChain_expectedGhost_eq (c : InjCtx Pt PQ PQC ℓ)
    (hinj : Function.Injective c.encT) (hid : c.idOf .A = c.P.idA ∧ c.idOf .B = c.P.idB)
    {r : ℕ} {x₀ : BitVec 256} {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))}
    {s : SimState PQ Pt ℓ} {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : c.Inv r x₀ s_R s s_fig8 ec winBefore epExp)
    (Q : Party) (w : List (BitVec 8)) (hw_len : ¬ w.length < 9) (h : SignalHeader) (body : List (BitVec 8))
    (hparse : (signalWireCodec c.P.codec).parse (w.take (w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (c.P.expectedAddrs Q) = true)
    (pq' : PQ) (salt : Salt) (hspqr : c.P.spqr.recv (s.pq Q) h.pqRatchet = .ok (pq', salt))
    (hnpR : c.P.spqr.recvPanics (s.pq Q) h.pqRatchet = false) (ci : ℕ)
    (hfind : (s.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = some ci)
    (T? : Option Pt) (hT : (T?.map c.encT).getD dummyKey = h.senderRatchetKey)
    (mir' : SM.GameState Unit (Plain ℓ) (List (BitVec 8))) (hmir_ep : mir'.epoch = s.mir.epoch)
    (hmir_idx : mir'.idx = s.mir.idx) (rc : BitVec 256) :
    let g := (s.chains Q).getD ci ⟨none, 0, 0, []⟩
    let cf : Fig8C Pt := ((g.epoch, T?), h.counter.toNat + 1,
      (w.take (w.length - 8), bytesToWord64LE (w.drop (w.length - 8))), effectiveHkdfSalt32 salt)
    (g.rejects (h.counter.toNat + 1) = true → c.P.receive (s_R.st Q) w rc = none) ∧
    (g.rejects (h.counter.toNat + 1) = false →
      match c.sm.receive (s_fig8.st Q) cf with
      | none => c.P.receive (s_R.st Q) w rc = none
      | some (st', t', i', (pub, m)) =>
        t' = g.epoch ∧ i' = h.counter.toNat + 1 ∧
        pub = ⟨h.previousCounter, h.pqRatchet, effectiveHkdfSalt32 salt, h.addresses⟩ ∧
        (∃ v', st' = { (s_fig8.st Q) with vR := Function.update (s_fig8.st Q).vR g.epoch (some v') } ∧
          ChainSync (g.accept (h.counter.toNat + 1)) v') ∧
        ∃ m_raw : List (BitVec 8), m = padOrTruncatePlain ℓ m_raw ∧
          let s' : SimState PQ Pt ℓ :=
            { s with
              mir := mir', pq := Function.update s.pq Q pq', unackA := s.unackA && Q != Party.A,
              chains := Function.update s.chains Q ((s.chains Q).modify ci (·.accept (h.counter.toNat + 1))) }
          c.P.receive (s_R.st Q) w rc =
            some (expectedGhost c.P c.Dh c.encPt (c.spk x₀) s' Q st' (ec Q), g.epoch, h.counter.toNat + 1, m_raw)) := by
  intro g cf
  set s_res := resolveSim (c.spk x₀) s; set st := s_fig8.st Q
  rcases resolveSim_knownChain c hinj hinv Q h.senderRatchetKey ci hfind with
    ⟨hg_elem, _, hfind_res, helem_res, _, hchains_res⟩
  rcases hinv.hchains_sync Q g (List.mem_of_getElem? hg_elem) with ⟨hg_ep_le, hrecv, _, v, hvR, hsync⟩
  have hdummy := inj_dummy_of_no_none (resolveSim_chains_no_none' (c.spk x₀) s Q hinv.hchainsB_none) h.senderRatchetKey
  have hnodup_res : ((s_res.chains Q).map (·.epoch)).Nodup := by
    dsimp only [s_res, resolveSim]; rw [resolveSpkChains_map_epoch (c.spk x₀) s.chains Q]
    cases Q with
    | A => rw [hinv.hchainsA_ep]; exact epListA_nodup _
    | B => rw [hinv.hchainsB_ep]; exact epListB_nodup _
  letI : DecidableEq PQ := Classical.decEq PQ
  set g₀ := toGhost c.P s_res Q st
  set rk := if inReceiveOnlyEpoch s.mir Q then
    match st.γ with | .pub T => ((rootPRNG c.P.C.F c.encPt).up st.root (c.Dh.dh (ec Q) T)).1 | _ => g₀.session.rootKey
    else g₀.session.rootKey
  set sc := if inReceiveOnlyEpoch s.mir Q then
    match st.γ with
    | .pub T => some ⟨KeyPair.generate c.P.C (ec Q), ⟨((rootPRNG c.P.C.F c.encPt).up st.root (c.Dh.dh (ec Q) T)).2, 0⟩⟩
    | _ => g₀.session.senderChain
    else g₀.session.senderChain
  set pn := if inReceiveOnlyEpoch s.mir Q then
    match st.γ with | .pub _ => BitVec.ofNat 32 (s.mir.idx Q - 1) | _ => g₀.session.previousCounter
    else g₀.session.previousCounter
  have hst_R_eq : s_R.st Q = withEager g₀ rk sc pn := by
    rw [hinv.hst_R Q]; exact expectedGhost_eq_withEager c.P c.Dh c.encPt (c.spk x₀) s Q st (ec Q)
  have hstep := receive_knownChain_withEager_toGhost_eq c.P c.Dh c.encPt c.encT c.idOf c.lam hid s_res Q st
    (hinv.hst_id Q) w hw_len h body hparse haddrs pq' salt hspqr hnpR ci hfind_res hdummy
    g helem_res (by rw [hinv.htcur Q]; exact hg_ep_le) hrecv v hvR hsync T? hT
    (nodup_distinct_epoch hnodup_res helem_res) mir' (congrFun hmir_ep Q) rk sc pn rc
  dsimp only at hstep; rw [hst_R_eq]; refine ⟨hstep.1, fun hacc => ?_⟩
  have h2 := hstep.2 hacc
  cases hfig : c.sm.receive st cf with
  | none => rw [hfig] at h2; exact h2
  | some res =>
    rcases res with ⟨st', t', i', pub, m⟩; rw [hfig] at h2
    rcases h2 with ⟨ht', hi', hpub, ⟨v', hst', hsync'⟩, m_raw, hm_raw, hrec⟩
    refine ⟨ht', hi', hpub, ⟨v', hst', hsync'⟩, m_raw, hm_raw, ?_⟩
    rw [hrec]; congr 2; rw [modify_eq_set_of_getElem? (s.chains Q) ci g _ hg_elem]
    set s' : SimState PQ Pt ℓ :=
      { s with
        mir := mir', pq := Function.update s.pq Q pq', unackA := s.unackA && Q != Party.A,
        chains := Function.update s.chains Q ((s.chains Q).set ci (g.accept (h.counter.toNat + 1))) }
    have hs_res' : ({ s_res with
        mir := mir', pq := Function.update s_res.pq Q pq', unackA := s_res.unackA && Q != Party.A,
        chains := Function.update s_res.chains Q ((s_res.chains Q).set ci (g.accept (h.counter.toNat + 1))) } : SimState PQ Pt ℓ) =
        resolveSim (c.spk x₀) s' := by
      simp only [s_res, s', resolveSim]; congr 1; exact hchains_res _
    rw [hs_res', expectedGhost_eq_withEager c.P c.Dh c.encPt (c.spk x₀) s' Q st' (ec Q)]
    have hinWin_eq : inReceiveOnlyEpoch mir' Q = inReceiveOnlyEpoch s.mir Q := by unfold inReceiveOnlyEpoch; rw [hmir_ep]
    subst hst'
    congr 1 <;> simp [g₀, rk, sc, pn, s', s_res, st, hinWin_eq, hmir_ep, hmir_idx, toGhost, resolveSim] <;> rfl

private theorem injClose_knownChain {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r) (hinj : Function.Injective c.encT)
    (hid : c.idOf .A = c.P.idA ∧ c.idOf .B = c.P.idB)
    (hguard : st.guardB = false) (hlen : ¬ st.w.length < 9)
    {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec c.P.codec).parse (st.w.take (st.w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (c.P.expectedAddrs st.Q) = true)
    {pq' : PQ} {salt : Salt} (hspqr : c.P.spqr.recv (st.s.pq st.Q) h.pqRatchet = .ok (pq', salt))
    (hnpR : c.P.spqr.recvPanics (st.s.pq st.Q) h.pqRatchet = false) {ci : ℕ}
    (hfind : (st.s.chains st.Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = some ci) :
    st.Goal := by
  rcases inj_guard_parts st hguard with ⟨htr_mir, hsafe_mir, himg⟩
  rcases lOnImage_some_of_parse c.P c.decT c.encT st.w h body himg hlen hparse with ⟨T, hdecT, hencT⟩
  have hT : ((c.decT h.senderRatchetKey).map c.encT).getD dummyKey = h.senderRatchetKey := by
    rw [hdecT, Option.map_some, Option.getD_some, hencT]
  let g := (st.s.chains st.Q).getD ci ⟨none, 0, 0, []⟩
  rcases getElem?_of_findIdx_ghost (st.s.chains st.Q) h.senderRatchetKey ci hfind with ⟨g', hg_elem', hg_key'⟩
  have hg_eq : g = g' := by simp [g, List.getD, hg_elem']
  have hg_elem : (st.s.chains st.Q)[ci]? = some g := by rw [hg_eq, hg_elem']
  have hg_key : g.key = some h.senderRatchetKey := by rw [hg_eq, hg_key']
  rcases st.hinv.hchains_sync st.Q g (List.mem_of_getElem? hg_elem) with ⟨hg_ep_le, _, hg_key_sync, _⟩
  simp only [hg_key, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hg_key_sync
  have hsrk_eq := Option.some.inj hg_key_sync
  let i := h.counter.toNat + 1; let ser := st.w.take (st.w.length - 8); let tag := bytesToWord64LE (st.w.drop (st.w.length - 8))
  let cf : Fig8C Pt := ((g.epoch, c.decT h.senderRatchetKey), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
  let c_mk : Fig8C Pt :=
    match (st.s.honest.find? fun wc => wc.1 == st.w && Party.senderOf wc.2.1.1 == st.Q.other).map (·.2) with
    | some c₀ => if c₀.2.2.2 = effectiveHkdfSalt32 salt then c₀ else cf | none => cf
  have hmkC : c_mk = cf := mkC_eq_raw_of_honest_epoch c hinj st.epExp st.s st.Q st.w h body (st.s.pq st.Q) pq' salt
    g.epoch hdecT hencT (fun wc hwc => (st.hinv.hhon wc hwc).1) hparse hspqr (fun wc hwc hwc_w _ => by
      rcases wc with ⟨w₀, c₀⟩; dsimp only at hwc_w ⊢; subst w₀
      rcases honestEntryInv_eq_raw c.P c.Dh c.encT st.epExp (st.hinv.hhon _ hwc).1 hparse hspqr with ⟨_, hsrk₀, _, _, _⟩
      have hle_g : g.epoch ≤ max (maxActiveEp st.s.mir .A) (maxActiveEp st.s.mir .B) := by
        have h1 : g.epoch ≤ maxActiveEp st.s.mir st.Q := le_trans hg_ep_le (by unfold maxActiveEp; omega)
        cases hQ : st.Q <;> rw [hQ] at h1
        · exact le_trans h1 (le_max_left _ _)
        · exact le_trans h1 (le_max_right _ _)
      exact st.hinv.hcoll c₀.1.1 g.epoch (st.hinv.hhon _ hwc).2.1 hle_g (hinj (hsrk₀.symm.trans hsrk_eq)))
  have htoWire : LibsignalSim.toWire cf = st.w :=
    toWire_raw_eq st.w hlen g.epoch (c.decT h.senderRatchetKey) i (effectiveHkdfSalt32 salt)
  have hfwd := fwdPure_of_inTransit_false c.sm 3 (c.qep + 1) SM.Config.h1 st.s st.Q st.w cf st.s_fig8
    (fun wc hwc => (st.hinv.hhon wc hwc).1.1) htoWire htr_mir
  have hguard_fig8 : (st.s_fig8.win || (st.s_fig8.inTransit st.Q.other cf).isSome || !(st.s_fig8.safeInj 3)) = false := by
    rw [st.hinv.hmeta.hwin_fig8, inTransit_fig8_isSome_of_toWire st.hinv.hmeta st.Q st.w cf htoWire htr_mir,
      st.hinv.hmeta.safeInj_fig8, hsafe_mir]; rfl
  have hguard_R := (inj_guardR_eq st).trans hguard
  have huse : ∀ k, simRecvUsesCoin c.P c.encT c.decT k st.Q st.w false (st.s, st.s_fig8) = false := fun k => by
    unfold simRecvUsesCoin; simp [st.hinv.hmeta.hstop, st.hinv.hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hfind]
  let pos : SM.Pos := ⟨st.Q.other, g.epoch, i⟩; let mir' := st.s.mir.accept st.Q () pos
  have hmir_ep := accept_epoch_eq_of_le st.s.mir st.Q () pos hg_ep_le
  have hstep_all := fun rc => receive_knownChain_expectedGhost_eq c hinj hid st.hinv st.Q st.w hlen h body hparse
    haddrs pq' salt hspqr hnpR ci hfind (c.decT h.senderRatchetKey) hT mir' hmir_ep rfl rc
  by_cases hrej : g.rejects i = true
  · exact injClose_reject_same st hguard (fun rc => (hstep_all rc).1 hrej) huse (fun k => by
      unfold simRecvStep
      simp only [st.hinv.hmeta.hstop, st.hinv.hmeta.hwin_mir, hguard, Bool.false_eq_true, ↓reduceIte,
        Bool.false_and, Bool.not_false, Bool.not_true, hlen, hparse, haddrs, hspqr, hfind,
        show ((st.s.chains st.Q).getD ci ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1) = true from hrej]; rfl)
  · have hrej_f := Bool.eq_false_iff.mpr hrej
    cases hfig : c.sm.receive (st.s_fig8.st st.Q) cf with
    | none =>
      have hinj_f : injectPure c.sm 3 (c.qep + 1) SM.Config.h1 st.Q cf st.s_fig8 = (some .rejected, st.s_fig8) := by
        unfold injectPure; simp only [hguard_fig8, Bool.false_eq_true, ↓reduceIte, hfig]
      exact injClose_reject_same st hguard
        (fun rc => by have h2 := (hstep_all rc).2 hrej_f; dsimp only at h2; rwa [hfig] at h2) huse (fun k => by
          unfold simRecvStep
          simp only [st.hinv.hmeta.hstop, st.hinv.hmeta.hwin_mir, hguard, Bool.false_eq_true, ↓reduceIte,
            Bool.false_and, Bool.not_false, Bool.not_true, hlen, hparse, haddrs, hspqr, hfind,
            show ((st.s.chains st.Q).getD ci ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1) = false from hrej_f]
          change (let z := fwdPure c.sm 3 (c.qep + 1) SM.Config.h1 st.s st.Q c_mk st.s_fig8
                  let a := onAnswerPure c.qep st.Q st.w false (some ci) h.senderRatchetKey pq' z.1 st.s
                  (a.1, (a.2, z.2))) = _
          rw [hmkC, hfwd, hinj_f]; rfl)
    | some res_fig =>
      rcases res_fig with ⟨st', t', i', pub, m⟩
      have h2_0 := (hstep_all 0).2 hrej_f; dsimp only at h2_0; rw [hfig] at h2_0
      rcases h2_0 with ⟨ht', hi', _, ⟨v', hst', hsync'⟩, _, _, _⟩; subst ht' hi'
      have hnot_gt : ¬ (c.qep + 1 < g.epoch) := by have := st.hinv.hep_le st.Q; omega
      have hnot_gt_f : ¬ ((c.qep + 1) + 1 < g.epoch) := by omega
      let s' : SimState PQ Pt ℓ :=
        { st.s with
          mir := mir', pq := Function.update st.s.pq st.Q pq', unackA := st.s.unackA && st.Q != Party.A,
          chains := Function.update st.s.chains st.Q ((st.s.chains st.Q).modify ci (·.accept i)) }
      let st_R' := expectedGhost c.P c.Dh c.encPt (c.spk st.x₀) s' st.Q st' (st.ec st.Q)
      have hrcv_R : ∀ rc, c.sess.receive (st.s_R.st st.Q) st.w rc = some (st_R', g.epoch, i, m) := fun rc => by
        have h2 := (hstep_all rc).2 hrej_f; dsimp only at h2; rw [hfig] at h2
        rcases h2 with ⟨_, _, _, _, m_raw, hm_raw, hrec⟩
        unfold InjCtx.sess libsignalSessionScheme; dsimp only; rw [hrec]; simp [hm_raw, st_R', s', g, i]
      by_cases htriv : st.s.mir.trivial 3 pos = true
      · let s_fig8' := st.s_fig8.accept st.Q st' pos; let s_R' := st.s_R.accept st.Q st_R' pos
        have htriv_R : st.s_R.trivial 3 pos = true := by rw [st.hinv.hmeta.trivial_R, htriv]
        have htriv_f : st.s_fig8.trivial 3 pos = true := by rw [st.hinv.hmeta.trivial_fig8, htriv]
        have hinj_f : injectPure c.sm 3 (c.qep + 1) SM.Config.h1 st.Q cf st.s_fig8 =
            (some (.accepted g.epoch i (some (pub, m))), s_fig8') := by
          unfold injectPure
          simp only [hguard_fig8, Bool.false_eq_true, ↓reduceIte, hfig,
            show ¬ (c.qep + 1 + 1 < ((st.s.chains st.Q).getD ci ⟨none, 0, 0, []⟩).epoch) from hnot_gt_f,
            show st.s_fig8.trivial 3 ⟨st.Q.other, ((st.s.chains st.Q).getD ci ⟨none, 0, 0, []⟩).epoch, h.counter.toNat + 1⟩ = true from htriv_f]; rfl
        have hstep_sim : ∀ k, simRecvStep c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k st.Q st.w false 0
            (st.s, st.s_fig8) = (some (.accepted g.epoch i (some m)), (s', s_fig8')) := fun k => by
          unfold simRecvStep
          simp only [st.hinv.hmeta.hstop, st.hinv.hmeta.hwin_mir, hguard, Bool.false_eq_true, ↓reduceIte,
            Bool.false_and, Bool.not_false, Bool.not_true, hlen, hparse, haddrs, hspqr, hfind,
            show ((st.s.chains st.Q).getD ci ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1) = false from hrej_f]
          change (let z := fwdPure c.sm 3 (c.qep + 1) SM.Config.h1 st.s st.Q c_mk st.s_fig8
                  let a := onAnswerPure c.qep st.Q st.w false (some ci) h.senderRatchetKey pq' z.1 st.s
                  (a.1, (a.2, z.2))) = _
          rw [hmkC, hfwd, hinj_f]; unfold onAnswerPure onAcceptPure
          simp only [hnot_gt, show st.s.mir.trivial 3 ⟨st.Q.other, g.epoch, i⟩ = true from htriv, ↓reduceIte]; rfl
        have hstepR : stepR c.sess 3 c.qep c.cfgR1 (.inl (.inr (st.Q, st.w))) st.s_R =
            (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => pure (some (.accepted g.epoch i (some m)), s_R')) := by
          rw [stepR_inject_eq]; simp only [hguard_R, Bool.false_eq_true, ↓reduceIte]; congr 1; funext rc
          unfold injectRPure; simp only [hguard_R, Bool.false_eq_true, ↓reduceIte, hrcv_R rc, hnot_gt,
            show st.s_R.trivial 3 ⟨st.Q.other, g.epoch, i⟩ = true from htriv_R]; rfl
        have hD0 : stepR c.sess 3 c.qep c.cfgD0 (.inl (.inr (st.Q, st.w))) st.s_R =
            stepR c.sess 3 c.qep c.cfgR1 (.inl (.inr (st.Q, st.w))) st.s_R :=
          stepR_inject_configD0_eq_configR1OnCurve c.P ℓ c.encPt c.lam
            (ratchetKeyAdmissible c.P.codec c.decT c.encT) c.qep st.Q st.w st.s_R
            (Or.inr fun rc _ _ _ _ hrcv => by rw [hrcv_R rc] at hrcv; cases hrcv; exact Or.inr (Or.inl htriv_R))
        have hinv' : c.Inv (r - 1) st.x₀ s_R' s' s_fig8' st.ec st.winBefore st.epExp := by
          subst hst'
          have hmod := modify_eq_set_of_getElem? (st.s.chains st.Q) ci g (·.accept i) hg_elem
          simpa only [s', s_R', s_fig8', st_R', hmod] using
            simInv_accept_knownChain c.P ℓ c.Dh c.encPt c.encT c.qep c.q st.hinv st.Q ci g i pq' hg_elem v' hsync' pos hg_ep_le
        exact injClose_const_rc_same_amb st s_R' s' s_fig8' st.ec (some (.accepted g.epoch i (some m))) hD0 hstepR
          (stepSimEager_inject_noCoin c none st.Q st.w st.s st.s_fig8 st.ec st.hinv.hec (huse none) _ (hstep_sim none) hmir_ep)
          (fun idx _ => stepSimEager_inject_noCoin c (some idx) st.Q st.w st.s st.s_fig8 st.ec st.hinv.hec
            (huse (some idx)) _ (hstep_sim (some idx)) hmir_ep)
          rfl (by unfold remWin; rw [winCount_accept_of_le st.s.mir st.Q () pos hg_ep_le])
          (st.ih _ s_R' s' s_fig8' st.ec st.winBefore st.epExp hinv')
      · have htriv_f := Bool.eq_false_iff.mpr htriv
        have htriv_R : st.s_R.trivial 3 pos = false := by rw [st.hinv.hmeta.trivial_R, htriv_f]
        have htriv_fig8 : st.s_fig8.trivial 3 pos = false := by rw [st.hinv.hmeta.trivial_fig8, htriv_f]
        let s_fig8' := { st.s_fig8 with win := true }
        have hinj_f : injectPure c.sm 3 (c.qep + 1) SM.Config.h1 st.Q cf st.s_fig8 = (some .rejected, s_fig8') := by
          unfold injectPure
          simp only [hguard_fig8, Bool.false_eq_true, ↓reduceIte, hfig,
            show ¬ (c.qep + 1 + 1 < ((st.s.chains st.Q).getD ci ⟨none, 0, 0, []⟩).epoch) from hnot_gt_f,
            show st.s_fig8.trivial 3 ⟨st.Q.other, ((st.s.chains st.Q).getD ci ⟨none, 0, 0, []⟩).epoch, h.counter.toNat + 1⟩ = false from htriv_fig8]; rfl
        have hstep_sim : simRecvStep c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none st.Q st.w false 0
            (st.s, st.s_fig8) = (some .rejected, (st.s, s_fig8')) := by
          unfold simRecvStep
          simp only [st.hinv.hmeta.hstop, st.hinv.hmeta.hwin_mir, hguard, Bool.false_eq_true, ↓reduceIte,
            Bool.false_and, Bool.not_false, Bool.not_true, hlen, hparse, haddrs, hspqr, hfind,
            show ((st.s.chains st.Q).getD ci ⟨none, 0, 0, []⟩).rejects (h.counter.toNat + 1) = false from hrej_f]
          change (let z := fwdPure c.sm 3 (c.qep + 1) SM.Config.h1 st.s st.Q c_mk st.s_fig8
                  let a := onAnswerPure c.qep st.Q st.w false (some ci) h.senderRatchetKey pq' z.1 st.s
                  (a.1, (a.2, z.2))) = _
          rw [hmkC, hfwd, hinj_f]; rfl
        have hstepR : stepR c.sess 3 c.qep c.cfgR1 (.inl (.inr (st.Q, st.w))) st.s_R =
            (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => pure (some .rejected, { st.s_R with win := true })) := by
          rw [stepR_inject_eq]; simp only [hguard_R, Bool.false_eq_true, ↓reduceIte]; congr 1; funext rc
          unfold injectRPure; simp only [hguard_R, Bool.false_eq_true, ↓reduceIte, hrcv_R rc, hnot_gt,
            show st.s_R.trivial 3 ⟨st.Q.other, g.epoch, i⟩ = false from htriv_R]; rfl
        exact injClose_both_win_const_rc st { st.s_R with win := true } st.s s_fig8' (some .rejected) hstepR
          (stepSimEager_inject_noCoin c none st.Q st.w st.s st.s_fig8 st.ec st.hinv.hec (huse none) _ hstep_sim rfl) rfl rfl

private theorem mkC_newChain_eq (c : InjCtx Pt PQ PQC ℓ) {r : ℕ} {x₀ : BitVec 256}
    {s_R : SM.GameState (GhostState PQ) (Plain ℓ) (List (BitVec 8))} {s : SimState PQ Pt ℓ}
    {s_fig8 : SM.GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)}
    {ec : Party → BitVec 256} {winBefore : ℕ → Bool} {epExp : ℕ → BitVec 256}
    (hinv : c.Inv r x₀ s_R s s_fig8 ec winBefore epExp) (hrtT : ∀ T, c.decT (c.encT T) = some T)
    (Q : Party) (w : List (BitVec 8)) {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec c.P.codec).parse (w.take (w.length - 8)) = some (h, body))
    {pq' : PQ} {salt : Salt} (hspqr : c.P.spqr.recv (s.pq Q) h.pqRatchet = .ok (pq', salt))
    (hevict : ((((s.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
      fun cf => decide (cf.1.1 ≠ s.mir.epoch Q + 1)) == some true) = false)
    (T : Pt) (hdecT : c.decT h.senderRatchetKey = some T) (hencT : c.encT T = h.senderRatchetKey) :
    let ser := w.take (w.length - 8); let tag := bytesToWord64LE (w.drop (w.length - 8)); let i := h.counter.toNat + 1
    let honestC := (s.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
    (match honestC with
     | some cf => if cf.2.2.2 = effectiveHkdfSalt32 salt then cf else ((s.mir.epoch Q + 1, some T), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
     | none => ((s.mir.epoch Q + 1, some T), (i, ((ser, tag), effectiveHkdfSalt32 salt)))) =
      ((s.mir.epoch Q + 1, some T), (i, ((ser, tag), effectiveHkdfSalt32 salt))) := by
  intro ser tag i honestC; have hinj := encT_injective hrtT; dsimp only [honestC]
  cases hfind_hon : s.honest.find? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other) with
  | none => rfl
  | some wc =>
    have hmem := List.mem_of_find?_eq_some hfind_hon
    have hpred := List.find?_some hfind_hon; simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases wc with ⟨w_c, c_h⟩; rcases hpred with ⟨hw_eq, _⟩; dsimp only at hw_eq; rw [hw_eq] at hmem
    simp only [hfind_hon, Option.map_some, beq_eq_false_iff_ne, Ne, Option.some.injEq, decide_eq_true_eq] at hevict
    have hc_ep : c_h.1.1 = s.mir.epoch Q + 1 := Decidable.of_not_not hevict
    have hraw := mkC_eq_raw_of_honest_epoch c hinj epExp s Q w h body (s.pq Q) pq' salt (s.mir.epoch Q + 1)
      hdecT hencT (fun wc' hwc' => (hinv.hhon wc' hwc').1) hparse hspqr (fun wc' hwc' hw' _ => by
        rcases wc' with ⟨w', c'⟩; dsimp only at hw' ⊢; rw [hw'] at hwc'
        have heq := honestEntryInv_unique c.P c.Dh c.encT hinj epExp (hinv.hhon _ hwc').1 (hinv.hhon _ hmem).1
          (hinv.hcoll c'.1.1 c_h.1.1 (hinv.hhon _ hwc').2.1 (hinv.hhon _ hmem).2.1)
        rw [heq, hc_ep])
    dsimp only at hraw; rwa [hfind_hon, Option.map_some, hdecT] at hraw

private theorem simRecvStepEager_inject_amb {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r) (hguard : st.guardB = false) (hlen : ¬ st.w.length < 9)
    {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec c.P.codec).parse (st.w.take (st.w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (c.P.expectedAddrs st.Q) = true)
    {pq' : PQ} {salt : Salt} (hspqr : c.P.spqr.recv (st.s.pq st.Q) h.pqRatchet = .ok (pq', salt))
    (hfind : (st.s.chains st.Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none)
    (hevict : ((((st.s.honest.find? fun wc => wc.1 == st.w && Party.senderOf wc.2.1.1 == st.Q.other).map (·.2)).map
      fun cf => decide (cf.1.1 ≠ st.s.mir.epoch st.Q + 1)) == some true) = false)
    (hzero : (c.decT h.senderRatchetKey == some 0) = false)
    (hamb_b : (inReceiveOnlyEpoch st.s.mir st.Q || (st.Q == Party.A && (st.s.chains st.Q).any (·.key.isNone))) = true) :
    (simRecvStepEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some st.s.amb) st.Q st.w false
      (st.s, st.s_fig8) st.ec).2.1.stopped = true ∧
    (simRecvStepEager c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep (some st.s.amb) st.Q st.w false
      (st.s, st.s_fig8) st.ec).2.2.win =
      if inReceiveOnlyEpoch st.s.mir st.Q then spurPtStep c.P c.Dh c.encPt c.decT st.Q st.w false (st.ec st.Q) (st.s, st.s_fig8)
      else false := by
  have hdiv : ((some st.s.amb : Option ℕ) == some st.s.amb) = true := beq_self_eq_true _
  have huse : simRecvUsesCoin c.P c.encT c.decT (some st.s.amb) st.Q st.w false (st.s, st.s_fig8) =
      inReceiveOnlyEpoch st.s.mir st.Q := by
    unfold simRecvUsesCoin
    simp only [st.hinv.hmeta.hstop, st.hinv.hmeta.hwin_mir, hguard, Bool.false_eq_true, ↓reduceIte,
      Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, hlen, hparse, haddrs, hspqr, hfind,
      hevict, hzero, hamb_b, hdiv, st.hinv.hmeta.hwin_fig8]
    cases inReceiveOnlyEpoch st.s.mir st.Q <;> rfl
  unfold simRecvStepEager; rw [huse]; unfold simRecvStep
  simp only [st.hinv.hmeta.hstop, st.hinv.hmeta.hwin_mir, hguard, Bool.false_eq_true, ↓reduceIte,
    Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, hlen, hparse, haddrs, hspqr, hfind,
    hevict, hzero, hamb_b, hdiv, huse]
  cases inReceiveOnlyEpoch st.s.mir st.Q <;> simp

private theorem injClose_evicted_honest {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r) (hX : X25519RealizesDh c.P.C c.Dh c.encPt c.encT)
    (hrtT : ∀ T, c.decT (c.encT T) = some T) (hguard : st.guardB = false) (hlen : ¬ st.w.length < 9)
    {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec c.P.codec).parse (st.w.take (st.w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (c.P.expectedAddrs st.Q) = true)
    {pq' : PQ} {salt : Salt} (hspqr : c.P.spqr.recv (st.s.pq st.Q) h.pqRatchet = .ok (pq', salt))
    (hfind : (st.s.chains st.Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none)
    (hevict : ((((st.s.honest.find? fun wc => wc.1 == st.w && Party.senderOf wc.2.1.1 == st.Q.other).map (·.2)).map
      fun cf => decide (cf.1.1 ≠ st.s.mir.epoch st.Q + 1)) == some true) = true) :
    st.Goal := by
  cases hfind_hon : st.s.honest.find? (fun wc => wc.1 == st.w && Party.senderOf wc.2.1.1 == st.Q.other) with
  | none => simp [hfind_hon] at hevict
  | some wc =>
    rcases wc with ⟨w_c, cf⟩
    have hmem := List.mem_of_find?_eq_some hfind_hon
    have hpred := List.find?_some hfind_hon; simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    rcases hpred with ⟨hw_eq, hsender⟩; subst hw_eq
    simp only [hfind_hon, Option.map_some, beq_iff_eq, Option.some.injEq, decide_eq_true_eq] at hevict
    rcases st.hinv.hhon (st.w, cf) hmem with ⟨hc_inv, _, _, _⟩
    rcases honestEntryInv_eq_raw c.P c.Dh c.encT st.epExp hc_inv hparse hspqr with ⟨_, hsrk, _, hsalt, _⟩
    exact injClose_reject_same st hguard
      (receive_evicted_expectedGhost_eq_none c.P ℓ c.Dh c.encPt c.encT c.qep c.q (encT_injective hrtT) hX st.hinv
        st.Q st.w cf hmem hsender hevict h body hlen hparse haddrs pq' salt hspqr hsalt hsrk hc_inv.2.2.1 hfind)
      (fun k => by unfold simRecvUsesCoin; simp [st.hinv.hmeta.hstop, st.hinv.hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hfind, hfind_hon, hevict])
      (fun k => by unfold simRecvStep; simp [st.hinv.hmeta.hstop, st.hinv.hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hfind, hfind_hon, hevict])

private theorem injClose_encT_zero {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r) (hX : X25519RealizesDh c.P.C c.Dh c.encPt c.encT)
    (hz : ∀ x, c.Dh.dh x 0 = 0) (hrtT : ∀ T, c.decT (c.encT T) = some T)
    (hguard : st.guardB = false) (hlen : ¬ st.w.length < 9)
    {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec c.P.codec).parse (st.w.take (st.w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (c.P.expectedAddrs st.Q) = true)
    {pq' : PQ} {salt : Salt} (hspqr : c.P.spqr.recv (st.s.pq st.Q) h.pqRatchet = .ok (pq', salt))
    (hfind : (st.s.chains st.Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none)
    (hevict : ((((st.s.honest.find? fun wc => wc.1 == st.w && Party.senderOf wc.2.1.1 == st.Q.other).map (·.2)).map
      fun cf => decide (cf.1.1 ≠ st.s.mir.epoch st.Q + 1)) == some true) = false)
    (hzero : (c.decT h.senderRatchetKey == some 0) = true) :
    st.Goal := by
  have hM := libX25519Rel_model hX; have hinj := encT_injective hrtT
  rcases lOnImage_some_of_parse c.P c.decT c.encT st.w h body (inj_guard_parts st hguard).2.2 hlen hparse with ⟨T, hdecT, hencT⟩
  have hT_eq : T = 0 := Option.some.inj (hdecT.symm.trans (beq_iff_eq.mp hzero)); subst hT_eq
  have hsrk_ne_spk : h.senderRatchetKey ≠ c.spk st.x₀ := fun heq =>
    hM.dh_ne_zero st.x₀ c.Dh.base hM.base_ne_zero (hinj (heq.symm.trans hencT.symm))
  have hsc_ex : ∃ x ck idx, (st.s_R.st st.Q).session.senderChain = some ⟨KeyPair.generate c.P.C x, ⟨ck, idx⟩⟩ := by
    rw [st.hinv.hst_R st.Q]; rcases st.hinv.hspur st.Q with ⟨_, T_b, hinw, hninw, _⟩
    by_cases hw : inReceiveOnlyEpoch st.s.mir st.Q = true
    · rcases hinw hw with ⟨_, hγ, _, _⟩
      rw [expectedGhost_of_inWin_true c.P c.Dh c.encPt _ st.s st.Q _ _ T_b hw hγ]; exact ⟨_, _, 0, rfl⟩
    · have hwf := Bool.eq_false_iff.mpr hw; rcases hninw hwf with ⟨hγ, _, vS, hvS, _⟩
      rw [expectedGhost_of_inWin_false c.P c.Dh c.encPt _ st.s st.Q _ _ hwf]; unfold toGhost; dsimp only; rw [hγ, hvS]
      exact ⟨_, _, _, rfl⟩
  rcases hsc_ex with ⟨x_sc, ck_prev, idx_prev, hsc_R⟩
  have hf_R := expectedGhost_session_fields c.P c.Dh c.encPt (c.spk st.x₀) st.s st.Q (st.s_fig8.st st.Q) (st.ec st.Q)
  rw [← st.hinv.hst_R st.Q] at hf_R
  rcases hf_R with ⟨hparty_R, hver_R, hloc_R, hrem_R, hpq_R, _⟩
  have hfind_R : (st.s_R.st st.Q).session.receiverChains.findIdx? (fun ch => ch.senderRatchetKey == h.senderRatchetKey) = none := by
    rw [st.hinv.hst_R st.Q]
    exact expectedGhost_findIdx_none_of_ne c.P c.Dh c.encPt (c.spk st.x₀) st.s st.Q (st.s_fig8.st st.Q)
      (st.ec st.Q) st.hinv.hchainsB_none h.senderRatchetKey hsrk_ne_spk hfind
  exact injClose_reject_same st hguard
    (fun rc => receive_eq_none_of_encT_zero c.P c.Dh c.encPt c.encT hX hz st.Q (st.s_R.st st.Q)
      hparty_R hver_R hloc_R hrem_R x_sc ck_prev idx_prev hsc_R st.w hlen h body hparse haddrs pq' salt
      (hpq_R.symm ▸ hspqr) hfind_R hencT rc)
    (fun k => by unfold simRecvUsesCoin; simp [st.hinv.hmeta.hstop, st.hinv.hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hfind, hevict, hzero])
    (fun k => by unfold simRecvStep; simp [st.hinv.hmeta.hstop, st.hinv.hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hfind, hevict, hzero])

private theorem injClose_newChain_inWin_false {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r) (hr : 0 < r)
    (hX : X25519RealizesDh c.P.C c.Dh c.encPt c.encT)
    (hid : c.idOf .A = c.P.idA ∧ c.idOf .B = c.P.idB) (hrtT : ∀ T, c.decT (c.encT T) = some T)
    (hguard : st.guardB = false) (hlen : ¬ st.w.length < 9)
    {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec c.P.codec).parse (st.w.take (st.w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (c.P.expectedAddrs st.Q) = true)
    {pq' : PQ} {salt : Salt} (hspqr : c.P.spqr.recv (st.s.pq st.Q) h.pqRatchet = .ok (pq', salt))
    (hnpR : c.P.spqr.recvPanics (st.s.pq st.Q) h.pqRatchet = false)
    (hfind : (st.s.chains st.Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none)
    (hevict : ((((st.s.honest.find? fun wc => wc.1 == st.w && Party.senderOf wc.2.1.1 == st.Q.other).map (·.2)).map
      fun cf => decide (cf.1.1 ≠ st.s.mir.epoch st.Q + 1)) == some true) = false)
    (hzero : (c.decT h.senderRatchetKey == some 0) = false)
    (isAmb : Bool)
    (hamb_eq : (inReceiveOnlyEpoch st.s.mir st.Q || (st.Q == Party.A && (st.s.chains st.Q).any (·.key.isNone))) = isAmb)
    (hinw : inReceiveOnlyEpoch st.s.mir st.Q = false)
    (hfind_res : ((resolveSim (c.spk st.x₀) st.s).chains st.Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none) :
    st.Goal := by
  letI : DecidableEq PQ := Classical.decEq PQ
  let s_res := resolveSim (c.spk st.x₀) st.s
  rcases inj_guard_parts st hguard with ⟨htr_mir, hsafe_mir, himg⟩
  have hst_R_eq : st.s_R.st st.Q = toGhost c.P s_res st.Q (st.s_fig8.st st.Q) := by
    rw [st.hinv.hst_R st.Q, expectedGhost_of_inWin_false c.P c.Dh c.encPt (c.spk st.x₀) st.s st.Q _ _ hinw]
  rcases lOnImage_some_of_parse c.P c.decT c.encT st.w h body himg hlen hparse with ⟨T, hdecT, hencT⟩
  have hT_ne0 : T ≠ 0 := fun h0 => by
    subst h0; have h1 : (c.decT h.senderRatchetKey == some 0) = true := by simp [hdecT]
    rw [h1] at hzero; cases hzero
  rcases st.hinv.hspur st.Q with ⟨_, _, _, hninw, _⟩
  rcases hninw hinw with ⟨hγ, _, vS, hvS, _⟩
  have hdummy := inj_dummy_of_no_none (resolveSim_chains_no_none' (c.spk st.x₀) st.s st.Q st.hinv.hchainsB_none) h.senderRatchetKey
  have hchains_ep : ∀ g ∈ s_res.chains st.Q, g.epoch ≠ (st.s_fig8.st st.Q).tcur + 1 := fun g hg => by
    have hm : g.epoch ∈ (resolveSpkChains (c.spk st.x₀) st.s.chains st.Q).map (·.epoch) := List.mem_map_of_mem hg
    rw [resolveSpkChains_map_epoch, List.mem_map] at hm
    rcases hm with ⟨g₀, hg₀, hgep⟩; have := (st.hinv.hchains_sync st.Q g₀ hg₀).1; have := st.hinv.htcur st.Q; omega
  let i := h.counter.toNat + 1; let t := (st.s_fig8.st st.Q).tcur + 1
  let mir' := st.s.mir.accept st.Q () ⟨st.Q.other, t, i⟩
  have hmir'_ep : mir'.epoch st.Q = (st.s_fig8.st st.Q).tcur + 1 := by
    have htcur := (st.hinv.htcur st.Q).symm
    unfold mir' SM.GameState.accept SM.GameState.delete; dsimp only [t]
    rw [Function.update_self, htcur]; exact Nat.max_eq_right (Nat.le_succ _)
  have hstep_all := fun rc => receive_newChain_toGhost_eq c.P c.Dh c.encPt c.encT c.idOf c.lam hX hid s_res st.Q
    (st.s_fig8.st st.Q) (st.hinv.hst_id st.Q) (st.hinv.htcur st.Q).symm
    (by rw [st.hinv.htcur st.Q]; exact sendsIn_succ_false_of_inWin_false st.s.mir st.Q hinw)
    (st.epExp (st.s.mir.epoch st.Q)) hγ vS hvS st.w hlen h body hparse haddrs pq' salt hspqr hnpR
    hfind_res hdummy hchains_ep T hT_ne0 hencT mir' hmir'_ep rc
  let g_init : GhostChain := ⟨some h.senderRatchetKey, t, 0, []⟩
  let s₁ : SimState PQ Pt ℓ := if isAmb then { st.s with amb := st.s.amb + 1 } else st.s
  have hs₁_eq : (if isAmb = true then { st.s with amb := st.s.amb + 1, stopped := false } else st.s) = s₁ := by
    cases isAmb with
    | false => rfl
    | true =>
      dsimp only [s₁]
      have h0 : ∀ s₀ : SimState PQ Pt ℓ, s₀.stopped = false →
          ({ s₀ with amb := s₀.amb + 1, stopped := false } : SimState PQ Pt ℓ) = { s₀ with amb := s₀.amb + 1 } := by
        intro s₀ h; cases s₀; dsimp only at h; subst h; rfl
      exact h0 st.s st.hinv.hmeta.hstop
  have hspk_eq : (st.Q == Party.A && (st.s.chains st.Q).any (·.key.isNone)) = isAmb := by
    rwa [hinw, Bool.false_or] at hamb_eq
  have hclose_rej : (∀ rc, c.P.receive (st.s_R.st st.Q) st.w rc = none) →
      (∀ k, (isAmb && (k == some st.s.amb)) = false →
        simRecvStep c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep k st.Q st.w false 0
          (st.s, st.s_fig8) = (some .rejected, (s₁, st.s_fig8))) → st.Goal := fun hrcv hstep => by
    cases isAmb with
    | false =>
      exact injClose_reject_same st hguard hrcv
        (fun k => by unfold simRecvUsesCoin; simp [st.hinv.hmeta.hstop, st.hinv.hmeta.hwin_mir, hguard, hlen, hparse, haddrs, hspqr, hfind, hevict, hzero, hinw, hspk_eq])
        (fun k => hstep k rfl)
    | true =>
      exact injClose_amb_reject st hr hguard hrcv
        (simRecvStepEager_inject_amb st hguard hlen hparse haddrs hspqr hfind hevict hzero hamb_eq).1
        (stepSimEager_inject_noCoin c none st.Q st.w st.s st.s_fig8 st.ec st.hinv.hec
          (simRecvUsesCoin_none c.P c.encT c.decT st.Q st.w false (st.s, st.s_fig8)) _ (hstep none rfl) rfl)
  by_cases hjump : (25000 < i - 1 || 2 ^ 32 ≤ i) = true
  · have hrej_init : g_init.rejects i = true := by
      unfold GhostChain.rejects; dsimp only [g_init]; simp only [show ¬ i ≤ 0 by dsimp only [i]; omega, ↓reduceIte, Nat.sub_zero]; exact hjump
    exact hclose_rej (fun rc => by rw [hst_R_eq]; exact (hstep_all rc).1 hrej_init) (fun k hk => by
      unfold simRecvStep
      simp only [st.hinv.hmeta.hstop, st.hinv.hmeta.hwin_mir, hguard, Bool.false_eq_true, ↓reduceIte,
        Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, hlen, hparse, haddrs, hspqr, hfind,
        hevict, hzero, hinw, hspk_eq, Bool.false_or, hk, hs₁_eq,
        show (decide (25000 < h.counter.toNat + 1 - 1) || decide (2 ^ 32 ≤ h.counter.toNat + 1)) = true from hjump])
  · have hjump_f := Bool.eq_false_iff.mpr hjump
    have hrej_init_f : g_init.rejects i = false := by
      unfold GhostChain.rejects; dsimp only [g_init]; simp only [show ¬ i ≤ 0 by dsimp only [i]; omega, ↓reduceIte, Nat.sub_zero]; exact hjump_f
    let ser := st.w.take (st.w.length - 8); let tag := bytesToWord64LE (st.w.drop (st.w.length - 8))
    let cf : Fig8C Pt := ((st.s.mir.epoch st.Q + 1, some T), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
    let c_mk : Fig8C Pt :=
      match (st.s.honest.find? fun wc => wc.1 == st.w && Party.senderOf wc.2.1.1 == st.Q.other).map (·.2) with
      | some c₀ => if c₀.2.2.2 = effectiveHkdfSalt32 salt then c₀ else cf | none => cf
    have hc_eq : ((t, some T), (i, ((ser, tag), effectiveHkdfSalt32 salt))) = cf := by dsimp only [t, cf]; rw [st.hinv.htcur st.Q]
    have hmkC : c_mk = cf := mkC_newChain_eq c st.hinv hrtT st.Q st.w hparse hspqr hevict T hdecT hencT
    have htoWire : LibsignalSim.toWire cf = st.w := toWire_raw_eq st.w hlen (st.s.mir.epoch st.Q + 1) (some T) i (effectiveHkdfSalt32 salt)
    have hfwd : fwdPure c.sm 3 (c.qep + 1) SM.Config.h1 s₁ st.Q cf st.s_fig8 =
        injectPure c.sm 3 (c.qep + 1) SM.Config.h1 st.Q cf st.s_fig8 := by
      refine fwdPure_of_inTransit_false c.sm 3 (c.qep + 1) SM.Config.h1 s₁ st.Q st.w cf st.s_fig8 ?_ htoWire ?_
      · intro wc hwc; cases isAmb <;> exact (st.hinv.hhon wc hwc).1.1
      · cases isAmb <;> exact htr_mir
    have hguard_fig8 : (st.s_fig8.win || (st.s_fig8.inTransit st.Q.other cf).isSome || !st.s_fig8.safeInj 3) = false := by
      rw [st.hinv.hmeta.hwin_fig8, inTransit_fig8_isSome_of_toWire st.hinv.hmeta st.Q st.w cf htoWire htr_mir,
        st.hinv.hmeta.safeInj_fig8 3, hsafe_mir]; rfl
    have hguard_R := (inj_guardR_eq st).trans hguard
    have hT0_b : (some T == some 0) = false := by rw [← hdecT]; exact hzero
    cases hfig : c.sm.receive (st.s_fig8.st st.Q) cf with
    | none =>
      have hinj_f : injectPure c.sm 3 (c.qep + 1) SM.Config.h1 st.Q cf st.s_fig8 = (some .rejected, st.s_fig8) := by
        unfold injectPure; simp [hguard_fig8, hfig]
      exact hclose_rej
        (fun rc => by
          have h2 := (hstep_all rc).2 hrej_init_f; dsimp only at h2
          rw [show c.sm.receive (st.s_fig8.st st.Q) ((t, some T), (i, ((ser, tag), effectiveHkdfSalt32 salt))) = none by rw [hc_eq, hfig]] at h2
          rw [hst_R_eq, h2])
        (fun k hk => by
          unfold simRecvStep
          simp only [st.hinv.hmeta.hstop, st.hinv.hmeta.hwin_mir, hguard, Bool.false_eq_true, ↓reduceIte,
            Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, hlen, hparse, haddrs, hspqr, hfind,
            hevict, hzero, hT0_b, hinw, hspk_eq, Bool.false_or, hk, hdecT, hs₁_eq,
            show (decide (25000 < h.counter.toNat + 1 - 1) || decide (2 ^ 32 ≤ h.counter.toNat + 1)) = false from hjump_f]
          change (let z := fwdPure c.sm 3 (c.qep + 1) SM.Config.h1 s₁ st.Q c_mk st.s_fig8
                  let a := onAnswerPure c.qep st.Q st.w false none h.senderRatchetKey pq' z.1 s₁
                  (a.1, (a.2, z.2))) = _
          rw [hmkC, hfwd, hinj_f]; rfl)
    | some val =>
      rcases val with ⟨st', t', i', ⟨pub, m⟩⟩
      have hfig_t : c.sm.receive (st.s_fig8.st st.Q) ((t, some T), (i, ((ser, tag), effectiveHkdfSalt32 salt))) =
          some (st', t', i', (pub, m)) := by rw [hc_eq, hfig]
      have h2_0 := (hstep_all 0).2 hrej_init_f; dsimp only at h2_0; rw [hfig_t] at h2_0
      rcases h2_0 with ⟨ht', hi', _, _, _⟩; subst ht' hi'
      have ht_eq : t = st.s.mir.epoch st.Q + 1 := by dsimp only [t]; rw [st.hinv.htcur st.Q]
      have hnot_gt : ¬ (c.qep + 1 < t) := by have := st.hinv.hep_le st.Q; omega
      have hnot_gt_f : ¬ ((c.qep + 1) + 1 < t) := by omega
      have htriv_f := trivial_false_of_newChain_inject hsafe_mir st.hinv.hcomp st.Q ⟨st.Q.other, t, i⟩ (by dsimp only; omega)
      have htriv_R : st.s_R.trivial 3 ⟨st.Q.other, t, i⟩ = false := by rw [st.hinv.hmeta.trivial_R, htriv_f]
      have htriv_fig8 : st.s_fig8.trivial 3 ⟨st.Q.other, t, i⟩ = false := by rw [st.hinv.hmeta.trivial_fig8, htriv_f]
      let s_fig8' := { st.s_fig8 with win := true }
      have hinj_f : injectPure c.sm 3 (c.qep + 1) SM.Config.h1 st.Q cf st.s_fig8 = (some .rejected, s_fig8') := by
        unfold injectPure
        simp only [hguard_fig8, Bool.false_eq_true, ↓reduceIte, hfig,
          show ¬ (c.qep + 1 + 1 < (st.s_fig8.st st.Q).tcur + 1) from hnot_gt_f,
          show st.s_fig8.trivial 3 ⟨st.Q.other, (st.s_fig8.st st.Q).tcur + 1, h.counter.toNat + 1⟩ = false from htriv_fig8]; rfl
      have hstep_sim : simRecvStep c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none st.Q st.w false 0
          (st.s, st.s_fig8) = (some .rejected, (s₁, s_fig8')) := by
        have hnd : (isAmb && ((none : Option ℕ) == some st.s.amb)) = false := Bool.and_false isAmb
        unfold simRecvStep
        simp only [st.hinv.hmeta.hstop, st.hinv.hmeta.hwin_mir, hguard, Bool.false_eq_true, ↓reduceIte,
          Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, hlen, hparse, haddrs, hspqr, hfind,
          hevict, hzero, hT0_b, hinw, hspk_eq, Bool.false_or, hnd, hdecT, hs₁_eq,
          show (decide (25000 < h.counter.toNat + 1 - 1) || decide (2 ^ 32 ≤ h.counter.toNat + 1)) = false from hjump_f]
        change (let z := fwdPure c.sm 3 (c.qep + 1) SM.Config.h1 s₁ st.Q c_mk st.s_fig8
                let a := onAnswerPure c.qep st.Q st.w false none h.senderRatchetKey pq' z.1 s₁
                (a.1, (a.2, z.2))) = _
        rw [hmkC, hfwd, hinj_f]; rfl
      have hstepR : stepR c.sess 3 c.qep c.cfgR1 (.inl (.inr (st.Q, st.w))) st.s_R =
          (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun _ => pure (some .rejected, { st.s_R with win := true })) := by
        rw [stepR_inject_eq]; simp only [hguard_R, Bool.false_eq_true, ↓reduceIte]; congr 1; funext rc
        have h2 := (hstep_all rc).2 hrej_init_f; dsimp only at h2; rw [hfig_t] at h2
        rcases h2 with ⟨_, _, _, _, m_raw, hm_raw, hrec, _⟩
        unfold injectRPure; simp only [hguard_R, Bool.false_eq_true, ↓reduceIte]
        unfold InjCtx.sess libsignalSessionScheme; dsimp only; rw [hst_R_eq, hrec, Option.map_some]
        simp only [show ¬ (c.qep + 1 < (st.s_fig8.st st.Q).tcur + 1) from hnot_gt,
          show st.s_R.trivial 3 ⟨st.Q.other, (st.s_fig8.st st.Q).tcur + 1, h.counter.toNat + 1⟩ = false from htriv_R,
          Bool.false_eq_true, ↓reduceIte]; rfl
      exact injClose_both_win_const_rc st { st.s_R with win := true } s₁ s_fig8' (some .rejected) hstepR
        (stepSimEager_inject_noCoin c none st.Q st.w st.s st.s_fig8 st.ec st.hinv.hec
          (simRecvUsesCoin_none c.P c.encT c.decT st.Q st.w false (st.s, st.s_fig8)) _ hstep_sim (by cases isAmb <;> rfl)) rfl rfl

private theorem injClose_newChain_amb_inWin_true_find_none {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r) (hr : 0 < r)
    (hX : X25519RealizesDh c.P.C c.Dh c.encPt c.encT) (hrtT : ∀ T, c.decT (c.encT T) = some T)
    (hguard : st.guardB = false) (hlen : ¬ st.w.length < 9)
    {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec c.P.codec).parse (st.w.take (st.w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (c.P.expectedAddrs st.Q) = true)
    {pq' : PQ} {salt : Salt} (hspqr : c.P.spqr.recv (st.s.pq st.Q) h.pqRatchet = .ok (pq', salt))
    (hfind : (st.s.chains st.Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none)
    (hevict : ((((st.s.honest.find? fun wc => wc.1 == st.w && Party.senderOf wc.2.1.1 == st.Q.other).map (·.2)).map
      fun cf => decide (cf.1.1 ≠ st.s.mir.epoch st.Q + 1)) == some true) = false)
    (hzero : (c.decT h.senderRatchetKey == some 0) = false)
    (hamb_b : (inReceiveOnlyEpoch st.s.mir st.Q || (st.Q == Party.A && (st.s.chains st.Q).any (·.key.isNone))) = true)
    (hinw : inReceiveOnlyEpoch st.s.mir st.Q = true)
    (hfind_res : ((resolveSim (c.spk st.x₀) st.s).chains st.Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none) :
    st.Goal := by
  letI : DecidableEq PQ := Classical.decEq PQ
  rcases simRecvStepEager_inject_amb st hguard hlen hparse haddrs hspqr hfind hevict hzero hamb_b with ⟨hstop0, hw0_if⟩
  simp only [hinw, ↓reduceIte] at hw0_if
  cases hspur_pt : spurPtStep c.P c.Dh c.encPt c.decT st.Q st.w false (st.ec st.Q) (st.s, st.s_fig8) with
  | true => exact injClose_win_at_amb st hr hstop0 (hw0_if.trans hspur_pt)
  | false =>
    have hon_img := (inj_guard_parts st hguard).2.2
    rcases lOnImage_some_of_parse c.P c.decT c.encT st.w h body hon_img hlen hparse with ⟨T, hdecT, hencT⟩
    have hT_ne0 : T ≠ 0 := fun h0 => by
      subst h0; have h1 : (c.decT h.senderRatchetKey == some 0) = true := by simp [hdecT]
      rw [h1] at hzero; cases hzero
    rcases st.hinv.hspur st.Q with ⟨_, T_b, hinw_sp, _, _⟩
    rcases hinw_sp hinw with ⟨_, hγ, hT_b_ne0, _⟩
    have hspur_single : spurBadSinglePt c.P c.encPt c.Dh st.Q (st.s_fig8.st st.Q).root T_b st.w salt T (st.ec st.Q) = false := by
      unfold spurPtStep at hspur_pt
      simp only [st.hinv.hmeta.hwin_fig8, hinw, Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        hγ, hT_b_ne0, hlen, hparse, hspqr, hdecT, hT_ne0] at hspur_pt; exact hspur_pt
    have hf_R := expectedGhost_session_fields c.P c.Dh c.encPt (c.spk st.x₀) st.s st.Q (st.s_fig8.st st.Q) (st.ec st.Q)
    rw [← st.hinv.hst_R st.Q] at hf_R
    rcases hf_R with ⟨hparty_R, hver_R, hloc_R, hrem_R, hpq_R, hrc_R⟩
    have hfind_R : (st.s_R.st st.Q).session.receiverChains.findIdx? (fun ch => ch.senderRatchetKey == h.senderRatchetKey) = none := by
      rw [hrc_R, findIdx_toRecvChain_gen _ _ _
        (inj_dummy_of_no_none (resolveSim_chains_no_none' (c.spk st.x₀) st.s st.Q st.hinv.hchainsB_none) h.senderRatchetKey)]
      exact hfind_res
    have hrk_R : (st.s_R.st st.Q).session.rootKey =
        (rootKdf c.P.C.F (st.s_fig8.st st.Q).root (c.encPt (c.Dh.dh (st.ec st.Q) T_b))).1 := by
      rw [st.hinv.hst_R st.Q, expectedGhost_of_inWin_true c.P c.Dh c.encPt _ st.s st.Q _ _ T_b hinw hγ]; rfl
    have hsc_R : (st.s_R.st st.Q).session.senderChain =
        some ⟨KeyPair.generate c.P.C (st.ec st.Q),
          ⟨((rootPRNG c.P.C.F c.encPt).up (st.s_fig8.st st.Q).root (c.Dh.dh (st.ec st.Q) T_b)).2, 0⟩⟩ := by
      rw [st.hinv.hst_R st.Q, expectedGhost_of_inWin_true c.P c.Dh c.encPt _ st.s st.Q _ _ T_b hinw hγ]; rfl
    have hstep_none : simRecvStep c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none st.Q st.w false 0
        (st.s, st.s_fig8) = (some .rejected, ({ st.s with amb := st.s.amb + 1 }, st.s_fig8)) := by
      have hnd : ((none : Option ℕ) == some st.s.amb) = false := rfl
      unfold simRecvStep
      simp only [st.hinv.hmeta.hstop, st.hinv.hmeta.hwin_mir, hguard, Bool.false_eq_true, ↓reduceIte,
        Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, hlen, hparse, haddrs, hspqr, hfind,
        hevict, hzero, hamb_b, hnd, hinw, Bool.true_or]
    exact injClose_amb_reject st hr hguard
      (fun rc => receive_newChain_eq_none_of_spurBadSinglePt_false c.P c.Dh c.encPt c.encT hX st.Q (st.s_R.st st.Q)
        hparty_R hver_R hloc_R hrem_R (st.s_fig8.st st.Q).root T_b (st.ec st.Q) _ 0 hrk_R hsc_R st.w hlen
        (ratchetKeyAdmissible_length_lt c.P.codec c.decT c.encT st.w h body hon_img hlen hparse)
        h body hparse haddrs pq' salt (hpq_R.symm ▸ hspqr) hfind_R T hT_ne0 hencT hspur_single rc)
      hstop0
      (stepSimEager_inject_noCoin c none st.Q st.w st.s st.s_fig8 st.ec st.hinv.hec
        (simRecvUsesCoin_none c.P c.encT c.decT st.Q st.w false (st.s, st.s_fig8)) _ hstep_none rfl)

private theorem injClose_newChain_amb_find_some {c : InjCtx Pt PQ PQC ℓ} {α : Type} {post : α → Bool} {r : ℕ}
    (st : InjState c α post r) (hr : 0 < r)
    (hX : X25519RealizesDh c.P.C c.Dh c.encPt c.encT)
    (hid : c.idOf .A = c.P.idA ∧ c.idOf .B = c.P.idB) (hrtT : ∀ T, c.decT (c.encT T) = some T)
    (hguard : st.guardB = false) (hlen : ¬ st.w.length < 9)
    {h : SignalHeader} {body : List (BitVec 8)}
    (hparse : (signalWireCodec c.P.codec).parse (st.w.take (st.w.length - 8)) = some (h, body))
    (haddrs : addressCheckPasses h.addresses (c.P.expectedAddrs st.Q) = true)
    {pq' : PQ} {salt : Salt} (hspqr : c.P.spqr.recv (st.s.pq st.Q) h.pqRatchet = .ok (pq', salt))
    (hnpR : c.P.spqr.recvPanics (st.s.pq st.Q) h.pqRatchet = false)
    (hfind : (st.s.chains st.Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none)
    (hevict : ((((st.s.honest.find? fun wc => wc.1 == st.w && Party.senderOf wc.2.1.1 == st.Q.other).map (·.2)).map
      fun cf => decide (cf.1.1 ≠ st.s.mir.epoch st.Q + 1)) == some true) = false)
    (hzero : (c.decT h.senderRatchetKey == some 0) = false)
    (hamb_b : (inReceiveOnlyEpoch st.s.mir st.Q || (st.Q == Party.A && (st.s.chains st.Q).any (·.key.isNone))) = true)
    {ci : ℕ} (hfind_res : ((resolveSim (c.spk st.x₀) st.s).chains st.Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = some ci) :
    st.Goal := by
  letI : DecidableEq PQ := Classical.decEq PQ
  cases hQ : st.Q with
  | B =>
    have hch : (resolveSim (c.spk st.x₀) st.s).chains .B = st.s.chains .B := rfl
    rw [hQ] at hfind hfind_res; rw [hch, hfind] at hfind_res; cases hfind_res
  | A =>
    rcases st with ⟨Q, w, cont, x₀, s_R, s, s_fig8, ec, winBefore, epExp, hinv, ih⟩
    dsimp only at hQ; subst hQ
    let st : InjState c α post r := ⟨.A, w, cont, x₀, s_R, s, s_fig8, ec, winBefore, epExp, hinv, ih⟩
    let spkKey := c.spk x₀; let s_res := resolveSim spkKey s
    have hstop0 := (simRecvStepEager_inject_amb st hguard hlen hparse haddrs hspqr hfind hevict hzero hamb_b).1
    rcases getElem?_of_findIdx_ghost (s_res.chains .A) h.senderRatchetKey ci hfind_res with ⟨g_res, helem_res, hg_res_key⟩
    have helem_map : ((s.chains .A).map (fun g₀ => if g₀.key.isNone then { g₀ with key := some spkKey } else g₀))[ci]? = some g_res := helem_res
    rw [List.getElem?_map] at helem_map
    rcases Option.map_eq_some_iff.mp helem_map with ⟨g₀, hg₀_elem, hg_res_def⟩
    have hg₀_mem := List.mem_of_getElem? hg₀_elem
    have hg₀_none : g₀.key.isNone = true := by
      cases hn : g₀.key.isNone with
      | true => rfl
      | false =>
        exfalso; rw [hn, ite_eq_right Bool.false_ne_true] at hg_res_def; subst hg_res_def
        have := List.findIdx?_eq_none_iff.mp hfind g₀ hg₀_mem; rw [hg_res_key, beq_self_eq_true] at this; cases this
    rw [hg₀_none, ite_eq_left rfl] at hg_res_def
    have hsrk_eq : h.senderRatchetKey = spkKey := Option.some.inj (hg_res_key.symm.trans (by rw [← hg_res_def]))
    have hdecT : c.decT h.senderRatchetKey = some (c.Dh.dh x₀ c.Dh.base) := by rw [hsrk_eq]; exact hrtT _
    have hT_map : ((c.decT h.senderRatchetKey).map c.encT).getD dummyKey = h.senderRatchetKey := by
      rw [hdecT, Option.map_some, Option.getD_some, hsrk_eq]
    have hg₀_ep0 : g₀.epoch = 0 := hinv.hchainsA.1 g₀ hg₀_mem hg₀_none
    have hg_res_ep0 : g_res.epoch = 0 := by rw [← hg_res_def, hg₀_ep0]
    rcases hinv.hchains_sync .A g₀ hg₀_mem with ⟨_, _, _, v, hvR₀, hsync₀⟩
    have hsync_res : ChainSync g_res v := by
      rw [← hg_res_def]; rcases hsync₀ with ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, h4, h5, h6⟩
    have hdummy_res := inj_dummy_of_no_none (resolveSim_chains_no_none' spkKey s .A hinv.hchainsB_none) h.senderRatchetKey
    have hnodup_res : ((s_res.chains .A).map (·.epoch)).Nodup := by
      dsimp only [s_res, resolveSim]; rw [resolveSpkChains_map_epoch, hinv.hchainsA_ep]; exact epListA_nodup _
    let stf := s_fig8.st .A; let g_ghost := toGhost c.P s_res .A stf
    let rk := if inReceiveOnlyEpoch s.mir .A then
      match stf.γ with | .pub T => ((rootPRNG c.P.C.F c.encPt).up stf.root (c.Dh.dh (ec .A) T)).1 | _ => g_ghost.session.rootKey
      else g_ghost.session.rootKey
    let sc := if inReceiveOnlyEpoch s.mir .A then
      match stf.γ with
      | .pub T => some ⟨KeyPair.generate c.P.C (ec .A), ⟨((rootPRNG c.P.C.F c.encPt).up stf.root (c.Dh.dh (ec .A) T)).2, 0⟩⟩
      | _ => g_ghost.session.senderChain
      else g_ghost.session.senderChain
    let pn := if inReceiveOnlyEpoch s.mir .A then
      match stf.γ with | .pub _ => BitVec.ofNat 32 (s.mir.idx .A - 1) | _ => g_ghost.session.previousCounter
      else g_ghost.session.previousCounter
    have hst_R_eq : s_R.st .A = withEager g_ghost rk sc pn := by
      rw [hinv.hst_R .A]; exact expectedGhost_eq_withEager c.P c.Dh c.encPt spkKey s .A stf (ec .A)
    let i := h.counter.toNat + 1; let ser := w.take (w.length - 8); let tag := bytesToWord64LE (w.drop (w.length - 8))
    let c₀ : Fig8C Pt := ((g_res.epoch, c.decT h.senderRatchetKey), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
    let mir'₀ := s.mir.accept .A () ⟨.B, g_res.epoch, i⟩
    have hmir'₀_ep : mir'₀.epoch .A = s.mir.epoch .A :=
      congrFun (accept_epoch_eq_of_le s.mir .A () ⟨.B, g_res.epoch, i⟩ (by dsimp only; rw [hg_res_ep0]; exact Nat.zero_le _)) .A
    have hstep_res := fun rc => receive_knownChain_withEager_toGhost_eq c.P c.Dh c.encPt c.encT c.idOf c.lam hid
      s_res .A stf (hinv.hst_id .A) w hlen h body hparse haddrs pq' salt hspqr hnpR ci hfind_res hdummy_res
      g_res helem_res (by rw [hinv.htcur .A, hg_res_ep0]; exact Nat.zero_le _) (by rw [hg_res_ep0]; rfl)
      v (by rw [hg_res_ep0, ← hg₀_ep0]; exact hvR₀) hsync_res (c.decT h.senderRatchetKey) hT_map
      (nodup_distinct_epoch hnodup_res helem_res) mir'₀ hmir'₀_ep rk sc pn rc
    rcases inj_guard_parts st hguard with ⟨htr_mir, hsafe_mir, _⟩
    dsimp only [st] at htr_mir hsafe_mir
    have hguard_D0 := (inj_guardD0_eq st).trans hguard
    dsimp only [st] at hguard_D0
    have hrcv_or : (∀ rc, c.P.receive (s_R.st .A) w rc = none) ∨
        (g_res.rejects i = false ∧ ∃ st' t' i' pub m, c.sm.receive stf c₀ = some (st', t', i', (pub, m))) := by
      by_cases hrej : g_res.rejects i = true
      · exact Or.inl fun rc => by rw [hst_R_eq]; exact (hstep_res rc).1 hrej
      · have hrej_f := Bool.eq_false_iff.mpr hrej
        cases hfig0 : c.sm.receive stf c₀ with
        | none =>
          exact Or.inl fun rc => by
            have h2 := (hstep_res rc).2 hrej_f; dsimp only at h2
            change c.sm.receive stf c₀ = none at hfig0; rw [hfig0] at h2; rw [hst_R_eq]; exact h2
        | some val => rcases val with ⟨st', t', i', pub, m⟩; exact Or.inr ⟨hrej_f, st', t', i', pub, m, rfl⟩
    have hfind_hon : s.honest.find? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Party.A.other) = none := by
      cases hf : s.honest.find? (fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Party.A.other) with
      | none => rfl
      | some wc =>
        exfalso; have hm := List.mem_of_find?_eq_some hf
        have hp := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at hp
        rcases wc with ⟨w_wc, c_wc⟩; dsimp only at hp; rcases hp with ⟨rfl, _⟩
        rcases honestEntryInv_eq_raw c.P c.Dh c.encT epExp (hinv.hhon _ hm).1 hparse hspqr with ⟨_, hsrk_wc, _, _, _⟩
        have h0 := hinv.hcoll c_wc.1.1 0 (hinv.hhon _ hm).2.1 (Nat.zero_le _)
          (by rw [hinv.hepExp0]; exact encT_injective hrtT (hsrk_wc.symm.trans hsrk_eq))
        have := (hinv.hhon _ hm).1.2.2.1; dsimp only at this; omega
    let s₁ : SimState PQ Pt ℓ := { s with amb := s.amb + 1 }
    have hs₁_stop : ({ s with amb := s.amb + 1, stopped := false } : SimState PQ Pt ℓ) = s₁ := by
      dsimp only [s₁]; cases s; exact congrArg (SimState.mk _ _ _ _ _ _ _) hinv.hmeta.hstop.symm
    have huse_none := simRecvUsesCoin_none c.P c.encT c.decT .A w false (s, s_fig8)
    have hnd : ((none : Option ℕ) == some s.amb) = false := rfl
    rcases hrcv_or with hrcv_none | ⟨hrej_f, st', t', i', pub, m, hfig0⟩
    · by_cases hinw_j : (inReceiveOnlyEpoch s.mir .A || decide (25000 < i - 1) || decide (2 ^ 32 ≤ i)) = true
      · have hstep_none : simRecvStep c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none .A w false 0
            (s, s_fig8) = (some .rejected, (s₁, s_fig8)) := by
          unfold simRecvStep
          simp only [hinv.hmeta.hstop, hinv.hmeta.hwin_mir, hguard, Bool.false_eq_true, ↓reduceIte,
            Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true, hlen, hparse, haddrs, hspqr, hfind,
            hevict, hzero, hamb_b, hnd,
            show (inReceiveOnlyEpoch s.mir .A || decide (25000 < h.counter.toNat + 1 - 1) || decide (2 ^ 32 ≤ h.counter.toNat + 1)) = true from hinw_j, hs₁_stop]
        exact injClose_amb_reject st hr hguard hrcv_none hstop0
          (stepSimEager_inject_noCoin c none .A w s s_fig8 ec hinv.hec huse_none _ hstep_none rfl)
      · have hinw_j_f := Bool.eq_false_iff.mpr hinw_j
        let c_new : Fig8C Pt := ((s.mir.epoch .A + 1, some (c.Dh.dh x₀ c.Dh.base)), (i, ((ser, tag), effectiveHkdfSalt32 salt)))
        have htoWire_new : LibsignalSim.toWire c_new = w := toWire_raw_eq w hlen (s.mir.epoch .A + 1) (some _) i (effectiveHkdfSalt32 salt)
        have hfwd_new := fwdPure_of_inTransit_false c.sm 3 (c.qep + 1) SM.Config.h1 s₁ .A w c_new s_fig8
          (fun wc hwc => (hinv.hhon wc hwc).1.1) htoWire_new htr_mir
        have hguard_f_new : (s_fig8.win || (s_fig8.inTransit .B c_new).isSome || !s_fig8.safeInj 3) = false := by
          change (s_fig8.win || (s_fig8.inTransit Party.A.other c_new).isSome || !s_fig8.safeInj 3) = false
          rw [hinv.hmeta.hwin_fig8, inTransit_fig8_isSome_of_toWire hinv.hmeta .A w c_new htoWire_new htr_mir,
            hinv.hmeta.safeInj_fig8 3, hsafe_mir]; rfl
        have hT0_b : (some (c.Dh.dh x₀ c.Dh.base) == some 0) = false := by rw [← hdecT]; exact hzero
        have hstep_sim_eq : simRecvStep c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none .A w false 0 (s, s_fig8) =
            let z := injectPure c.sm 3 (c.qep + 1) SM.Config.h1 .A c_new s_fig8
            let a := onAnswerPure c.qep .A w false none h.senderRatchetKey pq' z.1 s₁
            (a.1, (a.2, z.2)) := by
          unfold simRecvStep
          simp only [hinv.hmeta.hstop, hinv.hmeta.hwin_mir, hguard, Bool.false_eq_true, ↓reduceIte,
            Bool.false_and, Bool.true_and, Bool.and_false, Bool.not_false, Bool.not_true, hlen, hparse, haddrs,
            hspqr, hfind, hevict, hzero, hT0_b, hamb_b, hnd, hfind_hon, Option.map_none, hdecT,
            show (inReceiveOnlyEpoch s.mir .A || decide (25000 < h.counter.toNat + 1 - 1) || decide (2 ^ 32 ≤ h.counter.toNat + 1)) = false from hinw_j_f, hs₁_stop]
          change (let z := fwdPure c.sm 3 (c.qep + 1) SM.Config.h1 s₁ .A c_new s_fig8
                  let a := onAnswerPure c.qep .A w false none h.senderRatchetKey pq' z.1 s₁
                  (a.1, (a.2, z.2))) = _
          rw [hfwd_new]
        cases hfig_new : c.sm.receive (s_fig8.st .A) c_new with
        | none =>
          have hinj_new : injectPure c.sm 3 (c.qep + 1) SM.Config.h1 .A c_new s_fig8 = (some .rejected, s_fig8) := by
            unfold injectPure; dsimp only [Party.other]; simp [hguard_f_new, hfig_new]
          exact injClose_amb_reject st hr hguard hrcv_none hstop0
            (stepSimEager_inject_noCoin c none .A w s s_fig8 ec hinv.hec huse_none _ (by rw [hstep_sim_eq, hinj_new]) rfl)
        | some val_new =>
          rcases val_new with ⟨st_new, t_new, i_new, pub_new, m_new⟩
          rcases lFig8_receive_epoch_idx_eq c.Dh c.encPt c.P.C c.P.codec ℓ c.encT c.idOf c.lam (s_fig8.st .A) c_new hfig_new with ⟨ht_new, hi_new⟩
          dsimp only [c_new] at ht_new hi_new; subst ht_new hi_new
          have htriv_new_f : s_fig8.trivial 3 ⟨.B, s.mir.epoch .A + 1, i⟩ = false := by
            rw [hinv.hmeta.trivial_fig8]
            exact trivial_false_of_newChain_inject hsafe_mir hinv.hcomp .A ⟨.B, s.mir.epoch .A + 1, i⟩ (by dsimp only; omega)
          have hnot_gt_new : ¬ ((c.qep + 1) + 1 < s.mir.epoch .A + 1) := by have := hinv.hep_le .A; omega
          have hinj_new : injectPure c.sm 3 (c.qep + 1) SM.Config.h1 .A c_new s_fig8 =
              (some .rejected, { s_fig8 with win := true }) := by
            unfold injectPure SM.Config.h1; dsimp only [Party.other]
            simp only [hguard_f_new, Bool.false_eq_true, ↓reduceIte, hfig_new, hnot_gt_new, htriv_new_f]
          have hstepSim := stepSimEager_inject_noCoin c none .A w s s_fig8 ec hinv.hec huse_none _
            (by rw [hstep_sim_eq, hinj_new]) rfl
          unfold InjState.Goal InjCtx.Close CloseByState
          refine closeByRefines_of_win_eq_one (k₀ := 0) (by simp) ?_
          unfold runWinAt; rw [runSimEager_inr_bind, hstepSim, pure_bind]
          exact evalDist_runSimEager_win_true c.P ℓ c.Dh c.encPt c.encT c.decT c.idOf c.lam c.qep none
            (cont (some .rejected)) (s₁, { s_fig8 with win := true }) ec rfl _ (fun _ hz => by simp [hz])
    · let st_R' := withEager (toGhost c.P
          { s_res with
            mir := mir'₀, pq := Function.update s_res.pq .A pq', unackA := s_res.unackA && Party.A != Party.A,
            chains := Function.update s_res.chains .A ((s_res.chains .A).set ci (g_res.accept i)) } .A st') rk sc pn
      have hrcv_R : ∀ rc, c.sess.receive (s_R.st .A) w rc = some (st_R', 0, i, m) := fun rc => by
        have h2 := (hstep_res rc).2 hrej_f; dsimp only at h2
        change c.sm.receive stf c₀ = some (st', t', i', (pub, m)) at hfig0; rw [hfig0] at h2; dsimp only at h2
        rcases h2 with ⟨_, _, _, _, m_raw, hm_raw, hrec⟩
        unfold InjCtx.sess libsignalSessionScheme; dsimp only; rw [hst_R_eq, hrec]
        dsimp only [Option.map]; rw [← hm_raw, hg_res_ep0]
      have hnot_gt0 : ¬ (c.qep + 1 < 0) := by omega
      have hcorr_R : (.B, 0) ∉ s_R.corrs := by
        rw [hinv.hmeta.hcorrs_R]; intro hcorr; have := hinv.hcorrB0 hcorr g₀ hg₀_mem; rw [hg₀_none] at this; cases this
      by_cases htriv0 : s.mir.trivial 3 ⟨.B, 0, i⟩ = true
      · have htriv_R0 : s_R.trivial 3 ⟨Party.A.other, 0, i⟩ = true := by change s_R.trivial 3 ⟨.B, 0, i⟩ = true; rw [hinv.hmeta.trivial_R, htriv0]
        refine injClose_eps0_const_rc st (s_R.accept .A st_R' ⟨.B, 0, i⟩) (some (.accepted 0 i (some m))) ?_
          (eps0Cond_of_inject_epoch0' (by rw [hinv.hmeta.safeInj_R, hsafe_mir]) htriv_R0
            (by rw [hinv.hmeta.hcomp_R, hinv.hmeta.htL_R]; exact hinv.hcomp) hcorr_R (by dsimp only [i]; omega))
        dsimp only [st]; rw [stepR_inject_eq]; simp only [hguard_D0, Bool.false_eq_true, ↓reduceIte]
        congr 1; funext rc; unfold injectRPure
        simp only [hguard_D0, Bool.false_eq_true, ↓reduceIte, hrcv_R rc, hnot_gt0, htriv_R0]; rfl
      · have htriv_R0 : s_R.trivial 3 ⟨Party.A.other, 0, i⟩ = false := by
          change s_R.trivial 3 ⟨.B, 0, i⟩ = false; rw [hinv.hmeta.trivial_R, Bool.eq_false_iff.mpr htriv0]
        refine injClose_eps0_const_rc st { s_R with win := true } (some .rejected) ?_ (Or.inr ⟨rfl, hcorr_R⟩)
        dsimp only [st]; rw [stepR_inject_eq]; simp only [hguard_D0, Bool.false_eq_true, ↓reduceIte]
        congr 1; funext rc; unfold injectRPure
        simp only [hguard_D0, Bool.false_eq_true, ↓reduceIte, hrcv_R rc, hnot_gt0, htriv_R0]
        unfold InjCtx.cfgD0 configEpoch0Distinguisher; simp only [beq_self_eq_true, ↓reduceIte]

/-- One-step `CloseByState` reduction for `inject` queries. -/
theorem closeByState_inject_step {α : Type} (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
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
        (.inr (.inl (.inr (Q, w))))) >>= cont)
      s_R s s_fig8 ec winBefore := by
  let c : InjCtx Pt PQ PQC ℓ := ⟨P, Dh, encPt, encT, decT, idOf, lam, qep, q, δ⟩
  let st : InjState c α post r := ⟨Q, w, cont, x₀, s_R, s, s_fig8, ec, winBefore, epExp, hinv, ih⟩
  change st.Goal
  by_cases hguard_b : st.guardB = true
  · have hguard_R : (s_R.win || (s_R.inTransit Q.other w).isSome || !(s_R.safeInj 3) ||
        !(c.cfgR1.injOK w)) = true := (inj_guardR_eq st).trans hguard_b
    have hgb : ((s.mir.inTransit Q.other w).isSome || !(s.mir.safeInj 3) ||
        !(ratchetKeyAdmissible P.codec decT encT w)) = true := hguard_b
    have hstepR : stepR c.sess 3 c.qep c.cfgR1 (.inl (.inr (Q, w))) s_R = pure (none, s_R) := by
      rw [stepR_inject_eq]; simp only [hguard_R, ↓reduceIte]
    have huse : ∀ k, simRecvUsesCoin P encT decT k Q w false (s, s_fig8) = false := fun k => by
      unfold simRecvUsesCoin; simp [hinv.hmeta.hstop, hinv.hmeta.hwin_mir, hgb]
    have hres : ∀ k, simRecvStep P ℓ Dh encPt encT decT idOf lam qep k Q w false 0 (s, s_fig8) = (none, (s, s_fig8)) := fun k => by
      unfold simRecvStep; simp [hinv.hmeta.hstop, hinv.hmeta.hwin_mir, hgb]
    exact closeByState_inr_same_amb_pure P ℓ Dh encPt encT decT idOf lam qep q δ post (.inl (.inr (Q, w))) cont
      s_R s_R s s s_fig8 s_fig8 ec ec winBefore none
      (stepR_inject_configD0_eq_configR1OnCurve P ℓ encPt lam (ratchetKeyAdmissible P.codec decT encT) qep Q w s_R (Or.inl hguard_R))
      hstepR
      (stepSimEager_inject_noCoin c none Q w s s_fig8 ec hinv.hec (huse none) _ (hres none) rfl)
      (fun idx _ => stepSimEager_inject_noCoin c (some idx) Q w s s_fig8 ec hinv.hec (huse (some idx)) _ (hres (some idx)) rfl)
      rfl le_rfl (ih none s_R s s_fig8 ec winBefore epExp (simInv_mono_r P ℓ Dh encPt encT qep q (r - 1) r (Nat.sub_le r 1) _ _ _ _ _ _ _ hinv))
  · have hguard := Bool.eq_false_iff.mpr hguard_b
    have hgf : ((s.mir.inTransit Q.other w).isSome || !(s.mir.safeInj 3) ||
        !(ratchetKeyAdmissible P.codec decT encT w)) = false := hguard
    by_cases hlen : w.length < 9
    · exact injClose_reject_same st hguard (fun rc => receive_eq_none_of_parse_fail P (s_R.st Q) w (Or.inl hlen) rc)
        (fun k => by dsimp only [st, c]; unfold simRecvUsesCoin; simp [hinv.hmeta.hstop, hinv.hmeta.hwin_mir, hgf, hlen])
        (fun k => by dsimp only [st, c]; unfold simRecvStep; simp [hinv.hmeta.hstop, hinv.hmeta.hwin_mir, hgf, hlen])
    · cases hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
      | none =>
        exact injClose_reject_same st hguard (fun rc => receive_eq_none_of_parse_fail P (s_R.st Q) w (Or.inr hparse) rc)
          (fun k => by dsimp only [st, c]; unfold simRecvUsesCoin; simp [hinv.hmeta.hstop, hinv.hmeta.hwin_mir, hgf, hlen, hparse])
          (fun k => by dsimp only [st, c]; unfold simRecvStep; simp [hinv.hmeta.hstop, hinv.hmeta.hwin_mir, hgf, hlen, hparse])
      | some hb =>
        rcases hb with ⟨h, body⟩
        have hparty : (s_R.st Q).party = Q := by rw [hinv.hst_R Q]; exact expectedGhost_party P Dh encPt _ s Q _ _
        by_cases haddrs : addressCheckPasses h.addresses (P.expectedAddrs Q) = true
        · cases hspqr : P.spqr.recv (s.pq Q) h.pqRatchet with
          | error e =>
            have hpq : (s_R.st Q).session.pqRatchetState = s.pq Q := by
              rw [hinv.hst_R Q]; exact expectedGhost_pqRatchetState P Dh encPt _ s Q _ _
            exact injClose_reject_same st hguard
              (fun rc => receive_eq_none_of_spqr_error P Q (s_R.st Q) hparty w hlen h body hparse e (hpq.symm ▸ hspqr) rc)
              (fun k => by dsimp only [st, c]; unfold simRecvUsesCoin; simp [hinv.hmeta.hstop, hinv.hmeta.hwin_mir, hgf, hlen, hparse, haddrs, hspqr])
              (fun k => by dsimp only [st, c]; unfold simRecvStep; simp [hinv.hmeta.hstop, hinv.hmeta.hwin_mir, hgf, hlen, hparse, haddrs, hspqr])
          | ok ps =>
            rcases ps with ⟨pq', salt⟩
            cases hfind : (s.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
            | some ci => exact injClose_knownChain st hinj hid hguard hlen hparse haddrs hspqr (hS.2.2.2 _ _) hfind
            | none =>
              by_cases hevict_b : ((((s.honest.find? fun wc => wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)).map
                  fun cf => decide (cf.1.1 ≠ s.mir.epoch Q + 1)) == some true) = true
              · exact injClose_evicted_honest st hX hdec hguard hlen hparse haddrs hspqr hfind hevict_b
              · have hevict := Bool.eq_false_iff.mpr hevict_b
                by_cases hzero_b : (decT h.senderRatchetKey == some 0) = true
                · exact injClose_encT_zero st hX hz hdec hguard hlen hparse haddrs hspqr hfind hevict hzero_b
                · have hzero := Bool.eq_false_iff.mpr hzero_b
                  by_cases hamb_b : (inReceiveOnlyEpoch s.mir Q || (Q == Party.A && (s.chains Q).any (·.key.isNone))) = true
                  · cases hfind_res : ((resolveSim (c.spk x₀) s).chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
                    | none =>
                      cases hinw : inReceiveOnlyEpoch s.mir Q with
                      | false =>
                        exact injClose_newChain_inWin_false st hr hX hid hdec hguard hlen hparse haddrs hspqr
                          (hS.2.2.2 _ _) hfind hevict hzero true hamb_b hinw hfind_res
                      | true =>
                        exact injClose_newChain_amb_inWin_true_find_none st hr hX hdec hguard hlen hparse haddrs
                          hspqr hfind hevict hzero hamb_b hinw hfind_res
                    | some ci =>
                      exact injClose_newChain_amb_find_some st hr hX hid hdec hguard hlen hparse haddrs hspqr
                        (hS.2.2.2 _ _) hfind hevict hzero hamb_b hfind_res
                  · have hamb := Bool.eq_false_iff.mpr hamb_b
                    have hinw : inReceiveOnlyEpoch s.mir Q = false := (Bool.or_eq_false_iff.mp hamb).1
                    have hspk : (Q == Party.A && (s.chains Q).any (·.key.isNone)) = false := (Bool.or_eq_false_iff.mp hamb).2
                    have hfind_res : ((resolveSim (c.spk x₀) s).chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) = none := by
                      unfold resolveSim resolveSpkChains; dsimp only
                      cases Q with
                      | B => exact hfind
                      | A =>
                        simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte] at hspk ⊢
                        have hnn : ∀ g ∈ s.chains .A, g.key.isNone = false := fun g hg =>
                          Bool.eq_false_iff.mpr (List.any_eq_false.mp hspk g hg)
                        rw [findIdx?_map_eq_of_mem _ _ _ (fun g hg => by simp [hnn g hg]), hfind]
                    exact injClose_newChain_inWin_false st hr hX hid hdec hguard hlen hparse haddrs hspqr
                      (hS.2.2.2 _ _) hfind hevict hzero false hamb hinw hfind_res
        · exact injClose_reject_same st hguard
            (fun rc => receive_eq_none_of_addrsOk_false P Q (s_R.st Q) hparty w hlen h body hparse (Bool.eq_false_iff.mpr haddrs) rc)
            (fun k => by dsimp only [st, c]; unfold simRecvUsesCoin; simp [hinv.hmeta.hstop, hinv.hmeta.hwin_mir, hgf, hlen, hparse, Bool.eq_false_iff.mpr haddrs])
            (fun k => by dsimp only [st, c]; unfold simRecvStep; simp [hinv.hmeta.hstop, hinv.hmeta.hwin_mir, hgf, hlen, hparse, Bool.eq_false_iff.mpr haddrs])

end CryptoGames.LibsignalSM.Proofs.Refinement
