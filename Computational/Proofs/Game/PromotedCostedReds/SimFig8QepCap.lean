/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.SM.GameProofDefs
public import Computational.Proofs.SpecLemmas.Session.ACD19.Ratchet.LibsignalRefinesCDefs
import Computational.Proofs.SpecLemmas.Session.ACD19.Ratchet.LibsignalSimC
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.QueryBounds

/-!
# Query Bound and Epoch-Cap Invariance for `SM.run` and `libsignalToModularSchemeSim`

Proves that `libsignalToModularSchemeSim` forwards at most `q` Fig. 8 queries on a `q`-query
adversary, and that `SM.run` on `lFig8` and `libsignalToModularSchemeSim` are invariant in any
epoch cap `≥ q + 1`.
-/

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimFig8QepCap

open OracleSpec OracleComp
open CryptoGames (Party SMScheme)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lFS lFig8)
open CryptoGames.Ratchet.LibsignalSim
  (Fig8St Fig8C Fig8Comp SimState toWire initSim simSend fwd onAccept onAnswer inReceiveOnlyEpoch)
open CryptoGames.Ratchet.LibsignalSimC
  (LibsignalToModularSchemeSimState idHook runOnBaseState liftC predictReceiveWithSnapshots
   simSendC fwdAnswerC resyncC fwdC fwdEvictC simRecvC simCorrC guardC simImplC initSimC)
open CryptoGames.LibsignalSM.Refine (libsignalToModularSchemeSim)
open CryptoGames.LibsignalSession
  (Params Crypto IdentityKey PublicKey GhostState SignalMessageProtoCodec)
open CryptoGames.SM (Pos Record GameState RecvResult)
open CryptoGames.LibsignalSM.Proofs.QueryBounds
  (FSpec QInr hQu_QInr isQueryBoundP_congr isQueryBoundP_liftProb QB
   qb_simSend qb_fwd qb_onAccept qb_onAnswer)

section PrivateInfra

set_option linter.unusedSectionVars false

private abbrev SimSt (PQ Pt : Type) (ℓ : ℕ) := LibsignalToModularSchemeSimState PQ Pt ℓ
private abbrev Fig8G (Pt : Type) (ℓ : ℕ) :=
  GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)
private abbrev Fig8Scheme (Pt : Type) (ℓ : ℕ) :=
  SMScheme (CryptoGames.Ratchet.RootKey × BitVec 256) (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
    (BitVec 256) (Fig8C Pt)
private abbrev Fig8Cfg (ℓ : ℕ) := CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)
private abbrev FSpec' (Pt : Type) (ℓ : ℕ) :=
  unifSpec +
    CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)

private def QBC {PQ Pt α : Type} {ℓ : ℕ} (x : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) α)
    (n : ℕ) : Prop :=
  ∀ sC, IsQueryBoundP (x.run sC) (QInr Pt ℓ) n

section QbcOps
variable {PQ Pt : Type} {ℓ : ℕ}

private theorem qbc_pure {α : Type} (a : α) (n : ℕ) :
    QBC (PQ := PQ) (Pt := Pt) (ℓ := ℓ) (pure a) n := fun _ => by simp

private theorem qbc_bind {α β : Type} {x : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) α}
    {f : α → StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) β} {n m : ℕ}
    (hx : QBC x n) (hf : ∀ a, QBC (f a) m) : QBC (x >>= f) (n + m) := fun sC => by
  rw [StateT.run_bind]; exact isQueryBoundP_bind (hx sC) fun p _ => hf p.1 p.2

private theorem qbc_bind0 {α β : Type} {x : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) α}
    {f : α → StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) β} {m : ℕ}
    (hx : QBC x 0) (hf : ∀ a, QBC (f a) m) : QBC (x >>= f) m := by simpa using qbc_bind hx hf

private theorem qbc_bind_r {α β : Type} {x : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) α}
    {f : α → StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) β} {n : ℕ}
    (hx : QBC x n) (hf : ∀ a, QBC (f a) 0) : QBC (x >>= f) n := by simpa using qbc_bind hx hf

private theorem qbc_ite {α : Type} {c : Prop} [Decidable c]
    {x y : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) α} {n : ℕ}
    (hx : QBC x n) (hy : QBC y n) : QBC (if c then x else y) n := by
  by_cases hc : c <;> simp [hc, hx, hy]

private theorem qbc_get : QBC (get : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) _) 0 :=
  fun _ => by simp
private theorem qbc_set (sC' : SimSt PQ Pt ℓ) :
    QBC (set sC' : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) PUnit) 0 := fun _ => by simp
private theorem qbc_modify (f : SimSt PQ Pt ℓ → SimSt PQ Pt ℓ) :
    QBC (modify f : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) PUnit) 0 := fun _ => by simp

private theorem qbc_runBase {α : Type} {x : StateT (SimState PQ Pt ℓ) (Fig8Comp Pt ℓ) α}
    {n : ℕ} (hx : QB (QInr Pt ℓ) x n) : QBC (runOnBaseState idHook x) n := fun sC => by
  show IsQueryBoundP (x.run sC.base >>= fun p => pure (p.1, { sC with base := p.2 })) (QInr Pt ℓ) n
  rw [← Nat.add_zero n]
  exact isQueryBoundP_bind (hx sC.base) fun _ _ => isQueryBoundP_pure (QInr Pt ℓ) _ 0

private theorem qbc_liftQ (t : (FSpec Pt ℓ).Domain) {d : ℕ} (hd : QInr Pt ℓ t → 0 < d) :
    QBC (PQ := PQ) (liftC (Pt := Pt) (ℓ := ℓ) idHook (query (spec := FSpec Pt ℓ) t)) d :=
  fun sC => by
    show IsQueryBoundP ((query (spec := FSpec Pt ℓ) t : Fig8Comp Pt ℓ _) >>= fun a => pure (a, sC))
      (QInr Pt ℓ) d
    rw [← Nat.add_zero d]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff (QInr Pt ℓ) t d).2 hd) fun a _ =>
      isQueryBoundP_pure (QInr Pt ℓ) (a, sC) 0

private theorem qbc_probe (Q : Party) (c' : Fig8C Pt) :
    QBC (PQ := PQ) (StateT.lift ((idHook (Pt := Pt) (ℓ := ℓ)).probe Q c')) 0 := fun sC => by
  show IsQueryBoundP (pure () >>= fun a => pure (a, sC)) (QInr Pt ℓ) 0; simp

end QbcOps

private theorem mem_st_pure {σ α : Type} {a b : α} {s s' : σ}
    (h : (a, s') ∈ support ((pure b : StateT σ ProbComp α).run s)) : a = b ∧ s' = s := by
  simpa only [StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] using h

private theorem mem_st_set_pure {σ α : Type} {a b : α} {s s₁ s' : σ}
    (h : (a, s') ∈ support ((set s₁ >>= fun _ => (pure b : StateT σ ProbComp α)).run s)) :
    a = b ∧ s' = s₁ := by
  simpa only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind,
    support_pure, Set.mem_singleton_iff, Prod.mk.injEq] using h

private theorem epMgmt_eq_of_epoch_lt {St Msg C : Type} (s : GameState St Msg C) (Δ qep₁ qep₂ : ℕ)
    (P : Party) (bad : Bool) (h₁ : s.epoch P + 1 ≤ qep₁) (h₂ : s.epoch P + 1 ≤ qep₂) :
    s.epMgmt Δ qep₁ P bad = s.epMgmt Δ qep₂ P bad := by
  unfold GameState.epMgmt
  have : ¬ (qep₁ < s.epoch P + 1) ∧ ¬ (qep₂ < s.epoch P + 1) ∧
      ¬ (qep₁ < s.epoch P) ∧ ¬ (qep₂ < s.epoch P) := by omega
  simp [this]

private theorem epMgmt_epoch_trans' {St Msg C : Type} (s s₁ : GameState St Msg C) (Δ qep : ℕ)
    (Q : Party) (bad : Bool) (h : s.epMgmt Δ qep Q bad = some s₁) :
    (∀ R : Party, s₁.epoch R ≤ s.epoch R + 1) ∧ s₁.trans = s.trans ∧ s₁.st = s.st := by
  unfold GameState.epMgmt at h
  split_ifs at h <;> injection h with h <;> subst h
  · exact ⟨fun R => by by_cases hR : R = Q <;> simp [hR, GameState.leak], rfl, rfl⟩
  · exact ⟨fun R => by by_cases hR : R = Q <;> simp [hR], rfl, rfl⟩
  · exact ⟨fun _ => Nat.le_add_right _ 1, rfl, rfl⟩

private structure Fig8CapInv {Pt : Type} {ℓ : ℕ} (q m : ℕ) (gs : Fig8G Pt ℓ) : Prop where
  hep : ∀ Q : Party, gs.epoch Q + m ≤ q + 1
  htrans : ∀ r ∈ gs.trans, r.pos.epoch + m ≤ q + 1
  htcur : ∀ Q : Party, (gs.st Q).tcur + m ≤ q + 1

private theorem Fig8CapInv.mono {Pt : Type} {ℓ q m₁ m₂ : ℕ} {gs : Fig8G Pt ℓ}
    (hle : m₁ ≤ m₂) (h : Fig8CapInv q m₂ gs) : Fig8CapInv q m₁ gs :=
  ⟨fun Q => by have := h.hep Q; omega, fun r hr => by have := h.htrans r hr; omega,
   fun Q => by have := h.htcur Q; omega⟩

private theorem Fig8CapInv.withWin {Pt : Type} {ℓ q m : ℕ} {gs : Fig8G Pt ℓ}
    (h : Fig8CapInv q m gs) (w : Bool) : Fig8CapInv q m { gs with win := w } :=
  ⟨h.hep, h.htrans, h.htcur⟩

private def fig8RunImpl {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : Fig8Scheme Pt ℓ) (QEP : ℕ) (cfg : Fig8Cfg ℓ) :
    QueryImpl (FSpec' Pt ℓ) (StateT (Fig8G Pt ℓ) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (Fig8G Pt ℓ) ProbComp) +
    CryptoGames.SM.oracleImpl fig 3 QEP cfg

private theorem monadLift_prob_run' {σ α : Type} (p : ProbComp α) (s : σ) :
    (liftM p : StateT σ ProbComp α).run s = (p >>= fun a => pure (a, s)) := rfl

private theorem simulateQ_fig8RunImpl_inr {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : Fig8Scheme Pt ℓ) (QEP : ℕ) (cfg : Fig8Cfg ℓ)
    (t : (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt)).Domain) (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8RunImpl fig QEP cfg) (query (spec := unifSpec +
      CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
        (BitVec 256) (Fig8C Pt)) (.inr t))).run gs =
      (CryptoGames.SM.oracleImpl fig 3 QEP cfg t).run gs := by
  simp only [query, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]; rfl

private theorem simulateQ_fig8RunImpl_liftProb {Pt α : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : Fig8Scheme Pt ℓ) (QEP : ℕ) (cfg : Fig8Cfg ℓ) (p : ProbComp α) (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8RunImpl fig QEP cfg) (liftM p : Fig8Comp Pt ℓ α)).run gs =
      (p >>= fun a => pure (a, gs)) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t mx ih =>
    change (simulateQ (fig8RunImpl fig QEP cfg)
        (query (spec := FSpec' Pt ℓ) (.inl t) >>= fun u => liftM (mx u))).run gs =
      ((query t >>= mx) >>= fun a => pure (a, gs))
    rw [simulateQ_bind, StateT.run_bind, bind_assoc]
    have hinl : (simulateQ (fig8RunImpl fig QEP cfg)
        (query (spec := FSpec' Pt ℓ) (.inl t))).run gs = (query t >>= fun u => pure (u, gs)) := by
      simp only [query, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]; rfl
    rw [hinl]; simp only [bind_assoc, pure_bind]; exact bind_congr fun u => ih u

private abbrev lFig8' {Pt : Type} [Zero Pt] (ℓ : ℕ) (C : Crypto) (codec : SignalMessageProtoCodec)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (lam : Pt) :=
  lFig8 Dh encPt C codec ℓ encT idOf 25000 lam

section Fig8CapStep
variable {Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
  {C : Crypto} {codec : SignalMessageProtoCodec} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}

private theorem lFig8_send_tcur_le (st : Fig8St Pt)
    (m : LibsignalMsgPublicPart × Plain ℓ) (coins : BitVec 256) :
    ((lFig8' ℓ C codec Dh encPt encT idOf lam).send st m coins).1.tcur ≤ st.tcur + 1 := by
  dsimp only [lFig8', lFig8, CryptoGames.SM.Construction.scheme, CryptoGames.SM.Construction.send]
  by_cases hs : st.id.sendsIn (st.tcur + 1) = true
  · simp only [hs, ↓reduceIte, lFS, CryptoGames.FSAEAD.fromAEADPRG]; omega
  · simp only [hs, Bool.false_eq_true, ↓reduceIte]; cases st.vS <;> simp

private theorem lFig8_receive_tcur_le (st st' : Fig8St Pt) (c : Fig8C Pt) (t i : ℕ)
    (pm : LibsignalMsgPublicPart × Plain ℓ)
    (h : (lFig8' ℓ C codec Dh encPt encT idOf lam).receive st c = some (st', t, i, pm)) :
    t ≤ st.tcur + 1 ∧ st'.tcur ≤ st.tcur + 1 := by
  dsimp only [lFig8', lFig8, CryptoGames.SM.Construction.scheme, CryptoGames.SM.Construction.receive] at h
  split at h
  · cases h
  · rename_i h1
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt] at h1
    split at h
    · cases h
    · rename_i s₁ hs₁
      have hs₁_le : s₁.tcur ≤ st.tcur + 1 := by
        split_ifs at hs₁
        · rcases hc12 : c.1.2 with _ | _ <;> rw [hc12] at hs₁
          · cases hs₁
          · injection hs₁ with hs₁; subst hs₁; exact h1.2
        · injection hs₁ with hs₁; subst hs₁; exact Nat.le_add_right _ 1
      split at h
      · cases h
      · rename_i v _
        rcases hfs : (lFS C codec ℓ encT idOf 25000).receive v c.1 c.2 with _ | ⟨v₁, i₁, pm₁⟩ <;>
          rw [hfs] at h
        · cases h
        · injection h with h; injection h with hst' ht'; injection ht' with ht' _
          subst hst' ht'; exact ⟨h1.2, hs₁_le⟩

private theorem fig8CapInv_init (q : ℕ) (k : BitVec 256 × BitVec 256) (b : Bool) :
    Fig8CapInv q q (CryptoGames.SM.initState (lFig8' ℓ C codec Dh encPt encT idOf lam) k b) where
  hep _ := by dsimp [CryptoGames.SM.initState]; omega
  htrans _ hr := by simp [CryptoGames.SM.initState] at hr
  htcur Q := by
    dsimp only [CryptoGames.SM.initState, lFig8', lFig8, CryptoGames.SM.Construction.scheme,
      CryptoGames.SM.Construction.initParty]
    cases Q <;> dsimp only [] <;> omega

private theorem fig8CapInv_record {q m QEP : ℕ} {gs s₁ : Fig8G Pt ℓ} {Q : Party}
    {bad isChall : Bool} (msg : LibsignalMsgPublicPart × Plain ℓ) (coins : BitVec 256)
    (hfg : Fig8CapInv q (m + 1) gs) (hep : gs.epMgmt 3 QEP Q bad = some s₁) :
    let out := (lFig8' ℓ C codec Dh encPt encT idOf lam).send (s₁.st Q) msg coins
    Fig8CapInv q m (s₁.record 3 Q out.1 ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, msg, out.2⟩ isChall) := by
  obtain ⟨hep_le, htr, hst⟩ := epMgmt_epoch_trans' gs s₁ 3 QEP Q bad hep
  have htcur' := lFig8_send_tcur_le (C := C) (codec := codec) (Dh := Dh) (encPt := encPt)
    (encT := encT) (idOf := idOf) (lam := lam) (s₁.st Q) msg coins
  have hfg0 := hfg.mono (Nat.le_succ m)
  refine ⟨fun R => by dsimp only [GameState.record]; have := hep_le R; have := hfg.hep R; omega,
    fun r hr => by
      dsimp only [GameState.record] at hr
      rcases List.mem_cons.mp hr with rfl | hr
      · dsimp only []; have := hep_le Q; have := hfg.hep Q; omega
      · rw [htr] at hr; exact hfg0.htrans r hr,
    fun R => by
      dsimp only [GameState.record]; by_cases hR : R = Q
      · subst hR; simp only [Function.update_self]; rw [hst] at htcur' ⊢; have := hfg.htcur R; omega
      · simp only [Function.update_of_ne hR, hst]; exact hfg0.htcur R⟩

private theorem fig8CapInv_accept {q m : ℕ} {gs : Fig8G Pt ℓ} {Q : Party} {c : Fig8C Pt}
    {st' : Fig8St Pt} {t i : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ}
    (pos : Pos) (hpos : pos.epoch + m ≤ q + 1) (hfg : Fig8CapInv q (m + 1) gs)
    (hrcv : (lFig8' ℓ C codec Dh encPt encT idOf lam).receive (gs.st Q) c = some (st', t, i, pm)) :
    Fig8CapInv q m (gs.accept Q st' pos) := by
  obtain ⟨_, hst'⟩ := lFig8_receive_tcur_le (gs.st Q) st' c t i pm hrcv
  have hfg0 := hfg.mono (Nat.le_succ m)
  refine ⟨fun R => by
      dsimp only [GameState.accept, GameState.delete]; by_cases hR : R = Q
      · subst hR; simp only [Function.update_self]; have := hfg0.hep R; omega
      · simp only [Function.update_of_ne hR]; exact hfg0.hep R,
    fun r hr => hfg0.htrans r (List.mem_of_mem_filter hr),
    fun R => by
      dsimp only [GameState.accept, GameState.delete]; by_cases hR : R = Q
      · subst hR; simp only [Function.update_self]; have := hfg.htcur R; omega
      · simp only [Function.update_of_ne hR]; exact hfg0.htcur R⟩

private theorem transmitImpl_qep_eq_and_inv {q m QEP₁ QEP₂ : ℕ}
    (hQ₁ : q + 1 ≤ QEP₁) (hQ₂ : q + 1 ≤ QEP₂)
    (Q : Party) (msg : LibsignalMsgPublicPart × Plain ℓ) (rc : Option (BitVec 256))
    (gs : Fig8G Pt ℓ) (hfg : Fig8CapInv q (m + 1) gs) :
    let fig := lFig8' ℓ C codec Dh encPt encT idOf lam
    (CryptoGames.SM.transmitImpl fig 3 QEP₁ (Q, msg, rc)).run gs =
      (CryptoGames.SM.transmitImpl fig 3 QEP₂ (Q, msg, rc)).run gs ∧
    ∀ u gs', (u, gs') ∈ support ((CryptoGames.SM.transmitImpl fig 3 QEP₁ (Q, msg, rc)).run gs) →
      Fig8CapInv q m gs' := by
  intro fig; have hfg0 := hfg.mono (Nat.le_succ m)
  have hep_eq : ∀ bad, gs.epMgmt 3 QEP₁ Q bad = gs.epMgmt 3 QEP₂ Q bad := fun bad =>
    epMgmt_eq_of_epoch_lt gs 3 QEP₁ QEP₂ Q bad (by have := hfg.hep Q; omega) (by have := hfg.hep Q; omega)
  refine ⟨?_, fun u gs' hmem => ?_⟩
  · unfold CryptoGames.SM.transmitImpl
    by_cases hw : gs.win = true
    · simp [hw]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        monadLift_prob_run', pure_bind, bind_assoc]
      exact bind_congr fun ⟨_, bad⟩ => by rw [hep_eq bad]
  · unfold CryptoGames.SM.transmitImpl at hmem
    by_cases hw : gs.win = true <;>
      simp only [hw, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_get, pure_bind] at hmem
    · rcases mem_st_pure hmem with ⟨_, rfl⟩; exact hfg0
    · simp only [monadLift_prob_run', bind_assoc, pure_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨coins, bad⟩, -, hmem⟩ := hmem
      rcases hep : gs.epMgmt 3 QEP₁ Q bad with _ | s₁ <;> simp only [hep] at hmem
      · rcases mem_st_pure hmem with ⟨_, rfl⟩; exact hfg0
      · rcases mem_st_set_pure hmem with ⟨_, rfl⟩; exact fig8CapInv_record (isChall := false) msg coins hfg hep

private theorem challImpl_qep_eq_and_inv {q m QEP₁ QEP₂ : ℕ}
    (hQ₁ : q + 1 ≤ QEP₁) (hQ₂ : q + 1 ≤ QEP₂) (cfg : Fig8Cfg ℓ)
    (Q : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (rc : Option (BitVec 256))
    (gs : Fig8G Pt ℓ) (hfg : Fig8CapInv q (m + 1) gs) :
    let fig := lFig8' ℓ C codec Dh encPt encT idOf lam
    (CryptoGames.SM.challImpl fig 3 QEP₁ cfg (Q, m₀, m₁, rc)).run gs =
      (CryptoGames.SM.challImpl fig 3 QEP₂ cfg (Q, m₀, m₁, rc)).run gs ∧
    ∀ u gs', (u, gs') ∈ support ((CryptoGames.SM.challImpl fig 3 QEP₁ cfg (Q, m₀, m₁, rc)).run gs) →
      Fig8CapInv q m gs' := by
  intro fig; have hfg0 := hfg.mono (Nat.le_succ m)
  have hep_eq : ∀ bad, gs.epMgmt 3 QEP₁ Q bad = gs.epMgmt 3 QEP₂ Q bad := fun bad =>
    epMgmt_eq_of_epoch_lt gs 3 QEP₁ QEP₂ Q bad (by have := hfg.hep Q; omega) (by have := hfg.hep Q; omega)
  refine ⟨?_, fun u gs' hmem => ?_⟩
  · unfold CryptoGames.SM.challImpl
    by_cases hw : gs.win = true
    · simp [hw]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
        monadLift_prob_run', pure_bind, bind_assoc]
      exact bind_congr fun ⟨_, bad⟩ => by rw [hep_eq bad]
  · unfold CryptoGames.SM.challImpl at hmem
    by_cases hw : gs.win = true <;>
      simp only [hw, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_get, pure_bind] at hmem
    · rcases mem_st_pure hmem with ⟨_, rfl⟩; exact hfg0
    · simp only [monadLift_prob_run', bind_assoc, pure_bind, mem_support_bind_iff] at hmem
      obtain ⟨⟨coins, bad⟩, -, hmem⟩ := hmem
      rcases hep : gs.epMgmt 3 QEP₁ Q bad with _ | s₁ <;> simp only [hep] at hmem
      · rcases mem_st_pure hmem with ⟨_, rfl⟩; exact hfg0
      · by_cases hch : (!(s₁.safeCh 3 Q) || !(cfg.challAllowedIn (s₁.epoch Q))) = true <;>
          simp only [hch, ↓reduceIte, Bool.false_eq_true] at hmem
        · rcases mem_st_pure hmem with ⟨_, rfl⟩; exact hfg0
        · rcases mem_st_set_pure hmem with ⟨_, rfl⟩; exact fig8CapInv_record (isChall := true) _ coins hfg hep

private theorem deliverImpl_inv {q m : ℕ} (cfg : Fig8Cfg ℓ)
    (Q : Party) (c : Fig8C Pt) (gs : Fig8G Pt ℓ) (hfg : Fig8CapInv q (m + 1) gs) :
    let fig := lFig8' ℓ C codec Dh encPt encT idOf lam
    ∀ u gs', (u, gs') ∈ support ((CryptoGames.SM.deliverImpl fig cfg (Q, c)).run gs) →
      Fig8CapInv q m gs' ∧ ∀ t' i' pm', u = some (RecvResult.accepted t' i' pm') → t' + m ≤ q + 1 := by
  intro fig u gs' hmem; have hfg0 := hfg.mono (Nat.le_succ m); unfold CryptoGames.SM.deliverImpl at hmem
  by_cases hw : gs.win = true <;>
    simp only [hw, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_get, pure_bind] at hmem
  · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hfg0, fun _ _ _ hu => nomatch hu⟩
  · rcases hin : gs.inTransit Q.other c with _ | r <;> simp only [hin] at hmem
    · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hfg0, fun _ _ _ hu => nomatch hu⟩
    · have hr_ep : r.pos.epoch + m ≤ q + 1 := by have := hfg.htrans r (List.mem_of_find?_eq_some hin); omega
      rcases hrcv : fig.receive (gs.st Q) c with _ | ⟨st', t', i', m'⟩ <;> simp only [hrcv] at hmem
      · split_ifs at hmem
        · rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩; exact ⟨hfg0.withWin true, fun _ _ _ hu => nomatch hu⟩
        · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hfg0, fun _ _ _ hu => nomatch hu⟩
      · obtain ⟨ht'_le, _⟩ := lFig8_receive_tcur_le (gs.st Q) st' c t' i' m' hrcv
        have ht'_m : t' + m ≤ q + 1 := by have := hfg.htcur Q; omega
        have hacc := fig8CapInv_accept r.pos hr_ep hfg hrcv
        split_ifs at hmem <;> (
          rcases mem_st_set_pure hmem with ⟨hu, rfl⟩
          exact ⟨by first | exact hacc.withWin true | exact hacc,
            fun _ _ _ hu' => by rw [hu] at hu'; cases hu'; exact ht'_m⟩)

private theorem injectImpl_qep_eq_and_inv {q m QEP₁ QEP₂ : ℕ}
    (hQ₁ : q + 1 ≤ QEP₁) (hQ₂ : q + 1 ≤ QEP₂) (cfg : Fig8Cfg ℓ)
    (Q : Party) (c : Fig8C Pt) (gs : Fig8G Pt ℓ) (hfg : Fig8CapInv q (m + 1) gs) :
    let fig := lFig8' ℓ C codec Dh encPt encT idOf lam
    (CryptoGames.SM.injectImpl fig 3 QEP₁ cfg (Q, c)).run gs =
      (CryptoGames.SM.injectImpl fig 3 QEP₂ cfg (Q, c)).run gs ∧
    ∀ u gs', (u, gs') ∈ support ((CryptoGames.SM.injectImpl fig 3 QEP₁ cfg (Q, c)).run gs) →
      Fig8CapInv q m gs' ∧ ∀ t' i' pm', u = some (RecvResult.accepted t' i' pm') → t' + m ≤ q + 1 := by
  intro fig; have hfg0 := hfg.mono (Nat.le_succ m); refine ⟨?_, fun u gs' hmem => ?_⟩
  · unfold CryptoGames.SM.injectImpl; simp only [StateT.run_bind, StateT.run_get, pure_bind]
    by_cases hw : (gs.win || (gs.inTransit Q.other c).isSome || !(gs.safeInj 3)) = true
    · simp only [hw, ↓reduceIte]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      rcases hrcv : fig.receive (gs.st Q) c with _ | ⟨st', t', i', m'⟩
      · rfl
      · obtain ⟨ht'_le, _⟩ := lFig8_receive_tcur_le (gs.st Q) st' c t' i' m' hrcv
        have ht'_q : t' ≤ q + 1 := by have := hfg.htcur Q; omega
        have h1 : ¬ (QEP₁ + 1 < t') := by omega
        have h2 : ¬ (QEP₂ + 1 < t') := by omega
        simp only [h1, h2, ↓reduceIte]
  · unfold CryptoGames.SM.injectImpl at hmem
    by_cases hw : (gs.win || (gs.inTransit Q.other c).isSome || !(gs.safeInj 3)) = true <;>
      simp only [hw, ↓reduceIte, Bool.false_eq_true, StateT.run_bind, StateT.run_get, pure_bind] at hmem
    · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hfg0, fun _ _ _ hu => nomatch hu⟩
    · rcases hrcv : fig.receive (gs.st Q) c with _ | ⟨st', t', i', m'⟩ <;> simp only [hrcv] at hmem
      · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hfg0, fun _ _ _ hu => nomatch hu⟩
      · obtain ⟨ht'_le, _⟩ := lFig8_receive_tcur_le (gs.st Q) st' c t' i' m' hrcv
        have ht'_m : t' + m ≤ q + 1 := by have := hfg.htcur Q; omega
        have h1 : ¬ (QEP₁ + 1 < t') := by omega
        simp only [h1, ↓reduceIte] at hmem
        by_cases htriv : gs.trivial 3 ⟨Q.other, t', i'⟩ = true <;>
          simp only [htriv, ↓reduceIte, Bool.false_eq_true] at hmem
        · rcases mem_st_set_pure hmem with ⟨hu, rfl⟩
          exact ⟨fig8CapInv_accept ⟨Q.other, t', i'⟩ ht'_m hfg hrcv,
            fun _ _ _ hu' => by rw [hu] at hu'; cases hu'; exact ht'_m⟩
        · split_ifs at hmem
          · rcases mem_st_set_pure hmem with ⟨rfl, rfl⟩; exact ⟨hfg0.withWin true, fun _ _ _ hu => nomatch hu⟩
          · rcases mem_st_pure hmem with ⟨rfl, rfl⟩; exact ⟨hfg0, fun _ _ _ hu => nomatch hu⟩

end Fig8CapStep

private theorem corrImpl_inv {Pt : Type} {ℓ q m : ℕ}
    (Q : Party) (gs : Fig8G Pt ℓ) (hfg : Fig8CapInv q (m + 1) gs) :
    ∀ u gs', (u, gs') ∈ support ((CryptoGames.SM.corrImpl Q).run gs) → Fig8CapInv q m gs' := by
  intro u gs' hmem; have hfg0 := hfg.mono (Nat.le_succ m)
  unfold CryptoGames.SM.corrImpl at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hw : (gs.win || !(gs.corrAllowed Q)) = true <;>
    simp only [hw, ↓reduceIte, Bool.false_eq_true] at hmem
  · rcases mem_st_pure hmem with ⟨_, rfl⟩; exact hfg0
  · rcases mem_st_set_pure hmem with ⟨_, rfl⟩; exact ⟨hfg0.hep, hfg0.htrans, hfg0.htcur⟩

private structure SimBaseCapInv {PQ Pt : Type} {ℓ : ℕ} (q m : ℕ) (s : SimState PQ Pt ℓ) : Prop where
  hep : ∀ Q : Party, s.mir.epoch Q + m ≤ q + 1
  htrans : ∀ r ∈ s.mir.trans, r.pos.epoch + m ≤ q + 1

private theorem SimBaseCapInv.mono {PQ Pt : Type} {ℓ q m₁ m₂ : ℕ} {s : SimState PQ Pt ℓ}
    (hle : m₁ ≤ m₂) (h : SimBaseCapInv q m₂ s) : SimBaseCapInv q m₁ s :=
  ⟨fun Q => by have := h.hep Q; omega, fun r hr => by have := h.htrans r hr; omega⟩

private abbrev SimCCapInv {PQ Pt : Type} {ℓ : ℕ} (q m : ℕ) (sC : SimSt PQ Pt ℓ) : Prop :=
  SimBaseCapInv q m sC.base

private abbrev runStepC {PQ Pt α : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : Fig8Scheme Pt ℓ) (QEP : ℕ) (cfg : Fig8Cfg ℓ)
    (act : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) α) (sC : SimSt PQ Pt ℓ) (gs : Fig8G Pt ℓ) :
    ProbComp ((α × SimSt PQ Pt ℓ) × Fig8G Pt ℓ) :=
  (simulateQ (fig8RunImpl fig QEP cfg) (act.run sC)).run gs

private structure StepCEqAndInv {PQ Pt α : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : Fig8Scheme Pt ℓ) (q m QEP : ℕ) (cfg : Fig8Cfg ℓ)
    (act₁ act₂ : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) α)
    (sC : SimSt PQ Pt ℓ) (gs : Fig8G Pt ℓ) : Prop where
  heq : runStepC fig QEP cfg act₁ sC gs = runStepC fig QEP cfg act₂ sC gs
  hinv : ∀ p gs', (p, gs') ∈ support (runStepC fig QEP cfg act₁ sC gs) →
    SimCCapInv q m p.2 ∧ Fig8CapInv q m gs'

section Fig8RunHelpers
variable {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
  {fig : Fig8Scheme Pt ℓ} {QEP : ℕ} {cfg : Fig8Cfg ℓ}

private theorem runOnBaseState_idHook_run {PQ α : Type}
    (m : StateT (SimState PQ Pt ℓ) (Fig8Comp Pt ℓ) α) (sC : SimSt PQ Pt ℓ) :
    (runOnBaseState (H := idHook) m).run sC =
      (m.run sC.base >>= fun p => pure (p.1, { sC with base := p.2 })) := rfl

private theorem mem_sim_pure {σ α : Type} {a a' : α} {s s' : σ} {gs gs' : Fig8G Pt ℓ}
    (h : ((a', s'), gs') ∈ support ((simulateQ (fig8RunImpl fig QEP cfg)
      ((pure a : StateT σ (Fig8Comp Pt ℓ) α).run s)).run gs)) : a' = a ∧ s' = s ∧ gs' = gs := by
  simpa only [StateT.run_pure, simulateQ_pure, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq, and_assoc] using h

private theorem mem_sim_set_pure {σ α : Type} {a a' : α} {s s₁ s' : σ} {gs gs' : Fig8G Pt ℓ}
    (h : ((a', s'), gs') ∈ support ((simulateQ (fig8RunImpl fig QEP cfg)
      ((set s₁ >>= fun _ => (pure a : StateT σ (Fig8Comp Pt ℓ) α)).run s)).run gs)) :
    a' = a ∧ s' = s₁ ∧ gs' = gs := by
  simpa only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, simulateQ_pure,
    support_pure, Set.mem_singleton_iff, Prod.mk.injEq, and_assoc] using h

private theorem step_pure {PQ α : Type} {q m : ℕ} (a : α)
    {sC : SimSt PQ Pt ℓ} {gs : Fig8G Pt ℓ} (hsC : SimCCapInv q m sC) (hfg : Fig8CapInv q m gs) :
    StepCEqAndInv fig q m QEP cfg (pure a) (pure a) sC gs :=
  ⟨rfl, fun ⟨_, _⟩ _ hm => by rcases mem_sim_pure hm with ⟨_, rfl, rfl⟩; exact ⟨hsC, hfg⟩⟩

private theorem step_ite {PQ α : Type} {q m : ℕ} {c : Prop} [Decidable c]
    {x₁ x₂ y₁ y₂ : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) α} {sC : SimSt PQ Pt ℓ} {gs : Fig8G Pt ℓ}
    (hx : c → StepCEqAndInv fig q m QEP cfg x₁ x₂ sC gs)
    (hy : ¬ c → StepCEqAndInv fig q m QEP cfg y₁ y₂ sC gs) :
    StepCEqAndInv fig q m QEP cfg (if c then x₁ else y₁) (if c then x₂ else y₂) sC gs := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · exact hx hc
  · exact hy hc

private theorem step_get {PQ α : Type} {q m : ℕ}
    {f₁ f₂ : SimSt PQ Pt ℓ → StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) α}
    {sC : SimSt PQ Pt ℓ} {gs : Fig8G Pt ℓ}
    (h : StepCEqAndInv fig q m QEP cfg (f₁ sC) (f₂ sC) sC gs) :
    StepCEqAndInv fig q m QEP cfg (get >>= f₁) (get >>= f₂) sC gs :=
  ⟨by unfold runStepC; simp only [StateT.run_bind, StateT.run_get, pure_bind]; exact h.heq,
   fun p gs' hm => by
     unfold runStepC at hm; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hm
     exact h.hinv p gs' hm⟩

private theorem step_modify {PQ α : Type} {q m : ℕ} (f : SimSt PQ Pt ℓ → SimSt PQ Pt ℓ)
    {k₁ k₂ : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) α} {sC : SimSt PQ Pt ℓ} {gs : Fig8G Pt ℓ}
    (h : StepCEqAndInv fig q m QEP cfg k₁ k₂ (f sC) gs) :
    StepCEqAndInv fig q m QEP cfg (modify f >>= fun _ => k₁) (modify f >>= fun _ => k₂) sC gs :=
  ⟨by unfold runStepC; simp only [StateT.run_bind, StateT.run_modify, pure_bind]; exact h.heq,
   fun p gs' hm => by
     unfold runStepC at hm; simp only [StateT.run_bind, StateT.run_modify, pure_bind] at hm
     exact h.hinv p gs' hm⟩

private theorem onAccept_simBaseCapInv {PQ : Type} {q m qep : ℕ} (Q : Party)
    (w : List (BitVec 8)) (isDel : Bool) (t i : ℕ) (msg : Plain ℓ)
    (ci? : Option ℕ) (T : PublicKey) (pq' : PQ)
    (s : SimState PQ Pt ℓ) (hs : SimBaseCapInv q m s)
    (ht : ¬ isDel → t + m ≤ q + 1) (gs : Fig8G Pt ℓ) (hfg : Fig8CapInv q m gs) :
    ∀ p gs', (p, gs') ∈ support ((simulateQ (fig8RunImpl fig QEP cfg)
        ((onAccept (PQ := PQ) (Pt := Pt) (ℓ := ℓ) (qep := qep)
          Q w isDel t i msg ci? T pq').run s)).run gs) →
      SimBaseCapInv q m p.2 ∧ Fig8CapInv q m gs' := by
  have hacc : ∀ (pos : Pos), pos.epoch + m ≤ q + 1 →
      SimBaseCapInv q m { s with
        mir := s.mir.accept Q () pos, pq := Function.update s.pq Q pq',
        unackA := s.unackA && Q != Party.A,
        chains := Function.update s.chains Q (match ci? with
          | some ci => (s.chains Q).modify ci (·.accept i)
          | none => CryptoGames.Ratchet.LibsignalSim.pushChain (s.chains Q)
              (CryptoGames.Ratchet.LibsignalSim.GhostChain.accept ⟨some T, t, 0, []⟩ i)) } :=
    fun pos hpos => ⟨fun R => by
        dsimp only [GameState.accept, GameState.delete]; by_cases hR : R = Q
        · subst hR; simp only [Function.update_self]; have := hs.hep R; omega
        · simp only [Function.update_of_ne hR]; exact hs.hep R,
      fun r hr => hs.htrans r (List.mem_of_mem_filter hr)⟩
  intro ⟨a', s'⟩ gs' hmem; unfold onAccept at hmem
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  cases isDel with
  | true =>
    simp only [↓reduceIte] at hmem
    rcases hin : s.mir.inTransit Q.other w with _ | r <;> simp only [hin] at hmem
    · rcases mem_sim_pure hmem with ⟨_, rfl, rfl⟩; exact ⟨hs, hfg⟩
    · dsimp only [CryptoGames.Ratchet.LibsignalSim.putS] at hmem
      rcases mem_sim_set_pure hmem with ⟨_, rfl, rfl⟩
      exact ⟨hacc r.pos (hs.htrans r (List.mem_of_find?_eq_some hin)), hfg⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hmem
    by_cases hcap : qep + 1 < t <;> simp only [hcap, ↓reduceIte] at hmem
    · rcases mem_sim_pure hmem with ⟨_, rfl, rfl⟩; exact ⟨hs, hfg⟩
    · by_cases htriv : s.mir.trivial 3 ⟨Q.other, t, i⟩ = true <;>
        simp only [htriv, ↓reduceIte, Bool.false_eq_true] at hmem
      · dsimp only [CryptoGames.Ratchet.LibsignalSim.putS] at hmem
        rcases mem_sim_set_pure hmem with ⟨_, rfl, rfl⟩
        exact ⟨hacc ⟨Q.other, t, i⟩ (ht (by decide)), hfg⟩
      · dsimp only [CryptoGames.Ratchet.LibsignalSim.putS] at hmem
        rcases mem_sim_set_pure hmem with ⟨_, rfl, rfl⟩; exact ⟨⟨hs.hep, hs.htrans⟩, hfg⟩

end Fig8RunHelpers

private theorem onAccept_qep_eq_of_le {PQ Pt : Type} {ℓ : ℕ} (qep₁ qep₂ : ℕ)
    (Q : Party) (w : List (BitVec 8)) (isDel : Bool) (t i : ℕ) (msg : Plain ℓ)
    (ci? : Option ℕ) (T : PublicKey) (pq' : PQ) (h₁ : t ≤ qep₁ + 1) (h₂ : t ≤ qep₂ + 1) :
    onAccept (PQ := PQ) (Pt := Pt) (ℓ := ℓ) (qep := qep₁) Q w isDel t i msg ci? T pq' =
      onAccept (qep := qep₂) Q w isDel t i msg ci? T pq' := by
  funext s; unfold onAccept
  have h1 : ¬ (qep₁ + 1 < t) := by omega
  have h2 : ¬ (qep₂ + 1 < t) := by omega
  simp only [h1, h2]

section SimStepInvs
variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
  {P : Params PQ PQC} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → List (BitVec 8)} {encT : Pt → PublicKey} {idOf : Party → IdentityKey} {lam : Pt}
  {q QEP qep₁ qep₂ : ℕ} {cfg : Fig8Cfg ℓ}

private theorem simSendC_stepCEqAndInv {m : ℕ}
    (hQ : q + 1 ≤ QEP) (hq₁ : q + 1 ≤ qep₁) (hq₂ : q + 1 ≤ qep₂)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC)
    (sC : SimSt PQ Pt ℓ) (hsC : SimCCapInv q (m + 1) sC)
    (gs : Fig8G Pt ℓ) (hfg : Fig8CapInv q (m + 1) gs) :
    let fig := lFig8' ℓ P.C P.codec Dh encPt encT idOf lam
    StepCEqAndInv fig q m QEP cfg
      (simSendC (P := P) (qep := qep₁) (fig := fig) (H := idHook) Q m₀ chal r)
      (simSendC (P := P) (qep := qep₂) (fig := fig) (H := idHook) Q m₀ chal r) sC gs := by
  intro fig; have hep_q : sC.base.mir.epoch Q + 1 ≤ q + 1 := by have := hsC.hep Q; omega
  have hRunEq : (simSendC (P := P) (qep := qep₁) (fig := fig) (H := idHook) Q m₀ chal r).run sC =
      (simSendC (P := P) (qep := qep₂) (fig := fig) (H := idHook) Q m₀ chal r).run sC := by
    unfold simSendC; simp only [StateT.run_bind, runOnBaseState_idHook_run]
    have hsEq : (simSend (P := P) (qep := qep₁) Q m₀ chal r).run sC.base =
        (simSend (P := P) (qep := qep₂) Q m₀ chal r).run sC.base := by
      unfold simSend; simp only [StateT.run_bind, StateT.run_get, pure_bind]
      rw [epMgmt_eq_of_epoch_lt sC.base.mir 3 qep₁ qep₂ Q r.isSome (hep_q.trans hq₁) (hep_q.trans hq₂)]
    rw [hsEq]
  refine ⟨by unfold runStepC; rw [hRunEq], fun ⟨a', sC'⟩ gs' hmem => ?_⟩
  have hs0 := hsC.mono (Nat.le_succ m); have hfg0 := hfg.mono (Nat.le_succ m)
  unfold runStepC simSendC at hmem
  simp only [StateT.run_bind, runOnBaseState_idHook_run, bind_assoc, pure_bind, simulateQ_bind,
    support_bind, Set.mem_iUnion] at hmem
  rcases hmem with ⟨⟨⟨res, s'⟩, gs_mid⟩, hsend, hcont⟩
  have hS : SimBaseCapInv q m s' ∧ Fig8CapInv q m gs_mid := by
    unfold simSend at hsend; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hsend
    by_cases hw : (sC.base.mir.win || !(CryptoGames.SM.noBobSendInEpoch0 sC.base.mir Q)) = true <;>
      simp only [hw, ↓reduceIte, Bool.false_eq_true] at hsend
    · rcases mem_sim_pure hsend with ⟨_, rfl, rfl⟩; exact ⟨hs0, hfg0⟩
    · rcases hep : sC.base.mir.epMgmt 3 qep₁ Q r.isSome with _ | s₁ <;> simp only [hep] at hsend
      · rcases mem_sim_pure hsend with ⟨_, rfl, rfl⟩; exact ⟨hs0, hfg0⟩
      · by_cases hch : (chal.isSome && !(s₁.safeCh 3 Q)) = true <;>
          simp only [hch, ↓reduceIte, Bool.false_eq_true] at hsend
        · rcases mem_sim_pure hsend with ⟨_, rfl, rfl⟩; exact ⟨hs0, hfg0⟩
        · obtain ⟨h_ep₁, h_tr₁, _⟩ := epMgmt_epoch_trans' sC.base.mir s₁ 3 qep₁ Q r.isSome hep
          have hs₁_ep : ∀ R, s₁.epoch R + m ≤ q + 1 := fun R => by
            have := h_ep₁ R; have := hsC.hep R; omega
          have hdraw : ∀ (k : PQC → Option (BitVec 256) →
              StateT (SimState PQ Pt ℓ) (Fig8Comp Pt ℓ) (Option (List (BitVec 8)))),
              ((res, s'), gs_mid) ∈ support ((simulateQ (fig8RunImpl fig QEP cfg) ((do
                let rq ← match r with
                  | some rq => pure rq | none => CryptoGames.Ratchet.LibsignalSim.coin PQC
                let rc : Option (BitVec 256) ← match r with
                  | some _ => some <$> CryptoGames.Ratchet.LibsignalSim.coin (BitVec 256)
                  | none => pure none
                k rq rc).run sC.base)).run gs) →
              ∃ rq rc, ((res, s'), gs_mid) ∈ support
                ((simulateQ (fig8RunImpl fig QEP cfg) ((k rq rc).run sC.base)).run gs) := fun k hk => by
            cases r with
            | some rq₀ =>
              simp only [StateT.run_bind, CryptoGames.Ratchet.LibsignalSim.coin,
                CryptoGames.Ratchet.LibsignalSim.liftQ, StateT.run_lift, pure_bind,
                map_eq_bind_pure_comp, Function.comp_def, bind_assoc, simulateQ_bind,
                support_bind, Set.mem_iUnion] at hk
              rcases hk with ⟨⟨rc₀, _⟩, hrc, hkt⟩; rw [simulateQ_fig8RunImpl_liftProb] at hrc
              simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff,
                Prod.mk.injEq] at hrc
              rcases hrc with ⟨_, _, _, rfl⟩; exact ⟨rq₀, some rc₀, hkt⟩
            | none =>
              simp only [StateT.run_bind, CryptoGames.Ratchet.LibsignalSim.coin,
                CryptoGames.Ratchet.LibsignalSim.liftQ, StateT.run_lift, pure_bind, bind_assoc,
                simulateQ_bind, support_bind, Set.mem_iUnion] at hk
              rcases hk with ⟨⟨rq₀, _⟩, hrq, hkt⟩; rw [simulateQ_fig8RunImpl_liftProb] at hrq
              simp only [support_bind, Set.mem_iUnion, support_pure, Set.mem_singleton_iff,
                Prod.mk.injEq] at hrq
              rcases hrq with ⟨_, _, _, rfl⟩; exact ⟨rq₀, none, hkt⟩
          obtain ⟨rq, rc, hmem'⟩ := hdraw _ hsend
          rcases hmk : CryptoGames.Ratchet.LibsignalSim.mkPub (P := P) sC.base Q rq
              (if s₁.epoch Q ≠ sC.base.mir.epoch Q then BitVec.ofNat 32 (sC.base.mir.idx Q - 1)
                else sC.base.pn Q) with _ | ⟨pq', pub⟩ <;> simp only [hmk] at hmem'
          · rcases mem_sim_pure hmem' with ⟨_, rfl, rfl⟩; exact ⟨hs0, hfg0⟩
          · rcases chal with _ | m₁ <;>
              (simp only [StateT.run_bind, simulateQ_bind, support_bind, Set.mem_iUnion] at hmem'
               rcases hmem' with ⟨⟨⟨u, s_m⟩, gs_m⟩, hqmem, hkt⟩
               simp only [CryptoGames.Ratchet.LibsignalSim.liftQ, StateT.run_lift, simulateQ_bind,
                 StateT.run_bind, CryptoGames.SM.transmitQuery, CryptoGames.SM.challQuery,
                 simulateQ_pure, StateT.run_pure, support_bind,
                 Set.mem_iUnion, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hqmem
               rcases hqmem with ⟨⟨u₀, gs₀⟩, humem, ⟨rfl, rfl⟩, rfl⟩
               rw [simulateQ_fig8RunImpl_inr] at humem
               have hfg_m : Fig8CapInv q m gs_m := by
                 first
                 | exact (transmitImpl_qep_eq_and_inv hQ hQ Q (pub, m₀) rc gs hfg).2 _ _ humem
                 | exact (challImpl_qep_eq_and_inv hQ hQ cfg Q (pub, m₀) (pub, m₁) rc gs hfg).2 _ _ humem
               rcases u with _ | c
               · rcases mem_sim_pure hkt with ⟨_, rfl, rfl⟩; exact ⟨hs0, hfg_m⟩
               · dsimp only [CryptoGames.Ratchet.LibsignalSim.putS] at hkt
                 rcases mem_sim_set_pure hkt with ⟨_, rfl, rfl⟩
                 refine ⟨⟨hs₁_ep, fun rec0 hr => ?_⟩, hfg_m⟩
                 rcases List.mem_cons.mp hr with rfl | hr'
                 · exact hs₁_ep Q
                 · rw [h_tr₁] at hr'; exact hs0.htrans rec0 hr')
  rcases res with _ | w
  · rcases mem_sim_pure hcont with ⟨_, rfl, rfl⟩; exact hS
  · simp only [StateT.run_bind, StateT.run_get, StateT.run_set, pure_bind] at hcont
    rcases mem_sim_pure hcont with ⟨_, rfl, rfl⟩; exact hS

private theorem fwdAnswerC_stepCEqAndInv {m : ℕ}
    (hQ : q + 1 ≤ QEP) (hq₁ : q + 1 ≤ qep₁) (hq₂ : q + 1 ≤ qep₂)
    (Q : Party) (w : List (BitVec 8)) (isDel : Bool) (ci? : Option ℕ) (T : PublicKey)
    (pq' : PQ) (c' : Fig8C Pt)
    (sC : SimSt PQ Pt ℓ) (hsC : SimCCapInv q (m + 1) sC) (gs : Fig8G Pt ℓ) (hfg : Fig8CapInv q (m + 1) gs) :
    let fig := lFig8' ℓ P.C P.codec Dh encPt encT idOf lam
    let fs := lFS P.C P.codec ℓ encT idOf 25000
    StepCEqAndInv fig q m QEP cfg
      (fwdAnswerC (qep := qep₁) (fig := fig) (fs := fs) (H := idHook) Q w isDel ci? T pq' c')
      (fwdAnswerC (qep := qep₂) (fig := fig) (fs := fs) (H := idHook) Q w isDel ci? T pq' c') sC gs := by
  intro fig fs; have hsC0 := hsC.mono (Nat.le_succ m)
  have hFwd : ∀ p gs₁, (p, gs₁) ∈ support ((simulateQ (fig8RunImpl fig QEP cfg)
      ((fwd Q c').run sC.base)).run gs) →
      p.2 = sC.base ∧ Fig8CapInv q m gs₁ ∧
        ∀ t' i' pm', p.1 = some (RecvResult.accepted t' i' pm') → t' + m ≤ q + 1 := by
    intro p gs₁ hm; unfold fwd at hm; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hm
    split_ifs at hm <;>
      (simp only [CryptoGames.Ratchet.LibsignalSim.liftQ, StateT.run_lift, simulateQ_bind,
         StateT.run_bind, CryptoGames.SM.deliverQuery, CryptoGames.SM.injectQuery,
         simulateQ_pure, StateT.run_pure, support_bind,
         Set.mem_iUnion, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm
       rcases hm with ⟨⟨res, gs_m⟩, hq, ⟨rfl, rfl⟩, rfl⟩
       rw [simulateQ_fig8RunImpl_inr] at hq)
    · exact ⟨rfl, deliverImpl_inv cfg Q c' gs hfg _ _ hq⟩
    · exact ⟨rfl, (injectImpl_qep_eq_and_inv hQ hQ cfg Q c' gs hfg).2 _ _ hq⟩
  refine ⟨?_, fun ⟨ans, sC_out⟩ gs' hmem => ?_⟩
  · unfold runStepC fwdAnswerC
    simp only [StateT.run_bind, runOnBaseState_idHook_run, bind_assoc, pure_bind, simulateQ_bind]
    refine bind_congr_of_forall_mem_support _ fun ⟨⟨res, s₁⟩, gs₁⟩ hm => ?_
    obtain ⟨rfl, _, hacc_t⟩ := hFwd (res, s₁) gs₁ hm
    rcases res with _ | (_ | ⟨t', i', pm'⟩)
    · rfl
    · rfl
    · have ht'_m := hacc_t t' i' pm' rfl
      rw [show onAnswer (PQ := PQ) (Pt := Pt) (ℓ := ℓ) qep₁ Q w isDel ci? T pq'
            (some (.accepted t' i' pm')) =
          onAnswer (PQ := PQ) (Pt := Pt) (ℓ := ℓ) qep₂ Q w isDel ci? T pq'
            (some (.accepted t' i' pm')) from
        onAccept_qep_eq_of_le qep₁ qep₂ Q w isDel t' i'
          ((pm'.map (fun x : LibsignalMsgPublicPart × Plain ℓ => x.2)).getD default) ci? T pq'
          (by omega) (by omega)]
  · unfold runStepC fwdAnswerC at hmem
    simp only [StateT.run_bind, runOnBaseState_idHook_run, bind_assoc, pure_bind, simulateQ_bind,
      support_bind, Set.mem_iUnion] at hmem
    rcases hmem with ⟨⟨⟨res, s₁⟩, gs₁⟩, hfwd, hcont⟩
    obtain ⟨rfl, hfg₁, hacc_t⟩ := hFwd (res, s₁) gs₁ hfwd
    rcases res with _ | (_ | ⟨t', i', pm'⟩)
    · simp only [runOnBaseState_idHook_run, onAnswer, StateT.run_pure, pure_bind] at hcont
      rcases mem_sim_pure hcont with ⟨_, rfl, rfl⟩; exact ⟨hsC0, hfg₁⟩
    · simp only [runOnBaseState_idHook_run, onAnswer, StateT.run_pure, pure_bind] at hcont
      rcases mem_sim_pure hcont with ⟨_, rfl, rfl⟩; exact ⟨hsC0, hfg₁⟩
    · have ht'_m := hacc_t t' i' pm' rfl; dsimp only [onAnswer] at hcont
      simp only [StateT.run_bind, StateT.run_modify, runOnBaseState_idHook_run, pure_bind,
        simulateQ_bind, support_bind, Set.mem_iUnion] at hcont
      rcases hcont with ⟨⟨⟨u, s'⟩, gs₂⟩, hacc, hfin⟩
      have hcap := onAccept_simBaseCapInv Q w isDel t' i' _ ci? T pq'
        sC.base hsC0 (fun _ => ht'_m) gs₁ hfg₁ (u, s') gs₂ hacc
      rcases mem_sim_pure hfin with ⟨_, rfl, rfl⟩; exact hcap

private theorem fwdC_stepCEqAndInv {m : ℕ}
    (hQ : q + 1 ≤ QEP) (hq₁ : q + 1 ≤ qep₁) (hq₂ : q + 1 ≤ qep₂)
    (Q : Party) (w : List (BitVec 8)) (isDel : Bool) (ci? : Option ℕ) (T : PublicKey)
    (pq' : PQ) (honestC : Option (Fig8C Pt)) (c' : Fig8C Pt)
    (sC : SimSt PQ Pt ℓ) (hsC : SimCCapInv q (m + 1) sC) (gs : Fig8G Pt ℓ) (hfg : Fig8CapInv q (m + 1) gs) :
    let fig := lFig8' ℓ P.C P.codec Dh encPt encT idOf lam
    let fs := lFS P.C P.codec ℓ encT idOf 25000
    StepCEqAndInv fig q m QEP cfg
      (fwdC (P := P) (qep := qep₁) (fig := fig) (fs := fs) (H := idHook) Q w isDel ci? T pq' honestC c')
      (fwdC (P := P) (qep := qep₂) (fig := fig) (fs := fs) (H := idHook) Q w isDel ci? T pq' honestC c') sC gs := by
  intro fig fs; have hsC0 := hsC.mono (Nat.le_succ m); have hfg0 := hfg.mono (Nat.le_succ m)
  have hAns := fwdAnswerC_stepCEqAndInv (P := P) (Dh := Dh) (encPt := encPt) (encT := encT)
    (idOf := idOf) (lam := lam) (cfg := cfg) hQ hq₁ hq₂ Q w isDel ci? T pq' c' sC hsC gs hfg
  unfold fwdC; refine step_get ?_
  rcases honestC with _ | c
  · exact hAns
  · dsimp only []; refine step_ite (fun _ => ?_) (fun _ => hAns)
    rcases predictReceiveWithSnapshots (fig := fig) (fs := fs) P sC Q w c c' with _ | r
    · refine ⟨rfl, fun ⟨a', sC'⟩ gs' hm => ?_⟩
      unfold runStepC at hm
      rw [show ((StateT.lift (idHook.probe Q c') >>= fun _ => pure (some RecvResult.rejected)) :
          StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) (Option (RecvResult (Plain ℓ)))).run sC =
        (pure (some RecvResult.rejected) :
          StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) (Option (RecvResult (Plain ℓ)))).run sC from rfl] at hm
      rcases mem_sim_pure hm with ⟨_, rfl, rfl⟩; exact ⟨hsC0, hfg0⟩
    · unfold resyncC; rcases r with _ | ⟨t, i, pm⟩
      · exact step_pure (some RecvResult.rejected) hsC0 hfg0
      · have hOnEq : onAccept (PQ := PQ) (Pt := Pt) (ℓ := ℓ) (qep := qep₁) Q w true t i pm.2 ci? T pq' =
            onAccept (qep := qep₂) Q w true t i pm.2 ci? T pq' := by
          funext s; unfold onAccept; simp only [↓reduceIte]
        refine ⟨by unfold runStepC; simp only [hOnEq], fun ⟨a', sC'⟩ gs' hm => ?_⟩
        unfold runStepC liftC at hm
        rw [StateT.run_bind, StateT.run_lift, show idHook.lift (CryptoGames.SM.deliverQuery (St := Fig8St Pt)
            (Msg := LibsignalMsgPublicPart × Plain ℓ) (Coins := BitVec 256) (C := Fig8C Pt) Q c) =
            CryptoGames.SM.deliverQuery (St := Fig8St Pt) Q c from rfl] at hm
        simp only [bind_assoc, pure_bind, simulateQ_bind, StateT.run_bind,
          CryptoGames.SM.deliverQuery, support_bind, Set.mem_iUnion] at hm
        rcases hm with ⟨⟨res, gs_mid⟩, hdel, hcont⟩; rw [simulateQ_fig8RunImpl_inr] at hdel
        have hfg_m := (deliverImpl_inv cfg Q c gs hfg res gs_mid hdel).1
        rcases res with _ | (_ | _)
        · rcases mem_sim_pure hcont with ⟨_, rfl, rfl⟩; exact ⟨hsC0, hfg_m⟩
        · rcases mem_sim_pure hcont with ⟨_, rfl, rfl⟩; exact ⟨hsC0, hfg_m⟩
        · simp only [StateT.run_bind, StateT.run_modify, runOnBaseState_idHook_run, pure_bind,
            simulateQ_bind, support_bind, Set.mem_iUnion] at hcont
          rcases hcont with ⟨⟨⟨u, s'⟩, _⟩, hacc, hfin⟩
          rcases mem_sim_pure hfin with ⟨_, rfl, rfl⟩
          exact onAccept_simBaseCapInv Q w true t i pm.2 ci? T pq' sC.base hsC0
            (fun h => absurd rfl h) gs_mid hfg_m (u, s') _ hacc

private theorem simRecvC_stepCEqAndInv (decT : PublicKey → Option Pt) {m : ℕ}
    (hQ : q + 1 ≤ QEP) (hq₁ : q + 1 ≤ qep₁) (hq₂ : q + 1 ≤ qep₂)
    (Q : Party) (w : List (BitVec 8)) (isDel : Bool)
    (sC : SimSt PQ Pt ℓ) (hsC : SimCCapInv q (m + 1) sC) (gs : Fig8G Pt ℓ) (hfg : Fig8CapInv q (m + 1) gs) :
    let fig := lFig8' ℓ P.C P.codec Dh encPt encT idOf lam
    let fs := lFS P.C P.codec ℓ encT idOf 25000
    StepCEqAndInv fig q m QEP cfg
      (simRecvC (P := P) (encT := encT) (decT := decT) (qep := qep₁) (fig := fig) (fs := fs) (H := idHook) Q w isDel)
      (simRecvC (P := P) (encT := encT) (decT := decT) (qep := qep₂) (fig := fig) (fs := fs) (H := idHook) Q w isDel)
      sC gs := by
  intro fig fs; have hsC0 := hsC.mono (Nat.le_succ m); have hfg0 := hfg.mono (Nat.le_succ m)
  have hEv : ∀ T pq' c' sC' (hs' : SimCCapInv q (m + 1) sC'),
      StepCEqAndInv fig q m QEP cfg
        (fwdEvictC (qep := qep₁) (fig := fig) (fs := fs) (H := idHook) Q w isDel T pq' c')
        (fwdEvictC (qep := qep₂) (fig := fig) (fs := fs) (H := idHook) Q w isDel T pq' c')
        sC' gs := fun T pq' c' sC' hs' => by
    unfold fwdEvictC; refine step_get (step_ite (fun _ => ?_) fun _ =>
      fwdAnswerC_stepCEqAndInv (P := P) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
        (lam := lam) (cfg := cfg) hQ hq₁ hq₂ Q w isDel none T pq' c' sC' hs' gs hfg)
    refine ⟨rfl, fun ⟨a', sC''⟩ gs' hm => ?_⟩
    unfold runStepC idHook at hm; simp only [StateT.run_bind, StateT.run_lift, pure_bind] at hm
    rcases mem_sim_pure hm with ⟨_, rfl, rfl⟩; exact ⟨hs'.mono (Nat.le_succ m), hfg0⟩
  unfold simRecvC; refine step_get ?_
  refine step_ite (fun _ => step_pure none hsC0 hfg0) fun _ =>
    step_ite (fun _ => step_pure none hsC0 hfg0) fun _ =>
    step_ite (fun _ => step_pure none hsC0 hfg0) fun _ =>
    step_ite (fun _ => step_pure _ hsC0 hfg0) fun _ => ?_
  dsimp only []
  rcases (CryptoGames.LibsignalSession.signalWireCodec P.codec).parse (w.take (w.length - 8)) with _ | ⟨h, _⟩
  · exact step_pure _ hsC0 hfg0
  · refine step_ite (fun _ => step_pure _ hsC0 hfg0) fun _ =>
      step_ite (fun _ => step_pure _ hsC0 hfg0) fun _ => ?_
    rcases P.spqr.recv (sC.base.pq Q) h.pqRatchet with _ | ⟨pq', salt⟩
    · exact step_pure _ hsC0 hfg0
    · rcases hfi : (sC.base.chains Q).findIdx? (fun g => g.key == some h.senderRatchetKey) with
        _ | ci <;> simp only [hfi]
      · let honestC := (sC.base.honest.find? fun wc =>
            wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
        let raw (T : Pt) : Fig8C Pt :=
          ((sC.base.mir.epoch Q + 1, some T), h.counter.toNat + 1,
            (w.take (w.length - 8), CryptoGames.HMAC.bytesToWord64LE (w.drop (w.length - 8))),
            CryptoGames.effectiveHkdfSalt32 salt)
        let mkC (T : Pt) : Fig8C Pt := match honestC with
          | some c => if c.2.2.2 = CryptoGames.effectiveHkdfSalt32 salt then c else raw T
          | none => raw T
        let tail (qep : ℕ) : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) (Option (RecvResult (Plain ℓ))) :=
          if inReceiveOnlyEpoch sC.base.mir Q || decide (25000 < h.counter.toNat + 1 - 1) ||
              decide (2 ^ 32 ≤ h.counter.toNat + 1) then pure (some RecvResult.rejected)
          else match decT h.senderRatchetKey with
            | none => pure (some RecvResult.rejected)
            | some T =>
              if (honestC.map fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true then
                fwdEvictC (qep := qep) (fig := fig) (fs := fs) (H := idHook) Q w isDel
                  h.senderRatchetKey pq' (raw T)
              else fwdC (P := P) (qep := qep) (fig := fig) (fs := fs) (H := idHook) Q w isDel
                none h.senderRatchetKey pq' honestC (mkC T)
        have hTail : ∀ sC' (hs' : SimCCapInv q (m + 1) sC'),
            StepCEqAndInv fig q m QEP cfg (tail qep₁) (tail qep₂) sC' gs := fun sC' hs' =>
          step_ite (fun _ => step_pure _ (hs'.mono (Nat.le_succ m)) hfg0) fun _ => by
            rcases decT h.senderRatchetKey with _ | T
            · exact step_pure _ (hs'.mono (Nat.le_succ m)) hfg0
            · exact step_ite (fun _ => hEv h.senderRatchetKey pq' _ sC' hs') fun _ =>
                fwdC_stepCEqAndInv (P := P) (Dh := Dh) (encPt := encPt) (encT := encT)
                  (idOf := idOf) (lam := lam) (cfg := cfg) hQ hq₁ hq₂ Q w isDel none
                  h.senderRatchetKey pq' honestC (mkC T) sC' hs' gs hfg
        refine step_ite (fun _ => step_pure _ hsC0 hfg0) fun _ =>
          step_ite (fun _ => step_pure _ hsC0 hfg0) fun _ =>
          step_ite (fun _ => step_modify _ (hTail _ ⟨hsC.hep, hsC.htrans⟩)) fun _ => hTail sC hsC
      · exact step_ite (fun _ => step_pure _ hsC0 hfg0) fun _ =>
          fwdC_stepCEqAndInv (P := P) (Dh := Dh) (encPt := encPt) (encT := encT) (idOf := idOf)
            (lam := lam) (cfg := cfg) hQ hq₁ hq₂ Q w isDel (some ci) h.senderRatchetKey pq' _ _ sC hsC gs hfg

private theorem simCorrC_stepCEqAndInv {m : ℕ}
    (Q : Party) (sC : SimSt PQ Pt ℓ) (hsC : SimCCapInv q (m + 1) sC) (gs : Fig8G Pt ℓ) (hfg : Fig8CapInv q (m + 1) gs) :
    let fig := lFig8' ℓ P.C P.codec Dh encPt encT idOf lam
    StepCEqAndInv fig q m QEP cfg
      (simCorrC (P := P) (encT := encT) (H := idHook) Dh Q)
      (simCorrC (P := P) (encT := encT) (H := idHook) Dh Q) sC gs := by
  intro fig; have hsC0 := hsC.mono (Nat.le_succ m); have hfg0 := hfg.mono (Nat.le_succ m)
  refine ⟨rfl, fun ⟨a', sC'⟩ gs' hmem => ?_⟩
  unfold runStepC simCorrC at hmem; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hmem
  by_cases hc : (sC.base.mir.win || !(sC.base.mir.corrAllowed Q) ||
      inReceiveOnlyEpoch sC.base.mir Q ||
      !(CryptoGames.SM.noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q)) = true <;>
    simp only [hc, ↓reduceIte, Bool.false_eq_true] at hmem
  · rcases mem_sim_pure hmem with ⟨_, rfl, rfl⟩; exact ⟨hsC0, hfg0⟩
  · unfold liftC idHook at hmem
    simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, simulateQ_bind,
      CryptoGames.SM.corrQuery, support_bind, Set.mem_iUnion] at hmem
    rcases hmem with ⟨⟨res, gs_mid⟩, hcorr, hcont⟩; rw [simulateQ_fig8RunImpl_inr] at hcorr
    have hfg_mid := corrImpl_inv Q gs hfg res gs_mid hcorr
    rcases res with _ | _
    · rcases mem_sim_pure hcont with ⟨_, rfl, rfl⟩; exact ⟨hsC0, hfg_mid⟩
    · rcases mem_sim_set_pure hcont with ⟨_, rfl, rfl⟩; exact ⟨⟨hsC0.hep, hsC0.htrans⟩, hfg_mid⟩

end SimStepInvs

private def isInrQ {α β : Type} : α ⊕ β → Bool | .inl _ => false | .inr _ => true

private theorem runStepC_simulateQ_eq_of_step {PQ PQC Pt α : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : Fig8Scheme Pt ℓ) (q QEP : ℕ) (cfg : Fig8Cfg ℓ)
    (imp₁ imp₂ : QueryImpl (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC
      (List (BitVec 8))) (StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ)))
    (hinl : ∀ n sC gs,
      runStepC fig QEP cfg (imp₁ (.inl n)) sC gs =
        ((query (spec := unifSpec) n >>= fun v => pure (v, gs)) >>= fun p => pure ((p.1, sC), p.2)) ∧
      runStepC fig QEP cfg (imp₂ (.inl n)) sC gs =
        ((query (spec := unifSpec) n >>= fun v => pure (v, gs)) >>= fun p => pure ((p.1, sC), p.2)))
    (hinr : ∀ m' t sC gs, SimCCapInv q (m' + 1) sC → Fig8CapInv q (m' + 1) gs →
      StepCEqAndInv fig q m' QEP cfg (imp₁ (.inr t)) (imp₂ (.inr t)) sC gs)
    (mx : OracleComp (unifSpec + CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC
      (List (BitVec 8))) α) :
    ∀ m, mx.IsQueryBoundP (fun x => isInrQ x = true) m →
      ∀ sC gs, SimCCapInv q m sC → Fig8CapInv q m gs →
        runStepC fig QEP cfg (simulateQ imp₁ mx) sC gs =
        runStepC fig QEP cfg (simulateQ imp₂ mx) sC gs := by
  have hrb : ∀ {β γ : Type} (x : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) β)
      (f : β → StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) γ) sC₀ gs₀,
      runStepC fig QEP cfg (x >>= f) sC₀ gs₀ =
        (runStepC fig QEP cfg x sC₀ gs₀ >>= fun y => runStepC fig QEP cfg (f y.1.1) y.1.2 y.2) :=
    fun _ _ _ _ => by unfold runStepC; simp only [StateT.run_bind, simulateQ_bind]
  induction mx using OracleComp.inductionOn with
  | pure a => intros; rfl
  | query_bind qry cont ih =>
    intro m hm sC gs hsC hfg
    have hm' := (isQueryBoundP_query_bind_iff _ qry cont m).mp hm
    rw [simulateQ_query_bind, simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq]
    dsimp only [liftM, monadLift, MonadLiftT.monadLift]; rw [hrb, hrb]
    rcases qry with n | t
    · rw [(hinl n sC gs).1, (hinl n sC gs).2]
      refine bind_congr_of_forall_mem_support _ fun ⟨⟨u, sC'⟩, gs'⟩ hm => ?_
      rw [bind_assoc] at hm
      simp only [pure_bind, support_bind, Set.mem_iUnion, support_pure,
        Set.mem_singleton_iff, Prod.mk.injEq] at hm
      rcases hm with ⟨_, _, ⟨⟨rfl, rfl⟩, rfl⟩⟩
      exact ih u m (hm'.2 u) sC' gs' hsC hfg
    · rcases m with _ | m'
      · exfalso; simp [isInrQ] at hm'
      obtain ⟨hEq, hInv⟩ := hinr m' t sC gs hsC hfg; rw [hEq]
      refine bind_congr_of_forall_mem_support _ fun ⟨⟨u, sC'⟩, gs'⟩ hx => ?_
      obtain ⟨hsC', hfg'⟩ := hInv (u, sC') gs' (hEq ▸ hx)
      exact ih u m' (hm'.2 u) sC' gs' hsC' hfg'

end PrivateInfra

public section

/-- `Refine.libsignalToModularSchemeSim` forwards at most `q` Fig. 8 oracle queries when run on a
`q`-query session adversary `A`. -/
theorem libsignalToModularSchemeSim_queries
    {PQ PQC Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)))
    (hq : CryptoGames.SM.MakesAtMostQueries A q) :
    CryptoGames.SM.MakesAtMostQueries
      (libsignalToModularSchemeSim P ℓ Dh encPt encT decT idOf lam qep A) q := by
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  let fs := lFS P.C P.codec ℓ encT idOf 25000
  have hRej : QBC (PQ := PQ) (Pt := Pt) (ℓ := ℓ)
      (pure (some (RecvResult.rejected : RecvResult (Plain ℓ)))) 1 := qbc_pure _ 1
  have hSend : ∀ Q m₀ chal r,
      QBC (simSendC (P := P) (qep := qep) (fig := fig) (H := idHook) Q m₀ chal r) 1 := by
    intro Q m₀ chal r; unfold simSendC
    refine qbc_bind_r (qbc_runBase (qb_simSend P qep 1 hQu_QInr (fun _ _ _ _ => Nat.zero_lt_one)
      (fun _ _ _ _ _ _ => Nat.zero_lt_one) Q m₀ chal r)) fun res => ?_
    cases res with
    | none => exact qbc_pure none 0
    | some w => exact qbc_bind0 qbc_get fun _ => qbc_bind0 (qbc_set _) fun _ => qbc_pure (some w) 0
  have hAns : ∀ Q w isDel ci? T (pq' : PQ) c',
      QBC (fwdAnswerC (qep := qep) (fig := fig) (fs := fs) (H := idHook) Q w isDel ci? T pq' c') 1 := by
    intro Q w isDel ci? T pq' c'; unfold fwdAnswerC
    refine qbc_bind_r (qbc_runBase (qb_fwd 1 (fun _ _ _ => Nat.zero_lt_one)
      (fun _ _ _ => Nat.zero_lt_one) Q c')) fun res => ?_
    rcases res with _ | (_ | _)
    · exact qbc_runBase (qb_onAnswer qep Q w isDel ci? T pq' none)
    · exact qbc_runBase (qb_onAnswer qep Q w isDel ci? T pq' (some RecvResult.rejected))
    · exact qbc_bind0 (qbc_modify _) fun _ => qbc_runBase (qb_onAnswer qep Q w isDel ci? T pq' _)
  have hFwd : ∀ Q w isDel ci? T pq' hc c',
      QBC (fwdC (P := P) (qep := qep) (fig := fig) (fs := fs) (H := idHook)
        Q w isDel ci? T pq' hc c') 1 := by
    intro Q w isDel ci? T pq' hc c'; unfold fwdC
    refine qbc_bind0 qbc_get fun sC => ?_
    rcases hc with _ | c
    · exact hAns Q w isDel ci? T pq' c'
    · refine qbc_ite ?_ (hAns Q w isDel ci? T pq' c')
      rcases predictReceiveWithSnapshots (fig := fig) (fs := fs) P sC Q w c c' with _ | r
      · exact qbc_bind0 (qbc_probe Q c') fun _ => hRej
      · unfold resyncC; rcases r with _ | ⟨t, i, pm⟩
        · exact hRej
        · refine qbc_bind_r (qbc_liftQ _ (fun _ => Nat.zero_lt_one)) fun res => ?_
          rcases res with _ | (_ | _)
          · exact qbc_pure _ 0
          · exact qbc_pure _ 0
          · exact qbc_bind0 (qbc_modify _) fun _ => qbc_runBase (qb_onAccept qep Q w true t i pm.2 ci? T pq')
  have hEvict : ∀ Q w isDel T pq' c',
      QBC (fwdEvictC (qep := qep) (fig := fig) (fs := fs) (H := idHook) Q w isDel T pq' c') 1 :=
    fun Q w isDel T pq' c' => qbc_bind0 qbc_get fun _ =>
      qbc_ite (qbc_bind0 (qbc_probe Q c') fun _ => hRej) (hAns Q w isDel none T pq' c')
  have hRecv : ∀ Q w isDel,
      QBC (simRecvC (P := P) (encT := encT) (decT := decT) (qep := qep) (fig := fig) (fs := fs)
        (H := idHook) Q w isDel) 1 := by
    intro Q w isDel; unfold simRecvC
    refine qbc_bind0 qbc_get fun _ => qbc_ite (qbc_pure none 1) (qbc_ite (qbc_pure none 1)
      (qbc_ite (qbc_pure none 1) (qbc_ite hRej ?_)))
    dsimp only []; split
    · exact hRej
    · refine qbc_ite hRej (qbc_ite hRej ?_)
      split
      · exact hRej
      · split
        · exact qbc_ite hRej (hFwd Q w isDel _ _ _ _ _)
        · refine qbc_ite hRej (qbc_ite hRej (qbc_ite (qbc_bind0 (qbc_modify _) fun _ => ?_) ?_))
          all_goals
            refine qbc_ite hRej ?_; split
            · exact hRej
            · exact qbc_ite (hEvict Q w isDel _ _ _) (hFwd Q w isDel none _ _ _ _)
  have hGuard : ∀ {α : Type} {x : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) (Option α)},
      QBC x 1 → QBC (guardC x) 1 := fun hx => qbc_bind0 qbc_get fun _ => qbc_ite (qbc_pure none 1) hx
  unfold CryptoGames.SM.MakesAtMostQueries libsignalToModularSchemeSim
  refine isQueryBoundP_congr (p := QInr Pt ℓ) (by rintro (_ | _) <;> rfl) ?_
  rw [← Nat.zero_add q]
  refine isQueryBoundP_bind (isQueryBoundP_liftProb (Pt := Pt) (ℓ := ℓ) hQu_QInr ($ᵗ BitVec 256))
    fun pqrKey _ => ?_
  rw [StateT.run'_eq]
  refine (isQueryBoundP_map_iff _ _ _).mpr (IsQueryBoundP.simulateQ_run_of_step hq ?_ ?_ _)
  · rintro (n | o) hp sC
    · cases hp
    · rcases o with ((((⟨Q, msg, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
      · exact hGuard (hSend Q msg none rc) sC
      · exact hGuard (hSend Q m₀ (some m₁) rc) sC
      · exact hGuard (hRecv Q w true) sC
      · exact hGuard (hRecv Q w false) sC
      · refine hGuard (qbc_bind0 qbc_get fun _ => qbc_ite (qbc_pure none 1)
          (qbc_bind_r (qbc_liftQ _ (fun _ => Nat.zero_lt_one)) fun res => ?_)) sC
        rcases res with _ | _
        · exact qbc_pure none 0
        · exact qbc_bind0 (qbc_set _) fun _ => qbc_pure _ 0
  · rintro (n | o) hnp sC
    · exact qbc_liftQ (.inl n) (fun h => absurd h (hQu_QInr n)) sC
    · exact absurd rfl hnp

/-- `SM.run` on `lFig8` is invariant in the epoch cap `QEP` whenever `q + 1 ≤ QEP₁`, `q + 1 ≤ QEP₂`,
and `oa` makes at most `q` Fig. 8 queries. -/
theorem sm_run_lFig8_qep_eq {Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    (C : Crypto) (codec : SignalMessageProtoCodec) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (q QEP₁ QEP₂ : ℕ) (hQ₁ : q + 1 ≤ QEP₁) (hQ₂ : q + 1 ≤ QEP₂)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)) (b : Bool)
    (oa : CryptoGames.SM.Adversary (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt))
    (hq : CryptoGames.SM.MakesAtMostQueries oa q) :
    let fig := lFig8 Dh encPt C codec ℓ encT idOf 25000 lam
    CryptoGames.SM.run fig 3 QEP₁ cfg b oa = CryptoGames.SM.run fig 3 QEP₂ cfg b oa := by
  intro fig; unfold CryptoGames.SM.run; refine bind_congr fun k => ?_
  change (simulateQ (fig8RunImpl fig QEP₁ cfg) oa).run (CryptoGames.SM.initState fig k b) =
    (simulateQ (fig8RunImpl fig QEP₂ cfg) oa).run (CryptoGames.SM.initState fig k b)
  suffices h : ∀ {α : Type} (mx : Fig8Comp Pt ℓ α) (m : ℕ),
      mx.IsQueryBoundP (fun x => x.isRight = true) m →
      ∀ gs : Fig8G Pt ℓ, Fig8CapInv q m gs →
      (simulateQ (fig8RunImpl fig QEP₁ cfg) mx).run gs =
      (simulateQ (fig8RunImpl fig QEP₂ cfg) mx).run gs by
    exact h oa q (isQueryBoundP_congr (by rintro (_ | _) <;> simp) hq) _ (fig8CapInv_init q k b)
  intro α mx
  induction mx using OracleComp.inductionOn with
  | pure a => intros; rfl
  | query_bind qry cont ih =>
    intro m hm gs hfg; have hm' := (isQueryBoundP_query_bind_iff _ qry cont m).mp hm
    rw [simulateQ_query_bind, simulateQ_query_bind]
    simp only [OracleQuery.input_query, OracleQuery.cont_query, id_eq, StateT.run_bind]
    rcases qry with n | t
    · change ((query (spec := unifSpec) n >>= fun u => pure (u, gs)) >>= fun p =>
          (simulateQ (fig8RunImpl fig QEP₁ cfg) (cont p.1)).run p.2) =
        ((query (spec := unifSpec) n >>= fun u => pure (u, gs)) >>= fun p =>
          (simulateQ (fig8RunImpl fig QEP₂ cfg) (cont p.1)).run p.2)
      rw [bind_assoc, bind_assoc]; refine bind_congr fun u => ?_
      rw [pure_bind, pure_bind]; exact ih u m (by simpa using hm'.2 u) gs hfg
    · rcases m with _ | m'
      · exfalso; simp at hm'
      have hstep : ∀ {β : Type} {f₁ f₂ : StateT (Fig8G Pt ℓ) ProbComp β}
          (k₁ k₂ : β × Fig8G Pt ℓ → ProbComp (α × Fig8G Pt ℓ)),
          f₁.run gs = f₂.run gs → (∀ x ∈ support (f₁.run gs), Fig8CapInv q m' x.2) →
          (∀ x, Fig8CapInv q m' x.2 → k₁ x = k₂ x) → (f₁.run gs >>= k₁) = (f₂.run gs >>= k₂) :=
        fun k₁ k₂ hEq hI hK => by
          rw [hEq]; exact bind_congr_of_forall_mem_support _ fun x hx => hK x (hI x (hEq ▸ hx))
      rcases t with ((((⟨Q, msg, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, c⟩) | ⟨Q, c⟩) | Q)
      · obtain ⟨hEq, hInv⟩ := transmitImpl_qep_eq_and_inv (C := C) (codec := codec) (Dh := Dh)
          (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) hQ₁ hQ₂ Q msg rc gs hfg
        exact hstep _ _ hEq (fun x hx => hInv x.1 x.2 hx) fun x hx => ih x.1 m' (by simpa using hm'.2 x.1) x.2 hx
      · obtain ⟨hEq, hInv⟩ := challImpl_qep_eq_and_inv (C := C) (codec := codec) (Dh := Dh)
          (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) hQ₁ hQ₂ cfg Q m₀ m₁ rc gs hfg
        exact hstep _ _ hEq (fun x hx => hInv x.1 x.2 hx) fun x hx => ih x.1 m' (by simpa using hm'.2 x.1) x.2 hx
      · have hInv := deliverImpl_inv (C := C) (codec := codec) (Dh := Dh)
          (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) cfg Q c gs hfg
        exact hstep _ _ rfl (fun x hx => (hInv x.1 x.2 hx).1) fun x hx => ih x.1 m' (by simpa using hm'.2 x.1) x.2 hx
      · obtain ⟨hEq, hInv⟩ := injectImpl_qep_eq_and_inv (C := C) (codec := codec) (Dh := Dh)
          (encPt := encPt) (encT := encT) (idOf := idOf) (lam := lam) hQ₁ hQ₂ cfg Q c gs hfg
        exact hstep _ _ hEq (fun x hx => (hInv x.1 x.2 hx).1) fun x hx => ih x.1 m' (by simpa using hm'.2 x.1) x.2 hx
      · have hInv := corrImpl_inv Q gs hfg
        exact hstep _ _ rfl (fun x hx => hInv x.1 x.2 hx) fun x hx => ih x.1 m' (by simpa using hm'.2 x.1) x.2 hx

/-- `Refine.libsignalToModularSchemeSim` has identical `SM.run fig 3 QEP cfg b` distribution at
any two epoch caps `qep₁, qep₂` whenever `q + 1 ≤ QEP`, `q + 1 ≤ qep₁`, `q + 1 ≤ qep₂`, and `A`
makes at most `q` queries. -/
theorem sm_run_libsignalToModularSchemeSim_qep_eq
    {PQ PQC Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt)
    (q QEP qep₁ qep₂ : ℕ) (hQ : q + 1 ≤ QEP) (hq₁ : q + 1 ≤ qep₁) (hq₂ : q + 1 ≤ qep₂)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)) (b : Bool)
    (A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8)))
    (hA : CryptoGames.SM.MakesAtMostQueries A q) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    CryptoGames.SM.run fig 3 QEP cfg b
      (libsignalToModularSchemeSim P ℓ Dh encPt encT decT idOf lam qep₁ A) =
    CryptoGames.SM.run fig 3 QEP cfg b
      (libsignalToModularSchemeSim P ℓ Dh encPt encT decT idOf lam qep₂ A) := by
  intro fig; let fs := lFS P.C P.codec ℓ encT idOf 25000
  let imp₁ := simImplC (P := P) (encT := encT) (decT := decT) (qep := qep₁) (fig := fig) (fs := fs)
    (H := idHook) Dh
  let imp₂ := simImplC (P := P) (encT := encT) (decT := decT) (qep := qep₂) (fig := fig) (fs := fs)
    (H := idHook) Dh
  have hinl : ∀ (qep : ℕ) (n : unifSpec.Domain) sC gs,
      runStepC fig QEP cfg (simImplC (P := P) (encT := encT) (decT := decT) (qep := qep)
        (fig := fig) (fs := fs) (H := idHook) Dh (.inl n)) sC gs =
        ((query (spec := unifSpec) n >>= fun v => pure (v, gs)) >>= fun p => pure ((p.1, sC), p.2)) := by
    intro qep n sC gs
    change (simulateQ (fig8RunImpl fig QEP cfg)
      ((liftC idHook (query (spec := FSpec' Pt ℓ) (.inl n))).run sC)).run gs = _
    unfold liftC idHook
    simp only [StateT.run_lift, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure]; rfl
  have hinr : ∀ m' t sC gs, SimCCapInv q (m' + 1) sC → Fig8CapInv q (m' + 1) gs →
      StepCEqAndInv fig q m' QEP cfg (imp₁ (.inr t)) (imp₂ (.inr t)) sC gs := by
    intro m' t sC gs hsC hfg
    have hG : ∀ {α : Type} {a₁ a₂ : StateT (SimSt PQ Pt ℓ) (Fig8Comp Pt ℓ) (Option α)},
        StepCEqAndInv fig q m' QEP cfg a₁ a₂ sC gs →
        StepCEqAndInv fig q m' QEP cfg (guardC a₁) (guardC a₂) sC gs := fun h =>
      step_get (step_ite (fun _ => step_pure none (hsC.mono (Nat.le_succ m')) (hfg.mono (Nat.le_succ m')))
        fun _ => h)
    rcases t with ((((⟨Q, msg, rc⟩ | ⟨Q, m₀, m₁, rc⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
    · exact hG (simSendC_stepCEqAndInv hQ hq₁ hq₂ Q msg none rc sC hsC gs hfg)
    · exact hG (simSendC_stepCEqAndInv hQ hq₁ hq₂ Q m₀ (some m₁) rc sC hsC gs hfg)
    · exact hG (simRecvC_stepCEqAndInv decT hQ hq₁ hq₂ Q w true sC hsC gs hfg)
    · exact hG (simRecvC_stepCEqAndInv decT hQ hq₁ hq₂ Q w false sC hsC gs hfg)
    · exact hG (simCorrC_stepCEqAndInv Q sC hsC gs hfg)
  unfold CryptoGames.SM.run libsignalToModularSchemeSim
    CryptoGames.Ratchet.LibsignalSimC.runLibsignalToModularSchemeSim
    CryptoGames.Ratchet.LibsignalSimC.simRunCWith
  refine bind_congr fun k => ?_
  change (simulateQ (fig8RunImpl fig QEP cfg) _).run (CryptoGames.SM.initState fig k b) =
    (simulateQ (fig8RunImpl fig QEP cfg) _).run (CryptoGames.SM.initState fig k b)
  have hinitL : (simulateQ (fig8RunImpl fig QEP cfg)
      (idHook.lift (liftM ($ᵗ BitVec 256) : Fig8Comp Pt ℓ (BitVec 256)))).run
      (CryptoGames.SM.initState fig k b) =
      (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun a =>
        pure (a, CryptoGames.SM.initState fig k b)) :=
    simulateQ_fig8RunImpl_liftProb fig QEP cfg ($ᵗ BitVec 256) _
  simp only [simulateQ_bind, StateT.run_bind, hinitL, bind_assoc, pure_bind]
  refine bind_congr fun pqrKey => ?_
  simp only [StateT.run'_eq, map_eq_bind_pure_comp, Function.comp_def, simulateQ_bind,
    simulateQ_pure, StateT.run_bind, StateT.run_pure]
  refine OracleComp.bind_congr' ?_ fun _ => rfl
  exact runStepC_simulateQ_eq_of_step fig q QEP cfg imp₁ imp₂
    (fun n sC gs => ⟨hinl qep₁ n sC gs, hinl qep₂ n sC gs⟩) hinr A q
    (isQueryBoundP_congr (by rintro (_ | _) <;> simp [isInrQ]) hA) _ _
    ⟨fun _ => by dsimp [initSimC, initSim]; omega, fun _ hr => by simp [initSimC, initSim] at hr⟩
    (fig8CapInv_init q k b)

end

end Computational.Proofs.Game.PromotedCostedReds.SimFig8QepCap
