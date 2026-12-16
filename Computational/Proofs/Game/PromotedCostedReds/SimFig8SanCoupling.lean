/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SanOracleCore -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanOracle -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanSem
public import Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame -- proof-setup: allow-public-import
import Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.GhostStep

/-!
# Sanitized `simFig8` Snapshot Invariant and Game Coupling

Proves preservation of the combined snapshot and ghost-chain invariant `SanSnapExtra` under
`simFig8OracleSan`, and couples `simFig8ClampSan` with `simFig8ClampTG` and
`libsignalToModularSchemeSim` in `SM.run`.
-/

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling

open OracleSpec OracleComp
open ReductionDsl (isGameQuery)
open CryptoGames (Party)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD (RatchetReceiverState)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lFS lFig8 ratchetKeyAdmissible)
open CryptoGames.Ratchet.LibsignalSim (Fig8St Fig8C SimFig8C Fig8Comp GhostChain SimState
  initSim toGhost toWire pushChain inReceiveOnlyEpoch SemHook
  mkPub simParseRecvC fig8Clamp fsClampSim simKDecryptFig8
  onAcceptPure onAnswerPure scPostSendPure evalCKClamp
  semDrawSendCoins semSendHook semFwdAnswerHook semResyncHook semFwdEvictHook semFwdHook semRecvHook
  semCorrHookDedup semHandleHookDedup makesAtMostQueries_iff_isGameQuery)
open CryptoGames.Ratchet.LibsignalSimC (Kept LibsignalToModularSchemeSimState initSimC
  sentEval predictReceive chainSeedAt snapshotMessageKeySeed)
open CryptoGames.SM (GameState RecvResult partyEnc noBobSendInEpoch0
  noAliceCorrWhileAliceBelowEpoch10)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey GhostState
  Params SignalMessage SignalMessageProtoCodec signalWireCodec)
open CryptoGames.LibsignalSM.Proofs.Refinement (tryFrom_of_parse)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes paramsV1)
open Computational.Proofs.Game.PromotedCostedReds.SanOracleCore
  (fig8StTruncSkB chainSeedAtB snapshotMessageKeySeedB
   evalCKS semFwdAnswerHookS semResyncHookS semFwdEvictHookS semFwdHookS semRecvHookS
   semCorrHookTGB semHandleHookDedupS)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanOracle
  (simFig8OracleSan simFig8ClampSan SanExtra)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanSem
  (semRecvHookS_branch_elim sanExtra_init sanExtra_step)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8SanGame
  (Fig8CkaInv SkippedLenLe Fig8PartyInv KeptInv
   keptInv_unknown keptInv_ofSt keptInv_send keptInv_recv kept_recv_figS_eq
   predictReceive_fig8Clamp_figS_eq lFS_receive_idx_eq lFig8_receive_vS_and_idx
   GameSanInv gameSanInv_init gameSanInv_transmitImpl gameSanInv_challImpl
   gameSanInv_deliverImpl gameSanInv_injectImpl gameSanInv_corrImpl)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8LoopAndCost
  (fig8IdSemHook semCorrHookTGDedup simFig8OracleTGDedup simFig8ClampTG
   run'_simulateQ_simFig8OracleTGDedup_eq sm_run_simFig8ClampTG_eq)

private abbrev SimSt (PQ Pt : Type) (ℓ : ℕ) := LibsignalToModularSchemeSimState PQ Pt ℓ
private abbrev Fig8Scheme (Pt : Type) (ℓ : ℕ) :=
  CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
    (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)
private abbrev Fig8Cfg (ℓ : ℕ) := CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)
private abbrev idSem {PQC Pt : Type} [SampleableType PQC] {ℓ : ℕ} :=
  fig8IdSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ) none

private theorem on_ite {α : Type _} {p : Prop} [Decidable p] {a b : α} (P : α → Prop)
    (ha : P a) (hb : P b) : P (if p then a else b) := by
  split_ifs <;> assumption

/-! ## Snapshot well-formedness and `SanSnapExtra` -/

public section SnapDefs

/-- Well-formedness of a corruption `GhostState` snapshot: at most 5 receiver chains, at most 2000
stored message keys per chain, and 32-byte message-key seeds. -/
@[expose] def SnapWF {PQ : Type} (gh : GhostState PQ) : Prop :=
  gh.session.receiverChains.length ≤ 5 ∧
    ∀ rc ∈ gh.session.receiverChains,
      rc.messageKeys.length ≤ 2000 ∧ ∀ mk ∈ rc.messageKeys, mk.seed.length = 32

/-- Combined simulator-only invariant for atomic `simFig8` steps: tight SPQR states (`SanExtra`),
bounded ghost chains (`≤ 5` chains, `≤ 2000` skipped indices), `SnapWF` on all snapshots, and
canonical wire encoding on `honest`. -/
@[expose] def SanSnapExtra {ℓ : ℕ} {Pt : Type} (C : Crypto) (K : MlKem)
    (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ) : Prop :=
  SanExtra C K sC ∧
    (∀ R, (sC.base.chains R).length ≤ 5 ∧ ∀ g ∈ sC.base.chains R, g.skipped.length ≤ 2000) ∧
    (∀ e ∈ sC.snaps, SnapWF e.2.2) ∧
    (∀ wc ∈ sC.base.honest, wc.1 = toWire wc.2)

@[expose] def ChainSnapWF {PQ Pt : Type} {ℓ : ℕ}
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) : Prop :=
  (∀ R, (sC.base.chains R).length ≤ 5 ∧ ∀ g ∈ sC.base.chains R, g.skipped.length ≤ 2000) ∧
    (∀ e ∈ sC.snaps, SnapWF e.2.2) ∧
    (∀ wc ∈ sC.base.honest, wc.1 = toWire wc.2)

theorem modify_mem_inv {α : Type} {P : α → Prop} {cs : List α} {ci : ℕ} {f : α → α}
    (hcs : ∀ x ∈ cs, P x) (hf : ∀ x, P x → P (f x)) :
    ∀ y ∈ cs.modify ci f, P y := by
  induction cs generalizing ci with
  | nil => intro _ hy; simp at hy
  | cons a xs ih =>
    cases ci with
    | zero =>
      intro y hy; rcases List.mem_cons.mp hy with rfl | hy
      · exact hf _ (hcs _ (List.mem_cons_self ..))
      · exact hcs y (List.mem_cons_of_mem _ hy)
    | succ ci' =>
      intro y hy; rcases List.mem_cons.mp hy with rfl | hy
      · exact hcs _ (List.mem_cons_self ..)
      · exact ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) y hy

end SnapDefs

section SnapPrivate

private abbrev ChainsWF (f : Party → List GhostChain) : Prop :=
  ∀ R, (f R).length ≤ 5 ∧ ∀ g ∈ f R, g.skipped.length ≤ 2000

private abbrev SuppCS {PQ Pt α Ex : Type} {ℓ : ℕ} {ι : Type} {T' : OracleSpec ι}
    (c : OracleComp T' (α × SimSt PQ Pt ℓ × Ex)) : Prop :=
  ∀ x ∈ support c, ChainSnapWF x.2.1

private theorem suppCS_pure {PQ Pt α Ex : Type} {ℓ : ℕ} {ι : Type} {T' : OracleSpec ι}
    {a : α} {sC : SimSt PQ Pt ℓ} {ex : Ex} (hs : ChainSnapWF sC) :
    SuppCS (T' := T') (pure (a, sC, ex)) := by
  rintro ⟨_, _, _⟩ hx
  simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
  rcases hx with ⟨_, rfl, _⟩; exact hs

private theorem ghostChain_accept_skipped_le (g : GhostChain) (i : ℕ)
    (hg : g.skipped.length ≤ 2000) : (g.accept i).skipped.length ≤ 2000 := by
  unfold GhostChain.accept; split_ifs
  · exact List.length_take_le 2000 _
  · exact Nat.le_trans List.erase_sublist.length_le hg

private theorem chains_wf_update {f : Party → List GhostChain} {Q : Party} {cs : List GhostChain}
    (hf : ChainsWF f) (hcs : cs.length ≤ 5 ∧ ∀ g ∈ cs, g.skipped.length ≤ 2000) :
    ChainsWF (Function.update f Q cs) := fun R => by
  by_cases hR : R = Q
  · subst hR; simpa using hcs
  · simpa [Function.update_of_ne hR] using hf R

private theorem onAcceptPure_wf {PQ Pt : Type} {ℓ : ℕ} (qep : ℕ) (Q : Party)
    (w : Bytes) (isDel : Bool) (t i : ℕ) (m : Plain ℓ) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (s : SimState PQ Pt ℓ) (hs : ChainsWF s.chains) :
    ChainsWF (onAcceptPure qep Q w isDel t i m ci? Tpk pq' s).2.chains ∧
      (onAcceptPure qep Q w isDel t i m ci? Tpk pq' s).2.honest = s.honest := by
  let cs' : List GhostChain := match ci? with
    | some ci => (s.chains Q).modify ci (·.accept i)
    | none => pushChain (s.chains Q) (GhostChain.accept ⟨some Tpk, t, 0, []⟩ i)
  have hcs : cs'.length ≤ 5 ∧ ∀ g ∈ cs', g.skipped.length ≤ 2000 := by
    dsimp only [cs']; rcases ci? with _ | ci
    · refine ⟨by simp [pushChain]; omega, fun x hx => ?_⟩
      rcases List.mem_append.mp (List.mem_of_mem_drop hx) with hmem | hmem
      · exact (hs Q).2 x hmem
      · rw [List.mem_singleton.mp hmem]
        exact ghostChain_accept_skipped_le ⟨some Tpk, t, 0, []⟩ i (Nat.zero_le _)
    · exact ⟨by rw [List.length_modify]; exact (hs Q).1,
        modify_mem_inv (hs Q).2 (fun g hg => ghostChain_accept_skipped_le g i hg)⟩
  have hu := chains_wf_update (Q := Q) hs hcs
  unfold onAcceptPure; cases isDel
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> exact ⟨by first | exact hs | exact hu, rfl⟩
  · simp only [↓reduceIte]
    rcases s.mir.inTransit Q.other w with _ | _ <;> exact ⟨by first | exact hs | exact hu, rfl⟩

private theorem toGhost_snapWF {PQ PQC Pt : Type} {ℓ : ℕ}
    (P : Params PQ PQC) (s : SimState PQ Pt ℓ) (Q : Party) (st : Fig8St Pt)
    (hQ : (s.chains Q).length ≤ 5 ∧ ∀ g ∈ s.chains Q, g.skipped.length ≤ 2000) :
    SnapWF (toGhost P s Q st) := by
  refine ⟨by rw [toGhost, List.length_map]; exact hQ.1, fun rc hrc => ?_⟩
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hrc
  rcases st.vR g.epoch with _ | v
  · exact ⟨Nat.zero_le _, fun _ hm => nomatch hm⟩
  · refine ⟨Nat.le_trans (List.length_filterMap_le _ _) (hQ.2 g hg), fun mk hmk => ?_⟩
    obtain ⟨j, -, hj⟩ := List.mem_filterMap.mp hmk
    rcases hlk : v.skippedKeys.lookup j with _ | k <;> simp [hlk] at hj
    subst hj; simp [keyToBytes32]

end SnapPrivate

public section SnapExtraProofs

theorem semHandleHookDedupS_chainSnapWF {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ℓ : ℕ} {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (T K B_skip : ℕ) (sh : SemHook PQC Pt ℓ T' Ex) (qep B : ℕ)
    (t : (CryptoGames.SM.spec (GhostState PQ) (Plain ℓ) PQC Bytes).Domain)
    (sC₀ : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex₀ : Ex)
    (hs : ChainSnapWF sC₀) :
    ∀ x ∈ support (semHandleHookDedupS P Dh encPt encT decT lam T K B_skip sh qep B t sC₀ ex₀),
      ChainSnapWF x.2.1 := by
  have hSend : ∀ Q m₀ chal r,
      SuppCS (semSendHook P Dh encPt encT lam sh qep sC₀ ex₀ Q m₀ chal r) := fun Q m₀ chal r => by
    unfold semSendHook; refine on_ite SuppCS (suppCS_pure hs) ?_
    rcases sC₀.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁
    · exact suppCS_pure hs
    · refine on_ite SuppCS (suppCS_pure hs) ?_
      rintro ⟨_, _, _⟩ hx; simp only [mem_support_bind_iff] at hx
      obtain ⟨⟨rq, _⟩, -, ⟨_, _⟩, -, hx⟩ := hx
      rcases hmk : mkPub P sC₀.base Q rq
        (if s₁.epoch Q ≠ sC₀.base.mir.epoch Q then
          BitVec.ofNat 32 (sC₀.base.mir.idx Q - 1) else sC₀.base.pn Q) with _ | ⟨pq', pub⟩ <;>
        simp only [hmk] at hx
      · exact suppCS_pure hs _ hx
      · simp only [mem_support_bind_iff] at hx; obtain ⟨⟨res, _⟩, -, hx⟩ := hx
        rcases res with _ | c
        · exact suppCS_pure hs _ hx
        · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
          rcases hx with ⟨_, rfl, _⟩
          refine ⟨hs.1, hs.2.1, fun wc hwc => ?_⟩
          rcases List.mem_cons.mp hwc with rfl | hwc
          · rfl
          · exact hs.2.2 wc hwc
  have hRecv : ∀ Q w isDel,
      SuppCS (semRecvHookS P Dh encPt encT decT lam T K sh qep B sC₀ ex₀ Q w isDel) :=
    fun Q w isDel => semRecvHookS_branch_elim P Dh encPt encT decT lam T K sh qep B sC₀ ex₀ Q w isDel
      SuppCS ChainSnapWF hs
      ⟨fun R => by split_ifs <;> exact hs.1 R, hs.2.1, by dsimp only; split_ifs <;> exact hs.2.2⟩
      (fun _ _ hs' => suppCS_pure hs')
      (fun _ _ hs' ⟨_, _, _⟩ hx => by
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
        obtain ⟨_, -, _, rfl, _⟩ := hx; exact hs')
      (fun sC' ci? pq' _ pk _ _ _ hs' _ _ _ ⟨_, _, _⟩ hx => by
        unfold semFwdAnswerHookS at hx
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
        obtain ⟨⟨res, _⟩, -, _, rfl, _⟩ := hx
        rcases res with _ | (_ | ⟨t, i, pm⟩)
        · exact hs'
        · exact hs'
        · have hwf := onAcceptPure_wf qep Q w isDel t i ((pm.map (·.2)).getD default) ci? pk pq'
            sC'.base hs'.1
          exact ⟨hwf.1, hs'.2.1, by dsimp only [onAnswerPure]; rw [hwf.2]; exact hs'.2.2⟩)
      (fun sC' ci? pq' _ pk _ _ _ t i' _ m' hs' _ _ _ ⟨_, _, _⟩ hx => by
        unfold semResyncHookS at hx
        simp only [mem_support_bind_iff] at hx; obtain ⟨⟨res, _⟩, -, hx⟩ := hx
        rcases res with _ | (_ | _) <;>
          (simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
           rcases hx with ⟨_, rfl, _⟩)
        · exact hs'
        · exact hs'
        · have hwf := onAcceptPure_wf qep Q w true t i' m' ci? pk pq' sC'.base hs'.1
          exact ⟨hwf.1, hs'.2.1, by dsimp only; rw [hwf.2]; exact hs'.2.2⟩)
  rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
  · exact hSend Q m₀ none r
  · exact hSend Q m₀ (some m₁) r
  · rintro ⟨_, sC₁, ex₁⟩ hx; unfold semHandleHookDedupS at hx
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
    obtain ⟨⟨rr, sC', ex'⟩, hrec, _, -, _, rfl, rfl⟩ := hx
    exact hRecv Q w true (rr, sC₁, ex') hrec
  · exact hRecv Q w false
  · unfold semHandleHookDedupS semCorrHookTGB
    refine on_ite SuppCS (suppCS_pure hs) ?_
    rintro ⟨_, _, _⟩ hx; simp only [mem_support_bind_iff] at hx
    obtain ⟨⟨res, _⟩, -, hx⟩ := hx
    rcases res with _ | fig8st
    · exact suppCS_pure hs _ hx
    · simp only [support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
      rcases hx with ⟨_, rfl, _⟩
      set chains' : Party → List GhostChain :=
        if Q == Party.B && sC₀.base.mir.epoch Party.B == 0 then
          match fig8st.γ with
          | .exp x => Function.update sC₀.base.chains Party.A
              ((sC₀.base.chains Party.A).map fun g =>
                if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
          | _ => sC₀.base.chains
        else sC₀.base.chains
      have hch' : ChainsWF chains' := by
        dsimp only [chains']; split_ifs
        · rcases fig8st.γ with _ | x
          · exact hs.1
          · refine chains_wf_update hs.1 ⟨by simpa using (hs.1 .A).1, fun g' hg' => ?_⟩
            rcases List.mem_map.mp hg' with ⟨g, hg, rfl⟩
            split_ifs <;> exact (hs.1 .A).2 g hg
        · exact hs.1
      refine ⟨hch', fun e he => ?_, hs.2.2⟩
      rcases List.mem_cons.mp he with rfl | he'
      · exact toGhost_snapWF P { sC₀.base with chains := chains' } Q
          (fig8StTruncSkB B_skip fig8st) (hch' Q)
      · exact hs.2.1 e he'

theorem sanSnapExtra_init {ℓ : ℕ} {Pt : Type} (C : Crypto) (K : MlKem)
    (idA idB : IdentityKey) (k : BitVec 256) :
    SanSnapExtra (ℓ := ℓ) (Pt := Pt) C K
      (initSimC ((paramsV1 C K idA idB).spqr.init .a2b k)
        ((paramsV1 C K idA idB).spqr.init .b2a k)) :=
  ⟨sanExtra_init C K idA idB k,
   fun R => by cases R <;> simp [initSimC, initSim],
   fun _ he => by simp [initSimC] at he,
   fun _ hwc => by simp [initSimC, initSim] at hwc⟩

/-- `SanSnapExtra` is preserved by every `simFig8OracleSan (paramsV1 C K idA idB)` game step. -/
theorem sanSnapExtra_step {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (qep B T Kc Bsk : ℕ) :
    ∀ t (sC : LibsignalToModularSchemeSimState Bytes Pt ℓ), SanSnapExtra C K sC →
      ∀ x ∈ support ((simFig8OracleSan (paramsV1 C K idA idB) Dh encPt encT decT lam
          qep B T Kc Bsk (.inr t)).run sC), SanSnapExtra C K x.2 := by
  intro t sC ⟨hEx, hCS⟩ x hx
  refine ⟨sanExtra_step C K idA idB Dh encPt encT decT lam qep B T Kc Bsk t sC hEx x hx, ?_⟩
  dsimp only [simFig8OracleSan, StateT.run, StateT.mk] at hx
  rw [support_map, Set.mem_image] at hx; obtain ⟨y, hy, rfl⟩ := hx
  exact semHandleHookDedupS_chainSnapWF (paramsV1 C K idA idB) Dh encPt encT decT lam
    T Kc Bsk (fig8IdSemHook (PQC := BitVec 512) none) qep B t sC () hCS y hy

end SnapExtraProofs

/-! ## Real-game coupling infrastructure -/

public section GameCouplingInfra

abbrev Fig8G (Pt : Type) (ℓ : ℕ) :=
  GameState (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (Fig8C Pt)

/-- Query implementation of `CryptoGames.SM.run fig 3 (qep + 1) cfg`. -/
@[expose] def fig8GameImpl {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)) :
    QueryImpl (unifSpec + CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt)) (StateT (Fig8G Pt ℓ) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (Fig8G Pt ℓ) ProbComp) +
    CryptoGames.SM.oracleImpl fig 3 (qep + 1) cfg

theorem simulateQ_fig8GameImpl_liftProb {Pt α : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (p : ProbComp α) (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8GameImpl fig qep cfg) (liftM p : Fig8Comp Pt ℓ α)).run gs =
      (p >>= fun a => pure (a, gs)) := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t mx ih =>
    change (simulateQ (fig8GameImpl fig qep cfg)
      (query (spec := unifSpec + CryptoGames.SM.spec (Fig8St Pt)
        (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl t) >>=
          fun u => liftM (mx u))).run gs =
      ((query t >>= mx) >>= fun a => pure (a, gs))
    rw [simulateQ_bind, StateT.run_bind, bind_assoc]
    have hinl : (simulateQ (fig8GameImpl fig qep cfg)
        (query (spec := unifSpec + CryptoGames.SM.spec (Fig8St Pt)
          (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl t))).run gs =
        (query t >>= fun u => pure (u, gs)) := by
      simp only [query, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]; rfl
    rw [hinl]; simp only [bind_assoc, pure_bind]; exact bind_congr fun u => ih u

theorem simulateQ_fig8GameImpl_inl {PQ Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
    (fig : CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
    (qep : ℕ) (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (n : ℕ) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8GameImpl fig qep cfg)
      ((StateT.lift (query (spec := unifSpec + CryptoGames.SM.spec (Fig8St Pt)
          (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n)) :
        StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Fig8Comp Pt ℓ) _).run sC)).run gs =
      (query (spec := unifSpec) n >>= fun u => pure ((u, sC), gs)) := by
  have h : (StateT.lift (query (spec := unifSpec + CryptoGames.SM.spec (Fig8St Pt)
        (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n)) :
      StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Fig8Comp Pt ℓ) _).run sC =
      (liftM ((query (spec := unifSpec) n : ProbComp _) >>= fun u => pure (u, sC)) :
        Fig8Comp Pt ℓ _) := by
    change (query (spec := unifSpec + CryptoGames.SM.spec (Fig8St Pt)
      (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inl n) >>=
        fun u => pure (u, sC)) = _
    rw [liftM_bind]; exact bind_congr fun _ => rfl
  rw [h, simulateQ_fig8GameImpl_liftProb, bind_assoc]; exact bind_congr fun _ => by simp

section QueryLemmas

variable {Pt : Type} [DecidableEq Pt] {ℓ : ℕ}
  (fig : CryptoGames.SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt)
    (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt))
  (qep : ℕ) (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))

private theorem simulateQ_fig8GameImpl_inr
    (t : (CryptoGames.SM.spec (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
      (BitVec 256) (Fig8C Pt)).Domain) (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8GameImpl fig qep cfg)
      (query (spec := unifSpec + CryptoGames.SM.spec (Fig8St Pt)
        (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256) (Fig8C Pt)) (.inr t))).run gs =
      (CryptoGames.SM.oracleImpl fig 3 (qep + 1) cfg t).run gs := by
  simp only [query, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]; rfl

theorem simulateQ_fig8GameImpl_transmitQuery
    (Q : Party) (msg : LibsignalMsgPublicPart × Plain ℓ) (rc : Option (BitVec 256))
    (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8GameImpl fig qep cfg)
      (CryptoGames.SM.transmitQuery (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
        (Coins := BitVec 256) (C := Fig8C Pt) Q msg rc)).run gs =
      (CryptoGames.SM.transmitImpl fig 3 (qep + 1) (Q, msg, rc)).run gs :=
  simulateQ_fig8GameImpl_inr fig qep cfg _ gs

theorem simulateQ_fig8GameImpl_challQuery
    (Q : Party) (m₀ m₁ : LibsignalMsgPublicPart × Plain ℓ) (rc : Option (BitVec 256))
    (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8GameImpl fig qep cfg)
      (CryptoGames.SM.challQuery (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
        (Coins := BitVec 256) (C := Fig8C Pt) Q m₀ m₁ rc)).run gs =
      (CryptoGames.SM.challImpl fig 3 (qep + 1) cfg (Q, m₀, m₁, rc)).run gs :=
  simulateQ_fig8GameImpl_inr fig qep cfg _ gs

theorem simulateQ_fig8GameImpl_deliverQuery (Q : Party) (c : Fig8C Pt) (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8GameImpl fig qep cfg)
      (CryptoGames.SM.deliverQuery (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
        (Coins := BitVec 256) (C := Fig8C Pt) Q c)).run gs =
      (CryptoGames.SM.deliverImpl fig cfg (Q, c)).run gs :=
  simulateQ_fig8GameImpl_inr fig qep cfg _ gs

theorem simulateQ_fig8GameImpl_injectQuery (Q : Party) (c : Fig8C Pt) (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8GameImpl fig qep cfg)
      (CryptoGames.SM.injectQuery (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
        (Coins := BitVec 256) (C := Fig8C Pt) Q c)).run gs =
      (CryptoGames.SM.injectImpl fig 3 (qep + 1) cfg (Q, c)).run gs :=
  simulateQ_fig8GameImpl_inr fig qep cfg _ gs

theorem simulateQ_fig8GameImpl_corrQuery (Q : Party) (gs : Fig8G Pt ℓ) :
    (simulateQ (fig8GameImpl fig qep cfg)
      (CryptoGames.SM.corrQuery (St := Fig8St Pt) (Msg := LibsignalMsgPublicPart × Plain ℓ)
        (Coins := BitVec 256) (C := Fig8C Pt) Q)).run gs =
      (CryptoGames.SM.corrImpl Q).run gs :=
  simulateQ_fig8GameImpl_inr fig qep cfg _ gs

end QueryLemmas

theorem simulateQ_runner_eq_of_inv {ι₁ ι₂ : Type} {G : OracleSpec ι₁} {T : OracleSpec ι₂}
    {St GSt : Type}
    (impl : QueryImpl T (StateT GSt ProbComp))
    (O₁ O₂ : QueryImpl (unifSpec + G) (StateT St (OracleComp T)))
    (hinl₁ : ∀ n st gs,
      (simulateQ impl ((O₁ (.inl n)).run st)).run gs =
        (query (spec := unifSpec) n >>= fun u => pure ((u, st), gs)))
    (hinl₂ : ∀ n st gs,
      (simulateQ impl ((O₂ (.inl n)).run st)).run gs =
        (query (spec := unifSpec) n >>= fun u => pure ((u, st), gs)))
    (Inv : ℕ → St → GSt → Prop)
    (hstepEq : ∀ m t st gs, Inv (m + 1) st gs →
      (simulateQ impl ((O₁ (.inr t)).run st)).run gs =
        (simulateQ impl ((O₂ (.inr t)).run st)).run gs)
    (hstepInv : ∀ m t st gs, Inv (m + 1) st gs →
      ∀ x ∈ support ((simulateQ impl ((O₂ (.inr t)).run st)).run gs), Inv m x.1.2 x.2)
    {α : Type} (oa : OracleComp (unifSpec + G) α) (m : ℕ)
    (hq : oa.IsQueryBoundP (isGameQuery (G := G)) m)
    (st : St) (gs : GSt) (hInv : Inv m st gs) :
    (simulateQ impl ((simulateQ O₁ oa).run st)).run gs =
      (simulateQ impl ((simulateQ O₂ oa).run st)).run gs := by
  induction oa using OracleComp.inductionOn generalizing m st gs with
  | pure a => rfl
  | query_bind q mx ih =>
    have hq' := (isQueryBoundP_query_bind_iff _ q mx m).mp hq
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rcases q with n | t
    · rw [hinl₁ n st gs, hinl₂ n st gs]; simp only [bind_assoc, pure_bind]
      exact bind_congr fun u => ih u m (by simpa [isGameQuery] using hq'.2 u) st gs hInv
    · have hm_pos : 0 < m := by simpa [isGameQuery] using hq'.1
      rcases m with _ | m'
      · omega
      rw [hstepEq m' t st gs hInv]
      exact bind_congr_of_forall_mem_support _ fun x hx =>
        ih x.1.1 m' (by simpa [isGameQuery] using hq'.2 x.1.1) x.1.2 x.2 (hstepInv m' t st gs hInv x hx)

/-- Structural eliminator over all branches of `semRecvHook`. -/
theorem semRecvHook_elim {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (sh : SemHook PQC Pt ℓ T' Ex) (qep B : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex) (Q : Party)
    (w : Bytes) (isDel : Bool)
    (R : OracleComp T'
      (Option (RecvResult (Plain ℓ)) × LibsignalToModularSchemeSimState PQ Pt ℓ × Ex) → Prop)
    (hpure : ∀ out, R (pure (out, sC, ex)))
    (hpureAmb : ∀ out, R (pure (out,
      { sC with base :=
          if inReceiveOnlyEpoch sC.base.mir Q ||
            (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))
          then { sC.base with amb := sC.base.amb + 1 } else sC.base }, ex)))
    (hEvict : ∀ pq' i pk T₀ lct,
      simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w =
        some (pq', (i, (pk, (some T₀, lct)))) →
      i - 1 ≤ 25000 →
      R (semFwdEvictHook P Dh encPt encT lam sh qep
        { sC with base :=
            if inReceiveOnlyEpoch sC.base.mir Q ||
              (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))
            then { sC.base with amb := sC.base.amb + 1 } else sC.base }
        ex Q w isDel pk pq' ((sC.base.mir.epoch Q + 1, some T₀), lct)))
    (hFwdNew : ∀ pq' i pk T₀ lct,
      simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w =
        some (pq', (i, (pk, (some T₀, lct)))) →
      i - 1 ≤ 25000 →
      let honestC := (sC.base.honest.find? fun wc =>
        wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
      let c' := match honestC with
        | some c => if c.2.2.2 = lct.2.2 then c else ((sC.base.mir.epoch Q + 1, some T₀), lct)
        | none => ((sC.base.mir.epoch Q + 1, some T₀), lct)
      R (semFwdHook P Dh encPt encT lam sh qep B
        { sC with base :=
            if inReceiveOnlyEpoch sC.base.mir Q ||
              (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))
            then { sC.base with amb := sC.base.amb + 1 } else sC.base }
        ex Q w isDel none pk pq' honestC c'))
    (hFwdSame : ∀ pq' i pk T? lct ci,
      simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w =
        some (pq', (i, (pk, (T?, lct)))) →
      (sC.base.chains Q).findIdx? (fun g => g.key == some pk) = some ci →
      ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects i = false →
      let g := (sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩
      let honestC := (sC.base.honest.find? fun wc =>
        wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
      let c' := match honestC with
        | some c => if c.2.2.2 = lct.2.2 then c else ((g.epoch, T?), lct)
        | none => ((g.epoch, T?), lct)
      R (semFwdHook P Dh encPt encT lam sh qep B sC ex Q w isDel (some ci) pk pq' honestC c')) :
    R (semRecvHook P Dh encPt encT decT lam sh qep B sC ex Q w isDel) := by
  unfold semRecvHook; refine on_ite R (hpure _) ?_
  rcases hp : simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w with
    _ | ⟨pq', i, pk, T?, lct⟩
  · exact hpure _
  · dsimp only
    rcases hidx : (sC.base.chains Q).findIdx? (fun g => g.key == some pk) with _ | ci <;>
      simp only [hidx]
    · refine on_ite R (hpure _) (on_ite R (hpure _) ?_)
      by_cases hc2 : (inReceiveOnlyEpoch sC.base.mir Q ||
          decide (25000 < i - 1) || decide (2 ^ 32 ≤ i)) = true
      · simp only [hc2, ↓reduceIte]; exact hpureAmb _
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
        have hnot : i - 1 ≤ 25000 := Nat.le_of_not_lt fun hlt => hc2 (by simp [hlt])
        rcases T? with _ | T₀
        · exact hpureAmb _
        · dsimp only
          exact on_ite R (hEvict pq' i pk T₀ lct hp hnot) (hFwdNew pq' i pk T₀ lct hp hnot)
    · by_cases hrej : ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects i = true
      · simp only [hrej, ↓reduceIte]; exact hpure _
      · simp only [hrej, Bool.false_eq_true, ↓reduceIte]
        exact hFwdSame pq' i pk T? lct ci hp hidx (Bool.eq_false_iff.mpr hrej)

end GameCouplingInfra

/-! ## Pointwise hook equalities -/

private theorem snapshotMessageKeySeedB_eq_of_tryFrom {PQ PQC : Type} (K : ℕ) (P : Params PQ PQC)
    (snaps : List (Party × ℕ × GhostState PQ)) (Q : Party) (t : ℕ) (w : Bytes)
    {msg : SignalMessage} (htry : SignalMessage.tryFrom P.codec w = .ok msg)
    (hK : msg.counter.toNat ≤ K) :
    snapshotMessageKeySeedB K P snaps Q t w = snapshotMessageKeySeed P snaps Q t w := by
  have hcs : ∀ ck, chainSeedAtB K P.C.F ck msg.counter = chainSeedAt P.C.F ck msg.counter :=
    fun ck => by have hnot : ¬ K < msg.counter.toNat - ck.index.toNat := by omega
                 simp [chainSeedAtB, hnot]
  have hite : ∀ {α : Type} {p : Prop} (i₁ i₂ : Decidable p) {a₁ a₂ b₁ b₂ : α},
      a₁ = a₂ → b₁ = b₂ → @ite α p i₁ a₁ b₁ = @ite α p i₂ a₂ b₂ := by
    intro _ _ i₁ i₂ _ _ _ _ ha hb; cases Subsingleton.elim i₁ i₂; rw [ha, hb]
  have h1 : ∀ {α : Type} {a₁ a₂ b₁ b₂ : Option α}, a₁ = a₂ → b₁ = b₂ → (a₁ <|> b₁) = (a₂ <|> b₂) :=
    fun ha hb => by rw [ha, hb]
  unfold snapshotMessageKeySeedB snapshotMessageKeySeed; rw [htry]; dsimp only; simp only [hcs]
  refine h1 ?_ (h1 ?_ (h1 ?_ ?_))
  · exact congrArg (snaps.findSome? ·) (funext fun _ => hite _ _ rfl rfl)
  · exact congrArg (snaps.findSome? ·) (funext fun e =>
      hite _ _ (congrArg (e.2.2.session.senderChain.bind ·) (funext fun _ => hite _ _ rfl rfl)) rfl)
  · exact congrArg (snaps.findSome? ·) (funext fun _ => hite _ _ rfl rfl)
  · exact congrArg₂ Option.bind
      (congrArg (snaps.findSome? ·) (funext fun e_cur =>
        hite _ _ (congrArg (e_cur.2.2.session.senderChain.bind ·) (funext fun _ => hite _ _ rfl rfl)) rfl))
      (funext fun _ => congrArg (snaps.findSome? ·) (funext fun _ => hite _ _ rfl rfl))

private theorem rejects_false_le {g : GhostChain} {i : ℕ} (h : g.rejects i = false) :
    i ≤ g.last + 25001 ∧ i - 1 ≤ g.last + 25000 := by
  unfold GhostChain.rejects at h
  by_cases hle : i ≤ g.last
  · omega
  · simp only [hle, ↓reduceIte, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h; omega

public section PointwiseHooks

theorem simParseRecvC_tryFrom_and_idx {PQ PQC Pt : Type} (P : Params PQ PQC)
    (decT : PublicKey → Option Pt) (Q : Party) (pq pq' : PQ) (w : Bytes)
    (i : ℕ) (pk : PublicKey) (T? : Option Pt)
    (lct : ℕ × LibsignalCiphertextWithSalt32)
    (hp : simParseRecvC P decT (2 ^ 32) (partyEnc Q) pq w = some (pq', (i, (pk, (T?, lct))))) :
    ∃ msg : SignalMessage,
      SignalMessage.tryFrom P.codec w = .ok msg ∧
        i = msg.counter.toNat + 1 ∧ lct.1 = i ∧ i ≤ 2 ^ 32 := by
  unfold simParseRecvC at hp
  by_cases hlen : w.length < 9
  · simp [hlen] at hp
  · simp only [hlen, ↓reduceIte] at hp
    rcases hparse : (signalWireCodec P.codec).parse (w.take (w.length - 8)) with _ | ⟨h, body⟩
    · simp [hparse] at hp
    · simp only [hparse] at hp; split_ifs at hp
      rcases hspqr : P.spqr.recv pq h.pqRatchet with _ | ⟨pq₁, salt⟩
      · simp [hspqr] at hp
      · simp only [hspqr, Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨_, hi, _, _, hlct⟩
        have hlt : h.counter.toNat < 2 ^ 32 := h.counter.isLt
        have hmin : min (h.counter.toNat + 1) (2 ^ 32) = h.counter.toNat + 1 := by omega
        exact ⟨_, tryFrom_of_parse P.codec w h body hlen hparse,
          by dsimp only; omega, by rw [← hlct, ← hi, hmin], by omega⟩

theorem getD_mem_of_findIdx?_eq_some {α : Type} {p : α → Bool} {cs : List α}
    {ci : ℕ} (d : α) (h : cs.findIdx? p = some ci) : cs.getD ci d ∈ cs := by
  induction cs generalizing ci with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.findIdx?_cons] at h
    by_cases ha : p a = true
    · simp only [ha, ↓reduceIte, Option.some.injEq] at h; subst h; simp [List.getD]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h; exact List.mem_cons_of_mem a (ih hj)

theorem semHandleHookDedupS_inl_eq {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ℓ B0 T K B_skip B : ℕ} {ι : Type} {T' : OracleSpec ι} {Ex : Type}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (sh : SemHook PQC Pt ℓ T' Ex) (qep : ℕ)
    (t₀ : (((Party × Plain ℓ × Option PQC →ₒ Option Bytes) +
      (Party × Plain ℓ × Plain ℓ × Option PQC →ₒ Option Bytes) +
      (Party × Bytes →ₒ Option (RecvResult (Plain ℓ)))) +
      (Party × Bytes →ₒ Option (RecvResult (Plain ℓ)))).Domain)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex)
    (hT : B0 ≤ T) (hk : ∀ R, KeptInv B0 (sC.kept R))
    (hK0 : 25000 ≤ K) (hchains : ∀ R, ∀ g ∈ sC.base.chains R, g.last + 25000 ≤ K) :
    semHandleHookDedupS P Dh encPt encT decT lam T K B_skip sh qep B (.inl t₀) sC ex =
      semHandleHookDedup P Dh encPt encT decT lam sh qep B (.inl t₀) sC ex := by
  have hRecv : ∀ Q w isDel,
      semRecvHookS P Dh encPt encT decT lam T K sh qep B sC ex Q w isDel =
        semRecvHook P Dh encPt encT decT lam sh qep B sC ex Q w isDel := fun Q w isDel => by
    have hAns : ∀ sC' ci? Tpk pq' c', KeptInv B0 (sC'.kept Q) →
        semFwdAnswerHookS P Dh encPt encT lam T sh qep sC' ex Q w isDel ci? Tpk pq' c' =
          semFwdAnswerHook P Dh encPt encT lam sh qep sC' ex Q w isDel ci? Tpk pq' c' :=
      fun sC' ci? Tpk pq' c' hk' => by
        unfold semFwdAnswerHookS semFwdAnswerHook; refine bind_congr fun ⟨res, _⟩ => ?_
        rcases res with _ | (_ | _) <;> simp only [kept_recv_figS_eq P Dh encPt encT lam hT c' hk']
    have hFwd : ∀ sC' ci? Tpk pq' hc c' {msg : SignalMessage},
        KeptInv B0 (sC'.kept Q) →
        SignalMessage.tryFrom P.codec w = .ok msg → msg.counter.toNat ≤ K →
        semFwdHookS P Dh encPt encT lam T K sh qep B sC' ex Q w isDel ci? Tpk pq' hc c' =
          semFwdHook P Dh encPt encT lam sh qep B sC' ex Q w isDel ci? Tpk pq' hc c' :=
      fun sC' ci? Tpk pq' hc c' {msg} hk' htry hcnt => by
        unfold semFwdHookS semFwdHook; rcases hc with _ | c
        · exact hAns sC' ci? Tpk pq' c' hk'
        · dsimp only; split_ifs
          · have hev : evalCKS P Dh encPt encT lam T K B sC' Q w c c' =
                evalCKClamp P Dh encPt encT lam B sC' Q w c c' := by
              unfold evalCKS evalCKClamp
              rw [predictReceive_fig8Clamp_figS_eq P Dh encPt encT lam hT hk' c c',
                snapshotMessageKeySeedB_eq_of_tryFrom K P sC'.snaps Q c.1.1 w htry hcnt]
            rw [hev]; rcases evalCKClamp P Dh encPt encT lam B sC' Q w c c' with _ | r
            · rfl
            · unfold semResyncHookS semResyncHook; rcases r with _ | ⟨_, _, _, _⟩
              · rfl
              · refine bind_congr fun ⟨res, _⟩ => ?_
                rcases res with _ | (_ | _) <;> simp only [kept_recv_figS_eq P Dh encPt encT lam hT c hk']
          · exact hAns sC' ci? Tpk pq' c' hk'
    unfold semRecvHookS semRecvHook
    by_cases href : (sC.base.stopped || sC.base.mir.win ||
        (isDel && (sC.base.mir.inTransit Q.other w).isNone) ||
        (!isDel && ((sC.base.mir.inTransit Q.other w).isSome || !(sC.base.mir.safeInj 3) ||
          !(ratchetKeyAdmissible P.codec decT encT w)))) = true
    · simp only [href, ↓reduceIte]
    · simp only [href, Bool.false_eq_true, ↓reduceIte]
      rcases hp : simParseRecvC P decT (2 ^ 32) (partyEnc Q) (sC.base.pq Q) w with
        _ | ⟨pq', i, pk, T?, lct⟩
      · rfl
      · obtain ⟨msg, htry, hi, _, _⟩ :=
          simParseRecvC_tryFrom_and_idx P decT Q (sC.base.pq Q) pq' w i pk T? lct hp
        dsimp only
        rcases hidx : (sC.base.chains Q).findIdx? (fun g => g.key == some pk) with _ | ci <;>
          simp only [hidx]
        · generalize (sC.base.honest.find? fun wc =>
              wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2) = honestC
          by_cases hc1 : ((honestC.map fun c => decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) ==
              some true && (honestC.map fun c => decide (c.2.2.2 = lct.2.2)) == some true) = true
          · simp only [hc1, ↓reduceIte]
          · simp only [hc1, Bool.false_eq_true, ↓reduceIte]
            by_cases hz : (T? == some 0) = true
            · simp only [hz, ↓reduceIte]
            · simp only [hz, Bool.false_eq_true, ↓reduceIte]
              by_cases hc2 : (inReceiveOnlyEpoch sC.base.mir Q ||
                  decide (25000 < i - 1) || decide (2 ^ 32 ≤ i)) = true
              · simp only [hc2, ↓reduceIte]
              · simp only [hc2, Bool.false_eq_true, ↓reduceIte]
                have hnot : ¬ 25000 < i - 1 := fun hlt => hc2 (by simp [hlt])
                rcases T? with _ | T₀
                · rfl
                · dsimp only
                  by_cases hev : ((honestC.map fun c =>
                      decide (c.1.1 ≠ sC.base.mir.epoch Q + 1)) == some true) = true
                  · simp only [hev, ↓reduceIte]; unfold semFwdEvictHookS semFwdEvictHook
                    have hsi' : (isDel && !(if (inReceiveOnlyEpoch sC.base.mir Q ||
                          (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))) = true
                        then { sC.base with amb := sC.base.amb + 1 } else sC.base).mir.safeInj 3) =
                        (isDel && !sC.base.mir.safeInj 3) := by split_ifs <;> rfl
                    rw [hsi']; by_cases hsi : (isDel && !sC.base.mir.safeInj 3) = true
                    · simp only [hsi, ↓reduceIte]
                    · simp only [hsi, Bool.false_eq_true, ↓reduceIte]; exact hAns _ none pk pq' _ (hk Q)
                  · simp only [hev, Bool.false_eq_true, ↓reduceIte]
                    exact hFwd _ none pk pq' _ _ (hk Q) htry (by omega)
        · by_cases hrej : ((sC.base.chains Q).getD ci ⟨none, 0, 0, []⟩).rejects i = true
          · simp only [hrej, ↓reduceIte]
          · simp only [hrej, Bool.false_eq_true, ↓reduceIte]
            have hgl := hchains Q _ (getD_mem_of_findIdx?_eq_some ⟨none, 0, 0, []⟩ hidx)
            have hle := (rejects_false_le (Bool.eq_false_iff.mpr hrej)).2
            exact hFwd sC (some ci) pk pq' _ _ (hk Q) htry (by omega)
  rcases t₀ with (((⟨Q, m, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩)
  · rfl
  · rfl
  · dsimp only [semHandleHookDedupS, semHandleHookDedup]; rw [hRecv Q w true]
  · exact hRecv Q w false

theorem semCorrHookTGB_idHook_eq_semCorrHookTGDedup {PQ PQC Pt : Type} [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (Bsk : ℕ) (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (Q : Party) :
    Prod.map id Prod.fst <$>
        semCorrHookTGB P Dh encT (fig8IdSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ) none) Bsk sC () Q =
      semCorrHookTGDedup P Dh encT (some Bsk) sC Q := by
  unfold semCorrHookTGB semCorrHookTGDedup
  by_cases href : (sC.base.stopped || sC.base.mir.win || !sC.base.mir.corrAllowed Q ||
      inReceiveOnlyEpoch sC.base.mir Q || !noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q) = true
  · simp [href, Prod.map]
  · simp only [href, Bool.false_eq_true, ↓reduceIte, fig8IdSemHook]
    rw [map_bind, bind_assoc]; refine bind_congr fun res => ?_; rw [pure_bind]
    rcases res with _ | fig8st
    · simp [Prod.map]
    · dsimp only [Option.map, SimFig8LoopAndCost.fig8StTruncSkOpt]; rw [map_pure]; rfl

end PointwiseHooks

/-! ## Joint coupling invariant -/

section JointPrivate

private theorem fsClampSim_idx_le {Pt : Type} {ℓ B t_r i_r : ℕ}
    {C : Crypto} {codec : SignalMessageProtoCodec} {encT : Pt → PublicKey}
    {idOf : Party → IdentityKey} {v : RatchetReceiverState (BitVec 256) (BitVec 256)}
    {c' : SimFig8C Pt} {pm : LibsignalMsgPublicPart × Plain ℓ}
    (h : ((fsClampSim B (lFS C codec ℓ encT idOf 25000)).receive v c'.1 c'.2).map
        (fun x => (c'.1.1, x.2.1, x.2.2)) = some (t_r, i_r, pm)) :
    i_r ≤ c'.2.1 := by
  obtain ⟨⟨_, i₁, _⟩, hrec, hEq⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨⟨_, i₀, _⟩, hfs₀, hEq₀⟩ := Option.map_eq_some_iff.mp hrec
  have hi₀ := lFS_receive_idx_eq hfs₀; simp only [Prod.mk.injEq] at hEq₀ hEq; omega

private theorem evalCKClamp_index_le {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ B : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt)
    (sC : SimSt PQ Pt ℓ) (Q : Party) (w : Bytes) (c c' : SimFig8C Pt)
    {t_r i_r : ℕ} {pm : LibsignalMsgPublicPart × Plain ℓ}
    (hev : evalCKClamp P Dh encPt encT lam B sC Q w c c' = some (some (t_r, i_r, pm))) :
    i_r ≤ c'.2.1 := by
  unfold evalCKClamp at hev; dsimp only at hev
  rcases hpr : predictReceive
      (fig := fig8Clamp B (lFig8 Dh encPt P.C P.codec ℓ encT
        (fun R => if R == Party.A then P.idA else P.idB) 25000 lam))
      (fs := fsClampSim B (lFS P.C P.codec ℓ encT
        (fun R => if R == Party.A then P.idA else P.idB) 25000)) sC Q c c' with _ | r₀ <;>
    rw [hpr] at hev
  · obtain ⟨_, -, hkdec⟩ := Option.map_eq_some_iff.mp hev
    unfold simKDecryptFig8 at hkdec; dsimp only at hkdec; split at hkdec
    · simp only [Option.some.injEq, Prod.mk.injEq] at hkdec; rcases hkdec with ⟨_, rfl, _⟩
      exact Nat.min_le_left _ _
    · cases hkdec
  · injection hev with hr₀; subst hr₀; unfold predictReceive at hpr
    rcases hke : Kept.eval
        (fig := fig8Clamp B (lFig8 Dh encPt P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000 lam))
        (fs := fsClampSim B (lFS P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000)) c' (sC.kept Q) with _ | r₁ <;>
      rw [hke] at hpr
    · obtain ⟨_, -, hfs⟩ := Option.map_eq_some_iff.mp hpr; exact fsClampSim_idx_le hfs
    · injection hpr with hr₁; subst hr₁; unfold Kept.eval at hke
      rcases hfull : (sC.kept Q).full with _ | st <;> rw [hfull] at hke <;> dsimp only at hke
      · obtain ⟨_, -, hfs⟩ := Option.map_eq_some_iff.mp hke; exact fsClampSim_idx_le hfs
      · simp only [Option.some.injEq, Option.map_eq_some_iff] at hke
        obtain ⟨⟨_, _, i₁, _⟩, hrec, hEq⟩ := hke
        obtain ⟨⟨_, _, i₀, _⟩, hfig₀, hEq₀⟩ := Option.map_eq_some_iff.mp hrec
        have hi₀ := (lFig8_receive_vS_and_idx hfig₀).2; simp only [Prod.mk.injEq] at hEq₀ hEq; omega

private theorem onAcceptPure_last_honest {PQ Pt : Type} {ℓ M : ℕ} (qep : ℕ) (Q : Party)
    (w : Bytes) (isDel : Bool) (t i : ℕ) (m : Plain ℓ) (ci? : Option ℕ)
    (Tpk : PublicKey) (pq' : PQ) (s : SimState PQ Pt ℓ)
    (hs : ∀ R, ∀ g ∈ s.chains R, g.last ≤ M) (hi : i ≤ M) :
    (∀ R, ∀ g ∈ (onAcceptPure qep Q w isDel t i m ci? Tpk pq' s).2.chains R, g.last ≤ M) ∧
      (onAcceptPure qep Q w isDel t i m ci? Tpk pq' s).2.honest = s.honest := by
  have hacc : ∀ g : GhostChain, g.last ≤ M → (g.accept i).last ≤ M := fun g hg => by
    unfold GhostChain.accept; split_ifs <;> assumption
  let cs' : List GhostChain := match ci? with
    | some ci => (s.chains Q).modify ci (·.accept i)
    | none => pushChain (s.chains Q) (GhostChain.accept ⟨some Tpk, t, 0, []⟩ i)
  have hcs : ∀ g ∈ cs', g.last ≤ M := by
    dsimp only [cs']; rcases ci? with _ | ci
    · intro g hgm; rcases List.mem_append.mp (List.mem_of_mem_drop hgm) with hmem | hmem
      · exact hs Q g hmem
      · rw [List.mem_singleton.mp hmem]; exact hacc _ (Nat.zero_le M)
    · exact modify_mem_inv (hs Q) hacc
  have hu : ∀ R, ∀ g ∈ Function.update s.chains Q cs' R, g.last ≤ M := fun R => by
    by_cases hR : R = Q
    · subst hR; simpa using hcs
    · simpa [Function.update_of_ne hR] using hs R
  unfold onAcceptPure; cases isDel
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> exact ⟨by first | exact hs | exact hu, rfl⟩
  · simp only [↓reduceIte]
    rcases s.mir.inTransit Q.other w with _ | _ <;> exact ⟨by first | exact hs | exact hu, rfl⟩

end JointPrivate

public section JointDefs

structure SanInv {PQ Pt : Type} {ℓ : ℕ} (q m : ℕ)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs : Fig8G Pt ℓ) : Prop where
  hgame : GameSanInv q m gs
  hkept : ∀ R : Party, KeptInv (25000 * (q - m)) (sC.kept R)
  hchains : ∀ R : Party, ∀ g ∈ sC.base.chains R, g.last ≤ 25001 * (q - m)
  hhonest : ∀ wc ∈ sC.base.honest, wc.2.2.1 ≤ q - m

theorem SanInv.mono {PQ Pt : Type} {ℓ q m₁ m₂ : ℕ}
    {sC : LibsignalToModularSchemeSimState PQ Pt ℓ} {gs : Fig8G Pt ℓ}
    (hle : m₁ ≤ m₂) (h : SanInv q m₂ sC gs) : SanInv q m₁ sC gs where
  hgame := h.hgame.mono hle
  hkept R := (h.hkept R).mono (Nat.mul_le_mul_left 25000 (by omega))
  hchains R g hg := Nat.le_trans (h.hchains R g hg) (Nat.mul_le_mul_left 25001 (by omega))
  hhonest wc hwc := Nat.le_trans (h.hhonest wc hwc) (by omega)

theorem sanInv_init {PQ PQC Pt : Type} [Zero Pt] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (q : ℕ)
    (k : BitVec 256 × BitVec 256) (pqrKey : BitVec 256) (b : Bool) :
    SanInv (PQ := PQ) (Pt := Pt) (ℓ := ℓ) q q
      (initSimC (P.spqr.init .a2b pqrKey) (P.spqr.init .b2a pqrKey))
      (CryptoGames.SM.initState
        (lFig8 Dh encPt P.C P.codec ℓ encT
          (fun R => if R == Party.A then P.idA else P.idB) 25000 lam) k b) where
  hgame := gameSanInv_init Dh encPt P.C P.codec encT
    (fun R => if R == Party.A then P.idA else P.idB) lam q k b
  hkept R := by simp only [Nat.sub_self, Nat.mul_zero, initSimC]; exact keptInv_unknown 0
  hchains R g hg := by cases R <;> simp [initSimC, initSim] at hg ⊢; subst hg; rfl
  hhonest _ hwc := nomatch hwc

/-- Polymorphic runner bundle capturing the per-query `GameSanInv` preservation obligations for
any `SemHook` oracle runner (`fig8GameImpl`, `cellImplDF`, `bucketImplDF`). -/
structure SanRunner {PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ : ℕ}
    {ι : Type} {T : OracleSpec ι} {Ex St : Type}
    (sh : SemHook PQC Pt ℓ T Ex) (q : ℕ)
    (impl : QueryImpl T (StateT St ProbComp)) (gsOf : St → Fig8G Pt ℓ) where
  hSamplePqc : ∀ {α : Type} (k : PQC → OracleComp T α) (st : St) {x : α × St},
    x ∈ support ((simulateQ impl (sh.samplePqc >>= k)).run st) →
    ∃ rq, x ∈ support ((simulateQ impl (k rq)).run st)
  hSampleBv256 : ∀ {α : Type} (k : BitVec 256 → OracleComp T α) (st : St) {x : α × St},
    x ∈ support ((simulateQ impl (sh.sampleBv256 >>= k)).run st) →
    ∃ rc, x ∈ support ((simulateQ impl (k rc)).run st)
  hSendCoins : ∀ {Q rq ex st} {y : (Ex × Ex) × St},
    y ∈ support ((simulateQ impl (sh.onSendCoins Q rq ex)).run st) → y.2 = st
  hTr : ∀ {m Q msg rc ex st} {y : (Option (SimFig8C Pt) × Ex) × St},
    GameSanInv q (m + 1) (gsOf st) →
    y ∈ support ((simulateQ impl (sh.onTr Q msg rc ex)).run st) →
    GameSanInv q m (gsOf y.2) ∧ ∀ c, y.1.1 = some c → c.2.1 ≤ q - m
  hCh : ∀ {m Q m₀ m₁ rc ex st} {y : (Option (SimFig8C Pt) × Ex) × St},
    GameSanInv q (m + 1) (gsOf st) →
    y ∈ support ((simulateQ impl (sh.onCh Q m₀ m₁ rc ex)).run st) →
    GameSanInv q m (gsOf y.2) ∧ ∀ c, y.1.1 = some c → c.2.1 ≤ q - m
  hDl : ∀ {m Q c ex st} {y : (Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ)) × Ex) × St},
    GameSanInv q (m + 1) (gsOf st) →
    y ∈ support ((simulateQ impl (sh.onDl Q c ex)).run st) →
    GameSanInv q m (gsOf y.2) ∧ ∀ t i pm, y.1.1 = some (.accepted t i pm) → i = c.2.1
  hIj : ∀ {m Q c ex st} {y : (Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ)) × Ex) × St},
    GameSanInv q (m + 1) (gsOf st) →
    y ∈ support ((simulateQ impl (sh.onIj Q c ex)).run st) →
    GameSanInv q m (gsOf y.2) ∧ ∀ t i pm, y.1.1 = some (.accepted t i pm) → i = c.2.1
  hCr : ∀ {m Q ex st} {y : (Option (Fig8St Pt) × Ex) × St},
    GameSanInv q (m + 1) (gsOf st) →
    y ∈ support ((simulateQ impl (sh.onCr Q ex)).run st) →
    GameSanInv q m (gsOf y.2) ∧ ∀ fig8st, y.1.1 = some fig8st → fig8st = (gsOf st).st Q
  hProbe : ∀ {m Q c' ex st} {y : Ex × St},
    GameSanInv q (m + 1) (gsOf st) →
    y ∈ support ((simulateQ impl (sh.onProbe Q c' ex)).run st) →
    GameSanInv q m (gsOf y.2)

end JointDefs

section SanInvHelpers

set_option linter.unusedSectionVars false

private abbrev SuppSan {PQ Pt α Ex St : Type} {ℓ : ℕ} {ι : Type} {T : OracleSpec ι}
    (impl : QueryImpl T (StateT St ProbComp)) (gsOf : St → Fig8G Pt ℓ) (q m : ℕ) (st : St)
    (c : OracleComp T (α × SimSt PQ Pt ℓ × Ex)) : Prop :=
  ∀ x ∈ support ((simulateQ impl c).run st), SanInv q m x.1.2.1 (gsOf x.2)

private theorem suppSan_pure {PQ Pt α Ex St : Type} {ℓ q m : ℕ} {ι : Type} {T : OracleSpec ι}
    {impl : QueryImpl T (StateT St ProbComp)} {gsOf : St → Fig8G Pt ℓ} {st : St}
    {a : α} {sC : SimSt PQ Pt ℓ} {ex : Ex} (h : SanInv q m sC (gsOf st)) :
    SuppSan impl gsOf q m st (pure (a, sC, ex)) := by
  rintro ⟨⟨_, _, _⟩, _⟩ hx
  simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
    Prod.mk.injEq] at hx
  rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩; exact h

variable {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ q m qep B : ℕ}
  {ι : Type} {T : OracleSpec ι} {Ex St : Type}
  {sh : SemHook PQC Pt ℓ T Ex} {impl : QueryImpl T (StateT St ProbComp)} {gsOf : St → Fig8G Pt ℓ}
  {P : Params PQ PQC} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {lam : Pt}

private theorem kept_update_recv_inv (Q : Party) (c : SimFig8C Pt)
    {sC' : SimSt PQ Pt ℓ} (hm1 : m + 1 ≤ q)
    (hk' : ∀ P', KeptInv (25000 * (q - (m + 1))) (sC'.kept P')) :
    ∀ P', KeptInv (25000 * (q - m))
      (Function.update sC'.kept Q (Kept.recv
        (fig := lFig8 Dh encPt P.C P.codec ℓ encT
          (fun P' => if P' == Party.A then P.idA else P.idB) 25000 lam)
        (fs := lFS P.C P.codec ℓ encT
          (fun P' => if P' == Party.A then P.idA else P.idB) 25000)
        c (sC'.kept Q)) P') := fun P' => by
  have hsubK : 25000 * (q - (m + 1)) + 25000 = 25000 * (q - m) := by omega
  by_cases hP' : P' = Q
  · subst hP'; rw [Function.update_self]; exact hsubK ▸ keptInv_recv (hk' P')
  · rw [Function.update_of_ne hP']; exact (hk' P').mono (Nat.mul_le_mul_left 25000 (by omega))

private theorem semFwdAnswerHook_sanInv_gen (R : SanRunner sh q impl gsOf)
    (st : St) (Q : Party) (w : Bytes) (isDel : Bool)
    (hg : GameSanInv q (m + 1) (gsOf st)) (sC' : SimSt PQ Pt ℓ) (ex : Ex)
    (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ) (c' : SimFig8C Pt)
    (hk' : ∀ P', KeptInv (25000 * (q - (m + 1))) (sC'.kept P'))
    (hch' : ∀ P', ∀ g ∈ sC'.base.chains P', g.last ≤ 25001 * (q - m))
    (hhon' : ∀ wc ∈ sC'.base.honest, wc.2.2.1 ≤ q - m)
    (hc' : c'.2.1 ≤ 25001 * (q - m)) :
    SuppSan impl gsOf q m st
      (semFwdAnswerHook P Dh encPt encT lam sh qep sC' ex Q w isDel ci? Tpk pq' c') := by
  rintro ⟨⟨_, sC₁, _⟩, st₁⟩ hx; have hm1 : m + 1 ≤ q := hg.hm
  unfold semFwdAnswerHook at hx; dsimp only at hx
  have hcall : ∃ res : Option (RecvResult (LibsignalMsgPublicPart × Plain ℓ)),
      GameSanInv q m (gsOf st₁) ∧ (∀ t i pm, res = some (.accepted t i pm) → i = c'.2.1) ∧
      sC₁ = { (match res with
        | some (.accepted _ _ _) =>
          { sC' with kept := Function.update sC'.kept Q (Kept.recv
              (fig := lFig8 Dh encPt P.C P.codec ℓ encT
                (fun P' => if P' == Party.A then P.idA else P.idB) 25000 lam)
              (fs := lFS P.C P.codec ℓ encT
                (fun P' => if P' == Party.A then P.idA else P.idB) 25000)
              c' (sC'.kept Q)) }
        | _ => sC' : SimSt PQ Pt ℓ) with
          base := (onAnswerPure qep Q w isDel ci? Tpk pq' res sC'.base).2 } := by
    split_ifs at hx <;>
      (simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
         StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
       obtain ⟨⟨⟨res, _⟩, _⟩, hq', ⟨_, hsC₁, _⟩, rfl⟩ := hx)
    · exact ⟨res, (R.hDl hg hq').1, (R.hDl hg hq').2, hsC₁⟩
    · exact ⟨res, (R.hIj hg hq').1, (R.hIj hg hq').2, hsC₁⟩
  obtain ⟨res, hg', hi_eq, rfl⟩ := hcall
  rcases res with _ | (_ | ⟨t, i, pm⟩)
  · exact ⟨hg', fun P' => (hk' P').mono (Nat.mul_le_mul_left 25000 (by omega)), hch', hhon'⟩
  · exact ⟨hg', fun P' => (hk' P').mono (Nat.mul_le_mul_left 25000 (by omega)), hch', hhon'⟩
  · obtain ⟨hch1, hhon1⟩ := onAcceptPure_last_honest qep Q w isDel t i ((pm.map (·.2)).getD default)
      ci? Tpk pq' sC'.base hch' ((hi_eq t i pm rfl) ▸ hc')
    exact ⟨hg', kept_update_recv_inv (P := P) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam)
      Q c' hm1 hk', hch1, fun wc hwc => hhon' wc (hhon1 ▸ hwc)⟩

private theorem semFwdHook_sanInv_gen (R : SanRunner sh q impl gsOf)
    (st : St) (Q : Party) (w : Bytes) (isDel : Bool)
    (hg : GameSanInv q (m + 1) (gsOf st)) (sC' : SimSt PQ Pt ℓ) (ex : Ex)
    (ci? : Option ℕ) (Tpk : PublicKey) (pq' : PQ)
    (hc : Option (SimFig8C Pt)) (c' : SimFig8C Pt)
    (hk' : ∀ P', KeptInv (25000 * (q - (m + 1))) (sC'.kept P'))
    (hch' : ∀ P', ∀ g ∈ sC'.base.chains P', g.last ≤ 25001 * (q - m))
    (hhon' : ∀ wc ∈ sC'.base.honest, wc.2.2.1 ≤ q - m)
    (hc' : c'.2.1 ≤ 25001 * (q - m)) :
    SuppSan impl gsOf q m st
      (semFwdHook P Dh encPt encT lam sh qep B sC' ex Q w isDel ci? Tpk pq' hc c') := by
  have hm1 : m + 1 ≤ q := hg.hm
  have hk0 : ∀ P', KeptInv (25000 * (q - m)) (sC'.kept P') :=
    fun P' => (hk' P').mono (Nat.mul_le_mul_left 25000 (by omega))
  have hAns := semFwdAnswerHook_sanInv_gen (qep := qep) (P := P) (Dh := Dh) (encPt := encPt)
    (encT := encT) (lam := lam) R st Q w isDel hg sC' ex ci? Tpk pq' c' hk' hch' hhon' hc'
  unfold semFwdHook; rcases hc with _ | c
  · exact hAns
  · dsimp only; refine on_ite (SuppSan impl gsOf q m st) ?_ hAns
    rcases hev : evalCKClamp P Dh encPt encT lam B sC' Q w c c' with _ | r
    · rintro ⟨⟨_, _, _⟩, _⟩ hx
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
        StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
      obtain ⟨⟨_, _⟩, hpr, ⟨_, rfl, _⟩, rfl⟩ := hx; exact ⟨R.hProbe hg hpr, hk0, hch', hhon'⟩
    · unfold semResyncHook; rcases r with _ | ⟨t_r, i_r, _, m_r⟩
      · exact suppSan_pure ⟨hg.mono (Nat.le_succ m), hk0, hch', hhon'⟩
      · rintro ⟨⟨_, _, _⟩, _⟩ hx
        simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx
        obtain ⟨⟨⟨res, _⟩, _⟩, hdl, hx⟩ := hx; obtain ⟨hg', -⟩ := R.hDl hg hdl
        rcases res with _ | (_ | _)
        · exact suppSan_pure ⟨hg', hk0, hch', hhon'⟩ _ hx
        · exact suppSan_pure ⟨hg', hk0, hch', hhon'⟩ _ hx
        · simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
            Prod.mk.injEq] at hx
          rcases hx with ⟨⟨_, rfl, _⟩, rfl⟩
          obtain ⟨hch1, hhon1⟩ := onAcceptPure_last_honest qep Q w true t_r i_r m_r ci? Tpk pq'
            sC'.base hch' ((evalCKClamp_index_le P Dh encPt encT lam sC' Q w c c' hev).trans hc')
          exact ⟨hg', kept_update_recv_inv (P := P) (Dh := Dh) (encPt := encPt) (encT := encT)
            (lam := lam) Q c hm1 hk', hch1, fun wc hwc => hhon' wc (hhon1 ▸ hwc)⟩

private theorem corr_post_sanInv (sC : SimSt PQ Pt ℓ) {gs gs' : Fig8G Pt ℓ}
    (Q : Party) (fig8st : Fig8St Pt)
    (mir' : GameState Unit (Plain ℓ) Bytes) (snaps' : List (Party × ℕ × GhostState PQ))
    (hInv : SanInv q (m + 1) sC gs) (hg' : GameSanInv q m gs') (hst_eq : fig8st = gs.st Q) :
    let chains' :=
      if Q == Party.B && sC.base.mir.epoch Party.B == 0 then
        match fig8st.γ with
        | .exp x => Function.update sC.base.chains Party.A
            ((sC.base.chains Party.A).map fun g =>
              if g.key.isNone then { g with key := some (encT (Dh.dh x Dh.base)) } else g)
        | _ => sC.base.chains
      else sC.base.chains
    SanInv q m
      { base := { sC.base with mir := mir', chains := chains' },
        kept := Function.update sC.kept Q (Kept.ofSt fig8st),
        sent := sC.sent, snaps := snaps' } gs' := by
  have hm1 : m + 1 ≤ q := hInv.hgame.hm; have hInv0 := hInv.mono (Nat.le_succ m)
  refine ⟨hg', fun R => ?_, fun R g hg => ?_, hInv0.hhonest⟩
  · dsimp only; by_cases hR : R = Q
    · subst hR; simp only [Function.update_self, hst_eq]
      exact (keptInv_ofSt (hInv.hgame.hparty R)).mono (Nat.mul_le_mul_left 25000 (by omega))
    · simp only [Function.update_of_ne hR]; exact hInv0.hkept R
  · dsimp only at hg; split_ifs at hg
    · rcases hγ : fig8st.γ with _ | x <;> simp only [hγ] at hg
      · exact hInv0.hchains R g hg
      · by_cases hR : R = .A
        · subst hR; simp only [Function.update_self, List.mem_map] at hg
          obtain ⟨g₀, hg₀, rfl⟩ := hg; split_ifs <;> exact hInv0.hchains .A g₀ hg₀
        · simp only [Function.update_of_ne hR] at hg; exact hInv0.hchains R g hg
    · exact hInv0.hchains R g hg

end SanInvHelpers

public section JointCoupling

theorem semSendHook_sanInv_gen {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ q m qep : ℕ}
    {ι : Type} {T : OracleSpec ι} {Ex St : Type}
    {sh : SemHook PQC Pt ℓ T Ex} {impl : QueryImpl T (StateT St ProbComp)} {gsOf : St → Fig8G Pt ℓ}
    (R : SanRunner sh q impl gsOf)
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex) (st : St)
    (Q : Party) (m₀ : Plain ℓ) (chal : Option (Plain ℓ)) (r : Option PQC)
    (hInv : SanInv q (m + 1) sC (gsOf st)) :
    ∀ x ∈ support ((simulateQ impl
        (semSendHook P Dh encPt encT lam sh qep sC ex Q m₀ chal r)).run st),
      SanInv q m x.1.2.1 (gsOf x.2) := by
  have hm1 : m + 1 ≤ q := hInv.hgame.hm; have hInv0 := hInv.mono (Nat.le_succ m)
  unfold semSendHook; refine on_ite (SuppSan impl gsOf q m st) (suppSan_pure hInv0) ?_
  rcases sC.base.mir.epMgmt 3 qep Q r.isSome with _ | s₁
  · exact suppSan_pure hInv0
  · refine on_ite (SuppSan impl gsOf q m st) (suppSan_pure hInv0) ?_
    rintro ⟨⟨out₁, sC₁, ex₁⟩, st₁⟩ hx
    have hdraw : ∀ (k : PQC × Option (BitVec 256) →
        OracleComp T (Option (List (BitVec 8)) × SimSt PQ Pt ℓ × Ex)),
        ((out₁, sC₁, ex₁), st₁) ∈ support ((simulateQ impl (semDrawSendCoins sh r >>= k)).run st) →
        ∃ rq rc, ((out₁, sC₁, ex₁), st₁) ∈ support ((simulateQ impl (k (rq, rc))).run st) := fun k hk => by
      cases r with
      | none =>
        dsimp only [semDrawSendCoins] at hk; simp only [bind_assoc, pure_bind] at hk
        obtain ⟨rq, hk⟩ := R.hSamplePqc _ st hk; exact ⟨rq, none, hk⟩
      | some rq =>
        dsimp only [semDrawSendCoins] at hk; simp only [bind_assoc, pure_bind] at hk
        obtain ⟨rc, hk⟩ := R.hSampleBv256 _ st hk; exact ⟨rq, some rc, hk⟩
    obtain ⟨rq, rc, hx1⟩ := hdraw _ hx; dsimp only at hx1
    simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx1
    obtain ⟨⟨⟨exSend, exNo⟩, st'⟩, hsc, hx2⟩ := hx1
    have hst' := R.hSendCoins hsc; subst hst'; dsimp only at hx2
    rcases hmk : mkPub P sC.base Q rq
        (if s₁.epoch Q ≠ sC.base.mir.epoch Q then
          BitVec.ofNat 32 (sC.base.mir.idx Q - 1) else sC.base.pn Q) with _ | ⟨pq', pub⟩ <;>
      simp only [hmk] at hx2
    · exact suppSan_pure hInv0 _ hx2
    · simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx2
      obtain ⟨⟨⟨res, ex₂⟩, st₂⟩, hcall, hEq⟩ := hx2
      have hres : GameSanInv q m (gsOf st₂) ∧ ∀ c, res = some c → c.2.1 ≤ q - m := by
        cases chal with
        | none => exact R.hTr hInv.hgame hcall
        | some m₁ => exact R.hCh hInv.hgame hcall
      obtain ⟨hg', hc⟩ := hres
      rcases res with _ | c <;>
        (simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
           Prod.mk.injEq] at hEq; rcases hEq with ⟨⟨_, rfl, _⟩, rfl⟩)
      · exact ⟨hg', hInv0.hkept, hInv0.hchains, hInv0.hhonest⟩
      · refine ⟨hg', fun P' => ?_, hInv0.hchains, fun wc hwc => ?_⟩
        · unfold scPostSendPure; by_cases hP' : P' = Q
          · subst hP'; simp only [Function.update_self]
            exact (keptInv_send (hInv.hkept P')).mono (Nat.mul_le_mul_left 25000 (by omega))
          · simp only [Function.update_of_ne hP']; exact hInv0.hkept P'
        · rcases List.mem_cons.mp hwc with rfl | hwc
          · exact hc c rfl
          · exact hInv0.hhonest wc hwc

theorem semRecvHook_sanInv_gen {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ q m qep B : ℕ}
    {ι : Type} {T : OracleSpec ι} {Ex St : Type}
    {sh : SemHook PQC Pt ℓ T Ex} {impl : QueryImpl T (StateT St ProbComp)} {gsOf : St → Fig8G Pt ℓ}
    (R : SanRunner sh q impl gsOf)
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex) (st : St)
    (Q : Party) (w : Bytes) (isDel : Bool)
    (hInv : SanInv q (m + 1) sC (gsOf st)) :
    ∀ x ∈ support ((simulateQ impl
        (semRecvHook P Dh encPt encT decT lam sh qep B sC ex Q w isDel)).run st),
      SanInv q m x.1.2.1 (gsOf x.2) := by
  have hm1 : m + 1 ≤ q := hInv.hgame.hm; have hInv0 := hInv.mono (Nat.le_succ m)
  let sC_amb : SimSt PQ Pt ℓ :=
    { sC with base :=
        if inReceiveOnlyEpoch sC.base.mir Q ||
          (Q == Party.A && (sC.base.chains Q).any (·.key.isNone))
        then { sC.base with amb := sC.base.amb + 1 } else sC.base }
  have hAmb_c : ∀ P', ∀ g ∈ sC_amb.base.chains P', g.last ≤ 25001 * (q - m) := by
    dsimp only [sC_amb]; split_ifs <;> exact hInv0.hchains
  have hAmb_h : ∀ wc ∈ sC_amb.base.honest, wc.2.2.1 ≤ q - m := by
    dsimp only [sC_amb]; split_ifs <;> exact hInv0.hhonest
  have hAmb_inv : SanInv q m sC_amb (gsOf st) := ⟨hInv0.hgame, hInv0.hkept, hAmb_c, hAmb_h⟩
  let honestC : Option (SimFig8C Pt) := (sC.base.honest.find? fun wc =>
    wc.1 == w && Party.senderOf wc.2.1.1 == Q.other).map (·.2)
  have hmkC : ∀ {lct : ℕ × LibsignalCiphertextWithSalt32} (t : ℕ) (T₀ : Option Pt),
      lct.1 ≤ 25001 * (q - m) →
      (match honestC with
       | some c => if c.2.2.2 = lct.2.2 then c else ((t, T₀), lct)
       | none => ((t, T₀), lct)).2.1 ≤ 25001 * (q - m) := fun {lct} t T₀ hlct => by
    rcases hhc : honestC with _ | c
    · exact hlct
    · obtain ⟨wc, hfind, rfl⟩ := Option.map_eq_some_iff.mp hhc
      have hwc := hInv.hhonest wc (List.mem_of_find?_eq_some hfind)
      dsimp only; split_ifs
      · omega
      · exact hlct
  refine semRecvHook_elim P Dh encPt encT decT lam sh qep B sC ex Q w isDel
    (SuppSan impl gsOf q m st) (fun _ => suppSan_pure hInv0) (fun _ => suppSan_pure hAmb_inv)
    (fun pq' i pk T₀ lct hp hle => ?_) (fun pq' i pk T₀ lct hp hle => ?_)
    (fun pq' i pk T? lct ci hp hidx hrej => ?_)
  · obtain ⟨_, -, _, hlct_i, _⟩ :=
      simParseRecvC_tryFrom_and_idx P decT Q (sC.base.pq Q) pq' w i pk (some T₀) lct hp
    unfold semFwdEvictHook; refine on_ite (SuppSan impl gsOf q m st) ?_ ?_
    · rintro ⟨⟨_, _, _⟩, _⟩ hx
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure,
        StateT.run_pure, support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hx
      obtain ⟨⟨_, _⟩, hpr, ⟨_, rfl, _⟩, rfl⟩ := hx
      exact ⟨R.hProbe hInv.hgame hpr, hAmb_inv.hkept, hAmb_c, hAmb_h⟩
    · exact semFwdAnswerHook_sanInv_gen R st Q w isDel hInv.hgame
        sC_amb ex none pk pq' _ hInv.hkept hAmb_c hAmb_h (by dsimp only; omega)
  · obtain ⟨_, -, _, hlct_i, _⟩ :=
      simParseRecvC_tryFrom_and_idx P decT Q (sC.base.pq Q) pq' w i pk (some T₀) lct hp
    exact semFwdHook_sanInv_gen R st Q w isDel hInv.hgame
      sC_amb ex none pk pq' _ _ hInv.hkept hAmb_c hAmb_h (hmkC (lct := lct) _ _ (by omega))
  · obtain ⟨_, -, _, hlct_i, _⟩ :=
      simParseRecvC_tryFrom_and_idx P decT Q (sC.base.pq Q) pq' w i pk T? lct hp
    have hgl := hInv.hchains Q _ (getD_mem_of_findIdx?_eq_some ⟨none, 0, 0, []⟩ hidx)
    have hle := (rejects_false_le hrej).1
    exact semFwdHook_sanInv_gen R st Q w isDel hInv.hgame
      sC ex (some ci) pk pq' _ _ hInv.hkept hInv0.hchains hInv0.hhonest (hmkC (lct := lct) _ _ (by omega))

theorem semCorrHookDedup_sanInv_gen {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] {ℓ q m : ℕ}
    {ι : Type} {T : OracleSpec ι} {Ex St : Type}
    {sh : SemHook PQC Pt ℓ T Ex} {impl : QueryImpl T (StateT St ProbComp)} {gsOf : St → Fig8G Pt ℓ}
    (R : SanRunner sh q impl gsOf)
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (ex : Ex) (st : St) (Q : Party)
    (hInv : SanInv q (m + 1) sC (gsOf st)) :
    ∀ x ∈ support ((simulateQ impl (semCorrHookDedup P Dh encT sh sC ex Q)).run st),
      SanInv q m x.1.2.1 (gsOf x.2) := by
  have hInv0 := hInv.mono (Nat.le_succ m); unfold semCorrHookDedup
  refine on_ite (SuppSan impl gsOf q m st) (suppSan_pure hInv0) ?_
  rintro ⟨⟨_, _, _⟩, _⟩ hx; simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hx
  obtain ⟨⟨⟨res, _⟩, _⟩, hcr, hx⟩ := hx; obtain ⟨hg', hst_eq⟩ := R.hCr hInv.hgame hcr
  rcases res with _ | fig8st
  · exact suppSan_pure ⟨hg', hInv0.hkept, hInv0.hchains, hInv0.hhonest⟩ _ hx
  · exact suppSan_pure (corr_post_sanInv sC Q fig8st _ _ hInv hg' (hst_eq fig8st rfl)) _ hx

theorem fig8SanRunner {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (qep q : ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)) :
    SanRunner (St := Fig8G Pt ℓ) (fig8IdSemHook (PQC := PQC) (Pt := Pt) (ℓ := ℓ) none) q
      (fig8GameImpl (lFig8 Dh encPt P.C P.codec ℓ encT
        (fun R => if R == Party.A then P.idA else P.idB) 25000 lam) qep cfg) id := by
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT
    (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
  have hLift : ∀ {α β : Type} (p : ProbComp α) (k : α → Fig8Comp Pt ℓ β) (gs : Fig8G Pt ℓ)
      {x : β × Fig8G Pt ℓ},
      x ∈ support ((simulateQ (fig8GameImpl fig qep cfg)
        ((liftM p : Fig8Comp Pt ℓ α) >>= k)).run gs) →
      ∃ a, x ∈ support ((simulateQ (fig8GameImpl fig qep cfg) (k a)).run gs) := by
    intro _ _ p k gs _ hx
    rw [simulateQ_bind, StateT.run_bind, simulateQ_fig8GameImpl_liftProb, bind_assoc] at hx
    simp only [pure_bind, mem_support_bind_iff] at hx; obtain ⟨a, -, hx⟩ := hx; exact ⟨a, hx⟩
  have hPure : ∀ {α : Type} {a : α} {gs : Fig8G Pt ℓ} {y : α × Fig8G Pt ℓ},
      y ∈ support ((simulateQ (fig8GameImpl fig qep cfg) (pure a)).run gs) → y = (a, gs) := by
    intro _ _ _ _ hy
    simpa only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] using hy
  refine
    { hSamplePqc := fun k st _ hx => hLift _ k st hx
      hSampleBv256 := fun k st _ hx => hLift _ k st hx
      hSendCoins := fun hx => congrArg Prod.snd (hPure hx)
      hTr := fun hg hx => ?_
      hCh := fun hg hx => ?_
      hDl := fun hg hx => ?_
      hIj := fun hg hx => ?_
      hCr := fun hg hx => ?_
      hProbe := fun hg hx => by rw [hPure hx]; exact hg.mono (Nat.le_succ _) }
  all_goals
    dsimp only [fig8IdSemHook] at hx
    simp only [simulateQ_bind, StateT.run_bind,
      simulateQ_fig8GameImpl_transmitQuery, simulateQ_fig8GameImpl_challQuery,
      simulateQ_fig8GameImpl_deliverQuery, simulateQ_fig8GameImpl_injectQuery,
      simulateQ_fig8GameImpl_corrQuery, mem_support_bind_iff, simulateQ_pure, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨⟨res, gs'⟩, hq', rfl⟩ := hx
  · exact gameSanInv_transmitImpl hg hq'
  · exact gameSanInv_challImpl hg hq'
  · exact gameSanInv_deliverImpl hg hq'
  · exact gameSanInv_injectImpl hg hq'
  · obtain ⟨hgs', hres⟩ := gameSanInv_corrImpl hg hq'
    refine ⟨hgs', fun fig8st hsome => ?_⟩
    rcases res with _ | r0
    · cases hsome
    · dsimp only [Option.map, SimFig8LoopAndCost.fig8StTruncSkOpt] at hsome
      exact Option.some.inj hsome ▸ hres r0 rfl

theorem semCorrHookTGDedup_sanInv {PQ PQC Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ℓ q m qep : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (lam : Pt) (B_skip? : Option ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ))
    (sC : LibsignalToModularSchemeSimState PQ Pt ℓ) (gs : Fig8G Pt ℓ) (Q : Party)
    (hInv : SanInv q (m + 1) sC gs) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT
      (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
    ∀ x ∈ support ((simulateQ (fig8GameImpl fig qep cfg)
        (semCorrHookTGDedup P Dh encT B_skip? sC Q)).run gs),
      SanInv q m x.1.2 x.2 := by
  intro fig ⟨⟨_, sC₁⟩, gs₁⟩ hx; have hInv0 := hInv.mono (Nat.le_succ m)
  unfold semCorrHookTGDedup at hx
  by_cases href : (sC.base.stopped || sC.base.mir.win || !sC.base.mir.corrAllowed Q ||
      inReceiveOnlyEpoch sC.base.mir Q || !noAliceCorrWhileAliceBelowEpoch10 sC.base.mir Q) = true
  · simp only [href, ↓reduceIte, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff, Prod.mk.injEq] at hx
    rcases hx with ⟨⟨_, rfl⟩, rfl⟩; exact hInv0
  · simp only [href, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, StateT.run_bind,
      simulateQ_fig8GameImpl_corrQuery, mem_support_bind_iff] at hx
    obtain ⟨⟨res, gs'⟩, hcr, hx⟩ := hx; obtain ⟨hg', hst_eq⟩ := gameSanInv_corrImpl hInv.hgame hcr
    rcases res with _ | fig8st <;>
      (simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff,
         Prod.mk.injEq] at hx; rcases hx with ⟨⟨_, rfl⟩, rfl⟩)
    · exact ⟨hg', hInv0.hkept, hInv0.hchains, hInv0.hhonest⟩
    · exact corr_post_sanInv sC Q fig8st _ _ hInv hg' (hst_eq fig8st rfl)

/-- Full `SM.run` equivalence between `simFig8ClampSan` and `Refine.libsignalToModularSchemeSim`. -/
theorem sm_run_simFig8ClampSan_eq {PQ PQC Pt : Type} [Inhabited PQ] [DecidableEq Pt] [Zero Pt]
    [SampleableType PQC] {ℓ : ℕ}
    (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (idOf : Party → IdentityKey)
    (hid : ∀ R : Party, (if R == Party.A then P.idA else P.idB) = idOf R)
    (lam : Pt) (qep B T Kc Bsk : ℕ)
    (cfg : CryptoGames.SM.Config (LibsignalMsgPublicPart × Plain ℓ)) (b : Bool)
    {q : ℕ} {A : CryptoGames.SM.Adversary (GhostState PQ) (Plain ℓ) PQC Bytes}
    (hq : CryptoGames.SM.MakesAtMostQueries A q)
    (h232 : 2 ^ 32 ≤ B) (hqB : q + 2 ≤ B)
    (hT : 50000 * q ≤ T) (hKc : 25001 * q + 25000 ≤ Kc) (hBsk : 25000 * q ≤ Bsk) :
    let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
    CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (simFig8ClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A) =
    CryptoGames.SM.run fig 3 (qep + 1) cfg b
      (CryptoGames.LibsignalSM.Refine.libsignalToModularSchemeSim P ℓ Dh encPt encT decT idOf
        lam qep A) := by
  intro fig
  let fig0 := lFig8 Dh encPt P.C P.codec ℓ encT
    (fun R => if R == Party.A then P.idA else P.idB) 25000 lam
  have hid_eq : (fun R : Party => if R == Party.A then P.idA else P.idB) = idOf := funext hid
  have h1 : CryptoGames.SM.run fig0 3 (qep + 1) cfg b
      (simFig8ClampSan P ℓ Dh encPt encT decT lam qep B T Kc Bsk A) =
    CryptoGames.SM.run fig0 3 (qep + 1) cfg b
      (simFig8ClampTG P ℓ Dh encPt encT decT lam qep B (some Bsk) A) := by
    have hq' := (makesAtMostQueries_iff_isGameQuery A q).mp hq
    unfold CryptoGames.SM.run simFig8ClampSan simFig8ClampTG
    refine bind_congr fun k => ?_
    change (simulateQ (fig8GameImpl fig0 qep cfg) _).run (CryptoGames.SM.initState fig0 k b) =
      (simulateQ (fig8GameImpl fig0 qep cfg) _).run (CryptoGames.SM.initState fig0 k b)
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_fig8GameImpl_liftProb, bind_assoc,
      pure_bind]
    refine bind_congr fun pqrKey => ?_
    rw [← run'_simulateQ_simFig8OracleTGDedup_eq P Dh encPt encT decT lam qep B (some Bsk) A _]
    simp only [StateT.run'_eq, simulateQ_map, StateT.run_map]
    refine congrArg (Functor.map (Prod.map Prod.fst id)) (simulateQ_runner_eq_of_inv
      (fig8GameImpl fig0 qep cfg)
      (simFig8OracleSan P Dh encPt encT decT lam qep B T Kc Bsk)
      (simFig8OracleTGDedup P Dh encPt encT decT lam qep B (some Bsk))
      (fun n s gs => simulateQ_fig8GameImpl_inl fig0 qep cfg n s gs)
      (fun n s gs => simulateQ_fig8GameImpl_inl fig0 qep cfg n s gs)
      (SanInv q) ?_ ?_ A q hq' _ _ (sanInv_init P Dh encPt encT lam q k pqrKey b))
    · intro m t sC gs hInv; have hm1 : m + 1 ≤ q := hInv.hgame.hm
      congr 2; rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
      · rfl
      · rfl
      · exact congrArg (Prod.map id Prod.fst <$> ·) (semHandleHookDedupS_inl_eq P Dh encPt encT
          decT lam idSem qep (.inl (.inr (Q, w))) sC () (by omega) hInv.hkept
          (by omega) fun R g hg => by have := hInv.hchains R g hg; omega)
      · exact congrArg (Prod.map id Prod.fst <$> ·) (semHandleHookDedupS_inl_eq P Dh encPt encT
          decT lam idSem qep (.inr (Q, w)) sC () (by omega) hInv.hkept
          (by omega) fun R g hg => by have := hInv.hchains R g hg; omega)
      · exact semCorrHookTGB_idHook_eq_semCorrHookTGDedup P Dh encT Bsk sC Q
    · intro m t sC gs hInv x hx
      let R := fig8SanRunner P Dh encPt encT lam qep q cfg
      have hMap : ∀ {α : Type} (c : Fig8Comp Pt ℓ (α × SimSt PQ Pt ℓ × Unit))
          (y : (α × SimSt PQ Pt ℓ) × Fig8G Pt ℓ),
          y ∈ support ((simulateQ (fig8GameImpl fig0 qep cfg) (Prod.map id Prod.fst <$> c)).run gs) →
          (∀ z ∈ support ((simulateQ (fig8GameImpl fig0 qep cfg) c).run gs), SanInv q m z.1.2.1 z.2) →
          SanInv q m y.1.2 y.2 := by
        intro α c y hy hc
        rw [simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hy
        obtain ⟨z, hz, rfl⟩ := hy; exact hc z hz
      rcases t with ((((⟨Q, m₀, r⟩ | ⟨Q, m₀, m₁, r⟩) | ⟨Q, w⟩) | ⟨Q, w⟩) | Q)
      · exact hMap _ x hx (semSendHook_sanInv_gen R P Dh encPt encT lam sC () gs Q m₀ none r hInv)
      · exact hMap _ x hx (semSendHook_sanInv_gen R P Dh encPt encT lam sC () gs Q m₀ (some m₁) r hInv)
      · change x ∈ support ((simulateQ (fig8GameImpl fig0 qep cfg) (Prod.map id Prod.fst <$>
            (semRecvHook P Dh encPt encT decT lam idSem qep B sC () Q w true >>=
              fun y => pure () >>= fun ex₂ => pure (y.1, y.2.1, ex₂)))).run gs) at hx
        simp only [pure_bind, map_bind, map_pure, simulateQ_bind, StateT.run_bind,
          mem_support_bind_iff, simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact semRecvHook_sanInv_gen R P Dh encPt encT decT lam sC () gs Q w true hInv y hy
      · exact hMap _ x hx (semRecvHook_sanInv_gen R P Dh encPt encT decT lam sC () gs Q w false hInv)
      · exact semCorrHookTGDedup_sanInv P Dh encPt encT lam (some Bsk) cfg sC gs Q hInv x hx
  have hfig : fig0 = fig := by dsimp only [fig0, fig]; rw [hid_eq]
  rw [hfig] at h1
  exact h1.trans (sm_run_simFig8ClampTG_eq P Dh encPt encT decT idOf hid lam qep B (some Bsk)
    cfg b hq h232 hqB (fun Bs h => by injection h with rfl; omega))

end JointCoupling

end Computational.Proofs.Game.PromotedCostedReds.SimFig8SanCoupling
