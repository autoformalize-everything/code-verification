/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.Defs
public import Computational.Proofs.SpecLemmas.Session.ACD19.Ratchet.LibsignalRefinesCDefs
public import Computational.Proofs.CryptoGames.FSAEAD.PubProofDefs
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.QueryBounds

/-!
# Query-count and equal-public-challenge bounds for `libsignalToModularSchemeSim`

Proves `simC_queries_proof` and `simC_equalPub_proof`, showing that `libsignalToModularSchemeSim`
makes at most one Fig. 8 query per adversary query and issues equal public parts in `chall` queries.
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.Refinement

open CryptoGames.Ratchet CryptoGames.CKA CryptoGames.SM CryptoGames.SM.Construction
open CryptoGames.LibsignalSession CryptoGames.Ratchet.LibsignalInst CryptoGames.Ratchet.LibsignalSim
open CryptoGames.Ratchet.LibsignalSimC
open HMAC HKDF CBC LibsignalAead WireAEAD FSAEAD

set_option linter.unusedSectionVars false

variable {Pt PQ PQC : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt] [Inhabited PQ]
  [SampleableType PQC]

section Helpers

variable {ℓ : ℕ}

local notation "StC" => LibsignalToModularSchemeSimState PQ Pt ℓ
local notation "MC" => StateT (LibsignalToModularSchemeSimState PQ Pt ℓ) (Fig8Comp Pt ℓ)
local notation "FigTy" =>
  SMScheme (BitVec 256 × BitVec 256) (Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ)
    (BitVec 256) (Fig8C Pt)
local notation "FSTy" =>
  FSAEADScheme (BitVec 256) (FSAEAD.RatchetSenderState (BitVec 256))
    (FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256)) (Header Pt)
    (LibsignalMsgPublicPart × Plain ℓ) (ℕ × LibsignalCiphertextWithSalt32)

private abbrev QBC (Q : (QueryBounds.FSpec Pt ℓ).Domain → Prop) [DecidablePred Q]
    {α : Type} (x : MC α) (n : ℕ) : Prop :=
  ∀ sC : StC, IsQueryBoundP (x.run sC) Q n

variable {Q : (QueryBounds.FSpec Pt ℓ).Domain → Prop} [DecidablePred Q]

private theorem qbc_pure {α : Type} (a : α) (n : ℕ) : QBC (PQ := PQ) Q (pure a) n :=
  fun _ => by simp

private theorem qbc_bind {α β : Type} {x : MC α} {f : α → MC β} {n m : ℕ}
    (hx : QBC Q x n) (hf : ∀ a, QBC Q (f a) m) : QBC Q (x >>= f) (n + m) := fun sC => by
  rw [StateT.run_bind]; exact isQueryBoundP_bind (hx sC) fun p _ => hf p.1 p.2

private theorem qbc_bind0 {α β : Type} {x : MC α} {f : α → MC β} {m : ℕ}
    (hx : QBC Q x 0) (hf : ∀ a, QBC Q (f a) m) : QBC Q (x >>= f) m := by simpa using qbc_bind hx hf

private theorem qbc_bind_r {α β : Type} {x : MC α} {f : α → MC β} {n : ℕ}
    (hx : QBC Q x n) (hf : ∀ a, QBC Q (f a) 0) : QBC Q (x >>= f) n := by simpa using qbc_bind hx hf

private theorem qbc_ite {c : Prop} [Decidable c] {α : Type} {x y : MC α} {n : ℕ}
    (hx : QBC Q x n) (hy : QBC Q y n) : QBC Q (if c then x else y) n := by
  split_ifs; exacts [hx, hy]

private theorem qbc_get : QBC (PQ := PQ) Q (get : MC StC) 0 := fun _ => by simp

private theorem qbc_set (sC' : StC) : QBC Q (set sC' : MC PUnit) 0 := fun _ => by simp

private theorem qbc_modify (f : StC → StC) : QBC Q (modify f : MC PUnit) 0 := fun _ => by simp

private theorem qbc_zoomB {α : Type} {x : QueryBounds.SimM PQ Pt ℓ α} {n : ℕ}
    (hx : QueryBounds.QB Q x n) : QBC Q (runOnBaseState idHook x) n := fun sC => by
  show IsQueryBoundP (x.run sC.base >>= fun p => pure (p.1, { sC with base := p.2 })) Q n
  simpa using hx sC.base

private theorem qbc_liftQ {t : (QueryBounds.FSpec Pt ℓ).Domain} {d : ℕ} (hd : Q t → 0 < d) :
    QBC (PQ := PQ) Q (liftC idHook (query (spec := QueryBounds.FSpec Pt ℓ) t)) d := fun sC => by
  show IsQueryBoundP (query (spec := QueryBounds.FSpec Pt ℓ) t >>= fun a => pure (a, sC)) Q d
  simpa using isQueryBoundP_bind ((isQueryBoundP_query_iff Q t d).2 hd)
    (fun a _ => isQueryBoundP_pure Q (a, sC) 0)

private theorem qbc_probe (R : Party) (c' : Fig8C Pt) (d : ℕ) :
    QBC (PQ := PQ) Q (StateT.lift ((idHook (ℓ := ℓ)).probe R c')) d := fun sC => by
  show IsQueryBoundP (pure () >>= fun a => pure (a, sC)) Q d; simp

private theorem qbc_step (P : Params PQ PQC) (Dh : DHFun (BitVec 256) Pt)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep : ℕ) (fig : FigTy) (fs : FSTy)
    (d : ℕ) (hQu : ∀ u, ¬ Q (.inl u))
    (hQt : ∀ R pm rc, Q (.inr (.inl (.inl (.inl (.inl (R, pm, rc)))))) → 0 < d)
    (hQc : ∀ R pub m₀ m₁ rc,
      Q (.inr (.inl (.inl (.inl (.inr (R, (pub, m₀), (pub, m₁), rc)))))) → 0 < d)
    (hQd : ∀ R c, Q (.inr (.inl (.inl (.inr (R, c))))) → 0 < d)
    (hQi : ∀ R c, Q (.inr (.inl (.inr (R, c)))) → 0 < d)
    (hQcorr : ∀ R, Q (.inr (.inr R)) → 0 < d) :
    ∀ (o : (SM.spec (GhostState PQ) (Plain ℓ) PQC (List (BitVec 8))).Domain),
      QBC Q (simImplC P encT decT qep fig fs idHook Dh (.inr o)) d := by
  have hGuard : ∀ {α : Type} {x : MC (Option α)}, QBC Q x d → QBC Q (guardC x) d := fun hx => by
    unfold guardC; refine qbc_bind0 qbc_get fun _ => ?_; split; exacts [qbc_pure _ _, hx]
  have hSend : ∀ R m₀ chal r, QBC Q (simSendC P qep fig idHook R m₀ chal r) d := fun R m₀ chal r => by
    unfold simSendC
    refine qbc_bind_r (qbc_zoomB (QueryBounds.qb_simSend P qep d hQu hQt hQc R m₀ chal r)) fun res => ?_
    cases res with
    | none => exact qbc_pure none 0
    | some w => exact qbc_bind0 qbc_get fun _ => qbc_bind0 (qbc_set _) fun _ => qbc_pure (some w) 0
  have hFwdAns : ∀ R w isDel ci? T pq' c',
      QBC Q (fwdAnswerC qep fig fs idHook R w isDel ci? T pq' c') d :=
    fun R w isDel ci? T pq' c' => by
      unfold fwdAnswerC
      refine qbc_bind_r (qbc_zoomB (QueryBounds.qb_fwd (PQ := PQ) d hQd hQi R c')) fun res => ?_
      rcases res with _ | (_ | ⟨t, i, pm⟩)
      · exact qbc_zoomB (QueryBounds.qb_onAnswer qep R w isDel ci? T pq' none)
      · exact qbc_zoomB (QueryBounds.qb_onAnswer qep R w isDel ci? T pq' (some .rejected))
      · exact qbc_bind0 (qbc_modify _) fun _ =>
          qbc_zoomB (QueryBounds.qb_onAnswer qep R w isDel ci? T pq' (some (.accepted t i pm)))
  have hFwdC : ∀ R w isDel ci? T pq' honestC c',
      QBC Q (fwdC P qep fig fs idHook R w isDel ci? T pq' honestC c') d :=
    fun R w isDel ci? T pq' honestC c' => by
      unfold fwdC
      refine qbc_bind0 qbc_get fun sC => ?_
      cases honestC with
      | none => exact hFwdAns R w isDel ci? T pq' c'
      | some c =>
        dsimp only
        refine qbc_ite ?_ (hFwdAns R w isDel ci? T pq' c')
        cases predictReceiveWithSnapshots fig fs P sC R w c c' with
        | none => exact qbc_bind0 (qbc_probe R c' 0) fun _ => qbc_pure _ d
        | some r =>
          unfold resyncC
          rcases r with _ | ⟨t, i, pm⟩
          · exact qbc_pure _ d
          · refine qbc_bind_r (qbc_liftQ (hQd R c)) fun res => ?_
            rcases res with _ | (_ | ⟨_, _, _⟩)
            · exact qbc_pure _ 0
            · exact qbc_pure _ 0
            · exact qbc_bind0 (qbc_modify _) fun _ =>
                qbc_zoomB (QueryBounds.qb_onAccept qep R w true t i pm.2 ci? T pq')
  have hRecv : ∀ R w isDel, QBC Q (simRecvC P encT decT qep fig fs idHook R w isDel) d :=
    fun R w isDel => by
      unfold simRecvC
      refine qbc_bind0 qbc_get fun sC => ?_; dsimp only
      repeat' refine qbc_ite (qbc_pure _ _) ?_
      cases (signalWireCodec P.codec).parse (w.take (w.length - 8)) with
      | none => exact qbc_pure _ d
      | some hp =>
        dsimp only; repeat' refine qbc_ite (qbc_pure _ _) ?_
        cases P.spqr.recv (sC.base.pq R) hp.1.pqRatchet with
        | error _ => exact qbc_pure _ d
        | ok ps =>
          dsimp only
          cases (sC.base.chains R).findIdx? (fun g => g.key == some hp.1.senderRatchetKey) with
          | some ci =>
            dsimp only; refine qbc_ite (qbc_pure _ _) ?_
            exact hFwdC R w isDel (some ci) hp.1.senderRatchetKey ps.1 _ _
          | none =>
            dsimp only; repeat' refine qbc_ite (qbc_pure _ _) ?_
            refine qbc_ite (qbc_bind0 (qbc_modify _) fun _ => ?_) ?_ <;>
            · refine qbc_ite (qbc_pure _ _) ?_
              cases decT hp.1.senderRatchetKey with
              | none => exact qbc_pure _ d
              | some _ =>
                refine qbc_ite ?_ (hFwdC R w isDel none hp.1.senderRatchetKey ps.1 _ _)
                unfold fwdEvictC
                refine qbc_bind0 qbc_get fun _ =>
                  qbc_ite (qbc_bind0 (qbc_probe R _ 0) fun _ => qbc_pure _ d)
                    (hFwdAns R w isDel none hp.1.senderRatchetKey ps.1 _)
  rintro ((((⟨R, m, r⟩ | ⟨R, m₀, m₁, r⟩) | ⟨R, w⟩) | ⟨R, w⟩) | R)
  · exact hGuard (hSend R m none r)
  · exact hGuard (hSend R m₀ (some m₁) r)
  · exact hGuard (hRecv R w true)
  · exact hGuard (hRecv R w false)
  · refine hGuard ?_; unfold simCorrC
    refine qbc_bind0 qbc_get fun _ => qbc_ite (qbc_pure _ _)
      (qbc_bind_r (qbc_liftQ (hQcorr R)) fun res => ?_)
    cases res with
    | none => exact qbc_pure none 0
    | some _ => exact qbc_bind0 (qbc_set _) fun _ => qbc_pure _ 0

end Helpers

public section

/-- `libsignalToModularSchemeSim` makes at most `q` Fig. 8 queries when `A` makes at most `q` queries. -/
theorem simC_queries_proof (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep q : ℕ) (A : LibAdv PQ PQC ℓ)
    (hq : SM.MakesAtMostQueries A q) :
    SM.MakesAtMostQueries (Refine.libsignalToModularSchemeSim P ℓ Dh encPt encT decT idOf lam qep A) q := by
  unfold SM.MakesAtMostQueries Refine.libsignalToModularSchemeSim runLibsignalToModularSchemeSim simRunCWith
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  let fs := lFS P.C P.codec ℓ encT idOf 25000
  refine QueryBounds.isQueryBoundP_congr (p := QueryBounds.QInr Pt ℓ) (by rintro (_ | _) <;> rfl) ?_
  rw [← Nat.zero_add q]
  refine isQueryBoundP_bind
    (QueryBounds.isQueryBoundP_liftProb (Pt := Pt) (ℓ := ℓ) QueryBounds.hQu_QInr ($ᵗ BitVec 256))
    fun pqrKey _ => ?_
  rw [StateT.run'_eq]
  refine (isQueryBoundP_map_iff _ _ _).mpr (IsQueryBoundP.simulateQ_run_of_step hq ?_ ?_ _)
  · rintro (n | o) hp sC
    · cases hp
    · exact qbc_step P Dh encT decT qep fig fs 1 QueryBounds.hQu_QInr
        (fun _ _ _ _ => Nat.zero_lt_one) (fun _ _ _ _ _ _ => Nat.zero_lt_one)
        (fun _ _ _ => Nat.zero_lt_one) (fun _ _ _ => Nat.zero_lt_one)
        (fun _ _ => Nat.zero_lt_one) o sC
  · rintro (n | o) hnp sC
    · exact qbc_liftQ (fun h => absurd h (QueryBounds.hQu_QInr n)) sC
    · exact absurd rfl hnp

/-- `libsignalToModularSchemeSim` issues `chall` queries with identical public message parts. -/
theorem simC_equalPub_proof (P : Params PQ PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → List (BitVec 8)) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (idOf : Party → IdentityKey) (lam : Pt) (qep : ℕ) (A : LibAdv PQ PQC ℓ) :
    SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1)
      (Refine.libsignalToModularSchemeSim P ℓ Dh encPt encT decT idOf lam qep A) := by
  unfold SM.EqualPubChalls Refine.libsignalToModularSchemeSim runLibsignalToModularSchemeSim simRunCWith
  let fig := lFig8 Dh encPt P.C P.codec ℓ encT idOf 25000 lam
  let fs := lFS P.C P.codec ℓ encT idOf 25000
  change IsQueryBoundP _ (QueryBounds.QEq Pt ℓ) 0
  rw [← Nat.zero_add 0]
  refine isQueryBoundP_bind
    (QueryBounds.isQueryBoundP_liftProb (Pt := Pt) (ℓ := ℓ) QueryBounds.hQu_QEq ($ᵗ BitVec 256))
    fun pqrKey _ => ?_
  rw [StateT.run'_eq]
  refine (isQueryBoundP_map_iff _ _ _).mpr (QueryBounds.isQueryBoundP_simulateQ_run_zero A ?_ _)
  rintro (n | o) sC
  · exact qbc_liftQ (fun h => absurd h (QueryBounds.hQu_QEq n)) sC
  · exact qbc_step P Dh encT decT qep fig fs 0 QueryBounds.hQu_QEq
      (fun _ _ _ h => nomatch h)
      (fun _ _ _ _ _ h => by simp [QueryBounds.QEq, SM.unequalPubChall] at h)
      (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (fun _ h => nomatch h) o sC

end

end CryptoGames.LibsignalSM.Proofs.Refinement
