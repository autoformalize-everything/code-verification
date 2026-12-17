/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SpkHop2A -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.SpkHop2Red -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Refinement.RecvCoins

public section

/-!
# Hops 1 and 3 of the Leaked-SPK Session Chain and Hop 2 Combiner

Identifies the `sessionSchemeFixedSpk` and `sessionSchemeU` games with the real `extractPRF`
branches of `spkLeakRed` and `spkLeakRedU`, and combines Hops 1–3 with the 9-hybrid Hop 2 chain.
-/

open OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E

open CryptoGames CryptoGames.SM CryptoGames.Ratchet CryptoGames.Ratchet.LibsignalInst
  CryptoGames.LibsignalSession CryptoGames.CKA CryptoGames.MACScheme CryptoGames.HKDF
  CryptoGames.HMAC CBC CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E.Relabel CryptoVerification.E2E.Relabel.GameEq

namespace SpkHop2

open CryptoGames.LibsignalSM.Proofs CryptoGames.LibsignalSM.Proofs.Refinement
open CryptoVerification.E2E.Relabel

set_option linter.unusedSectionVars false

variable {Pt : Type} [Zero Pt] [DecidableEq Pt] [SampleableType Pt]
variable {PQC : Type} [SampleableType PQC] {ℓ : ℕ}

private theorem mapSt_accept_of_patch_eq
    {rk0 : BitVec 256} {st : GameSt Bytes ℓ} {Q : Party} {st' : GhostState Bytes}
    (hpatch : patchPartySpk rk0 st' = st') (pos : SM.Pos) :
    (mapSt (patchPartySpk rk0) st).accept Q st' pos =
      mapSt (patchPartySpk rk0) (st.accept Q st' pos) := by
  conv_lhs => rw [← hpatch]
  exact mapSt_accept (patchPartySpk rk0) st Q st' pos

section SpkPureStep

variable (P : Params Bytes PQC) (hcodec : P.codec = protoSignalCodec)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (hX : X25519RealizesDh P.C Dh encPt encT) (hz : ∀ x, Dh.dh x 0 = 0)

include hcodec hX hz

theorem deliverSpk_pure_eq (rk0 ck0 s alice pqr : BitVec 256) (x : Party × Bytes)
    (st : GameSt Bytes ℓ) (hs : SpkStateInv P decT encT ck0 s alice pqr st) :
    (SM.deliverR (sessionSchemeU P ℓ) (configRefuseEarlyBobCorr decT encT) x).run
        (mapSt (patchPartySpk rk0) st) =
      Prod.map id (mapSt (patchPartySpk rk0)) <$>
        simulateQ (purePrfImpl P.C.F encPt rk0) ((deliverSpk P ℓ Dh encT decT s x).run st) := by
  rcases x with ⟨Q, c⟩
  unfold deliverSpk SM.deliverR configRefuseEarlyBobCorr configR1OnCurve configR1 SM.Config.h1
  simp only [StateT.run_bind, StateT.run_get, pure_bind, mapSt_win, mapSt_inTransit]
  cases hwin : st.win
  · cases htr : st.inTransit Q.other c with
    | none => simp
    | some r =>
      obtain ⟨hpos, horc⟩ := inTransit_spkStateInv hs htr
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, StateT.run_bind, stateT_lift_run,
        StateT.run_monadLift, bind_assoc, pure_bind, map_eq_bind_pure_comp, simulateQ_bind,
        simulateQ_purePrfImpl_liftM]
      refine bind_congr fun rc => ?_
      rw [simulateQ_purePrfImpl_receiveSpk hcodec hX hz hs Q horc rc]
      simp only [pure_bind, mapSt_st, mapSt_chall]
      cases hrec : (sessionSchemeU P ℓ).receive (patchPartySpk rk0 (st.st Q)) c rc with
      | none => simp
      | some v =>
        rcases v with ⟨st', t', i', m'⟩
        obtain ⟨hpatch, _, _⟩ := spkStateInv_accept_receive hs hrec r.pos (fun _ _ _ => hpos)
        simp [mapSt_accept_of_patch_eq hpatch r.pos]
  · simp

theorem deliverSpk_pure_preserve (rk0 ck0 s alice pqr : BitVec 256) (x : Party × Bytes)
    (st : GameSt Bytes ℓ) (hs : SpkStateInv P decT encT ck0 s alice pqr st) :
    ∀ z ∈ support (simulateQ (purePrfImpl P.C.F encPt rk0)
        ((deliverSpk P ℓ Dh encT decT s x).run st)),
      SpkStateInv P decT encT ck0 s alice pqr z.2 := by
  rcases x with ⟨Q, c⟩; intro z hzs
  unfold deliverSpk at hzs; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hzs
  cases hwin : st.win
  · simp only [hwin, Bool.false_eq_true, ↓reduceIte] at hzs
    cases htr : st.inTransit Q.other c with
    | none => simp [htr, StateT.run_pure] at hzs; exact hzs ▸ hs
    | some r =>
      obtain ⟨hpos, horc⟩ := inTransit_spkStateInv hs htr
      simp only [htr, StateT.run_bind, stateT_lift_run, bind_assoc, pure_bind,
        simulateQ_bind, simulateQ_purePrfImpl_liftM] at hzs
      rw [MonadAttach.mem_support_bind] at hzs; rcases hzs with ⟨rc, _, hzs⟩
      rw [simulateQ_purePrfImpl_receiveSpk hcodec hX hz hs Q horc rc, pure_bind] at hzs
      cases hrec : (sessionSchemeU P ℓ).receive (patchPartySpk rk0 (st.st Q)) c rc with
      | none => simp [hrec, StateT.run_pure] at hzs; exact hzs ▸ hs
      | some v =>
        rcases v with ⟨st', t', i', m'⟩; simp [hrec, StateT.run_set] at hzs; subst hzs
        exact (spkStateInv_accept_receive hs hrec r.pos (fun _ _ _ => hpos)).2.2
  · simp [hwin, StateT.run_pure] at hzs; exact hzs ▸ hs

theorem injectSpk_pure_eq (qep : ℕ) (rk0 ck0 s alice pqr : BitVec 256) (x : Party × Bytes)
    (st : GameSt Bytes ℓ) (hs : SpkStateInv P decT encT ck0 s alice pqr st) :
    (SM.injectR (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT) x).run
        (mapSt (patchPartySpk rk0) st) =
      Prod.map id (mapSt (patchPartySpk rk0)) <$>
        simulateQ (purePrfImpl P.C.F encPt rk0) ((injectSpk P ℓ Dh encT decT qep s x).run st) := by
  rcases x with ⟨Q, c⟩
  unfold injectSpk SM.injectR configRefuseEarlyBobCorr configR1OnCurve configR1 SM.Config.h1
  simp only [StateT.run_bind, StateT.run_get, pure_bind, mapSt_win, mapSt_inTransit, mapSt_safeInj]
  by_cases hcond : (st.win || (st.inTransit Q.other c).isSome || !st.safeInj 3 ||
      !ratchetKeyAdmissible protoSignalCodec decT encT c) = true
  · simp [hcond]
  · have horc : ratchetKeyAdmissible protoSignalCodec decT encT c = true := by
      revert hcond; cases ratchetKeyAdmissible protoSignalCodec decT encT c <;> simp
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_run,
      StateT.run_monadLift, bind_assoc, pure_bind, map_eq_bind_pure_comp, simulateQ_bind,
      simulateQ_purePrfImpl_liftM]
    refine bind_congr fun rc => ?_
    rw [simulateQ_purePrfImpl_receiveSpk hcodec hX hz hs Q horc rc]
    simp only [pure_bind, mapSt_st]
    cases hrec : (sessionSchemeU P ℓ).receive (patchPartySpk rk0 (st.st Q)) c rc with
    | none => simp
    | some v =>
      rcases v with ⟨st', t', i', m'⟩
      obtain ⟨hpatch, _, _⟩ := spkStateInv_accept_receive hs hrec ⟨Q.other, t', i'⟩ (fun _ _ ht1 => by dsimp; omega)
      dsimp only; by_cases hqep : qep + 1 < t'
      · simp [hqep]
      · simp only [hqep, ↓reduceIte, mapSt_trivial]
        by_cases htriv : st.trivial 3 ⟨Q.other, t', i'⟩ = true
        · simp [htriv, mapSt_accept_of_patch_eq hpatch ⟨Q.other, t', i'⟩]
        · simp [htriv, mapSt]

theorem injectSpk_pure_preserve (qep : ℕ) (rk0 ck0 s alice pqr : BitVec 256) (x : Party × Bytes)
    (st : GameSt Bytes ℓ) (hs : SpkStateInv P decT encT ck0 s alice pqr st) :
    ∀ z ∈ support (simulateQ (purePrfImpl P.C.F encPt rk0)
        ((injectSpk P ℓ Dh encT decT qep s x).run st)),
      SpkStateInv P decT encT ck0 s alice pqr z.2 := by
  rcases x with ⟨Q, c⟩; intro z hzs
  unfold injectSpk at hzs; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hzs
  by_cases hcond : (st.win || (st.inTransit Q.other c).isSome || !st.safeInj 3 ||
      !ratchetKeyAdmissible protoSignalCodec decT encT c) = true
  · simp [hcond, StateT.run_pure] at hzs; exact hzs ▸ hs
  · have horc : ratchetKeyAdmissible protoSignalCodec decT encT c = true := by
      revert hcond; cases ratchetKeyAdmissible protoSignalCodec decT encT c <;> simp
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, stateT_lift_run,
      bind_assoc, pure_bind, simulateQ_bind, simulateQ_purePrfImpl_liftM] at hzs
    rw [MonadAttach.mem_support_bind] at hzs; rcases hzs with ⟨rc, _, hzs⟩
    rw [simulateQ_purePrfImpl_receiveSpk hcodec hX hz hs Q horc rc, pure_bind] at hzs
    cases hrec : (sessionSchemeU P ℓ).receive (patchPartySpk rk0 (st.st Q)) c rc with
    | none => simp [hrec, StateT.run_pure] at hzs; exact hzs ▸ hs
    | some v =>
      rcases v with ⟨st', t', i', m'⟩; simp only [hrec] at hzs
      split at hzs
      · simp [StateT.run_pure] at hzs; exact hzs ▸ hs
      · split at hzs
        · simp [StateT.run_set] at hzs; subst hzs
          exact (spkStateInv_accept_receive hs hrec ⟨Q.other, t', i'⟩ (fun _ _ ht1 => by dsimp; omega)).2.2
        · simp [StateT.run_set] at hzs; subst hzs; exact spkStateInv_with_win hs true

end SpkPureStep

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem corrR_spk_eq (P : Params Bytes PQC)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (rk0 ck0 s alice pqr : BitVec 256) (Q : Party) (st : GameSt Bytes ℓ)
    (hs : SpkStateInv P decT encT ck0 s alice pqr st) :
    (SM.corrR (configRefuseEarlyBobCorr decT encT) Q).run (mapSt (patchPartySpk rk0) st) =
      Prod.map id (mapSt (patchPartySpk rk0)) <$>
        (SM.corrR (configRefuseEarlyBobCorr decT encT) Q).run st := by
  unfold SM.corrR configRefuseEarlyBobCorr configR1OnCurve configR1
  simp only [StateT.run_bind, StateT.run_get, pure_bind, mapSt_win, mapSt_corrAllowed,
    mapSt_inWindow, mapSt_noSpkCorr, mapSt_noCorrB0, mapSt_noCorrBWin, Bool.true_and]
  by_cases hcond : (st.win || !st.corrAllowed Q || inWindow st Q ||
      !(noAliceCorrWhileAliceBelowEpoch10 st Q && noBobCorrInEpoch0 st Q && noBobCorrWhileAliceBelowEpoch10 st Q)) = true
  · simp only [hcond, ↓reduceIte]; simp
  · have hok : noBobSendInEpoch0 st Q = true := by
      change noBobCorrInEpoch0 st Q = true; revert hcond; cases noBobCorrInEpoch0 st Q <;> simp
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    simp [mapSt_afterCorr, (patchPartySpk_st_of_noBobEpoch0 hs rk0 Q hok).1]

omit [Zero Pt] [DecidableEq Pt] [SampleableType Pt] in
theorem corrR_spk_preserve (P : Params Bytes PQC)
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (ck0 s alice pqr : BitVec 256) (Q : Party) (st : GameSt Bytes ℓ)
    (hs : SpkStateInv P decT encT ck0 s alice pqr st) :
    ∀ z ∈ support ((SM.corrR (configRefuseEarlyBobCorr decT encT) Q).run st),
      SpkStateInv P decT encT ck0 s alice pqr z.2 := by
  intro z hz; unfold SM.corrR at hz; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hz
  split at hz
  · simp [StateT.run_pure] at hz; exact hz ▸ hs
  · simp [StateT.run_set] at hz; subst hz; exact spkStateInv_afterCorr hs Q

private def spkPureStep (P : Params Bytes PQC) (ℓ : ℕ)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep : ℕ) (rk0 s : BitVec 256) :
    QueryImpl (unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes)
      (StateT (GameSt Bytes ℓ) ProbComp) :=
  fun q st => simulateQ (purePrfImpl P.C.F encPt rk0)
    ((spkOracleImpl P ℓ Dh encT decT qep s q).run st)

private theorem spkPureStep_run {P : Params Bytes PQC} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}
    {qep : ℕ} {rk0 s : BitVec 256}
    (q : (unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes).Domain) (st : GameSt Bytes ℓ) :
    (spkPureStep P ℓ Dh encPt encT decT qep rk0 s q).run st =
      simulateQ (purePrfImpl P.C.F encPt rk0) ((spkOracleImpl P ℓ Dh encT decT qep s q).run st) := rfl

private theorem simulateQ_mapSt_run_eq {ι : Type}
    {ospec : OracleSpec.{0, 0} ι} {S₁ S₂ α : Type}
    (impl₁ : QueryImpl ospec (StateT S₁ ProbComp))
    (impl₂ : QueryImpl ospec (StateT S₂ ProbComp))
    (f : S₁ → S₂) (inv : S₁ → Prop)
    (heq : ∀ t s, inv s → (impl₂ t).run (f s) = Prod.map id f <$> (impl₁ t).run s)
    (hstep : ∀ t s, inv s → ∀ z ∈ support ((impl₁ t).run s), inv z.2)
    (oa : OracleComp ospec α) (s : S₁) (hs : inv s) :
    (simulateQ impl₂ oa).run (f s) = Prod.map id f <$> (simulateQ impl₁ oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind]
    rw [heq t s hs, bind_map_left, map_eq_bind_pure_comp, bind_assoc]
    refine bind_congr_of_support _ _ _ fun z hz => ?_
    dsimp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id_eq]
    rw [ih z.1 z.2 (hstep t s hs z hz), map_eq_bind_pure_comp]

/-! ## Hops 1 and 3 -/

theorem sample_prod_bind {α β γ : Type} [SampleableType α] [SampleableType β]
    (f : α × β → ProbComp γ) :
    (($ᵗ (α × β) : ProbComp (α × β)) >>= f) =
      (($ᵗ α : ProbComp α) >>= fun a => ($ᵗ β : ProbComp β) >>= fun b => f (a, b)) := by
  change (Prod.mk <$> ($ᵗ α : ProbComp α) <*> ($ᵗ β : ProbComp β)) >>= f = _
  simp only [seq_eq_bind_map, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]

theorem evalDist_sample_keyU_swap (G : Bool → KeyU → ProbComp Bool) :
    𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => ($ᵗ KeyU : ProbComp KeyU) >>= fun k => G b k] =
      𝒟[($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun rk0 =>
        ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun s =>
        ($ᵗ Bool : ProbComp Bool) >>= fun b =>
        ($ᵗ (BitVec 256) : ProbComp (BitVec 256)) >>= fun ck0 =>
        ($ᵗ (BitVec 256 × BitVec 256) : ProbComp (BitVec 256 × BitVec 256)) >>= fun rest =>
          G b ((rk0, ck0), s, rest)] := by
  unfold KeyU; simp only [sample_prod_bind]
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ Bool) ($ᵗ (BitVec 256))]
  refine evalDist_bind_congr ($ᵗ (BitVec 256)) _ _ fun _ => ?_
  rw [← OracleComp.evalDist_bind_bind_swap ($ᵗ Bool) ($ᵗ (BitVec 256))]
  refine evalDist_bind_congr ($ᵗ Bool) _ _ fun _ =>
    OracleComp.evalDist_bind_bind_swap ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) _

section SpkHops13

variable (P : Params Bytes PQC) (hcodec : P.codec = protoSignalCodec) (hL : LengthsOk P ℓ)
  (Dh : DHFun (BitVec 256) Pt) (hDh : Dh.Commutes) (encPt : Pt → Bytes)
  (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
  (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
  (hz : ∀ x, Dh.dh x 0 = 0) (qep : ℕ)

include hcodec hL hDh hX hdec hz

private theorem simulateQ_purePrfImpl_spkLeakRed (rk0 s : BitVec 256)
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) :
    simulateQ (purePrfImpl P.C.F encPt rk0) (spkLeakRed P Dh encPt encT decT qep s A) =
      (do
        let b ← ($ᵗ Bool : ProbComp Bool)
        let ck0 ← ($ᵗ (BitVec 256) : ProbComp (BitVec 256))
        let rest ← ($ᵗ (BitVec 256 × BitVec 256) : ProbComp (BitVec 256 × BitVec 256))
        let (b', finalSt) ←
          (simulateQ (fullImpl (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT)) A).run
            (SM.initState (sessionSchemeFixedSpk P ℓ s).sendPart ((rk0, ck0), rest) b)
        return (b == b' || finalSt.win)) := by
  unfold spkLeakRed
  simp only [simulateQ_bind, simulateQ_purePrfImpl_liftM]
  refine bind_congr fun b => bind_congr fun ck0 => bind_congr fun rest => ?_
  rw [simulateQ_purePrfImpl_initAOracle P Dh hDh encPt encT hX rk0 ck0 s rest.1 rest.2,
    pure_bind, simulateQ_run_stateT]
  set initSt0 : GameSt Bytes ℓ :=
    { st := fun | .A => P.initA ⟨rk0, ck0, s, rest.1, rest.2⟩
                | .B => P.initB ⟨0, ck0, s, rest.1, rest.2⟩, b := b }
  have hinit : SM.initState (sessionSchemeFixedSpk P ℓ s).sendPart ((rk0, ck0), rest) b =
      mapSt (patchPartySpk rk0) initSt0 := by
    simp only [initSt0, SM.initState, SMSchemeR.sendPart, sessionSchemeFixedSpk, initKeysOfSampled,
      mapSt, SM.GameState.mk.injEq, and_true]
    funext Q; cases Q
    · exact (patchPartySpk_initA P rk0 ck0 s rest.1 rest.2).symm
    · exact (patchPartySpk_initB P rk0 ck0 s rest.1 rest.2).symm
  set step := spkPureStep P ℓ Dh encPt encT decT qep rk0 s
  have hunif : ∀ u (st : GameSt Bytes ℓ), (step (.inl u)).run st =
      ((liftM (OracleSpec.query (spec := unifSpec) u) : ProbComp _) >>= fun x => pure (x, st)) := by
    intro u st
    simp only [step, spkPureStep_run, spkOracleImpl, stateT_lift_run, simulateQ_bind,
      simulateQ_oracleSpec_query, purePrfImpl, simulateQ_pure]; rfl
  rw [hinit, simulateQ_mapSt_run_eq step
      (fullImpl (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT))
      (mapSt (patchPartySpk rk0)) (SpkStateInv P decT encT ck0 s rest.1 rest.2)
      (fun q st hs => by
        rcases q with u | ((((x | x) | x) | x) | Q)
        · rw [hunif]; simp [fullImpl, QueryImpl.add_apply, map_eq_bind_pure_comp, bind_assoc]
        · simp only [step, spkPureStep_run, spkOracleImpl, simulateQ_purePrfImpl_liftSpkGameM,
            fullImpl, QueryImpl.add_apply, SM.oracleImplR]
          exact transmitR_spk_eq hcodec hL hX hdec x hs
        · simp only [step, spkPureStep_run, spkOracleImpl, simulateQ_purePrfImpl_liftSpkGameM,
            fullImpl, QueryImpl.add_apply, SM.oracleImplR]
          exact challR_spk_eq hcodec hL hX hdec x hs
        · exact deliverSpk_pure_eq P hcodec Dh encPt encT decT hX hz rk0 ck0 s rest.1 rest.2 x st hs
        · exact injectSpk_pure_eq P hcodec Dh encPt encT decT hX hz qep rk0 ck0 s rest.1 rest.2 x st hs
        · simp only [step, spkPureStep_run, spkOracleImpl, simulateQ_purePrfImpl_liftSpkGameM,
            fullImpl, QueryImpl.add_apply, SM.oracleImplR]
          exact corrR_spk_eq P decT encT rk0 ck0 s rest.1 rest.2 Q st hs)
      (fun q st hs => by
        rcases q with u | ((((x | x) | x) | x) | Q)
        · intro z hz; rw [hunif, MonadAttach.mem_support_bind] at hz
          rcases hz with ⟨_, _, hzx⟩; simp at hzx; exact hzx ▸ hs
        · rw [spkPureStep_run, spkOracleImpl, simulateQ_purePrfImpl_liftSpkGameM]
          exact transmitR_spk_preserve P hcodec hL Dh encPt encT decT hX hdec qep rk0 ck0 s rest.1 rest.2 x st hs
        · rw [spkPureStep_run, spkOracleImpl, simulateQ_purePrfImpl_liftSpkGameM]
          exact challR_spk_preserve P hcodec hL Dh encPt encT decT hX hdec qep rk0 ck0 s rest.1 rest.2 x st hs
        · exact deliverSpk_pure_preserve P hcodec Dh encPt encT decT hX hz rk0 ck0 s rest.1 rest.2 x st hs
        · exact injectSpk_pure_preserve P hcodec Dh encPt encT decT hX hz qep rk0 ck0 s rest.1 rest.2 x st hs
        · rw [spkPureStep_run, spkOracleImpl, simulateQ_purePrfImpl_liftSpkGameM]
          exact corrR_spk_preserve P decT encT ck0 s rest.1 rest.2 Q st hs)
      A initSt0 (spkStateInv_init P decT encT rk0 ck0 s rest.1 rest.2 b)]
  simp only [simulateQ_pure, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply,
    pure_bind, Prod.map_fst, Prod.map_snd, id_eq, mapSt_win]
  rfl

/-- `SM.gameR` for `sessionSchemeFixedSpk` has the same distribution as the real `extractPRF` branch on `spkLeakRed`. -/
theorem evalDist_gameR_sessionSchemeSpk_eq_branch_false (s : BitVec 256)
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) :
    𝒟[SM.gameR (sessionSchemeFixedSpk P ℓ s) 3 qep (configRefuseEarlyBobCorr decT encT) A] =
      𝒟[MACScheme.branch (extractPRF P.C.F encPt) false
        (spkLeakRed P Dh encPt encT decT qep s A)] := by
  have horacle :
      SM.oracleImplR (sessionSchemeFixedSpk P ℓ s) 3 qep (configRefuseEarlyBobCorr decT encT) =
        SM.oracleImplR (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT) := rfl
  unfold MACScheme.branch SM.gameR SM.runR
  simp only [horacle,
    simulateQ_prf_false_run' P.C.F encPt _ (spkLeakRed P Dh encPt encT decT qep s A),
    simulateQ_purePrfImpl_spkLeakRed P hcodec hL Dh hDh encPt encT decT hX hdec hz qep _ s A, bind_assoc]
  rw [OracleComp.evalDist_bind_bind_swap ($ᵗ (BitVec 256)) ($ᵗ Bool)]
  refine evalDist_bind_congr ($ᵗ Bool) _ _ fun _ => ?_
  change 𝒟[($ᵗ ((BitVec 256 × BitVec 256) × (BitVec 256 × BitVec 256)) : ProbComp _) >>= _] = _
  rw [sample_prod_bind]; simp only [sample_prod_bind]

/-- `SM.gameR` for `sessionSchemeU` has the same distribution as the real `extractPRF` branch on `spkLeakRedU spkLeakRed`. -/
theorem evalDist_gameR_sessionSchemeU_eq_branch_false_spkLeakRedU
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) :
    𝒟[SM.gameR (sessionSchemeU P ℓ) 3 qep (configRefuseEarlyBobCorr decT encT) A] =
      𝒟[MACScheme.branch (extractPRF P.C.F encPt) false
        (spkLeakRedU spkLeakRed P Dh encPt encT decT qep A)] := by
  have hinit : ∀ (rk0 ck0 s : BitVec 256) (rest : BitVec 256 × BitVec 256) (b : Bool),
      SM.initState (sessionSchemeFixedSpk P ℓ s).sendPart ((rk0, ck0), rest) b =
        SM.initState (sessionSchemeU P ℓ).sendPart ((rk0, ck0), s, rest) b :=
    fun _ _ _ _ _ => rfl
  unfold MACScheme.branch
  simp only [simulateQ_prf_false_run' P.C.F encPt]
  unfold spkLeakRedU SM.gameR SM.runR
  simp only [simulateQ_bind, simulateQ_purePrfImpl_liftM,
    simulateQ_purePrfImpl_spkLeakRed P hcodec hL Dh hDh encPt encT decT hX hdec hz qep, hinit, bind_assoc]
  exact evalDist_sample_keyU_swap _

end SpkHops13

/-! ## Hop 2 hybrid reductions -/

section Hop2RedK

omit [SampleableType Pt]

/-- Per-step collision supremum in `hop2CreateCollTerm`. -/
@[expose] noncomputable def hop2CreateCollUnit (Dh : DHFun (BitVec 256) Pt) : ℝ≥0∞ :=
  ⨆ (T : Pt) (Q : Pt),
    if Q = 0 then 0 else 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256))] {r | Dh.dh r T = Q}

theorem hop2CreateCollTerm_eq_mul (Dh : DHFun (BitVec 256) Pt) (q : ℕ) :
    hop2CreateCollTerm Dh q =
      ((spkSwapHybridCount - 1 : ℕ) : ℝ≥0∞) * (((6 * q : ℕ) : ℝ≥0∞) * hop2CreateCollUnit Dh) :=
  mul_assoc _ _ _

theorem hop2Deliver_chall_fst_irrel
    (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (s : BitVec 256) (k : ℕ) (r₁ r₂ : Ratchet.RootKey)
    (c : BitVec 256)
    (step : Pt → Hop2Comp Pt (BitVec 256)) :
    hop2Deliver (ℓ := ℓ) P Dh encT decT s ⟨k, (r₁, c), step⟩ =
      hop2Deliver (ℓ := ℓ) P Dh encT decT s ⟨k, (r₂, c), step⟩ := by
  funext y; unfold hop2Deliver hop2Recv hop2DH; rfl

theorem hop2Inject_chall_fst_irrel
    (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (s : BitVec 256) (k : ℕ) (r₁ r₂ : Ratchet.RootKey)
    (c : BitVec 256) (step : Pt → Hop2Comp Pt (BitVec 256)) :
    hop2Inject (ℓ := ℓ) P Dh encT decT qep s ⟨k, (r₁, c), step⟩ =
      hop2Inject (ℓ := ℓ) P Dh encT decT qep s ⟨k, (r₂, c), step⟩ := by
  funext y; unfold hop2Inject hop2Recv hop2DH; rfl

omit [Zero Pt] [DecidableEq Pt] in
private theorem simulateQ_stateT_lift_run {σ α : Type}
    (impl : QueryImpl (unifSpec + prfSpec Pt (BitVec 256)) ProbComp)
    (m : Hop2Comp Pt α) (st : σ) :
    simulateQ impl ((StateT.lift m : StateT σ (Hop2Comp Pt) α).run st) =
      (simulateQ impl m >>= fun a => pure (a, st)) := by
  simp [StateT.lift, StateT.run]

private theorem simulateQ_hop2Recv_step_congr
    {impl : QueryImpl (unifSpec + prfSpec Pt (BitVec 256)) ProbComp}
    {P : Params Bytes PQC} {Dh : DHFun (BitVec 256) Pt} {encT : Pt → PublicKey}
    {decT : PublicKey → Option Pt} {k : ℕ} {chall : Ratchet.RootKey × BitVec 256}
    {step₁ step₂ : Pt → Hop2Comp Pt (BitVec 256)}
    (hstep : ∀ I, simulateQ impl (step₁ I) = simulateQ impl (step₂ I))
    (g : GhostState Bytes) (c : Bytes) (rc : BitVec 256)
    (st : GameSt Bytes ℓ × Hop2Aux Pt) :
    simulateQ impl ((hop2Recv (ℓ := ℓ) P Dh encT decT ⟨k, chall, step₁⟩ g c rc).run st) =
      simulateQ impl ((hop2Recv (ℓ := ℓ) P Dh encT decT ⟨k, chall, step₂⟩ g c rc).run st) := by
  unfold hop2Recv
  cases SignalMessage.tryFrom P.codec c with
  | error _ => rfl
  | ok msg =>
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases st.2.idx g.party with
    | none => rfl
    | some t =>
      dsimp only; split
      · unfold hop2DH
        cases decT msg.senderRatchetKey with
        | none => rfl
        | some T =>
          dsimp only; split
          · rfl
          · cases g.session.senderChain with
            | none => rfl
            | some sc =>
              simp only [StateT.run_bind, simulateQ_bind]
              have hrh : simulateQ impl ((hop2RecvHalf (ℓ := ℓ) P ⟨k, chall, step₁⟩ (some t)
                    g.session.rootKey msg.senderRatchetKey sc.ratchetKey.privateKey
                    (Dh.dh (st.2.coins g.party) T)).run st) =
                  simulateQ impl ((hop2RecvHalf (ℓ := ℓ) P ⟨k, chall, step₂⟩ (some t)
                    g.session.rootKey msg.senderRatchetKey sc.ratchetKey.privateKey
                    (Dh.dh (st.2.coins g.party) T)).run st) := by
                unfold hop2RecvHalf; dsimp only
                split_ifs <;> simp [hstep]
              rw [hrh]
              refine bind_congr fun ⟨o1, st1⟩ => ?_
              cases o1 with
              | none => rfl
              | some v1 =>
                rcases v1 with ⟨idx1, rkM, ckR⟩
                simp only [StateT.run_bind, simulateQ_bind, simulateQ_stateT_lift_run]
                congr 1; unfold hop2SendHalf
                cases idx1 with
                | none => rfl
                | some j => dsimp only; split_ifs <;> simp [hstep]
      · rfl

theorem simulateQ_hop2Deliver_step_congr
    (impl : QueryImpl (unifSpec + prfSpec Pt (BitVec 256)) ProbComp)
    (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (s : BitVec 256) (k : ℕ) (chall : Ratchet.RootKey × BitVec 256)
    (step₁ step₂ : Pt → Hop2Comp Pt (BitVec 256))
    (hstep : ∀ I, simulateQ impl (step₁ I) = simulateQ impl (step₂ I))
    (y : Party × Bytes)
    (st : GameSt Bytes ℓ × Hop2Aux Pt) :
    simulateQ impl ((hop2Deliver (ℓ := ℓ) P Dh encT decT s ⟨k, chall, step₁⟩ y).run st) =
      simulateQ impl ((hop2Deliver (ℓ := ℓ) P Dh encT decT s ⟨k, chall, step₂⟩ y).run st) := by
  rcases y with ⟨Q, c⟩
  unfold hop2Deliver; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · rfl
  · cases st.1.inTransit Q.other c with
    | none => rfl
    | some _ =>
      simp only [StateT.run_bind, simulateQ_bind, simulateQ_stateT_lift_run, bind_assoc, pure_bind]
      exact bind_congr fun rc => by rw [simulateQ_hop2Recv_step_congr hstep (st.1.st Q) c rc st]

theorem simulateQ_hop2Inject_step_congr
    (impl : QueryImpl (unifSpec + prfSpec Pt (BitVec 256)) ProbComp)
    (P : Params Bytes PQC) (Dh : DHFun (BitVec 256) Pt) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (qep : ℕ) (s : BitVec 256) (k : ℕ)
    (chall : Ratchet.RootKey × BitVec 256)
    (step₁ step₂ : Pt → Hop2Comp Pt (BitVec 256))
    (hstep : ∀ I, simulateQ impl (step₁ I) = simulateQ impl (step₂ I))
    (y : Party × Bytes)
    (st : GameSt Bytes ℓ × Hop2Aux Pt) :
    simulateQ impl ((hop2Inject (ℓ := ℓ) P Dh encT decT qep s ⟨k, chall, step₁⟩ y).run st) =
      simulateQ impl ((hop2Inject (ℓ := ℓ) P Dh encT decT qep s ⟨k, chall, step₂⟩ y).run st) := by
  rcases y with ⟨Q, c⟩
  unfold hop2Inject; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split
  · rfl
  · simp only [StateT.run_bind, simulateQ_bind, simulateQ_stateT_lift_run, bind_assoc, pure_bind]
    exact bind_congr fun rc => by rw [simulateQ_hop2Recv_step_congr hstep (st.1.st Q) c rc st]

omit [Zero Pt] [DecidableEq Pt] in
theorem purePrfImpl_eq_add (F : ShaCompress) (encPt : Pt → Bytes) (rk0 : BitVec 256) :
    purePrfImpl F encPt rk0 =
      QueryImpl.ofLift unifSpec ProbComp +
        (fun I => pure ((extractPRF F encPt).tag rk0 I) :
          QueryImpl (prfSpec Pt (BitVec 256)) ProbComp) := by
  funext t; cases t <;> rfl

theorem uniform_prod (α β : Type) [SampleableType α] [SampleableType β] :
    ($ᵗ (α × β) : ProbComp (α × β)) =
      (do let a ← $ᵗ α; let b ← $ᵗ β; pure (a, b)) := by
  simp only [uniformSample, SampleableType.selectElem, seq_eq_bind_map, map_eq_bind_pure_comp,
    bind_assoc, pure_bind, Function.comp_apply]
  rfl

theorem evalDist_hop2PrgRedK_ideal_eq_hop2PrfRedK_false
    (P : Params Bytes PQC) (ℓ : ℕ) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (qep : ℕ) (s : BitVec 256) (k : ℕ)
    (A : SM.Adversary (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) :
    𝒟[PRGScheme.prgIdealExperiment (hop2PrgRedK P ℓ Dh encPt encT decT qep s k A)] =
      𝒟[(extractPRF P.C.F encPt).branch false (hop2PrfRedK P ℓ Dh encT decT qep s k A)] := by
  unfold PRGScheme.prgIdealExperiment MACScheme.branch
  rw [uniform_prod Ratchet.RootKey (BitVec 256), bind_assoc]
  refine evalDist_bind_congr ($ᵗ Ratchet.RootKey) _ _ fun rk => ?_
  simp only [bind_assoc, pure_bind, simulateQ_prf_false_run' P.C.F encPt rk]
  set pImpl := purePrfImpl P.C.F encPt rk
  have hpure : simulateQ pImpl (hop2PrfRedK P ℓ Dh encT decT qep s k A) =
      (do
        let _r ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
        let ck ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
        hop2PrgRedK P ℓ Dh encPt encT decT qep s k A (rk, ck)) := by
    unfold hop2PrfRedK hop2Unif
    simp only [simulateQ_bind, pImpl, simulateQ_purePrfImpl_liftM]
    refine bind_congr fun r => bind_congr fun ck => ?_
    unfold hop2PrgRedK hop2Game; dsimp only
    let impl₁ := hop2Impl (ℓ := ℓ) P Dh encT decT qep s ⟨k, (rk, ck), evalQuery⟩
    let impl₂ := hop2Impl (ℓ := ℓ) P Dh encT decT qep s
      ⟨k, (rk, ck), fun I => pure ((extractPRF P.C.F encPt).tag rk I)⟩
    have himpl_irrel : hop2Impl (ℓ := ℓ) P Dh encT decT qep s ⟨k, (r, ck), evalQuery⟩ = impl₁ := by
      funext q; rcases q with _ | ((((_ | _) | y) | y) | _)
      · rfl
      · rfl
      · rfl
      · exact congrFun (hop2Deliver_chall_fst_irrel P Dh encT decT s k r rk ck _) y
      · exact congrFun (hop2Inject_chall_fst_irrel P Dh encT decT qep s k r rk ck _) y
      · rfl
    rw [himpl_irrel, ← purePrfImpl_eq_add P.C.F encPt rk]
    simp only [simulateQ_bind]
    refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
      bind_congr fun _ => bind_congr fun _ => ?_
    have hcomp : ∀ {α : Type}
        (comp : OracleComp (unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes) α) st,
        simulateQ pImpl ((simulateQ impl₁ comp).run st) =
          simulateQ pImpl ((simulateQ impl₂ comp).run st) := by
      intro α comp st
      induction comp using OracleComp.inductionOn generalizing st with
      | pure _ => rfl
      | query_bind q _ ih =>
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
          id_map, StateT.run_bind]
        have hq : simulateQ pImpl ((impl₁ q).run st) = simulateQ pImpl ((impl₂ q).run st) := by
          have hs := simulateQ_purePrfImpl_evalQuery P.C.F encPt rk
          rcases q with _ | ((((_ | _) | y) | y) | _)
          · rfl
          · rfl
          · rfl
          · exact simulateQ_hop2Deliver_step_congr pImpl P Dh encT decT s k (rk, ck) _ _ hs y st
          · exact simulateQ_hop2Inject_step_congr pImpl P Dh encT decT qep s k (rk, ck) _ _ hs y st
          · rfl
        rw [hq]; exact bind_congr fun x => ih x.1 x.2
    rw [hcomp A]
  rw [hpure, OracleComp.evalDist_bind_const ($ᵗ BitVec 256)]

theorem prgReal_true_le {Seed Out : Type} [SampleableType Seed] [SampleableType Out]
    (G : PRGScheme Seed Out) (B : PRGScheme.PRGAdversary Out) :
    𝒟[G.prgRealExperiment B] {true} ≤
      G.prgAdvantage B + 𝒟[PRGScheme.prgIdealExperiment B] {true} := by
  unfold PRGScheme.prgAdvantage MeasureTheory.Measure.boolDist ENNReal.absDiff
  exact le_trans le_tsub_add (add_le_add le_self_add le_rfl)

theorem prfBranch_false_true_le {Key Input Tag : Type} [SampleableType Key]
    [DecidableEq Input] [SampleableType Tag]
    (mac : MACScheme Key Input Tag) (A : MACScheme.PRFAdversary Input Tag) :
    𝒟[mac.branch false A] {true} ≤
      mac.prfAdvantage A + 𝒟[mac.branch true A] {true} := by
  rw [MACScheme.prfAdvantage_eq_boolDist]
  unfold MeasureTheory.Measure.boolDist ENNReal.absDiff
  exact le_trans le_tsub_add (add_le_add le_add_self le_rfl)

end Hop2RedK

end SpkHop2

end CryptoVerification.E2E
