/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.ReductionsKeyIndSigKem -- proof-setup: allow-public-import
public import Computational.Specifications.Pqxdh.Bound
public import Computational.Proofs.SpecLemmas.Pqxdh.Security.BoundProofDefs
import Computational.Proofs.SpecLemmas.SignalPqxdh.Assumptions
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game
public import Computational.Specifications.Assumptions.KemCorrect
import VCVio.CryptoFoundations.SecExp.Measure

/-!
# PQXDH Hybrid Predicates and Collision Bounds

Defines real-valued `boolBias` / `boolDist` inequalities, per-sample X25519 and Kyber-1024
fixed-key collision constants, and bad-event predicates / receiver schedules for `KeyInd` and `Auth`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec ENNReal MeasureTheory BigOperators

namespace SignalPqxdh.Security

open SignalPqxdh

theorem boolBias_le_add_two_mul_boolDist (μ ν : Measure Bool)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ.boolBias ≤ ν.boolBias + 2 * μ.boolDist ν := by
  rw [Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure μ,
    Measure.boolBias_eq_two_mul_absDiff_half_of_isProbabilityMeasure ν, Measure.boolDist]
  calc 2 * ENNReal.absDiff (μ {true}) (1 / 2)
      ≤ 2 * (ENNReal.absDiff (μ {true}) (ν {true}) + ENNReal.absDiff (ν {true}) (1 / 2)) := by
        gcongr; exact ENNReal.absDiff_triangle _ _ _
    _ = _ := by ring

theorem boolBias_toReal_le_add_two_mul_abs_sub (E₁ E₂ : ProbComp Bool) :
    (𝒟[E₁].boolBias).toReal ≤
      (𝒟[E₂].boolBias).toReal + 2 * |(𝒟[E₁] {true}).toReal - (𝒟[E₂] {true}).toReal| := by
  have hfin2 := Measure.boolBias_ne_top 𝒟[E₂]
  have hfin_mul : (2 : ℝ≥0∞) * 𝒟[E₁].boolDist 𝒟[E₂] ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (Measure.boolDist_ne_top 𝒟[E₁] 𝒟[E₂])
  have hreal := (ENNReal.toReal_le_toReal (Measure.boolBias_ne_top 𝒟[E₁])
    (ENNReal.add_ne_top.mpr ⟨hfin2, hfin_mul⟩)).mpr (boolBias_le_add_two_mul_boolDist 𝒟[E₁] 𝒟[E₂])
  rwa [ENNReal.toReal_add hfin2 hfin_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    Measure.toReal_boolDist] at hreal

theorem abs_sub_boolBias_toReal_le_two_mul_abs_sub (E₁ E₂ : ProbComp Bool) :
    |(𝒟[E₁].boolBias).toReal - (𝒟[E₂].boolBias).toReal| ≤
      2 * |(𝒟[E₁] {true}).toReal - (𝒟[E₂] {true}).toReal| := by
  have h1 := boolBias_toReal_le_add_two_mul_abs_sub E₁ E₂
  have h2 := boolBias_toReal_le_add_two_mul_abs_sub E₂ E₁
  rw [abs_sub_comm (𝒟[E₂] {true}).toReal (𝒟[E₁] {true}).toReal] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem gapDh_nonneg (P : Primitives) (isValidDhTriple : Bytes → Bytes → Bytes → Bool)
    (pow8 : Bytes → Bytes) (A : GapDhAdv) :
    0 ≤ GapDH P isValidDhTriple pow8 A :=
  ENNReal.toReal_nonneg

@[expose] noncomputable def Pfixed_pk_ec : ℝ := 1 / (2 : ℝ) ^ 250

@[expose] noncomputable def Pfixed_pk_kem : ℝ := 1 / (2 : ℝ) ^ 255

theorem pfixed_pk_ec_nonneg : 0 ≤ Pfixed_pk_ec := by unfold Pfixed_pk_ec; positivity

theorem pfixed_pk_kem_nonneg : 0 ≤ Pfixed_pk_kem := by unfold Pfixed_pk_kem; positivity

@[expose] def hasBadKemShCrRecords {S : Setup} (P : Primitives)
    (initRecs : List (InitKemRecord S)) (recvRecs : List RecvKemRecord) : Bool :=
  initRecs.any (fun i =>
    recvRecs.any (fun r =>
      P.kemDecaps r.pqspkSk r.kemCt == some i.kemSs &&
      (r.kemCt != i.kemCt || i.pqspkPk != r.pqspkPk)))

/-! ## `KeyInd` bad-event predicates -/

class HasKeyIndState (σ : Type) (S : outParam Setup) where
  toKeyIndState : σ → KeyIndState S

instance {S : Setup} : HasKeyIndState (KeyIndState S) S where
  toKeyIndState st := st

@[expose] def allHonestEcPksKeyInd {S : Setup} {σ : Type} [HasKeyIndState σ S]
    (P : Primitives) (st : σ) : List Bytes :=
  let s0 := HasKeyIndState.toKeyIndState st
  (s0.principals.map (fun (_, e) => P.pow8 e.ikAPk)) ++
  (s0.spkBundles.map (fun (_, b) => P.pow8 b.spkPk)) ++
  (s0.opkEntries.map (fun (_, o) => P.pow8 o.opkPk)) ++
  (s0.sessions.map (fun s => P.pow8 s.hdr.ekAPk))

@[expose] def allHonestKemPksKeyInd {S : Setup} {σ : Type} [HasKeyIndState σ S] (st : σ) : List Bytes :=
  (HasKeyIndState.toKeyIndState st).spkBundles.map (fun (_, b) => b.pqspkPk)

@[expose] def allInitDh2sKeyInd {S : Setup} {σ : Type} [HasKeyIndState σ S]
    (P : Primitives) (st : σ) : List Bytes :=
  let s0 := HasKeyIndState.toKeyIndState st
  s0.sessions.map (fun s => P.x25519 s.ekASk s.peerIkPk)

/-- Checks whether two honest X25519 keys collide in `pow8` or two initiator sessions produce
    colliding `dh2` secrets. -/
@[expose] def hasEcPkCollisionKeyInd {S : Setup} {σ : Type} [HasKeyIndState σ S]
    (P : Primitives) (st : σ) : Bool :=
  hasDuplicateBytes (allHonestEcPksKeyInd P st) ||
  hasDuplicateBytes (allInitDh2sKeyInd P st)

/-- Checks whether two honest Kyber-1024 public keys collide. -/
@[expose] def hasKemPkCollisionKeyInd {S : Setup} {σ : Type} [HasKeyIndState σ S] (st : σ) : Bool :=
  hasDuplicateBytes (allHonestKemPksKeyInd st)

/-- Checks whether any fresh initiator session accepted a forged `spkSig` or `pqspkSig`. -/
@[expose] def hasBadSigKeyInd {S : Setup} {σ : Type} [HasKeyIndState σ S] (st : σ) : Bool :=
  (HasKeyIndState.toKeyIndState st).sessions.any (fun s =>
    s.fresh && (!s.spkHonest || !s.pqspkHonest))

/-! ## `Auth` hybrids -/

@[expose] def allHonestEcPksAuth {S : Setup} {σ : Type} [HasAuthState σ S]
    (P : Primitives) (st : σ) : List Bytes :=
  let s0 := HasAuthState.toAuthState st
  (s0.principals.map (fun (_, e) => P.pow8 e.ikAPk)) ++
  (s0.spkBundles.map (fun (_, b) => P.pow8 b.spkPk)) ++
  (s0.opkEntries.map (fun (_, o) => P.pow8 o.opkPk)) ++
  (s0.sessions.map (fun s => P.pow8 (P.x25519Base s.ekASk)))

@[expose] def hasEcPkCollisionAuth {S : Setup} {σ : Type} [HasAuthState σ S]
    (P : Primitives) (st : σ) : Bool :=
  hasDuplicateBytes (allHonestEcPksAuth P st)

/-- Checks whether an honest receiver bundle decapsulates a KEM ciphertext to an honest initiator
    session's shared secret under a distinct `(kemCt, pqspkPk)` pair. -/
@[expose] def hasBadKemShCrAuth {S : Setup} {σ : Type} [HasAuthState σ S]
    (P : Primitives) (st : σ) : Bool :=
  hasBadKemShCrRecords P (HasAuthState.toInitKemRecs P st) (HasAuthState.toRecvKemRecs P st)

@[expose] def liftAuthBase {S : Setup} {α : Type}
    (m : StateT (AuthState S) ProbComp α) : StateT (AuthHybridState S) ProbComp α := do
  let st ← get
  let (a, base') ← liftM (m.run st.base)
  set { st with base := base' }
  return a

/-- Checks whether an incoming receiver handshake header matches the handshake tuple of a fresh
    initiator session `s`. -/
@[expose] def matchIdealAuthHandshake {S : Setup} (P : Primitives)
    (ikBPk spkBPk : Bytes) (opkBPk? : Option Bytes) (pqspkBPk : Bytes)
    (hdr : HandshakeHdr) (s : IdealAuthSession S) : Bool :=
  P.pow8 hdr.ikAPk == P.pow8 s.ikAPk &&
  P.pow8 ikBPk == P.pow8 s.peerIkPk &&
  P.pow8 spkBPk == P.pow8 s.peerSpkPk &&
  (match opkBPk?, s.peerOpkPk? with
   | none, none => true
   | some pk1, some pk2 => P.pow8 pk1 == P.pow8 pk2
   | _, _ => false) &&
  P.pow8 hdr.ekAPk == P.pow8 s.ekAPk &&
  pqspkBPk == s.peerPqspkPk &&
  hdr.kemCt == s.kemCt

/-- Result of `evalAuthHybridRecvSchedule`: optional accepted payload together with the
    persisted `(roCache', rootRoCache')` caches (updated even on reject, Audit M5). -/
abbrev AuthRecvScheduleRes :=
  Option (DRKey × Bytes × Bytes × Bytes) × List (Bytes × DRKey) ×
    List ((Bytes × Bytes) × (Bytes × Bytes))

/-- Stage-parameterized receiver key-schedule and AEAD helper for `Auth` hybrids `G3`–`G5`.
    Ideal key-schedule stages (`idealDrKey`, `idealRk`, `idealCk`, `idealMsgKeys`) apply only to
    matched ideal initiator sessions (`matchedSess?.isSome`), while unmatched recvs remain real
    and persist `(roCache', rootRoCache')` even on reject (Audit M5). -/
@[expose] def evalAuthHybridRecvSchedule {S : Setup} (stage : AuthHybridStage) (useRo : Bool) (P : Primitives)
    (hst : AuthHybridState S) (kEntry : PrincipalEntry) (bEntry : SpkBundleEntry)
    (opkPk? : Option Bytes) (secrets : Bytes) (msg : PreKeyMsg) :
    ProbComp AuthRecvScheduleRes := do
  let st := hst.base
  let senderPrincipal? := findHonestPrincipal P st.principals msg.hdr.ikAPk
  let isUncorruptedHonestSender : Bool :=
    match senderPrincipal? with
    | some (_, sEntry) => !sEntry.corrupted
    | none             => false
  let matchedSess? : Option (IdealAuthSession S) :=
    hst.idealSessions.find?
      (matchIdealAuthHandshake P kEntry.ikAPk bEntry.spkPk opkPk? bEntry.pqspkPk msg.hdr)
  let useIdealBranch : Bool := matchedSess?.isSome
  let (drKey, roCache') ←
    if useIdealBranch && stage.idealDrKey then
      match matchedSess? with
      | some s => pure (s.drKey, st.roCache)
      | none   => do
        let dk ← sampleDRKey96
        pure (dk, st.roCache)
    else
      evalHkdfOrRo useRo P st.roCache secrets
  let dhRatchet := P.x25519 bEntry.spkSk msg.ephAPk
  let sameEph : Bool :=
    match matchedSess? with
    | some s => P.pow8 msg.ephAPk == P.pow8 s.ephAPk
    | none   => false
  let ((rk1, ck1_0), rootRoCache') ←
    if useIdealBranch && stage.idealRk then
      match matchedSess? with
      | some s =>
        if sameEph then pure ((s.rk1, s.ck1_0), st.rootRoCache)
        else do
          let r ← sampleBytes32
          let c ← sampleBytes32
          pure ((r, c), st.rootRoCache)
      | none => do
        let r ← sampleBytes32
        let c ← sampleBytes32
        pure ((r, c), st.rootRoCache)
    else
      evalRootKdfOrRo useRo P st.rootRoCache drKey.rootKey dhRatchet
  let (mkSeed, ck1_1) ←
    if useIdealBranch && stage.idealCk then
      match matchedSess? with
      | some s =>
        if sameEph then pure (s.mkSeed, s.ck1_1)
        else do
          let ms ← sampleBytes32
          let cn ← sampleBytes32
          pure (ms, cn)
      | none => do
        let ms ← sampleBytes32
        let cn ← sampleBytes32
        pure (ms, cn)
    else
      pure (P.chainKdfSeed ck1_0, P.chainKdfNext ck1_0)
  match P.spqrInitRecv drKey.pqrKey msg.pqRatchetMsg with
  | none => return (none, roCache', rootRoCache')
  | some (_pqrStB, spqrSalt?) =>
    let sameMsgKeys : Bool :=
      match matchedSess? with
      | some s => sameEph && (spqrSalt? == s.spqrSalt?)
      | none   => false
    let deriveMessageKeys ←
      if useIdealBranch && stage.idealMsgKeys then
        match matchedSess? with
        | some s =>
          if sameMsgKeys then pure s.deriveMessageKeys
          else sampleMessageKeys80
        | none => sampleMessageKeys80
      else
        pure (P.deriveMsgKeys mkSeed spqrSalt?)
    let ad := firstMsgAD msg.hdr.ikAPk kEntry.ikAPk msg.ephAPk msg.pqRatchetMsg
    let pt? : Option Bytes :=
      if useIdealBranch || isUncorruptedHonestSender then
        if sameMsgKeys && stage.idealFreshAead then
          match matchedSess? with
          | some s => if ad == s.ad && msg.aeadCt == s.aeadCt then some s.msgPlain else none
          | none   => none
        else if !sameMsgKeys && isUncorruptedHonestSender && stage.idealUnmatchedRecvAead then
          none
        else
          P.aeadDec deriveMessageKeys ad msg.aeadCt
      else
        P.aeadDec deriveMessageKeys ad msg.aeadCt
    match pt? with
    | none    => return (none, roCache', rootRoCache')
    | some pt => return (some (drKey, rk1, ck1_1, pt), roCache', rootRoCache')

end SignalPqxdh.Security
