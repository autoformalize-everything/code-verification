/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.SpkHop1Phases01 -- proof-setup: allow-public-import
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.CostedTables
import VCVio.EvalDist.EvalDistEq
import VCVio.OracleComp.Constructions.SampleableType.Measure
import VCVio.OracleComp.SimSemantics.StateT.StateProjection
import VCVio.ProgramLogic.Unary.HoareTriple

public section

/-!
# Parameterized Initial Coupling Lemmas for `h_init`

Couples the leaked-SPK game `runSpkTabCfg` in worlds `s` and `x` with the `ck0`-independent
reference game `runSpkRefCfg` up to the bad-event reduction `runSpkBadCfg`, uniformly across any
`Hop2RunCfg`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Classical OracleComp OracleSpec ENNReal

namespace CryptoVerification.E2E.SpkHop1

open CryptoGames CryptoGames.SM CryptoGames.Ratchet CryptoGames.Ratchet.LibsignalInst
  CryptoGames.LibsignalSession CryptoGames.HMAC CryptoGames.MACScheme CBC
  CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalSession
  CryptoVerification.E2E CryptoVerification.E2E.Relabel CryptoVerification.E2E.Relabel.GameEq
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSM.Proofs.Refinement

section HInit

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
variable {PQC : Type} [SampleableType PQC]

local notation "AdSpec" ℓ:arg =>
  unifSpec + SM.spec (GhostState Bytes) (CBC.Plain ℓ) PQC Bytes
local notation "CfgR" ℓ:arg decT:arg encT:arg =>
  configRefuseEarlyBobCorr (St := GhostState Bytes) (Msg := CBC.Plain ℓ) decT encT

@[expose] def badSpkCorrA {ℓ : ℕ} (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (s : GameSt Bytes ℓ) (Q : Party) : Bool :=
  !s.win && (Q == .A) && decide (0 ∈ (s.st .A).chainEpochs) && (CfgR ℓ decT encT).corrOK s .A

abbrev SpkRefCfgSt (Pt Tr : Type) (ℓ : ℕ) :=
  GameSt Bytes ℓ × List (Pt × BitVec 256) × Bool × Tr

@[expose] def runSpkTabCfg {Tr : Type} {ℓ : ℕ} {β : Type} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256)
    (oa : OracleComp (AdSpec ℓ) β) (st : GameSt Bytes ℓ) (L : List (Pt × BitVec 256)) (tr : Tr)
    (post : β → GameSt Bytes ℓ → Bool) : ProbComp Bool := do
  let (b', (fin, _, _)) ← (simulateQ (spkStepCfgImpl cfg Dh s) oa).run (st, L, tr)
  return post b' fin

abbrev StepRecvFn (Pt : Type) (ℓ : ℕ) :=
  GameSt Bytes ℓ → Party → Bytes → BitVec 256 → List (Pt × BitVec 256) →
    ProbComp (Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ) × List (Pt × BitVec 256))

@[expose] def deliverSpkFlagCfg {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (stepRecv : StepRecvFn Pt ℓ) (flagAt : GameSt Bytes ℓ → Party → Bytes → Bool) :
    QueryImpl ((Party × Bytes) →ₒ Option (SM.RecvResult (CBC.Plain ℓ)))
      (StateT (SpkRefCfgSt Pt Tr ℓ) ProbComp) :=
  fun ⟨Q, c⟩ => StateT.mk fun ⟨st, L, b, tr⟩ => do
    if st.win then return (none, (st, L, b, cfg.onDeliver tr (Q, c) none))
    match st.inTransit Q.other c with
    | none => return (none, (st, L, b, cfg.onDeliver tr (Q, c) none))
    | some r =>
      let rc ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
      let (res, L') ← stepRecv st Q c rc L
      match res with
      | none => return (some .rejected, (st, L', b, cfg.onDeliver tr (Q, c) (some .rejected)))
      | some (st', t', i', m') =>
        let o := some (.accepted t' i' (if st.chall.contains r.pos then none else some m'))
        return (o, (st.accept Q st' r.pos, L', b || flagAt st Q c, cfg.onDeliver tr (Q, c) o))

@[expose] def injectSpkFlagCfg {Tr : Type} {ℓ : ℕ}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (stepRecv : StepRecvFn Pt ℓ) (flagAt : GameSt Bytes ℓ → Party → Bytes → Bool) :
    QueryImpl ((Party × Bytes) →ₒ Option (SM.RecvResult (CBC.Plain ℓ)))
      (StateT (SpkRefCfgSt Pt Tr ℓ) ProbComp) :=
  fun ⟨Q, c⟩ => StateT.mk fun ⟨st, L, b, tr⟩ => do
    if st.win || (st.inTransit Q.other c).isSome || !(st.safeInj 3) ||
        !(ratchetKeyAdmissible protoSignalCodec decT encT c) then
      return (none, (st, L, b, tr))
    let rc ← ($ᵗ BitVec 256 : ProbComp (BitVec 256))
    let (res, L') ← stepRecv st Q c rc L
    match res with
    | none => return (some .rejected, (st, L', b, tr))
    | some (st', t', i', m') =>
      let b' := b || flagAt st Q c
      if qep + 1 < t' then return (some .rejected, (st, L', b', tr))
      let pos : SM.Pos := ⟨Q.other, t', i'⟩
      if st.trivial 3 pos then return (some (.accepted t' i' (some m')), (st.accept Q st' pos, L', b', tr))
      else return (some .rejected, ({ st with win := true }, L', b', tr))

@[expose] def corrSpkRefCfg {Tr : Type} (ℓ : ℕ) (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) :
    QueryImpl (Party →ₒ Option (GhostState Bytes)) (StateT (SpkRefCfgSt Pt Tr ℓ) ProbComp) :=
  fun Q => StateT.mk fun ⟨st, L, b, tr⟩ => do
    let b' := b || badSpkCorrA decT encT st Q
    let (res, st') ← (SM.corrR (CfgR ℓ decT encT) Q).run st
    return (res, (st', L, b', tr))

@[expose] def spkFlagCfgImpl {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (stepRecv : StepRecvFn Pt ℓ) (flagAt : GameSt Bytes ℓ → Party → Bytes → Bool) :
    QueryImpl (AdSpec ℓ) (StateT (SpkRefCfgSt Pt Tr ℓ) ProbComp)
  | .inl u => StateT.lift (OracleSpec.query (spec := unifSpec) u)
  | .inr (.inl (.inl (.inl (.inl x)))) =>
    StateT.mk fun ⟨st, L, b, tr⟩ => (fun r => (r.1.1, (r.1.2, L, b, r.2))) <$> cfg.transmitStep x st tr
  | .inr (.inl (.inl (.inl (.inr x)))) =>
    StateT.mk fun ⟨st, L, b, tr⟩ => (fun r => (r.1.1, (r.1.2, L, b, r.2))) <$> cfg.challStep x st tr
  | .inr (.inl (.inl (.inr x))) => deliverSpkFlagCfg cfg stepRecv flagAt x
  | .inr (.inl (.inr x)) => injectSpkFlagCfg (decT := decT) (encT := encT) (qep := qep) stepRecv flagAt x
  | .inr (.inr x) => corrSpkRefCfg ℓ decT encT x

@[expose] def deliverSpkRefCfg {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep) (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256) :=
  deliverSpkFlagCfg cfg (stepReceiveRef P ℓ Dh encT decT s) (fun _ _ _ => false)

@[expose] def injectSpkRefCfg {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256) :=
  injectSpkFlagCfg (Tr := Tr) (decT := decT) (encT := encT) (qep := qep)
    (stepReceiveRef P ℓ Dh encT decT s) (fun _ _ _ => false)

@[expose] def spkRefCfgImpl {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep) (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256) :=
  spkFlagCfgImpl cfg (stepReceiveRef P ℓ Dh encT decT s) (fun _ _ _ => false)

@[expose] def runSpkRefCfg {Tr : Type} {ℓ : ℕ} {β : Type} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256)
    (oa : OracleComp (AdSpec ℓ) β) (sRef : GameSt Bytes ℓ) (L : List (Pt × BitVec 256))
    (abort : Bool) (tr : Tr) (post : β → GameSt Bytes ℓ → Bool) : ProbComp Bool := do
  let (b', (fin, _, abort', _)) ← (simulateQ (spkRefCfgImpl cfg Dh s) oa).run (sRef, L, abort, tr)
  return (abort' || post b' fin)

@[expose] def deliverSpkBadCfg {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep) (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256) :=
  deliverSpkFlagCfg cfg (fun st Q => stepReceiveSpk P ℓ Dh encT decT s (st.st Q))
    (fun st Q c => hop2BadAt P s (st.st Q) c)

@[expose] def injectSpkBadCfg {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256) :=
  injectSpkFlagCfg (Tr := Tr) (decT := decT) (encT := encT) (qep := qep)
    (fun st Q => stepReceiveSpk P ℓ Dh encT decT s (st.st Q)) (fun st Q c => hop2BadAt P s (st.st Q) c)

@[expose] def spkBadCfgImpl {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep) (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256) :=
  spkFlagCfgImpl cfg (fun st Q => stepReceiveSpk P ℓ Dh encT decT s (st.st Q))
    (fun st Q c => hop2BadAt P s (st.st Q) c)

@[expose] def runSpkBadCfg {Tr : Type} {ℓ : ℕ} {β : Type} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256)
    (oa : OracleComp (AdSpec ℓ) β) (st : GameSt Bytes ℓ) (L : List (Pt × BitVec 256))
    (bad : Bool) (tr : Tr) : ProbComp Bool := do
  let (_, (_, _, bad', _)) ← (simulateQ (spkBadCfgImpl cfg Dh s) oa).run (st, L, bad, tr)
  return bad'

@[expose] def runSpkCombCfg {Tr : Type} {ℓ : ℕ} {β : Type} {P : Params Bytes PQC}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
    (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)
    (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256)
    (oa : OracleComp (AdSpec ℓ) β) (st : GameSt Bytes ℓ) (L : List (Pt × BitVec 256))
    (bad : Bool) (tr : Tr) (post : β → GameSt Bytes ℓ → Bool) : ProbComp Bool := do
  let (b', (fin, _, bad', _)) ← (simulateQ (spkBadCfgImpl cfg Dh s) oa).run (st, L, bad, tr)
  return (bad' || post b' fin)

/-! ## `TransShort` preservation (external API used by `HeadlineSpkSession`) -/

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem transmitR_support_inv {ℓ : ℕ} {P : Params Bytes PQC}
    {cfg : SM.ConfigR (GhostState Bytes) (CBC.Plain ℓ) Bytes} {qep : ℕ} {sRef : GameSt Bytes ℓ}
    {x : Party × CBC.Plain ℓ × Option PQC} {Inv : GameSt Bytes ℓ → Prop} (hinv : Inv sRef)
    (hstep : cfg.sendOK sRef x.1 = true → sRef.win = false → ∀ (c1 : PQC) (c2 : Bool) s₁,
      sRef.epMgmt 3 qep x.1 c2 = some s₁ →
      let out := (sessionSchemeU P ℓ).send (s₁.st x.1) x.2.1 c1
      Inv (s₁.record 3 x.1 out.1 ⟨⟨x.1, s₁.epoch x.1, s₁.idx x.1 + 1⟩, x.2.1, out.2⟩ false)) :
    ∀ us ∈ support ((SM.transmitR (sessionSchemeU P ℓ) 3 qep cfg x).run sRef), Inv us.2 := by
  rcases x with ⟨Q, m, r⟩; intro us hus; unfold SM.transmitR SM.transmitImpl at hus
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hus
  by_cases hs : (!cfg.sendOK sRef Q) = true
  · simp only [hs, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hus
    subst hus; exact hinv
  simp only [hs, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hus
  by_cases hw : sRef.win = true
  · simp only [hw, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hus
    subst hus; exact hinv
  simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
    monadLift_self, bind_assoc, pure_bind, mem_support_bind_iff] at hus
  rcases hus with ⟨cb, _, hus⟩
  cases hep : sRef.epMgmt 3 qep Q cb.2 with
  | none =>
    simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hus; subst hus; exact hinv
  | some s₁ =>
    simp only [hep, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
      Set.mem_singleton_iff] at hus
    subst hus; exact hstep (by simpa using hs) (Bool.eq_false_iff.mpr hw) cb.1 cb.2 s₁ hep

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem challR_support_inv {ℓ : ℕ} {P : Params Bytes PQC}
    {cfg : SM.ConfigR (GhostState Bytes) (CBC.Plain ℓ) Bytes} {qep : ℕ} {sRef : GameSt Bytes ℓ}
    {x : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC} {Inv : GameSt Bytes ℓ → Prop}
    (hinv : Inv sRef)
    (hstep : cfg.sendOK sRef x.1 = true → sRef.win = false → ∀ (c1 : PQC) (c2 : Bool) s₁ m,
      sRef.epMgmt 3 qep x.1 c2 = some s₁ →
      let out := (sessionSchemeU P ℓ).send (s₁.st x.1) m c1
      Inv (s₁.record 3 x.1 out.1 ⟨⟨x.1, s₁.epoch x.1, s₁.idx x.1 + 1⟩, m, out.2⟩ true)) :
    ∀ us ∈ support ((SM.challR (sessionSchemeU P ℓ) 3 qep cfg x).run sRef), Inv us.2 := by
  rcases x with ⟨Q, m₀, m₁, r⟩; intro us hus; unfold SM.challR SM.challImpl at hus
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hus
  by_cases hs : (!cfg.sendOK sRef Q) = true
  · simp only [hs, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hus
    subst hus; exact hinv
  simp only [hs, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind] at hus
  by_cases hw : sRef.win = true
  · simp only [hw, ↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hus
    subst hus; exact hinv
  simp only [hw, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift,
    monadLift_self, bind_assoc, pure_bind, mem_support_bind_iff] at hus
  rcases hus with ⟨cb, _, hus⟩
  cases hep : sRef.epMgmt 3 qep Q cb.2 with
  | none =>
    simp only [hep, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hus; subst hus; exact hinv
  | some s₁ =>
    simp only [hep] at hus; split at hus
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hus; subst hus; exact hinv
    · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
        Set.mem_singleton_iff] at hus
      subst hus; exact hstep (by simpa using hs) (Bool.eq_false_iff.mpr hw) cb.1 cb.2 s₁ _ hep

theorem transmitR_support_transShort {ℓ : ℕ}
    (P : Params Bytes PQC) (hrt : CryptoGames.LibsignalSM.Proofs.RoundTrip.RtHyp P ℓ)
    (cfg : SM.ConfigR (GhostState Bytes) (CBC.Plain ℓ) Bytes) (qep : ℕ)
    (sRef : GameSt Bytes ℓ) (x : Party × CBC.Plain ℓ × Option PQC) (hts : TransShort sRef) :
    ∀ us ∈ support ((SM.transmitR (sessionSchemeU P ℓ) 3 qep cfg x).run sRef), TransShort us.2 :=
  transmitR_support_inv hts fun _ _ c1 _ _ hep =>
    transShort_record (transShort_epMgmt hep hts) 3 x.1 _ _ _ (hrt.send_length_lt _ x.2.1.toList (by simp) c1)

theorem challR_support_transShort {ℓ : ℕ}
    (P : Params Bytes PQC) (hrt : CryptoGames.LibsignalSM.Proofs.RoundTrip.RtHyp P ℓ)
    (cfg : SM.ConfigR (GhostState Bytes) (CBC.Plain ℓ) Bytes) (qep : ℕ)
    (sRef : GameSt Bytes ℓ) (x : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC)
    (hts : TransShort sRef) :
    ∀ us ∈ support ((SM.challR (sessionSchemeU P ℓ) 3 qep cfg x).run sRef), TransShort us.2 :=
  challR_support_inv hts fun _ _ c1 _ _ m hep =>
    transShort_record (transShort_epMgmt hep hts) 3 x.1 _ _ _ (hrt.send_length_lt _ m.toList (by simp) c1)

theorem corrR_support_transShort {ℓ : ℕ}
    (cfg : SM.ConfigR (GhostState Bytes) (CBC.Plain ℓ) Bytes)
    (sRef : GameSt Bytes ℓ) (Q : Party) (hts : TransShort sRef) :
    ∀ us ∈ support ((SM.corrR cfg Q).run sRef), TransShort us.2 := by
  intro us hus; unfold SM.corrR at hus; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hus
  split at hus
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hus; subst hus; exact hts
  · simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
      Set.mem_singleton_iff] at hus
    subst hus; exact transShort_afterCorr hts Q

/-! ## Step Invariants and `patchGameSpk` Commutation -/

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
private theorem spkRefInv_of_send_record {ℓ : ℕ} {P : Params Bytes PQC} {spk₀ : PublicKey}
    {sRef s₁ : GameSt Bytes ℓ} {qep : ℕ} {Q : Party} {m : CBC.Plain ℓ} {c1 : PQC} {c2 isCh : Bool}
    (hinv : SpkRefInv P spk₀ sRef) (hwF : sRef.win = false) (hsend : noBobSendInEpoch0 sRef Q = true)
    (hep : sRef.epMgmt 3 qep Q c2 = some s₁) :
    let out := (sessionSchemeU P ℓ).send (s₁.st Q) m c1
    SpkRefInv P spk₀ (s₁.record 3 Q out.1 ⟨⟨Q, s₁.epoch Q, s₁.idx Q + 1⟩, m, out.2⟩ isCh) := by
  intro out
  obtain ⟨_, _, hginv_next⟩ := send_record_patchGameSpk P ℓ 0 0 spk₀ sRef s₁ qep Q m c1 c2 isCh
    (gameInv_of_spkRefInv_win_false hinv hwF) hsend hep
  obtain ⟨_, _, hst, _, _, _, _⟩ := epMgmt_epoch_pos sRef 3 qep Q c2 s₁ hsend hep
  refine spkRefInv_of_gameInv hginv_next ?_; dsimp only [GameState.record]
  cases Q with
  | A => rw [Function.update_of_ne (by decide), hst]; exact hinv.2
  | B => rw [Function.update_self]; exact (send_preserve_fields P (s₁.st .B) m.toList c1).1.trans (by rw [hst]; exact hinv.2)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem transmitR_support_spkRefInv {ℓ : ℕ}
    (P : Params Bytes PQC) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (qep : ℕ) (spk₀ : PublicKey) (sRef : GameSt Bytes ℓ) (x : Party × CBC.Plain ℓ × Option PQC)
    (hinv : SpkRefInv P spk₀ sRef) :
    ∀ us ∈ support ((SM.transmitR (sessionSchemeU P ℓ) 3 qep (CfgR ℓ decT encT) x).run sRef),
      SpkRefInv P spk₀ us.2 :=
  transmitR_support_inv hinv fun hok hwF _ _ _ hep => spkRefInv_of_send_record hinv hwF hok hep

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem challR_support_spkRefInv {ℓ : ℕ}
    (P : Params Bytes PQC) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (qep : ℕ) (spk₀ : PublicKey) (sRef : GameSt Bytes ℓ)
    (x : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC) (hinv : SpkRefInv P spk₀ sRef) :
    ∀ us ∈ support ((SM.challR (sessionSchemeU P ℓ) 3 qep (CfgR ℓ decT encT) x).run sRef),
      SpkRefInv P spk₀ us.2 :=
  challR_support_inv hinv fun hok hwF _ _ _ _ hep => spkRefInv_of_send_record hinv hwF hok hep

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem corrR_patchGameSpk_of_badSpkCorrA_false {ℓ : ℕ}
    (P : Params Bytes PQC) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (z ck0 : BitVec 256) (spk₀ : PublicKey) (sRef : GameSt Bytes ℓ) (Q : Party)
    (hinv : SpkRefInv P spk₀ sRef) (hbad : badSpkCorrA decT encT sRef Q = false) :
    ((SM.corrR (CfgR ℓ decT encT) Q).run (patchGameSpk P.C z ck0 sRef)) =
      Prod.map id (patchGameSpk P.C z ck0) <$> ((SM.corrR (CfgR ℓ decT encT) Q).run sRef) := by
  by_cases hw : sRef.win = true
  · unfold SM.corrR; have hwin : (patchGameSpk P.C z ck0 sRef).win = true := hw
    simp [StateT.run_bind, StateT.run_get, pure_bind, hw, hwin, StateT.run_pure]
  · have hwF : sRef.win = false := Bool.eq_false_iff.mpr hw
    refine corrR_patchGameSpk P ℓ decT encT z ck0 spk₀ sRef Q (gameInv_of_spkRefInv_win_false hinv hwF)
      fun hQ hcorrOK => ?_
    subst hQ; unfold badSpkCorrA at hbad
    simp only [hwF, Bool.not_false, beq_self_eq_true, Bool.and_self, hcorrOK, Bool.and_true,
      Bool.true_and, decide_eq_false_iff_not] at hbad
    exact hbad

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem corrR_support_spkRefInv {ℓ : ℕ}
    (P : Params Bytes PQC) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (spk₀ : PublicKey) (sRef : GameSt Bytes ℓ) (Q : Party) (hinv : SpkRefInv P spk₀ sRef) :
    ∀ us ∈ support ((SM.corrR (CfgR ℓ decT encT) Q).run sRef), SpkRefInv P spk₀ us.2 := by
  intro us hus; unfold SM.corrR at hus; simp only [StateT.run_bind, StateT.run_get, pure_bind] at hus
  split at hus <;>
    (simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, support_pure,
      Set.mem_singleton_iff] at hus; subst hus; exact hinv)

theorem patchAlice_chainEpochs (ck0 : BitVec 256) (g : GhostState Bytes) :
    (patchAlice ck0 g).chainEpochs = g.chainEpochs := by unfold patchAlice; split <;> rfl

theorem patchBob_party (ck0 : BitVec 256) (g : GhostState Bytes) :
    (patchBob ck0 g).party = g.party := by unfold patchBob; split <;> rfl

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
@[simp] theorem badSpkCorrA_patchGameSpk {ℓ : ℕ} (decT : PublicKey → Option Pt)
    (encT : Pt → PublicKey) (C : Crypto) (z ck0 : BitVec 256) (sRef : GameSt Bytes ℓ) (Q : Party) :
    badSpkCorrA decT encT (patchGameSpk C z ck0 sRef) Q = badSpkCorrA decT encT sRef Q := by
  dsimp only [badSpkCorrA, patchGameSpk, patchGameState, patchParty, patchGamePub]
  rw [patchAlice_chainEpochs, patchAlicePub_chainEpochs]; rfl

theorem hop2BadAt_patchGameSpk_eq_isAliceSpkQuery {ℓ : ℕ}
    (P : Params Bytes PQC) (s z ck0 : BitVec 256) (sRef : GameSt Bytes ℓ) (c : Bytes)
    (hinv : SpkRefInv P (KeyPair.generate P.C s).publicKey sRef) :
    hop2BadAt P s ((patchGameSpk P.C z ck0 sRef).st .A) c =
      isAliceSpkQuery P (KeyPair.generate P.C s).publicKey .A (sRef.st .A) c := by
  have hAp : ((patchGameSpk P.C z ck0 sRef).st .A).party = .A := by
    simp only [patchGameSpk, patchGameState, patchGamePub, patchAlice_party, patchAlicePub_party,
      spkRefInv_party_eq hinv .A]
  dsimp only [hop2BadAt, isAliceSpkQuery]; rw [hAp]
  simp only [beq_self_eq_true, Bool.true_and, patchGameSpk, patchGameState, patchGamePub,
    patchAlice_chainEpochs, patchAlicePub_chainEpochs, List.contains_eq_mem]
  cases SignalMessage.tryFrom P.codec c <;> simp [BEq.comm]

theorem hop2BadAt_patchGameSpk_of_not_spk {ℓ : ℕ}
    (P : Params Bytes PQC) (s z ck0 : BitVec 256) (sRef : GameSt Bytes ℓ) (Q : Party) (c : Bytes)
    (hinv : SpkRefInv P (KeyPair.generate P.C s).publicKey sRef)
    (hnspk : isAliceSpkQuery P (KeyPair.generate P.C s).publicKey Q (sRef.st .A) c = false) :
    hop2BadAt P s ((patchGameSpk P.C z ck0 sRef).st Q) c = false := by
  cases Q with
  | A => rw [hop2BadAt_patchGameSpk_eq_isAliceSpkQuery P s z ck0 sRef c hinv]; exact hnspk
  | B =>
    have hBp : ((patchGameSpk P.C z ck0 sRef).st .B).party = .B := by
      simp only [patchGameSpk, patchGameState, patchGamePub, patchBob_party, patchBobSpk_party,
        spkRefInv_party_eq hinv .B]
    unfold hop2BadAt; rw [hBp]; rfl

theorem evalDist_true_le_one (mx : ProbComp Bool) : 𝒟[mx] {true} ≤ 1 :=
  (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq (evalDist_apply_univ_eq_one _)

theorem bind_evalDist_true_mono {α : Type} (mx : ProbComp α) (f g : α → ProbComp Bool)
    (h : ∀ a ∈ support mx, 𝒟[f a] {true} ≤ 𝒟[g a] {true}) :
    𝒟[mx >>= f] {true} ≤ 𝒟[mx >>= g] {true} := by
  simpa only [add_zero] using
    bind_evalDist_true_le_of_support mx f g 0 (fun a ha => by simpa only [add_zero] using h a ha)

theorem const_le_bind_uniform (m0 : ProbComp Bool) (g : BitVec 256 → ProbComp Bool)
    (h : ∀ rc : BitVec 256, 𝒟[m0] {true} ≤ 𝒟[g rc] {true}) :
    𝒟[m0] {true} ≤ 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= g] {true} := by
  simpa only [OracleComp.evalDist_bind_const ($ᵗ BitVec 256 : ProbComp (BitVec 256))] using
    bind_evalDist_true_mono ($ᵗ BitVec 256 : ProbComp (BitVec 256)) (fun _ => m0) g (fun rc _ => h rc)

private theorem rem_mul_add_one {rem : ℕ} (hpos : 0 < rem) (u : ℝ≥0∞) :
    ((rem - 1 : ℕ) : ℝ≥0∞) * u ≤ (rem : ℝ≥0∞) * u ∧ u + ((rem - 1 : ℕ) : ℝ≥0∞) * u = (rem : ℝ≥0∞) * u :=
  ⟨mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) zero_le, by
    have h1 : (rem : ℝ≥0∞) = (1 : ℕ) + (rem - 1 : ℕ) := by norm_cast; omega
    rw [h1, add_mul, Nat.cast_one, one_mul]⟩

section SpkCfgLemmas

variable {Tr : Type} {ℓ : ℕ} {P : Params Bytes PQC}
variable {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} {qep : ℕ}
variable (cfg : Hop2RunCfg Pt PQC Tr ℓ P decT encT qep)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem Hop2RunCfg.transmitStep_patchGameSpk (z ck0 : BitVec 256) (spk₀ : PublicKey)
    (sRef : GameSt Bytes ℓ) (tr : Tr) (x : Party × CBC.Plain ℓ × Option PQC)
    (hinv : SpkRefInv P spk₀ sRef) :
    cfg.transmitStep x (patchGameSpk P.C z ck0 sRef) tr =
      Prod.map (Prod.map id (patchGameSpk P.C z ck0)) id <$> cfg.transmitStep x sRef tr := by
  refine cfg.transmit_mapSt (patchGameSpk P.C z ck0) x sRef tr rfl rfl
    (patchGameSpk_epMgmt P.C z ck0 sRef 3 qep x.1) ?_
  intro hok hwF bad s₁ coins hs₁
  obtain ⟨hc1, hc2, _⟩ := send_record_patchGameSpk P ℓ z ck0 spk₀ sRef s₁ qep x.1 x.2.1 coins bad
    false (gameInv_of_spkRefInv_win_false hinv hwF) hok hs₁
  exact ⟨hc1, hc2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem Hop2RunCfg.challStep_patchGameSpk (z ck0 : BitVec 256) (spk₀ : PublicKey)
    (sRef : GameSt Bytes ℓ) (tr : Tr) (x : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC)
    (hinv : SpkRefInv P spk₀ sRef) :
    cfg.challStep x (patchGameSpk P.C z ck0 sRef) tr =
      Prod.map (Prod.map id (patchGameSpk P.C z ck0)) id <$> cfg.challStep x sRef tr := by
  refine cfg.chall_mapSt (patchGameSpk P.C z ck0) x sRef tr rfl rfl rfl
    (patchGameSpk_epMgmt P.C z ck0 sRef 3 qep x.1) (fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩) ?_
  intro hok hwF bad s₁ m coins hs₁
  obtain ⟨hc1, hc2, _⟩ := send_record_patchGameSpk P ℓ z ck0 spk₀ sRef s₁ qep x.1 m coins bad
    true (gameInv_of_spkRefInv_win_false hinv hwF) hok hs₁
  exact ⟨hc1, hc2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem Hop2RunCfg.transmitStep_support_spkRefInv (spk₀ : PublicKey) (sRef : GameSt Bytes ℓ)
    (tr : Tr) (x : Party × CBC.Plain ℓ × Option PQC) (hinv : SpkRefInv P spk₀ sRef) :
    ∀ z ∈ support (cfg.transmitStep x sRef tr), SpkRefInv P spk₀ z.1.2 := fun z hz => by
  rcases cfg.transmit_support x sRef tr z hz with heq | hmem
  · rw [congrArg Prod.snd heq]; exact hinv
  · exact transmitR_support_spkRefInv P decT encT qep spk₀ sRef x hinv z.1 hmem

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem Hop2RunCfg.challStep_support_spkRefInv (spk₀ : PublicKey) (sRef : GameSt Bytes ℓ)
    (tr : Tr) (x : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC) (hinv : SpkRefInv P spk₀ sRef) :
    ∀ z ∈ support (cfg.challStep x sRef tr), SpkRefInv P spk₀ z.1.2 := fun z hz => by
  rcases cfg.chall_support x sRef tr z hz with heq | hmem
  · rw [congrArg Prod.snd heq]; exact hinv
  · exact challR_support_spkRefInv P decT encT qep spk₀ sRef x hinv z.1 hmem

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem Hop2RunCfg.transmitStep_support_transShort
    (hrt : CryptoGames.LibsignalSM.Proofs.RoundTrip.RtHyp P ℓ) (sRef : GameSt Bytes ℓ) (tr : Tr)
    (x : Party × CBC.Plain ℓ × Option PQC) (hts : TransShort sRef) :
    ∀ z ∈ support (cfg.transmitStep x sRef tr), TransShort z.1.2 := fun z hz => by
  rcases cfg.transmit_support x sRef tr z hz with heq | hmem
  · rw [congrArg Prod.snd heq]; exact hts
  · exact transmitR_support_transShort P hrt _ qep sRef x hts z.1 hmem

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem Hop2RunCfg.challStep_support_transShort
    (hrt : CryptoGames.LibsignalSM.Proofs.RoundTrip.RtHyp P ℓ) (sRef : GameSt Bytes ℓ) (tr : Tr)
    (x : Party × CBC.Plain ℓ × CBC.Plain ℓ × Option PQC) (hts : TransShort sRef) :
    ∀ z ∈ support (cfg.challStep x sRef tr), TransShort z.1.2 := fun z hz => by
  rcases cfg.chall_support x sRef tr z hz with heq | hmem
  · rw [congrArg Prod.snd heq]; exact hts
  · exact challR_support_transShort P hrt _ qep sRef x hts z.1 hmem

variable (Dh : DHFun (BitVec 256) Pt) (s : BitVec 256)

omit [SampleableType Pt] in
@[simp] theorem runSpkTabCfg_pure {β : Type} (a : β) (st : GameSt Bytes ℓ)
    (L : List (Pt × BitVec 256)) (tr : Tr) (post : β → GameSt Bytes ℓ → Bool) :
    runSpkTabCfg cfg Dh s (pure a) st L tr post = pure (post a st) := by
  simp [runSpkTabCfg, StateT.run_pure]

omit [SampleableType Pt] in
theorem runSpkTabCfg_bind_query {β : Type} (t : (AdSpec ℓ).Domain)
    (k : (AdSpec ℓ).Range t → OracleComp (AdSpec ℓ) β)
    (st : GameSt Bytes ℓ) (L : List (Pt × BitVec 256)) (tr : Tr) (post : β → GameSt Bytes ℓ → Bool) :
    runSpkTabCfg cfg Dh s (liftM (OracleSpec.query (spec := AdSpec ℓ) t) >>= k) st L tr post =
      ((spkStepCfgImpl cfg Dh s t).run (st, L, tr) >>= fun r =>
        runSpkTabCfg cfg Dh s (k r.1) r.2.1 r.2.2.1 r.2.2.2 post) := by
  simp [runSpkTabCfg, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind]

omit [SampleableType Pt] in
@[simp] theorem runSpkRefCfg_pure {β : Type} (a : β) (sRef : GameSt Bytes ℓ)
    (L : List (Pt × BitVec 256)) (abort : Bool) (tr : Tr) (post : β → GameSt Bytes ℓ → Bool) :
    runSpkRefCfg cfg Dh s (pure a) sRef L abort tr post = pure (abort || post a sRef) := by
  simp [runSpkRefCfg, StateT.run_pure]

omit [SampleableType Pt] in
theorem runSpkRefCfg_bind_query {β : Type} (t : (AdSpec ℓ).Domain)
    (k : (AdSpec ℓ).Range t → OracleComp (AdSpec ℓ) β)
    (sRef : GameSt Bytes ℓ) (L : List (Pt × BitVec 256)) (abort : Bool) (tr : Tr)
    (post : β → GameSt Bytes ℓ → Bool) :
    runSpkRefCfg cfg Dh s (liftM (OracleSpec.query (spec := AdSpec ℓ) t) >>= k)
        sRef L abort tr post =
      ((spkRefCfgImpl cfg Dh s t).run (sRef, L, abort, tr) >>= fun r =>
        runSpkRefCfg cfg Dh s (k r.1) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 post) := by
  simp [runSpkRefCfg, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind]

omit [SampleableType Pt] in
@[simp] theorem runSpkBadCfg_pure {β : Type} (a : β) (st : GameSt Bytes ℓ)
    (L : List (Pt × BitVec 256)) (bad : Bool) (tr : Tr) :
    runSpkBadCfg cfg Dh s (pure a) st L bad tr = pure bad := by
  simp [runSpkBadCfg, StateT.run_pure]

omit [SampleableType Pt] in
theorem runSpkBadCfg_bind_query {β : Type} (t : (AdSpec ℓ).Domain)
    (k : (AdSpec ℓ).Range t → OracleComp (AdSpec ℓ) β)
    (st : GameSt Bytes ℓ) (L : List (Pt × BitVec 256)) (bad : Bool) (tr : Tr) :
    runSpkBadCfg cfg Dh s (liftM (OracleSpec.query (spec := AdSpec ℓ) t) >>= k) st L bad tr =
      ((spkBadCfgImpl cfg Dh s t).run (st, L, bad, tr) >>= fun r =>
        runSpkBadCfg cfg Dh s (k r.1) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2) := by
  simp [runSpkBadCfg, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind]

omit [SampleableType Pt] in
@[simp] theorem runSpkCombCfg_pure {β : Type} (a : β) (st : GameSt Bytes ℓ)
    (L : List (Pt × BitVec 256)) (bad : Bool) (tr : Tr) (post : β → GameSt Bytes ℓ → Bool) :
    runSpkCombCfg cfg Dh s (pure a) st L bad tr post = pure (bad || post a st) := by
  simp [runSpkCombCfg, StateT.run_pure]

omit [SampleableType Pt] in
theorem runSpkCombCfg_bind_query {β : Type} (t : (AdSpec ℓ).Domain)
    (k : (AdSpec ℓ).Range t → OracleComp (AdSpec ℓ) β)
    (st : GameSt Bytes ℓ) (L : List (Pt × BitVec 256)) (bad : Bool) (tr : Tr)
    (post : β → GameSt Bytes ℓ → Bool) :
    runSpkCombCfg cfg Dh s (liftM (OracleSpec.query (spec := AdSpec ℓ) t) >>= k)
        st L bad tr post =
      ((spkBadCfgImpl cfg Dh s t).run (st, L, bad, tr) >>= fun r =>
        runSpkCombCfg cfg Dh s (k r.1) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 post) := by
  simp [runSpkCombCfg, simulateQ_bind, simulateQ_query, OracleQuery.input_query,
    OracleQuery.cont_query, id_map, StateT.run_bind]

omit [SampleableType Pt] in
private theorem spkFlagCfgImpl_support_true (stepRecv : StepRecvFn Pt ℓ)
    (flagAt : GameSt Bytes ℓ → Party → Bytes → Bool) (t : (AdSpec ℓ).Domain)
    (st : GameSt Bytes ℓ) (L : List (Pt × BitVec 256)) (tr : Tr) :
    ∀ r ∈ support ((spkFlagCfgImpl cfg stepRecv flagAt t).run (st, L, true, tr)), r.2.2.2.1 = true := by
  intro r hr
  rcases t with u | ((((q_tr | q_ch) | ⟨Q, c⟩) | ⟨Q, c⟩) | q_corr)
  · simp [spkFlagCfgImpl] at hr; rcases hr with ⟨_, rfl⟩; rfl
  · simp [spkFlagCfgImpl] at hr; rcases hr with ⟨_, _, _, _, rfl⟩; rfl
  · simp [spkFlagCfgImpl] at hr; rcases hr with ⟨_, _, _, _, rfl⟩; rfl
  · dsimp only [spkFlagCfgImpl, deliverSpkFlagCfg, StateT.run_mk] at hr
    split at hr; · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
    split at hr; · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
    simp only [mem_support_bind_iff] at hr; rcases hr with ⟨_, _, ⟨o, L'⟩, _, hr⟩
    cases o <;> (simp only [Bool.true_or, support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl)
  · dsimp only [spkFlagCfgImpl, injectSpkFlagCfg, StateT.run_mk] at hr
    split at hr; · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
    simp only [mem_support_bind_iff] at hr; rcases hr with ⟨_, _, ⟨o, L'⟩, _, hr⟩
    cases o with
    | none => simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl
    | some _ => dsimp only at hr; repeat (split at hr <;> try (simp only [Bool.true_or, support_pure, Set.mem_singleton_iff] at hr; subst hr; rfl))
  · dsimp only [spkFlagCfgImpl, corrSpkRefCfg, StateT.run_mk] at hr
    simp only [Bool.true_or, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hr
    rcases hr with ⟨_, _, rfl⟩; rfl

omit [SampleableType Pt] in
private theorem evalDist_runSpkFlagCfg_true {β : Type} (stepRecv : StepRecvFn Pt ℓ)
    (flagAt : GameSt Bytes ℓ → Party → Bytes → Bool) (oa : OracleComp (AdSpec ℓ) β)
    (st : GameSt Bytes ℓ) (L : List (Pt × BitVec 256)) (tr : Tr)
    (post : β → GameSt Bytes ℓ → Bool) :
    𝒟[(simulateQ (spkFlagCfgImpl cfg stepRecv flagAt) oa).run (st, L, true, tr) >>=
        fun r => pure (r.2.2.2.1 || post r.1 r.2.1)] {true} = 1 := by
  induction oa using OracleComp.inductionOn generalizing st L tr with
  | pure a => simp [StateT.run_pure]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, bind_assoc]
    exact bind_eq_of_support _ _ (measurableSet_singleton _) fun ⟨a, s', L', b', tr'⟩ hr => by
      have hb : b' = true := spkFlagCfgImpl_support_true cfg stepRecv flagAt t st L tr _ hr
      subst hb; exact ih a s' L' tr'

omit [SampleableType Pt] in
theorem evalDist_runSpkRefCfg_true {β : Type} (oa : OracleComp (AdSpec ℓ) β)
    (sRef : GameSt Bytes ℓ) (L : List (Pt × BitVec 256)) (tr : Tr)
    (post : β → GameSt Bytes ℓ → Bool) :
    𝒟[runSpkRefCfg cfg Dh s oa sRef L true tr post] {true} = 1 :=
  evalDist_runSpkFlagCfg_true cfg _ _ oa sRef L tr post

omit [SampleableType Pt] in
theorem evalDist_runSpkCombCfg_true {β : Type} (oa : OracleComp (AdSpec ℓ) β)
    (st : GameSt Bytes ℓ) (L : List (Pt × BitVec 256)) (tr : Tr)
    (post : β → GameSt Bytes ℓ → Bool) :
    𝒟[runSpkCombCfg cfg Dh s oa st L true tr post] {true} = 1 :=
  evalDist_runSpkFlagCfg_true cfg _ _ oa st L tr post

omit [SampleableType Pt] in
private theorem spkBadCfgImpl_run_bind_fst {α : Type} (t : (AdSpec ℓ).Domain)
    (st : GameSt Bytes ℓ) (L : List (Pt × BitVec 256)) (bad : Bool) (tr : Tr)
    (F : (AdSpec ℓ).Range t × SpkTabCfgSt Pt Tr ℓ → ProbComp α) :
    ((spkBadCfgImpl cfg Dh s t).run (st, L, bad, tr) >>= fun r =>
        F (r.1, (r.2.1, r.2.2.1, r.2.2.2.2))) =
      ((spkStepCfgImpl cfg Dh s t).run (st, L, tr) >>= F) := by
  rcases t with u | ((((q_tr | q_ch) | ⟨Q, c⟩) | ⟨Q, c⟩) | q_corr)
  · simp [spkBadCfgImpl, spkFlagCfgImpl, spkStepCfgImpl, map_eq_bind_pure_comp, bind_assoc]
  · simp [spkBadCfgImpl, spkFlagCfgImpl, spkStepCfgImpl, map_eq_bind_pure_comp, bind_assoc]
  · simp [spkBadCfgImpl, spkFlagCfgImpl, spkStepCfgImpl, map_eq_bind_pure_comp, bind_assoc]
  · dsimp only [spkBadCfgImpl, spkFlagCfgImpl, spkStepCfgImpl, deliverSpkFlagCfg, StateT.run_mk]
    by_cases hw : st.win = true; · simp [hw]
    simp only [hw, Bool.false_eq_true, ↓reduceIte]
    cases st.inTransit Q.other c with
    | none => simp
    | some _ => simp only [bind_assoc]; exact bind_congr fun _ => bind_congr fun ⟨o, _⟩ => by cases o <;> simp
  · dsimp only [spkBadCfgImpl, spkFlagCfgImpl, spkStepCfgImpl, injectSpkFlagCfg, StateT.run_mk]
    split; · simp
    simp only [bind_assoc]
    exact bind_congr fun _ => bind_congr fun ⟨o, _⟩ => by
      cases o with | none => simp | some _ => dsimp only; split <;> [simp; (split <;> simp)]
  · dsimp only [spkBadCfgImpl, spkFlagCfgImpl, spkStepCfgImpl, corrSpkRefCfg, StateT.run_mk]
    simp [map_eq_bind_pure_comp, bind_assoc]

omit [SampleableType Pt] in
theorem evalDist_runSpkCombCfg_le_add {β : Type} (oa : OracleComp (AdSpec ℓ) β)
    (fSt : BitVec 256 → GameSt Bytes ℓ) (L : List (Pt × BitVec 256)) (bad : Bool) (tr : Tr)
    (post : β → GameSt Bytes ℓ → Bool) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
        runSpkCombCfg cfg Dh s oa (fSt x) L bad tr post] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
        runSpkTabCfg cfg Dh s oa (fSt x) L tr post] {true} +
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
        runSpkBadCfg cfg Dh s oa (fSt x) L bad tr] {true} := by
  have hpost : ∀ (m : OracleComp (AdSpec ℓ) β) st L bad tr,
      ((simulateQ (spkBadCfgImpl cfg Dh s) m).run (st, L, bad, tr) >>= fun r => pure (post r.1 r.2.1)) =
        runSpkTabCfg cfg Dh s m st L tr post := by
    intro m; induction m using OracleComp.inductionOn with
    | pure a => intro _ _ _ _; simp [runSpkTabCfg_pure, StateT.run_pure]
    | query_bind t k ih =>
      intro st L bad tr
      rw [runSpkTabCfg_bind_query]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, bind_assoc]
      rw [← spkBadCfgImpl_run_bind_fst cfg Dh s t st L bad tr
        (fun r => runSpkTabCfg cfg Dh s (k r.1) r.2.1 r.2.2.1 r.2.2.2 post)]
      exact bind_congr fun r => ih r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2
  set mx := ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
    (simulateQ (spkBadCfgImpl cfg Dh s) oa).run (fSt x, L, bad, tr)
  have hcomb : (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
      runSpkCombCfg cfg Dh s oa (fSt x) L bad tr post) =
      (mx >>= fun r => pure (post r.1 r.2.1 || r.2.2.2.1)) := by
    dsimp only [mx, runSpkCombCfg]; rw [bind_assoc]
    exact bind_congr fun _ => bind_congr fun _ => by simp [Bool.or_comm]
  have htab : (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
      runSpkTabCfg cfg Dh s oa (fSt x) L tr post) = (mx >>= fun r => pure (post r.1 r.2.1)) := by
    dsimp only [mx]; rw [bind_assoc]; exact bind_congr fun x => (hpost oa (fSt x) L bad tr).symm
  have hbad : (($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
      runSpkBadCfg cfg Dh s oa (fSt x) L bad tr) = (mx >>= fun r => pure r.2.2.2.1) := by
    dsimp only [mx, runSpkBadCfg]; rw [bind_assoc]
  rw [hcomb, htab, hbad]; exact bind_or_evalDist_true_le mx (fun r => post r.1 r.2.1) (fun r => r.2.2.2.1)

omit [SampleableType Pt] in
private theorem deliverSpkRefCfg_support_inv (sRef : GameSt Bytes ℓ) (Q : Party) (c : Bytes)
    (L : List (Pt × BitVec 256)) (abort : Bool) (tr : Tr)
    (hinv : SpkRefInv P (KeyPair.generate P.C s).publicKey sRef) :
    ∀ r ∈ support ((deliverSpkRefCfg cfg Dh s (Q, c)).run (sRef, L, abort, tr)),
      SpkRefInv P (KeyPair.generate P.C s).publicKey r.2.1 ∧ r.2.2.2.1 = abort := by
  intro r hr; unfold deliverSpkRefCfg deliverSpkFlagCfg at hr; simp only [StateT.run_mk, Bool.or_false] at hr
  by_cases hw : sRef.win = true
  · simp only [hw, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hinv, rfl⟩
  have hwF := Bool.eq_false_iff.mpr hw; simp only [hw, Bool.false_eq_true, ↓reduceIte] at hr
  cases hin : sRef.inTransit Q.other c with
  | none =>
    rw [hin] at hr; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hinv, rfl⟩
  | some rec' =>
    rw [hin] at hr; simp only [mem_support_bind_iff] at hr; rcases hr with ⟨rc, _, ⟨o, L'⟩, hres, hr⟩
    cases o with
    | none => simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hinv, rfl⟩
    | some v =>
      rcases v with ⟨st', t', i', m'⟩; simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
      have hep_pos : 0 < rec'.pos.epoch :=
        (gameInv_of_spkRefInv_win_false hinv hwF).2.2.2.2 rec' (List.mem_of_find?_eq_some hin)
      exact ⟨(stepReceiveRef_support_spkRefInv P Dh encT decT s sRef Q c rc L hinv hwF _ hres
        st' t' i' m' rfl).2 rec'.pos (fun _ => hep_pos), rfl⟩

omit [SampleableType Pt] in
private theorem injectSpkRefCfg_support_inv (sRef : GameSt Bytes ℓ) (Q : Party) (c : Bytes)
    (L : List (Pt × BitVec 256)) (abort : Bool) (tr : Tr)
    (hinv : SpkRefInv P (KeyPair.generate P.C s).publicKey sRef) :
    ∀ r ∈ support ((injectSpkRefCfg (P := P) (decT := decT) (encT := encT) (qep := qep) Dh s
        (Q, c)).run (sRef, L, abort, tr)),
      SpkRefInv P (KeyPair.generate P.C s).publicKey r.2.1 ∧ r.2.2.2.1 = abort := by
  intro r hr; unfold injectSpkRefCfg injectSpkFlagCfg at hr; simp only [StateT.run_mk, Bool.or_false] at hr
  by_cases hg : (sRef.win || (sRef.inTransit Q.other c).isSome || !(sRef.safeInj 3) ||
      !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = true
  · simp only [hg, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hinv, rfl⟩
  · have hwF : sRef.win = false := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hg; exact hg.1.1.1
    simp only [hg, Bool.false_eq_true, ↓reduceIte, mem_support_bind_iff] at hr
    rcases hr with ⟨rc, _, ⟨o, L'⟩, hres, hr⟩
    cases o with
    | none => simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hinv, rfl⟩
    | some v =>
      rcases v with ⟨st', t', i', m'⟩; dsimp only at hr
      have hstep := stepReceiveRef_support_spkRefInv P Dh encT decT s sRef Q c rc L hinv hwF _ hres
        st' t' i' m' rfl
      by_cases hcap : qep + 1 < t'
      · simp only [hcap, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr; exact ⟨hinv, rfl⟩
      simp only [hcap, ↓reduceIte] at hr
      by_cases htr : sRef.trivial 3 ⟨Q.other, t', i'⟩ = true
      · simp only [htr, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr; subst hr
        exact ⟨hstep.2 ⟨Q.other, t', i'⟩ (fun _ => hstep.1), rfl⟩
      · simp only [htr, Bool.false_eq_true, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hr
        subst hr; exact ⟨spkRefInv_with_win_true hinv, rfl⟩

omit [SampleableType Pt] in
private theorem deliverSpkRefCfg_support_transShort (sRef : GameSt Bytes ℓ) (Q : Party) (c : Bytes)
    (L : List (Pt × BitVec 256)) (abort : Bool) (tr : Tr) (hts : TransShort sRef) :
    ∀ r ∈ support ((deliverSpkRefCfg cfg Dh s (Q, c)).run (sRef, L, abort, tr)), TransShort r.2.1 := by
  intro r hr; unfold deliverSpkRefCfg deliverSpkFlagCfg at hr; simp only [StateT.run_mk] at hr
  split at hr; · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hts
  split at hr; · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hts
  simp only [mem_support_bind_iff] at hr; rcases hr with ⟨_, _, ⟨o, L'⟩, _, hr⟩
  cases o <;> (simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr)
  · exact hts
  · exact transShort_accept hts _ _ _

omit [SampleableType Pt] in
private theorem injectSpkRefCfg_support_transShort (sRef : GameSt Bytes ℓ) (Q : Party) (c : Bytes)
    (L : List (Pt × BitVec 256)) (abort : Bool) (tr : Tr) (hts : TransShort sRef) :
    ∀ r ∈ support ((injectSpkRefCfg (P := P) (decT := decT) (encT := encT) (qep := qep) Dh s
        (Q, c)).run (sRef, L, abort, tr)), TransShort r.2.1 := by
  intro r hr; unfold injectSpkRefCfg injectSpkFlagCfg at hr; simp only [StateT.run_mk] at hr
  split at hr; · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hts
  simp only [mem_support_bind_iff] at hr; rcases hr with ⟨_, _, ⟨o, L'⟩, _, hr⟩
  cases o with
  | none => simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hts
  | some _ =>
    dsimp only at hr; split at hr
    · simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hts
    · split at hr <;> (simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr)
      · exact transShort_accept hts _ _ _
      · exact hts

omit [SampleableType Pt] in
private theorem deliverSpkBadCfg_patchGameSpk_of_not_spk (z ck0 : BitVec 256)
    (sRef : GameSt Bytes ℓ) (Q : Party) (c : Bytes) (L : List (Pt × BitVec 256))
    (abort : Bool) (tr : Tr)
    (hinv : SpkRefInv P (KeyPair.generate P.C s).publicKey sRef)
    (hnspk_s : isAliceSpkQuery P (KeyPair.generate P.C s).publicKey Q (sRef.st .A) c = false)
    (hnspk_z : isAliceSpkQuery P (KeyPair.generate P.C z).publicKey Q (sRef.st .A) c = false) :
    (deliverSpkBadCfg cfg Dh s (Q, c)).run (patchGameSpk P.C z ck0 sRef, L, abort, tr) =
      (fun r => (r.1, (patchGameSpk P.C z ck0 r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2))) <$>
        (deliverSpkRefCfg cfg Dh s (Q, c)).run (sRef, L, abort, tr) := by
  unfold deliverSpkBadCfg deliverSpkRefCfg deliverSpkFlagCfg
  simp only [StateT.run_mk, hop2BadAt_patchGameSpk_of_not_spk P s z ck0 sRef Q c hinv hnspk_s,
    Bool.or_false]
  change (if sRef.win then _ else _) = _
  by_cases hw : sRef.win = true; · simp [hw]
  simp only [hw, Bool.false_eq_true, ↓reduceIte]
  rw [show (patchGameSpk P.C z ck0 sRef).inTransit Q.other c = sRef.inTransit Q.other c from rfl]
  cases sRef.inTransit Q.other c with
  | none => simp
  | some r =>
    simp only [map_bind]; refine bind_congr fun rc => ?_
    rw [stepReceiveSpk_patchGameSpk_of_not_spk P Dh encT decT s z ck0 sRef Q c rc L hinv
      (Bool.eq_false_iff.mpr hw) hnspk_s hnspk_z]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    refine bind_congr fun ⟨o, L'⟩ => ?_
    cases o with
    | none => simp
    | some v =>
      rcases v with ⟨st', t', i', m'⟩; simp only [Option.map, pure_bind, Function.comp_apply]
      rw [← patchGameSpk_accept P.C z ck0 sRef Q st' r.pos]; rfl

omit [SampleableType Pt] in
private theorem injectSpkBadCfg_patchGameSpk_of_not_spk (z ck0 : BitVec 256)
    (sRef : GameSt Bytes ℓ) (Q : Party) (c : Bytes) (L : List (Pt × BitVec 256))
    (abort : Bool) (tr : Tr)
    (hinv : SpkRefInv P (KeyPair.generate P.C s).publicKey sRef)
    (hnspk_s : isAliceSpkQuery P (KeyPair.generate P.C s).publicKey Q (sRef.st .A) c = false)
    (hnspk_z : isAliceSpkQuery P (KeyPair.generate P.C z).publicKey Q (sRef.st .A) c = false) :
    (injectSpkBadCfg (P := P) (decT := decT) (encT := encT) (qep := qep) Dh s (Q, c)).run
        (patchGameSpk P.C z ck0 sRef, L, abort, tr) =
      (fun r => (r.1, (patchGameSpk P.C z ck0 r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2))) <$>
        (injectSpkRefCfg (P := P) (decT := decT) (encT := encT) (qep := qep) Dh s (Q, c)).run
          (sRef, L, abort, tr) := by
  unfold injectSpkBadCfg injectSpkRefCfg injectSpkFlagCfg
  simp only [StateT.run_mk, hop2BadAt_patchGameSpk_of_not_spk P s z ck0 sRef Q c hinv hnspk_s,
    Bool.or_false]
  have htriv : ∀ pos, (patchGameSpk P.C z ck0 sRef).trivial 3 pos = sRef.trivial 3 pos := fun _ => rfl
  change (if (sRef.win || (sRef.inTransit Q.other c).isSome || !(sRef.safeInj 3) ||
      !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = true then _ else _) = _
  by_cases hg : (sRef.win || (sRef.inTransit Q.other c).isSome || !(sRef.safeInj 3) ||
      !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = true
  · simp [hg]
  · have hwF : sRef.win = false := by simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hg; exact hg.1.1.1
    simp only [hg, Bool.false_eq_true, ↓reduceIte, map_bind]; refine bind_congr fun rc => ?_
    rw [stepReceiveSpk_patchGameSpk_of_not_spk P Dh encT decT s z ck0 sRef Q c rc L hinv hwF
      hnspk_s hnspk_z]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    refine bind_congr fun ⟨o, L'⟩ => ?_
    cases o with
    | none => simp
    | some v =>
      rcases v with ⟨st', t', i', m'⟩
      dsimp only [Option.map]; by_cases hcap : qep + 1 < t'; · simp [hcap]
      simp only [hcap, ↓reduceIte, htriv]
      by_cases htr : sRef.trivial 3 ⟨Q.other, t', i'⟩ = true
      · simp only [htr, ↓reduceIte, pure_bind, Function.comp_apply]
        rw [← patchGameSpk_accept P.C z ck0 sRef Q st' ⟨Q.other, t', i'⟩]; rfl
      · simp [htr]; rfl

omit [SampleableType Pt] in
private theorem evalDist_spkTab_le_ref_of_hspk (sRef : GameSt Bytes ℓ) (L : List (Pt × BitVec 256))
    (Q : Party) (c : Bytes) (tr' : Tr) (rem : ℕ) (hpos : 0 < rem)
    (hinv : SpkRefInv P (KeyPair.generate P.C s).publicKey sRef) (hwF : sRef.win = false)
    (hspk : isAliceSpkQuery P (KeyPair.generate P.C s).publicKey Q (sRef.st .A) c = true)
    (hc32 : c.length < 2 ^ 32) (post : Bool → GameSt Bytes ℓ → Bool)
    (k : Option (SM.RecvResult (CBC.Plain ℓ)) → OracleComp (AdSpec ℓ) Bool)
    (bodyL : BitVec 256 → BitVec 256 → Option (GhostState Bytes × ℕ × ℕ × CBC.Plain ℓ) × List (Pt × BitVec 256) → ProbComp Bool)
    (hbody_none : ∀ ck0 rc, bodyL ck0 rc (none, L) =
      runSpkTabCfg cfg Dh s (k (some .rejected)) (patchGameSpk P.C s ck0 sRef) L tr' post)
    (hih : 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun ck0 =>
        runSpkTabCfg cfg Dh s (k (some .rejected)) (patchGameSpk P.C s ck0 sRef) L tr' post] {true} ≤
      𝒟[runSpkRefCfg cfg Dh s (k (some .rejected)) sRef L false tr' post] {true} +
        ((rem - 1 : ℕ) : ℝ≥0∞) * eps0IdealUnit P.C.F) :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun ck0 =>
        ($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun rc =>
        stepReceiveSpk P ℓ Dh encT decT s ((patchGameSpk P.C s ck0 sRef).st Q) c rc L >>=
          bodyL ck0 rc] {true} ≤
    𝒟[runSpkRefCfg cfg Dh s (k (some .rejected)) sRef L false tr' post] {true} +
      (rem : ℝ≥0∞) * eps0IdealUnit P.C.F := by
  have hQ : Q = .A := by
    unfold isAliceSpkQuery at hspk; simp only [Bool.and_eq_true, beq_iff_eq] at hspk; exact hspk.1.1
  subst hQ; have hpA : (sRef.st .A).party = .A := spkRefInv_party_eq hinv .A
  refine (bind_apply_le_add_of_evalDist_le_on_good ($ᵗ BitVec 256) _
    (fun ck0 => runSpkTabCfg cfg Dh s (k (some .rejected)) (patchGameSpk P.C s ck0 sRef) L tr' post)
    (testSpk P (sRef.st .A).session.pqRatchetState c) fun ck0 htest => ?_).trans ?_
  · have hnone : ∀ rc, stepReceiveSpk P ℓ Dh encT decT s ((patchGameSpk P.C s ck0 sRef).st .A) c rc L =
        pure (none, L) := fun rc => by
      unfold stepReceiveSpk
      rw [show (((patchGameSpk P.C s ck0 sRef).st .A).party == .B) = false by
        rw [(patchGameSpk_party_eq P.C s ck0 sRef .A).trans hpA]; rfl]
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (fun o => pure (o, L))
        (receive_patchGameSpk_of_spk_test_false P ℓ s ck0 (KeyPair.generate P.C s).publicKey
          sRef .A c rc (gameInv_of_spkRefInv_win_false hinv hwF) hspk htest).2
    simp only [hnone, pure_bind, hbody_none, OracleComp.evalDist_bind_const ($ᵗ BitVec 256)]; exact le_rfl
  · exact (add_le_add hih (testSpk_le_unit P (sRef.st .A).session.pqRatchetState c hc32)).trans_eq
      (by rw [add_assoc, add_comm (((rem - 1 : ℕ) : ℝ≥0∞) * eps0IdealUnit P.C.F), (rem_mul_add_one hpos _).2])

omit [SampleableType Pt] in
/-- Couples `runSpkTabCfg` in world `s` with uniform `ck0` to `runSpkRefCfg`. -/
theorem evalDist_runSpkTabCfg_s_le_runSpkRefCfg
    (oa : OracleComp (AdSpec ℓ) Bool) (rem : ℕ) (hq : SM.MakesAtMostQueries oa rem)
    (sRef : GameSt Bytes ℓ) (L : List (Pt × BitVec 256)) (abort : Bool) (tr : Tr)
    (hinv : SpkRefInv P (KeyPair.generate P.C s).publicKey sRef)
    (hcodec : P.codec = protoSignalCodec)
    (hrt : CryptoGames.LibsignalSM.Proofs.RoundTrip.RtHyp P ℓ) (hts : TransShort sRef)
    (post : Bool → GameSt Bytes ℓ → Bool)
    (hpost : ∀ ck0 b' s', post b' (patchGameSpk P.C s ck0 s') = post b' s') :
    𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun ck0 =>
      runSpkTabCfg cfg Dh s oa (patchGameSpk P.C s ck0 sRef) L tr post] {true} ≤
    𝒟[runSpkRefCfg cfg Dh s oa sRef L abort tr post] {true} +
      (rem : ℝ≥0∞) * eps0IdealUnit P.C.F := by
  induction oa using OracleComp.inductionOn generalizing rem sRef L abort tr with
  | pure a =>
    simp only [runSpkTabCfg_pure, runSpkRefCfg_pure, hpost,
      OracleComp.evalDist_bind_const ($ᵗ BitVec 256)]
    cases abort <;> [exact le_self_add; cases post a sRef <;> simp]
  | query_bind t k ih =>
    cases abort with
    | true => rw [evalDist_runSpkRefCfg_true]; exact (evalDist_true_le_one _).trans le_self_add
    | false =>
      rw [SM.MakesAtMostQueries, isQueryBoundP_query_bind_iff] at hq
      simp only [runSpkTabCfg_bind_query, runSpkRefCfg_bind_query]
      rcases t with u | ((((q_tr | q_ch) | ⟨Q, c⟩) | ⟨Q, c⟩) | q_corr)
      · dsimp only [spkStepCfgImpl, spkRefCfgImpl, spkFlagCfgImpl]
        simp only [stateT_lift_run_any, bind_assoc, pure_bind]
        rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256)]
        exact bind_evalDist_true_le_of_support _ _ _ _ fun a _ =>
          ih a rem (by simpa [SM.MakesAtMostQueries] using hq.2 a) sRef L false tr hinv hts
      · have hpos : 0 < rem := hq.1.resolve_left (by simp)
        dsimp only [spkStepCfgImpl, spkRefCfgImpl, spkFlagCfgImpl, StateT.run_mk]
        simp only [cfg.transmitStep_patchGameSpk s _ (KeyPair.generate P.C s).publicKey sRef tr q_tr hinv,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map]
        rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) (cfg.transmitStep q_tr sRef tr)]
        exact (bind_evalDist_true_le_of_support _ _ _ _ fun z hz =>
          ih z.1.1 (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 z.1.1) z.1.2 L false z.2
            (cfg.transmitStep_support_spkRefInv _ sRef tr q_tr hinv z hz)
            (cfg.transmitStep_support_transShort hrt sRef tr q_tr hts z hz)).trans
          (add_le_add le_rfl (rem_mul_add_one hpos _).1)
      · have hpos : 0 < rem := hq.1.resolve_left (by simp)
        dsimp only [spkStepCfgImpl, spkRefCfgImpl, spkFlagCfgImpl, StateT.run_mk]
        simp only [cfg.challStep_patchGameSpk s _ (KeyPair.generate P.C s).publicKey sRef tr q_ch hinv,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map]
        rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) (cfg.challStep q_ch sRef tr)]
        exact (bind_evalDist_true_le_of_support _ _ _ _ fun z hz =>
          ih z.1.1 (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 z.1.1) z.1.2 L false z.2
            (cfg.challStep_support_spkRefInv _ sRef tr q_ch hinv z hz)
            (cfg.challStep_support_transShort hrt sRef tr q_ch hts z hz)).trans
          (add_le_add le_rfl (rem_mul_add_one hpos _).1)
      · have hpos : 0 < rem := hq.1.resolve_left (by simp)
        have hq' : ∀ a, SM.MakesAtMostQueries (k a) (rem - 1) :=
          fun a => by simpa [SM.MakesAtMostQueries] using hq.2 a
        by_cases hspk : isAliceSpkQuery P (KeyPair.generate P.C s).publicKey Q (sRef.st .A) c = true
        · dsimp only [spkStepCfgImpl, spkRefCfgImpl, spkFlagCfgImpl, deliverSpkFlagCfg]
          simp only [StateT.run_mk,
            show ∀ ck0, (patchGameSpk P.C s ck0 sRef).win = sRef.win from fun _ => rfl,
            show ∀ ck0, (patchGameSpk P.C s ck0 sRef).inTransit Q.other c = sRef.inTransit Q.other c from fun _ => rfl]
          by_cases hw : sRef.win = true
          · simp only [hw, ↓reduceIte, pure_bind]
            exact (ih none (rem - 1) (hq' none) sRef L false _ hinv hts).trans
              (add_le_add le_rfl (rem_mul_add_one hpos _).1)
          simp only [hw, Bool.false_eq_true, ↓reduceIte]
          cases h_in : sRef.inTransit Q.other c with
          | none =>
            simp only [pure_bind]
            exact (ih none (rem - 1) (hq' none) sRef L false _ hinv hts).trans
              (add_le_add le_rfl (rem_mul_add_one hpos _).1)
          | some r =>
            have hstep_ref : ∀ rc, stepReceiveRef P ℓ Dh encT decT s sRef Q c rc L = pure (none, L) := by
              have hQ : Q = .A := by unfold isAliceSpkQuery at hspk; simp only [Bool.and_eq_true, beq_iff_eq] at hspk; exact hspk.1.1
              subst hQ; intro rc; unfold stepReceiveRef; rw [spkRefInv_party_eq hinv .A]; simp [hspk]
            simp only [bind_assoc, pure_bind, hstep_ref, OracleComp.evalDist_bind_const ($ᵗ BitVec 256)]
            exact evalDist_spkTab_le_ref_of_hspk cfg Dh s sRef L Q c (cfg.onDeliver tr (Q, c) (some .rejected))
              rem hpos hinv (Bool.eq_false_iff.mpr hw) hspk (ct_length_lt_of_inTransit hts Q.other c r h_in)
              post k _ (fun _ _ => by simp)
              (ih (some .rejected) (rem - 1) (hq' (some .rejected)) sRef L false _ hinv hts)
        · have hnspk := Bool.eq_false_iff.mpr hspk
          have hstep_eq : ∀ ck0,
              ((spkStepCfgImpl cfg Dh s (.inr (.inl (.inl (.inr (Q, c)))))).run
                (patchGameSpk P.C s ck0 sRef, L, tr) >>= fun r =>
                runSpkTabCfg cfg Dh s (k r.1) r.2.1 r.2.2.1 r.2.2.2 post) =
              ((deliverSpkRefCfg cfg Dh s (Q, c)).run (sRef, L, false, tr) >>= fun r =>
                runSpkTabCfg cfg Dh s (k r.1) (patchGameSpk P.C s ck0 r.2.1) r.2.2.1 r.2.2.2.2 post) :=
            fun ck0 => by
              rw [← spkBadCfgImpl_run_bind_fst cfg Dh s (.inr (.inl (.inl (.inr (Q, c)))))
                (patchGameSpk P.C s ck0 sRef) L false tr]
              dsimp only [spkBadCfgImpl, spkFlagCfgImpl]
              change (deliverSpkBadCfg cfg Dh s (Q, c)).run _ >>= _ = _
              rw [deliverSpkBadCfg_patchGameSpk_of_not_spk cfg Dh s s ck0 sRef Q c L false tr
                hinv hnspk hnspk]
              simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
          simp only [hstep_eq, spkRefCfgImpl, spkFlagCfgImpl]
          change _ ≤ 𝒟[(deliverSpkRefCfg cfg Dh s (Q, c)).run (sRef, L, false, tr) >>= _] {true} + _
          rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256)
            ((deliverSpkRefCfg cfg Dh s (Q, c)).run (sRef, L, false, tr))]
          exact (bind_evalDist_true_le_of_support _ _ _ _ fun r hr => by
            have hsupp := deliverSpkRefCfg_support_inv cfg Dh s sRef Q c L false tr hinv r hr
            rw [hsupp.2]
            exact ih r.1 (rem - 1) (hq' r.1) r.2.1 r.2.2.1 false r.2.2.2.2 hsupp.1
              (deliverSpkRefCfg_support_transShort cfg Dh s sRef Q c L false tr hts r hr)).trans
            (add_le_add le_rfl (rem_mul_add_one hpos _).1)
      · have hpos : 0 < rem := hq.1.resolve_left (by simp)
        have hq' : ∀ a, SM.MakesAtMostQueries (k a) (rem - 1) :=
          fun a => by simpa [SM.MakesAtMostQueries] using hq.2 a
        by_cases hspk : isAliceSpkQuery P (KeyPair.generate P.C s).publicKey Q (sRef.st .A) c = true
        · dsimp only [spkStepCfgImpl, spkRefCfgImpl, spkFlagCfgImpl, injectSpkFlagCfg]
          simp only [StateT.run_mk,
            show ∀ ck0, ((patchGameSpk P.C s ck0 sRef).win ||
                ((patchGameSpk P.C s ck0 sRef).inTransit Q.other c).isSome ||
                !((patchGameSpk P.C s ck0 sRef).safeInj 3) ||
                !(ratchetKeyAdmissible protoSignalCodec decT encT c)) =
              (sRef.win || (sRef.inTransit Q.other c).isSome || !(sRef.safeInj 3) ||
                !(ratchetKeyAdmissible protoSignalCodec decT encT c)) from fun _ => rfl]
          by_cases hg : (sRef.win || (sRef.inTransit Q.other c).isSome || !(sRef.safeInj 3) ||
              !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = true
          · simp only [hg, ↓reduceIte, pure_bind]
            exact (ih none (rem - 1) (hq' none) sRef L false tr hinv hts).trans
              (add_le_add le_rfl (rem_mul_add_one hpos _).1)
          · have hwF : sRef.win = false := by
              simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hg; exact hg.1.1.1
            have hc32 : c.length < 2 ^ 32 := by
              cases htry : SignalMessage.tryFrom P.codec c with
              | error _ => unfold isAliceSpkQuery at hspk; rw [htry] at hspk; simp at hspk
              | ok msg =>
                refine ratchetKeyAdmissible_length_lt_of_tryFrom P.codec decT encT c msg ?_ htry
                rw [hcodec]; simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hg
                exact hg.2
            have hstep_ref : ∀ rc, stepReceiveRef P ℓ Dh encT decT s sRef Q c rc L = pure (none, L) := by
              have hQ : Q = .A := by unfold isAliceSpkQuery at hspk; simp only [Bool.and_eq_true, beq_iff_eq] at hspk; exact hspk.1.1
              subst hQ; intro rc; unfold stepReceiveRef; rw [spkRefInv_party_eq hinv .A]; simp [hspk]
            simp only [hg, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, hstep_ref,
              OracleComp.evalDist_bind_const ($ᵗ BitVec 256)]
            exact evalDist_spkTab_le_ref_of_hspk cfg Dh s sRef L Q c tr rem hpos hinv hwF hspk hc32
              post k _ (fun _ _ => by simp)
              (ih (some .rejected) (rem - 1) (hq' (some .rejected)) sRef L false tr hinv hts)
        · have hnspk := Bool.eq_false_iff.mpr hspk
          have hstep_eq : ∀ ck0,
              ((spkStepCfgImpl cfg Dh s (.inr (.inl (.inr (Q, c))))).run
                (patchGameSpk P.C s ck0 sRef, L, tr) >>= fun r =>
                runSpkTabCfg cfg Dh s (k r.1) r.2.1 r.2.2.1 r.2.2.2 post) =
              ((injectSpkRefCfg (P := P) (decT := decT) (encT := encT) (qep := qep) Dh s
                (Q, c)).run (sRef, L, false, tr) >>= fun r =>
                runSpkTabCfg cfg Dh s (k r.1) (patchGameSpk P.C s ck0 r.2.1) r.2.2.1 r.2.2.2.2 post) :=
            fun ck0 => by
              rw [← spkBadCfgImpl_run_bind_fst cfg Dh s (.inr (.inl (.inr (Q, c))))
                (patchGameSpk P.C s ck0 sRef) L false tr]
              dsimp only [spkBadCfgImpl, spkFlagCfgImpl]
              change (injectSpkBadCfg (P := P) (decT := decT) (encT := encT) (qep := qep) Dh s (Q, c)).run _ >>= _ = _
              rw [injectSpkBadCfg_patchGameSpk_of_not_spk Dh s s ck0 sRef Q c L false tr
                hinv hnspk hnspk]
              simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
          simp only [hstep_eq, spkRefCfgImpl, spkFlagCfgImpl]
          change _ ≤ 𝒟[(injectSpkRefCfg (P := P) (decT := decT) (encT := encT) (qep := qep) Dh s
            (Q, c)).run (sRef, L, false, tr) >>= _] {true} + _
          rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256)
            ((injectSpkRefCfg (P := P) (decT := decT) (encT := encT) (qep := qep) Dh s
              (Q, c)).run (sRef, L, false, tr))]
          exact (bind_evalDist_true_le_of_support _ _ _ _ fun r hr => by
            have hsupp := injectSpkRefCfg_support_inv (P := P) (decT := decT) (encT := encT)
              (qep := qep) Dh s sRef Q c L false tr hinv r hr
            rw [hsupp.2]
            exact ih r.1 (rem - 1) (hq' r.1) r.2.1 r.2.2.1 false r.2.2.2.2 hsupp.1
              (injectSpkRefCfg_support_transShort (P := P) (decT := decT) (encT := encT)
                (qep := qep) Dh s sRef Q c L false tr hts r hr)).trans
            (add_le_add le_rfl (rem_mul_add_one hpos _).1)
      · have hpos : 0 < rem := hq.1.resolve_left (by simp)
        dsimp only [spkStepCfgImpl, spkRefCfgImpl, spkFlagCfgImpl]; unfold corrSpkRefCfg
        by_cases hbad : badSpkCorrA decT encT sRef q_corr = true
        · simp only [StateT.run_mk, hbad, Bool.false_or, bind_assoc, pure_bind]
          rw [bind_eq_of_support ((SM.corrR (CfgR ℓ decT encT) q_corr).run sRef) _
            (measurableSet_singleton _) fun us _ => evalDist_runSpkRefCfg_true cfg Dh s (k us.1) us.2 L tr post]
          exact (evalDist_true_le_one _).trans le_self_add
        · have hbadF := Bool.eq_false_iff.mpr hbad
          simp only [StateT.run_mk, hbadF, Bool.false_or,
            corrR_patchGameSpk_of_badSpkCorrA_false P decT encT s _ (KeyPair.generate P.C s).publicKey
              sRef q_corr hinv hbadF,
            map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map]
          rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) ((SM.corrR (CfgR ℓ decT encT) q_corr).run sRef)]
          exact (bind_evalDist_true_le_of_support _ _ _ _ fun us hus =>
            ih us.1 (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 us.1) us.2 L false tr
              (corrR_support_spkRefInv P decT encT _ sRef q_corr hinv us hus)
              (corrR_support_transShort _ sRef q_corr hts us hus)).trans
            (add_le_add le_rfl (rem_mul_add_one hpos _).1)

private theorem spkRefCfg_le_spkCombCfg_not_spk_aux {α : Type} (encPt : Pt → Bytes)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (ck0 : BitVec 256) (sRef : GameSt Bytes ℓ) (Q : Party) (c : Bytes)
    (rem : ℕ) (hpos : 0 < rem) (post : Bool → GameSt Bytes ℓ → Bool)
    (mRef : ProbComp (α × SpkRefCfgSt Pt Tr ℓ)) (mBad : BitVec 256 → ProbComp (α × SpkRefCfgSt Pt Tr ℓ))
    (k : α → OracleComp (AdSpec ℓ) Bool)
    (hSupp : ∀ r ∈ support mRef, r.2.2.2.1 = false ∧
      𝒟[runSpkRefCfg cfg Dh s (k r.1) r.2.1 r.2.2.1 false r.2.2.2.2 post] {true} ≤
        𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
          runSpkCombCfg cfg Dh s (k r.1) (patchGameSpk P.C x ck0 r.2.1) r.2.2.1 false r.2.2.2.2 post] {true} +
        ((rem - 1 : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh)
    (hPatch : ∀ x, isAliceSpkQuery P (KeyPair.generate P.C x).publicKey Q (sRef.st .A) c = false →
      mBad x = (fun r => (r.1, (patchGameSpk P.C x ck0 r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2))) <$> mRef) :
    𝒟[mRef >>= fun r => runSpkRefCfg cfg Dh s (k r.1) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 post] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x => mBad x >>= fun r =>
        runSpkCombCfg cfg Dh s (k r.1) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 post] {true} +
      (rem : ℝ≥0∞) * hop2GuessUnit Dh := by
  have h1 : 𝒟[mRef >>= fun r => runSpkRefCfg cfg Dh s (k r.1) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 post] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x => mRef >>= fun r =>
        runSpkCombCfg cfg Dh s (k r.1) (patchGameSpk P.C x ck0 r.2.1) r.2.2.1 false r.2.2.2.2 post] {true} +
      ((rem - 1 : ℕ) : ℝ≥0∞) * hop2GuessUnit Dh := by
    rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) mRef]
    exact bind_evalDist_true_le_of_support _ _ _ _ fun r hr => by rw [(hSupp r hr).1]; exact (hSupp r hr).2
  have h2 : 𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x => mRef >>= fun r =>
        runSpkCombCfg cfg Dh s (k r.1) (patchGameSpk P.C x ck0 r.2.1) r.2.2.1 false r.2.2.2.2 post] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x => mBad x >>= fun r =>
        runSpkCombCfg cfg Dh s (k r.1) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2 post] {true} +
      hop2GuessUnit Dh := by
    refine (bind_apply_le_add_of_evalDist_le_on_good ($ᵗ BitVec 256 : ProbComp (BitVec 256)) _ _
      (fun x => isAliceSpkQuery P (KeyPair.generate P.C x).publicKey Q (sRef.st .A) c) fun x hnx => ?_).trans
      (add_le_add le_rfl (isAliceSpkQuery_prob_le_hop2GuessUnit P Dh encPt decT encT hX hdec Q (sRef.st .A) c))
    rw [hPatch x hnx]; simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    exact le_of_eq (congrArg (fun m => 𝒟[m] {true})
      (bind_congr_of_support _ _ _ fun r hr => by rw [(hSupp r hr).1]))
  exact (h1.trans (add_le_add h2 le_rfl)).trans_eq (by rw [add_assoc, (rem_mul_add_one hpos (hop2GuessUnit Dh)).2])

theorem evalDist_runSpkRefCfg_le_runSpkCombCfg_x (encPt : Pt → Bytes)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (ck0 : BitVec 256) (oa : OracleComp (AdSpec ℓ) Bool) (rem : ℕ) (hq : SM.MakesAtMostQueries oa rem)
    (sRef : GameSt Bytes ℓ) (L : List (Pt × BitVec 256)) (abort : Bool) (tr : Tr)
    (hinv : SpkRefInv P (KeyPair.generate P.C s).publicKey sRef)
    (post : Bool → GameSt Bytes ℓ → Bool)
    (hpost : ∀ x b' s', post b' (patchGameSpk P.C x ck0 s') = post b' s') :
    𝒟[runSpkRefCfg cfg Dh s oa sRef L abort tr post] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
        runSpkCombCfg cfg Dh s oa (patchGameSpk P.C x ck0 sRef) L abort tr post] {true} +
      (rem : ℝ≥0∞) * hop2GuessUnit Dh := by
  induction oa using OracleComp.inductionOn generalizing rem sRef L abort tr with
  | pure a =>
    simp only [runSpkRefCfg_pure, runSpkCombCfg_pure, hpost,
      OracleComp.evalDist_bind_const ($ᵗ BitVec 256)]
    exact le_self_add
  | query_bind t k ih =>
    cases abort with
    | true =>
      rw [bind_eq_of_support _ _ (measurableSet_singleton _) fun x _ =>
        evalDist_runSpkCombCfg_true cfg Dh s _ (patchGameSpk P.C x ck0 sRef) L tr post]
      exact (evalDist_true_le_one _).trans le_self_add
    | false =>
      rw [SM.MakesAtMostQueries, isQueryBoundP_query_bind_iff] at hq
      rw [runSpkRefCfg_bind_query]; simp only [runSpkCombCfg_bind_query]
      rcases t with u | ((((q_tr | q_ch) | ⟨Q, c⟩) | ⟨Q, c⟩) | q_corr)
      · dsimp only [spkRefCfgImpl, spkBadCfgImpl, spkFlagCfgImpl]
        simp only [stateT_lift_run_any, bind_assoc, pure_bind]
        rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256)]
        exact bind_evalDist_true_le_of_support _ _ _ _ fun a _ =>
          ih a rem (by simpa [SM.MakesAtMostQueries] using hq.2 a) sRef L false tr hinv
      · have hpos : 0 < rem := hq.1.resolve_left (by simp)
        dsimp only [spkRefCfgImpl, spkBadCfgImpl, spkFlagCfgImpl, StateT.run_mk]
        simp only [cfg.transmitStep_patchGameSpk _ ck0 (KeyPair.generate P.C s).publicKey sRef tr q_tr hinv,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map]
        rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) (cfg.transmitStep q_tr sRef tr)]
        exact (bind_evalDist_true_le_of_support _ _ _ _ fun z hz =>
          ih z.1.1 (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 z.1.1) z.1.2 L false z.2
            (cfg.transmitStep_support_spkRefInv _ sRef tr q_tr hinv z hz)).trans
          (add_le_add le_rfl (rem_mul_add_one hpos _).1)
      · have hpos : 0 < rem := hq.1.resolve_left (by simp)
        dsimp only [spkRefCfgImpl, spkBadCfgImpl, spkFlagCfgImpl, StateT.run_mk]
        simp only [cfg.challStep_patchGameSpk _ ck0 (KeyPair.generate P.C s).publicKey sRef tr q_ch hinv,
          map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map]
        rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) (cfg.challStep q_ch sRef tr)]
        exact (bind_evalDist_true_le_of_support _ _ _ _ fun z hz =>
          ih z.1.1 (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 z.1.1) z.1.2 L false z.2
            (cfg.challStep_support_spkRefInv _ sRef tr q_ch hinv z hz)).trans
          (add_le_add le_rfl (rem_mul_add_one hpos _).1)
      · have hpos : 0 < rem := hq.1.resolve_left (by simp)
        have hq' : ∀ a, SM.MakesAtMostQueries (k a) (rem - 1) :=
          fun a => by simpa [SM.MakesAtMostQueries] using hq.2 a
        dsimp only [spkRefCfgImpl, spkBadCfgImpl, spkFlagCfgImpl]
        by_cases hspk_s : isAliceSpkQuery P (KeyPair.generate P.C s).publicKey Q (sRef.st .A) c = true
        · have hQ : Q = .A := by cases Q <;> [rfl; simp [isAliceSpkQuery] at hspk_s]
          subst hQ; unfold deliverSpkFlagCfg
          simp only [StateT.run_mk,
            show ∀ x, (patchGameSpk P.C x ck0 sRef).win = sRef.win from fun _ => rfl,
            show ∀ x, (patchGameSpk P.C x ck0 sRef).inTransit Party.A.other c =
              sRef.inTransit Party.A.other c from fun _ => rfl]
          by_cases hw : sRef.win = true
          · simp only [hw, ↓reduceIte, pure_bind]
            exact (ih none (rem - 1) (hq' none) sRef L false _ hinv).trans
              (add_le_add le_rfl (rem_mul_add_one hpos _).1)
          simp only [hw, Bool.false_eq_true, ↓reduceIte]
          cases sRef.inTransit Party.A.other c with
          | none =>
            simp only [pure_bind]
            exact (ih none (rem - 1) (hq' none) sRef L false _ hinv).trans
              (add_le_add le_rfl (rem_mul_add_one hpos _).1)
          | some _ =>
            have hAp : (sRef.st .A).party = .A := spkRefInv_party_eq hinv .A
            unfold stepReceiveRef
            simp only [show ((sRef.st .A).party == .B && (sRef.st .A).epoch == 0) = false by simp [hAp],
              Bool.false_eq_true, ↓reduceIte, hspk_s, bind_assoc, pure_bind,
              OracleComp.evalDist_bind_const ($ᵗ BitVec 256)]
            refine (ih (some .rejected) (rem - 1) (hq' (some .rejected)) sRef L false _ hinv).trans
              ((add_le_add (bind_evalDist_true_mono ($ᵗ BitVec 256) _ _ fun x _ =>
                const_le_bind_uniform _ _ fun rc => ?_) le_rfl).trans
                (add_le_add le_rfl (rem_mul_add_one hpos _).1))
            unfold stepReceiveSpk
            rw [show (((patchGameSpk P.C x ck0 sRef).st .A).party == .B &&
                ((patchGameSpk P.C x ck0 sRef).st .A).epoch == 0) = false by
              simp only [patchGameSpk, patchGameState, patchGamePub, patchAlice_party,
                patchAlicePub_party, hAp]; rfl]
            simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
            cases (sessionSchemeU P ℓ).receive ((patchGameSpk P.C x ck0 sRef).st .A) c rc with
            | none => simp only [pure_bind]; exact le_rfl
            | some _ =>
              simp only [Bool.false_or, hop2BadAt_patchGameSpk_eq_isAliceSpkQuery P s x ck0 sRef c hinv,
                hspk_s, pure_bind, evalDist_runSpkCombCfg_true]
              exact evalDist_true_le_one _
        · exact spkRefCfg_le_spkCombCfg_not_spk_aux cfg Dh s encPt hX hdec ck0 sRef Q c rem hpos
            post _ _ k
            (fun r hr =>
              let hs := deliverSpkRefCfg_support_inv cfg Dh s sRef Q c L false tr hinv r hr
              ⟨hs.2, ih r.1 (rem - 1) (hq' r.1) r.2.1 r.2.2.1 false r.2.2.2.2 hs.1⟩)
            (fun x hnx => deliverSpkBadCfg_patchGameSpk_of_not_spk cfg Dh s x ck0 sRef Q c L false tr
              hinv (Bool.eq_false_iff.mpr hspk_s) hnx)
      · have hpos : 0 < rem := hq.1.resolve_left (by simp)
        have hq' : ∀ a, SM.MakesAtMostQueries (k a) (rem - 1) :=
          fun a => by simpa [SM.MakesAtMostQueries] using hq.2 a
        dsimp only [spkRefCfgImpl, spkBadCfgImpl, spkFlagCfgImpl]
        by_cases hspk_s : isAliceSpkQuery P (KeyPair.generate P.C s).publicKey Q (sRef.st .A) c = true
        · have hQ : Q = .A := by cases Q <;> [rfl; simp [isAliceSpkQuery] at hspk_s]
          subst hQ; unfold injectSpkFlagCfg
          simp only [StateT.run_mk,
            show ∀ x, ((patchGameSpk P.C x ck0 sRef).win ||
                ((patchGameSpk P.C x ck0 sRef).inTransit Party.A.other c).isSome ||
                !((patchGameSpk P.C x ck0 sRef).safeInj 3) ||
                !(ratchetKeyAdmissible protoSignalCodec decT encT c)) =
              (sRef.win || (sRef.inTransit Party.A.other c).isSome || !(sRef.safeInj 3) ||
                !(ratchetKeyAdmissible protoSignalCodec decT encT c)) from fun _ => rfl]
          by_cases hg : (sRef.win || (sRef.inTransit Party.A.other c).isSome || !(sRef.safeInj 3) ||
              !(ratchetKeyAdmissible protoSignalCodec decT encT c)) = true
          · simp only [hg, ↓reduceIte, pure_bind]
            exact (ih none (rem - 1) (hq' none) sRef L false tr hinv).trans
              (add_le_add le_rfl (rem_mul_add_one hpos _).1)
          · have hAp : (sRef.st .A).party = .A := spkRefInv_party_eq hinv .A
            unfold stepReceiveRef
            simp only [hg, Bool.false_eq_true, ↓reduceIte,
              show ((sRef.st .A).party == .B && (sRef.st .A).epoch == 0) = false by simp [hAp],
              hspk_s, bind_assoc, pure_bind, OracleComp.evalDist_bind_const ($ᵗ BitVec 256)]
            refine (ih (some .rejected) (rem - 1) (hq' (some .rejected)) sRef L false tr hinv).trans
              ((add_le_add (bind_evalDist_true_mono ($ᵗ BitVec 256) _ _ fun x _ =>
                const_le_bind_uniform _ _ fun rc => ?_) le_rfl).trans
                (add_le_add le_rfl (rem_mul_add_one hpos _).1))
            unfold stepReceiveSpk
            rw [show (((patchGameSpk P.C x ck0 sRef).st .A).party == .B &&
                ((patchGameSpk P.C x ck0 sRef).st .A).epoch == 0) = false by
              simp only [patchGameSpk, patchGameState, patchGamePub, patchAlice_party,
                patchAlicePub_party, hAp]; rfl]
            simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
            cases (sessionSchemeU P ℓ).receive ((patchGameSpk P.C x ck0 sRef).st .A) c rc with
            | none => simp only [pure_bind]; exact le_rfl
            | some _ =>
              dsimp only; rw [Bool.false_or, hop2BadAt_patchGameSpk_eq_isAliceSpkQuery P s x ck0 sRef c hinv, hspk_s]
              split <;> [simp only [pure_bind, evalDist_runSpkCombCfg_true];
                (split <;> simp only [pure_bind, evalDist_runSpkCombCfg_true])] <;>
                exact evalDist_true_le_one _
        · exact spkRefCfg_le_spkCombCfg_not_spk_aux cfg Dh s encPt hX hdec ck0 sRef Q c rem hpos
            post _ _ k
            (fun r hr =>
              let hs := injectSpkRefCfg_support_inv (P := P) (decT := decT) (encT := encT)
                (qep := qep) Dh s sRef Q c L false tr hinv r hr
              ⟨hs.2, ih r.1 (rem - 1) (hq' r.1) r.2.1 r.2.2.1 false r.2.2.2.2 hs.1⟩)
            (fun x hnx => injectSpkBadCfg_patchGameSpk_of_not_spk Dh s x ck0 sRef Q c L false tr
              hinv (Bool.eq_false_iff.mpr hspk_s) hnx)
      · have hpos : 0 < rem := hq.1.resolve_left (by simp)
        dsimp only [spkRefCfgImpl, spkBadCfgImpl, spkFlagCfgImpl]; unfold corrSpkRefCfg
        by_cases hbad : badSpkCorrA decT encT sRef q_corr = true
        · simp only [StateT.run_mk, badSpkCorrA_patchGameSpk, hbad, Bool.false_or, bind_assoc, pure_bind]
          rw [bind_eq_of_support _ _ (measurableSet_singleton _) fun x _ =>
            bind_eq_of_support _ _ (measurableSet_singleton _) fun us _ =>
              evalDist_runSpkCombCfg_true cfg Dh s (k us.1) us.2 L tr post]
          exact (evalDist_true_le_one _).trans le_self_add
        · have hbadF := Bool.eq_false_iff.mpr hbad
          simp only [StateT.run_mk, badSpkCorrA_patchGameSpk, hbadF, Bool.false_or,
            corrR_patchGameSpk_of_badSpkCorrA_false P decT encT _ ck0 (KeyPair.generate P.C s).publicKey
              sRef q_corr hinv hbadF,
            map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map]
          rw [OracleComp.evalDist_bind_bind_swap ($ᵗ BitVec 256) ((SM.corrR (CfgR ℓ decT encT) q_corr).run sRef)]
          exact (bind_evalDist_true_le_of_support _ _ _ _ fun us hus =>
            ih us.1 (rem - 1) (by simpa [SM.MakesAtMostQueries] using hq.2 us.1) us.2 L false tr
              (corrR_support_spkRefInv P decT encT _ sRef q_corr hinv us hus)).trans
            (add_le_add le_rfl (rem_mul_add_one hpos _).1)

/-- Couples `runSpkRefCfg` to `runSpkTabCfg` in world `x` plus `runSpkBadCfg` and guessing term. -/
theorem evalDist_runSpkRefCfg_le_runSpkTabCfg_x_add_bad (encPt : Pt → Bytes)
    (hX : X25519RealizesDh P.C Dh encPt encT) (hdec : ∀ T, decT (encT T) = some T)
    (ck0 : BitVec 256) (oa : OracleComp (AdSpec ℓ) Bool) (rem : ℕ) (hq : SM.MakesAtMostQueries oa rem)
    (sRef : GameSt Bytes ℓ) (L : List (Pt × BitVec 256)) (abort : Bool) (tr : Tr)
    (hinv : SpkRefInv P (KeyPair.generate P.C s).publicKey sRef)
    (post : Bool → GameSt Bytes ℓ → Bool)
    (hpost : ∀ x b' s', post b' (patchGameSpk P.C x ck0 s') = post b' s') :
    𝒟[runSpkRefCfg cfg Dh s oa sRef L abort tr post] {true} ≤
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
        runSpkTabCfg cfg Dh s oa (patchGameSpk P.C x ck0 sRef) L tr post] {true} +
      𝒟[($ᵗ BitVec 256 : ProbComp (BitVec 256)) >>= fun x =>
        runSpkBadCfg cfg Dh s oa (patchGameSpk P.C x ck0 sRef) L abort tr] {true} +
      (rem : ℝ≥0∞) * hop2GuessUnit Dh :=
  (evalDist_runSpkRefCfg_le_runSpkCombCfg_x cfg Dh s encPt hX hdec ck0 oa rem hq sRef L abort tr
    hinv post hpost).trans
    (add_le_add (evalDist_runSpkCombCfg_le_add cfg Dh s oa (fun x => patchGameSpk P.C x ck0 sRef)
      L abort tr post) le_rfl)

end SpkCfgLemmas

end HInit

end CryptoVerification.E2E.SpkHop1
