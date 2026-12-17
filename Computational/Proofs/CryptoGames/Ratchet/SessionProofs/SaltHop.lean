/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.LibsignalShortDefs
public import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.WireHop -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.FSAEAD.Theorem5On -- proof-setup: allow-public-import
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.ProstCodec.MsgAeadCorrect
import Computational.Proofs.CryptoGames.FSAEAD.CellForgery
import Computational.Proofs.CryptoGames.FSAEAD.HybridOT
import Computational.Proofs.SpecLemmas.Session.ACD19.SM.Theorem8And12Statements
import LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalWireRoundTrip -- proof-setup: allow-public-import

/-!
# Proof of the salt hop `lAeadR_otcca`

**Checked by Lean.** Proves `lAeadR_otcca` (DEV-LS25) by showing that the real-PRF branch of `lSaltRed` matches `otccaGameAdIdeal lIdeal` for `lAeadR`, together with multi-slot salt-PRF and MAC-forgery hybrid bounds.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace CryptoGames.LibsignalSM.Proofs.SaltHop

open Ratchet LibsignalInst LibsignalSession HMAC HKDF CBC LibsignalAead SM SM.Construction CKA
  AEADScheme MACScheme WireAEAD FSAEAD

variable {Pt : Type} [DecidableEq Pt]

abbrev AD (Pt : Type) := ℕ × (Header Pt × LibsignalMsgPublicPart)
abbrev Ct := LibsignalCiphertextWithSalt32
abbrev AState (Pt : Type) := OTCCAState (BitVec 256) (AD Pt) Ct
abbrev PState := PRFState (BitVec 256) Salt32 DerivedMessageKeys

local notation "ChalSt" => Option (AD Pt × Ct)
local notation "PRFSpec" => unifSpec + prfSpec Salt32 DerivedMessageKeys
local notation "OTAdv" ℓ => OTCCAAdversary (AD Pt) (Plain ℓ) Ct

@[expose] def pImpl (F : ShaState → List (BitVec 8) → ShaState) :
    QueryImpl PRFSpec (StateT PState ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT PState ProbComp)
    + prfEval (lSaltPRF32 F)

@[local simp] private theorem simulateQ_pImpl_liftM_run (F : ShaState → List (BitVec 8) → ShaState)
    {α : Type} (oa : ProbComp α) (pst : PState) :
    (simulateQ (pImpl F) (liftM oa : OracleComp PRFSpec α)).run pst = oa >>= fun a => pure (a, pst) := by
  simp [pImpl, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]

@[local simp] private theorem simulateQ_pImpl_evalQuery_false (F : ShaState → List (BitVec 8) → ShaState)
    (salt : Salt32) (key : BitVec 256) (tbl : List (Salt32 × DerivedMessageKeys)) :
    (simulateQ (pImpl F) (evalQuery (Input := Salt32) (Tag := DerivedMessageKeys) salt)).run
      { key, b := false, table := tbl } =
      pure (deriveMessageKeys F salt (keyToBytes32 key), { key, b := false, table := tbl }) := by
  simp [pImpl, evalQuery, prfEval, lSaltPRF32]

theorem boolDist_bind_coin_false (μ ν₁ ν₂ : ProbComp Bool) :
    𝒟[ν₁].boolDist 𝒟[ν₂] =
      2 * 𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => (if b then μ else ν₁) >>= fun z => pure (b == z)].boolDist
        𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => (if b then μ else ν₂) >>= fun z => pure (b == z)] := by
  have hgame : ∀ ν : ProbComp Bool,
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => (if b then μ else ν) >>= fun z => pure (b == z)] {true} =
        (𝒟[μ] {true} + 𝒟[ν] {false}) / 2 := fun ν => by
    rw [CryptoGames.CellForgery.bind_apply_fin, Fintype.sum_bool]
    have hfalse : 𝒟[ν >>= fun z => pure (false == z)] {true} = 𝒟[ν] {false} := by
      rw [CryptoGames.CellForgery.bind_apply_fin, Fintype.sum_bool]; simp
    have hcoin : ∀ b : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {b} = 2⁻¹ := fun _ => by simp
    simp only [↓reduceIte, Bool.true_beq, bind_pure, Bool.false_eq_true, hfalse, hcoin, ← add_mul, div_eq_mul_inv]
  rw [← ENNReal.toReal_eq_toReal_iff' (Measure.boolDist_ne_top _ _)
      (mul_ne_top ofNat_ne_top (Measure.boolDist_ne_top _ _)),
    Measure.toReal_boolDist, ENNReal.toReal_mul, Measure.toReal_boolDist, hgame ν₁, hgame ν₂]
  have h1 := congrArg ENNReal.toReal (Measure.apply_true_add_apply_false_eq_one 𝒟[ν₁])
  have h2 := congrArg ENNReal.toReal (Measure.apply_true_add_apply_false_eq_one 𝒟[ν₂])
  simp only [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ENNReal.toReal_one, ENNReal.toReal_div, ENNReal.toReal_ofNat] at h1 h2 ⊢
  rw [show (𝒟[ν₁] {true}).toReal - (𝒟[ν₂] {true}).toReal =
      -(2 * (((𝒟[μ] {true}).toReal + (𝒟[ν₁] {false}).toReal) / 2 -
        ((𝒟[μ] {true}).toReal + (𝒟[ν₂] {false}).toReal) / 2)) by linarith,
    abs_neg, abs_mul, abs_two]

section Core

variable (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

local notation "sId" => lIdeal C codec ℓ encT
local notation "sAe" => lAeadR C codec ℓ encT idOf
local notation "sAeK" => lAeadK C codec ℓ encT idOf

@[expose] def aImpl :
    QueryImpl (unifSpec + otccaSpec (AD Pt) (Plain ℓ) Ct) (StateT (AState Pt) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (AState Pt) ProbComp)
    + ((sAe).otccaEncryptAdIdeal sId + (sAe).otccaDecrypt)

local notation "aI" => aImpl C codec ℓ encT idOf

private def saltRedImpl (b : Bool) :
    QueryImpl (unifSpec + otccaSpec (AD Pt) (Plain ℓ) Ct) (StateT ChalSt (OracleComp PRFSpec))
  | .inl n => StateT.lift (OracleSpec.query (spec := PRFSpec) (.inl n))
  | .inr (.inl ⟨a, m⟩) => do
    if (← get).isSome then return none
    let mk ← StateT.lift (evalQuery (Input := Salt32) (Tag := DerivedMessageKeys) a.2.2.salt)
    let e ← if b then StateT.lift (liftM (sId a)) else pure ((sAeK).enc mk ((a.1, a.2.1), a.2.2) m)
    set (some (a, e)); return some e
  | .inr (.inr ⟨a, e⟩) => do
    if b || (← get) == some (a, e) || e.2 ≠ a.2.2.salt then return none
    let mk ← StateT.lift (evalQuery (Input := Salt32) (Tag := DerivedMessageKeys) a.2.2.salt)
    return (sAeK).dec mk ((a.1, a.2.1), a.2.2) e

private theorem aImpl_inl (n : ℕ) (s : AState Pt) :
    (aI (.inl n)).run s =
      (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp (Fin (n + 1))) >>= fun u => pure (u, s) := by
  simp [aImpl]

private theorem aImpl_enc (a : AD Pt) (m : Plain ℓ) (s : AState Pt) :
    (aI (.inr (.inl (a, m)))).run s = ((sAe).otccaEncryptAdIdeal sId (a, m)).run s := by
  simp [aImpl]

private theorem aImpl_dec (a : AD Pt) (e : Ct) (s : AState Pt) :
    (aI (.inr (.inr (a, e)))).run s = ((sAe).otccaDecrypt (a, e)).run s := by
  simp [aImpl]

private theorem runSaltRed_eq (b : Bool) (key : BitVec 256)
    {α : Type} (oa : OracleComp (unifSpec + otccaSpec (AD Pt) (Plain ℓ) Ct) α) :
    ∀ (chal : ChalSt),
      (fun r : (α × ChalSt) × PState => r.1.1) <$>
        (simulateQ (pImpl C.F) ((simulateQ (saltRedImpl C codec ℓ encT idOf b) oa).run chal)).run
          { key, b := false, table := [] } =
      Prod.fst <$> (simulateQ aI oa).run { key, b, chal } := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; simp
  | query_bind q k ih =>
    intro chal
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    rcases q with n | ⟨a, m⟩ | ⟨a, e⟩
    · rw [aImpl_inl]
      simp only [saltRedImpl, StateT.run_lift, simulateQ_bind, simulateQ_query,
        OracleQuery.input_query, OracleQuery.cont_query, id_map, StateT.run_bind, pImpl,
        QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        StateT.run_monadLift, simulateQ_pure, StateT.run_pure, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u chal
    · rcases chal with _ | ⟨a₀, e₀⟩
      · cases b
        · rw [aImpl_enc]; simp [saltRedImpl, otccaEncryptAdIdeal, lAeadR, lAead]; exact ih _ _
        · rw [aImpl_enc]; simp [saltRedImpl, otccaEncryptAdIdeal]; exact bind_congr fun e => ih (some e) (some (a, e))
      · rw [aImpl_enc]; simp [saltRedImpl, otccaEncryptAdIdeal]; exact ih none (some (a₀, e₀))
    · cases b
      · by_cases hchal : chal = some (a, e)
        · rw [aImpl_dec]; simp [saltRedImpl, otccaDecrypt, hchal]; exact ih none (some (a, e))
        · by_cases hsalt : e.2 = a.2.2.salt
          · rw [aImpl_dec]; simp [saltRedImpl, otccaDecrypt, hchal, hsalt, lAeadR, lAead]; exact ih _ chal
          · rw [aImpl_dec]; simp [saltRedImpl, otccaDecrypt, hsalt, lAeadR, lAead]; exact ih none chal
      · rw [aImpl_dec]; simp [saltRedImpl, otccaDecrypt]; exact ih none chal

theorem evalDist_otccaGameWith_eq_branch_false (B : OTAdv ℓ) :
    𝒟[(sAe).otccaGameAdIdeal sId B] = 𝒟[MACScheme.branch (lSaltPRF32 C.F) false (lSaltRed C codec ℓ encT idOf B)] := by
  have hbranch : MACScheme.branch (lSaltPRF32 C.F) false (lSaltRed C codec ℓ encT idOf B) =
      (do let key ← $ᵗ (BitVec 256); let b ← $ᵗ Bool
          let b' ← (simulateQ aI B).run' { key, b }; return b == b') := by
    unfold MACScheme.branch lSaltRed
    refine bind_congr fun key => ?_
    change (Prod.fst <$> (simulateQ (pImpl C.F) (do
        let b ← (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp PRFSpec Bool)
        let b' ← (simulateQ (saltRedImpl C codec ℓ encT idOf b) B).run' none
        return b == b')).run { key, b := false, table := [] }) = _
    simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind,
      simulateQ_pImpl_liftM_run, simulateQ_map, bind_assoc, pure_bind]
    refine bind_congr fun b => ?_
    simpa [Functor.map_map, map_eq_bind_pure_comp] using
      congrArg ((b == ·) <$> ·) (runSaltRed_eq C codec ℓ encT idOf b key B none)
  rw [hbranch]; unfold otccaGameAdIdeal
  exact OracleComp.evalDist_bind_bind_swap ($ᵗ Bool) ($ᵗ (BitVec 256)) _

/-! ## Multi-slot salt-PRF hop -/

open WireHop FSAEAD.Thm5 CryptoGames.Lazy

local notation "sI" => slotSaltImpl C codec ℓ encT idOf
local notation "sINF" => slotSaltImplNF C codec ℓ encT idOf
local notation "sRun" => saltRun C codec ℓ encT idOf
local notation "sRunNF" => saltRunNF C codec ℓ encT idOf

private theorem slotSaltImpl_run_map (b : Bool) {α : Type} (oa : OracleComp (QSpecS Pt ℓ) α) (st : SaltSt Pt) :
    (simulateQ (sI b) oa).run { chal := st.chal, table := st.table } =
      Prod.map id (fun s : SaltSt Pt => ({ chal := s.chal, table := s.table } : SaltSlotSt Pt)) <$>
        (simulateQ (saltImpl C codec ℓ encT idOf b) oa).run st := by
  have := LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc.run_map (sI b) (saltImpl C codec ℓ encT idOf b)
    (fun s : SaltSt Pt => ({ chal := s.chal, table := s.table } : SaltSlotSt Pt))
    (fun _ => True) (fun t s _ => ⟨?_, fun _ _ => trivial⟩) oa st trivial
  · simpa using this
  rcases t with n | ⟨a, m⟩ | ⟨a, e⟩
  · simp [slotSaltImpl, saltImpl, EtMProof.coin]
  · by_cases hc : s.chal.isSome = true
    · simp [slotSaltImpl, saltImpl, hc]
    · simp only [slotSaltImpl, saltImpl, slotKeyOf, sKeyOf, sSlot, StateT.run_bind,
        StateT.run_get, StateT.run_mk, pure_bind, hc, Bool.false_eq_true, ↓reduceIte, map_bind]
      cases s.table.lookup a.2.2.salt <;> cases b <;> simp [StateT.run_lift, bind_map_left, map_pure]
  · by_cases hs : e.2 ≠ a.2.2.salt
    · simp [slotSaltImpl, saltImpl, hs]
    · simp only [slotSaltImpl, saltImpl, slotKeyOf, sKeyOf, sSlot, hs, ↓reduceIte,
        StateT.run_bind, StateT.run_get, StateT.run_mk, pure_bind]
      by_cases hbc : (b || (s.chal == some (a, e))) = true
      · simp [hbc]
      · simp only [hbc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_mk, StateT.run_pure, map_bind]
        cases s.table.lookup a.2.2.salt <;> simp

theorem slotSaltImpl_fst_eq_saltRun (b : Bool) (B : OTAdv ℓ) :
    Prod.fst <$> (simulateQ (sI b) B).run {} = sRun b B := by
  rw [slotSaltImpl_run_map C codec ℓ encT idOf b B {}, Functor.map_map]; rfl

private theorem slotSaltImplNF_run_map (b : Bool) {α : Type} (oa : OracleComp (QSpecS Pt ℓ) α) (st : SaltSt Pt) :
    (simulateQ (sINF b) oa).run { chal := st.chal, table := st.table } =
      Prod.map id (fun s : SaltSt Pt => ({ chal := s.chal, table := s.table } : SaltSlotSt Pt)) <$>
        (simulateQ (saltImplNF C codec ℓ encT idOf b) oa).run st := by
  have := LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc.run_map (sINF b) (saltImplNF C codec ℓ encT idOf b)
    (fun s : SaltSt Pt => ({ chal := s.chal, table := s.table } : SaltSlotSt Pt))
    (fun _ => True) (fun t s _ => ⟨?_, fun _ _ => trivial⟩) oa st trivial
  · simpa using this
  rcases t with n | ⟨a, m⟩ | ⟨a, e⟩
  · simp [slotSaltImplNF, saltImplNF, EtMProof.coin]
  · by_cases hc : s.chal.isSome = true
    · simp [slotSaltImplNF, saltImplNF, hc]
    · simp only [slotSaltImplNF, saltImplNF, slotKeyOf, sKeyOf, StateT.run_bind,
        StateT.run_get, StateT.run_mk, pure_bind, hc, Bool.false_eq_true, ↓reduceIte, map_bind]
      cases s.table.lookup a.2.2.salt <;> cases b <;> simp [StateT.run_lift, bind_map_left, map_pure]
  · by_cases hs : e.2 ≠ a.2.2.salt
    · simp [slotSaltImplNF, saltImplNF, hs]
    · have his : isSlotChalSalt s.chal a.2.2.salt = isChalSalt s.chal a.2.2.salt := rfl
      simp only [slotSaltImplNF, saltImplNF, slotKeyOf, sKeyOf, hs, ↓reduceIte,
        StateT.run_bind, StateT.run_get, pure_bind, his]
      by_cases hbc : (b || !(isChalSalt s.chal a.2.2.salt) || (s.chal == some (a, e))) = true
      · simp [hbc]
      · simp only [hbc, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_mk, StateT.run_pure, map_bind]
        cases s.table.lookup a.2.2.salt <;> simp

theorem slotSaltImplNF_fst_eq_saltRunNF (b : Bool) (B : OTAdv ℓ) :
    Prod.fst <$> (simulateQ (sINF b) B).run {} = sRunNF b B := by
  rw [slotSaltImplNF_run_map C codec ℓ encT idOf b B {}, Functor.map_map]; rfl

theorem evalDist_aImpl_true_eq_saltRun_true (key : BitVec 256) (B : OTAdv ℓ) :
    𝒟[Prod.fst <$> (simulateQ aI B).run { key, b := true, chal := none }] = 𝒟[sRun true B] := by
  rw [← slotSaltImpl_fst_eq_saltRun]
  have aux : ∀ (oa : OracleComp (QSpecS Pt ℓ) Bool) (chal : ChalSt) (st : SaltSlotSt Pt), st.chal = chal →
      𝒟[Prod.fst <$> (simulateQ aI oa).run { key, b := true, chal }] =
        𝒟[Prod.fst <$> (simulateQ (sI true) oa).run st] := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _; simp
    | query_bind q k ih =>
      intro chal st hchal
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, map_bind]
      rcases q with n | ⟨a, m⟩ | ⟨a, e⟩
      · simp only [aImpl_inl, slotSaltImpl, QueryImpl.liftTarget_apply,
          QueryImpl.ofLift_apply, StateT.run_monadLift, bind_assoc, pure_bind]
        exact evalDist_bind_congr _ _ _ fun u => ih u chal st hchal
      · rcases chal with _ | ⟨a₀, e₀⟩
        · have hc : st.chal.isSome = false := by simp [hchal]
          simp only [aImpl_enc, otccaEncryptAdIdeal, slotSaltImpl, StateT.run_bind, StateT.run_get,
            pure_bind, hc, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_lift,
            StateT.run_monadLift, StateT.run_set, StateT.run_modify, StateT.run_pure, bind_assoc]
          symm
          refine (evalDist_bind_congr_support _ _
            (fun _ => sId a >>= fun e =>
              Prod.fst <$> (simulateQ aI (k (some e))).run { key, b := true, chal := some (a, e) })
            fun ⟨_, st₁⟩ _ => evalDist_bind_congr _ _ _ fun e =>
              (ih (some e) (some (a, e)) { st₁ with chal := some (a, e) } rfl).symm).trans
            (OracleComp.evalDist_bind_const _ _)
        · have hc : st.chal.isSome = true := by simp [hchal]
          rw [aImpl_enc]; simp [otccaEncryptAdIdeal, slotSaltImpl, hc]; exact ih none _ st hchal
      · by_cases hs : e.2 ≠ a.2.2.salt <;>
          (rw [aImpl_dec]; simp [otccaDecrypt, slotSaltImpl, hs]; exact ih none chal st hchal)
  exact aux B none {} rfl

theorem evalDist_multiOtBranch_true_eq_slotLift_slotSaltImpl_true (N : ℕ) (B : OTAdv ℓ) :
    𝒟[multiOtBranch sId sAe true N B] =
      𝒟[Prod.fst <$> (simulateQ (slotLift (sI true)) B).run (fun _ => {})] := by
  have aux : ∀ (oa : OracleComp (QSpecS Pt ℓ) Bool)
      (st₁ : ℕ → IndexedOtccaState (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Ct)
      (st₂ : ℕ → SaltSlotSt Pt), (∀ i, (st₁ i).b = true) → (∀ i, (st₁ i).chal = (st₂ i).chal) →
      𝒟[Prod.fst <$> (simulateQ (slotLift aI) oa).run st₁] =
        𝒟[Prod.fst <$> (simulateQ (slotLift (sI true)) oa).run st₂] := by
    intro oa; induction oa using OracleComp.inductionOn with
    | pure _ => intro _ _ _ _; simp
    | query_bind q k ih =>
      intro st₁ st₂ hb hchal
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, StateT.run_bind, map_bind]
      rcases q with n | ⟨a, m⟩ | ⟨a, e⟩
      · simp only [slotLift_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
          StateT.run_monadLift, bind_assoc, pure_bind]
        exact evalDist_bind_congr _ _ _ fun u => ih u st₁ st₂ hb hchal
      · simp only [slotLift_inr, slotLiftOtcca, StateT.run_mk, bind_assoc]
        have hst₁ : st₁ a.1 = { key := (st₁ a.1).key, b := true, chal := (st₂ a.1).chal } := by
          rw [← hb a.1, ← hchal a.1]
        rw [hst₁]; rcases hc : (st₂ a.1).chal with _ | ⟨a₀, e₀⟩
        · have hcf : (st₂ a.1).chal.isSome = false := by simp [hc]
          simp only [aImpl_enc, otccaEncryptAdIdeal, slotSaltImpl, StateT.run_bind, StateT.run_get,
            pure_bind, hcf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, StateT.run_lift,
            StateT.run_monadLift, StateT.run_set, StateT.run_modify, StateT.run_pure, bind_assoc]
          symm
          refine (evalDist_bind_congr_support _ _
            (fun _ => sId a >>= fun e =>
              Prod.fst <$> (simulateQ (slotLift aI) (k (some e))).run
                (Function.update st₁ a.1 { key := (st₁ a.1).key, b := true, chal := some (a, e) }))
            fun ⟨_, _⟩ _ => evalDist_bind_congr _ _ _ fun e =>
              (ih (some e) _ _
                (fun i => if hi : i = a.1 then by subst hi; simp else by simp [Function.update_of_ne hi, hb i])
                (fun i => if hi : i = a.1 then by subst hi; simp else by simp [Function.update_of_ne hi, hchal i])).symm).trans
            (OracleComp.evalDist_bind_const _ _)
        · have hct : (st₂ a.1).chal.isSome = true := by simp [hc]
          simp only [aImpl_enc, otccaEncryptAdIdeal, slotSaltImpl, StateT.run_bind, StateT.run_get,
            pure_bind, hct, Option.isSome_some, ↓reduceIte, StateT.run_pure]
          rw [show Function.update st₁ a.1 { key := (st₁ a.1).key, b := true, chal := some (a₀, e₀) } = st₁ by
            rw [← hc, ← hst₁, Function.update_eq_self], Function.update_eq_self]
          exact ih none st₁ st₂ hb hchal
      · simp only [slotLift_inr, slotLiftOtcca, StateT.run_mk, bind_assoc]
        have hdec : (aI (.inr (.inr (a, e)))).run (st₁ a.1) = pure (none, st₁ a.1) := by
          simp [aImpl, otccaDecrypt, hb a.1]
        rw [hdec, pure_bind, Function.update_eq_self]
        by_cases hs : e.2 ≠ a.2.2.salt <;>
          (simp [slotSaltImpl, hs]; exact ih none st₁ st₂ hb hchal)
  unfold multiOtBranch
  refine (evalDist_bind_congr ($ᵗ (BitVec 256)) _ _ fun K₀ =>
    (evalDist_bind_congr (sampleKeys N) _ _ fun ks =>
      aux B (initOStM true K₀ ks) (fun _ => {}) (fun _ => rfl) (fun _ => rfl)).trans
    (OracleComp.evalDist_bind_const _ _)).trans (OracleComp.evalDist_bind_const _ _)

private theorem otccaBranch_false_boolDist_saltRun_false (B : OTAdv ℓ) :
    𝒟[do let key ← $ᵗ (BitVec 256); Prod.fst <$> (simulateQ aI B).run { key, b := false, chal := none }].boolDist
      𝒟[sRun false B] =
      2 * (lSaltPRF32 C.F).prfAdvantage (lSaltRed C codec ℓ encT idOf B) := by
  let μ := sRun true B
  let ν₁ := do let key ← $ᵗ (BitVec 256); Prod.fst <$> (simulateQ aI B).run { key, b := false, chal := none }
  let ν₂ := sRun false B
  have hbrF : 𝒟[MACScheme.branch (lSaltPRF32 C.F) false (lSaltRed C codec ℓ encT idOf B)] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => (if b then μ else ν₁) >>= fun z => pure (b == z)] := by
    rw [← evalDist_otccaGameWith_eq_branch_false]; unfold otccaGameAdIdeal
    refine evalDist_bind_congr ($ᵗ Bool) _ _ fun b => ?_
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, ν₁, StateT.run'_eq, map_eq_bind_pure_comp, bind_assoc]; rfl
    · simp only [↓reduceIte, μ, StateT.run'_eq, Bool.true_beq, bind_pure]
      exact (evalDist_bind_congr ($ᵗ (BitVec 256)) _ _ fun key =>
        evalDist_aImpl_true_eq_saltRun_true C codec ℓ encT idOf key B).trans (OracleComp.evalDist_bind_const _ _)
  have hbrT : 𝒟[MACScheme.branch (lSaltPRF32 C.F) true (lSaltRed C codec ℓ encT idOf B)] =
      𝒟[($ᵗ Bool : ProbComp Bool) >>= fun b => (if b then μ else ν₂) >>= fun z => pure (b == z)] := by
    unfold MACScheme.branch
    have hkey : ∀ key : BitVec 256,
        (simulateQ (prfImpl C.F) (lSaltRed C codec ℓ encT idOf B)).run' { key, b := true } =
          (($ᵗ Bool : ProbComp Bool) >>= fun b => (if b then μ else ν₂) >>= fun z => pure (b == z)) := fun key => by
      change (simulateQ (prfImpl C.F) (do
        let b ← $ᵗ Bool; let b' ← (simulateQ (lSaltRedImpl C codec ℓ encT idOf b) B).run' none; return b == b')).run'
          { key, b := true } = _
      simp only [StateT.run'_eq, simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map, map_bind,
        simulateQ_prfImpl_liftM, StateT.run_monadLift, bind_assoc, pure_bind, simulateQ_pure, StateT.run_pure]
      refine bind_congr fun b => ?_
      have hsim := congrArg (· >>= fun b' => pure (b == b')) (lSaltRed_simulateQ_eq C codec ℓ encT idOf b key B {})
      cases b <;> simpa [saltRun, saltFull, map_eq_bind_pure_comp, bind_assoc, μ, ν₂] using hsim
    change 𝒟[do let key ← $ᵗ (BitVec 256); (simulateQ (prfImpl C.F) (lSaltRed C codec ℓ encT idOf B)).run' { key, b := true }] = _
    simp only [hkey, OracleComp.evalDist_bind_const]
  rw [boolDist_bind_coin_false μ ν₁ ν₂, ← hbrF, ← hbrT, MACScheme.prfAdvantage_eq_boolDist, Measure.boolDist_comm]

/-- Multi-slot hybrid between `otImpl false` and `slotSaltImpl false` at step `k`. -/
def saltHyb (N k : ℕ) (B : OTAdv ℓ) : ProbComp Bool := do
  let K₀ ← $ᵗ (BitVec 256)
  let ks ← sampleKeys (MK := BitVec 256) N
  Prod.fst <$> (simulateQ (hybSlot (otImpl sId sAe) (sI false) k) B).run (initOStM false K₀ ks, fun _ => {})

local notation "sHyb" => saltHyb C codec ℓ encT idOf

theorem saltHyb_zero (N : ℕ) (B : OTAdv ℓ) : sHyb N 0 B = multiOtBranch sId sAe false N B := by
  unfold saltHyb multiOtBranch; refine bind_congr fun _ => bind_congr fun _ => ?_; rw [hybSlot_zero, Functor.map_map]

theorem evalDist_saltHyb_self (N : ℕ) (B : OTAdv ℓ)
    (hoff : B.IsQueryBoundP (fun t => multiOffRange N t = true) 0) :
    𝒟[sHyb N N B] = 𝒟[Prod.fst <$> (simulateQ (slotLift (sI false)) B).run (fun _ => {})] := by
  unfold saltHyb
  have h : ∀ (K₀ : BitVec 256) (ks : List (BitVec 256)),
      Prod.fst <$> (simulateQ (hybSlot (otImpl sId sAe) (sI false) N) B).run (initOStM false K₀ ks, fun _ => {}) =
      Prod.fst <$> (simulateQ (slotLift (sI false)) B).run (fun _ => {}) := fun K₀ ks => by
    simpa only [Functor.map_map] using congrArg (Prod.fst <$> ·)
      (hybSlot_eq_slotLift_of_offRange _ _ N B hoff (initOStM false K₀ ks) (fun _ => ({} : SaltSlotSt Pt)))
  simp only [h, OracleComp.evalDist_bind_const]

theorem evalDist_saltHyb_step_left {N k : ℕ} (hk : k < N) (B : OTAdv ℓ) :
    𝒟[sHyb N k B] =
      𝒟[do let key ← $ᵗ (BitVec 256)
           Prod.fst <$> (simulateQ aI (slotSaltRed C codec ℓ encT idOf N k B)).run { key, b := false, chal := none }] := by
  let ot := otImpl sId sAe
  have hinl : ∀ n s, (ot (.inl n)).run s = (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= fun u => pure (u, s) :=
    fun _ _ => by simp [ot, otImpl]
  have hred : ∀ key : BitVec 256,
      DEq (Prod.fst <$> (simulateQ aI (slotSaltRed C codec ℓ encT idOf N k B)).run { key, b := false, chal := none })
        (do let K₀ ← $ᵗ (BitVec 256); let ks ← sampleKeys (MK := BitVec 256) N
            Prod.fst <$> (simulateQ (hybSlot ot (sI false) k) B).run (initOStM false K₀ (ks.set k key), fun _ => {})) := fun key => by
    have hlift : ∀ {β : Type} (p : ProbComp β),
        (simulateQ ot (liftM p : OracleComp (IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) Ct) β)).run
          { key, b := false, chal := none } = (fun a => (a, ({ key, b := false, chal := none } : AState Pt))) <$> p :=
      fun p => simulateQ_liftM_run_of_inl ot hinl p _
    change DEq (Prod.fst <$> (simulateQ ot (slotSaltRed C codec ℓ encT idOf N k B)).run _) _
    unfold slotSaltRed
    simp only [simulateQ_bind, StateT.run_bind, map_bind, hlift, bind_map_left]
    refine DEq.bind_right ($ᵗ (BitVec 256)) fun K₀ => DEq.bind_right_supp (sampleKeys N) fun ks hks => DEq.of_eq ?_
    have h := congrArg (Prod.fst <$> ·) (hybSlot_step_left ot (sI false) hinl k B (initOStM false K₀ ks) (fun _ => {})
      { key, b := false, chal := none })
    rw [update_initOStM false K₀ ks k key (by rw [length_mem_support_sampleKeys hks]; exact hk)] at h
    simpa only [simulateQ_map, StateT.run_map, Functor.map_map] using h
  refine DEq.evalDist_eq (DEq.symm ((DEq.bind_right ($ᵗ (BitVec 256)) hred).trans ?_))
  unfold saltHyb
  exact (DEq.swap ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) _).trans
    (DEq.bind_right ($ᵗ (BitVec 256)) fun K₀ => sampleKeys_set_deq hk fun ks =>
      Prod.fst <$> (simulateQ (hybSlot ot (sI false) k) B).run (initOStM false K₀ ks, fun _ => {}))

theorem saltHyb_step_right (N k : ℕ) (B : OTAdv ℓ) :
    sHyb N (k + 1) B = sRun false (slotSaltRed C codec ℓ encT idOf N k B) := by
  rw [← slotSaltImpl_fst_eq_saltRun]
  have hinl : ∀ n (s : SaltSlotSt Pt), (sI false (.inl n)).run s =
      (liftM (OracleSpec.query (spec := unifSpec) n) : ProbComp _) >>= fun u => pure (u, s) :=
    fun _ _ => by simp [slotSaltImpl]
  have hlift : ∀ {β : Type} (p : ProbComp β),
      (simulateQ (sI false) (liftM p : OracleComp (IndexedOtccaSpec (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) Ct) β)).run {} =
        (fun a => (a, ({} : SaltSlotSt Pt))) <$> p :=
    fun p => simulateQ_liftM_run_of_inl (sI false) hinl p {}
  unfold saltHyb slotSaltRed
  simp only [simulateQ_bind, StateT.run_bind, map_bind, hlift, bind_map_left]
  refine bind_congr fun K₀ => bind_congr fun ks => ?_
  simpa only [simulateQ_map, StateT.run_map, Functor.map_map, Function.update_eq_self] using
    (congrArg (Prod.fst <$> ·) (hybSlot_step_right _ _ hinl k B (initOStM false K₀ ks) (fun _ => {}) {})).symm

theorem multiOtBranch_false_boolDist_multiSalt_false (N : ℕ) (B : OTAdv ℓ)
    (hoff : B.IsQueryBoundP (fun t => multiOffRange N t = true) 0) :
    𝒟[multiOtBranch sId sAe false N B].boolDist
      𝒟[Prod.fst <$> (simulateQ (slotLift (sI false)) B).run (fun _ => {})] ≤
      ∑ k ∈ Finset.range N,
        2 * (lSaltPRF32 C.F).prfAdvantage (lSaltRed C codec ℓ encT idOf (slotSaltRed C codec ℓ encT idOf N k B)) := by
  rw [← saltHyb_zero C codec ℓ encT idOf N B, ← evalDist_saltHyb_self C codec ℓ encT idOf N B hoff]
  refine (Measure.boolDist_le_sum_range (fun k => 𝒟[sHyb N k B]) N).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [evalDist_saltHyb_step_left C codec ℓ encT idOf (Finset.mem_range.mp hk) B,
    saltHyb_step_right C codec ℓ encT idOf N k B, otccaBranch_false_boolDist_saltRun_false]

end Core

/-! ## Global multi-slot MAC forgery hop -/

namespace KeyedHop

open CryptoGames.LibsignalSM.Proofs.WireHop FSAEAD.Thm5 CryptoGames.Lazy

section Keyed

variable {A M C' S κ : Type} [DecidableEq κ]

@[expose] def slotLiftOtccaK (sk : ℕ × A → κ)
    (impl : QueryImpl (FSAEAD.Thm5.IndexedOtccaSpec A M C') (StateT S ProbComp)) :
    QueryImpl (AEADScheme.otccaSpec (ℕ × A) M C') (StateT (κ → S) ProbComp)
  | .inl (h, msg) => StateT.mk fun σ => do
      let (r, s') ← (impl (.inr (.inl (h, msg)))).run (σ (sk h))
      pure (r, Function.update σ (sk h) s')
  | .inr (h, e) => StateT.mk fun σ => do
      let (r, s') ← (impl (.inr (.inr (h, e)))).run (σ (sk h))
      pure (r, Function.update σ (sk h) s')

@[expose] def slotLiftK (sk : ℕ × A → κ)
    (impl : QueryImpl (FSAEAD.Thm5.IndexedOtccaSpec A M C') (StateT S ProbComp)) :
    QueryImpl (FSAEAD.Thm5.IndexedOtccaSpec A M C') (StateT (κ → S) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (κ → S) ProbComp) + slotLiftOtccaK sk impl

@[simp] theorem slotLiftK_inl (sk : ℕ × A → κ)
    (impl : QueryImpl (FSAEAD.Thm5.IndexedOtccaSpec A M C') (StateT S ProbComp)) (n : ℕ) :
    slotLiftK sk impl (.inl n) = (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (κ → S) ProbComp) n := rfl

@[simp] theorem slotLiftK_inr (sk : ℕ × A → κ)
    (impl : QueryImpl (FSAEAD.Thm5.IndexedOtccaSpec A M C') (StateT S ProbComp))
    (q : (AEADScheme.otccaSpec (ℕ × A) M C').Domain) :
    slotLiftK sk impl (.inr q) = slotLiftOtccaK sk impl q := rfl

theorem slotLiftK_fst (impl : QueryImpl (FSAEAD.Thm5.IndexedOtccaSpec A M C') (StateT S ProbComp)) :
    slotLiftK Prod.fst impl = FSAEAD.Thm5.slotLift impl := by
  funext q; rcases q with _ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

end Keyed

variable {κ : Type} [DecidableEq κ]

abbrev MSaltStK (κ Pt : Type) := κ → SaltSlotSt Pt

@[expose] def mKeyOfFK (i : κ) (salt : Salt32) : StateT (MSaltStK κ Pt × Bool) ProbComp DerivedMessageKeys :=
  StateT.mk fun (st, f) =>
    (fun p : DerivedMessageKeys × SaltSlotSt Pt => (p.1, (Function.update st i p.2, f))) <$>
      (slotKeyOf salt).run (st i)

private def mKeyOfLazyK (i₀ : κ) (s₀ : Salt32) (i : κ) (salt : Salt32) :
    StateT ((MSaltStK κ Pt × Bool) × Option DerivedMessageKeys) ProbComp DerivedMessageKeys :=
  if i = i₀ ∧ salt = s₀ then getSlotKey else WireHop.onH (mKeyOfFK i salt)

omit [DecidableEq Pt] in
private theorem rc_mKeyOfLazyK (i₀ : κ) (s₀ : Salt32) (i : κ) (salt : Salt32) :
    RC (fillKey (H := MSaltStK κ Pt × Bool)) (mKeyOfLazyK i₀ s₀ i salt) (mKeyOfLazyK i₀ s₀ i salt) := by
  unfold mKeyOfLazyK; split_ifs <;> [exact rc_getSlotKey_self; exact rc_onH _]

private structure MSaltLazySyncK (i₀ : κ) (s₀ : Salt32) (st₁ st₂ : MSaltStK κ Pt) (sl : Option DerivedMessageKeys) : Prop where
  other_slot : ∀ i, i ≠ i₀ → st₁ i = st₂ i
  chal_self : (st₁ i₀).chal = (st₂ i₀).chal
  lk_self : (st₁ i₀).table.lookup s₀ = sl
  lk_other : ∀ s, s ≠ s₀ → (st₁ i₀).table.lookup s = (st₂ i₀).table.lookup s

omit [DecidableEq Pt] in
private theorem MSaltLazySyncK.chal_eq {i₀ : κ} {s₀ : Salt32} {st₁ st₂ : MSaltStK κ Pt} {sl : Option DerivedMessageKeys}
    (h : MSaltLazySyncK i₀ s₀ st₁ st₂ sl) (i : κ) : (st₁ i).chal = (st₂ i).chal := by
  by_cases hi : i = i₀ <;> [subst hi; skip]; exact h.chal_self; rw [h.other_slot i hi]

omit [DecidableEq Pt] in
private theorem MSaltLazySyncK.upd_chal {i₀ : κ} {s₀ : Salt32} {st₁ st₂ : MSaltStK κ Pt} {sl : Option DerivedMessageKeys}
    (h : MSaltLazySyncK i₀ s₀ st₁ st₂ sl) (i : κ) (ch : ChalSt) :
    MSaltLazySyncK i₀ s₀ (Function.update st₁ i { (st₁ i) with chal := ch })
      (Function.update st₂ i { (st₂ i) with chal := ch }) sl :=
  ⟨fun j hj => by
      by_cases hij : j = i
      · subst hij; simp [h.other_slot j hj]
      · simp [Function.update_of_ne hij, h.other_slot j hj],
   by by_cases hi : i = i₀
      · subst hi; simp
      · simp [Function.update_of_ne (Ne.symm hi), h.chal_self],
   by by_cases hi : i = i₀
      · subst hi; simp [h.lk_self]
      · simp [Function.update_of_ne (Ne.symm hi), h.lk_self],
   fun s hs => by
      by_cases hi : i = i₀
      · subst hi; simp [h.lk_other s hs]
      · simp [Function.update_of_ne (Ne.symm hi), h.lk_other s hs]⟩

omit [DecidableEq Pt] in
private theorem mKeyOfFK_run_bind_eq (i₀ : κ) (s₀ : Salt32) (i : κ) (salt : Salt32) {β : Type}
    (st₁ st₂ : MSaltStK κ Pt) (fl : Bool) (sl : Option DerivedMessageKeys)
    (hsync : MSaltLazySyncK i₀ s₀ st₁ st₂ sl)
    (k₁ : DerivedMessageKeys × (MSaltStK κ Pt × Bool) → ProbComp β)
    (k₂ : DerivedMessageKeys × ((MSaltStK κ Pt × Bool) × Option DerivedMessageKeys) → ProbComp β)
    (hk : ∀ mk st₁' st₂' sl', MSaltLazySyncK i₀ s₀ st₁' st₂' sl' → k₁ (mk, (st₁', fl)) = k₂ (mk, ((st₂', fl), sl'))) :
    ((mKeyOfFK i salt).run (st₁, fl) >>= k₁) = ((mKeyOfLazyK i₀ s₀ i salt).run ((st₂, fl), sl) >>= k₂) := by
  unfold mKeyOfLazyK mKeyOfFK slotKeyOf
  by_cases hi : i = i₀
  · subst hi; by_cases hs : salt = s₀
    · subst hs
      simp only [and_self, ↓reduceIte, getSlotKey, StateT.run_mk, hsync.lk_self, bind_map_left]
      cases sl with
      | some mk => simp only [pure_bind, Function.update_eq_self]; exact hk mk st₁ st₂ (some mk) hsync
      | none =>
        simp only [bind_map_left]
        exact bind_congr fun mk => hk mk _ st₂ (some mk)
          ⟨fun j hj => by simp [Function.update_of_ne hj, hsync.other_slot j hj], by simp [hsync.chal_self], by simp,
           fun s hs_ne => by simp [List.lookup, beq_eq_false_iff_ne.mpr hs_ne, hsync.lk_other s hs_ne]⟩
    · simp only [hs, and_false, ↓reduceIte, WireHop.onH, StateT.run_mk, hsync.lk_other salt hs, bind_map_left]
      cases (st₂ i).table.lookup salt with
      | some mk => simp only [pure_bind, Function.update_eq_self]; exact hk mk st₁ st₂ sl hsync
      | none =>
        simp only [bind_map_left]
        exact bind_congr fun mk => hk mk _ _ sl
          ⟨fun j hj => by simp [Function.update_of_ne hj, hsync.other_slot j hj], by simp [hsync.chal_self],
           by simp [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm hs), hsync.lk_self],
           fun s hs_ne => by
             simp only [Function.update_self, List.lookup]
             by_cases hs' : (s == salt) = true <;> simp [hs', hsync.lk_other s hs_ne]⟩
  · have hst_i := hsync.other_slot i hi
    simp only [hi, false_and, ↓reduceIte, WireHop.onH, StateT.run_mk, hst_i, bind_map_left]
    cases (st₂ i).table.lookup salt with
    | some mk =>
      simp only [pure_bind, Function.update_eq_self]; rw [← hst_i, Function.update_eq_self]
      exact hk mk st₁ st₂ sl hsync
    | none =>
      simp only [bind_map_left]
      exact bind_congr fun mk => hk mk _ _ sl
        ⟨fun j hj => by by_cases hij : j = i <;> [subst hij; skip] <;> simp [Function.update_of_ne, *, hsync.other_slot j hj],
         by simp [Function.update_of_ne (Ne.symm hi), hsync.chal_self],
         by simp [Function.update_of_ne (Ne.symm hi), hsync.lk_self],
         fun s hs_ne => by simp [Function.update_of_ne (Ne.symm hi), hsync.lk_other s hs_ne]⟩

@[expose] def SaltSlotTableInvK (sst : SaltSlotSt Pt) : Prop :=
  match sst.chal with
  | none => sst.table = []
  | some (a₀, _) => ∀ s, s ≠ a₀.2.2.salt → sst.table.lookup s = none

@[expose] def MSaltTableInvK (st : MSaltStK κ Pt) : Prop := ∀ i, SaltSlotTableInvK (st i)

omit [DecidableEq Pt] [DecidableEq κ] in
theorem MSaltTableInvK.init : MSaltTableInvK (fun _ : κ => ({} : SaltSlotSt Pt)) := fun _ => rfl

omit [DecidableEq Pt] [DecidableEq κ] in
private theorem MSaltTableInvK.lk_none_cs {st : MSaltStK κ Pt} (hinv : MSaltTableInvK st) (i : κ) {s : Salt32}
    (hcs : isChalSalt (st i).chal s = false) : (st i).table.lookup s = none := by
  have hi := hinv i; unfold SaltSlotTableInvK at hi; unfold isChalSalt at hcs
  cases hch : (st i).chal with
  | none => rw [hch] at hi; simp [hi]
  | some p => rcases p with ⟨a₀, _⟩; rw [hch] at hi hcs; exact hi s (beq_eq_false_iff_ne.mp hcs)

omit [DecidableEq Pt] [DecidableEq κ] in
private theorem MSaltTableInvK.lk_none_uninit {st : MSaltStK κ Pt} (hinv : MSaltTableInvK st) {i : κ}
    (hc : (st i).chal.isSome = false) (s : Salt32) : (st i).table.lookup s = none := by
  have hi := hinv i; unfold SaltSlotTableInvK at hi
  cases hch : (st i).chal with | none => rw [hch] at hi; simp [hi] | some _ => rw [hch] at hc; cases hc

omit [DecidableEq Pt] in
private theorem MSaltTableInvK.enc_step {st : MSaltStK κ Pt} (sk : AD Pt → κ) (a : AD Pt) (e : Ct)
    (mk : DerivedMessageKeys) (hinv : MSaltTableInvK st) (hc : (st (sk a)).chal.isSome = false) :
    MSaltTableInvK (Function.update st (sk a) { chal := some (a, e), table := (a.2.2.salt, mk) :: (st (sk a)).table }) :=
  fun i => by
    by_cases hi : i = sk a
    · subst hi; have ha := hinv (sk a); unfold SaltSlotTableInvK at ha ⊢; simp only [Function.update_self]
      cases hch : (st (sk a)).chal with
      | none => rw [hch] at ha; intro s hs; simp [ha, List.lookup, beq_eq_false_iff_ne.mpr hs]
      | some _ => rw [hch] at hc; cases hc
    · simpa [Function.update_of_ne hi] using hinv i

omit [DecidableEq Pt] in
private theorem MSaltTableInvK.dec_chal_step {st : MSaltStK κ Pt} (i : κ) {salt : Salt32}
    (mk : DerivedMessageKeys) (hinv : MSaltTableInvK st) (hcs : isChalSalt (st i).chal salt = true) :
    MSaltTableInvK (Function.update st i { (st i) with table := (salt, mk) :: (st i).table }) :=
  fun j => by
    by_cases hj : j = i
    · subst hj; have hi := hinv j; unfold SaltSlotTableInvK at hi ⊢; unfold isChalSalt at hcs
      simp only [Function.update_self]
      cases hch : (st j).chal with
      | none => rw [hch] at hcs; cases hcs
      | some p =>
        rcases p with ⟨a₀, _⟩; rw [hch] at hi hcs; have hse := beq_iff_eq.mp hcs; subst hse
        intro s hs; simp [List.lookup, beq_eq_false_iff_ne.mpr hs, hi s hs]
    · simpa [Function.update_of_ne hj] using hinv j

section KeyedCore

variable (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (sk : AD Pt → κ)

local notation "sI" => slotSaltImpl C codec ℓ encT idOf
local notation "sINF" => slotSaltImplNF C codec ℓ encT idOf
local notation "sAeK" => lAeadK C codec ℓ encT idOf

@[expose] def multiSaltFlagNFK : QueryImpl (QSpecS Pt ℓ) (StateT (MSaltStK κ Pt × Bool) ProbComp)
  | .inl n => EtMProof.coin n
  | .inr (.inl ⟨a, m⟩) => do
    let s ← get
    if (s.1 (sk a)).chal.isSome then return none
    let mk ← mKeyOfFK (sk a) a.2.2.salt
    let e := (sAeK).enc mk ((a.1, a.2.1), a.2.2) m
    modify fun (st, f) => (Function.update st (sk a) { (st (sk a)) with chal := some (a, e) }, f)
    return some e
  | .inr (.inr ⟨a, e⟩) => do
    if e.2 ≠ a.2.2.salt then return none
    let s ← get
    if (s.1 (sk a)).chal == some (a, e) then return none
    let mk ← mKeyOfFK (sk a) a.2.2.salt
    if isChalSalt (s.1 (sk a)).chal a.2.2.salt then
      return (sAeK).dec mk ((a.1, a.2.1), a.2.2) e
    else
      modify fun (st, f) => (st, f || ((hmacScheme C.F).tag mk.2 ((lIds idOf a.2.1.1).toList ++ e.1.1) == e.1.2))
      return none

local notation "mFNFK" => multiSaltFlagNFK C codec ℓ encT idOf sk

private theorem multiSaltFlagNFK_flag {α : Type} (oa : OracleComp (QSpecS Pt ℓ) α) (st : MSaltStK κ Pt) (fl : Bool) :
    (simulateQ mFNFK oa).run (st, fl) =
      Prod.map id (fun z : MSaltStK κ Pt × Bool => (z.1, fl || z.2)) <$> (simulateQ mFNFK oa).run (st, false) := by
  have := LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc.run_map mFNFK mFNFK (fun z : MSaltStK κ Pt × Bool => (z.1, fl || z.2))
    (fun _ => True) (fun t z _ => ⟨?_, fun _ _ => trivial⟩) oa (st, false) trivial
  · simpa using this
  rcases t with n | ⟨a, m⟩ | ⟨a, e⟩
  · simp [multiSaltFlagNFK, EtMProof.coin]
  · by_cases hc : (z.1 (sk a)).chal.isSome = true
    · simp [multiSaltFlagNFK, hc]
    · simp [multiSaltFlagNFK, mKeyOfFK, hc]
  · by_cases hs : e.2 ≠ a.2.2.salt
    · simp [multiSaltFlagNFK, hs]
    · by_cases hch : (z.1 (sk a)).chal = some (a, e)
      · simp [multiSaltFlagNFK, hs, hch]
      · by_cases hcs : isChalSalt (z.1 (sk a)).chal a.2.2.salt = true
        · simp [multiSaltFlagNFK, mKeyOfFK, hs, hch, hcs]
        · simp [multiSaltFlagNFK, mKeyOfFK, hs, hch, hcs, Bool.or_assoc]

private theorem multiSaltFlagNFK_flag_or {α : Type} (oa : OracleComp (QSpecS Pt ℓ) α) (st : MSaltStK κ Pt) (fl : Bool) :
    (fun z : α × MSaltStK κ Pt × Bool => z.2.2) <$> (simulateQ mFNFK oa).run (st, fl) =
      (fl || ·) <$> ((fun z : α × MSaltStK κ Pt × Bool => z.2.2) <$> (simulateQ mFNFK oa).run (st, false)) := by
  rw [multiSaltFlagNFK_flag C codec ℓ encT idOf sk oa st fl, Functor.map_map, Functor.map_map]; rfl

private theorem multiSaltFlagNFK_out_fl {α : Type} (oa : OracleComp (QSpecS Pt ℓ) α) (st : MSaltStK κ Pt) (fl : Bool) :
    (fun z : α × MSaltStK κ Pt × Bool => z.1) <$> (simulateQ mFNFK oa).run (st, fl) =
      (fun z : α × MSaltStK κ Pt × Bool => z.1) <$> (simulateQ mFNFK oa).run (st, false) := by
  rw [multiSaltFlagNFK_flag C codec ℓ encT idOf sk oa st fl, Functor.map_map]; rfl

theorem slotLift_slotSaltImpl_false_le_multiSaltFlagNFK
    {α : Type} (oa : OracleComp (QSpecS Pt ℓ) α) (post : α → ProbComp Bool) (x : Bool) :
    ∀ (st : MSaltStK κ Pt),
      𝒟[(simulateQ (slotLiftK sk (sI false)) oa).run st >>= fun z => post z.1] {x} ≤
        𝒟[(simulateQ mFNFK oa).run (st, false) >>= fun z => post z.1] {x} +
        𝒟[(fun z => z.2.2) <$> (simulateQ mFNFK oa).run (st, false)] {true} := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; simp
  | query_bind q k ih =>
    intro st
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, bind_assoc, map_bind]
    rcases q with n | ⟨a, m⟩ | ⟨a, e⟩
    · simp only [slotLiftK_inl, multiSaltFlagNFK, EtMProof.coin, QueryImpl.liftTarget_apply,
        QueryImpl.ofLift_apply, StateT.run_monadLift, bind_assoc, pure_bind]
      exact WireHop.bind_apply_le_add_true _ _ _ _ x fun u => ih u st
    · by_cases hc : (st (sk a)).chal.isSome = true
      · simp [slotLiftK_inr, slotLiftOtccaK, slotSaltImpl, multiSaltFlagNFK, hc]; exact ih none st
      · simp only [slotLiftK_inr, slotLiftOtccaK, slotSaltImpl, multiSaltFlagNFK, mKeyOfFK, slotKeyOf,
          StateT.run_mk, StateT.run_bind, StateT.run_get, pure_bind, hc, Bool.false_eq_true, ↓reduceIte,
          StateT.run_modify, StateT.run_pure, bind_map_left, bind_assoc, Function.update_self, Function.update_idem]
        cases (st (sk a)).table.lookup a.2.2.salt with
        | some _ => simp only [pure_bind]; exact ih _ _
        | none => simp only [bind_map_left]; exact WireHop.bind_apply_le_add_true _ _ _ _ x fun _ => ih _ _
    · by_cases hs : e.2 ≠ a.2.2.salt
      · simp [slotLiftK_inr, slotLiftOtccaK, slotSaltImpl, multiSaltFlagNFK, hs]; exact ih none st
      · simp only [ne_eq, Decidable.not_not] at hs
        by_cases hch : (st (sk a)).chal = some (a, e)
        · simp [slotLiftK_inr, slotLiftOtccaK, slotSaltImpl, multiSaltFlagNFK, hs, hch]; exact ih none st
        · have hchb : ((st (sk a)).chal == some (a, e)) = false := beq_eq_false_iff_ne.mpr hch
          by_cases hcs : isChalSalt (st (sk a)).chal a.2.2.salt = true
          · simp only [slotLiftK_inr, slotLiftOtccaK, slotSaltImpl, multiSaltFlagNFK, mKeyOfFK, slotKeyOf,
              hs, ne_eq, not_true_eq_false, ↓reduceIte, StateT.run_mk, StateT.run_bind, StateT.run_get,
              pure_bind, Bool.false_or, hchb, Bool.false_eq_true, hcs, StateT.run_pure, bind_map_left, bind_assoc]
            cases (st (sk a)).table.lookup a.2.2.salt with
            | some _ => simp only [pure_bind]; exact ih _ _
            | none => simp only [bind_map_left]; exact WireHop.bind_apply_le_add_true _ _ _ _ x fun _ => ih _ _
          · simp only [slotLiftK_inr, slotLiftOtccaK, slotSaltImpl, multiSaltFlagNFK, mKeyOfFK, slotKeyOf,
              hs, ne_eq, not_true_eq_false, ↓reduceIte, StateT.run_mk, StateT.run_bind, StateT.run_get,
              pure_bind, Bool.false_or, hchb, Bool.false_eq_true, hcs, StateT.run_modify, StateT.run_pure,
              bind_map_left, bind_assoc]
            have hstep : ∀ mk st',
                𝒟[(simulateQ (slotLiftK sk (sI false)) (k ((sAeK).dec mk ((a.1, a.2.1), a.2.2) e))).run st' >>= fun z => post z.1] {x} ≤
                𝒟[(simulateQ mFNFK (k none)).run
                    (st', (hmacScheme C.F).tag mk.2 ((lIds idOf a.2.1.1).toList ++ e.1.1) == e.1.2) >>= fun z => post z.1] {x} +
                𝒟[(fun z => z.2.2) <$> (simulateQ mFNFK (k none)).run
                    (st', (hmacScheme C.F).tag mk.2 ((lIds idOf a.2.1.1).toList ++ e.1.1) == e.1.2)] {true} :=
              fun mk st' => by
                rcases htag : ((hmacScheme C.F).tag mk.2 ((lIds idOf a.2.1.1).toList ++ e.1.1) == e.1.2)
                · rw [lAeadK_dec_eq_none_of_tag_false C codec ℓ encT idOf mk a e htag]; exact ih none st'
                · refine le_trans (LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc.apply_le_one _ _) (le_trans (le_of_eq ?_) le_add_self)
                  rw [multiSaltFlagNFK_flag_or C codec ℓ encT idOf sk (k none) st' true,
                    Functor.map_map, map_eq_bind_pure_comp]
                  exact (LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc.const_true_eq_one _).symm
            cases (st (sk a)).table.lookup a.2.2.salt with
            | some mk => simp only [pure_bind]; exact hstep mk _
            | none => simp only [bind_map_left]; exact WireHop.bind_apply_le_add_true _ _ _ _ x fun mk => hstep mk _

private def multiSaltLazyK (i₀ : κ) (s₀ : Salt32) :
    QueryImpl (QSpecS Pt ℓ) (StateT ((MSaltStK κ Pt × Bool) × Option DerivedMessageKeys) ProbComp)
  | .inl n => WireHop.onH (EtMProof.coin n)
  | .inr (.inl ⟨a, m⟩) => do
    let s ← WireHop.onH get
    if (s.1 (sk a)).chal.isSome then return none
    let mk ← mKeyOfLazyK i₀ s₀ (sk a) a.2.2.salt
    let e := (sAeK).enc mk ((a.1, a.2.1), a.2.2) m
    WireHop.onH (modify fun (st, f) => (Function.update st (sk a) { (st (sk a)) with chal := some (a, e) }, f))
    return some e
  | .inr (.inr ⟨a, e⟩) => do
    if e.2 ≠ a.2.2.salt then return none
    let s ← WireHop.onH get
    if (s.1 (sk a)).chal == some (a, e) then return none
    let mk ← mKeyOfLazyK i₀ s₀ (sk a) a.2.2.salt
    if isChalSalt (s.1 (sk a)).chal a.2.2.salt then
      return (sAeK).dec mk ((a.1, a.2.1), a.2.2) e
    else
      WireHop.onH (modify fun (st, f) => (st, f || ((hmacScheme C.F).tag mk.2 ((lIds idOf a.2.1.1).toList ++ e.1.1) == e.1.2)))
      return none

local notation "mLazK" => multiSaltLazyK C codec ℓ encT idOf sk

private theorem multiSaltLazyK_rc (i₀ : κ) (s₀ : Salt32) (t : (QSpecS Pt ℓ).Domain) :
    RC (fillKey (H := MSaltStK κ Pt × Bool)) (mLazK i₀ s₀ t) (mLazK i₀ s₀ t) := by
  have hp : ∀ {α} (a : α), RC (fillKey (H := MSaltStK κ Pt × Bool)) (pure a) (pure a) := RC.pure idem_fillKey
  rcases t with n | ⟨a, m⟩ | ⟨a, e⟩
  · exact rc_onH _
  · dsimp only [multiSaltLazyK]; refine (rc_onH _).bind fun s => ?_
    by_cases hc : (s.1 (sk a)).chal.isSome = true
    · simp only [hc, ↓reduceIte]; exact hp none
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact (rc_mKeyOfLazyK i₀ s₀ (sk a) a.2.2.salt).bind fun _ => (rc_onH _).bind fun _ => hp _
  · dsimp only [multiSaltLazyK]
    by_cases hs : e.2 ≠ a.2.2.salt
    · simp only [hs, ne_eq, not_false_eq_true, ↓reduceIte]; exact hp none
    · simp only [hs, ↓reduceIte]; refine (rc_onH _).bind fun s => ?_
      by_cases hch : ((s.1 (sk a)).chal == some (a, e)) = true
      · simp only [hch, ↓reduceIte]; exact hp none
      · simp only [hch, Bool.false_eq_true, ↓reduceIte]
        refine (rc_mKeyOfLazyK i₀ s₀ (sk a) a.2.2.salt).bind fun _ => ?_
        by_cases hcs : isChalSalt (s.1 (sk a)).chal a.2.2.salt = true
        · simp only [hcs, ↓reduceIte]; exact hp _
        · simp only [hcs, Bool.false_eq_true, ↓reduceIte]; exact (rc_onH _).bind fun _ => hp none

private theorem multiSaltFlagNFK_eq_multiSaltLazy (i₀ : κ) (s₀ : Salt32) {α : Type} (oa : OracleComp (QSpecS Pt ℓ) α) :
    ∀ (st₁ st₂ : MSaltStK κ Pt) (fl : Bool) (sl : Option DerivedMessageKeys),
      MSaltLazySyncK i₀ s₀ st₁ st₂ sl →
      (fun z : α × MSaltStK κ Pt × Bool => (z.1, z.2.2)) <$> (simulateQ mFNFK oa).run (st₁, fl) =
      (fun z : α × (MSaltStK κ Pt × Bool) × Option DerivedMessageKeys => (z.1, z.2.1.2)) <$>
        (simulateQ (mLazK i₀ s₀) oa).run ((st₂, fl), sl) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _ _; simp
  | query_bind q k ih =>
    intro st₁ st₂ fl sl hsync
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    rcases q with n | ⟨a, m⟩ | ⟨a, e⟩
    · simp only [multiSaltLazyK, WireHop.onH, multiSaltFlagNFK, EtMProof.coin, QueryImpl.liftTarget_apply,
        QueryImpl.ofLift_apply, StateT.run_mk, StateT.run_monadLift, bind_map_left, bind_assoc, pure_bind]
      exact bind_congr fun u => ih u st₁ st₂ fl sl hsync
    · by_cases hc : (st₂ (sk a)).chal.isSome = true
      · simp [multiSaltLazyK, WireHop.onH, multiSaltFlagNFK, hc, hsync.chal_eq (sk a) ▸ hc]
        exact ih none st₁ st₂ fl sl hsync
      · have hc₁ : (st₁ (sk a)).chal.isSome = false := hsync.chal_eq (sk a) ▸ Bool.eq_false_iff.mpr hc
        simp only [multiSaltLazyK, WireHop.onH, multiSaltFlagNFK, StateT.run_mk, StateT.run_bind,
          StateT.run_get, pure_bind, hc, hc₁, Bool.false_eq_true, ↓reduceIte, StateT.run_modify,
          StateT.run_pure, map_pure, bind_assoc]
        exact mKeyOfFK_run_bind_eq i₀ s₀ (sk a) a.2.2.salt st₁ st₂ fl sl hsync _ _
          fun _ _ _ sl' hsync' => ih _ _ _ fl sl' (hsync'.upd_chal (sk a) _)
    · by_cases hs : e.2 ≠ a.2.2.salt
      · simp [multiSaltLazyK, multiSaltFlagNFK, hs]; exact ih none st₁ st₂ fl sl hsync
      · by_cases hch : (st₂ (sk a)).chal = some (a, e)
        · simp [multiSaltLazyK, WireHop.onH, multiSaltFlagNFK, hs, hch, hsync.chal_eq (sk a) ▸ hch]
          exact ih none st₁ st₂ fl sl hsync
        · have hchb : ((st₂ (sk a)).chal == some (a, e)) = false := beq_eq_false_iff_ne.mpr hch
          have hchb₁ : ((st₁ (sk a)).chal == some (a, e)) = false := hsync.chal_eq (sk a) ▸ hchb
          simp only [multiSaltLazyK, WireHop.onH, multiSaltFlagNFK, hs, ↓reduceIte, StateT.run_mk,
            StateT.run_bind, StateT.run_get, map_pure, pure_bind, hchb, hchb₁, Bool.false_eq_true, bind_assoc]
          refine mKeyOfFK_run_bind_eq i₀ s₀ (sk a) a.2.2.salt st₁ st₂ fl sl hsync _ _
            fun _ st₁' st₂' sl' hsync' => ?_
          by_cases hcs : isChalSalt (st₂ (sk a)).chal a.2.2.salt = true
          · simp [hcs, hsync.chal_eq (sk a) ▸ hcs]; exact ih _ st₁' st₂' fl sl' hsync'
          · simp [hcs, hsync.chal_eq (sk a) ▸ Bool.eq_false_iff.mpr hcs]; exact ih none st₁' st₂' _ sl' hsync'

private theorem multiSaltFlagNFK_prepopulate (i₀ : κ) (s₀ : Salt32) {α : Type}
    (oa : OracleComp (QSpecS Pt ℓ) α) (st : MSaltStK κ Pt) (fl : Bool)
    (hlk : (st i₀).table.lookup s₀ = none) (proj : α × Bool → Bool) :
    𝒟[do let k₀ ← $ᵗ DerivedMessageKeys
         (fun z : α × MSaltStK κ Pt × Bool => proj (z.1, z.2.2)) <$>
           (simulateQ mFNFK oa).run (Function.update st i₀ { (st i₀) with table := (s₀, k₀) :: (st i₀).table }, fl)] =
    𝒟[(fun z : α × MSaltStK κ Pt × Bool => proj (z.1, z.2.2)) <$> (simulateQ mFNFK oa).run (st, fl)] := by
  have h1 : ∀ k₀, (fun z : α × MSaltStK κ Pt × Bool => proj (z.1, z.2.2)) <$>
        (simulateQ mFNFK oa).run (Function.update st i₀ { (st i₀) with table := (s₀, k₀) :: (st i₀).table }, fl) =
      (fun z : α × (MSaltStK κ Pt × Bool) × Option DerivedMessageKeys => proj (z.1, z.2.1.2)) <$>
        (simulateQ (mLazK i₀ s₀) oa).run ((st, fl), some k₀) := fun k₀ => by
    simpa only [Functor.map_map] using congrArg (proj <$> ·)
      (multiSaltFlagNFK_eq_multiSaltLazy C codec ℓ encT idOf sk i₀ s₀ oa _ st fl (some k₀)
        ⟨fun i hi => by simp [Function.update_of_ne hi], by simp, by simp,
         fun s hs => by simp [List.lookup, beq_eq_false_iff_ne.mpr hs]⟩)
  have h2 : (fun z : α × MSaltStK κ Pt × Bool => proj (z.1, z.2.2)) <$> (simulateQ mFNFK oa).run (st, fl) =
      (fun z : α × (MSaltStK κ Pt × Bool) × Option DerivedMessageKeys => proj (z.1, z.2.1.2)) <$>
        (simulateQ (mLazK i₀ s₀) oa).run ((st, fl), none) := by
    simpa only [Functor.map_map] using congrArg (proj <$> ·)
      (multiSaltFlagNFK_eq_multiSaltLazy C codec ℓ encT idOf sk i₀ s₀ oa st st fl none
        ⟨fun _ _ => rfl, rfl, hlk, fun _ _ => rfl⟩)
  simp only [h1, h2]
  simpa [map_eq_bind_pure_comp] using evalDist_eager_eq_lazy (mLazK i₀ s₀) (mLazK i₀ s₀)
    (multiSaltLazyK_rc C codec ℓ encT idOf sk i₀ s₀) oa (st, fl) (fun a h => pure (proj (a, h.2)))

theorem evalDist_multiSaltFlagNF_out_eq_slotLift_slotSaltImplNF_auxK (oa : OracleComp (QSpecS Pt ℓ) Bool) :
    ∀ (st : MSaltStK κ Pt) (fl : Bool), MSaltTableInvK st →
      𝒟[(fun z : Bool × MSaltStK κ Pt × Bool => z.1) <$> (simulateQ mFNFK oa).run (st, fl)] =
      𝒟[Prod.fst <$> (simulateQ (slotLiftK sk (sINF false)) oa).run st] := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _; simp
  | query_bind q k ih =>
    intro st fl hinv
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    rcases q with n | ⟨a, m⟩ | ⟨a, e⟩
    · simp only [multiSaltFlagNFK, slotLiftK_inl, EtMProof.coin, QueryImpl.liftTarget_apply,
        QueryImpl.ofLift_apply, StateT.run_monadLift, bind_assoc, pure_bind]
      exact evalDist_bind_congr _ _ _ fun u => ih u st fl hinv
    · by_cases hc : (st (sk a)).chal.isSome = true
      · simp [multiSaltFlagNFK, slotLiftK_inr, slotLiftOtccaK, slotSaltImplNF, hc]; exact ih none st fl hinv
      · have hcf := Bool.eq_false_iff.mpr hc
        simp only [multiSaltFlagNFK, slotLiftK_inr, slotLiftOtccaK, slotSaltImplNF, mKeyOfFK, slotKeyOf,
          StateT.run_mk, StateT.run_bind, StateT.run_get, pure_bind, hcf, Bool.false_eq_true, ↓reduceIte,
          hinv.lk_none_uninit hcf a.2.2.salt, StateT.run_modify, StateT.run_pure, Functor.map_map,
          bind_map_left, bind_assoc, Function.update_self, Function.update_idem]
        exact evalDist_bind_congr ($ᵗ DerivedMessageKeys) _ _ fun mk => ih _ _ fl (hinv.enc_step sk a _ mk hcf)
    · by_cases hs : e.2 ≠ a.2.2.salt
      · simp [multiSaltFlagNFK, slotLiftK_inr, slotLiftOtccaK, slotSaltImplNF, hs]; exact ih none st fl hinv
      · simp only [ne_eq, Decidable.not_not] at hs
        have his : isSlotChalSalt (st (sk a)).chal a.2.2.salt = isChalSalt (st (sk a)).chal a.2.2.salt := rfl
        by_cases hcs : isChalSalt (st (sk a)).chal a.2.2.salt = true
        · by_cases hch : (st (sk a)).chal = some (a, e)
          · simp [multiSaltFlagNFK, slotLiftK_inr, slotLiftOtccaK, slotSaltImplNF, hs, hch]
            exact ih none st fl hinv
          · have hchb : ((st (sk a)).chal == some (a, e)) = false := beq_eq_false_iff_ne.mpr hch
            simp only [multiSaltFlagNFK, slotLiftK_inr, slotLiftOtccaK, slotSaltImplNF, mKeyOfFK, slotKeyOf,
              hs, ne_eq, not_true_eq_false, ↓reduceIte, StateT.run_mk, StateT.run_bind, StateT.run_get, pure_bind,
              his, hcs, Bool.not_true, Bool.false_or, hchb, Bool.false_eq_true, StateT.run_pure, bind_map_left, bind_assoc]
            cases (st (sk a)).table.lookup a.2.2.salt with
            | some _ => simp only [pure_bind, Function.update_eq_self]; exact ih _ st fl hinv
            | none =>
              simp only [bind_map_left]
              exact evalDist_bind_congr ($ᵗ DerivedMessageKeys) _ _ fun mk =>
                ih _ _ fl (hinv.dec_chal_step (sk a) mk hcs)
        · have hcsf := Bool.eq_false_iff.mpr hcs
          have hchf := chal_beq_false_of_isChalSalt_false (a := a) (e := e) hcsf
          have hlk := hinv.lk_none_cs (sk a) hcsf
          simp only [multiSaltFlagNFK, slotLiftK_inr, slotLiftOtccaK, slotSaltImplNF, mKeyOfFK, slotKeyOf,
            hs, ne_eq, not_true_eq_false, ↓reduceIte, StateT.run_mk, StateT.run_bind, StateT.run_get, pure_bind,
            his, hcsf, Bool.not_false, Bool.false_or, Bool.true_or, hchf, Bool.false_eq_true, hlk,
            StateT.run_modify, StateT.run_pure, Functor.map_map, bind_map_left, bind_assoc, Function.update_eq_self]
          rw [bind_congr fun mk => (multiSaltFlagNFK_out_fl C codec ℓ encT idOf sk (k none) _ _).trans
              (multiSaltFlagNFK_out_fl C codec ℓ encT idOf sk (k none) _ fl).symm,
            multiSaltFlagNFK_prepopulate C codec ℓ encT idOf sk (sk a) a.2.2.salt (k none) st fl hlk Prod.fst]
          exact ih none st fl hinv

end KeyedCore

theorem multiSaltFlagNFK_flag_le_aux (C : Crypto) (codec : SignalMessageProtoCodec)
    (hfit : SignalEncodeFits32 codec) (ℓ : ℕ) (hℓ : ℓ + 16 < 2 ^ 31 + 16)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (sk : AD Pt → κ)
    {oa : OracleComp (QSpecS Pt ℓ) Bool}
    (hdec : GuardedSafe.GuardedSafePost otRespShort otDecLong (fun _ => True) oa) :
    ∀ (qd : ℕ) (st : MSaltStK κ Pt),
      MSaltTableInvK st →
      AEADScheme.OTEncADsOk (fun a : AD Pt => a.2.2.shortB) oa →
      oa.IsQueryBoundP (fun q => isDecQuery q = true) qd →
      𝒟[(fun z : Bool × MSaltStK κ Pt × Bool => z.2.2) <$>
        (simulateQ (multiSaltFlagNFK C codec ℓ encT idOf sk) oa).run (st, false)] {true} ≤
        (qd : ℝ≥0∞) * macForgeryProb C.F := by
  induction hdec with
  | pure _ => intro _ _ _ _ _; simp
  | @query_bind q k hnotlong _ ih =>
    intro qd st hinv hshort hq
    rw [AEADScheme.OTEncADsOk, isQueryBoundP_query_bind_iff] at hshort
    rw [isQueryBoundP_query_bind_iff] at hq
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    rcases q with n | ⟨a, m⟩ | ⟨a, e⟩
    · simp only [multiSaltFlagNFK, EtMProof.coin, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        StateT.run_monadLift, bind_assoc, pure_bind]
      have h1 : isDecQuery (AD := AD Pt) (M := Plain ℓ) (C := Ct) (.inl n) = false := rfl
      have h2 : AEADScheme.otEncBad (M := Plain ℓ) (C := Ct) (fun a : AD Pt => a.2.2.shortB) (.inl n) = false := rfl
      refine LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc.bind_le_of_support ($ᵗ (Fin (n + 1))) _ (measurableSet_singleton true) fun u _ =>
        ih u trivial qd st hinv
          (by simpa only [AEADScheme.OTEncADsOk, h2, Bool.false_eq_true, ↓reduceIte] using hshort.2 u)
          (by simpa only [h1, Bool.false_eq_true, ↓reduceIte] using hq.2 u)
    · have ha_ok : a.2.2.shortB = true := by
        simpa [AEADScheme.otEncBad] using hshort.1.resolve_right (Nat.not_lt_zero 0)
      have h1 : isDecQuery (AD := AD Pt) (M := Plain ℓ) (C := Ct) (.inr (.inl (a, m))) = false := rfl
      have h2 : AEADScheme.otEncBad (M := Plain ℓ) (C := Ct) (fun a : AD Pt => a.2.2.shortB) (.inr (.inl (a, m))) = false := by
        simp [AEADScheme.otEncBad, ha_ok]
      have hsh : ∀ r, AEADScheme.OTEncADsOk (fun a : AD Pt => a.2.2.shortB) (k r) := fun r => by
        simpa only [AEADScheme.OTEncADsOk, h2, Bool.false_eq_true, ↓reduceIte] using hshort.2 r
      have hqd_r : ∀ r, (k r).IsQueryBoundP (fun q => isDecQuery q = true) qd := fun r => by
        simpa only [h1, Bool.false_eq_true, ↓reduceIte] using hq.2 r
      by_cases hc : (st (sk a)).chal.isSome = true
      · simp only [multiSaltFlagNFK, StateT.run_bind, StateT.run_get, pure_bind, hc, ↓reduceIte, StateT.run_pure]
        exact ih none (by rintro _ ⟨⟩) qd st hinv (hsh none) (hqd_r none)
      · have hcf := Bool.eq_false_iff.mpr hc
        simp only [multiSaltFlagNFK, mKeyOfFK, slotKeyOf, StateT.run_bind, StateT.run_get, StateT.run_mk,
          pure_bind, hcf, Bool.false_eq_true, ↓reduceIte, hinv.lk_none_uninit hcf a.2.2.salt, StateT.run_modify,
          StateT.run_pure, Functor.map_map, bind_map_left, bind_assoc, Function.update_self, Function.update_idem]
        refine LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc.bind_le_of_support ($ᵗ DerivedMessageKeys) _ (measurableSet_singleton true) fun mk _ =>
          ih _ (by rintro _ ⟨rfl⟩; exact ProstMsgAeadCorrect.lAeadK_enc_length_lt C codec hfit ℓ hℓ encT idOf mk _ m ha_ok)
            qd _ (hinv.enc_step sk a _ mk hcf) (hsh _) (hqd_r _)
    · have he_lt : e.1.1.length < 2 ^ 32 := Classical.not_not.mp hnotlong
      have h1 : isDecQuery (AD := AD Pt) (M := Plain ℓ) (C := Ct) (.inr (.inr (a, e))) = true := rfl
      have h2 : AEADScheme.otEncBad (M := Plain ℓ) (C := Ct) (fun a : AD Pt => a.2.2.shortB) (.inr (.inr (a, e))) = false := rfl
      have hpos : 0 < qd := hq.1.resolve_left (by simp [h1])
      have hk_r : ∀ r, (k r).IsQueryBoundP (fun q => isDecQuery q = true) (qd - 1) := fun r => by
        simpa only [h1, ↓reduceIte] using hq.2 r
      have hsh_r : ∀ r, AEADScheme.OTEncADsOk (fun a : AD Pt => a.2.2.shortB) (k r) := fun r => by
        simpa only [AEADScheme.OTEncADsOk, h2, Bool.false_eq_true, ↓reduceIte] using hshort.2 r
      have hle_cast : ((qd - 1 : ℕ) : ℝ≥0∞) * macForgeryProb C.F ≤ (qd : ℝ≥0∞) * macForgeryProb C.F := by
        gcongr; exact Nat.sub_le qd 1
      by_cases hs : e.2 ≠ a.2.2.salt
      · simp only [multiSaltFlagNFK, hs, ne_eq, not_false_eq_true, ↓reduceIte, StateT.run_pure, pure_bind]
        exact (ih none trivial (qd - 1) st hinv (hsh_r none) (hk_r none)).trans hle_cast
      · by_cases hch : ((st (sk a)).chal == some (a, e)) = true
        · simp only [multiSaltFlagNFK, hs, ↓reduceIte, StateT.run_bind, StateT.run_get, pure_bind, hch, StateT.run_pure]
          exact (ih none trivial (qd - 1) st hinv (hsh_r none) (hk_r none)).trans hle_cast
        · by_cases hcs : isChalSalt (st (sk a)).chal a.2.2.salt = true
          · simp only [multiSaltFlagNFK, mKeyOfFK, slotKeyOf, hs, ↓reduceIte, StateT.run_bind, StateT.run_get,
              StateT.run_mk, pure_bind, hch, Bool.false_eq_true, hcs, StateT.run_pure, bind_map_left, bind_assoc]
            cases (st (sk a)).table.lookup a.2.2.salt with
            | some _ =>
              simp only [pure_bind, Function.update_eq_self]
              exact (ih _ trivial (qd - 1) st hinv (hsh_r _) (hk_r _)).trans hle_cast
            | none =>
              simp only [bind_map_left]
              exact (LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc.bind_le_of_support ($ᵗ DerivedMessageKeys) _ (measurableSet_singleton true)
                fun mk _ => ih _ trivial (qd - 1) _ (hinv.dec_chal_step (sk a) mk hcs) (hsh_r _) (hk_r _)).trans hle_cast
          · have hcsf := Bool.eq_false_iff.mpr hcs
            have hlk := hinv.lk_none_cs (sk a) hcsf
            simp only [multiSaltFlagNFK, mKeyOfFK, slotKeyOf, hs, ↓reduceIte, StateT.run_bind, StateT.run_get,
              StateT.run_mk, pure_bind, hch, Bool.false_eq_true, hcsf, hlk, StateT.run_modify, StateT.run_pure,
              Functor.map_map, bind_map_left, bind_assoc, Bool.false_or]
            have hqd_eq : (qd : ℝ≥0∞) * macForgeryProb C.F =
                macForgeryProb C.F + ((qd - 1 : ℕ) : ℝ≥0∞) * macForgeryProb C.F := by
              have : qd = 1 + (qd - 1) := by omega
              conv_lhs => rw [this, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
            rw [hqd_eq, bind_congr fun mk => multiSaltFlagNFK_flag_or C codec ℓ encT idOf sk (k none) _ _]
            refine (LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc.union_step ($ᵗ DerivedMessageKeys) _ _).trans (add_le_add
              (lForge_step_le C.F (lIds idOf a.2.1.1) e.1.1 he_lt e.1.2) ?_)
            rw [congrArg (· {true})
              (multiSaltFlagNFK_prepopulate C codec ℓ encT idOf sk (sk a) a.2.2.salt (k none) st false hlk Prod.snd)]
            exact ih none trivial (qd - 1) st hinv (hsh_r none) (hk_r none)

theorem multiSalt_false_boolDist_multiSaltNF_false_keyed (C : Crypto) (codec : SignalMessageProtoCodec)
    (hfit : SignalEncodeFits32 codec) (ℓ : ℕ) (hℓ : ℓ + 16 < 2 ^ 31 + 16)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (sk : AD Pt → κ) (B : OTAdv ℓ) {qd : ℕ}
    (hB : MakesAtMostDecQueries B qd) (hshort : AEADScheme.OTEncADsOk (fun a : AD Pt => a.2.2.shortB) B)
    (hdec : GuardedOTDecShort B) :
    𝒟[Prod.fst <$> (simulateQ (slotLiftK sk (slotSaltImpl C codec ℓ encT idOf false)) B).run (fun _ => {})].boolDist
      𝒟[Prod.fst <$> (simulateQ (slotLiftK sk (slotSaltImplNF C codec ℓ encT idOf false)) B).run (fun _ => {})] ≤
      (qd : ℝ≥0∞) * macForgeryProb C.F := by
  rw [← evalDist_multiSaltFlagNF_out_eq_slotLift_slotSaltImplNF_auxK C codec ℓ encT idOf sk B
    (fun _ => {}) false MSaltTableInvK.init]
  refine Measure.boolDist_le_of_apply_le _ _ fun x => ?_
  simp only [map_eq_bind_pure_comp]
  exact (slotLift_slotSaltImpl_false_le_multiSaltFlagNFK C codec ℓ encT idOf sk B pure x (fun _ => {})).trans
    (add_le_add le_rfl (multiSaltFlagNFK_flag_le_aux C codec hfit ℓ hℓ encT idOf sk hdec qd (fun _ => {})
      MSaltTableInvK.init hshort hB))

end KeyedHop

/-! ## Global multi-slot MAC forgery hop (specialized at `sk = Prod.fst`) -/

section UnkeyedHop

open KeyedHop CryptoGames.LibsignalSM.Proofs.WireHop FSAEAD.Thm5 CryptoGames.Lazy

abbrev MSaltSt (Pt : Type) := MSaltStK ℕ Pt

abbrev mKeyOfF (i : ℕ) (salt : Salt32) : StateT (MSaltSt Pt × Bool) ProbComp DerivedMessageKeys :=
  mKeyOfFK i salt

abbrev multiSaltFlagNF (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :
    QueryImpl (QSpecS Pt ℓ) (StateT (MSaltSt Pt × Bool) ProbComp) :=
  multiSaltFlagNFK C codec ℓ encT idOf Prod.fst

abbrev SaltSlotTableInv (st : SaltSlotSt Pt) : Prop := SaltSlotTableInvK st
abbrev MSaltTableInv (st : MSaltSt Pt) : Prop := MSaltTableInvK st

omit [DecidableEq Pt] in
theorem MSaltTableInv.init : MSaltTableInv (Pt := Pt) (fun _ => {}) := MSaltTableInvK.init

theorem slotLift_slotSaltImpl_false_le_multiSaltFlagNF (C : Crypto) (codec : SignalMessageProtoCodec)
    (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {α : Type} (oa : OracleComp (QSpecS Pt ℓ) α) (post : α → ProbComp Bool) (x : Bool) (st : MSaltSt Pt) :
    𝒟[(simulateQ (slotLift (slotSaltImpl C codec ℓ encT idOf false)) oa).run st >>= fun z => post z.1] {x} ≤
      𝒟[(simulateQ (multiSaltFlagNF C codec ℓ encT idOf) oa).run (st, false) >>= fun z => post z.1] {x} +
      𝒟[(fun z => z.2.2) <$> (simulateQ (multiSaltFlagNF C codec ℓ encT idOf) oa).run (st, false)] {true} := by
  simpa only [slotLiftK_fst] using
    slotLift_slotSaltImpl_false_le_multiSaltFlagNFK C codec ℓ encT idOf Prod.fst oa post x st

theorem multiSaltFlagNF_flag_le_aux (C : Crypto) (codec : SignalMessageProtoCodec)
    (hfit : SignalEncodeFits32 codec) (ℓ : ℕ) (hℓ : ℓ + 16 < 2 ^ 31 + 16)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) {oa : OracleComp (QSpecS Pt ℓ) Bool}
    (hdec : GuardedSafe.GuardedSafePost otRespShort otDecLong (fun _ => True) oa) :
    ∀ (qd : ℕ) (st : MSaltSt Pt),
      MSaltTableInv st →
      AEADScheme.OTEncADsOk (fun a : AD Pt => a.2.2.shortB) oa →
      oa.IsQueryBoundP (fun q => isDecQuery q = true) qd →
      𝒟[(fun z : Bool × MSaltSt Pt × Bool => z.2.2) <$>
        (simulateQ (multiSaltFlagNF C codec ℓ encT idOf) oa).run (st, false)] {true} ≤
        (qd : ℝ≥0∞) * macForgeryProb C.F :=
  multiSaltFlagNFK_flag_le_aux C codec hfit ℓ hℓ encT idOf Prod.fst hdec

theorem evalDist_multiSaltFlagNF_out_eq_slotLift_slotSaltImplNF_aux (C : Crypto)
    (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    (oa : OracleComp (QSpecS Pt ℓ) Bool) :
    ∀ (st : MSaltSt Pt) (fl : Bool), MSaltTableInv st →
      𝒟[(fun z : Bool × MSaltSt Pt × Bool => z.1) <$>
        (simulateQ (multiSaltFlagNF C codec ℓ encT idOf) oa).run (st, fl)] =
      𝒟[Prod.fst <$> (simulateQ (slotLift (slotSaltImplNF C codec ℓ encT idOf false)) oa).run st] :=
  fun st fl hinv => by
    simpa only [slotLiftK_fst] using
      evalDist_multiSaltFlagNF_out_eq_slotLift_slotSaltImplNF_auxK C codec ℓ encT idOf Prod.fst oa st fl hinv

theorem multiSalt_false_boolDist_multiSaltNF_false (C : Crypto) (codec : SignalMessageProtoCodec)
    (hfit : SignalEncodeFits32 codec) (ℓ : ℕ) (hℓ : ℓ + 16 < 2 ^ 31 + 16)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (B : OTAdv ℓ) {qd : ℕ}
    (hB : MakesAtMostDecQueries B qd) (hshort : AEADScheme.OTEncADsOk (fun a : AD Pt => a.2.2.shortB) B)
    (hdec : GuardedOTDecShort B) :
    𝒟[Prod.fst <$> (simulateQ (slotLift (slotSaltImpl C codec ℓ encT idOf false)) B).run (fun _ => {})].boolDist
      𝒟[Prod.fst <$> (simulateQ (slotLift (slotSaltImplNF C codec ℓ encT idOf false)) B).run (fun _ => {})] ≤
      (qd : ℝ≥0∞) * macForgeryProb C.F := by
  simpa only [slotLiftK_fst] using
    multiSalt_false_boolDist_multiSaltNF_false_keyed C codec hfit ℓ hℓ encT idOf Prod.fst B hB hshort hdec

end UnkeyedHop

end CryptoGames.LibsignalSM.Proofs.SaltHop
