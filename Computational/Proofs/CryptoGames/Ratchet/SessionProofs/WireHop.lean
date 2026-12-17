/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSMInstance
import Computational.Proofs.CryptoGames.Ratchet.LibsignalWireRoundTrip
public import LibsignalBinary.UntrustedSpecs.Crypto.AeadCbcDefs
import LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc
public import Computational.Proofs.CryptoGames.FSAEAD.Lazy -- proof-setup: allow-public-import
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
public import LibsignalBinary.Specifications.CryptoGames.AEAD.LibsignalAead
public import LibsignalBinary.Specifications.CryptoGames.AEAD.CBCDecDefs
import Computational.Proofs.CryptoGames.FSAEAD.PubProofDefs
import Computational.Proofs.CryptoGames.Ratchet.LibsignalSMInstanceProofDefs
import ProofLib.Solvers

/-!
# Proofs of the wire hop (`lRandSaltBias_le` and `lWireRed_queries`)

**Checked by Lean.** Bounds the query count of `lWireRed` and proves `lRandSaltBias_le` by
coupling the multi-slot random-salt OT-CCA game with `wireOtccaGame` across the ideal and real
worlds.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory CryptoGames.Lazy

namespace CryptoGames.LibsignalSM.Proofs.WireHop

open Ratchet LibsignalInst LibsignalSession HMAC HKDF CBC LibsignalAead SM SM.Construction CKA
  AEADScheme MACScheme WireAEAD FSAEAD

variable {Pt : Type}

abbrev ADType (Pt : Type) := ℕ × (Header Pt × LibsignalMsgPublicPart)
abbrev CtType := LibsignalCiphertextWithSalt32
abbrev QSpecS (Pt : Type) (ℓ : ℕ) := unifSpec + otccaSpec (ADType Pt) (Plain ℓ) CtType

local notation "WSt" => WireState DerivedMessageKeys SerializedIdentityKeys (BitVec 64)
local notation "PRFSpec" => unifSpec + prfSpec Salt32 DerivedMessageKeys
local notation "PRFSt" => PRFState (BitVec 256) Salt32 DerivedMessageKeys

/-! ## Header injectivity, list slots, and lazy-slot combinators -/

/-- Under `hinj` and `hdum`, `lHeader` is injective on ADs sharing epoch `t` and salt `p.salt` with message index in `[1, 2 ^ 32]`. -/
theorem lHeader_inj {encT : Pt → PublicKey} (hinj : Function.Injective encT)
    (hdum : ∀ T, encT T ≠ dummyKey) {a₁ a₂ : ADType Pt}
    (ht : a₁.2.1.1 = a₂.2.1.1) (hsalt : a₁.2.2.salt = a₂.2.2.salt)
    (hi₁ : 1 ≤ a₁.1 ∧ a₁.1 ≤ 2 ^ 32) (hi₂ : 1 ≤ a₂.1 ∧ a₂.1 ≤ 2 ^ 32)
    (hhdr : lHeader encT a₁.1 a₁.2.1 a₁.2.2 = lHeader encT a₂.1 a₂.2.1 a₂.2.2) :
    a₁ = a₂ := by
  rcases a₁ with ⟨i₁, ⟨t₁, T₁⟩, ⟨pn₁, pq₁, salt₁, addrs₁⟩⟩
  rcases a₂ with ⟨i₂, ⟨t₂, T₂⟩, ⟨pn₂, pq₂, salt₂, addrs₂⟩⟩
  dsimp only at ht hsalt hi₁ hi₂; subst ht; subst hsalt
  simp only [lHeader, SignalHeader.mk.injEq] at hhdr
  rcases hhdr with ⟨_, hT, hcnt, rfl, rfl, rfl⟩
  have hTeq : T₁ = T₂ := by
    cases T₁ <;> cases T₂
    · rfl
    · exact absurd hT.symm (hdum _)
    · exact absurd hT (hdum _)
    · exact congrArg some (hinj hT)
  have hieq : i₁ = i₂ := by
    have hbv := congrArg BitVec.toNat hcnt
    simp only [BitVec.toNat_ofNat] at hbv; bound_solve
  subst hTeq; subst hieq; rfl

/-- If `e.1` parses to `(h₀, body)` with `h₀ ≠ lHeader encT a.1 a.2.1 a.2.2`, then `lAeadK.dec` returns `none`. -/
theorem lAeadK_dec_eq_none_of_parse (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (k : DerivedMessageKeys)
    (a : ADType Pt) (e : CtType) (h₀ : SignalHeader) (body : List (BitVec 8))
    (hparse : (signalWireCodec codec).parse e.1.1 = some (h₀, body))
    (hne : h₀ ≠ lHeader encT a.1 a.2.1 a.2.2) :
    (lAeadK C codec ℓ encT idOf).dec k ((a.1, a.2.1), a.2.2) e = none := by
  simp only [lAeadK, lWire, libsignalWireAead, libsignalReceiveWire, hparse]
  cases cbcDecRaw C.D k.1.1 k.1.2 body with
  | none => split_ifs <;> rfl
  | some m => simp only [addressCheckPasses]; split_ifs <;> simp [hne]

theorem lAeadK_dec_eq_none_of_tag_false (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (k : DerivedMessageKeys)
    (a : ADType Pt) (e : CtType)
    (htag : ((hmacScheme C.F).tag k.2 ((lIds idOf a.2.1.1).toList ++ e.1.1) == e.1.2) = false) :
    (lAeadK C codec ℓ encT idOf).dec k ((a.1, a.2.1), a.2.2) e = none := by
  simp [lAeadK, lWire, libsignalWireAead, libsignalReceiveWire, beq_eq_false_iff_ne.mp htag]

theorem lForge_step_le (F : ShaState → List (BitVec 8) → ShaState)
    (ids : SerializedIdentityKeys) (ser : List (BitVec 8)) (hser : ser.length < 2 ^ 32)
    (tag : BitVec 64) :
    𝒟[(fun k : DerivedMessageKeys => (hmacScheme F).tag k.2 (ids.toList ++ ser) == tag) <$>
        ($ᵗ DerivedMessageKeys)] {true} ≤ macForgeryProb F := by
  unfold macForgeryProb; rw [map_eq_bind_pure_comp]
  exact le_iSup₂_of_le ids ser (le_iSup₂_of_le hser tag le_rfl)

@[expose] def fillKey {H : Type} (_ : H) : Option DerivedMessageKeys → ProbComp (Option DerivedMessageKeys)
  | some k => pure (some k)
  | none => some <$> ($ᵗ DerivedMessageKeys)

theorem idem_fillKey {H : Type} : Idem (fillKey (H := H)) := fun _ sl => by
  cases sl <;> exact DEq.of_eq (by simp [fillKey, map_eq_bind_pure_comp, bind_assoc])

@[expose] def onH {H α : Type} (m : StateT H ProbComp α) :
    StateT (H × Option DerivedMessageKeys) ProbComp α :=
  StateT.mk fun ⟨h, sl⟩ => (fun ⟨a, h'⟩ => (a, (h', sl))) <$> m.run h

@[expose] def getSlotKey {H : Type} :
    StateT (H × Option DerivedMessageKeys) ProbComp DerivedMessageKeys :=
  StateT.mk fun ⟨h, sl⟩ => match sl with
    | some k => pure (k, (h, some k))
    | none => (fun k => (k, (h, some k))) <$> ($ᵗ DerivedMessageKeys)

private def readSlotKey {H : Type} :
    StateT (H × Option DerivedMessageKeys) ProbComp DerivedMessageKeys :=
  StateT.mk fun ⟨h, sl⟩ => pure (sl.getD default, (h, sl))

theorem rc_onH {H α : Type} (m : StateT H ProbComp α) :
    RC (fillKey (H := H)) (onH m) (onH m) := by
  refine ⟨fun ⟨_, sl⟩ => by cases sl <;> exact DEq.of_eq (by
      simp [fillSt, fillOut, fillKey, onH, StateT.run_mk, map_eq_bind_pure_comp, bind_assoc]),
    fun ⟨h, sl⟩ => ?_⟩
  cases sl with
  | some _ => exact DEq.of_eq (by
      simp [fillSt, fillOut, fillKey, onH, StateT.run_mk, map_eq_bind_pure_comp, bind_assoc])
  | none =>
    simp only [fillSt, fillOut, fillKey, onH, StateT.run_mk, map_eq_bind_pure_comp,
      Function.comp_apply, bind_assoc, pure_bind]
    exact DEq.swap ($ᵗ DerivedMessageKeys) (m.run h) fun k z => pure (z.1, (z.2, some k))

private theorem rc_getSlotKey {H : Type} : RC (fillKey (H := H)) getSlotKey readSlotKey :=
  ⟨fun ⟨_, sl⟩ => by cases sl <;> exact DEq.of_eq (by
      simp [fillSt, fillOut, fillKey, getSlotKey, readSlotKey, StateT.run_mk,
        map_eq_bind_pure_comp, bind_assoc]),
   fun ⟨_, sl⟩ => by cases sl <;> exact DEq.of_eq (by
      simp [fillSt, fillOut, fillKey, getSlotKey, StateT.run_mk,
        map_eq_bind_pure_comp, bind_assoc])⟩

theorem rc_getSlotKey_self {H : Type} : RC (fillKey (H := H)) getSlotKey getSlotKey :=
  ⟨fun ⟨_, sl⟩ => by cases sl <;> exact DEq.of_eq (by
      simp [fillSt, fillOut, fillKey, getSlotKey, StateT.run_mk,
        map_eq_bind_pure_comp, bind_assoc]),
   (rc_getSlotKey (H := H)).2⟩

theorem evalDist_eager_eq_lazy {ι H α : Type} {spec : OracleSpec ι}
    (implLazy implEager : QueryImpl spec (StateT (H × Option DerivedMessageKeys) ProbComp))
    (hrc : ∀ t, RC (fillKey (H := H)) (implLazy t) (implEager t))
    (oa : OracleComp spec α) (h₀ : H) (post : α → H → ProbComp Bool) :
    𝒟[($ᵗ DerivedMessageKeys) >>= fun k =>
        (simulateQ implEager oa).run (h₀, some k) >>= fun z => post z.1 z.2.1] =
      𝒟[(simulateQ implLazy oa).run (h₀, none) >>= fun z => post z.1 z.2.1] := by
  have hrel := Rel.simulateQ idem_fillKey (fun t => (hrc t).1) (fun t => (hrc t).2) oa (h₀, none)
  have hcomm := Comm.simulateQ idem_fillKey (fun t => (hrc t).2) oa (h₀, none)
  have hpost : DEq (((simulateQ implLazy oa).run (h₀, none)) >>= fillOut fillKey >>=
      fun z => post z.1 z.2.1)
      (((simulateQ implLazy oa).run (h₀, none)) >>= fun z => post z.1 z.2.1) := by
    rw [bind_assoc]; refine DEq.bind_right _ fun z => ?_
    simp only [fillOut, fillSt, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    exact DEq.bind_const _ _
  have h2 : (fillSt fillKey (h₀, none) >>= (simulateQ implEager oa).run >>=
      fun z => post z.1 z.2.1) =
      (($ᵗ DerivedMessageKeys) >>= fun k =>
        (simulateQ implEager oa).run (h₀, some k) >>= fun z => post z.1 z.2.1) := by
    simp [fillSt, fillKey, map_eq_bind_pure_comp, bind_assoc]
  rw [← h2]
  exact DEq.evalDist_eq ((DEq.bind_left (hrel.trans hcomm) (fun z => post z.1 z.2.1)).trans hpost)

theorem evalDist_bind_congr_support {α : Type} (mx : ProbComp α) (f g : α → ProbComp Bool)
    (h : ∀ a ∈ support mx, 𝒟[f a] = 𝒟[g a]) : 𝒟[mx >>= f] = 𝒟[mx >>= g] := by
  induction mx using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a (by simp)
  | query_bind t k ih =>
    simp only [bind_assoc]
    exact evalDist_bind_congr _ _ _ fun u =>
      ih u fun a ha => h a (MonadAttach.mem_support_bind.mpr ⟨u, by simp, ha⟩)

theorem bind_apply_le_add_true {α : Type} (mx : ProbComp α)
    (f g fl : α → ProbComp Bool) (x : Bool)
    (h : ∀ a, 𝒟[f a] {x} ≤ 𝒟[g a] {x} + 𝒟[fl a] {true}) :
    𝒟[mx >>= f] {x} ≤ 𝒟[mx >>= g] {x} + 𝒟[mx >>= fl] {true} := by
  induction mx using OracleComp.inductionOn with
  | pure a => simpa only [pure_bind] using h a
  | query_bind t k ih =>
    simp only [bind_assoc, evalDist_bind_of_discrete,
      Measure.bind_apply (measurableSet_singleton _) Measurable.of_discrete.aemeasurable,
      ← MeasureTheory.lintegral_add_right _ Measurable.of_discrete]
    exact lintegral_mono ih

theorem idxOf?_append_singleton_self {α : Type} [BEq α] [LawfulBEq α] (xs : List α) (a : α)
    (h : xs.idxOf? a = none) : (xs ++ [a]).idxOf? a = some xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.idxOf?_cons] at h; split_ifs at h with hx
    simp [List.cons_append, List.idxOf?_cons, hx, ih (Option.map_eq_none_iff.mp h)]

theorem idxOf?_append_singleton_of_ne {α : Type} [BEq α] [LawfulBEq α] (xs : List α) {a b : α}
    (hne : b ≠ a) : (xs ++ [a]).idxOf? b = xs.idxOf? b := by
  induction xs with
  | nil => simp [List.idxOf?_cons, hne.symm]
  | cons x xs ih => simp only [List.cons_append, List.idxOf?_cons]; split_ifs <;> simp [ih]

theorem idxOf?_inj {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {a b : α} {n : ℕ}
    (ha : xs.idxOf? a = some n) (hb : xs.idxOf? b = some n) : a = b := by
  induction xs generalizing n with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.idxOf?_cons] at ha hb
    split_ifs at ha hb with hxa hxb
    · exact (beq_iff_eq.mp hxa).symm.trans (beq_iff_eq.mp hxb)
    · rcases Option.map_eq_some_iff.mp hb with ⟨_, _, _⟩; cases ha; bound_solve
    · rcases Option.map_eq_some_iff.mp ha with ⟨_, _, _⟩; cases hb; bound_solve
    · rcases Option.map_eq_some_iff.mp ha with ⟨_, hm₁, rfl⟩
      rcases Option.map_eq_some_iff.mp hb with ⟨_, hm₂, hm⟩
      exact ih hm₁ (Nat.succ.inj hm ▸ hm₂)

@[expose] def stepSlot (salts : List Salt32) (salt : Salt32) : ℕ × List Salt32 :=
  match salts.idxOf? salt with
  | some n => (n, salts)
  | none => (salts.length, salts ++ [salt])

theorem stepSlot_idxOf?_self (salts : List Salt32) (salt : Salt32) :
    (stepSlot salts salt).2.idxOf? salt = some (stepSlot salts salt).1 := by
  unfold stepSlot; cases h : salts.idxOf? salt with
  | none => exact idxOf?_append_singleton_self salts salt h
  | some _ => exact h

theorem stepSlot_idxOf?_of_ne (salts : List Salt32) {salt s : Salt32} (hne : s ≠ salt) :
    (stepSlot salts salt).2.idxOf? s = salts.idxOf? s := by
  unfold stepSlot; cases salts.idxOf? salt with
  | none => exact idxOf?_append_singleton_of_ne salts hne
  | some _ => rfl

theorem stepSlot_idxOf?_pres (salts : List Salt32) (salt s : Salt32) {n : ℕ}
    (hs : salts.idxOf? s = some n) : (stepSlot salts salt).2.idxOf? s = some n := by
  rcases eq_or_ne s salt with rfl | h
  · unfold stepSlot; rw [hs]; exact hs
  · rw [stepSlot_idxOf?_of_ne salts h, hs]

theorem stepSlot_fst_eq_iff_idxOf? (salts : List Salt32) (salt s : Salt32) {n : ℕ}
    (hs : salts.idxOf? s = some n) : (stepSlot salts salt).1 = n ↔ salt = s := by
  constructor
  · intro hn; by_contra hne
    have h1 : (stepSlot salts salt).2.idxOf? s = some n := by
      rw [stepSlot_idxOf?_of_ne salts (Ne.symm hne), hs]
    exact hne (idxOf?_inj (by rw [stepSlot_idxOf?_self, hn]) h1)
  · rintro rfl; unfold stepSlot; rw [hs]

theorem isQueryBoundP_zero_query_bind {ι α : Type} {spec : OracleSpec ι}
    {P : spec.Domain → Prop} [DecidablePred P] (q : spec.Domain)
    (k : spec.Range q → OracleComp spec α)
    (h : ((liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= k).IsQueryBoundP P 0) :
    ¬ P q ∧ ∀ u, (k u).IsQueryBoundP P 0 := by
  rw [isQueryBoundP_query_bind_iff] at h
  have hp : ¬ P q := h.1.resolve_right (Nat.not_lt_zero 0)
  exact ⟨hp, fun u => by simpa [hp] using h.2 u⟩

@[expose] def otBadIdx {ℓ : ℕ} : (QSpecS Pt ℓ).Domain → Bool
  | .inr (.inl ⟨a, _⟩) => decide (a.1 = 0 ∨ 2 ^ 32 < a.1)
  | .inr (.inr ⟨a, _⟩) => decide (a.1 = 0 ∨ 2 ^ 32 < a.1)
  | _ => false

/-! ## Wire-reduction and salt-game definitions -/

/-- State of `lWireRed`: seen salts, lazy key table, abort flag, and encryption-queried flag. -/
abbrev WRedSt := List Salt32 × List (Salt32 × DerivedMessageKeys) × Bool × Bool

abbrev WRealH := WRedSt × Option (SerializedIdentityKeys × (List (BitVec 8) × BitVec 64))

structure SaltSt (Pt : Type) where
  chal : Option (ADType Pt × CtType) := none
  table : List (Salt32 × DerivedMessageKeys) := []
  salts : List Salt32 := []
  chalSlot : Option ℕ := none

@[expose] def isChalSalt (chal : Option (ADType Pt × CtType)) (salt : Salt32) : Bool :=
  match chal with | none => false | some (a₀, _) => salt == a₀.2.2.salt

theorem chal_beq_false_of_isChalSalt_false [DecidableEq Pt]
    {chal : Option (ADType Pt × CtType)} {a : ADType Pt} {e : CtType}
    (hcs : isChalSalt chal a.2.2.salt = false) : (chal == some (a, e)) = false := by
  cases chal with
  | none => rfl
  | some p =>
    rcases p with ⟨a₀, e₀⟩; unfold isChalSalt at hcs
    simp only [beq_eq_false_iff_ne, ne_eq] at hcs ⊢; rintro ⟨rfl, _⟩; exact hcs rfl

@[expose] def wSlot (ℓ : ℕ) (salt : Salt32) :
    StateT WRedSt (OracleComp (LibsignalWireOracleSpec ℓ)) ℕ := do
  let st ← get
  match st.1.idxOf? salt with
  | some n => return n
  | none => set (st.1 ++ [salt], st.2.1, st.2.2.1, st.2.2.2); return st.1.length

@[local simp] private theorem wSlot_run (ℓ : ℕ) (salt : Salt32) (st : WRedSt) :
    (wSlot ℓ salt).run st =
      pure ((stepSlot st.1 salt).1, ((stepSlot st.1 salt).2, st.2.1, st.2.2.1, st.2.2.2)) := by
  unfold wSlot stepSlot; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases st.1.idxOf? salt <;> simp

@[expose] def sSlot (salt : Salt32) : StateT (SaltSt Pt) ProbComp ℕ :=
  StateT.mk fun st =>
    let (n, salts') := stepSlot st.salts salt
    pure (n, { st with salts := salts' })

@[local simp] private theorem sSlot_run (salt : Salt32) (st : SaltSt Pt) :
    (sSlot salt).run st =
      pure ((stepSlot st.salts salt).1, { st with salts := (stepSlot st.salts salt).2 }) := rfl

@[expose] def sKeyOf (salt : Salt32) : StateT (SaltSt Pt) ProbComp DerivedMessageKeys :=
  StateT.mk fun st => match st.table.lookup salt with
    | some k => pure (k, st)
    | none => (fun k => (k, { st with table := (salt, k) :: st.table })) <$> ($ᵗ DerivedMessageKeys)

@[expose] def prfImpl (F : ShaState → List (BitVec 8) → ShaState) :
    QueryImpl PRFSpec (StateT PRFSt ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT PRFSt ProbComp) + (lSaltPRF32 F).prfEval

theorem simulateQ_prfImpl_liftM (F : ShaState → List (BitVec 8) → ShaState)
    {α : Type} (oa : ProbComp α) :
    simulateQ (prfImpl F) (liftM oa : OracleComp PRFSpec α) = liftM oa := by
  simp [prfImpl, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]

@[local simp] private theorem lookup_instBEqOfDecidableEq {α β : Type} [DecidableEq α] [BEq α]
    [LawfulBEq α] (a : α) (l : List (α × β)) :
    @List.lookup α β (@instBEqOfDecidableEq α ‹_›) a l = l.lookup a := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.lookup, show (@BEq.beq α (@instBEqOfDecidableEq α ‹_›) a p.1) = (a == p.1) by
      by_cases h : a = p.1 <;> simp [h], ih]

private theorem prfImpl_evalQuery (F : ShaState → List (BitVec 8) → ShaState) (s : Salt32)
    (pst : PRFSt) (hb : pst.b = true) :
    (simulateQ (prfImpl F) (evalQuery (Input := Salt32) (Tag := DerivedMessageKeys) s)).run pst =
      match pst.table.lookup s with
      | some k => pure (k, pst)
      | none => (fun k => (k, { pst with table := (s, k) :: pst.table })) <$> ($ᵗ DerivedMessageKeys) := by
  cases hlk : pst.table.lookup s <;>
    simp [prfImpl, evalQuery, prfEval, hb, hlk, map_eq_bind_pure_comp]

@[expose] def wImpl (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) :
    QueryImpl (LibsignalWireOracleSpec ℓ) (StateT WSt ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT WSt ProbComp) +
    ((lWire C codec ℓ).wireEncrypt + (lWire C codec ℓ).wireDecrypt)

@[local simp] private theorem simulateQ_wImpl_liftM (C : Crypto) (codec : SignalMessageProtoCodec)
    (ℓ : ℕ) {α : Type} (oa : ProbComp α) :
    simulateQ (wImpl C codec ℓ) (liftM oa : OracleComp (LibsignalWireOracleSpec ℓ) α) = liftM oa := by
  simp [wImpl, QueryImpl.simulateQ_add_liftM_left, simulateQ_liftTarget]

@[local simp] private theorem wImpl_enc_ideal (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (ids : SerializedIdentityKeys) (hdr : SignalHeader) (m : Plain ℓ) (wst : WSt)
    (hwb : wst.b = true) (hwchal : wst.chal.isSome = false) :
    (simulateQ (wImpl C codec ℓ)
      (query (spec := LibsignalWireOracleSpec ℓ) (.inr (.inl (ids, hdr, m))))).run wst =
      (fun wc => (some wc, { wst with chal := some (ids, wc) })) <$> (lWire C codec ℓ).idealEnc hdr := by
  simp [wImpl, wireEncrypt, hwb, hwchal, map_eq_bind_pure_comp]

@[local simp] private theorem wImpl_dec_ideal (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (ids : SerializedIdentityKeys) (wc : List (BitVec 8) × BitVec 64) (wst : WSt)
    (hwb : wst.b = true) :
    (simulateQ (wImpl C codec ℓ)
      (query (spec := LibsignalWireOracleSpec ℓ) (.inr (.inr (ids, wc))))).run wst =
      pure (none, wst) := by simp [wImpl, wireDecrypt, hwb]

@[local simp] private theorem wImpl_enc_real (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (ids : SerializedIdentityKeys) (hdr : SignalHeader) (m : Plain ℓ) (wst : WSt)
    (hwb : wst.b = false) (hwchal : wst.chal.isSome = false) :
    (simulateQ (wImpl C codec ℓ)
      (query (spec := LibsignalWireOracleSpec ℓ) (.inr (.inl (ids, hdr, m))))).run wst =
      let wc := (lWire C codec ℓ).enc wst.key ids hdr m
      pure (some wc, { wst with chal := some (ids, wc) }) := by simp [wImpl, wireEncrypt, hwb, hwchal]

@[local simp] private theorem wImpl_dec_real (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
    (ids : SerializedIdentityKeys) (wc : List (BitVec 8) × BitVec 64) (wst : WSt)
    (hwb : wst.b = false) :
    (simulateQ (wImpl C codec ℓ)
      (query (spec := LibsignalWireOracleSpec ℓ) (.inr (.inr (ids, wc))))).run wst =
      if wst.chal == some (ids, wc) then pure (none, wst)
      else pure ((lWire C codec ℓ).dec wst.key ids wc, wst) := by
  simp [wImpl, wireDecrypt, hwb]; split_ifs <;> rfl

@[local simp] private theorem readSlotKey_run {H : Type} (h : H) (k : DerivedMessageKeys) :
    readSlotKey.run (h, some k) = pure (k, (h, some k)) := rfl

private theorem run_wImpl_post (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (j : ℕ)
    (oa : OracleComp (LibsignalWireOracleSpec ℓ) (Bool × WRedSt)) (wst : WSt) :
    (simulateQ (wImpl C codec ℓ) (oa >>= fun ⟨b', st⟩ =>
      if st.2.2.1 || (!st.2.2.2 && j ≠ 0) then
        (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp (LibsignalWireOracleSpec ℓ) Bool)
      else pure b')).run' wst =
    (simulateQ (wImpl C codec ℓ) oa).run wst >>= fun p =>
      if p.1.2.2.2.1 || (!p.1.2.2.2.2 && j ≠ 0) then $ᵗ Bool else pure p.1.1 := by
  simp only [StateT.run'_eq, simulateQ_bind, StateT.run_bind, map_bind]
  refine congrArg (Bind.bind (m := ProbComp) _) (funext fun ⟨⟨b', st⟩, wst'⟩ => ?_)
  dsimp only
  by_cases hcond : (st.2.2.1 || (!st.2.2.2 && decide (j ≠ 0))) = true
  · simp only [hcond, ↓reduceIte, simulateQ_wImpl_liftM, StateT.run_monadLift,
      map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, bind_pure]; rfl
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure, map_pure]

local syntax "wsim_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
local macro_rules
  | `(tactic| wsim_simp) =>
      `(tactic| simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_modify,
        StateT.run_lift, StateT.run_pure, StateT.run_mk, pure_bind, map_pure, bind_assoc,
        simulateQ_bind, simulateQ_pure, wSlot_run, sSlot_run, ne_eq, not_true_eq_false,
        not_false_eq_true, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte])
  | `(tactic| wsim_simp [$xs,*]) =>
      `(tactic| simp only [$xs,*, StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_modify,
        StateT.run_lift, StateT.run_pure, StateT.run_mk, pure_bind, map_pure, bind_assoc,
        simulateQ_bind, simulateQ_pure, wSlot_run, sSlot_run, ne_eq, not_true_eq_false,
        not_false_eq_true, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte])

section WireParams

set_option linter.unusedSectionVars false

variable [instPt : DecidableEq Pt] (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ)
  (encT : Pt → PublicKey) (idOf : Party → IdentityKey)

include instPt C codec ℓ encT idOf

local notation "WSpec" => LibsignalWireOracleSpec ℓ
local notation "OTAdv" => OTCCAAdversary (ADType Pt) (Plain ℓ) CtType

@[expose] def wRedImpl (j : ℕ) : QueryImpl (QSpecS Pt ℓ) (StateT WRedSt (OracleComp WSpec)) :=
  fun q => let _ := (C, codec); match q with
  | .inl n => StateT.lift (query (spec := WSpec) (.inl n))
  | .inr (.inl ⟨a, m⟩) => do
    if (← get).2.2.2 then return none
    let n ← wSlot ℓ a.2.2.salt
    modify fun st => (st.1, st.2.1, st.2.2.1, true)
    if n ≠ j then modify fun st => (st.1, st.2.1, true, st.2.2.2); return none
    let r ← StateT.lift (query (spec := WSpec)
      (.inr (.inl (lIds idOf a.2.1.1, lHeader encT a.1 a.2.1 a.2.2, m))))
    return r.map fun w => (w, a.2.2.salt)
  | .inr (.inr ⟨a, e⟩) => do
    if !(← get).2.2.2 || e.2 ≠ a.2.2.salt then return none
    let n ← wSlot ℓ a.2.2.salt
    if n = j then
      let r ← StateT.lift (query (spec := WSpec) (.inr (.inr (lIds idOf a.2.1.1, e.1))))
      return match r with
        | none => none
        | some (h, m) => if h = lHeader encT a.1 a.2.1 a.2.2 then some (padOrTruncatePlain ℓ m) else none
    else return none

theorem lWireRed_eq (j : ℕ) (B : OTAdv) :
    (lWireRed C codec ℓ encT idOf j B : OracleComp WSpec Bool) =
      ((simulateQ (wRedImpl C codec ℓ encT idOf j) B).run ([], [], false, false) >>= fun ⟨b', st⟩ =>
        if st.2.2.1 || (!st.2.2.2 && j ≠ 0) then
          (liftM ($ᵗ Bool : ProbComp Bool) : OracleComp WSpec Bool)
        else pure b') := rfl

@[expose] def saltImpl (b : Bool) : QueryImpl (QSpecS Pt ℓ) (StateT (SaltSt Pt) ProbComp)
  | .inl n => EtMProof.coin n
  | .inr (.inl ⟨a, m⟩) => do
    if (← get).chal.isSome then return none
    let n ← sSlot a.2.2.salt
    let mk ← sKeyOf a.2.2.salt
    let e ← if b then StateT.lift (lIdeal C codec ℓ encT a)
      else pure ((lAeadK C codec ℓ encT idOf).enc mk ((a.1, a.2.1), a.2.2) m)
    modify fun st => { st with chal := some (a, e), chalSlot := some n }
    return some e
  | .inr (.inr ⟨a, e⟩) => do
    if e.2 ≠ a.2.2.salt then return none
    let _ ← sSlot a.2.2.salt
    if b || (← get).chal == some (a, e) then return none
    let mk ← sKeyOf a.2.2.salt
    return (lAeadK C codec ℓ encT idOf).dec mk ((a.1, a.2.1), a.2.2) e

@[expose] def saltFull (b : Bool) (B : OTAdv) : ProbComp (Bool × SaltSt Pt) :=
  (simulateQ (saltImpl C codec ℓ encT idOf b) B).run {}

@[expose] def saltRun (b : Bool) (B : OTAdv) : ProbComp Bool :=
  Prod.fst <$> saltFull C codec ℓ encT idOf b B

/-- Variant of `saltImpl` returning `none` on all decryptions at non-challenge salts. -/
@[expose] def saltImplNF (b : Bool) : QueryImpl (QSpecS Pt ℓ) (StateT (SaltSt Pt) ProbComp)
  | .inl n => EtMProof.coin n
  | .inr (.inl ⟨a, m⟩) => do
    if (← get).chal.isSome then return none
    let mk ← sKeyOf a.2.2.salt
    let e ← if b then StateT.lift (lIdeal C codec ℓ encT a)
      else pure ((lAeadK C codec ℓ encT idOf).enc mk ((a.1, a.2.1), a.2.2) m)
    modify fun st => { st with chal := some (a, e) }
    return some e
  | .inr (.inr ⟨a, e⟩) => do
    if e.2 ≠ a.2.2.salt then return none
    if b || !(isChalSalt (← get).chal a.2.2.salt) || (← get).chal == some (a, e) then return none
    let mk ← sKeyOf a.2.2.salt
    return (lAeadK C codec ℓ encT idOf).dec mk ((a.1, a.2.1), a.2.2) e

@[expose] def saltFullNF (b : Bool) (B : OTAdv) : ProbComp (Bool × SaltSt Pt) :=
  (simulateQ (saltImplNF C codec ℓ encT idOf b) B).run {}

@[expose] def saltRunNF (b : Bool) (B : OTAdv) : ProbComp Bool :=
  Prod.fst <$> saltFullNF C codec ℓ encT idOf b B

@[expose] def lSaltRedImpl (b : Bool) :
    QueryImpl (QSpecS Pt ℓ) (StateT (Option (ADType Pt × CtType)) (OracleComp PRFSpec)) := fun q =>
  let ae := lAeadK C codec ℓ encT idOf
  match q with
  | .inl n => StateT.lift (query (spec := PRFSpec) (.inl n))
  | .inr (.inl ⟨a, m⟩) => do
    if (← get).isSome then return none
    let mk ← StateT.lift (evalQuery (Input := Salt32) (Tag := DerivedMessageKeys) a.2.2.salt)
    let e ← if b then StateT.lift (liftM (lIdeal C codec ℓ encT a))
      else pure (ae.enc mk ((a.1, a.2.1), a.2.2) m)
    set (some (a, e)); return some e
  | .inr (.inr ⟨a, e⟩) => do
    if b || (← get) == some (a, e) || e.2 ≠ a.2.2.salt then return none
    let mk ← StateT.lift (evalQuery (Input := Salt32) (Tag := DerivedMessageKeys) a.2.2.salt)
    return ae.dec mk ((a.1, a.2.1), a.2.2) e

theorem lSaltRed_simulateQ_eq (b : Bool) (key : BitVec 256)
    {α : Type} (oa : OracleComp (QSpecS Pt ℓ) α) :
    ∀ (st : SaltSt Pt),
      (fun z : (α × Option (ADType Pt × CtType)) × PRFSt => z.1.1) <$>
        (simulateQ (prfImpl C.F)
          ((simulateQ (lSaltRedImpl C codec ℓ encT idOf b) oa).run st.chal)).run
          { key, b := true, table := st.table } =
      Prod.fst <$> (simulateQ (saltImpl C codec ℓ encT idOf b) oa).run st := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro st; simp
  | query_bind q k ih =>
    intro st
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    rcases q with n | ⟨a, m⟩ | ⟨a, e⟩
    · simp [lSaltRedImpl, saltImpl, prfImpl, EtMProof.coin]; exact bind_congr fun u => ih u st
    · by_cases hc : st.chal.isSome = true
      · simp [lSaltRedImpl, saltImpl, hc, ih none st]
      · have hev := prfImpl_evalQuery C.F a.2.2.salt { key, b := true, table := st.table } rfl
        wsim_simp [lSaltRedImpl, saltImpl, sKeyOf, hc, hev]
        cases hlk : st.table.lookup a.2.2.salt <;> cases b <;>
          simp [StateT.run_monadLift, simulateQ_prfImpl_liftM]
        · exact bind_congr fun mk => ih _ ⟨some (a, (lAeadK C codec ℓ encT idOf).enc mk
            ((a.1, a.2.1), a.2.2) m), (a.2.2.salt, mk) :: st.table,
            (stepSlot st.salts a.2.2.salt).2, some (stepSlot st.salts a.2.2.salt).1⟩
        · exact bind_congr fun mk => bind_congr fun e' => ih (some e') ⟨some (a, e'),
            (a.2.2.salt, mk) :: st.table, (stepSlot st.salts a.2.2.salt).2,
            some (stepSlot st.salts a.2.2.salt).1⟩
        · exact ih _ ⟨some (a, (lAeadK C codec ℓ encT idOf).enc _ ((a.1, a.2.1), a.2.2) m),
            st.table, (stepSlot st.salts a.2.2.salt).2, some (stepSlot st.salts a.2.2.salt).1⟩
        · exact bind_congr fun e' => ih (some e') ⟨some (a, e'), st.table,
            (stepSlot st.salts a.2.2.salt).2, some (stepSlot st.salts a.2.2.salt).1⟩
    · by_cases hs : e.2 ≠ a.2.2.salt
      · simp [lSaltRedImpl, saltImpl, hs, ih none st]
      · simp only [ne_eq, Decidable.not_not] at hs
        by_cases hbc : (b || (st.chal == some (a, e))) = true
        · wsim_simp [lSaltRedImpl, saltImpl, hs, hbc]
          exact ih none ⟨st.chal, st.table, (stepSlot st.salts a.2.2.salt).2, st.chalSlot⟩
        · have hev := prfImpl_evalQuery C.F a.2.2.salt { key, b := true, table := st.table } rfl
          wsim_simp [lSaltRedImpl, saltImpl, sKeyOf, hs, hbc, hev]
          cases hlk : st.table.lookup a.2.2.salt with
          | some _ =>
            simp only [pure_bind]
            exact ih _ ⟨st.chal, st.table, (stepSlot st.salts a.2.2.salt).2, st.chalSlot⟩
          | none =>
            simp; exact bind_congr fun mk =>
              ih _ ⟨st.chal, (a.2.2.salt, mk) :: st.table, (stepSlot st.salts a.2.2.salt).2, st.chalSlot⟩

@[expose] def wireBranch (b : Bool) (j : ℕ) (B : OTAdv) : ProbComp Bool := do
  let key ← $ᵗ DerivedMessageKeys
  (simulateQ (wImpl C codec ℓ) (lWireRed C codec ℓ encT idOf j B)).run' { key, b, chal := none }

theorem wireOtccaAdvantage_eq_boolDist (j : ℕ) (B : OTAdv) :
    (lWire C codec ℓ).wireOtccaAdvantage (lWireRed C codec ℓ encT idOf j B) =
      𝒟[wireBranch C codec ℓ encT idOf true j B].boolDist
        𝒟[wireBranch C codec ℓ encT idOf false j B] := by
  unfold wireOtccaAdvantage wireOtccaGame
  have hcoin : ∀ x : Bool, 𝒟[($ᵗ Bool : ProbComp Bool)] {x} = 1 / 2 := fun _ => by simp
  rw [← evalDist_boolBias_bind_coin ($ᵗ Bool)
    (wireBranch C codec ℓ encT idOf true j B) (wireBranch C codec ℓ encT idOf false j B)
    (hcoin true) (hcoin false)]
  congr 2; exact bind_congr fun b => by cases b <;> rfl

/-! ## Ideal world (`b = true`) -/

private def wIdealImpl (j : ℕ) : QueryImpl (QSpecS Pt ℓ) (StateT WRedSt ProbComp) := fun q =>
  let _ := idOf; match q with
  | .inl n => EtMProof.coin n
  | .inr (.inl ⟨a, _⟩) => do
    let st ← get; if st.2.2.2 then return none
    let (n, salts') := stepSlot st.1 a.2.2.salt
    if n ≠ j then set (salts', st.2.1, true, true); return none
    set (salts', st.2.1, st.2.2.1, true)
    return some (← StateT.lift (lIdeal C codec ℓ encT a))
  | .inr (.inr ⟨a, e⟩) => do
    let st ← get; if !st.2.2.2 || e.2 ≠ a.2.2.salt then return none
    set ((stepSlot st.1 a.2.2.salt).2, st.2.1, st.2.2.1, st.2.2.2); return none

private theorem wRedImpl_ideal_eq (j : ℕ) {α : Type} (oa : OracleComp (QSpecS Pt ℓ) α) :
    ∀ (st : WRedSt) (wst : WSt), wst.b = true → (st.2.2.2 = false → wst.chal.isSome = false) →
      Prod.fst <$> (simulateQ (wImpl C codec ℓ)
        ((simulateQ (wRedImpl C codec ℓ encT idOf j) oa).run st)).run wst =
      (simulateQ (wIdealImpl C codec ℓ encT idOf j) oa).run st := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; simp
  | query_bind q k ih =>
    intro st wst hwb hchal
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    rcases q with n | ⟨a, m⟩ | ⟨a, e⟩
    · simp [wRedImpl, wIdealImpl, wImpl, EtMProof.coin]
      exact bind_congr fun u => ih u st wst hwb hchal
    · cases heq : st.2.2.2
      · by_cases hnj : (stepSlot st.1 a.2.2.salt).1 ≠ j
        · wsim_simp [wRedImpl, wIdealImpl, heq, hnj]
          exact ih none ((stepSlot st.1 a.2.2.salt).2, st.2.1, true, true) wst hwb (by simp)
        · simp only [ne_eq, Decidable.not_not] at hnj
          wsim_simp [wRedImpl, wIdealImpl, heq, hnj,
            wImpl_enc_ideal C codec ℓ _ _ _ wst hwb (hchal heq), lIdeal, bind_map_left]
          exact congrArg (Bind.bind (m := ProbComp) _) (funext fun wc =>
            ih (some (wc, a.2.2.salt)) ((stepSlot st.1 a.2.2.salt).2, st.2.1, st.2.2.1, true)
              { wst with chal := some (lIds idOf a.2.1.1, wc) } hwb (by simp))
      · wsim_simp [wRedImpl, wIdealImpl, heq]; exact ih none st wst hwb hchal
    · by_cases hs : e.2 ≠ a.2.2.salt
      · wsim_simp [wRedImpl, wIdealImpl, hs]; exact ih none st wst hwb hchal
      · simp only [ne_eq, Decidable.not_not] at hs
        cases heq : st.2.2.2
        · wsim_simp [wRedImpl, wIdealImpl, heq]; exact ih none st wst hwb hchal
        · by_cases hnj : (stepSlot st.1 a.2.2.salt).1 = j <;>
            wsim_simp [wRedImpl, wIdealImpl, heq, hs, hnj, wImpl_dec_ideal C codec ℓ _ _ wst hwb] <;>
            exact ih none ((stepSlot st.1 a.2.2.salt).2, st.2.1, st.2.2.1, true) wst hwb (by simp)

private theorem evalDist_wireIdeal_zero_eq_saltRun_true_aux (oa : OracleComp (QSpecS Pt ℓ) Bool) :
    ∀ (st : WRedSt) (sst : SaltSt Pt),
      st.2.2.1 = false → st.2.2.2 = sst.chal.isSome → (st.2.2.2 = false → st.1 = []) →
      𝒟[(simulateQ (wIdealImpl C codec ℓ encT idOf 0) oa).run st >>= fun z =>
        if z.2.2.2.1 || (!z.2.2.2.2 && (0 : ℕ) ≠ 0) then $ᵗ Bool else pure z.1] =
      𝒟[(simulateQ (saltImpl C codec ℓ encT idOf true) oa).run sst >>= fun z => pure z.1] := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro st _ hab _ _; simp [hab]
  | query_bind q k ih =>
    intro st sst hab hch hnil
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, bind_assoc]
    rcases q with n | ⟨a, m⟩ | ⟨a, e⟩
    · simp only [wIdealImpl, saltImpl, EtMProof.coin, QueryImpl.liftTarget_apply,
        QueryImpl.ofLift_apply, StateT.run_monadLift, bind_assoc, pure_bind]
      exact evalDist_bind_congr _ _ _ fun u => ih u st sst hab hch hnil
    · cases heq : st.2.2.2
      · have hcf : sst.chal.isSome = false := hch.symm.trans heq
        have hn0 : (stepSlot st.1 a.2.2.salt).1 = 0 := by simp [hnil heq, stepSlot]
        wsim_simp [wIdealImpl, saltImpl, heq, hn0, hcf]
        symm
        refine (evalDist_bind_congr_support _ _
          (fun _ => (lIdeal C codec ℓ encT a) >>= fun x =>
            (simulateQ (wIdealImpl C codec ℓ encT idOf 0) (k (some x))).run
              ((stepSlot st.1 a.2.2.salt).2, st.2.1, st.2.2.1, true) >>= fun z =>
            if z.2.2.2.1 || (!z.2.2.2.2 && (0 : ℕ) ≠ 0) then $ᵗ Bool else pure z.1)
          fun ⟨_, sst₁⟩ _ => evalDist_bind_congr _ _ _ fun e' =>
            (ih (some e') ((stepSlot st.1 a.2.2.salt).2, st.2.1, st.2.2.1, true)
              { sst₁ with chal := some (a, e'), chalSlot := some (stepSlot sst.salts a.2.2.salt).1 }
              hab rfl (by simp)).symm).trans (OracleComp.evalDist_bind_const _ _)
      · wsim_simp [wIdealImpl, saltImpl, heq, hch.symm.trans heq]; exact ih none st sst hab hch hnil
    · by_cases hs : e.2 ≠ a.2.2.salt
      · wsim_simp [wIdealImpl, saltImpl, hs]; exact ih none st sst hab hch hnil
      · simp only [ne_eq, Decidable.not_not] at hs
        cases heq : st.2.2.2
        · wsim_simp [wIdealImpl, saltImpl, heq, hs]
          exact ih none st { sst with salts := (stepSlot sst.salts a.2.2.salt).2 } hab hch hnil
        · wsim_simp [wIdealImpl, saltImpl, heq, hs]
          exact ih none ((stepSlot st.1 a.2.2.salt).2, st.2.1, st.2.2.1, true)
            { sst with salts := (stepSlot sst.salts a.2.2.salt).2 }
            hab (hch.symm.trans heq).symm (by simp)

theorem evalDist_wireBranch_true_zero (B : OTAdv) :
    𝒟[wireBranch C codec ℓ encT idOf true 0 B] = 𝒟[saltRun C codec ℓ encT idOf true B] := by
  have h1 : 𝒟[wireBranch C codec ℓ encT idOf true 0 B] =
      𝒟[(simulateQ (wIdealImpl C codec ℓ encT idOf 0) B).run ([], [], false, false) >>= fun z =>
        if z.2.2.2.1 || (!z.2.2.2.2 && (0 : ℕ) ≠ 0) then $ᵗ Bool else pure z.1] := by
    unfold wireBranch; rw [lWireRed_eq]
    have hkey : ∀ key : DerivedMessageKeys,
        (simulateQ (wImpl C codec ℓ) _).run' { key, b := true, chal := none } =
        ((simulateQ (wIdealImpl C codec ℓ encT idOf 0) B).run ([], [], false, false) >>= fun z =>
          if z.2.2.2.1 || (!z.2.2.2.2 && (0 : ℕ) ≠ 0) then $ᵗ Bool else pure z.1) := fun key => by
      rw [run_wImpl_post, ← wRedImpl_ideal_eq C codec ℓ encT idOf 0 B ([], [], false, false)
        { key, b := true, chal := none } rfl (fun _ => rfl), bind_map_left]
    simp only [hkey, OracleComp.evalDist_bind_const]
  rw [h1, saltRun, saltFull, map_eq_bind_pure_comp]
  exact evalDist_wireIdeal_zero_eq_saltRun_true_aux C codec ℓ encT idOf B
    ([], [], false, false) {} rfl rfl (fun _ => rfl)

/-! ## Real world (`b = false`) -/

@[expose] def wRealStep (j : ℕ)
    (getK : StateT (WRealH × Option DerivedMessageKeys) ProbComp DerivedMessageKeys) :
    QueryImpl (QSpecS Pt ℓ) (StateT (WRealH × Option DerivedMessageKeys) ProbComp)
  | .inl n => onH (EtMProof.coin n)
  | .inr (.inl ⟨a, m⟩) => do
    let ⟨st, wc⟩ ← onH get
    if st.2.2.2 then return none
    let (n, salts') := stepSlot st.1 a.2.2.salt
    if n ≠ j then onH (set ((salts', st.2.1, true, true), wc)); return none
    let k' ← getK
    let wc' := (lWire C codec ℓ).enc k' (lIds idOf a.2.1.1) (lHeader encT a.1 a.2.1 a.2.2) m
    onH (set ((salts', st.2.1, st.2.2.1, true), some (lIds idOf a.2.1.1, wc')))
    return some (wc', a.2.2.salt)
  | .inr (.inr ⟨a, e⟩) => do
    let ⟨st, wc⟩ ← onH get
    if !st.2.2.2 || e.2 ≠ a.2.2.salt then return none
    let (n, salts') := stepSlot st.1 a.2.2.salt
    onH (set ((salts', st.2.1, st.2.2.1, st.2.2.2), wc))
    if n = j then
      if wc == some (lIds idOf a.2.1.1, e.1) then return none
      else return (lAeadK C codec ℓ encT idOf).dec (← getK) ((a.1, a.2.1), a.2.2) e
    else return none

private theorem wRealStep_rc (j : ℕ) :
    ∀ t, RC (fillKey (H := WRealH))
      (wRealStep C codec ℓ encT idOf j getSlotKey t)
      (wRealStep C codec ℓ encT idOf j readSlotKey t) := by
  rintro (n | ⟨a, m⟩ | ⟨a, e⟩)
  · exact rc_onH _
  · refine (rc_onH _).bind fun ⟨st, wc⟩ => ?_
    dsimp only; split_ifs
    · exact RC.pure (idem_fillKey (H := WRealH)) _
    · exact (rc_onH _).bind fun _ => RC.pure (idem_fillKey (H := WRealH)) _
    · exact rc_getSlotKey.bind fun _ => (rc_onH _).bind fun _ => RC.pure (idem_fillKey (H := WRealH)) _
  · refine (rc_onH _).bind fun ⟨st, wc⟩ => ?_
    dsimp only; split_ifs
    · exact RC.pure (idem_fillKey (H := WRealH)) _
    · exact (rc_onH _).bind fun _ => RC.pure (idem_fillKey (H := WRealH)) _
    · exact (rc_onH _).bind fun _ => rc_getSlotKey.bind fun _ => RC.pure (idem_fillKey (H := WRealH)) _
    · exact (rc_onH _).bind fun _ => RC.pure (idem_fillKey (H := WRealH)) _

private theorem wRedImpl_real_eq (j : ℕ) {α : Type} (oa : OracleComp (QSpecS Pt ℓ) α) :
    ∀ (st : WRedSt) (key : DerivedMessageKeys)
      (wchal : Option (SerializedIdentityKeys × (List (BitVec 8) × BitVec 64))),
      (st.2.2.2 = false → wchal.isSome = false) →
      (fun z : (α × WRedSt) × WSt => (z.1.1, ((z.1.2, z.2.chal), some z.2.key))) <$>
        (simulateQ (wImpl C codec ℓ)
          ((simulateQ (wRedImpl C codec ℓ encT idOf j) oa).run st)).run
          { key, b := false, chal := wchal } =
      (simulateQ (wRealStep C codec ℓ encT idOf j readSlotKey) oa).run ((st, wchal), some key) := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _ _ _; simp
  | query_bind q k ih =>
    intro st key wchal hchal
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      id_map, StateT.run_bind, map_bind]
    rcases q with n | ⟨a, m⟩ | ⟨a, e⟩
    · simp [wRedImpl, wRealStep, wImpl, onH, EtMProof.coin]
      exact bind_congr fun u => ih u st key wchal hchal
    · cases heq : st.2.2.2
      · by_cases hnj : (stepSlot st.1 a.2.2.salt).1 ≠ j
        · wsim_simp [wRedImpl, wRealStep, onH, heq, hnj]
          exact ih none ((stepSlot st.1 a.2.2.salt).2, st.2.1, true, true) key wchal (by simp)
        · simp only [ne_eq, Decidable.not_not] at hnj
          wsim_simp [wRedImpl, wRealStep, onH, readSlotKey_run, heq, hnj,
            wImpl_enc_real C codec ℓ _ _ _ { key, b := false, chal := wchal } rfl (hchal heq)]
          exact ih (some ((lWire C codec ℓ).enc key (lIds idOf a.2.1.1)
              (lHeader encT a.1 a.2.1 a.2.2) m, a.2.2.salt))
            ((stepSlot st.1 a.2.2.salt).2, st.2.1, st.2.2.1, true) key
            (some (lIds idOf a.2.1.1, (lWire C codec ℓ).enc key (lIds idOf a.2.1.1)
              (lHeader encT a.1 a.2.1 a.2.2) m)) (by simp)
      · wsim_simp [wRedImpl, wRealStep, onH, heq]; exact ih none st key wchal hchal
    · by_cases hs : e.2 ≠ a.2.2.salt
      · wsim_simp [wRedImpl, wRealStep, onH, hs]; exact ih none st key wchal hchal
      · simp only [ne_eq, Decidable.not_not] at hs
        cases heq : st.2.2.2
        · wsim_simp [wRedImpl, wRealStep, onH, heq]; exact ih none st key wchal hchal
        · by_cases hnj : (stepSlot st.1 a.2.2.salt).1 = j
          · by_cases hwc : (wchal == some (lIds idOf a.2.1.1, e.1)) = true
            · wsim_simp [wRedImpl, wRealStep, onH, heq, hs, hnj, hwc,
                wImpl_dec_real C codec ℓ _ _ { key, b := false, chal := wchal } rfl]
              exact ih none ((stepSlot st.1 a.2.2.salt).2, st.2.1, st.2.2.1, true) key wchal (by simp)
            · wsim_simp [wRedImpl, wRealStep, onH, readSlotKey_run, heq, hs, hnj, hwc,
                wImpl_dec_real C codec ℓ _ _ { key, b := false, chal := wchal } rfl, lAeadK]
              cases (lWire C codec ℓ).dec key (lIds idOf a.2.1.1) e.1 <;>
                exact ih _ ((stepSlot st.1 a.2.2.salt).2, st.2.1, st.2.2.1, true) key wchal (by simp)
          · wsim_simp [wRedImpl, wRealStep, onH, heq, hs, hnj]
            exact ih none ((stepSlot st.1 a.2.2.salt).2, st.2.1, st.2.2.1, true) key wchal (by simp)

theorem evalDist_wireBranch_false_eq_lazy (j : ℕ) (B : OTAdv) :
    𝒟[wireBranch C codec ℓ encT idOf false j B] =
      𝒟[(simulateQ (wRealStep C codec ℓ encT idOf j getSlotKey) B).run
          ((([], [], false, false), none), none) >>= fun z =>
        if z.2.1.1.2.2.1 || (!z.2.1.1.2.2.2 && j ≠ 0) then $ᵗ Bool else pure z.1] := by
  rw [← evalDist_eager_eq_lazy (wRealStep C codec ℓ encT idOf j getSlotKey)
    (wRealStep C codec ℓ encT idOf j readSlotKey) (wRealStep_rc C codec ℓ encT idOf j)
    B (([], [], false, false), none)
    (fun b' h => if h.1.2.2.1 || (!h.1.2.2.2 && j ≠ 0) then $ᵗ Bool else pure b')]
  unfold wireBranch; rw [lWireRed_eq]
  refine evalDist_bind_congr ($ᵗ DerivedMessageKeys) _ _ fun key => congrArg evalDist ?_
  rw [run_wImpl_post, ← wRedImpl_real_eq C codec ℓ encT idOf j B ([], [], false, false) key none
    (fun _ => rfl), bind_map_left]

end WireParams

end CryptoGames.LibsignalSM.Proofs.WireHop
