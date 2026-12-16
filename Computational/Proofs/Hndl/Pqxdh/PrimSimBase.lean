/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.Pqxdh.Defs
public import Computational.Proofs.Hndl.Pqxdh.SamplingBase
public import Computational.Proofs.Hndl.Pqxdh.HybridsDefs
import Computational.Proofs.GameHop.Rnd
import VCVio.EvalDist.Monad.Basic
import ProofLib.Solvers

/-!
# Shared primitive-oracle simulation helpers for standard-model HNDL reductions

**Checked by Lean.** Reusable `OracleComp (PrimBaseSpec + C)` building blocks shared by the
`KemIndCca` (`Hop2KemCca.lean`) and `HkdfPrf` (`Hop3HkdfPrf.lean`) standard-model HNDL reductions:
query bounds (`IsPrimRightBounded`), stateless/stateful simulation (`SimPure`/`SimProb`),
`Setup`-bounded list invariants (`StateLenInv`, `SpkTableInv`), lifted PQXDH helpers, and the
fuel-bounded runner `runWithFuel`.
-/

set_option autoImplicit false

public section

namespace Computational.Proofs.Hndl.Pqxdh.PrimSimBase

open OracleComp OracleSpec
open SignalPqxdh (AcceptKeysInput Bytes DRKey HandshakeHdr KeyIndAdversary
  KeyIndInitiatorEntry KeyIndQuery KeyIndRespEntry KeyIndResponse KeyIndState OpkEntry
  PreKeyBundleInput PrimBaseSpec PrimQuery Primitives PrincipalEntry QueryBudget SessionId
  Setup SpkBundleEntry checkBundleProvenance encodeEC encodeKEM findHonestPrincipal
  isGameQuery isGameSpk isHonestUncorruptedPeer isKeyIndInitStillFresh
  isKeyIndRespStillFresh isKeyIndSessionTestable isPrimQuery keyIndInitCorruptionClause
  keyIndPartner keyIndPartnerRandKey? koskBundleOk koskSenderOk kyberCtLen pqxdhKeyIndImpl
  pqxdhKeyIndImpl1KeyReal primBaseImpl primImpl primSpec recordKeyIndResp registerAdvKey
  resolveSigPk sampleBytes32 sampleCoins32 sampleDRKey96 sampleKemKeyGen sampleRandom64
  sampleScalar32)
open Computational.Proofs.GameHop.Rnd (evalDistEq_bind_right_of_mem_support)
open Computational.Proofs.Hndl.Pqxdh.Defs (HkdfPrf KemIndCca allTestedCleanHndl
  hndlRedPrimBudget pairFlatIdx sendSlotIdx sendSlotIdx_inj spkFlatIdx spkFlatIdx_inj)
open Computational.Proofs.Hndl.Pqxdh.SamplingBase (chalQ embedUnifTo
  isQueryBoundP_chalQ_prim isQueryBoundP_chalQ_right isQueryBoundP_embedUnifTo_prim
  isQueryBoundP_embedUnifTo_right isQueryBoundP_primChalQ_prim isQueryBoundP_primChalQ_right
  primChalQ sampleFinVec simulateQ_embedUnifTo simulateQ_embedUnifTo_stateT)
open Computational.Proofs.Hndl.Pqxdh.HybridsDefs (HndlTables acceptKeysPreChecks
  badHndlTable findHonestBundleIdx hasCtCollision hasEkCollision hasPkCollision
  hndlKemHybridImpl kemCtAt kemEncAt)

abbrev KemKeysFn (S : Setup) := Fin S.N_spk_tot → Bytes × Bytes
abbrev EkVecFn (S : Setup) := Fin S.N_send_tot → Bytes
abbrev PairVecFn (S : Setup) (α : Type) := Fin (S.N_spk_tot * S.N_send_tot) → α
abbrev PrinsList := List (Nat × PrincipalEntry)
abbrev SpksList := List ((Nat × Nat) × SpkBundleEntry)
abbrev OpksList := List ((Nat × Nat × Nat) × OpkEntry)
abbrev AdvsList := List (Bytes × Bytes)
abbrev IsCommonQuery {S : Setup} : KeyIndQuery S → Prop
  | .initiateOPK .. | .initiateNoOPK .. | .acceptOPK .. | .acceptNoOPK .. => False
  | _ => True

theorem evalDistEq_of_eq {α : Type} {a b : ProbComp α} (h : a = b) : a =ᵈ b :=
  h ▸ EvalDistEq.rfl

theorem evalDistEq_bind_const {α β : Type} (mx : ProbComp α) (my : ProbComp β) :
    (mx >>= fun _ => my) =ᵈ my := by
  let : MeasurableSpace β := ⊤; let : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_const mx my)

theorem evalDistEq_bind_bind_swap {α β γ : Type}
    (mx : ProbComp α) (my : ProbComp β) (f : α → β → ProbComp γ) :
    (mx >>= fun a => my >>= fun b => f a b) =ᵈ (my >>= fun b => mx >>= fun a => f a b) := by
  let : MeasurableSpace γ := ⊤; let : DiscreteMeasurableSpace γ := ⟨fun _ => trivial⟩
  exact EvalDistEq.of_evalDist_eq (OracleComp.evalDist_bind_bind_swap mx my f)

theorem stateT_run_ite {m : Type → Type} {σ α : Type} (c : Prop) [Decidable c]
    (a b : StateT σ m α) (st : σ) :
    (if c then a else b).run st = if c then a.run st else b.run st := by
  split_ifs <;> rfl

/-! ## 1. Unified query bounds and pure/probabilistic simulation predicates -/

/-- Pure evaluation of `PrimQuery` under `P`. -/
@[expose] def evalPrim (P : Primitives) : (q : PrimQuery) → primSpec.Range q
  | .x25519 sk pk          => P.x25519 sk pk
  | .x25519Base sk         => P.x25519Base sk
  | .isCanonical pk        => P.isCanonical pk
  | .pow8 pk               => P.pow8 pk
  | .sigPkGen sk           => P.sigPkGen sk
  | .sigSign sk m r        => P.sigSign sk m r
  | .sigVerify pk m sg     => P.sigVerify pk m sg
  | .kemKeyGen seed        => P.kemKeyGen seed
  | .kemEncaps pk r        => P.kemEncaps pk r
  | .kemDecaps sk ct       => P.kemDecaps sk ct
  | .hkdfDerive96 ikm      => P.hkdfDerive96 ikm
  | .rootCreateChain rk dh => P.rootCreateChain rk dh
  | .chainKdfSeed ck       => P.chainKdfSeed ck
  | .chainKdfNext ck       => P.chainKdfNext ck
  | .spqrInitSend p r      => P.spqrInitSend p r
  | .spqrInitRecv p m      => P.spqrInitRecv p m
  | .deriveMsgKeys m s     => P.deriveMsgKeys m s
  | .aeadEnc mk ad pt      => P.aeadEnc mk ad pt
  | .aeadDec mk ad ct      => P.aeadDec mk ad ct

private theorem primImpl_eq_pure_evalPrim (P : Primitives) (q : PrimQuery) :
    primImpl P q = pure (evalPrim P q) := by
  cases q <;> rfl

section WithChal
variable {ι : Type} {C : OracleSpec.{0, 0} ι}

/-- Joint bound on primitive queries (`isPrimQuery`) and right-hand challenger queries (`isRight`)
for any computation over `PrimBaseSpec + C`. -/
@[expose] def IsPrimRightBounded {α : Type}
    (c : OracleComp (PrimBaseSpec + C) α) (p r : ℕ) : Prop :=
  c.IsQueryBoundP (fun q => isPrimQuery q = true) p ∧
  c.IsQueryBoundP (fun q => q.isRight = true) r

theorem IsPrimRightBounded.mono {α : Type} {c : OracleComp (PrimBaseSpec + C) α}
    {p₁ p₂ r₁ r₂ : ℕ} (h : IsPrimRightBounded c p₁ r₁) (hp : p₁ ≤ p₂) (hr : r₁ ≤ r₂) :
    IsPrimRightBounded c p₂ r₂ :=
  ⟨h.1.mono hp, h.2.mono hr⟩

theorem IsPrimRightBounded.pure {α : Type} (a : α) :
    IsPrimRightBounded (C := C) (pure a) 0 0 :=
  ⟨isQueryBoundP_pure _ _ _, isQueryBoundP_pure _ _ _⟩

theorem IsPrimRightBounded.pure0 {α : Type} (a : α) {p r : ℕ} :
    IsPrimRightBounded (C := C) (Pure.pure a) p r :=
  (IsPrimRightBounded.pure a).mono (Nat.zero_le _) (Nat.zero_le _)

theorem IsPrimRightBounded.embedUnif {α : Type} (mx : ProbComp α) :
    IsPrimRightBounded (embedUnifTo (C := C) mx) 0 0 :=
  ⟨isQueryBoundP_embedUnifTo_prim mx, isQueryBoundP_embedUnifTo_right mx⟩

theorem IsPrimRightBounded.primQ (q : PrimQuery) :
    IsPrimRightBounded (primChalQ (C := C) q) 1 0 :=
  ⟨isQueryBoundP_primChalQ_prim q, isQueryBoundP_primChalQ_right q⟩

theorem IsPrimRightBounded.chalQ (q : ι) :
    IsPrimRightBounded (chalQ (C := C) q) 0 1 :=
  ⟨isQueryBoundP_chalQ_prim q, isQueryBoundP_chalQ_right q⟩

theorem IsPrimRightBounded.bind {α β : Type} {c : OracleComp (PrimBaseSpec + C) α}
    {k : α → OracleComp (PrimBaseSpec + C) β} {p₁ p₂ r₁ r₂ : ℕ}
    (hc : IsPrimRightBounded c p₁ r₁) (hk : ∀ a, IsPrimRightBounded (k a) p₂ r₂) :
    IsPrimRightBounded (c >>= k) (p₁ + p₂) (r₁ + r₂) :=
  ⟨isQueryBoundP_bind hc.1 (fun a _ => (hk a).1), isQueryBoundP_bind hc.2 (fun a _ => (hk a).2)⟩

theorem IsPrimRightBounded.ite {α : Type} (b : Bool) {c₁ c₂ : OracleComp (PrimBaseSpec + C) α}
    {p r : ℕ} (h₁ : b = true → IsPrimRightBounded c₁ p r)
    (h₂ : b = false → IsPrimRightBounded c₂ p r) :
    IsPrimRightBounded (if b then c₁ else c₂) p r := by
  cases b
  · simpa using h₂ rfl
  · simpa using h₁ rfl

/-- Deterministic simulation of a challenger-free primitive computation into both stateless
`ProbComp` and stateful `StateT τ ProbComp` challengers. -/
@[expose] def SimPure {α : Type} (P : Primitives)
    (c : OracleComp (PrimBaseSpec + C) α) (v : α) : Prop :=
  (∀ cImpl : QueryImpl C ProbComp, simulateQ (primBaseImpl P + cImpl) c = pure v) ∧
  (∀ (τ : Type) (cImpl : QueryImpl C (StateT τ ProbComp)) (t : τ),
    (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl) c).run t = pure (v, t))

/-- Probabilistic simulation of a challenger-free computation into both stateless `ProbComp` and
stateful `StateT τ ProbComp` challengers. -/
@[expose] def SimProb {α : Type} (P : Primitives)
    (c : OracleComp (PrimBaseSpec + C) α) (mx : ProbComp α) : Prop :=
  (∀ cImpl : QueryImpl C ProbComp, simulateQ (primBaseImpl P + cImpl) c = mx) ∧
  (∀ (τ : Type) (cImpl : QueryImpl C (StateT τ ProbComp)) (t : τ),
    (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl) c).run t =
      (mx >>= fun a => pure (a, t)))

theorem SimPure.toSimProb {α : Type} {P : Primitives}
    {c : OracleComp (PrimBaseSpec + C) α} {v : α} (h : SimPure P c v) :
    SimProb P c (pure v) :=
  ⟨h.1, fun τ cImpl t => by rw [h.2 τ cImpl t, pure_bind]⟩

theorem SimPure.pure {α : Type} (P : Primitives) (v : α) :
    SimPure (C := C) P (pure v) v :=
  ⟨fun _ => by simp, fun _ _ _ => by simp⟩

theorem SimPure.primQ (P : Primitives) (q : PrimQuery) :
    SimPure (C := C) P (primChalQ q) (evalPrim P q) :=
  ⟨fun _ => by
    unfold primChalQ
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    exact primImpl_eq_pure_evalPrim P q,
   fun τ _ t => by
    unfold primChalQ
    simp only [simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query, id_map]
    change (((primBaseImpl P).liftTarget (StateT τ ProbComp) (.inr q))).run t =
      Pure.pure (evalPrim P q, t)
    simp only [QueryImpl.liftTarget_apply, primBaseImpl, QueryImpl.add_apply_inr,
      primImpl_eq_pure_evalPrim, StateT.run_monadLift, monadLift_self, pure_bind]⟩

theorem SimPure.bind {α β : Type} {P : Primitives}
    {c : OracleComp (PrimBaseSpec + C) α} {k : α → OracleComp (PrimBaseSpec + C) β}
    {v : α} {w : β} (hc : SimPure P c v) (hk : SimPure P (k v) w) :
    SimPure P (c >>= k) w :=
  ⟨fun cImpl => by rw [simulateQ_bind, hc.1 cImpl, pure_bind, hk.1 cImpl],
   fun τ cImpl t => by rw [simulateQ_bind, StateT.run_bind, hc.2 τ cImpl t, pure_bind, hk.2 τ cImpl t]⟩

theorem SimProb.pure {α : Type} (P : Primitives) (v : α) :
    SimProb (C := C) P (Pure.pure v) (Pure.pure v) :=
  (SimPure.pure P v).toSimProb

theorem SimProb.embedUnif {α : Type} (P : Primitives) (mx : ProbComp α) :
    SimProb (C := C) P (embedUnifTo mx) mx :=
  ⟨fun cImpl => simulateQ_embedUnifTo P cImpl mx,
   fun _ cImpl t => simulateQ_embedUnifTo_stateT P cImpl mx t⟩

theorem SimProb.bind {α β : Type} {P : Primitives}
    {c : OracleComp (PrimBaseSpec + C) α} {k : α → OracleComp (PrimBaseSpec + C) β}
    {mx : ProbComp α} {ky : α → ProbComp β}
    (hc : SimProb P c mx) (hk : ∀ a, SimProb P (k a) (ky a)) :
    SimProb P (c >>= k) (mx >>= ky) :=
  ⟨fun cImpl => by rw [simulateQ_bind, hc.1 cImpl]; exact bind_congr fun a => (hk a).1 cImpl,
   fun τ cImpl t => by
    rw [simulateQ_bind, StateT.run_bind, hc.2 τ cImpl t, bind_assoc, bind_assoc]
    exact bind_congr fun a => (pure_bind (a, t) _).trans ((hk a).2 τ cImpl t)⟩

theorem SimProb.bind_pure {α β : Type} {P : Primitives}
    {c : OracleComp (PrimBaseSpec + C) α} {k : α → OracleComp (PrimBaseSpec + C) β}
    {v : α} {my : ProbComp β} (hc : SimPure P c v) (hk : SimProb P (k v) my) :
    SimProb P (c >>= k) my :=
  ⟨fun cImpl => by rw [simulateQ_bind, hc.1 cImpl, pure_bind, hk.1 cImpl],
   fun τ cImpl t => by rw [simulateQ_bind, StateT.run_bind, hc.2 τ cImpl t, pure_bind, hk.2 τ cImpl t]⟩

theorem simulateQ_chalQ (P : Primitives) (cImpl : QueryImpl C ProbComp) (q : ι) :
    simulateQ (primBaseImpl P + cImpl) (chalQ q) = cImpl q := by
  simp [chalQ, simulateQ_query]

theorem simulateQ_chalQ_stateT {τ : Type} (P : Primitives)
    (cImpl : QueryImpl C (StateT τ ProbComp)) (q : ι) (t : τ) :
    (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl) (chalQ q)).run t =
      (cImpl q).run t := by
  simp [chalQ, simulateQ_query]

/-! ## 2. Generic finite-vector and list primitive combinators -/

/-- Evaluates `f : Fin n → OracleComp (PrimBaseSpec + C) α` across all indices `0 .. n-1`,
returning a total function `Fin n → α`. -/
@[expose] def mapFinPrim {α : Type} :
    (n : ℕ) → (Fin n → OracleComp (PrimBaseSpec + C) α) →
      OracleComp (PrimBaseSpec + C) (Fin n → α)
  | 0, _     => pure Fin.elim0
  | n + 1, f =>
    f ⟨0, Nat.zero_lt_succ n⟩ >>= fun x =>
    mapFinPrim n (fun i => f i.succ) >>= fun g =>
    pure (Fin.cases x g)

theorem mapFinPrim_bounded {α : Type} (n : ℕ) (f : Fin n → OracleComp (PrimBaseSpec + C) α)
    (p r : ℕ) (hf : ∀ i, IsPrimRightBounded (f i) p r) :
    IsPrimRightBounded (mapFinPrim n f) (n * p) (n * r) := by
  induction n with
  | zero => simpa [mapFinPrim] using IsPrimRightBounded.pure (C := C) Fin.elim0
  | succ n ih =>
    dsimp only [mapFinPrim]
    exact ((hf ⟨0, Nat.zero_lt_succ n⟩).bind fun x =>
      (ih (fun i => f i.succ) (fun i => hf i.succ)).bind fun g =>
        IsPrimRightBounded.pure (α := Fin (n + 1) → α) (Fin.cases x g)).mono
      (p₂ := (n + 1) * p) (r₂ := (n + 1) * r)
      (Nat.le_of_eq (by nat_ring)) (Nat.le_of_eq (by nat_ring))

theorem mapFinPrim_simPure {α : Type} (P : Primitives) (n : ℕ)
    (f : Fin n → OracleComp (PrimBaseSpec + C) α) (g : Fin n → α)
    (hf : ∀ i, SimPure P (f i) (g i)) :
    SimPure P (mapFinPrim n f) g := by
  induction n with
  | zero =>
    simpa [mapFinPrim, show (Fin.elim0 : Fin 0 → α) = g from funext fun i => i.elim0] using
      SimPure.pure (C := C) P g
  | succ n ih =>
    dsimp only [mapFinPrim]
    have hEq : (Fin.cases (g ⟨0, Nat.zero_lt_succ n⟩) (fun i => g i.succ) : Fin (n + 1) → α) = g :=
      funext fun i => Fin.cases rfl (fun _ => rfl) i
    exact (hf ⟨0, Nat.zero_lt_succ n⟩).bind ((ih (fun i => f i.succ) (fun i => g i.succ)
      (fun i => hf i.succ)).bind (hEq ▸ SimPure.pure P g))

theorem mapFinPrim_simProb_const {α : Type} (P : Primitives) (n : ℕ)
    (c : OracleComp (PrimBaseSpec + C) α) (samp : ProbComp α) (hc : SimProb P c samp) :
    SimProb P (mapFinPrim n (fun _ => c)) (sampleFinVec n samp) := by
  induction n with
  | zero => exact SimProb.pure P Fin.elim0
  | succ n ih =>
    dsimp only [mapFinPrim, sampleFinVec]
    exact hc.bind fun x => ih.bind fun g =>
      SimProb.pure (α := Fin (n + 1) → α) P (Fin.cases x g)

/-- Samples a single Kyber-1024 keypair using `primChalQ (.kemKeyGen seed)`. -/
@[expose] def sampleKemKeyGenPrim : OracleComp (PrimBaseSpec + C) (Bytes × Bytes) :=
  embedUnifTo (C := C) sampleRandom64 >>= fun seed => primChalQ (C := C) (.kemKeyGen seed)

theorem sampleKemKeyGenPrim_bounded :
    IsPrimRightBounded (sampleKemKeyGenPrim (C := C)) 1 0 :=
  ((IsPrimRightBounded.embedUnif sampleRandom64).bind fun seed =>
    IsPrimRightBounded.primQ (.kemKeyGen seed)).mono (by omega) le_rfl

theorem sampleKemKeyGenPrim_simProb (P : Primitives) :
    SimProb (C := C) P sampleKemKeyGenPrim (sampleKemKeyGen P) :=
  (SimProb.embedUnif P sampleRandom64).bind fun seed => (SimPure.primQ P (.kemKeyGen seed)).toSimProb

/-- Monadic `List.any` over `OracleComp (PrimBaseSpec + C)`. -/
@[expose] def listAnyPrim {α : Type} (p : α → OracleComp (PrimBaseSpec + C) Bool) :
    List α → OracleComp (PrimBaseSpec + C) Bool
  | [] => pure false
  | x :: xs => p x >>= fun b => if b then pure true else listAnyPrim p xs

private theorem listAnyPrim_bounded {α : Type} (p : α → OracleComp (PrimBaseSpec + C) Bool)
    (k : ℕ) (hp : ∀ x, IsPrimRightBounded (p x) k 0) (l : List α) :
    IsPrimRightBounded (listAnyPrim p l) (l.length * k) 0 := by
  induction l with
  | nil => exact .pure0 false
  | cons x xs ih =>
    exact ((hp x).bind fun b => IsPrimRightBounded.ite b (fun _ => .pure0 true) fun _ => ih).mono
      (Nat.le_of_eq (by simp only [List.length_cons]; nat_ring)) le_rfl

private theorem listAnyPrim_simPure {α : Type} (P : Primitives)
    (p : α → OracleComp (PrimBaseSpec + C) Bool) (q : α → Bool)
    (hp : ∀ x, SimPure P (p x) (q x)) (l : List α) :
    SimPure P (listAnyPrim p l) (l.any q) := by
  induction l with
  | nil => exact SimPure.pure P false
  | cons x xs ih =>
    exact (hp x).bind (by cases h : q x <;> [simpa [listAnyPrim, h] using ih; simpa [listAnyPrim, h] using SimPure.pure P true])

/-- Monadic `List.find?` over `OracleComp (PrimBaseSpec + C)`. -/
@[expose] def listFindPrim {α : Type} (p : α → OracleComp (PrimBaseSpec + C) Bool) :
    List α → OracleComp (PrimBaseSpec + C) (Option α)
  | [] => pure none
  | x :: xs => p x >>= fun b => if b then pure (some x) else listFindPrim p xs

private theorem listFindPrim_bounded {α : Type} (p : α → OracleComp (PrimBaseSpec + C) Bool)
    (k : ℕ) (hp : ∀ x, IsPrimRightBounded (p x) k 0) (l : List α) :
    IsPrimRightBounded (listFindPrim p l) (l.length * k) 0 := by
  induction l with
  | nil => exact .pure0 none
  | cons x xs ih =>
    exact ((hp x).bind fun b => IsPrimRightBounded.ite b (fun _ => .pure0 (some x)) fun _ => ih).mono
      (Nat.le_of_eq (by simp only [List.length_cons]; nat_ring)) le_rfl

private theorem listFindPrim_simPure {α : Type} (P : Primitives)
    (p : α → OracleComp (PrimBaseSpec + C) Bool) (q : α → Bool)
    (hp : ∀ x, SimPure P (p x) (q x)) (l : List α) :
    SimPure P (listFindPrim p l) (l.find? q) := by
  induction l with
  | nil => exact SimPure.pure P none
  | cons x xs ih =>
    exact (hp x).bind (by cases h : q x <;> [simpa [listFindPrim, h] using ih; simpa [listFindPrim, h] using SimPure.pure P (some x)])

/-- Monadic `List.map` over `OracleComp (PrimBaseSpec + C)`. -/
@[expose] def listMapPrim {α β : Type} (f : α → OracleComp (PrimBaseSpec + C) β) :
    List α → OracleComp (PrimBaseSpec + C) (List β)
  | [] => pure []
  | x :: xs => f x >>= fun y => listMapPrim f xs >>= fun ys => pure (y :: ys)

private theorem listMapPrim_bounded {α β : Type} (f : α → OracleComp (PrimBaseSpec + C) β)
    (k : ℕ) (hf : ∀ x, IsPrimRightBounded (f x) k 0) (l : List α) :
    IsPrimRightBounded (listMapPrim f l) (l.length * k) 0 := by
  induction l with
  | nil => exact .pure0 []
  | cons x xs ih =>
    exact ((hf x).bind fun y => ih.bind fun ys => IsPrimRightBounded.pure (y :: ys)).mono
      (Nat.le_of_eq (by simp only [List.length_cons]; nat_ring)) le_rfl

private theorem listMapPrim_simPure {α β : Type} (P : Primitives)
    (f : α → OracleComp (PrimBaseSpec + C) β) (g : α → β)
    (hf : ∀ x, SimPure P (f x) (g x)) (l : List α) :
    SimPure P (listMapPrim f l) (l.map g) := by
  induction l with
  | nil => exact SimPure.pure P []
  | cons x xs ih => exact (hf x).bind (ih.bind (SimPure.pure P (g x :: xs.map g)))

/-! ## 3. Primitive-oracle lifts of PQXDH game helpers -/

@[expose] def pow8ScanAnyPrim {α : Type} (key : α → Bytes) (cmp : Bytes → Bytes → Bool)
    (l : List α) (pk : Bytes) : OracleComp (PrimBaseSpec + C) Bool :=
  primChalQ (C := C) (.pow8 pk) >>= fun pPk =>
    listAnyPrim (fun x => primChalQ (C := C) (.pow8 (key x)) >>= fun pX => pure (cmp pPk pX)) l

private theorem pow8ScanAny_bounded {α : Type} (key : α → Bytes) (cmp : Bytes → Bytes → Bool)
    (l : List α) (pk : Bytes) :
    IsPrimRightBounded (pow8ScanAnyPrim (C := C) key cmp l pk) (l.length + 1) 0 :=
  ((IsPrimRightBounded.primQ (.pow8 pk)).bind fun pPk =>
    listAnyPrim_bounded _ 1 (fun x =>
      ((IsPrimRightBounded.primQ (.pow8 (key x))).bind fun pX =>
        IsPrimRightBounded.pure (cmp pPk pX)).mono (by omega) le_rfl) l).mono (by omega) le_rfl

private theorem pow8ScanAny_simPure {α : Type} (P : Primitives) (key : α → Bytes)
    (cmp : Bytes → Bytes → Bool) (l : List α) (pk : Bytes) :
    SimPure (C := C) P (pow8ScanAnyPrim key cmp l pk)
      (l.any fun x => cmp (P.pow8 pk) (P.pow8 (key x))) :=
  (SimPure.primQ P (.pow8 pk)).bind <| listAnyPrim_simPure P _ _ (fun x =>
    (SimPure.primQ P (.pow8 (key x))).bind (SimPure.pure P _)) l

@[expose] def findHonestPrincipalPrim (principals : PrinsList) (ikB : Bytes) :
    OracleComp (PrimBaseSpec + C) (Option (Nat × PrincipalEntry)) :=
  primChalQ (C := C) (.pow8 ikB) >>= fun pIk =>
    listFindPrim (fun (_, entry) =>
      primChalQ (C := C) (.pow8 entry.ikAPk) >>= fun pE => pure (pIk == pE)) principals

theorem findHonestPrincipalPrim_bounded (principals : PrinsList) (ikB : Bytes) :
    IsPrimRightBounded (findHonestPrincipalPrim (C := C) principals ikB)
      (principals.length + 1) 0 :=
  ((IsPrimRightBounded.primQ (.pow8 ikB)).bind fun pIk =>
    listFindPrim_bounded _ 1 (fun (_, e) =>
      ((IsPrimRightBounded.primQ (.pow8 e.ikAPk)).bind fun pE =>
        IsPrimRightBounded.pure (pIk == pE)).mono (by omega) le_rfl) principals).mono
    (by omega) le_rfl

theorem findHonestPrincipalPrim_simPure (P : Primitives) (principals : PrinsList) (ikB : Bytes) :
    SimPure (C := C) P (findHonestPrincipalPrim principals ikB)
      (findHonestPrincipal P principals ikB) :=
  (SimPure.primQ P (.pow8 ikB)).bind <| listFindPrim_simPure P _ _ (fun (_, e) =>
    (SimPure.primQ P (.pow8 e.ikAPk)).bind (SimPure.pure P _)) principals

@[expose] def resolveSigPkPrim (principals : PrinsList) (ikB : Bytes) :
    OracleComp (PrimBaseSpec + C) Bytes :=
  findHonestPrincipalPrim principals ikB >>= fun
    | some (_, entry) => pure entry.ikSignPk
    | none            => pure ikB

theorem resolveSigPkPrim_bounded (principals : PrinsList) (ikB : Bytes) :
    IsPrimRightBounded (resolveSigPkPrim (C := C) principals ikB) (principals.length + 1) 0 :=
  ((findHonestPrincipalPrim_bounded principals ikB).bind (p₂ := 0) (r₂ := 0) fun o => by
    cases o <;> exact IsPrimRightBounded.pure _).mono (by omega) le_rfl

theorem resolveSigPkPrim_simPure (P : Primitives) (principals : PrinsList) (ikB : Bytes) :
    SimPure (C := C) P (resolveSigPkPrim principals ikB) (resolveSigPk P principals ikB) :=
  (findHonestPrincipalPrim_simPure P principals ikB).bind (by
    unfold resolveSigPk; cases findHonestPrincipal P principals ikB <;> exact SimPure.pure P _)

@[expose] def isHonestUncorruptedPeerPrim (principals : PrinsList) (ikB : Bytes) :
    OracleComp (PrimBaseSpec + C) (Option Nat) :=
  findHonestPrincipalPrim principals ikB >>= fun
    | some (k, entry) => pure (if !entry.corrupted then some k else none)
    | none            => pure none

private theorem isHonestUncorruptedPeerPrim_bounded (principals : PrinsList) (ikB : Bytes) :
    IsPrimRightBounded (isHonestUncorruptedPeerPrim (C := C) principals ikB)
      (principals.length + 1) 0 :=
  ((findHonestPrincipalPrim_bounded principals ikB).bind (p₂ := 0) (r₂ := 0) fun o => by
    cases o <;> exact IsPrimRightBounded.pure _).mono (by omega) le_rfl

private theorem isHonestUncorruptedPeerPrim_simPure
    (P : Primitives) (principals : PrinsList) (ikB : Bytes) :
    SimPure (C := C) P (isHonestUncorruptedPeerPrim principals ikB)
      (isHonestUncorruptedPeer P principals ikB) :=
  (findHonestPrincipalPrim_simPure P principals ikB).bind (by
    unfold isHonestUncorruptedPeer; cases findHonestPrincipal P principals ikB <;> exact SimPure.pure P _)

@[expose] def isAdvRegisteredPrim (advKeys : AdvsList) (pk : Bytes) :
    OracleComp (PrimBaseSpec + C) Bool :=
  pow8ScanAnyPrim Prod.snd (· == ·) advKeys pk

@[expose] def isGameSpkPrim (spkBundles : SpksList) (pk : Bytes) :
    OracleComp (PrimBaseSpec + C) Bool :=
  pow8ScanAnyPrim (fun e => e.2.spkPk) (fun a b => b == a) spkBundles pk

@[expose] def isGameOpkPrim (opkEntries : OpksList) (pk : Bytes) :
    OracleComp (PrimBaseSpec + C) Bool :=
  pow8ScanAnyPrim (fun e => e.2.opkPk) (fun a b => b == a) opkEntries pk

@[expose] def koskSenderOkPrim (principals : PrinsList) (advKeys : AdvsList) (ikAPk : Bytes) :
    OracleComp (PrimBaseSpec + C) Bool :=
  findHonestPrincipalPrim principals ikAPk >>= fun hp =>
  isAdvRegisteredPrim advKeys ikAPk >>= fun adv =>
  pure (hp.isSome || adv)

theorem koskSenderOkPrim_bounded (principals : PrinsList) (advKeys : AdvsList) (ikAPk : Bytes) :
    IsPrimRightBounded (koskSenderOkPrim (C := C) principals advKeys ikAPk)
      (principals.length + advKeys.length + 2) 0 :=
  ((findHonestPrincipalPrim_bounded principals ikAPk).bind fun _ =>
    (pow8ScanAny_bounded Prod.snd (· == ·) advKeys ikAPk).bind fun _ =>
      IsPrimRightBounded.pure _).mono (by omega) le_rfl

theorem koskSenderOkPrim_simPure (P : Primitives) (principals : PrinsList)
    (advKeys : AdvsList) (ikAPk : Bytes) :
    SimPure (C := C) P (koskSenderOkPrim principals advKeys ikAPk)
      (koskSenderOk P principals advKeys ikAPk) :=
  (findHonestPrincipalPrim_simPure P principals ikAPk).bind
    ((pow8ScanAny_simPure P Prod.snd (· == ·) advKeys ikAPk).bind (SimPure.pure P _))

@[expose] def koskBundleOkPrim (principals : PrinsList) (spkBundles : SpksList)
    (opkEntries : OpksList) (advKeys : AdvsList) (bundle : PreKeyBundleInput) :
    OracleComp (PrimBaseSpec + C) Bool :=
  koskSenderOkPrim principals advKeys bundle.ikB >>= fun okIk =>
  isGameSpkPrim spkBundles bundle.spkB >>= fun spkG =>
  isAdvRegisteredPrim advKeys bundle.spkB >>= fun spkA =>
  (match bundle.opkB? with
   | none => pure true
   | some (_, opkPk) =>
     isGameOpkPrim opkEntries opkPk >>= fun opkG =>
     isAdvRegisteredPrim advKeys opkPk >>= fun opkA =>
     pure (opkG || opkA)) >>= fun okOpk =>
  pure (okIk && (spkG || spkA) && okOpk)

theorem koskBundleOkPrim_bounded (principals : PrinsList) (spkBundles : SpksList)
    (opkEntries : OpksList) (advKeys : AdvsList) (bundle : PreKeyBundleInput) :
    IsPrimRightBounded (koskBundleOkPrim (C := C) principals spkBundles opkEntries advKeys bundle)
      (principals.length + spkBundles.length + opkEntries.length + 3 * advKeys.length + 6) 0 := by
  unfold koskBundleOkPrim
  refine ((koskSenderOkPrim_bounded principals advKeys bundle.ikB).bind fun _ =>
    (pow8ScanAny_bounded (fun e : (Nat × Nat) × SpkBundleEntry => e.2.spkPk) (fun a b => b == a)
      spkBundles bundle.spkB).bind fun _ =>
    (pow8ScanAny_bounded Prod.snd (· == ·) advKeys bundle.spkB).bind fun _ =>
    IsPrimRightBounded.bind (p₁ := opkEntries.length + advKeys.length + 2) (r₁ := 0) ?_ fun _ =>
      IsPrimRightBounded.pure _).mono (by omega) le_rfl
  cases bundle.opkB? with
  | none => exact .pure0 true
  | some p =>
    exact ((pow8ScanAny_bounded (fun e : (Nat × Nat × Nat) × OpkEntry => e.2.opkPk) (fun a b => b == a)
      opkEntries p.2).bind fun _ =>
      (pow8ScanAny_bounded Prod.snd (· == ·) advKeys p.2).bind fun _ =>
        IsPrimRightBounded.pure _).mono (by omega) le_rfl

theorem koskBundleOkPrim_simPure (P : Primitives) (principals : PrinsList) (spkBundles : SpksList)
    (opkEntries : OpksList) (advKeys : AdvsList) (bundle : PreKeyBundleInput) :
    SimPure (C := C) P (koskBundleOkPrim principals spkBundles opkEntries advKeys bundle)
      (koskBundleOk P principals spkBundles opkEntries advKeys bundle) := by
  unfold koskBundleOkPrim koskBundleOk
  refine (koskSenderOkPrim_simPure P principals advKeys bundle.ikB).bind <|
    (pow8ScanAny_simPure P (fun e : (Nat × Nat) × SpkBundleEntry => e.2.spkPk) (fun a b => b == a)
      spkBundles bundle.spkB).bind <|
    (pow8ScanAny_simPure P Prod.snd (· == ·) advKeys bundle.spkB).bind <| SimPure.bind ?_ (SimPure.pure P _)
  cases bundle.opkB? with
  | none => exact SimPure.pure P true
  | some p =>
    exact (pow8ScanAny_simPure P (fun e : (Nat × Nat × Nat) × OpkEntry => e.2.opkPk) (fun a b => b == a)
      opkEntries p.2).bind
      ((pow8ScanAny_simPure P Prod.snd (· == ·) advKeys p.2).bind (SimPure.pure P _))

@[expose] def checkBundleProvenancePrim (principals : PrinsList) (spkBundles : SpksList)
    (opkEntries : OpksList) (bundle : PreKeyBundleInput) :
    OracleComp (PrimBaseSpec + C) (Bool × Bool × Bool) :=
  findHonestPrincipalPrim principals bundle.ikB >>= fun
    | none => pure (false, false, false)
    | some (k, _) =>
      primChalQ (C := C) (.pow8 bundle.spkB) >>= fun pSpk =>
      listAnyPrim (fun ((u, _), b) =>
        if u == k then primChalQ (C := C) (.pow8 b.spkPk) >>= fun pB => pure (pB == pSpk)
        else pure false) spkBundles >>= fun spkHon =>
      let pqspkHon := spkBundles.any (fun ((u, _), b) => u == k && b.pqspkPk == bundle.pqspkB)
      (match bundle.opkB? with
       | none => pure false
       | some (_, opkPk) =>
         primChalQ (C := C) (.pow8 opkPk) >>= fun pOpk =>
         listAnyPrim (fun ((u, _, _), e) =>
           if u == k then primChalQ (C := C) (.pow8 e.opkPk) >>= fun pE => pure (pE == pOpk)
           else pure false) opkEntries) >>= fun opkHon =>
      pure (spkHon, opkHon, pqspkHon)

private theorem condPow8Eq_bounded (cond : Bool) (pk pRef : Bytes) :
    IsPrimRightBounded (C := C)
      (if cond then primChalQ (.pow8 pk) >>= fun p => pure (p == pRef) else pure false) 1 0 :=
  IsPrimRightBounded.ite cond
    (fun _ => ((IsPrimRightBounded.primQ (.pow8 pk)).bind fun _ =>
      IsPrimRightBounded.pure _).mono (by omega) le_rfl)
    (fun _ => .pure0 false)

private theorem condPow8Eq_simPure (P : Primitives) (cond : Bool) (pk refPk : Bytes) :
    SimPure (C := C) P
      (if cond then primChalQ (.pow8 pk) >>= fun p => pure (p == P.pow8 refPk) else pure false)
      (cond && P.pow8 pk == P.pow8 refPk) := by
  cases cond <;> [exact SimPure.pure P false; exact (SimPure.primQ P (.pow8 pk)).bind (SimPure.pure P _)]

private theorem checkBundleProvenancePrim_bounded (principals : PrinsList) (spkBundles : SpksList)
    (opkEntries : OpksList) (bundle : PreKeyBundleInput) :
    IsPrimRightBounded (checkBundleProvenancePrim (C := C) principals spkBundles opkEntries bundle)
      (principals.length + spkBundles.length + opkEntries.length + 3) 0 := by
  unfold checkBundleProvenancePrim
  refine ((findHonestPrincipalPrim_bounded principals bundle.ikB).bind
    (p₂ := spkBundles.length + opkEntries.length + 2) (r₂ := 0) fun o => ?_).mono (by omega) le_rfl
  cases o with
  | none => exact .pure0 _
  | some p =>
    refine ((IsPrimRightBounded.primQ (.pow8 bundle.spkB)).bind fun pSpk =>
      ((listAnyPrim_bounded _ 1 (fun ((u, _), b) => condPow8Eq_bounded (u == p.1) b.spkPk pSpk) spkBundles).mono
        (p₂ := spkBundles.length) (by bound_solve) le_rfl).bind fun _ =>
      IsPrimRightBounded.bind (p₁ := opkEntries.length + 1) (r₁ := 0) ?_ fun _ =>
        IsPrimRightBounded.pure _).mono (by omega) le_rfl
    cases bundle.opkB? with
    | none => exact .pure0 false
    | some op => exact ((IsPrimRightBounded.primQ (.pow8 op.2)).bind (p₂ := opkEntries.length) (r₂ := 0)
        fun pOpk => (listAnyPrim_bounded _ 1
          (fun ((u, _, _), e) => condPow8Eq_bounded (u == p.1) e.opkPk pOpk) opkEntries).mono
          (p₂ := opkEntries.length) (by bound_solve) le_rfl).mono (by omega) le_rfl

private theorem checkBundleProvenancePrim_simPure (P : Primitives)
    (principals : PrinsList) (spkBundles : SpksList) (opkEntries : OpksList) (bundle : PreKeyBundleInput) :
    SimPure (C := C) P (checkBundleProvenancePrim principals spkBundles opkEntries bundle)
      (checkBundleProvenance P principals spkBundles opkEntries bundle) := by
  unfold checkBundleProvenancePrim checkBundleProvenance
  refine (findHonestPrincipalPrim_simPure P principals bundle.ikB).bind ?_
  cases findHonestPrincipal P principals bundle.ikB with
  | none => exact SimPure.pure P (false, false, false)
  | some p =>
    refine (SimPure.primQ P (.pow8 bundle.spkB)).bind <|
      (listAnyPrim_simPure P _ _
        (fun ((u, _), b) => condPow8Eq_simPure P (u == p.1) b.spkPk bundle.spkB) spkBundles).bind <|
      SimPure.bind ?_ (SimPure.pure P _)
    cases bundle.opkB? with
    | none => exact SimPure.pure P false
    | some op => exact (SimPure.primQ P (.pow8 op.2)).bind <|
        listAnyPrim_simPure P _ _ (fun ((u, _, _), e) => condPow8Eq_simPure P (u == p.1) e.opkPk op.2) opkEntries

/-- Primitive-oracle `Option.map P.pow8`. -/
@[expose] def optPow8Prim : Option Bytes → OracleComp (PrimBaseSpec + C) (Option Bytes)
  | none    => pure none
  | some pk => primChalQ (C := C) (.pow8 pk) >>= fun p => pure (some p)

private theorem optPow8Prim_bounded (o : Option Bytes) :
    IsPrimRightBounded (optPow8Prim (C := C) o) 1 0 := by
  cases o with
  | none => exact .pure0 none
  | some pk => exact ((IsPrimRightBounded.primQ (.pow8 pk)).bind fun _ =>
      IsPrimRightBounded.pure _).mono (by omega) le_rfl

private theorem optPow8Prim_simPure (P : Primitives) (o : Option Bytes) :
    SimPure (C := C) P (optPow8Prim o) (o.map P.pow8) := by
  cases o with
  | none => exact SimPure.pure P none
  | some pk => exact (SimPure.primQ P (.pow8 pk)).bind (SimPure.pure P _)

@[expose] def keyIndPartnerPrim {S : Setup} (s : KeyIndInitiatorEntry S) (r : KeyIndRespEntry S) :
    OracleComp (PrimBaseSpec + C) Bool :=
  primChalQ (C := C) (.pow8 s.hdr.ikAPk) >>= fun a1 =>
  primChalQ (C := C) (.pow8 r.hdr.ikAPk) >>= fun b1 =>
  primChalQ (C := C) (.pow8 s.peerIkPk) >>= fun a2 =>
  primChalQ (C := C) (.pow8 r.respIkPk) >>= fun b2 =>
  primChalQ (C := C) (.pow8 s.peerSpkPk) >>= fun a3 =>
  primChalQ (C := C) (.pow8 r.spkPk) >>= fun b3 =>
  optPow8Prim s.peerOpkPk? >>= fun a4 =>
  optPow8Prim r.opkPk? >>= fun b4 =>
  pure (a1 == b1 && a2 == b2 && a3 == b3 && a4 == b4 &&
    s.hdr.ekAPk == r.hdr.ekAPk && s.peerPqspkPk == r.pqspkPk && s.hdr.kemCt == r.hdr.kemCt)

private theorem keyIndPartnerPrim_bounded {S : Setup}
    (s : KeyIndInitiatorEntry S) (r : KeyIndRespEntry S) :
    IsPrimRightBounded (keyIndPartnerPrim (C := C) s r) 8 0 :=
  ((IsPrimRightBounded.primQ _).bind fun _ => (IsPrimRightBounded.primQ _).bind fun _ =>
   (IsPrimRightBounded.primQ _).bind fun _ => (IsPrimRightBounded.primQ _).bind fun _ =>
   (IsPrimRightBounded.primQ _).bind fun _ => (IsPrimRightBounded.primQ _).bind fun _ =>
   (optPow8Prim_bounded _).bind fun _ => (optPow8Prim_bounded _).bind fun _ =>
   IsPrimRightBounded.pure _).mono (by omega) le_rfl

private theorem keyIndPartnerPrim_simPure {S : Setup} (P : Primitives)
    (s : KeyIndInitiatorEntry S) (r : KeyIndRespEntry S) :
    SimPure (C := C) P (keyIndPartnerPrim s r) (keyIndPartner P s r) :=
  (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind <|
    (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind <|
    (optPow8Prim_simPure P _).bind <| (optPow8Prim_simPure P _).bind <| SimPure.pure P _

@[expose] def keyIndPartnerRandKeyPrim {S : Setup}
    (respSessions : List (KeyIndRespEntry S)) (s : KeyIndInitiatorEntry S) :
    OracleComp (PrimBaseSpec + C) (Option DRKey) :=
  listFindPrim (fun r => keyIndPartnerPrim s r) respSessions >>= fun o =>
    pure (o.map fun r => r.drKeyRand)

private theorem keyIndPartnerRandKeyPrim_bounded {S : Setup}
    (respSessions : List (KeyIndRespEntry S)) (s : KeyIndInitiatorEntry S) :
    IsPrimRightBounded (keyIndPartnerRandKeyPrim (C := C) respSessions s)
      (8 * respSessions.length) 0 :=
  ((listFindPrim_bounded _ 8 (fun r => keyIndPartnerPrim_bounded s r) respSessions).bind
    fun _ => IsPrimRightBounded.pure _).mono (by omega) le_rfl

private theorem keyIndPartnerRandKeyPrim_simPure {S : Setup} (P : Primitives)
    (respSessions : List (KeyIndRespEntry S)) (s : KeyIndInitiatorEntry S) :
    SimPure (C := C) P (keyIndPartnerRandKeyPrim respSessions s)
      (keyIndPartnerRandKey? P respSessions s) :=
  (listFindPrim_simPure P _ _ (fun r => keyIndPartnerPrim_simPure P s r) respSessions).bind
    (SimPure.pure P _)

@[expose] def recordKeyIndRespPrim {S : Setup} (r : KeyIndRespEntry S) (st : KeyIndState S) :
    OracleComp (PrimBaseSpec + C) (KeyIndState S) :=
  listFindPrim (fun s => keyIndPartnerPrim s r) (st.sessions.take S.N_send_tot) >>= fun o =>
    (match o with
     | some s => pure s.drKeyRand
     | none   => embedUnifTo (C := C) sampleDRKey96) >>= fun drKeyRand =>
    pure { st with respSessions := { r with drKeyRand := drKeyRand } :: st.respSessions }

theorem recordKeyIndRespPrim_bounded {S : Setup} (r : KeyIndRespEntry S) (st : KeyIndState S) :
    IsPrimRightBounded (recordKeyIndRespPrim (C := C) r st) (8 * S.N_send_tot) 0 := by
  unfold recordKeyIndRespPrim
  have hlen : (st.sessions.take S.N_send_tot).length ≤ S.N_send_tot := by list_solve
  refine ((listFindPrim_bounded _ 8 (fun s => keyIndPartnerPrim_bounded s r)
      (st.sessions.take S.N_send_tot)).bind (p₂ := 0) (r₂ := 0) fun o =>
    (IsPrimRightBounded.bind (p₁ := 0) (r₁ := 0) (by
      cases o <;> [exact IsPrimRightBounded.embedUnif _; exact IsPrimRightBounded.pure _])
      fun _ => IsPrimRightBounded.pure _).mono (by omega) le_rfl).mono (by bound_solve) le_rfl

theorem recordKeyIndRespPrim_simProb {S : Setup} (P : Primitives) (r : KeyIndRespEntry S)
    (st : KeyIndState S) (hLen : st.sessions.length ≤ S.N_send_tot) :
    SimProb (C := C) P (recordKeyIndRespPrim r st)
      (Prod.snd <$> (recordKeyIndResp S P r).run st) := by
  unfold recordKeyIndRespPrim recordKeyIndResp
  rw [List.take_of_length_le hLen]
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  refine SimProb.bind_pure
    (listFindPrim_simPure P _ _ (fun s => keyIndPartnerPrim_simPure P s r) st.sessions) ?_
  cases st.sessions.find? (fun s => keyIndPartner P s r) with
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, map_bind, map_pure]
    exact (SimProb.embedUnif P sampleDRKey96).bind fun _ => SimProb.pure P _
  | some _ =>
    simp only [StateT.run_set, map_pure, pure_bind]
    exact SimProb.pure P _

@[expose] def acceptKeysPreChecksPrim (inp : AcceptKeysInput) :
    OracleComp (PrimBaseSpec + C) Bool :=
  primChalQ (C := C) (.isCanonical inp.hdr.ekAPk) >>= fun hCan =>
  primChalQ (C := C) (.x25519 inp.spkBSk inp.hdr.ikAPk) >>= fun dh1 =>
  primChalQ (C := C) (.x25519 inp.ikBSk inp.hdr.ekAPk) >>= fun dh2 =>
  primChalQ (C := C) (.x25519 inp.spkBSk inp.hdr.ekAPk) >>= fun dh3 =>
  (match inp.hdr.opkId?, inp.opkBSk? with
   | none, none => pure true
   | some _, some opkSk =>
     primChalQ (C := C) (.x25519 opkSk inp.hdr.ekAPk) >>= fun dh4 =>
       pure (dh4 != List.replicate 32 0)
   | _, _ => pure false) >>= fun hDh4 =>
  pure (inp.trustedPeer && inp.replayOk &&
    (inp.hdr.ikAPk.length == 32) && (inp.hdr.ekAPk.length == 32) &&
    hCan &&
    (dh1 != List.replicate 32 0) && (dh2 != List.replicate 32 0) && (dh3 != List.replicate 32 0) &&
    hDh4 && (inp.hdr.kemCt.length == kyberCtLen))

theorem acceptKeysPreChecksPrim_bounded (inp : AcceptKeysInput) :
    IsPrimRightBounded (acceptKeysPreChecksPrim (C := C) inp) 5 0 := by
  unfold acceptKeysPreChecksPrim
  refine ((IsPrimRightBounded.primQ _).bind fun _ => (IsPrimRightBounded.primQ _).bind fun _ =>
    (IsPrimRightBounded.primQ _).bind fun _ => (IsPrimRightBounded.primQ _).bind fun _ =>
    IsPrimRightBounded.bind (p₁ := 1) (r₁ := 0) ?_ fun _ => IsPrimRightBounded.pure _).mono
      (by omega) le_rfl
  cases inp.hdr.opkId? <;> cases inp.opkBSk? <;> first
    | exact .pure0 _
    | exact ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) le_rfl

theorem dh4OptPrim_bounded {α : Type} (o : Option α) (sk : α → Bytes) (pk : Bytes) :
    IsPrimRightBounded (C := C)
      (match o with | none => pure none | some a => primChalQ (.x25519 (sk a) pk) >>= fun dh4 => pure (some dh4))
      1 0 := by
  cases o with
  | none => exact .pure0 _
  | some _ => exact ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) le_rfl

theorem dh4OptPrim_simPure {α : Type} (P : Primitives) (o : Option α) (sk : α → Bytes) (pk : Bytes) :
    SimPure (C := C) P
      (match o with | none => pure none | some a => primChalQ (.x25519 (sk a) pk) >>= fun dh4 => pure (some dh4))
      (o.map fun a => P.x25519 (sk a) pk) := by
  cases o with
  | none => exact SimPure.pure P none
  | some _ => exact (SimPure.primQ P _).bind (SimPure.pure P _)

theorem acceptKeysPreChecksPrim_simPure (P : Primitives) (inp : AcceptKeysInput) :
    SimPure (C := C) P (acceptKeysPreChecksPrim inp) (acceptKeysPreChecks P inp) := by
  unfold acceptKeysPreChecksPrim acceptKeysPreChecks
  refine (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind <|
    (SimPure.primQ P _).bind <| SimPure.bind ?_ (SimPure.pure P _)
  cases inp.hdr.opkId? <;> cases inp.opkBSk?
  · exact SimPure.pure P _
  · exact SimPure.pure P _
  · exact SimPure.pure P _
  · exact (SimPure.primQ P _).bind (SimPure.pure P _)

end WithChal

/-! ## 4. Linear-query `allTestedCleanHndlPrim` via precomputed `pow8` projections -/

/-- Precomputed `pow8`-projected tuple for an initiator session. -/
structure InitPow8View where
  ikAPk8      : Bytes
  peerIkPk8   : Bytes
  peerSpkPk8  : Bytes
  peerOpkPk8? : Option Bytes
  ekAPk       : Bytes
  peerPqspkPk : Bytes
  kemCt       : Bytes
  tested      : Bool
  revealed    : Bool
  fresh       : Bool
  pqspkHonest : Bool
  deriving DecidableEq, Repr

/-- Precomputed `pow8`-projected tuple for a responder session. -/
structure RespPow8View where
  ikAPk8       : Bytes
  respIkPk8    : Bytes
  spkPk8       : Bytes
  opkPk8?      : Option Bytes
  ekAPk        : Bytes
  pqspkPk      : Bytes
  kemCt        : Bytes
  tested       : Bool
  revealed     : Bool
  senderHonest : Bool
  deriving DecidableEq, Repr

@[expose] def partnerView (s : InitPow8View) (r : RespPow8View) : Bool :=
  s.ikAPk8 == r.ikAPk8 && s.peerIkPk8 == r.respIkPk8 && s.peerSpkPk8 == r.spkPk8 &&
  s.peerOpkPk8? == r.opkPk8? && s.ekAPk == r.ekAPk && s.peerPqspkPk == r.pqspkPk &&
  s.kemCt == r.kemCt

@[expose] def initViewOf {S : Setup} (P : Primitives) (s : KeyIndInitiatorEntry S) : InitPow8View :=
  { ikAPk8 := P.pow8 s.hdr.ikAPk, peerIkPk8 := P.pow8 s.peerIkPk,
    peerSpkPk8 := P.pow8 s.peerSpkPk, peerOpkPk8? := s.peerOpkPk?.map P.pow8,
    ekAPk := s.hdr.ekAPk, peerPqspkPk := s.peerPqspkPk, kemCt := s.hdr.kemCt,
    tested := s.tested, revealed := s.revealed, fresh := s.fresh, pqspkHonest := s.pqspkHonest }

@[expose] def respViewOf {S : Setup} (P : Primitives) (r : KeyIndRespEntry S) : RespPow8View :=
  { ikAPk8 := P.pow8 r.hdr.ikAPk, respIkPk8 := P.pow8 r.respIkPk,
    spkPk8 := P.pow8 r.spkPk, opkPk8? := r.opkPk?.map P.pow8,
    ekAPk := r.hdr.ekAPk, pqspkPk := r.pqspkPk, kemCt := r.hdr.kemCt,
    tested := r.tested, revealed := r.revealed, senderHonest := r.senderHonest }

@[expose] def allTestedCleanHndlPure (sViews : List InitPow8View) (rViews : List RespPow8View) :
    Bool :=
  sViews.all (fun s =>
    !s.tested ||
      (s.fresh && s.pqspkHonest && !s.revealed &&
        rViews.all (fun r => !(partnerView s r) || (r.senderHonest && !r.revealed)))) &&
  rViews.all (fun r =>
    !r.tested ||
      (!r.revealed && r.senderHonest &&
        (if sViews.any (fun s => partnerView s r) then
           sViews.all (fun s =>
             !(partnerView s r) || (!s.revealed && (s.fresh && s.pqspkHonest)))
         else false)))

private theorem allTestedCleanHndlPure_eq {S : Setup} (P : Primitives) (st : KeyIndState S) :
    allTestedCleanHndlPure (st.sessions.map (initViewOf P)) (st.respSessions.map (respViewOf P)) =
      allTestedCleanHndl P st := by
  unfold allTestedCleanHndlPure allTestedCleanHndl isKeyIndInitStillFresh isKeyIndRespStillFresh
    keyIndInitCorruptionClause
  simp only [List.all_map, List.any_map, Function.comp_def, Bool.false_eq_true, ↓reduceIte,
    Bool.false_and]
  rfl

section Views
variable {ι : Type} {C : OracleSpec.{0, 0} ι}

@[expose] def initViewPrim {S : Setup} (s : KeyIndInitiatorEntry S) :
    OracleComp (PrimBaseSpec + C) InitPow8View :=
  primChalQ (C := C) (.pow8 s.hdr.ikAPk) >>= fun p1 =>
  primChalQ (C := C) (.pow8 s.peerIkPk) >>= fun p2 =>
  primChalQ (C := C) (.pow8 s.peerSpkPk) >>= fun p3 =>
  optPow8Prim s.peerOpkPk? >>= fun p4 =>
  pure (InitPow8View.mk p1 p2 p3 p4 s.hdr.ekAPk s.peerPqspkPk s.hdr.kemCt
    s.tested s.revealed s.fresh s.pqspkHonest)

@[expose] def respViewPrim {S : Setup} (r : KeyIndRespEntry S) :
    OracleComp (PrimBaseSpec + C) RespPow8View :=
  primChalQ (C := C) (.pow8 r.hdr.ikAPk) >>= fun p1 =>
  primChalQ (C := C) (.pow8 r.respIkPk) >>= fun p2 =>
  primChalQ (C := C) (.pow8 r.spkPk) >>= fun p3 =>
  optPow8Prim r.opkPk? >>= fun p4 =>
  pure (RespPow8View.mk p1 p2 p3 p4 r.hdr.ekAPk r.pqspkPk r.hdr.kemCt
    r.tested r.revealed r.senderHonest)

/-- Primitive-oracle evaluator for `allTestedCleanHndl` using at most `4 * S.N_sess_tot` primitive
queries (linear in session count, not quadratic!). -/
@[expose] def allTestedCleanHndlPrim {S : Setup} (st : KeyIndState S) :
    OracleComp (PrimBaseSpec + C) Bool :=
  listMapPrim initViewPrim (st.sessions.take S.N_send_tot) >>= fun sViews =>
  listMapPrim respViewPrim (st.respSessions.take S.N_recv_tot) >>= fun rViews =>
  pure (allTestedCleanHndlPure sViews rViews)

theorem allTestedCleanHndlPrim_bounded {S : Setup} (st : KeyIndState S) :
    IsPrimRightBounded (allTestedCleanHndlPrim (C := C) st) (4 * S.N_sess_tot) 0 := by
  unfold allTestedCleanHndlPrim
  have h4 : ∀ {α : Type} (k1 k2 k3 : Bytes) (o : Option Bytes) (mk : Bytes → Bytes → Bytes → Option Bytes → α),
      IsPrimRightBounded (C := C)
        (primChalQ (.pow8 k1) >>= fun p1 => primChalQ (.pow8 k2) >>= fun p2 =>
         primChalQ (.pow8 k3) >>= fun p3 => optPow8Prim o >>= fun p4 => pure (mk p1 p2 p3 p4)) 4 0 :=
    fun _ _ _ _ _ => ((IsPrimRightBounded.primQ _).bind fun _ =>
      (IsPrimRightBounded.primQ _).bind fun _ => (IsPrimRightBounded.primQ _).bind fun _ =>
      (optPow8Prim_bounded _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) le_rfl
  have hl1 : (st.sessions.take S.N_send_tot).length ≤ S.N_send_tot := by list_solve
  have hl2 : (st.respSessions.take S.N_recv_tot).length ≤ S.N_recv_tot := by list_solve
  refine ((listMapPrim_bounded initViewPrim 4 (fun _ => h4 _ _ _ _ _) _).bind fun _ =>
    (listMapPrim_bounded respViewPrim 4 (fun _ => h4 _ _ _ _ _) _).bind fun _ =>
      IsPrimRightBounded.pure _).mono (by bound_solve [Setup.N_sess_tot]) le_rfl

theorem allTestedCleanHndlPrim_simPure {S : Setup} (P : Primitives) (st : KeyIndState S)
    (hS : st.sessions.length ≤ S.N_send_tot) (hR : st.respSessions.length ≤ S.N_recv_tot) :
    SimPure (C := C) P (allTestedCleanHndlPrim st) (allTestedCleanHndl P st) := by
  unfold allTestedCleanHndlPrim
  rw [List.take_of_length_le hS, List.take_of_length_le hR, ← allTestedCleanHndlPure_eq P st]
  refine (listMapPrim_simPure P (initViewPrim (C := C)) (initViewOf P) (fun _ =>
    (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind <|
      (optPow8Prim_simPure P _).bind <| SimPure.pure P _) st.sessions).bind ?_
  refine (listMapPrim_simPure P (respViewPrim (C := C)) (respViewOf P) (fun _ =>
    (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind <| (SimPure.primQ P _).bind <|
      (optPow8Prim_simPure P _).bind <| SimPure.pure P _) st.respSessions).bind (SimPure.pure P _)

end Views

/-! ## 5. Precomputed collision predicate (zero primitive queries) -/

/-- Pure collision check on precomputed `(kemKeys, ekPks, kemEncs)`. -/
@[expose] def hasBadPrecompTable (S : Setup)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes)) : Bool :=
  ((List.finRange S.N_spk_tot).any fun b₁ =>
    (List.finRange S.N_spk_tot).any fun b₂ =>
      decide (b₁.val < b₂.val) && ((kemKeys b₁).1 == (kemKeys b₂).1)) ||
  ((List.finRange S.N_send_tot).any fun s₁ =>
    (List.finRange S.N_send_tot).any fun s₂ =>
      decide (s₁.val < s₂.val) && (ekPks s₁ == ekPks s₂)) ||
  ((List.finRange S.N_spk_tot).any fun b =>
    (List.finRange S.N_send_tot).any fun s₁ =>
      (List.finRange S.N_send_tot).any fun s₂ =>
        decide (s₁.val < s₂.val) &&
          match (kemEncs (pairFlatIdx S b s₁)).map Prod.snd,
                (kemEncs (pairFlatIdx S b s₂)).map Prod.snd with
          | some ct₁, some ct₂ => ct₁ == ct₂
          | _, _ => false)

theorem hasBadPrecompTable_eq_of_pk_ct {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (kemKeys : Fin S.N_spk_tot → Bytes × Bytes) (ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (hPk : ∀ b, (kemKeys b).1 = (tbl.kemKeys b).1)
    (hEk : ∀ s, ekPks s = P.x25519Base (tbl.ekSks s))
    (hCt : ∀ b s, (kemEncs (pairFlatIdx S b s)).map Prod.snd = kemCtAt P tbl b s) :
    hasBadPrecompTable S kemKeys ekPks kemEncs = badHndlTable P tbl := by
  unfold hasBadPrecompTable badHndlTable hasPkCollision hasEkCollision hasCtCollision
  simp_rw [hPk, hEk, hCt]
  rfl

theorem hasBadPrecompTable_eq_badHndlTable {S : Setup} (P : Primitives) (tbl : HndlTables S)
    (ekPks : Fin S.N_send_tot → Bytes)
    (kemEncs : Fin (S.N_spk_tot * S.N_send_tot) → Option (Bytes × Bytes))
    (hEk : ∀ s, ekPks s = P.x25519Base (tbl.ekSks s))
    (hEnc : ∀ b s, kemEncs (pairFlatIdx S b s) = kemEncAt P tbl b s) :
    hasBadPrecompTable S tbl.kemKeys ekPks kemEncs = badHndlTable P tbl :=
  hasBadPrecompTable_eq_of_pk_ct P tbl tbl.kemKeys ekPks kemEncs (fun _ => rfl) hEk
    (fun b s => by rw [hEnc]; rfl)

/-! ## 6. State-length and SPK-table invariants (`StateLenInv`, `SpkTableInv`) -/

theorem flat_lt {a A b B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h1 : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B ha
  have h2 : a * B + B = (a + 1) * B := by nat_ring
  omega

/-- Flat index of an OPK entry `(u, j, o)` in `Fin S.N_opk_tot`. -/
@[expose] def opkFlatIdx (S : Setup) (u : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk) :
    Fin S.N_opk_tot :=
  ⟨(spkFlatIdx S u j).val * S.N_opk + o.val, flat_lt (spkFlatIdx S u j).isLt o.isLt⟩

/-- Flat index of a responder session slot (`recvOPK` or `recvNoOPK`) in `Fin S.N_recv_tot`. -/
@[expose] def recvSlotIdx {S : Setup} : SessionId S → Option (Fin S.N_recv_tot)
  | .recvOPK k j o =>
    some ⟨(opkFlatIdx S k j o).val,
      Nat.lt_of_lt_of_le (opkFlatIdx S k j o).isLt (Nat.le_add_right _ _)⟩
  | .recvNoOPK k j l =>
    some ⟨S.N_opk_tot + ((spkFlatIdx S k j).val * S.N_no_opk + l.val),
      Nat.add_lt_add_left (flat_lt (spkFlatIdx S k j).isLt l.isLt) S.N_opk_tot⟩
  | _ => none

private theorem flat_div_mod_inj {a₁ a₂ b₁ b₂ m : ℕ} (hb₁ : b₁ < m) (hb₂ : b₂ < m)
    (h : a₁ * m + b₁ = a₂ * m + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 : (a₁ * m + b₁) / m = a₁ := by nat_divmod
  have h2 : (a₂ * m + b₂) / m = a₂ := by nat_divmod
  have ha : a₁ = a₂ := by rw [← h1, h, h2]
  exact ⟨ha, by subst ha; omega⟩

private theorem opkFlatIdx_inj (S : Setup) {u₁ u₂ : Fin S.N_id} {j₁ j₂ : Fin S.N_recv}
    {o₁ o₂ : Fin S.N_opk} (h : opkFlatIdx S u₁ j₁ o₁ = opkFlatIdx S u₂ j₂ o₂) :
    u₁ = u₂ ∧ j₁ = j₂ ∧ o₁ = o₂ := by
  obtain ⟨hb, ho⟩ := flat_div_mod_inj o₁.isLt o₂.isLt (congrArg Fin.val h)
  obtain ⟨hu, hj⟩ := spkFlatIdx_inj S u₁ u₂ j₁ j₂ (Fin.ext hb)
  exact ⟨hu, hj, Fin.ext ho⟩

private theorem recvSlotIdx_inj {S : Setup} {sid₁ sid₂ : SessionId S} {idx : Fin S.N_recv_tot}
    (h1 : recvSlotIdx sid₁ = some idx) (h2 : recvSlotIdx sid₂ = some idx) : sid₁ = sid₂ := by
  cases sid₁ <;> cases sid₂ <;> simp only [recvSlotIdx, Option.some.injEq, reduceCtorEq] at h1 h2
  · rename_i k₁ j₁ o₁ k₂ j₂ o₂
    obtain ⟨rfl, rfl, rfl⟩ := opkFlatIdx_inj S (Fin.ext (by simpa using congrArg Fin.val (h1.trans h2.symm)))
    rfl
  · rename_i k₁ j₁ o₁ _ _ _
    have := congrArg Fin.val (h1.trans h2.symm); have := (opkFlatIdx S k₁ j₁ o₁).isLt; dsimp at *; omega
  · rename_i _ _ _ k₂ j₂ o₂
    have := congrArg Fin.val (h1.trans h2.symm); have := (opkFlatIdx S k₂ j₂ o₂).isLt; dsimp at *; omega
  · rename_i k₁ j₁ l₁ k₂ j₂ l₂
    have h0 := congrArg Fin.val (h1.trans h2.symm)
    dsimp only at h0
    obtain ⟨hb, hl⟩ := flat_div_mod_inj (a₁ := (spkFlatIdx S k₁ j₁).val)
      (a₂ := (spkFlatIdx S k₂ j₂).val) l₁.isLt l₂.isLt (by omega)
    obtain ⟨rfl, rfl⟩ := spkFlatIdx_inj S k₁ k₂ j₁ j₂ (Fin.ext hb)
    rw [Fin.ext hl]

private theorem length_le_of_map_nodup_fin {α β : Type} {n : ℕ} (l : List α) (g : α → β)
    (f : β → Option (Fin n)) (hSome : ∀ a ∈ l, (f (g a)).isSome = true)
    (hInj : ∀ a₁ a₂, a₁ ∈ l → a₂ ∈ l → f (g a₁) = f (g a₂) → g a₁ = g a₂)
    (hNd : (l.map g).Nodup) : l.length ≤ n := by
  have hFilt : ∀ (l : List α), (∀ a ∈ l, (f (g a)).isSome = true) →
      (∀ a₁ a₂, a₁ ∈ l → a₂ ∈ l → f (g a₁) = f (g a₂) → g a₁ = g a₂) → (l.map g).Nodup →
      ((l.map g).filterMap f).length = l.length ∧ ((l.map g).filterMap f).Nodup := by
    intro l hS hI hN
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons, List.nodup_cons] at hN
      obtain ⟨hL, hD⟩ := ih (fun x hx => hS x (.tail _ hx))
        (fun x y h1 h2 => hI x y (.tail _ h1) (.tail _ h2)) hN.2
      cases hfa : f (g a) with
      | none => simpa [hfa] using hS a List.mem_cons_self
      | some idx =>
        simp only [List.map_cons, List.filterMap_cons, hfa]
        refine ⟨by simp only [List.length_cons, hL], List.nodup_cons.mpr ⟨fun hMem => ?_, hD⟩⟩
        rcases List.mem_filterMap.mp hMem with ⟨b, hb, hfb⟩
        rcases List.mem_map.mp hb with ⟨y, hy, rfl⟩
        exact hN.1 (List.mem_map.mpr ⟨y, hy, (hI a y List.mem_cons_self (.tail _ hy) (hfa.trans hfb.symm)).symm⟩)
  obtain ⟨hLen, hD⟩ := hFilt l hSome hInj hNd
  calc l.length = ((l.map g).filterMap f).length := hLen.symm
    _ = ((l.map g).filterMap f).toFinset.card := (List.toFinset_card_of_nodup hD).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = n := by simp

/-- Structural invariant on `KeyIndState S` guaranteeing exact `Setup`-bounded lengths on every list
plus `advKeys.length ≤ q`. -/
structure StateLenInv (S : Setup) (q : ℕ) (st : KeyIndState S) : Prop where
  prins_lt    : ∀ p ∈ st.principals, p.1 < S.N_id
  prins_nd    : (st.principals.map Prod.fst).Nodup
  spks_lt     : ∀ e ∈ st.spkBundles, e.1.1 < S.N_id ∧ e.1.2 < S.N_recv
  spks_nd     : (st.spkBundles.map Prod.fst).Nodup
  opks_lt     : ∀ e ∈ st.opkEntries, e.1.1 < S.N_id ∧ e.1.2.1 < S.N_recv ∧ e.1.2.2 < S.N_opk
  opks_nd     : (st.opkEntries.map Prod.fst).Nodup
  sess_slot   : ∀ s ∈ st.sessions, (sendSlotIdx s.sid).isSome = true
  sess_nd     : (st.sessions.map (·.sid)).Nodup
  resp_slot   : ∀ r ∈ st.respSessions, (recvSlotIdx r.sid).isSome = true
  resp_nd     : (st.respSessions.map (·.sid)).Nodup
  resp_used   : ∀ r ∈ st.respSessions,
    match r.sid with
    | .recvOPK k j o   => (k.val, j.val, o.val) ∈ st.usedRecvOPK
    | .recvNoOPK k j l => (k.val, j.val, l.val) ∈ st.usedRecvNoOPK
    | _                => False
  adv_len     : st.advKeys.length ≤ q

theorem stateLenInv_empty (S : Setup) (secb : Bool) (q : ℕ) :
    StateLenInv S q (KeyIndState.empty S secb) := by
  constructor <;> simp [KeyIndState.empty]

theorem StateLenInv.mono {S : Setup} {q₁ q₂ : ℕ} {st : KeyIndState S}
    (h : StateLenInv S q₁ st) (hq : q₁ ≤ q₂) : StateLenInv S q₂ st :=
  { h with adv_len := h.adv_len.trans hq }

theorem StateLenInv.prins_len {S : Setup} {q : ℕ} {st : KeyIndState S}
    (h : StateLenInv S q st) : st.principals.length ≤ S.N_id :=
  length_le_of_map_nodup_fin st.principals Prod.fst
    (fun k => if hk : k < S.N_id then some ⟨k, hk⟩ else none)
    (fun p hp => by simp [h.prins_lt p hp])
    (fun p₁ p₂ hp₁ hp₂ heq => by simpa [h.prins_lt p₁ hp₁, h.prins_lt p₂ hp₂] using heq) h.prins_nd

theorem StateLenInv.spks_len {S : Setup} {q : ℕ} {st : KeyIndState S}
    (h : StateLenInv S q st) : st.spkBundles.length ≤ S.N_spk_tot :=
  length_le_of_map_nodup_fin st.spkBundles Prod.fst
    (fun p => if hp : p.1 < S.N_id ∧ p.2 < S.N_recv then some (spkFlatIdx S ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩) else none)
    (fun e he => by simp [h.spks_lt e he])
    (fun e₁ e₂ he₁ he₂ heq => by
      simp only [h.spks_lt e₁ he₁, h.spks_lt e₂ he₂, and_self, ↓reduceDIte, Option.some.injEq] at heq
      obtain ⟨hu, hj⟩ := spkFlatIdx_inj S _ _ _ _ heq
      exact Prod.ext (congrArg Fin.val hu) (congrArg Fin.val hj)) h.spks_nd

theorem StateLenInv.opks_len {S : Setup} {q : ℕ} {st : KeyIndState S}
    (h : StateLenInv S q st) : st.opkEntries.length ≤ S.N_opk_tot :=
  length_le_of_map_nodup_fin st.opkEntries Prod.fst
    (fun p => if hp : p.1 < S.N_id ∧ p.2.1 < S.N_recv ∧ p.2.2 < S.N_opk then
      some (opkFlatIdx S ⟨p.1, hp.1⟩ ⟨p.2.1, hp.2.1⟩ ⟨p.2.2, hp.2.2⟩) else none)
    (fun e he => by simp [h.opks_lt e he])
    (fun e₁ e₂ he₁ he₂ heq => by
      have h1' := h.opks_lt e₁ he₁; have h2' := h.opks_lt e₂ he₂
      simp only [h1', h2', and_self, ↓reduceDIte, Option.some.injEq] at heq
      obtain ⟨hu, hj, ho⟩ := opkFlatIdx_inj S heq
      exact Prod.ext (congrArg Fin.val hu) (Prod.ext (congrArg Fin.val hj) (congrArg Fin.val ho))) h.opks_nd

theorem StateLenInv.sess_len {S : Setup} {q : ℕ} {st : KeyIndState S}
    (h : StateLenInv S q st) : st.sessions.length ≤ S.N_send_tot :=
  length_le_of_map_nodup_fin st.sessions (·.sid) sendSlotIdx h.sess_slot
    (fun s₁ _ hs₁ _ heq => by
      cases hidx : sendSlotIdx s₁.sid with
      | none => simpa [hidx] using h.sess_slot s₁ hs₁
      | some _ => exact sendSlotIdx_inj hidx (heq.symm.trans hidx)) h.sess_nd

theorem StateLenInv.resp_len {S : Setup} {q : ℕ} {st : KeyIndState S}
    (h : StateLenInv S q st) : st.respSessions.length ≤ S.N_recv_tot :=
  length_le_of_map_nodup_fin st.respSessions (·.sid) recvSlotIdx h.resp_slot
    (fun r₁ _ hr₁ _ heq => by
      cases hidx : recvSlotIdx r₁.sid with
      | none => simpa [hidx] using h.resp_slot r₁ hr₁
      | some _ => exact recvSlotIdx_inj hidx (heq.symm.trans hidx)) h.resp_nd

/-- Invariant asserting that every honest `spkBundles` entry in `st` carries the pre-sampled KEM
keypair from `tbl.kemKeys`. -/
@[expose] def SpkTableInv (S : Setup) (tbl : HndlTables S) (st : KeyIndState S) : Prop :=
  ∀ x ∈ st.spkBundles,
    ∃ (hu : x.1.1 < S.N_id) (hj : x.1.2 < S.N_recv),
      x.2.pqspkPk = (tbl.kemKeys (spkFlatIdx S ⟨x.1.1, hu⟩ ⟨x.1.2, hj⟩)).1 ∧
      x.2.pqspkSk = (tbl.kemKeys (spkFlatIdx S ⟨x.1.1, hu⟩ ⟨x.1.2, hj⟩)).2

theorem SpkTableInv.empty (S : Setup) (tbl : HndlTables S) (secb : Bool) :
    SpkTableInv S tbl (KeyIndState.empty S secb) := by
  intro x hx; cases hx

theorem pqspkB_eq_tbl_of_findHonestBundleIdx {S : Setup} {tbl : HndlTables S}
    {st : KeyIndState S} (hSpk : SpkTableInv S tbl st) {pk : Bytes} {bIdx : Fin S.N_spk_tot}
    (hHon : findHonestBundleIdx S st.spkBundles pk = some bIdx) :
    pk = (tbl.kemKeys bIdx).1 := by
  unfold findHonestBundleIdx at hHon
  cases hFindB : st.spkBundles.find? (fun (_, b) => b.pqspkPk == pk) with
  | none => simp [hFindB] at hHon
  | some x =>
    simp only [hFindB] at hHon
    have hPred := List.find?_some hFindB; dsimp only at hPred
    obtain ⟨hu, hj, hTablePk, _⟩ := hSpk x (List.mem_of_find?_eq_some hFindB)
    have hlt : x.1.1 < S.N_id ∧ x.1.2 < S.N_recv := ⟨hu, hj⟩
    simp only [hlt, and_self, ↓reduceDIte, Option.some.injEq] at hHon
    rw [← beq_iff_eq.mp hPred, hTablePk, hHon]

@[expose] def maskSpkEntry (S : Setup) (bStar : Fin S.N_spk_tot)
    (e : (Nat × Nat) × SpkBundleEntry) : (Nat × Nat) × SpkBundleEntry :=
  if h : e.1.1 < S.N_id ∧ e.1.2 < S.N_recv then
    if spkFlatIdx S ⟨e.1.1, h.1⟩ ⟨e.1.2, h.2⟩ == bStar then (e.1, { e.2 with pqspkSk := [] }) else e
  else e

@[expose] def maskPqspkSk (S : Setup) (bStar : Fin S.N_spk_tot) (st : KeyIndState S) :
    KeyIndState S :=
  { st with spkBundles := st.spkBundles.map (maskSpkEntry S bStar) }

@[expose] def maskPqspkSk? (S : Setup) : Option (Fin S.N_spk_tot) → KeyIndState S → KeyIndState S
  | none, st => st
  | some bStar, st => maskPqspkSk S bStar st

theorem maskSpkEntry_proj (S : Setup) (bStar : Fin S.N_spk_tot)
    (e : (Nat × Nat) × SpkBundleEntry) :
    (maskSpkEntry S bStar e).1 = e.1 ∧ (maskSpkEntry S bStar e).2.spkSk = e.2.spkSk ∧
    (maskSpkEntry S bStar e).2.spkPk = e.2.spkPk ∧ (maskSpkEntry S bStar e).2.pqspkPk = e.2.pqspkPk := by
  unfold maskSpkEntry; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem maskSpkEntry_pqspkSk_of_ne (S : Setup) (bStar : Fin S.N_spk_tot)
    (u : Fin S.N_id) (j : Fin S.N_recv) (b : SpkBundleEntry) (hne : spkFlatIdx S u j ≠ bStar) :
    (maskSpkEntry S bStar ((u.val, j.val), b)).2.pqspkSk = b.pqspkSk := by
  unfold maskSpkEntry
  have hlt : u.val < S.N_id ∧ j.val < S.N_recv := ⟨u.isLt, j.isLt⟩
  simp [hlt, beq_false_of_ne hne]

theorem maskPqspkSk_stateLenInv {S : Setup} {q : ℕ} {st : KeyIndState S}
    (bStar : Fin S.N_spk_tot) (hInv : StateLenInv S q st) :
    StateLenInv S q (maskPqspkSk S bStar st) := by
  have hFst : (st.spkBundles.map (maskSpkEntry S bStar)).map Prod.fst = st.spkBundles.map Prod.fst := by
    rw [List.map_map]; exact List.map_congr_left fun e _ => (maskSpkEntry_proj S bStar e).1
  exact { hInv with
    spks_lt := fun _ hx => by
      rcases List.mem_map.mp hx with ⟨e, he, rfl⟩; rw [(maskSpkEntry_proj S bStar e).1]; exact hInv.spks_lt e he
    spks_nd := hFst ▸ hInv.spks_nd }

private theorem find?_map_maskSpk {S : Setup} (bStar : Fin S.N_spk_tot)
    (p : (Nat × Nat) × SpkBundleEntry → Bool) (hp : ∀ e, p (maskSpkEntry S bStar e) = p e)
    (L : List ((Nat × Nat) × SpkBundleEntry)) :
    (L.map (maskSpkEntry S bStar)).find? p = (L.find? p).map (maskSpkEntry S bStar) := by
  induction L with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons, List.find?_cons, hp]; cases p e <;> simp [ih]

theorem maskPqspkSk_pred_eq {S : Setup} (P : Primitives) (bStar : Fin S.N_spk_tot)
    (st : KeyIndState S) (bundle : PreKeyBundleInput) (pk : Bytes) (key : Nat × Nat) :
    koskBundleOk P (maskPqspkSk S bStar st).principals (maskPqspkSk S bStar st).spkBundles
      (maskPqspkSk S bStar st).opkEntries (maskPqspkSk S bStar st).advKeys bundle =
      koskBundleOk P st.principals st.spkBundles st.opkEntries st.advKeys bundle ∧
    checkBundleProvenance P (maskPqspkSk S bStar st).principals (maskPqspkSk S bStar st).spkBundles
      (maskPqspkSk S bStar st).opkEntries bundle =
      checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle ∧
    findHonestBundleIdx S (st.spkBundles.map (maskSpkEntry S bStar)) pk =
      findHonestBundleIdx S st.spkBundles pk ∧
    (st.spkBundles.map (maskSpkEntry S bStar)).find? (fun (idx, _) => idx == key) =
      (st.spkBundles.find? (fun (idx, _) => idx == key)).map (maskSpkEntry S bStar) ∧
    (st.spkBundles.map (maskSpkEntry S bStar)).any (fun (idx, _) => idx == key) =
      st.spkBundles.any (fun (idx, _) => idx == key) := by
  refine ⟨?_, ?_, ?_,
    find?_map_maskSpk bStar _ (fun e => by simp [(maskSpkEntry_proj S bStar e).1]) st.spkBundles, ?_⟩
  · unfold koskBundleOk isGameSpk maskPqspkSk; simp only [List.any_map, Function.comp_def]
    congr 2; congr 1; congr 1; funext e; simp [(maskSpkEntry_proj S bStar e).2.2.1]
  · unfold checkBundleProvenance maskPqspkSk
    cases findHonestPrincipal P st.principals bundle.ikB with
    | none => rfl
    | some _ =>
      dsimp only; rw [List.any_map, List.any_map]; congr 1
      · congr 1; funext e; simp [(maskSpkEntry_proj S bStar e).1, (maskSpkEntry_proj S bStar e).2.2.1]
      · congr 2; funext e; simp [(maskSpkEntry_proj S bStar e).1, (maskSpkEntry_proj S bStar e).2.2.2]
  · unfold findHonestBundleIdx
    rw [find?_map_maskSpk bStar _ (fun e => by simp [(maskSpkEntry_proj S bStar e).2.2.2])]
    cases st.spkBundles.find? (fun (_, b) => b.pqspkPk == pk) with
    | none => rfl | some e => simp [(maskSpkEntry_proj S bStar e).1]
  · rw [List.any_map]; exact List.any_congr rfl fun e => by simp [(maskSpkEntry_proj S bStar e).1]

/-! ## 7. Shared primitive-oracle steps and `StateLenInv`/`SpkTableInv` preservation -/

/-- Per-query primitive budget constant inside `hndlRedPrimBudget`. -/
@[expose] def hndlStepPrimBudget (S : Setup) (b : QueryBudget) : ℕ :=
  16 * (S.N_dh + S.N_sess_tot + b.q_total) + 32

section CommonSteps
variable {ι : Type} {C : OracleSpec.{0, 0} ι}

/-- Shared primitive-oracle handler for all queries whose behavior is identical across the HNDL
`KemIndCca` and `HkdfPrf` reductions. -/
@[expose] def commonStepPrim (S : Setup) (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (q : KeyIndQuery S) (st : KeyIndState S) :
    OracleComp (PrimBaseSpec + C) (KeyIndResponse × KeyIndState S) :=
  match q with
  | .initPrin u =>
    if st.principals.any (fun (idx, _) => idx == u.val) then pure (.noneResp, st)
    else
      embedUnifTo (C := C) sampleScalar32 >>= fun secIKA0 =>
      primChalQ (C := C) (.x25519Base secIKA0) >>= fun ikAPk =>
      let entry : PrincipalEntry := {
        secIKA0 := secIKA0, ikAPk := ikAPk,
        secIKAsign := secIKA0, ikSignPk := ikAPk, corrupted := false }
      pure (.initPrinResp ikAPk ikAPk, { st with principals := (u.val, entry) :: st.principals })
  | .corruptIK u =>
    match st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => pure (.noneResp, st)
    | some (_, entry) =>
      let principals' := st.principals.map (fun (idx, e) =>
        if idx == u.val then (idx, { e with corrupted := true }) else (idx, e))
      pure (.corrResp entry.secIKA0 entry.secIKAsign, { st with principals := principals' })
  | .genSPK u j =>
    if st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val)) then pure (.noneResp, st)
    else
      match st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => pure (.noneResp, st)
      | some (_, uEntry) =>
        embedUnifTo (C := C) sampleScalar32 >>= fun spkSk =>
        primChalQ (C := C) (.x25519Base spkSk) >>= fun spkPk =>
        embedUnifTo (C := C) sampleRandom64 >>= fun rSpk =>
        primChalQ (C := C) (.sigSign uEntry.secIKAsign (encodeEC spkPk) rSpk) >>= fun spkSig =>
        let (pqspkPk, pqspkSk) := kemKeys (spkFlatIdx S u j)
        embedUnifTo (C := C) sampleRandom64 >>= fun rPq =>
        primChalQ (C := C) (.sigSign uEntry.secIKAsign (encodeKEM pqspkPk) rPq) >>= fun pqspkSig =>
        let bEntry : SpkBundleEntry := {
          spkSk := spkSk, spkPk := spkPk, spkSig := spkSig,
          pqspkSk := pqspkSk, pqspkPk := pqspkPk, pqspkSig := pqspkSig }
        let bundleOut : PreKeyBundleInput := {
          ikB := uEntry.ikAPk, spkId := UInt32.ofNat j.val, spkB := spkPk,
          spkSig := spkSig, opkB? := none, pqspkId := UInt32.ofNat j.val,
          pqspkB := pqspkPk, pqspkSig := pqspkSig }
        pure (.bundleResp bundleOut,
          { st with spkBundles := ((u.val, j.val), bEntry) :: st.spkBundles })
  | .genOPK u j o =>
    if st.opkEntries.any (fun (idx, _) => idx == (u.val, j.val, o.val)) then pure (.noneResp, st)
    else
      embedUnifTo (C := C) sampleScalar32 >>= fun opkSk =>
      primChalQ (C := C) (.x25519Base opkSk) >>= fun opkPk =>
      let oEntry : OpkEntry := { opkSk := opkSk, opkPk := opkPk, consumed := false }
      pure (.pkResp opkPk,
        { st with opkEntries := ((u.val, j.val, o.val), oEntry) :: st.opkEntries })
  | .testSession sid =>
    if !isKeyIndSessionTestable st sid then pure (.noneResp, st)
    else
      match st.sessions.find? (fun e => e.sid == sid) with
      | some e =>
        let sessions' := st.sessions.map (fun s =>
          if s.sid == sid then { s with tested := true } else s)
        pure (.drKeyResp (if st.secb then e.drKeyReal else e.drKeyRand),
          { st with sessions := sessions' })
      | none =>
        match st.respSessions.find? (fun r => r.sid == sid) with
        | none => pure (.noneResp, st)
        | some r =>
          let respSessions' := st.respSessions.map (fun e =>
            if e.sid == sid then { e with tested := true } else e)
          pure (.drKeyResp (if st.secb then r.drKeyReal else r.drKeyRand),
            { st with respSessions := respSessions' })
  | .roQuery _ => pure (.noneResp, st)
  | .revealDhSecrets =>
    let ikDhSks := st.principals.map (fun (_, e) => e.secIKA0)
    let spkSks  := st.spkBundles.map (fun (_, b) => b.spkSk)
    let opkSks  := st.opkEntries.map (fun (_, o) => o.opkSk)
    let ekSks   := st.sessions.map (fun s => s.ekASk)
    pure (.dhSecretsResp ikDhSks spkSks opkSks ekSks, st)
  | .revealSessionKey sid =>
    match st.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      if e.tested then pure (.noneResp, st)
      else
        let sessions' := st.sessions.map (fun s =>
          if s.sid == sid then { s with revealed := true } else s)
        pure (.drKeyResp e.drKeyReal, { st with sessions := sessions' })
    | none =>
      match st.respSessions.find? (fun r => r.sid == sid) with
      | none => pure (.noneResp, st)
      | some r =>
        if r.tested then pure (.noneResp, st)
        else
          let respSessions' := st.respSessions.map (fun e =>
            if e.sid == sid then { e with revealed := true } else e)
          pure (.drKeyResp r.drKeyReal, { st with respSessions := respSessions' })
  | .registerKey sk =>
    if sk.length != 32 then pure (.noneResp, st)
    else
      primChalQ (C := C) (.x25519Base sk) >>= fun pk =>
      pure (.pkResp pk, { st with advKeys := (sk, pk) :: st.advKeys })
  | .revealSpkSk u j =>
    match st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none => pure (.noneResp, st)
    | some (_, bEntry) =>
      let spkBundles' := st.spkBundles.map (fun (idx, b) =>
        if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b))
      pure (.spkSkResp bEntry.spkSk, { st with spkBundles := spkBundles' })
  | _ => pure (.noneResp, st)

theorem commonStepPrim_bounded (S : Setup) (kemKeys : Fin S.N_spk_tot → Bytes × Bytes)
    (q : KeyIndQuery S) (st : KeyIndState S) :
    IsPrimRightBounded (commonStepPrim (C := C) S kemKeys q st) 3 0 := by
  cases q with
  | initPrin _ | genOPK _ _ _ =>
    dsimp only [commonStepPrim]
    exact IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ =>
      ((IsPrimRightBounded.embedUnif _).bind fun _ =>
        (IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) le_rfl
  | genSPK u j =>
    dsimp only [commonStepPrim]
    refine IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ => ?_
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => exact .pure0 _
    | some _ =>
      exact ((IsPrimRightBounded.embedUnif _).bind fun _ => (IsPrimRightBounded.primQ _).bind fun _ =>
        (IsPrimRightBounded.embedUnif _).bind fun _ => (IsPrimRightBounded.primQ _).bind fun _ =>
        (IsPrimRightBounded.embedUnif _).bind fun _ => (IsPrimRightBounded.primQ _).bind fun _ =>
          IsPrimRightBounded.pure _).mono (by omega) le_rfl
  | testSession sid =>
    dsimp only [commonStepPrim]
    refine IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ => ?_
    cases st.sessions.find? (fun e => e.sid == sid) with
    | some _ => exact .pure0 _
    | none => cases st.respSessions.find? (fun r => r.sid == sid) <;> exact .pure0 _
  | revealSessionKey sid =>
    dsimp only [commonStepPrim]
    cases st.sessions.find? (fun e => e.sid == sid) with
    | some _ => exact IsPrimRightBounded.ite _ (fun _ => .pure0 _) (fun _ => .pure0 _)
    | none => cases st.respSessions.find? (fun r => r.sid == sid) with
      | none => exact .pure0 _
      | some _ => exact IsPrimRightBounded.ite _ (fun _ => .pure0 _) (fun _ => .pure0 _)
  | registerKey _ =>
    dsimp only [commonStepPrim]
    exact IsPrimRightBounded.ite _ (fun _ => .pure0 _) fun _ =>
      ((IsPrimRightBounded.primQ _).bind fun _ => IsPrimRightBounded.pure _).mono (by omega) le_rfl
  | corruptIK u =>
    dsimp only [commonStepPrim]; cases st.principals.find? (fun (idx, _) => idx == u.val) <;> exact .pure0 _
  | revealSpkSk u j =>
    dsimp only [commonStepPrim]; cases st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) <;> exact .pure0 _
  | _ => exact .pure0 _

/-- Shared primitive-oracle tail of `initiateOPK`/`initiateNoOPK` once `(ekASk, ekAPk, kemCt,
drKeyReal)` have been computed. -/
@[expose] def finishInitiatePrim (S : Setup) (sid : SessionId S) (uEntry : PrincipalEntry)
    (bundle : PreKeyBundleInput) (ekASk ekAPk kemCt : Bytes) (drKeyReal : DRKey)
    (st : KeyIndState S) : OracleComp (PrimBaseSpec + C) (KeyIndResponse × KeyIndState S) :=
  let hdr : HandshakeHdr := {
    ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  isHonestUncorruptedPeerPrim (st.principals.take S.N_id) bundle.ikB >>= fun honestPeer =>
  checkBundleProvenancePrim (st.principals.take S.N_id) (st.spkBundles.take S.N_spk_tot)
    (st.opkEntries.take S.N_opk_tot) bundle >>= fun (spkHon, opkHon, pqspkHon) =>
  let sessEntry : KeyIndInitiatorEntry S := {
    sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
    peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
    peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
    pqspkHonest := pqspkHon, ekASk := ekASk, fresh := honestPeer.isSome,
    drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
  keyIndPartnerRandKeyPrim (st.respSessions.take S.N_recv_tot) sessEntry >>= fun rk? =>
  (match rk? with
   | some dk => pure dk
   | none    => embedUnifTo (C := C) sampleDRKey96) >>= fun drKeyRand =>
  let st' := { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions }
  findHonestPrincipalPrim (st.principals.take S.N_id) bundle.ikB >>= fun hp =>
  match hp with
  | some _ => pure (.hdrResp hdr, st')
  | none   => pure (.initUnfreshResp drKeyReal hdr, st')

theorem finishInitiatePrim_bounded (S : Setup) (sid : SessionId S) (uEntry : PrincipalEntry)
    (bundle : PreKeyBundleInput) (ekASk ekAPk kemCt : Bytes) (drKeyReal : DRKey)
    (st : KeyIndState S) :
    IsPrimRightBounded
      (finishInitiatePrim (C := C) S sid uEntry bundle ekASk ekAPk kemCt drKeyReal st)
      (3 * S.N_id + S.N_spk_tot + S.N_opk_tot + 8 * S.N_recv_tot + 5) 0 := by
  unfold finishInitiatePrim
  have hlP : (st.principals.take S.N_id).length ≤ S.N_id := by list_solve
  have hlS : (st.spkBundles.take S.N_spk_tot).length ≤ S.N_spk_tot := by list_solve
  have hlO : (st.opkEntries.take S.N_opk_tot).length ≤ S.N_opk_tot := by list_solve
  have hlR : (st.respSessions.take S.N_recv_tot).length ≤ S.N_recv_tot := by list_solve
  refine ((isHonestUncorruptedPeerPrim_bounded _ bundle.ikB).bind fun _ =>
    (checkBundleProvenancePrim_bounded _ _ _ bundle).bind fun _ =>
    (keyIndPartnerRandKeyPrim_bounded _ _).bind
      (p₂ := (st.principals.take S.N_id).length + 1) (r₂ := 0) fun rk? => ?_).mono
      (by bound_solve) le_rfl
  refine (IsPrimRightBounded.bind (p₁ := 0) (r₁ := 0) (p₂ := (st.principals.take S.N_id).length + 1) (r₂ := 0)
    (by cases rk? <;> [exact IsPrimRightBounded.embedUnif _; exact IsPrimRightBounded.pure _]) fun _ =>
    ((findHonestPrincipalPrim_bounded _ bundle.ikB).bind (p₂ := 0) (r₂ := 0) fun hp => by
      cases hp <;> exact IsPrimRightBounded.pure _).mono (by omega) le_rfl).mono (by omega) le_rfl

/-- Pure target `ProbComp` corresponding to `finishInitiatePrim`. -/
@[expose] def finishInitiateProb (S : Setup) (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk kemCt : Bytes) (drKeyReal : DRKey) (st : KeyIndState S) :
    ProbComp (KeyIndResponse × KeyIndState S) :=
  let ekAPk := P.x25519Base ekASk
  let hdr : HandshakeHdr := {
    ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
    opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
  let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
  let (spkHon, opkHon, pqspkHon) :=
    checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
  let sessEntry : KeyIndInitiatorEntry S := {
    sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
    peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
    peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
    pqspkHonest := pqspkHon, ekASk := ekASk, fresh := honestPeer.isSome,
    drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
  (match keyIndPartnerRandKey? P st.respSessions sessEntry with
   | some dk => pure dk
   | none    => sampleDRKey96) >>= fun drKeyRand =>
  let st' := { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions }
  match findHonestPrincipal P st.principals bundle.ikB with
  | some _ => pure (.hdrResp hdr, st')
  | none   => pure (.initUnfreshResp drKeyReal hdr, st')

theorem finishInitiatePrim_simProb {S : Setup} (P : Primitives) (sid : SessionId S)
    (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput) (ekASk ekAPk kemCt : Bytes)
    (hEk : ekAPk = P.x25519Base ekASk) (drKeyReal : DRKey) (st : KeyIndState S) {q : ℕ}
    (hInv : StateLenInv S q st) :
    SimProb (C := C) P
      (finishInitiatePrim S sid uEntry bundle ekASk ekAPk kemCt drKeyReal st)
      (finishInitiateProb S P sid uEntry bundle ekASk kemCt drKeyReal st) := by
  subst hEk
  unfold finishInitiatePrim finishInitiateProb
  rw [List.take_of_length_le hInv.prins_len, List.take_of_length_le hInv.spks_len,
    List.take_of_length_le hInv.opks_len, List.take_of_length_le hInv.resp_len]
  refine SimProb.bind_pure (isHonestUncorruptedPeerPrim_simPure P _ bundle.ikB) <|
    SimProb.bind_pure (checkBundleProvenancePrim_simPure P _ _ _ bundle) <|
    SimProb.bind_pure (keyIndPartnerRandKeyPrim_simPure P _ _) ?_
  have hRand : ∀ o : Option DRKey,
      SimProb (C := C) P
        (match o with | some dk => pure dk | none => embedUnifTo sampleDRKey96)
        (match o with | some dk => pure dk | none => sampleDRKey96) := fun o => by
    cases o <;> [exact SimProb.embedUnif P sampleDRKey96; exact SimProb.pure P _]
  refine (hRand _).bind fun _ => SimProb.bind_pure (findHonestPrincipalPrim_simPure P _ bundle.ikB) ?_
  cases findHonestPrincipal P st.principals bundle.ikB <;> exact SimProb.pure P _

theorem finishInitiateProb_eq_stateT_match {S : Setup} (P : Primitives)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk kemCt : Bytes) (drKeyReal : DRKey) (st : KeyIndState S) :
    finishInitiateProb S P sid uEntry bundle ekASk kemCt drKeyReal st =
      (let ekAPk := P.x25519Base ekASk
       let hdr : HandshakeHdr := {
         ikAPk := uEntry.ikAPk, ekAPk := ekAPk, spkId := bundle.spkId,
         opkId? := bundle.opkB?.map Prod.fst, pqspkId := bundle.pqspkId, kemCt := kemCt }
       let honestPeer := isHonestUncorruptedPeer P st.principals bundle.ikB
       let (spkHon, opkHon, pqspkHon) :=
         checkBundleProvenance P st.principals st.spkBundles st.opkEntries bundle
       let sessEntry : KeyIndInitiatorEntry S := {
         sid := sid, honestPeer := honestPeer, peerIkPk := bundle.ikB,
         peerSpkPk := bundle.spkB, peerOpkPk? := bundle.opkB?.map Prod.snd,
         peerPqspkPk := bundle.pqspkB, spkHonest := spkHon, opkHonest := opkHon,
         pqspkHonest := pqspkHon, ekASk := ekASk, fresh := honestPeer.isSome,
         drKeyReal := drKeyReal, drKeyRand := drKeyReal, hdr := hdr, tested := false }
       (do
         let drKeyRand ← match keyIndPartnerRandKey? P st.respSessions sessEntry with
           | some k => pure k | none => liftM sampleDRKey96
         set { st with sessions := { sessEntry with drKeyRand := drKeyRand } :: st.sessions }
         match findHonestPrincipal P st.principals bundle.ikB with
         | some _ => return KeyIndResponse.hdrResp hdr
         | none   => return KeyIndResponse.initUnfreshResp drKeyReal hdr :
         StateT (KeyIndState S) ProbComp KeyIndResponse).run st) := by
  unfold finishInitiateProb; dsimp only
  cases keyIndPartnerRandKey? P st.respSessions _ with
  | some _ =>
    simp only [StateT.run_bind, StateT.run_set, pure_bind]
    cases findHonestPrincipal P st.principals bundle.ikB <;> rfl
  | none =>
    simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set, bind_assoc, pure_bind]
    refine bind_congr fun _ => ?_
    cases findHonestPrincipal P st.principals bundle.ikB <;> rfl

theorem finishInitiateProb_state_props {S : Setup} {P : Primitives}
    {sid uEntry bundle ekASk kemCt drKeyReal} {st : KeyIndState S}
    {p : KeyIndResponse × KeyIndState S}
    (hp : p ∈ support (finishInitiateProb S P sid uEntry bundle ekASk kemCt drKeyReal st)) :
    p.2.spkBundles = st.spkBundles ∧ (∃ e₀, p.2.sessions = e₀ :: st.sessions ∧ e₀.sid = sid) := by
  rcases p with ⟨resp, st'⟩; unfold finishInitiateProb at hp
  simp only [mem_support_bind_iff] at hp; rcases hp with ⟨_, _, hp⟩
  cases hf : findHonestPrincipal P st.principals bundle.ikB <;>
    (simp only [hf, mem_support_pure_iff, Prod.mk.injEq] at hp; rcases hp with ⟨_, rfl⟩; exact ⟨rfl, _, rfl, rfl⟩)

theorem finishInitiateProb_maskPqspkSk {S : Setup} (P : Primitives) (bStar : Fin S.N_spk_tot)
    (sid : SessionId S) (uEntry : PrincipalEntry) (bundle : PreKeyBundleInput)
    (ekASk kemCt : Bytes) (drKeyReal : DRKey) (st : KeyIndState S) :
    finishInitiateProb S P sid uEntry bundle ekASk kemCt drKeyReal (maskPqspkSk S bStar st) =
      (fun p => (p.1, maskPqspkSk S bStar p.2)) <$>
        finishInitiateProb S P sid uEntry bundle ekASk kemCt drKeyReal st := by
  unfold finishInitiateProb
  have hProv := (maskPqspkSk_pred_eq P bStar st bundle [] (0, 0)).2.1
  simp only [maskPqspkSk] at hProv ⊢
  rw [hProv]; simp only [map_bind]
  refine bind_congr fun _ => ?_
  cases findHonestPrincipal P st.principals bundle.ikB <;> simp

theorem recordKeyIndResp_maskPqspkSk {S : Setup} (P : Primitives) (bStar : Fin S.N_spk_tot)
    (r : KeyIndRespEntry S) (st : KeyIndState S) :
    Prod.snd <$> (recordKeyIndResp S P r).run (maskPqspkSk S bStar st) =
      maskPqspkSk S bStar <$> (Prod.snd <$> (recordKeyIndResp S P r).run st) := by
  unfold recordKeyIndResp maskPqspkSk
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  cases st.sessions.find? (fun s => keyIndPartner P s r) <;>
    simp [StateT.run_monadLift, monadLift_self, StateT.run_set]

/-- Unified `SimProb` correspondence between `commonStepPrim` and `hndlKemHybridImpl` (with optional
PQSPK secret masking at `mask? : Option (Fin S.N_spk_tot)`). -/
theorem commonStepPrim_sim_hndlKemHybrid_mask {S : Setup} (P : Primitives) (kVal : ℕ)
    (tbl : HndlTables S) (mask? : Option (Fin S.N_spk_tot)) (kemKeys : KemKeysFn S)
    (hPk : ∀ b, (kemKeys b).1 = (tbl.kemKeys b).1)
    (hSk : ∀ b, (kemKeys b).2 = if mask? == some b then [] else (tbl.kemKeys b).2)
    (q : KeyIndQuery S) (st : KeyIndState S) (hCommon : IsCommonQuery q) :
    SimProb (C := C) P (commonStepPrim S kemKeys q (maskPqspkSk? S mask? st))
      ((fun p => (p.1, maskPqspkSk? S mask? p.2)) <$>
        (hndlKemHybridImpl S P kVal tbl q).run st) := by
  have hMapPure : ∀ (r : KeyIndResponse) (st' : KeyIndState S),
      SimProb (C := C) P (pure (r, maskPqspkSk? S mask? st'))
        ((fun p => (p.1, maskPqspkSk? S mask? p.2)) <$> pure (r, st')) := fun r st' => by
    simp only [map_pure]; exact SimProb.pure P _
  have hF : (maskPqspkSk? S mask? st).principals = st.principals ∧
      (maskPqspkSk? S mask? st).opkEntries = st.opkEntries ∧
      (maskPqspkSk? S mask? st).sessions = st.sessions ∧
      (maskPqspkSk? S mask? st).respSessions = st.respSessions ∧
      (maskPqspkSk? S mask? st).secb = st.secb ∧
      (∀ sid, isKeyIndSessionTestable (maskPqspkSk? S mask? st) sid = isKeyIndSessionTestable st sid) := by
    cases mask? <;> exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have hFind : ∀ key, (maskPqspkSk? S mask? st).spkBundles.find? (fun (idx, _) => idx == key) =
      (st.spkBundles.find? (fun (idx, _) => idx == key)).map
        (fun e => match mask? with | none => e | some bStar => maskSpkEntry S bStar e) := fun key => by
    cases mask? with | none => simp [maskPqspkSk?] | some bStar => exact (maskPqspkSk_pred_eq P bStar st default [] key).2.2.2.1
  have hAny : ∀ key, (maskPqspkSk? S mask? st).spkBundles.any (fun (idx, _) => idx == key) =
      st.spkBundles.any (fun (idx, _) => idx == key) := fun key => by
    cases mask? with | none => rfl | some bStar => exact (maskPqspkSk_pred_eq P bStar st default [] key).2.2.2.2
  cases q with
  | initPrin u =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl1KeyReal]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hF.1]
    cases st.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, map_bind, bind_assoc, pure_bind, map_pure]
      exact (SimProb.embedUnif P sampleScalar32).bind fun sec =>
        SimProb.bind_pure (SimPure.primQ P (.x25519Base sec)) (by cases mask? <;> exact SimProb.pure P _)
    · simp only [↓reduceIte, StateT.run_pure]; exact hMapPure _ _
  | corruptIK u =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hF.1]
    cases st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => simp only [StateT.run_pure]; exact hMapPure _ _
    | some _ => simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]; cases mask? <;> exact SimProb.pure P _
  | genSPK u j =>
    dsimp only [commonStepPrim, hndlKemHybridImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hAny, hF.1]
    cases st.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => simp only [StateT.run_pure]; exact hMapPure _ _
      | some uP =>
        simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
          StateT.run_pure, map_bind, bind_assoc, pure_bind, map_pure]
        refine (SimProb.embedUnif P sampleScalar32).bind fun spkSk =>
          SimProb.bind_pure (SimPure.primQ P (.x25519Base spkSk)) <|
          (SimProb.embedUnif P sampleRandom64).bind fun rSpk =>
          SimProb.bind_pure (SimPure.primQ P (.sigSign uP.2.secIKAsign (encodeEC (P.x25519Base spkSk)) rSpk)) <|
          (SimProb.embedUnif P sampleRandom64).bind fun rPq =>
          SimProb.bind_pure (SimPure.primQ P (.sigSign uP.2.secIKAsign (encodeKEM (kemKeys (spkFlatIdx S u j)).1) rPq)) ?_
        have hPkEq := hPk (spkFlatIdx S u j); have hSkEq := hSk (spkFlatIdx S u j); dsimp only [evalPrim]
        cases mask? with
        | none =>
          have hSk' : (kemKeys (spkFlatIdx S u j)).2 = (tbl.kemKeys (spkFlatIdx S u j)).2 := by simpa using hSkEq
          simp only [maskPqspkSk?, hPkEq, hSk']; exact SimProb.pure P _
        | some bStar =>
          simp only [maskPqspkSk?, maskPqspkSk, List.map_cons, maskSpkEntry,
            show u.val < S.N_id ∧ j.val < S.N_recv from ⟨u.isLt, j.isLt⟩, and_self, ↓reduceDIte, hPkEq]
          rw [show (some bStar == some (spkFlatIdx S u j)) = (spkFlatIdx S u j == bStar) by simp [eq_comm]] at hSkEq
          cases hB : (spkFlatIdx S u j == bStar) <;> simp only [hB, Bool.false_eq_true, ↓reduceIte] at hSkEq ⊢ <;>
            (rw [hSkEq]; exact SimProb.pure P _)
    · simp only [↓reduceIte, StateT.run_pure]; exact hMapPure _ _
  | genOPK u j o =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hF.2.1]
    cases st.opkEntries.any (fun (k, _) => k == (u.val, j.val, o.val))
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, map_bind, bind_assoc, pure_bind, map_pure]
      exact (SimProb.embedUnif P sampleScalar32).bind fun opkSk =>
        SimProb.bind_pure (SimPure.primQ P (.x25519Base opkSk)) (by cases mask? <;> exact SimProb.pure P _)
    · simp only [↓reduceIte, StateT.run_pure]; exact hMapPure _ _
  | testSession sid =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hF.2.2.2.2.2, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1]
    cases isKeyIndSessionTestable st sid
    · simp only [Bool.not_false, ↓reduceIte, StateT.run_pure]; exact hMapPure _ _
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases st.sessions.find? (fun e => e.sid == sid) with
      | some _ => simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]; cases mask? <;> exact SimProb.pure P _
      | none => cases st.respSessions.find? (fun r => r.sid == sid) with
        | none => simp only [StateT.run_pure]; exact hMapPure _ _
        | some _ => simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]; cases mask? <;> exact SimProb.pure P _
  | roQuery _ =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]; exact hMapPure _ _
  | revealDhSecrets =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases mask? with
    | none => exact SimProb.pure P _
    | some bStar =>
      have hSpk : (st.spkBundles.map (maskSpkEntry S bStar)).map (fun (_, b) => b.spkSk) =
          st.spkBundles.map (fun (_, b) => b.spkSk) := by
        rw [List.map_map]; exact List.map_congr_left fun x _ => (maskSpkEntry_proj S bStar x).2.1
      simp only [maskPqspkSk?, maskPqspkSk, hSpk]; exact SimProb.pure P _
  | revealSessionKey sid =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hF.2.2.1, hF.2.2.2.1]
    cases st.sessions.find? (fun e => e.sid == sid) with
    | some e => cases hT : e.tested <;>
        [ (simp only [hT, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]; cases mask? <;> exact SimProb.pure P _);
          (simp only [hT, ↓reduceIte, StateT.run_pure]; exact hMapPure _ _) ]
    | none => cases st.respSessions.find? (fun r => r.sid == sid) with
      | none => simp only [StateT.run_pure]; exact hMapPure _ _
      | some r => cases hT : r.tested <;>
          [ (simp only [hT, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]; cases mask? <;> exact SimProb.pure P _);
            (simp only [hT, ↓reduceIte, StateT.run_pure]; exact hMapPure _ _) ]
  | registerKey sk =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl, registerAdvKey]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    cases sk.length != 32
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]
      exact SimProb.bind_pure (SimPure.primQ P (.x25519Base sk)) (by cases mask? <;> exact SimProb.pure P _)
    · simp only [↓reduceIte, StateT.run_pure]; exact hMapPure _ _
  | revealSpkSk u j =>
    dsimp only [commonStepPrim, hndlKemHybridImpl, pqxdhKeyIndImpl]
    simp only [StateT.run_bind, StateT.run_get, pure_bind, hFind]
    cases st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none => simp only [Option.map_none, StateT.run_pure]; exact hMapPure _ _
    | some e =>
      simp only [Option.map_some, StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind, map_pure]
      cases mask? with
      | none => exact SimProb.pure P _
      | some bStar =>
        simp only [maskPqspkSk?, maskPqspkSk, (maskSpkEntry_proj S bStar e).2.1]
        have hComm : (st.spkBundles.map (maskSpkEntry S bStar)).map
            (fun (idx, b) => if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b)) =
            (st.spkBundles.map (fun (idx, b) => if idx == (u.val, j.val) then (idx, { b with revealed := true }) else (idx, b))).map
              (maskSpkEntry S bStar) := by
          rw [List.map_map, List.map_map]; refine List.map_congr_left fun x _ => ?_
          dsimp only [Function.comp_def]; rw [(maskSpkEntry_proj S bStar x).1]; unfold maskSpkEntry
          by_cases hlt : x.1.1 < S.N_id ∧ x.1.2 < S.N_recv <;>
            by_cases hidx : x.1 == (u.val, j.val) <;> simp [hlt, hidx] <;> split_ifs <;> rfl
        rw [hComm]; exact SimProb.pure P _
  | initiateOPK _ _ _ | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ => exact False.elim hCommon

/-- Unmasked `SimProb` correspondence between `commonStepPrim` and `hndlKemHybridImpl`. -/
theorem commonStepPrim_sim_hndlKemHybrid {S : Setup} (P : Primitives) (kVal : ℕ)
    (tbl : HndlTables S) (q : KeyIndQuery S) (st : KeyIndState S) (hCommon : IsCommonQuery q) :
    SimProb (C := C) P (commonStepPrim S tbl.kemKeys q st)
      ((hndlKemHybridImpl S P kVal tbl q).run st) := by
  simpa only [maskPqspkSk?, id_map'] using
    commonStepPrim_sim_hndlKemHybrid_mask (C := C) P kVal tbl none tbl.kemKeys
      (fun _ => rfl) (fun _ => rfl) q st hCommon

end CommonSteps

/-! ## 8. Preservation of `StateLenInv` and `SpkTableInv` on every transition -/

@[expose] def dummyUnitImpl : QueryImpl (fun (_ : Unit) => Unit) ProbComp := fun _ => pure ()

private theorem nodup_cons_of_any_false {α β : Type} [BEq β] [LawfulBEq β]
    {l : List α} {k : α → β} {a : β}
    (hAny : l.any (fun x => k x == a) = false) (hNd : (l.map k).Nodup) :
    (a :: l.map k).Nodup :=
  List.nodup_cons.mpr ⟨fun hm => by
    rcases List.mem_map.mp hm with ⟨e, he, heq⟩
    exact Bool.false_ne_true (hAny ▸ List.any_eq_true.mpr ⟨e, he, by simp [heq]⟩), hNd⟩

private theorem map_map_eq_map {α β : Type} {l : List α} {f : α → α} {g : α → β}
    (h : ∀ x, g (f x) = g x) : (l.map f).map g = l.map g := by
  rw [List.map_map]; exact List.map_congr_left fun x _ => h x

private theorem stateLenInv_map_sessions {S : Setup} {q : ℕ} {st : KeyIndState S}
    (hInv : StateLenInv S q st) {f : KeyIndInitiatorEntry S → KeyIndInitiatorEntry S}
    (hf : ∀ s, (f s).sid = s.sid) : StateLenInv S q { st with sessions := st.sessions.map f } :=
  { hInv with
    sess_slot := fun _ hs => by rcases List.mem_map.mp hs with ⟨s₀, hs₀, rfl⟩; rw [hf]; exact hInv.sess_slot s₀ hs₀
    sess_nd := by dsimp only; rw [map_map_eq_map hf]; exact hInv.sess_nd }

private theorem stateLenInv_map_respSessions {S : Setup} {q : ℕ} {st : KeyIndState S}
    (hInv : StateLenInv S q st) {f : KeyIndRespEntry S → KeyIndRespEntry S}
    (hf : ∀ r, (f r).sid = r.sid) : StateLenInv S q { st with respSessions := st.respSessions.map f } :=
  { hInv with
    resp_slot := fun _ hr => by rcases List.mem_map.mp hr with ⟨r₀, hr₀, rfl⟩; rw [hf]; exact hInv.resp_slot r₀ hr₀
    resp_nd := by dsimp only; rw [map_map_eq_map hf]; exact hInv.resp_nd
    resp_used := fun _ hr => by rcases List.mem_map.mp hr with ⟨r₀, hr₀, rfl⟩; rw [hf]; exact hInv.resp_used r₀ hr₀ }

/-- Joint preservation of `StateLenInv` and `SpkTableInv` across all common-step queries. -/
theorem commonStep_preserves_invs {S : Setup} (P : Primitives) (kVal : ℕ) (tbl : HndlTables S)
    {q : ℕ} (query : KeyIndQuery S) (st : KeyIndState S)
    (hInv : StateLenInv S q st) (hSpk : SpkTableInv S tbl st) (hCommon : IsCommonQuery query)
    {p : KeyIndResponse × KeyIndState S}
    (hp : p ∈ support ((hndlKemHybridImpl S P kVal tbl query).run st)) :
    StateLenInv S (q + 1) p.2 ∧ SpkTableInv S tbl p.2 := by
  have hp' : p ∈ support (simulateQ (primBaseImpl P + dummyUnitImpl)
      (commonStepPrim (C := fun (_ : Unit) => Unit) S tbl.kemKeys query st)) := by
    rwa [(commonStepPrim_sim_hndlKemHybrid (C := fun (_ : Unit) => Unit) P kVal tbl query st hCommon).1 dummyUnitImpl]
  have hMono : StateLenInv S (q + 1) st ∧ SpkTableInv S tbl st := ⟨hInv.mono (Nat.le_succ q), hSpk⟩
  cases query with
  | initPrin u =>
    dsimp only [commonStepPrim] at hp'
    cases hAny : st.principals.any (fun (idx, _) => idx == u.val)
    · simp only [hAny, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_embedUnifTo,
        mem_support_bind_iff, simulateQ_pure, mem_support_pure_iff] at hp'
      rcases hp' with ⟨_, _, _, _, rfl⟩
      exact ⟨{ hMono.1 with
        prins_lt := fun x hx => (List.mem_cons.mp hx).elim (by rintro rfl; exact u.isLt) (hInv.prins_lt x)
        prins_nd := nodup_cons_of_any_false (k := Prod.fst) hAny hInv.prins_nd }, hSpk⟩
    · supp_solve [hAny, simulateQ_pure, mem_support_pure_iff]
  | corruptIK u =>
    dsimp only [commonStepPrim] at hp'
    cases hFind : st.principals.find? (fun (idx, _) => idx == u.val) with
    | none => supp_solve [hFind, simulateQ_pure, mem_support_pure_iff]
    | some _ =>
      simp only [hFind, simulateQ_pure, mem_support_pure_iff] at hp'; subst hp'
      exact ⟨{ hMono.1 with
        prins_lt := fun _ hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; split_ifs <;> exact hInv.prins_lt y hy
        prins_nd := by dsimp only; rw [map_map_eq_map (fun x => by split_ifs <;> rfl)]; exact hInv.prins_nd }, hSpk⟩
  | genSPK u j =>
    dsimp only [commonStepPrim] at hp'
    cases hAny : st.spkBundles.any (fun (idx, _) => idx == (u.val, j.val))
    · simp only [hAny, Bool.false_eq_true, ↓reduceIte] at hp'
      cases hFind : st.principals.find? (fun (idx, _) => idx == u.val) with
      | none => supp_solve [hFind, simulateQ_pure, mem_support_pure_iff]
      | some _ =>
        simp only [hFind, simulateQ_bind, simulateQ_embedUnifTo, mem_support_bind_iff,
          simulateQ_pure, mem_support_pure_iff] at hp'
        rcases hp' with ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
        exact ⟨{ hMono.1 with
          spks_lt := fun x hx => (List.mem_cons.mp hx).elim (by rintro rfl; exact ⟨u.isLt, j.isLt⟩) (hInv.spks_lt x)
          spks_nd := nodup_cons_of_any_false (k := Prod.fst) hAny hInv.spks_nd },
          fun x hx => (List.mem_cons.mp hx).elim (by rintro rfl; exact ⟨u.isLt, j.isLt, rfl, rfl⟩) (hSpk x)⟩
    · supp_solve [hAny, simulateQ_pure, mem_support_pure_iff]
  | genOPK u j o =>
    dsimp only [commonStepPrim] at hp'
    cases hAny : st.opkEntries.any (fun (idx, _) => idx == (u.val, j.val, o.val))
    · simp only [hAny, Bool.false_eq_true, ↓reduceIte, simulateQ_bind, simulateQ_embedUnifTo,
        mem_support_bind_iff, simulateQ_pure, mem_support_pure_iff] at hp'
      rcases hp' with ⟨_, _, _, _, rfl⟩
      exact ⟨{ hMono.1 with
        opks_lt := fun x hx => (List.mem_cons.mp hx).elim (by rintro rfl; exact ⟨u.isLt, j.isLt, o.isLt⟩) (hInv.opks_lt x)
        opks_nd := nodup_cons_of_any_false (k := Prod.fst) hAny hInv.opks_nd }, hSpk⟩
    · supp_solve [hAny, simulateQ_pure, mem_support_pure_iff]
  | testSession sid =>
    dsimp only [commonStepPrim] at hp'
    cases hT : isKeyIndSessionTestable st sid
    · supp_solve [hT, simulateQ_pure, mem_support_pure_iff]
    · simp only [hT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp'
      cases hf1 : st.sessions.find? (fun e => e.sid == sid) with
      | some _ =>
        simp only [hf1, simulateQ_pure, mem_support_pure_iff] at hp'; subst hp'
        exact ⟨stateLenInv_map_sessions hMono.1 fun _ => by split_ifs <;> rfl, hSpk⟩
      | none =>
        simp only [hf1] at hp'
        cases hf2 : st.respSessions.find? (fun r => r.sid == sid) with
        | none => supp_solve [hf2, simulateQ_pure, mem_support_pure_iff]
        | some _ =>
          simp only [hf2, simulateQ_pure, mem_support_pure_iff] at hp'; subst hp'
          exact ⟨stateLenInv_map_respSessions hMono.1 fun _ => by split_ifs <;> rfl, hSpk⟩
  | roQuery _ | revealDhSecrets =>
    supp_solve [commonStepPrim, simulateQ_pure, mem_support_pure_iff]
  | revealSessionKey sid =>
    dsimp only [commonStepPrim] at hp'
    cases hf1 : st.sessions.find? (fun e => e.sid == sid) with
    | some e =>
      simp only [hf1] at hp'
      cases hTest : e.tested <;>
        (simp only [hTest, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hp'; subst hp')
      · exact ⟨stateLenInv_map_sessions hMono.1 fun _ => by split_ifs <;> rfl, hSpk⟩
      · exact hMono
    | none =>
      simp only [hf1] at hp'
      cases hf2 : st.respSessions.find? (fun r => r.sid == sid) with
      | none => supp_solve [hf2, simulateQ_pure, mem_support_pure_iff]
      | some r =>
        simp only [hf2] at hp'
        cases hTest : r.tested <;>
          (simp only [hTest, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, mem_support_pure_iff] at hp'; subst hp')
        · exact ⟨stateLenInv_map_respSessions hMono.1 fun _ => by split_ifs <;> rfl, hSpk⟩
        · exact hMono
  | registerKey sk =>
    dsimp only [commonStepPrim] at hp'
    cases hLen : (sk.length != 32)
    · simp only [hLen, Bool.false_eq_true, ↓reduceIte, simulateQ_bind] at hp'
      rw [(SimPure.primQ (C := fun (_ : Unit) => Unit) P (.x25519Base sk)).1 _, pure_bind,
        simulateQ_pure, mem_support_pure_iff] at hp'; subst hp'
      exact ⟨{ hMono.1 with adv_len := Nat.succ_le_succ hInv.adv_len }, hSpk⟩
    · supp_solve [hLen, simulateQ_pure, mem_support_pure_iff]
  | revealSpkSk u j =>
    dsimp only [commonStepPrim] at hp'
    cases hf : st.spkBundles.find? (fun (idx, _) => idx == (u.val, j.val)) with
    | none => supp_solve [hf, simulateQ_pure, mem_support_pure_iff]
    | some _ =>
      simp only [hf, simulateQ_pure, mem_support_pure_iff] at hp'; subst hp'
      exact ⟨{ hMono.1 with
        spks_lt := fun _ hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; split_ifs <;> exact hInv.spks_lt y hy
        spks_nd := by dsimp only; rw [map_map_eq_map (fun x => by split_ifs <;> rfl)]; exact hInv.spks_nd },
        fun _ hx => by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; split_ifs <;> exact hSpk y hy⟩
  | initiateOPK _ _ _ | initiateNoOPK _ _ _ | acceptOPK _ _ _ _ | acceptNoOPK _ _ _ _ => exact False.elim hCommon

theorem stateLenInv_finishInitiateProb {S : Setup} {P : Primitives} {q : ℕ}
    {sid uEntry bundle ekASk kemCt drKeyReal} {st : KeyIndState S}
    (hInv : StateLenInv S q st) (hSlot : (sendSlotIdx sid).isSome = true)
    (hFresh : st.sessions.any (fun e => e.sid == sid) = false)
    {p : KeyIndResponse × KeyIndState S}
    (hp : p ∈ support (finishInitiateProb S P sid uEntry bundle ekASk kemCt drKeyReal st)) :
    StateLenInv S (q + 1) p.2 := by
  unfold finishInitiateProb at hp
  simp only [mem_support_bind_iff] at hp
  rcases hp with ⟨_, _, hp⟩
  cases hf : findHonestPrincipal P st.principals bundle.ikB <;>
    simp only [hf, mem_support_pure_iff] at hp <;> subst hp <;>
    exact { hInv.mono (Nat.le_succ q) with
      sess_slot := fun s hs => (List.mem_cons.mp hs).elim (by rintro rfl; exact hSlot) (hInv.sess_slot s)
      sess_nd := nodup_cons_of_any_false (k := KeyIndInitiatorEntry.sid) hFresh hInv.sess_nd }

theorem mem_support_recordKeyIndResp {S : Setup} {P : Primitives}
    {r : KeyIndRespEntry S} {st : KeyIndState S} {p : PUnit × KeyIndState S}
    (h : p ∈ support ((recordKeyIndResp S P r).run st)) :
    ∃ dk, p.2 = { st with respSessions := { r with drKeyRand := dk } :: st.respSessions } := by
  unfold recordKeyIndResp at h
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at h
  cases hfp : st.sessions.find? (fun s => keyIndPartner P s r)
  · simp only [hfp, StateT.run_bind, StateT.run_monadLift, monadLift_self, StateT.run_set,
      mem_support_bind_iff, mem_support_pure_iff] at h
    rcases h with ⟨⟨dk, _⟩, _, rfl⟩; exact ⟨dk, rfl⟩
  · simp only [hfp, StateT.run_set, mem_support_pure_iff] at h; rcases h with rfl; exact ⟨_, rfl⟩

theorem recordKeyIndResp_preserves_spkBundles {S : Setup} (P : Primitives)
    (r : KeyIndRespEntry S) (st : KeyIndState S) {p : PUnit × KeyIndState S}
    (hp : p ∈ support ((recordKeyIndResp S P r).run st)) :
    p.2.spkBundles = st.spkBundles := by
  rcases mem_support_recordKeyIndResp hp with ⟨_, h⟩; rw [h]

private theorem stateLenInv_accept_resp {S : Setup} {P : Primitives} {q : ℕ}
    {st stBase : KeyIndState S} (hInv : StateLenInv S q stBase)
    (r : KeyIndRespEntry S) (hSlot : (recvSlotIdx r.sid).isSome = true)
    (hFresh : ∀ e ∈ stBase.respSessions, e.sid ≠ r.sid)
    (hUsed : ∀ dk, ∀ e ∈ { r with drKeyRand := dk } :: stBase.respSessions,
      match e.sid with
      | .recvOPK k j o => (k.val, j.val, o.val) ∈ st.usedRecvOPK
      | .recvNoOPK k j l => (k.val, j.val, l.val) ∈ st.usedRecvNoOPK
      | _ => False)
    (hEq : st.principals = stBase.principals ∧ st.spkBundles = stBase.spkBundles ∧
      st.opkEntries = stBase.opkEntries ∧ st.sessions = stBase.sessions ∧
      st.respSessions = stBase.respSessions ∧ st.advKeys = stBase.advKeys)
    {p : PUnit × KeyIndState S} (hp : p ∈ support ((recordKeyIndResp S P r).run st)) :
    StateLenInv S (q + 1) p.2 := by
  rcases mem_support_recordKeyIndResp hp with ⟨dk, hSt⟩; rw [hSt]
  rcases hEq with ⟨h1, h2, h3, h4, h5, h6⟩
  exact {
    prins_lt := h1 ▸ hInv.prins_lt, prins_nd := h1 ▸ hInv.prins_nd
    spks_lt := h2 ▸ hInv.spks_lt, spks_nd := h2 ▸ hInv.spks_nd
    opks_lt := h3 ▸ hInv.opks_lt, opks_nd := h3 ▸ hInv.opks_nd
    sess_slot := h4 ▸ hInv.sess_slot, sess_nd := h4 ▸ hInv.sess_nd
    resp_slot := fun e he => (List.mem_cons.mp (h5 ▸ he)).elim (by rintro rfl; exact hSlot) (hInv.resp_slot e)
    resp_nd := by
      dsimp only; rw [h5]
      exact List.nodup_cons.mpr ⟨fun hMem => by
        rcases List.mem_map.mp hMem with ⟨e, he, heEq⟩; exact hFresh e he heEq, hInv.resp_nd⟩
    resp_used := fun e he => hUsed dk e (h5 ▸ he)
    adv_len := h6 ▸ hInv.adv_len.trans (Nat.le_succ q) }

theorem stateLenInv_acceptOPK_tail {S : Setup} {P : Primitives} {q : ℕ}
    (k : Fin S.N_id) (j : Fin S.N_recv) (o : Fin S.N_opk)
    (usedTriples' : List (Nat × UInt32 × UInt32 × Bytes))
    (r : KeyIndRespEntry S) (hrSid : r.sid = .recvOPK k j o)
    {st : KeyIndState S} (hInv : StateLenInv S q st)
    (hNotUsed : st.usedRecvOPK.contains (k.val, j.val, o.val) = false)
    {p : PUnit × KeyIndState S}
    (hp : p ∈ support ((recordKeyIndResp S P r).run
      { st with
        opkEntries := st.opkEntries.map (fun (idx, e) =>
          if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
        usedRecvOPK := (k.val, j.val, o.val) :: st.usedRecvOPK
        seenKyberBaseKeys := usedTriples' })) :
    StateLenInv S (q + 1) p.2 := by
  have hBase : StateLenInv S q { st with opkEntries := st.opkEntries.map (fun (idx, e) =>
      if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e)) } :=
    { hInv with
      opks_lt := fun _ hx => by
        rcases List.mem_map.mp hx with ⟨⟨idx, e⟩, hy, rfl⟩; dsimp only; split_ifs <;> exact hInv.opks_lt (idx, e) hy
      opks_nd := by dsimp only; rw [map_map_eq_map (fun _ => by split_ifs <;> rfl)]; exact hInv.opks_nd }
  refine stateLenInv_accept_resp (st := { st with
      opkEntries := st.opkEntries.map (fun (idx, e) =>
        if idx == (k.val, j.val, o.val) then (idx, { e with consumed := true }) else (idx, e))
      usedRecvOPK := (k.val, j.val, o.val) :: st.usedRecvOPK
      seenKyberBaseKeys := usedTriples' }) hBase r (by simp [hrSid, recvSlotIdx])
    (fun e he hEq => Bool.false_ne_true (hNotUsed ▸ List.contains_iff_mem.mpr (by have h := hInv.resp_used e he; rwa [hEq, hrSid] at h)))
    (fun _ e he => (List.mem_cons.mp he).elim (by rintro rfl; dsimp only; rw [hrSid]; exact List.mem_cons_self) fun he => by
      have hU := hInv.resp_used e he; cases heSid : e.sid <;> rw [heSid] at hU <;> first | exact List.mem_cons_of_mem _ hU | exact hU)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hp

theorem stateLenInv_acceptNoOPK_tail {S : Setup} {P : Primitives} {q : ℕ}
    (k : Fin S.N_id) (j : Fin S.N_recv) (l : Fin S.N_no_opk)
    (usedTriples' : List (Nat × UInt32 × UInt32 × Bytes))
    (r : KeyIndRespEntry S) (hrSid : r.sid = .recvNoOPK k j l)
    {st : KeyIndState S} (hInv : StateLenInv S q st)
    (hNotUsed : st.usedRecvNoOPK.contains (k.val, j.val, l.val) = false)
    {p : PUnit × KeyIndState S}
    (hp : p ∈ support ((recordKeyIndResp S P r).run
      { st with usedRecvNoOPK := (k.val, j.val, l.val) :: st.usedRecvNoOPK, seenKyberBaseKeys := usedTriples' })) :
    StateLenInv S (q + 1) p.2 :=
  stateLenInv_accept_resp (st := { st with
      usedRecvNoOPK := (k.val, j.val, l.val) :: st.usedRecvNoOPK, seenKyberBaseKeys := usedTriples' })
    hInv r (by simp [hrSid, recvSlotIdx])
    (fun e he hEq => Bool.false_ne_true (hNotUsed ▸ List.contains_iff_mem.mpr (by have h := hInv.resp_used e he; rwa [hEq, hrSid] at h)))
    (fun _ e he => (List.mem_cons.mp he).elim (by rintro rfl; dsimp only; rw [hrSid]; exact List.mem_cons_self) fun he => by
      have hU := hInv.resp_used e he; cases heSid : e.sid <;> rw [heSid] at hU <;> first | exact List.mem_cons_of_mem _ hU | exact hU)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hp

/-! ## 9. Fuel-bounded runner, relational simulation, and shared reduction shell -/

section Fuel
variable {ι ιC : Type} {C : OracleSpec.{0, 0} ιC} {spec : OracleSpec.{0, 0} ι} {σ : Type}

/-- Runs an adversary `oa : OracleComp (unifSpec + spec) Bool` for at most `fuel` game-oracle
queries, forwarding uniform queries via `embedUnifTo` and game queries to `step`. -/
@[expose] def runWithFuel
    (step : (q : ι) → σ → OracleComp (PrimBaseSpec + C) (spec.Range q × σ))
    (oa : OracleComp (unifSpec + spec) Bool) (st : σ) (fuel : ℕ) :
    OracleComp (PrimBaseSpec + C) (Bool × σ) :=
  OracleComp.construct
    (C := fun _ => σ → ℕ → OracleComp (PrimBaseSpec + C) (Bool × σ))
    (fun b s _ => pure (b, s))
    (fun q _ r s fuel =>
      match q with
      | .inl uq =>
        embedUnifTo (C := C) (liftM (OracleSpec.query (spec := unifSpec) uq)) >>= fun u =>
          r u s fuel
      | .inr gq =>
        match fuel with
        | 0 => pure (false, s)
        | f + 1 => step gq s >>= fun (out, s') => r out s' f)
    oa st fuel

theorem runWithFuel_pure
    (step : (q : ι) → σ → OracleComp (PrimBaseSpec + C) (spec.Range q × σ))
    (b : Bool) (st : σ) (fuel : ℕ) :
    runWithFuel step (pure b) st fuel = pure (b, st) := rfl

theorem runWithFuel_query_inl_bind
    (step : (q : ι) → σ → OracleComp (PrimBaseSpec + C) (spec.Range q × σ))
    (uq : ℕ) (k : Fin (uq + 1) → OracleComp (unifSpec + spec) Bool) (st : σ) (fuel : ℕ) :
    runWithFuel step (liftM (OracleSpec.query (spec := unifSpec + spec) (.inl uq)) >>= k) st fuel =
      (embedUnifTo (C := C) (liftM (OracleSpec.query (spec := unifSpec) uq)) >>= fun u =>
        runWithFuel step (k u) st fuel) := rfl

theorem runWithFuel_query_inr_bind
    (step : (q : ι) → σ → OracleComp (PrimBaseSpec + C) (spec.Range q × σ))
    (gq : ι) (k : spec.Range gq → OracleComp (unifSpec + spec) Bool) (st : σ) (f : ℕ) :
    runWithFuel step (liftM (OracleSpec.query (spec := unifSpec + spec) (.inr gq)) >>= k) st (f + 1) =
      (step gq st >>= fun (out, s') => runWithFuel step (k out) s' f) := rfl

theorem runWithFuel_bounded
    (step : (q : ι) → σ → OracleComp (PrimBaseSpec + C) (spec.Range q × σ))
    (pStep rStep : ℕ) (hStep : ∀ q s, IsPrimRightBounded (step q s) pStep rStep)
    (oa : OracleComp (unifSpec + spec) Bool) (st : σ) (fuel : ℕ) :
    IsPrimRightBounded (runWithFuel step oa st fuel) (fuel * pStep) (fuel * rStep) := by
  induction oa using OracleComp.inductionOn generalizing st fuel with
  | pure b => exact .pure0 (b, st)
  | query_bind q k ih =>
    rcases q with uq | gq
    · rw [runWithFuel_query_inl_bind]
      exact ((IsPrimRightBounded.embedUnif _).bind fun u => ih u st fuel).mono (by omega) (by omega)
    · cases fuel with
      | zero => exact .pure0 (false, st)
      | succ f =>
        rw [runWithFuel_query_inr_bind]
        exact ((hStep gq st).bind fun p => ih p.1 p.2 f).mono
          (Nat.le_of_eq (by nat_ring)) (Nat.le_of_eq (by nat_ring))

end Fuel

/-- Monotone step-invariant preservation over `simulateQ` for a `fuel`-bounded adversary. -/
theorem support_simulateQ_of_inv_mono {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type}
    (target : QueryImpl spec (StateT σ ProbComp)) (Inv : ℕ → σ → Prop)
    (hMono : ∀ {m n s}, m ≤ n → Inv m s → Inv n s)
    (hPres : ∀ used q s, Inv used s → ∀ p ∈ support ((target q).run s), Inv (used + 1) p.2)
    (oa : OracleComp (unifSpec + spec) α) (used fuel : ℕ)
    (hQb : oa.IsQueryBoundP (fun q => isGameQuery q = true) fuel)
    (s₀ : σ) (hInv₀ : Inv used s₀) :
    ∀ p ∈ support ((simulateQ
      ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ ProbComp) + target) oa).run s₀),
      Inv (used + fuel) p.2 := by
  induction oa using OracleComp.inductionOn generalizing used fuel s₀ with
  | pure _ =>
    intro p hp; simp only [simulateQ_pure, StateT.run_pure, mem_support_pure_iff] at hp; subst hp
    exact hMono (Nat.le_add_right _ _) hInv₀
  | query_bind q k ih =>
    intro p hp; rw [isQueryBoundP_query_bind_iff] at hQb
    rcases q with uq | gq
    · simp only [simulateQ_query_bind, OracleQuery.input_query, OracleQuery.cont_query,
        QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, QueryImpl.ofLift_apply,
        StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind,
        mem_support_bind_iff] at hp
      rcases hp with ⟨u, _, hp⟩
      exact ih u used fuel (by simpa only [show isGameQuery (ι := ι) (.inl uq) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] using hQb.2 u) s₀ hInv₀ p hp
    · rcases hQb with ⟨hFl | hPos, hK⟩
      · simp [isGameQuery] at hFl
      · obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
        simp only [simulateQ_query_bind, StateT.run_bind, mem_support_bind_iff] at hp
        rcases hp with ⟨r, hr, hp⟩
        exact hMono (by omega) <| ih r.1 (used + 1) f
          (by simpa only [show isGameQuery (ι := ι) (.inr gq) = true from rfl, ↓reduceIte,
            Nat.succ_sub_one] using hK r.1) r.2 (hPres used gq s₀ hInv₀ r hr) p hp

/-- Stateful relational simulation soundness for `runWithFuel` against a `StateT σ₂ ProbComp` target. -/
theorem evalDistEq_simulateQ_runWithFuel_stateT_rel
    {ι ιC : Type} {C : OracleSpec.{0, 0} ιC} {spec : OracleSpec.{0, 0} ι} {σ₁ τ σ₂ β : Type}
    (P : Primitives) (cImpl : QueryImpl C (StateT τ ProbComp))
    (step : (q : ι) → σ₁ → OracleComp (PrimBaseSpec + C) (spec.Range q × σ₁))
    (target : QueryImpl spec (StateT σ₂ ProbComp))
    (Rel : ℕ → σ₁ → τ → σ₂ → Prop) (cap : ℕ)
    (hStep : ∀ used q s₁ t s₂, used + 1 ≤ cap → Rel used s₁ t s₂ →
      ∀ (k₁ : spec.Range q → σ₁ → τ → ProbComp β) (k₂ : spec.Range q → σ₂ → ProbComp β),
        (∀ out s₁' t' s₂', Rel (used + 1) s₁' t' s₂' → k₁ out s₁' t' =ᵈ k₂ out s₂') →
        ((simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl) (step q s₁)).run t >>=
          fun r => k₁ r.1.1 r.1.2 r.2) =ᵈ
        ((target q).run s₂ >>= fun p => k₂ p.1 p.2))
    (oa : OracleComp (unifSpec + spec) Bool) (used fuel : ℕ) (hCap : used + fuel ≤ cap)
    (hQb : oa.IsQueryBoundP (fun q => isGameQuery q = true) fuel)
    (s₁ : σ₁) (t : τ) (s₂ : σ₂) (hRel : Rel used s₁ t s₂)
    (f₁ : Bool → σ₁ → τ → ProbComp β) (f₂ : Bool → σ₂ → ProbComp β)
    (hf : ∀ b s₁' t' s₂' u', used ≤ u' → u' ≤ used + fuel → Rel u' s₁' t' s₂' →
      f₁ b s₁' t' =ᵈ f₂ b s₂') :
    ((simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl)
      (runWithFuel step oa s₁ fuel)).run t >>= fun r => f₁ r.1.1 r.1.2 r.2) =ᵈ
    ((simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ₂ ProbComp) + target)
      oa).run s₂ >>= fun p => f₂ p.1 p.2) := by
  induction oa using OracleComp.inductionOn generalizing used fuel s₁ t s₂ with
  | pure b =>
    simp only [runWithFuel_pure, simulateQ_pure, StateT.run_pure, pure_bind]
    exact hf b s₁ t s₂ used le_rfl (Nat.le_add_right _ _) hRel
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hQb
    rcases q with uq | gq
    · rw [runWithFuel_query_inl_bind, simulateQ_bind, StateT.run_bind,
        simulateQ_embedUnifTo_stateT, bind_assoc]
      simp only [simulateQ_query_bind, StateT.run_bind, monadLift_self, bind_assoc, pure_bind]
      refine evalDistEq_bind_right_of_mem_support _ fun u _ =>
        ih u used fuel hCap (by simpa only [show isGameQuery (ι := ι) (.inl uq) = false from rfl,
          Bool.false_eq_true, ↓reduceIte] using hQb.2 u) s₁ t s₂ hRel hf
    · rcases hQb with ⟨hFl | hPos, hK⟩
      · simp [isGameQuery] at hFl
      · obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
        rw [runWithFuel_query_inr_bind, simulateQ_bind, StateT.run_bind, bind_assoc]
        simp only [simulateQ_query_bind, StateT.run_bind, bind_assoc]
        exact hStep used gq s₁ t s₂ (by omega) hRel _ _ fun out s₁' t' s₂' hRel' =>
          ih out (used + 1) f (by omega)
            (by simpa only [show isGameQuery (ι := ι) (.inr gq) = true from rfl,
              ↓reduceIte, Nat.succ_sub_one] using hK out)
            s₁' t' s₂' hRel' fun b a c d u' hlo hhi hr => hf b a c d u' (by omega) (by omega) hr

/-- Stateless projected relational simulation soundness for `runWithFuel`. -/
theorem evalDistEq_simulateQ_runWithFuel_rel {ι ιC : Type} {C : OracleSpec.{0, 0} ιC}
    {spec : OracleSpec.{0, 0} ι} {σ₁ σ₂ : Type}
    (P : Primitives) (cImpl : QueryImpl C ProbComp) (proj : σ₂ → σ₁)
    (step : (q : ι) → σ₁ → OracleComp (PrimBaseSpec + C) (spec.Range q × σ₁))
    (target : QueryImpl spec (StateT σ₂ ProbComp)) (Inv : ℕ → σ₂ → Prop) (limit : ℕ)
    (hStep : ∀ used q s₂, used < limit → Inv used s₂ →
      simulateQ (primBaseImpl P + cImpl) (step q (proj s₂)) =ᵈ
        (fun p => (p.1, proj p.2)) <$> (target q).run s₂)
    (hPres : ∀ used q s₂, Inv used s₂ → ∀ p ∈ support ((target q).run s₂), Inv (used + 1) p.2)
    (oa : OracleComp (unifSpec + spec) Bool) (used fuel : ℕ) (hSum : used + fuel ≤ limit)
    (hQb : oa.IsQueryBoundP (fun q => isGameQuery q = true) fuel) (s₀ : σ₂) (hInv₀ : Inv used s₀) :
    simulateQ (primBaseImpl P + cImpl) (runWithFuel step oa (proj s₀) fuel) =ᵈ
      (fun p => (p.1, proj p.2)) <$>
        (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT σ₂ ProbComp) + target)
          oa).run s₀ := by
  induction oa using OracleComp.inductionOn generalizing used fuel s₀ with
  | pure _ => simp [runWithFuel_pure]
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at hQb
    rcases q with uq | gq
    · rw [runWithFuel_query_inl_bind, simulateQ_bind, simulateQ_embedUnifTo]
      simp only [simulateQ_query_bind, StateT.run_bind, monadLift_self]
      exact evalDistEq_bind_right_of_mem_support _ fun u _ =>
        ih u used fuel hSum (by simpa only [show isGameQuery (ι := ι) (.inl uq) = false from rfl,
          Bool.false_eq_true, ↓reduceIte] using hQb.2 u) s₀ hInv₀
    · rcases hQb with ⟨hFl | hPos, hK⟩
      · simp [isGameQuery] at hFl
      · obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
        rw [runWithFuel_query_inr_bind, simulateQ_bind]; simp only [simulateQ_query_bind, StateT.run_bind, map_bind]
        refine ((hStep used gq s₀ (by omega) hInv₀).bind_left _).trans ?_
        rw [bind_map_left]
        exact evalDistEq_bind_right_of_mem_support _ fun p hp =>
          ih p.1 (used + 1) f (by omega) (by simpa only [show isGameQuery (ι := ι) (.inr gq) = true from rfl,
            ↓reduceIte, Nat.succ_sub_one] using hK p.1) p.2 (hPres used gq s₀ hInv₀ p hp)

abbrev hndlPrecompWith {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type} (S : Setup)
    (updK : KemKeysFn S → KemKeysFn S)
    (encPrim : KemKeysFn S → PairVecFn S Bytes → Fin (S.N_spk_tot * S.N_send_tot) →
      OracleComp (PrimBaseSpec + C) (Option (Bytes × Bytes)))
    (cont : KemKeysFn S → EkVecFn S → EkVecFn S → PairVecFn S (Option (Bytes × Bytes)) →
      PairVecFn S Bytes → OracleComp (PrimBaseSpec + C) α) : OracleComp (PrimBaseSpec + C) α :=
  mapFinPrim S.N_spk_tot (fun _ => sampleKemKeyGenPrim (C := C)) >>= fun kemKeysBase =>
  embedUnifTo (sampleFinVec S.N_send_tot sampleScalar32) >>= fun ekSks =>
  mapFinPrim S.N_send_tot (fun s => primChalQ (.x25519Base (ekSks s))) >>= fun ekPks =>
  embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32) >>= fun kemCoins =>
  mapFinPrim (S.N_spk_tot * S.N_send_tot) (encPrim (updK kemKeysBase) kemCoins) >>= fun kemEncs =>
  embedUnifTo (sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32) >>= fun randSs =>
  cont (updK kemKeysBase) ekSks ekPks kemEncs randSs

/-- Shared query-budget bound for HNDL precomputation + `runWithFuel` + cleanliness reduction bodies. -/
theorem hndlRedShell_bounded {ι : Type} {C : OracleSpec.{0, 0} ι} {σ : Type}
    (S : Setup) (b : QueryBudget) (A : KeyIndAdversary S) (updK : KemKeysFn S → KemKeysFn S)
    (mkEnc : KemKeysFn S → PairVecFn S Bytes → Fin (S.N_spk_tot * S.N_send_tot) →
      OracleComp (PrimBaseSpec + C) (Option (Bytes × Bytes)))
    (hEncB : ∀ kk kc idx, IsPrimRightBounded (mkEnc kk kc idx) 1 0)
    (stepOf : KemKeysFn S → EkVecFn S → EkVecFn S → PairVecFn S (Option (Bytes × Bytes)) →
      PairVecFn S Bytes → (q : KeyIndQuery S) → σ → OracleComp (PrimBaseSpec + C) (KeyIndResponse × σ))
    (hStepB : ∀ kk ek ep ke rs q s, IsPrimRightBounded (stepOf kk ek ep ke rs q s) (hndlStepPrimBudget S b) 1)
    (initSt : Bool → σ) (baseOf : σ → KeyIndState S) :
    IsPrimRightBounded
      (hndlPrecompWith S updK mkEnc fun kemKeys ekSks ekPks kemEncs randSs =>
        if hasBadPrecompTable S kemKeys ekPks kemEncs then embedUnifTo ($ᵗ Bool)
        else
          embedUnifTo ($ᵗ Bool) >>= fun secb =>
          runWithFuel (stepOf kemKeys ekSks ekPks kemEncs randSs) A.run (initSt secb) b.q_total >>= fun (b', st) =>
          allTestedCleanHndlPrim (baseOf st) >>= fun clean =>
          if !clean then embedUnifTo ($ᵗ Bool) else pure (b' == secb))
      (hndlRedPrimBudget S b) b.q_total := by
  let B := (b.q_total + 1) * hndlStepPrimBudget S b
  have h1 := (mapFinPrim_bounded (C := C) S.N_spk_tot (fun _ => sampleKemKeyGenPrim) 1 0
    (fun _ => sampleKemKeyGenPrim_bounded)).mono (Nat.le_of_eq (Nat.mul_one _)) (Nat.le_of_eq (Nat.mul_zero _))
  refine (h1.bind (p₂ := S.N_send_tot + S.N_spk_tot * S.N_send_tot + B) (r₂ := b.q_total) fun kemKeysBase =>
    ((IsPrimRightBounded.embedUnif _).bind (p₂ := S.N_send_tot + S.N_spk_tot * S.N_send_tot + B) (r₂ := b.q_total) fun ekSks =>
    (((mapFinPrim_bounded S.N_send_tot (fun s => primChalQ (.x25519Base (ekSks s))) 1 0
        (fun _ => IsPrimRightBounded.primQ _)).mono (Nat.le_of_eq (Nat.mul_one _)) (Nat.le_of_eq (Nat.mul_zero _))).bind
      (p₂ := S.N_spk_tot * S.N_send_tot + B) (r₂ := b.q_total) fun ekPks =>
    ((IsPrimRightBounded.embedUnif _).bind (p₂ := S.N_spk_tot * S.N_send_tot + B) (r₂ := b.q_total) fun kemCoins =>
    (((mapFinPrim_bounded (S.N_spk_tot * S.N_send_tot) (mkEnc (updK kemKeysBase) kemCoins) 1 0
        (hEncB (updK kemKeysBase) kemCoins)).mono (Nat.le_of_eq (Nat.mul_one _)) (Nat.le_of_eq (Nat.mul_zero _))).bind
      (p₂ := B) (r₂ := b.q_total) fun kemEncs =>
    ((IsPrimRightBounded.embedUnif _).bind (p₂ := B) (r₂ := b.q_total) fun randSs =>
      IsPrimRightBounded.ite _ (fun _ => (IsPrimRightBounded.embedUnif ($ᵗ Bool)).mono (Nat.zero_le _) (Nat.zero_le _))
        fun _ => ((IsPrimRightBounded.embedUnif ($ᵗ Bool)).bind (p₂ := B) (r₂ := b.q_total) fun secb =>
          ((runWithFuel_bounded _ (hndlStepPrimBudget S b) 1
            (hStepB (updK kemKeysBase) ekSks ekPks kemEncs randSs) A.run (initSt secb) b.q_total).bind
            (p₂ := 4 * S.N_sess_tot) (r₂ := 0) fun res =>
            ((allTestedCleanHndlPrim_bounded (baseOf res.2)).bind (p₂ := 0) (r₂ := 0) fun _ =>
              IsPrimRightBounded.ite _ (fun _ => IsPrimRightBounded.embedUnif ($ᵗ Bool))
                (fun _ => IsPrimRightBounded.pure _)).mono (by omega) (by omega)).mono
            (by have h4 : 4 * S.N_sess_tot ≤ hndlStepPrimBudget S b := by bound_solve [hndlStepPrimBudget]
                have hm : (b.q_total + 1) * hndlStepPrimBudget S b =
                    b.q_total * hndlStepPrimBudget S b + hndlStepPrimBudget S b := by nat_ring
                dsimp only [B]; omega)
            (by rw [Nat.mul_one]; omega)).mono (by omega) (by omega)).mono
      (by omega) (by omega)).mono (by omega) (by omega)).mono
      (by omega) (by omega)).mono (by omega) (by omega)).mono
      (by omega) (by omega)).mono (by dsimp only [B]; bound_solve [hndlRedPrimBudget, hndlStepPrimBudget]) (by omega)

/-- Shared simulation of the 6-step HNDL precomputation prefix (stateless challenger). -/
theorem simulateQ_hndlPrecomp_bind {ι : Type} {C : OracleSpec.{0, 0} ι} {α : Type}
    (S : Setup) (P : Primitives) (cImpl : QueryImpl C ProbComp) (updK : KemKeysFn S → KemKeysFn S)
    (encPrim : KemKeysFn S → PairVecFn S Bytes → Fin (S.N_spk_tot * S.N_send_tot) →
      OracleComp (PrimBaseSpec + C) (Option (Bytes × Bytes)))
    (encPure : KemKeysFn S → PairVecFn S Bytes → PairVecFn S (Option (Bytes × Bytes)))
    (hEnc : ∀ kk kc idx, SimPure P (encPrim kk kc idx) (encPure kk kc idx))
    (cont : KemKeysFn S → EkVecFn S → EkVecFn S → PairVecFn S (Option (Bytes × Bytes)) →
      PairVecFn S Bytes → OracleComp (PrimBaseSpec + C) α) :
    simulateQ (primBaseImpl P + cImpl) (hndlPrecompWith S updK encPrim cont) =
    (sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeysBase =>
     sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
     sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
     sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSs =>
     simulateQ (primBaseImpl P + cImpl)
       (cont (updK kemKeysBase) ekSks (fun s => P.x25519Base (ekSks s))
         (encPure (updK kemKeysBase) kemCoins) randSs)) := by
  rw [simulateQ_bind, (mapFinPrim_simProb_const P S.N_spk_tot _ _ (sampleKemKeyGenPrim_simProb P)).1 cImpl]
  refine bind_congr fun kemKeysBase => ?_; rw [simulateQ_bind, simulateQ_embedUnifTo]
  refine bind_congr fun ekSks => ?_
  rw [simulateQ_bind, (mapFinPrim_simPure P S.N_send_tot _ (fun s => P.x25519Base (ekSks s))
      (fun _ => SimPure.primQ P _)).1 cImpl, pure_bind, simulateQ_bind, simulateQ_embedUnifTo]
  refine bind_congr fun kemCoins => ?_
  rw [simulateQ_bind, (mapFinPrim_simPure P _ _ _ (hEnc (updK kemKeysBase) kemCoins)).1 cImpl,
    pure_bind, simulateQ_bind, simulateQ_embedUnifTo]

/-- Shared simulation of the 6-step HNDL precomputation prefix (stateful `StateT τ` challenger). -/
theorem simulateQ_hndlPrecomp_stateT_bind {ι : Type} {C : OracleSpec.{0, 0} ι} {τ α : Type}
    (S : Setup) (P : Primitives) (cImpl : QueryImpl C (StateT τ ProbComp)) (t₀ : τ)
    (updK : KemKeysFn S → KemKeysFn S)
    (encPrim : KemKeysFn S → PairVecFn S Bytes → Fin (S.N_spk_tot * S.N_send_tot) →
      OracleComp (PrimBaseSpec + C) (Option (Bytes × Bytes)))
    (encPure : KemKeysFn S → PairVecFn S Bytes → PairVecFn S (Option (Bytes × Bytes)))
    (hEnc : ∀ kk kc idx, SimPure P (encPrim kk kc idx) (encPure kk kc idx))
    (cont : KemKeysFn S → EkVecFn S → EkVecFn S → PairVecFn S (Option (Bytes × Bytes)) →
      PairVecFn S Bytes → OracleComp (PrimBaseSpec + C) α) :
    Prod.fst <$> (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl)
      (hndlPrecompWith S updK encPrim cont)).run t₀ =
    (sampleFinVec S.N_spk_tot (sampleKemKeyGen P) >>= fun kemKeysBase =>
     sampleFinVec S.N_send_tot sampleScalar32 >>= fun ekSks =>
     sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleCoins32 >>= fun kemCoins =>
     sampleFinVec (S.N_spk_tot * S.N_send_tot) sampleBytes32 >>= fun randSs =>
     Prod.fst <$> (simulateQ ((primBaseImpl P).liftTarget (StateT τ ProbComp) + cImpl)
       (cont (updK kemKeysBase) ekSks (fun s => P.x25519Base (ekSks s))
         (encPure (updK kemKeysBase) kemCoins) randSs)).run t₀) := by
  simp only [simulateQ_bind, StateT.run_bind]
  rw [(mapFinPrim_simProb_const P S.N_spk_tot _ _ (sampleKemKeyGenPrim_simProb P)).2 _ _ t₀]
  simp only [map_bind, bind_assoc, pure_bind, simulateQ_embedUnifTo_stateT]
  refine bind_congr fun kemKeysBase => bind_congr fun ekSks => ?_
  rw [(mapFinPrim_simPure P S.N_send_tot _ (fun s => P.x25519Base (ekSks s))
      (fun _ => SimPure.primQ P _)).2 _ _ _, pure_bind]
  refine bind_congr fun kemCoins => ?_
  rw [(mapFinPrim_simPure P _ _ _ (hEnc (updK kemKeysBase) kemCoins)).2 _ _ _, pure_bind]

end Computational.Proofs.Hndl.Pqxdh.PrimSimBase
