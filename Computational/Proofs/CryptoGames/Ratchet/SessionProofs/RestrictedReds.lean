/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.ACD19.Ratchet.LibsignalSim
public import Computational.Proofs.CryptoGames.SM.BlankedPrivRed -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.ReductionsQueries -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.Ratchet.LibsignalShortDefs
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
public import LibsignalBinary.Specifications.CryptoGames.AEAD.LibsignalAead
public import LibsignalBinary.Specifications.CryptoGames.AEAD.CBCDecDefs
import LibsignalBinary.UntrustedSpecs.Crypto.AeadCbc
public import LibsignalBinary.UntrustedSpecs.Crypto.AeadCbcDefs
public import Computational.Proofs.CryptoGames.FSAEAD.PubProofDefs

/-!
# Restricted-reduction query invariants (`auth_restricted` and `priv_restricted`)

**Checked by Lean.** Proves that `Thm1.challSim` and `ThmB.privRedB` preserve guarded query
invariants, and that the FS-AEAD reductions `redFSAuth`, `redFSPriv`, and `redFSPrivCoin` satisfy
`FSAEAD.EqualPubChallenges`, `FSAEAD.AllQueriesInOneADClass`, and guarded short-wire bounds.
-/

public section

open OracleComp OracleSpec ENNReal

namespace CryptoGames.LibsignalSM.Proofs.RestrictedReds

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

open Ratchet LibsignalInst LibsignalSession HMAC HKDF CBC LibsignalAead SM SM.Construction
  SM.Engine CKA AEADScheme MACScheme WireAEAD FSAEAD GuardedSafe

/-! ## `SafePost` and `SafeS` combinators -/

section SafePost

variable {ι ι' : Type} {spec : OracleSpec.{0, 0} ι} {spec' : OracleSpec.{0, 0} ι'}
  {Q : ι → Prop} {σ α β : Type}

/-- `SafePost Q P oa` states that `oa` makes no queries satisfying `Q` and every pure return
value satisfies `P`. -/
inductive SafePost (Q : ι → Prop) {α : Type} (P : α → Prop) : OracleComp spec α → Prop
  | pure {x : α} (h : P x) : SafePost Q P (pure x)
  | query_bind {t : ι} {mx : spec.Range t → OracleComp spec α}
      (hQt : ¬ Q t) (h : ∀ u, SafePost Q P (mx u)) :
      SafePost Q P (liftM (OracleSpec.query t) >>= mx)

theorem SafePost.toGuarded {P : α → Prop} {oa : OracleComp spec α} (h : SafePost Q P oa) :
    GuardedSafePost (fun _ _ => True) Q P oa := by
  induction h with
  | pure h => exact .pure h
  | query_bind hQt _ ih => exact .query_bind hQt fun u _ => ih u

theorem SafePost.ofGuarded {P : α → Prop} {oa : OracleComp spec α}
    (h : GuardedSafePost (fun _ _ => True) Q P oa) : SafePost Q P oa := by
  induction h with
  | pure h => exact .pure h
  | query_bind hQt _ ih => exact .query_bind hQt fun u => ih u trivial

theorem SafePost.to_isQueryBoundP [DecidablePred Q] {P : α → Prop} {oa : OracleComp spec α}
    (h : SafePost Q P oa) : IsQueryBoundP oa Q 0 := by
  induction h with
  | pure _ => trivial
  | @query_bind t mx hQt _ ih =>
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl hQt, fun u => by simpa [hQt] using ih u⟩

theorem SafePost.of_isQueryBoundP [DecidablePred Q] {oa : OracleComp spec α}
    (h : IsQueryBoundP oa Q 0) : SafePost Q (fun _ => True) oa :=
  SafePost.ofGuarded (GuardedSafePost.of_isQueryBoundP h)

theorem SafePost.true_of_false (oa : OracleComp spec α) :
    SafePost (fun _ => False) (fun _ => True) oa :=
  SafePost.ofGuarded (GuardedSafePost.true_of_false oa)

theorem SafePost.bind {P : α → Prop} {R : β → Prop} {oa : OracleComp spec α}
    {ob : α → OracleComp spec β} (hoa : SafePost Q P oa)
    (hob : ∀ a, P a → SafePost Q R (ob a)) : SafePost Q R (oa >>= ob) :=
  SafePost.ofGuarded (hoa.toGuarded.bind fun a ha => (hob a ha).toGuarded)

theorem SafePost.mono {P R : α → Prop} {oa : OracleComp spec α}
    (hoa : SafePost Q P oa) (hPR : ∀ a, P a → R a) : SafePost Q R oa :=
  SafePost.ofGuarded (hoa.toGuarded.mono hPR)

theorem SafePost.map {P : α → Prop} {R : β → Prop} (f : α → β) {oa : OracleComp spec α}
    (hoa : SafePost Q P oa) (hf : ∀ a, P a → R (f a)) : SafePost Q R (f <$> oa) :=
  SafePost.ofGuarded (hoa.toGuarded.map f hf)

theorem SafePost.query {t : spec.Domain} (hQt : ¬ Q t) :
    SafePost Q (fun _ => True) (query (spec := spec) t : OracleComp spec (spec.Range t)) :=
  SafePost.ofGuarded (GuardedSafePost.query (RespOk := fun _ _ => True) hQt)

theorem SafePost.liftComp_unif {τ : Type} {tspec : OracleSpec.{0, 0} τ}
    {Q : (unifSpec + tspec).Domain → Prop} (hQu : ∀ u, ¬ Q (.inl u)) (mx : ProbComp α) :
    SafePost Q (fun _ => True) (liftM mx : OracleComp (unifSpec + tspec) α) :=
  SafePost.ofGuarded (GuardedSafePost.liftComp_unif (RespOk' := fun _ _ => True) hQu mx)

/-- `SafeS Q I P x` states that from any state satisfying `I`, running `x` makes no `Q`-queries
and every `(a, s')` returned satisfies `P a s'`. -/
@[expose] def SafeS (Q : ι → Prop) {σ α : Type} (I : σ → Prop) (P : α → σ → Prop)
    (x : StateT σ (OracleComp spec) α) : Prop :=
  ∀ s, I s → SafePost Q (fun r => P r.1 r.2) (x.run s)

theorem safeS_toGuarded {I : σ → Prop} {P : α → σ → Prop} {x : StateT σ (OracleComp spec) α}
    (hx : SafeS Q I P x) : GuardedSafeS (fun _ _ => True) Q I P x :=
  fun s hs => (hx s hs).toGuarded

theorem safeS_ofGuarded {I : σ → Prop} {P : α → σ → Prop} {x : StateT σ (OracleComp spec) α}
    (hx : GuardedSafeS (fun _ _ => True) Q I P x) : SafeS Q I P x :=
  fun s hs => SafePost.ofGuarded (hx s hs)

theorem safeS_pure_true {I : σ → Prop} (a : α) :
    SafeS (spec := spec) Q I (fun _ s => I s) (pure a) :=
  safeS_ofGuarded (guardedSafeS_pure_true a)

theorem safeS_bind_true {I : σ → Prop} {R : β → σ → Prop}
    {x : StateT σ (OracleComp spec) α} {f : α → StateT σ (OracleComp spec) β}
    (hx : SafeS Q I (fun _ s => I s) x) (hf : ∀ a, SafeS Q I R (f a)) : SafeS Q I R (x >>= f) :=
  safeS_ofGuarded (guardedSafeS_bind_true (safeS_toGuarded hx) fun a => safeS_toGuarded (hf a))

theorem safeS_bind_and {I : σ → Prop} {C : α → Prop} {R : β → σ → Prop}
    {x : StateT σ (OracleComp spec) α} {f : α → StateT σ (OracleComp spec) β}
    (hx : SafeS Q I (fun a s => C a ∧ I s) x) (hf : ∀ a, C a → SafeS Q I R (f a)) :
    SafeS Q I R (x >>= f) :=
  safeS_ofGuarded
    (guardedSafeS_bind_and (safeS_toGuarded hx) fun a ha => safeS_toGuarded (hf a ha))

theorem safeS_get_bind {I : σ → Prop} {R : α → σ → Prop}
    {f : σ → StateT σ (OracleComp spec) α} (hf : ∀ s, I s → SafeS Q I R (f s)) :
    SafeS Q I R (get >>= f) :=
  safeS_ofGuarded (guardedSafeS_get_bind fun s hs => safeS_toGuarded (hf s hs))

theorem safeS_set_true {I : σ → Prop} (s' : σ) (h : ∀ s, I s → I s') :
    SafeS (spec := spec) Q I (fun _ s => I s) (set s') :=
  safeS_ofGuarded (guardedSafeS_set_true s' h)

theorem safeS_modify_true {I : σ → Prop} (g : σ → σ) (h : ∀ s, I s → I (g s)) :
    SafeS (spec := spec) Q I (fun _ s => I s) (modify g) :=
  safeS_ofGuarded (guardedSafeS_modify_true g h)

theorem safeS_lift_query {I : σ → Prop} {t : spec.Domain} (hQt : ¬ Q t) :
    SafeS Q I (fun _ s => I s)
      (StateT.lift (query (spec := spec) t : OracleComp spec (spec.Range t))) :=
  safeS_ofGuarded (guardedSafeS_lift_true (SafePost.query hQt).toGuarded)

theorem safeS_bind_query {I : σ → Prop} {R : β → σ → Prop}
    {t : spec.Domain} {f : spec.Range t → StateT σ (OracleComp spec) β}
    (hQt : ¬ Q t) (hf : ∀ a, SafeS Q I R (f a)) :
    SafeS Q I R
      (StateT.lift (query (spec := spec) t : OracleComp spec (spec.Range t)) >>= f) :=
  safeS_bind_true (safeS_lift_query hQt) hf

theorem SafePost.simulateQ_run
    {p : ι → Prop} {Q : ι' → Prop} {I : σ → Prop}
    {impl : QueryImpl spec (StateT σ (OracleComp spec'))} {oa : OracleComp spec α}
    (hoa : SafePost p (fun _ => True) oa)
    (hstep : ∀ t, ¬ p t → SafeS Q I (fun _ s => I s) (impl t)) {s : σ} (hs : I s) :
    SafePost Q (fun r => I r.2) ((simulateQ impl oa).run s) :=
  SafePost.ofGuarded (GuardedSafePost.simulateQ_run hoa.toGuarded
    (fun t ht s' hs' => ((hstep t ht) s' hs').toGuarded.mono fun _ h => ⟨trivial, h⟩) hs)

end SafePost

/-! ## Shared `GuardedSafePost` preservation for `challSim` and `privRedB` -/

section SimPreservation

variable {St Msg Coins C Pub : Type} [DecidableEq Msg] [DecidableEq C]

private theorem guardedSafeS_ret_or_set {ι σ α : Type} {spec : OracleSpec.{0, 0} ι}
    {RespOk : (t : ι) → spec.Range t → Prop} {Q : ι → Prop} {P : α → Prop}
    (a : α) (ha : P a) (s' : σ) :
    GuardedSafeS (spec := spec) RespOk Q (fun _ => True) (fun x _ => P x ∧ True)
      ((set s' : StateT σ (OracleComp spec) PUnit) >>= fun _ => pure a) :=
  guardedSafeS_bind_true (guardedSafeS_set_true s' fun _ _ => trivial) fun _ =>
    guardedSafeS_pure a fun _ _ => ⟨ha, trivial⟩

/-- Common query-preservation obligations for the non-challenge arms of `Thm1`/`ThmB` simulators. -/
structure SimBaseHyp
    (RespOk : (t : (unifSpec + SM.spec St Msg Coins C).Domain) →
      (unifSpec + SM.spec St Msg Coins C).Range t → Prop)
    (p Q : (unifSpec + SM.spec St Msg Coins C).Domain → Prop) : Prop where
  hQu : ∀ u, ¬ Q (.inl u)
  hRt : ∀ P m r, ¬ p (.inr (.inl (.inl (.inl (.inl (P, m, r)))))) →
    ¬ Q (.inr (.inl (.inl (.inl (.inl (P, m, r))))))
  hRd : ∀ P c, ¬ p (.inr (.inl (.inl (.inr (P, c))))) → ¬ Q (.inr (.inl (.inl (.inr (P, c)))))
  hRi : ∀ P c, ¬ p (.inr (.inl (.inr (P, c)))) → ¬ Q (.inr (.inl (.inr (P, c))))
  hRk : ∀ P, ¬ p (.inr (.inr P)) → ¬ Q (.inr (.inr P))
  hRnone : ∀ P m₀ m₁ r, RespOk (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) none
  hRd_ok : ∀ P c r, RespOk (.inr (.inl (.inl (.inr (P, c))))) r
  hRi_ok : ∀ P c r, RespOk (.inr (.inl (.inr (P, c)))) r
  hRk_ok : ∀ P r, RespOk (.inr (.inr P)) r

private theorem guardedSafePost_simCore
    {RespOk : (t : (unifSpec + SM.spec St Msg Coins C).Domain) →
      (unifSpec + SM.spec St Msg Coins C).Range t → Prop}
    {p Q : (unifSpec + SM.spec St Msg Coins C).Domain → Prop}
    (Δ qep : ℕ) (A : SM.Adversary St Msg Coins C)
    (hA : GuardedSafePost RespOk p (fun _ => True) A)
    (hb : SimBaseHyp RespOk p Q)
    (challImpl : QueryImpl ((Party × Msg × Msg × Option Coins) →ₒ Option C)
      (StateT (Thm1.Mirror Msg C) (SM.AdversaryComp St Msg Coins C)))
    (hChall : ∀ q, ¬ p (.inr (.inl (.inl (.inl (.inr q))))) →
      GuardedSafeS RespOk Q (fun _ => True)
        (fun a _ => RespOk (.inr (.inl (.inl (.inl (.inr q))))) a ∧ True) (challImpl q))
    (post : Bool × Bool → Bool) :
    GuardedSafePost RespOk Q (fun _ => True) (do
      let b ← (liftM ($ᵗ Bool : ProbComp Bool) : SM.AdversaryComp St Msg Coins C Bool)
      let i₁ := Thm1.simTransmit (St := St) (Msg := Msg) (Coins := Coins) (C := C) Δ qep
      let i₃ := Thm1.simDeliver (St := St) (Msg := Msg) (Coins := Coins) (C := C)
      let i₄ := Thm1.simInject (St := St) (Msg := Msg) (Coins := Coins) (C := C)
      let i₅ := Thm1.simCorr (St := St) (Msg := Msg) (Coins := Coins) (C := C)
      let impl := HAdd.hAdd (Thm1.simCoins (St := St) (Msg := Msg) (Coins := Coins) (C := C))
        (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd i₁ challImpl) i₃) i₄) i₅)
      let b' ← (simulateQ impl A).run' ({ st := fun _ => (), b } : Thm1.Mirror Msg C)
      return post (b, b')) := by
  refine (GuardedSafePost.liftComp_unif hb.hQu ($ᵗ Bool)).bind fun b _ => ?_
  dsimp only; rw [StateT.run'_eq]
  refine ((GuardedSafePost.simulateQ_run (I := fun _ => True) hA ?_ trivial).map
    (P := fun _ => True) (R := fun _ => True) Prod.fst fun _ _ => trivial).bind
    fun _ _ => GuardedSafePost.pure (P := fun _ => True) trivial
  rintro (u | ((((⟨P, m, r⟩ | q) | ⟨P, c⟩) | ⟨P, c⟩) | P)) ho
  · exact guardedSafeS_lift_query (hb.hQu u)
  · change GuardedSafeS _ _ _ _ (Thm1.simTransmit (St := St) Δ qep (P, m, r))
    unfold Thm1.simTransmit SM.transmitQuery
    refine guardedSafeS_get_bind fun s _ =>
      guardedSafeS_bind_query (hb.hRt P m r ho) fun res hres => ?_
    cases res <;> cases s.epMgmt Δ qep P r.isSome
    all_goals first
      | exact guardedSafeS_pure _ fun _ _ => ⟨hres, trivial⟩
      | exact guardedSafeS_ret_or_set _ hres _
  · exact hChall q ho
  · change GuardedSafeS _ _ _ _ (Thm1.simDeliver (St := St) (Coins := Coins) (P, c))
    unfold Thm1.simDeliver SM.deliverQuery
    refine guardedSafeS_get_bind fun s _ =>
      guardedSafeS_bind_query (hb.hRd P c ho) fun res _ => ?_
    rcases res with _ | rr
    · exact guardedSafeS_pure none fun _ _ => ⟨hb.hRd_ok P c _, trivial⟩
    · cases rr <;> cases s.inTransit P.other c
      all_goals first
        | exact guardedSafeS_pure _ fun _ _ => ⟨hb.hRd_ok P c _, trivial⟩
        | exact guardedSafeS_ret_or_set _ (hb.hRd_ok P c _) _
  · change GuardedSafeS _ _ _ _ (Thm1.simInject (St := St) (Coins := Coins) (P, c))
    unfold Thm1.simInject SM.injectQuery
    refine guardedSafeS_get_bind fun _ _ =>
      guardedSafeS_bind_query (hb.hRi P c ho) fun res _ => ?_
    rcases res with _ | rr
    · exact guardedSafeS_pure none fun _ _ => ⟨hb.hRi_ok P c _, trivial⟩
    · cases rr
      · exact guardedSafeS_pure _ fun _ _ => ⟨hb.hRi_ok P c _, trivial⟩
      · exact guardedSafeS_ret_or_set _ (hb.hRi_ok P c _) _
  · change GuardedSafeS _ _ _ _ (Thm1.simCorr (St := St) (Msg := Msg) (Coins := Coins) (C := C) P)
    unfold Thm1.simCorr SM.corrQuery
    refine guardedSafeS_get_bind fun _ _ =>
      guardedSafeS_bind_query (hb.hRk P ho) fun res _ => ?_
    cases res <;> simp only [Option.isSome, Bool.false_eq_true, ↓reduceIte]
    · exact guardedSafeS_pure _ fun _ _ => ⟨hb.hRk_ok P _, trivial⟩
    · exact guardedSafeS_ret_or_set _ (hb.hRk_ok P _) _

private theorem guardedSafeS_challOpt
    {RespOk : (t : (unifSpec + SM.spec St Msg Coins C).Domain) →
      (unifSpec + SM.spec St Msg Coins C).Range t → Prop}
    {Q : (unifSpec + SM.spec St Msg Coins C).Domain → Prop}
    {hR : Option C → Prop} {s' : C → Thm1.Mirror Msg C} {res : Option C}
    (hnone : hR none) (hsome : ∀ c, res = some c → hR (some c)) :
    GuardedSafeS RespOk Q (fun _ => True) (fun a _ => hR a ∧ True)
      (match res with
       | none => pure none
       | some c => (set (s' c) : StateT (Thm1.Mirror Msg C) (SM.AdversaryComp St Msg Coins C) PUnit)
           >>= fun _ => pure (some c)) := by
  rcases res with _ | c
  · exact guardedSafeS_pure none fun _ _ => ⟨hnone, trivial⟩
  · exact guardedSafeS_ret_or_set (some c) (hsome c rfl) (s' c)

/-- Generic `GuardedSafePost` preservation across `Thm1.challSim`. -/
theorem guardedSafePost_challSim_gen
    {RespOk : (t : (unifSpec + SM.spec St Msg Coins C).Domain) →
      (unifSpec + SM.spec St Msg Coins C).Range t → Prop}
    {p Q : (unifSpec + SM.spec St Msg Coins C).Domain → Prop}
    (Δ qep : ℕ) (A : SM.Adversary St Msg Coins C)
    (hA : GuardedSafePost RespOk p (fun _ => True) A)
    (hb : SimBaseHyp RespOk p Q)
    (hRc : ∀ P m₀ m₁ r (b : Bool),
      ¬ p (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) →
      ¬ Q (.inr (.inl (.inl (.inl (.inl (P, if b then m₁ else m₀, r)))))))
    (hRcs : ∀ P m₀ m₁ r (b : Bool) c,
      RespOk (.inr (.inl (.inl (.inl (.inl (P, if b then m₁ else m₀, r)))))) (some c) →
      RespOk (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) (some c)) :
    GuardedSafePost RespOk Q (fun _ => True) (Thm1.challSim Δ qep A) := by
  have h := guardedSafePost_simCore Δ qep A hA hb
    (Thm1.simChall Δ qep (fun _ => none) none) ?_ Prod.snd
  · simpa only [Thm1.challSim, Thm1.simRun, Thm1.simImpl, Thm1.simOracles, bind_assoc,
      pure_bind] using h
  · rintro ⟨P, m₀, m₁, r⟩ ho
    unfold Thm1.simChall Thm1.simSend SM.transmitQuery
    refine guardedSafeS_get_bind fun s _ => ?_
    rcases s.epMgmt Δ qep P r.isSome with _ | s₁
    · exact guardedSafeS_pure none fun _ _ => ⟨hb.hRnone P m₀ m₁ r, trivial⟩
    · dsimp only; cases s₁.safeCh Δ P
      · exact guardedSafeS_pure none fun _ _ => ⟨hb.hRnone P m₀ m₁ r, trivial⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact guardedSafeS_bind_query (hRc P m₀ m₁ r s.b ho) fun _ hres =>
          guardedSafeS_challOpt (hb.hRnone P m₀ m₁ r) fun c hc =>
            hRcs P m₀ m₁ r s.b c (hc ▸ hres)

/-- Generic `GuardedSafePost` preservation across `ThmB.privRedB`. -/
theorem guardedSafePost_privRedB_gen
    {RespOk : (t : (unifSpec + SM.spec St Msg Coins C).Domain) →
      (unifSpec + SM.spec St Msg Coins C).Range t → Prop}
    {p Q : (unifSpec + SM.spec St Msg Coins C).Domain → Prop}
    (Δ qep i : ℕ) (blank : Msg → Msg) (A : SM.Adversary St Msg Coins C)
    (hA : GuardedSafePost RespOk p (fun _ => True) A)
    (hb : SimBaseHyp RespOk p Q)
    (hRc_eq : ∀ P m₀ m₁ r (b : Bool),
      ¬ p (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) →
      let mb := if b then m₁ else m₀
      ¬ Q (.inr (.inl (.inl (.inl (.inr (P, blank mb, mb, r)))))))
    (hRc_ne : ∀ P m₀ m₁ r (b : Bool) (t : ℕ),
      ¬ p (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) →
      let mb := if b then m₁ else m₀
      let msg := (((if t < i then some blank else none).map (· mb)).getD mb)
      ¬ Q (.inr (.inl (.inl (.inl (.inl (P, msg, r)))))))
    (hRcs_eq : ∀ P m₀ m₁ r (b : Bool) c,
      let mb := if b then m₁ else m₀
      RespOk (.inr (.inl (.inl (.inl (.inr (P, blank mb, mb, r)))))) (some c) →
      RespOk (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) (some c))
    (hRcs_ne : ∀ P m₀ m₁ r (b : Bool) (t : ℕ) c,
      let mb := if b then m₁ else m₀
      let msg := (((if t < i then some blank else none).map (· mb)).getD mb)
      RespOk (.inr (.inl (.inl (.inl (.inl (P, msg, r)))))) (some c) →
      RespOk (.inr (.inl (.inl (.inl (.inr (P, m₀, m₁, r)))))) (some c)) :
    GuardedSafePost RespOk Q (fun _ => True) (ThmB.privRedB Δ qep i blank A) := by
  have h := guardedSafePost_simCore Δ qep A hA hb
    (ThmB.simChall Δ qep (fun t => if t < i then some blank else none) (some (i, blank)))
    ?_ (fun p => p.1 == p.2)
  · have h' : ThmB.simImpl (St := St) (Msg := Msg) (Coins := Coins) (C := C) Δ qep
        (fun t => if t < i then some blank else none) (some (i, blank)) =
        HAdd.hAdd (Thm1.simCoins (St := St) (Msg := Msg) (Coins := Coins) (C := C))
          (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (HAdd.hAdd (Thm1.simTransmit (St := St) Δ qep)
            (ThmB.simChall Δ qep (fun t => if t < i then some blank else none) (some (i, blank))))
            Thm1.simDeliver) Thm1.simInject) Thm1.simCorr) := rfl
    simpa only [ThmB.privRedB, ThmB.simRun, h', bind_assoc, pure_bind] using h
  · rintro ⟨P, m₀, m₁, r⟩ ho
    unfold ThmB.simChall ThmB.simSend SM.transmitQuery SM.challQuery
    refine guardedSafeS_get_bind fun s _ => ?_
    rcases s.epMgmt Δ qep P r.isSome with _ | s₁
    · exact guardedSafeS_pure none fun _ _ => ⟨hb.hRnone P m₀ m₁ r, trivial⟩
    · dsimp only; cases s₁.safeCh Δ P
      · exact guardedSafeS_pure none fun _ _ => ⟨hb.hRnone P m₀ m₁ r, trivial⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hti : s₁.epoch P = i <;> simp only [hti, ↓reduceIte]
        · exact guardedSafeS_bind_query (hRc_eq P m₀ m₁ r s.b ho) fun _ hres =>
            guardedSafeS_challOpt (hb.hRnone P m₀ m₁ r) fun c hc =>
              hRcs_eq P m₀ m₁ r s.b c (hc ▸ hres)
        · exact guardedSafeS_bind_query (hRc_ne P m₀ m₁ r s.b (s₁.epoch P) ho) fun _ hres =>
            guardedSafeS_challOpt (hb.hRnone P m₀ m₁ r) fun c hc =>
              hRcs_ne P m₀ m₁ r s.b (s₁.epoch P) c (hc ▸ hres)

variable [DecidableEq Pub]

abbrev QSM (pubOf : Msg → Pub) : (unifSpec + SM.spec St Msg Coins C).Domain → Prop :=
  fun t => SM.unequalPubChall (St := St) (Coins := Coins) (C := C) pubOf t = true

private theorem simBaseHyp_QSM (pubOf : Msg → Pub) :
    SimBaseHyp (fun _ _ => True) (fun _ => False)
      (QSM (St := St) (Coins := Coins) (C := C) pubOf) where
  hQu _ := by simp [QSM, SM.unequalPubChall]
  hRt _ _ _ _ := by simp [QSM, SM.unequalPubChall]
  hRd _ _ _ := by simp [QSM, SM.unequalPubChall]
  hRi _ _ _ := by simp [QSM, SM.unequalPubChall]
  hRk _ _ := by simp [QSM, SM.unequalPubChall]
  hRnone _ _ _ _ := trivial
  hRd_ok _ _ _ := trivial
  hRi_ok _ _ _ := trivial
  hRk_ok _ _ := trivial

theorem challSim_equalPub (Δ qep : ℕ) (pubOf : Msg → Pub) (A : SM.Adversary St Msg Coins C) :
    SM.EqualPubChalls pubOf (Thm1.challSim Δ qep A) :=
  SafePost.to_isQueryBoundP (SafePost.ofGuarded
    (guardedSafePost_challSim_gen Δ qep A (GuardedSafePost.true_of_false A)
      (simBaseHyp_QSM pubOf) (fun _ _ _ _ _ _ => by simp [QSM, SM.unequalPubChall])
      (fun _ _ _ _ _ _ _ => trivial)))

theorem privRedB_equalPub_local (Δ qep i : ℕ) (pubOf : Msg → Pub) (blank : Msg → Msg)
    (hpub : ∀ m, pubOf (blank m) = pubOf m) (A : SM.Adversary St Msg Coins C) :
    SM.EqualPubChalls pubOf (ThmB.privRedB Δ qep i blank A) :=
  SafePost.to_isQueryBoundP (SafePost.ofGuarded
    (guardedSafePost_privRedB_gen Δ qep i blank A (GuardedSafePost.true_of_false A)
      (simBaseHyp_QSM pubOf) (fun _ _ _ _ _ _ => by simp [QSM, SM.unequalPubChall, hpub])
      (fun _ _ _ _ _ _ _ => by simp [QSM, SM.unequalPubChall])
      (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)))

end SimPreservation

/-! ## Unified guarded `redFS` state invariant and query preservation -/

section GuardedRedFS

open ReductionsQueries

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

theorem sendsIn_succ_of_false (P : Party) (t : ℕ) (h : P.sendsIn t = false) :
    P.sendsIn (t + 1) = true := by
  cases P <;> simp [Party.sendsIn] at h ⊢ <;> omega

/-- Virtual party-state invariant restricting external sessions to epochs satisfying `epReq`. -/
structure InvVP' (epReq : ℕ → Prop) (vp : VP Γ T Sig (Option SS) (Option RS)) : Prop where
  vS_ext : vp.id.sendsIn (vp.tcur + 1) = false → vp.vS = some none → epReq vp.tcur
  vR_ext : ∀ t, vp.vR t = some none → epReq t

/-- Virtual party-state invariant restricting external sessions to epoch `tStar`. -/
abbrev InvVP (tStar : ℕ) (vp : VP Γ T Sig (Option SS) (Option RS)) : Prop :=
  InvVP' (· = tStar) vp

/-- Bookkeeping state invariant restricting cached external sessions to `epReq`. -/
def InvFS' (epReq : ℕ → Prop) (s : FSState T Sig K I SS RS E) : Prop :=
  ∀ t Tc σc k, s.cache t = some (Tc, σc, k, true) → epReq t

/-- Bookkeeping state invariant restricting cached external sessions to epoch `tStar`. -/
abbrev InvFS (tStar : ℕ) (s : FSState T Sig K I SS RS E) : Prop :=
  InvFS' (· = tStar) s

structure InvE' (epReq : ℕ → Prop)
    (es : EState (VP Γ T Sig (Option SS) (Option RS)) M (Header T × E)
      (FSState T Sig K I SS RS E)) : Prop where
  vp : ∀ P, InvVP' epReq (es.g.st P)
  fs : InvFS' epReq es.h

abbrev InvE (tStar : ℕ)
    (es : EState (VP Γ T Sig (Option SS) (Option RS)) M (Header T × E)
      (FSState T Sig K I SS RS E)) : Prop :=
  InvE' (· = tStar) es

theorem invFS'_empty (epReq : ℕ → Prop) : InvFS' epReq ({} : FSState T Sig K I SS RS E) := by
  rintro _ _ _ _ ⟨⟩

theorem invFS_empty (tStar : ℕ) : InvFS tStar ({} : FSState T Sig K I SS RS E) :=
  invFS'_empty (· = tStar)

theorem invVP'_true (vp : VP Γ T Sig (Option SS) (Option RS)) : InvVP' (fun _ => True) vp :=
  ⟨fun _ _ => trivial, fun _ _ => trivial⟩

theorem invFS'_true (s : FSState T Sig K I SS RS E) : InvFS' (fun _ => True) s :=
  fun _ _ _ _ _ => trivial

theorem invE'_true
    (es : EState (VP Γ T Sig (Option SS) (Option RS)) M (Header T × E)
      (FSState T Sig K I SS RS E)) : InvE' (fun _ => True) es :=
  ⟨fun _ => invVP'_true _, invFS'_true _⟩

theorem epMgmt_st {VPt Msg C : Type} (Δ qep : ℕ) {g s₁ : SM.GameState VPt Msg C}
    {P : Party} {bad : Bool} (h : g.epMgmt Δ qep P bad = some s₁) : s₁.st = g.st := by
  unfold SM.GameState.epMgmt SM.GameState.leak at h
  dsimp only at h; split_ifs at h <;> cases h <;> rfl

theorem invVP'_record {epReq : ℕ → Prop} (Δ : ℕ)
    {s₁ : Ctx Γ T Sig (Option SS) (Option RS) M E} (hs₁ : ∀ Q, InvVP' epReq (s₁.st Q))
    (P : Party) {st' : VP Γ T Sig (Option SS) (Option RS)} (hst' : InvVP' epReq st')
    (r : SM.Record M (Header T × E)) (isChall : Bool) :
    ∀ Q, InvVP' epReq ((s₁.record Δ P st' r isChall).st Q) := fun Q => by
  simp only [SM.GameState.record]; by_cases hQ : Q = P <;> simp [hQ, hst', hs₁ Q]

theorem invVP_record {tStar : ℕ} (Δ : ℕ) {s₁ : Ctx Γ T Sig (Option SS) (Option RS) M E}
    (hs₁ : ∀ Q, InvVP tStar (s₁.st Q)) (P : Party)
    {st' : VP Γ T Sig (Option SS) (Option RS)} (hst' : InvVP tStar st')
    (r : SM.Record M (Header T × E)) (isChall : Bool) :
    ∀ Q, InvVP tStar ((s₁.record Δ P st' r isChall).st Q) :=
  invVP'_record Δ hs₁ P hst' r isChall

private theorem invVP'_accept {epReq : ℕ → Prop}
    {s : Ctx Γ T Sig (Option SS) (Option RS) M E} (hs : ∀ Q, InvVP' epReq (s.st Q))
    (P : Party) {st' : VP Γ T Sig (Option SS) (Option RS)} (hst' : InvVP' epReq st')
    (pos : SM.Pos) : ∀ Q, InvVP' epReq ((s.accept P st' pos).st Q) := fun Q => by
  simp only [SM.GameState.accept, SM.GameState.delete]
  by_cases hQ : Q = P <;> simp [hQ, hst', hs Q]

/-- Guarded query-validity specification for the unified `hooksFS`/`engRun` engine. -/
structure GuardedValidQ
    (RespOk : (t : (RSpec SS RS T M E).Domain) → (RSpec SS RS T M E).Range t → Prop)
    (Q : (RSpec SS RS T M E).Domain → Prop) (epReq : ℕ → Prop)
    (transOk : M → Prop) (challOk : M → M → Prop)
    (decOk : Header T → E → Prop) (ctOk : E → Prop) : Prop where
  u : ∀ u, ¬ Q (.inl u)
  cs : ¬ Q (.inr (.inl (.inl (.inl (.inr ())))))
  cr : ¬ Q (.inr (.inl (.inl (.inr ()))))
  t : ∀ h m, epReq h.1 → transOk m → ¬ Q (.inr (.inl (.inl (.inl (.inl (.inl ⟨h, m⟩))))))
  c : ∀ h m₀ m₁, epReq h.1 → challOk m₀ m₁ →
    ¬ Q (.inr (.inl (.inl (.inl (.inl (.inr ⟨h, m₀, m₁⟩))))))
  d : ∀ h e, epReq h.1 → decOk h e → ¬ Q (.inr (.inl (.inr ⟨h, e⟩)))
  i : ∀ h e, epReq h.1 → decOk h e → ¬ Q (.inr (.inr ⟨h, e⟩))
  rt : ∀ h m e, RespOk (.inr (.inl (.inl (.inl (.inl (.inl ⟨h, m⟩)))))) (some e) → ctOk e
  rc : ∀ h m₀ m₁ e, RespOk (.inr (.inl (.inl (.inl (.inl (.inr ⟨h, m₀, m₁⟩)))))) (some e) → ctOk e

variable {RespOk : (t : (RSpec SS RS T M E).Domain) → (RSpec SS RS T M E).Range t → Prop}
  {Q : (RSpec SS RS T M E).Domain → Prop} {epReq : ℕ → Prop} {mo : Mode}
  {transOk : M → Prop} {challOk : M → M → Prop} {decOk : Header T → E → Prop} {ctOk : E → Prop}
  (hQ : GuardedValidQ (SS := SS) (RS := RS) (E := E) RespOk Q epReq transOk challOk decOk ctOk)
  (hEp : epReq mo.tStar)
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ) (j : ℕ)

local notation "FSSt" => FSState T Sig K I SS RS E
local notation "ESt" =>
  EState (VP Γ T Sig (Option SS) (Option RS)) M (Header T × E) (FSState T Sig K I SS RS E)

include hQ in
theorem gSafePost_sampleT (α : Type) [SampleableType α] :
    GuardedSafePost RespOk Q (fun _ => True) (sampleT (tspec := FSpec SS RS T M E) α) :=
  GuardedSafePost.liftComp_unif hQ.u ($ᵗ α)

include hQ in
private theorem gSafeS_lift_sampleT {σ : Type} {I' : σ → Prop} (α : Type) [SampleableType α] :
    GuardedSafeS RespOk Q I' (fun _ s => I' s)
      (StateT.lift (sampleT (tspec := FSpec SS RS T M E) α) :
        StateT σ (OracleComp (RSpec SS RS T M E)) α) :=
  guardedSafeS_lift_true (gSafePost_sampleT hQ α)

include hQ in
private theorem gSafeS_lookupF (Ik : I) :
    GuardedSafeS RespOk Q (InvFS' epReq) (fun _ s => InvFS' epReq s)
      (lookupF Ik : HM (FSpec SS RS T M E) FSSt K) := by
  unfold lookupF
  refine guardedSafeS_get_bind fun s _ => ?_
  cases s.table.lookup Ik with
  | some k => exact guardedSafeS_pure_true k
  | none =>
    exact guardedSafeS_bind_true (gSafeS_lift_sampleT hQ K) fun k =>
      guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ hs => hs) fun _ =>
        guardedSafeS_pure_true k

private theorem gSafeS_isExt (Ik : I) :
    GuardedSafeS RespOk Q (InvFS' epReq) (fun _ s => InvFS' epReq s)
      (isExt j Ik : HM (FSpec SS RS T M E) FSSt Bool) := by
  unfold isExt
  refine guardedSafeS_get_bind fun s hs => ?_
  split_ifs
  · exact guardedSafeS_pure_true _
  · exact guardedSafeS_bind_true (guardedSafeS_set_true _ fun _ _ => hs) fun _ =>
      guardedSafeS_pure_true _

private theorem gSafeS_extOf (sid : Option I) :
    GuardedSafeS RespOk Q (InvFS' epReq)
      (fun ext s => (ext = true → sid.isSome = true) ∧ InvFS' epReq s)
      (extOf j sid : HM (FSpec SS RS T M E) FSSt Bool) := by
  unfold extOf
  cases sid with
  | none => exact guardedSafeS_pure false fun _ hs => ⟨by rintro ⟨⟩, hs⟩
  | some Ik => exact fun s hs => (gSafeS_isExt j Ik s hs).mono fun _ h => ⟨fun _ => rfl, h⟩

include hQ hEp in
private theorem gSafeS_rootFS (t : ℕ) (Ik : I) (σ : Sig) :
    GuardedSafeS RespOk Q (InvFS' epReq)
      (fun p s => (p.2.2.isSome = true → epReq t) ∧ InvFS' epReq s)
      (rootFS prng mo t Ik σ : HM (FSpec SS RS T M E) FSSt (Sig × K × Option I)) := by
  unfold rootFS
  by_cases h1 : mo.tStar < t
  · simp only [h1, ↓reduceIte]; exact guardedSafeS_pure _ fun _ hs => ⟨by rintro ⟨⟩, hs⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : t = mo.tStar
    · rw [if_pos h2]; split_ifs
      · exact guardedSafeS_bind_true (gSafeS_lift_sampleT hQ I) fun _ =>
          guardedSafeS_bind_true (gSafeS_lift_sampleT hQ K) fun _ =>
            guardedSafeS_pure _ fun _ hs => ⟨fun _ => h2 ▸ hEp, hs⟩
      · exact guardedSafeS_bind_true (gSafeS_lookupF hQ Ik) fun _ =>
          guardedSafeS_pure _ fun _ hs => ⟨fun _ => h2 ▸ hEp, hs⟩
    · rw [if_neg h2]; split_ifs
      · exact guardedSafeS_bind_true (gSafeS_lift_sampleT hQ I) fun _ =>
          guardedSafeS_pure _ fun _ hs => ⟨by rintro ⟨⟩, hs⟩
      · exact guardedSafeS_pure _ fun _ hs => ⟨by rintro ⟨⟩, hs⟩

include hQ hEp in
theorem gSafeS_initFS :
    GuardedSafeS RespOk Q (InvFS' epReq)
      (fun vs s => (∀ vA vB, vs = some (vA, vB) → InvVP' epReq vA ∧ InvVP' epReq vB) ∧
        InvFS' epReq s)
      (initFS cka prng fs lam mo j) := by
  unfold initFS
  refine guardedSafeS_bind_true (gSafeS_lift_sampleT hQ KR) fun kr =>
    guardedSafeS_bind_true (gSafeS_lift_sampleT hQ KC) fun _ =>
      guardedSafeS_bind_and (gSafeS_rootFS hQ hEp prng 0 lam (prng.init kr)) fun p hp =>
        guardedSafeS_bind_and (gSafeS_extOf j p.2.2) fun ext hext =>
          guardedSafeS_pure _ fun _ hs' => ⟨?_, hs'⟩
  rintro _ _ ⟨⟩
  refine ⟨⟨fun _ h => (by cases h), fun t ht => ?_⟩, ⟨fun _ h => ?_, fun _ h => (by cases h)⟩⟩
  · by_cases ht0 : t = 0
    · subst ht0; cases ext <;> simp_all [mkParties]
    · simp [mkParties, ht0] at ht
  · cases ext <;> simp_all [mkParties]

include hQ hEp in
private theorem gSafeS_startSend (ctx : Ctx Γ T Sig (Option SS) (Option RS) M E)
    (P : Party) (t : ℕ) (γ : Γ) (σ : Sig) (r : Option CCoins) :
    GuardedSafeS RespOk Q (InvFS' epReq)
      (fun res s => (∀ γ' T' σ' ss, res = some (γ', T', σ', ss) → ss = none → epReq t) ∧
        InvFS' epReq s)
      ((hooksFS cka prng fs Δcka mo j).startSend ctx P t γ σ r) := by
  dsimp only [hooksFS]
  rcases r with _ | c
  on_goal 1 => refine guardedSafeS_bind_true (gSafeS_lift_sampleT hQ CCoins) fun c => ?_
  on_goal 2 => simp only [pure_bind]
  all_goals
    exact guardedSafeS_bind_and (gSafeS_rootFS hQ hEp prng t (cka.send γ c).2.2 σ) fun p hp =>
      guardedSafeS_bind_and (gSafeS_extOf j p.2.2) fun ext hext =>
        guardedSafeS_bind_true (guardedSafeS_modify_true _ fun s' hs' t' Tc σc k hc => by
          by_cases htt' : t' = t
          · subst htt'; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hc
            exact hp (hext hc.2.2.2)
          · simp only [Function.update_of_ne htt'] at hc; exact hs' t' Tc σc k hc)
          fun _ => guardedSafeS_pure _ fun _ hs' => ⟨fun _ _ _ _ hres hss => by
            cases hres; cases ext <;> simp_all, hs'⟩

include hQ hEp in
private theorem gSafeS_startRecv (ctx : Ctx Γ T Sig (Option SS) (Option RS) M E)
    (P : Party) (t : ℕ) (γ : Γ) (σ : Sig) (Tn : T) :
    GuardedSafeS RespOk Q (InvFS' epReq)
      (fun res s => (∀ γ' σ' rs, res = some (some (γ', σ', rs)) → rs = none → epReq t) ∧
        InvFS' epReq s)
      ((hooksFS cka prng fs Δcka mo j).startRecv ctx P t γ σ Tn) := by
  dsimp only [hooksFS]
  refine guardedSafeS_get_bind fun s hs => ?_
  rcases hc : s.cache t with _ | ⟨Tc, σc, k, ext⟩
  on_goal 2 =>
    by_cases hTc : Tc = Tn
    · simp only [hTc, ↓reduceIte]
      exact guardedSafeS_pure _ fun _ hs' => ⟨fun _ _ _ hres hrs => by
        cases hres; cases ext; · simp at hrs
        · exact hs t Tc σc k hc, hs'⟩
    simp only [hTc, ↓reduceIte]
  all_goals
    by_cases ha : (mo.auth && decide (t = mo.tStar)) = true
    · have ht : t = mo.tStar := by simpa using (Bool.and_eq_true _ _).mp ha |>.2
      simp only [ha, ↓reduceIte]; split_ifs
      · exact guardedSafeS_pure none fun _ hs => ⟨by rintro _ _ _ ⟨⟩, hs⟩
      · exact guardedSafeS_bind_true (gSafeS_lookupF hQ (cka.receive γ Tn).2) fun _ =>
          guardedSafeS_bind_true (gSafeS_isExt j (cka.receive γ Tn).2) fun _ =>
            guardedSafeS_pure _ fun _ hs => ⟨fun _ _ _ _ _ => ht ▸ hEp, hs⟩
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
      exact guardedSafeS_pure (some none) fun _ hs => ⟨by rintro _ _ _ ⟨⟩, hs⟩

include hQ in
private theorem gSafeS_fsSend (ctx : Ctx Γ T Sig (Option SS) (Option RS) M E)
    (P : Party) (t : ℕ) (ssv : Option SS) (h : Header T) (m : M) (pair : Option (M × M))
    (hssv : ssv = none → epReq h.1) (hm : pair = none → transOk m)
    (hpair : ∀ m₀ m₁, pair = some (m₀, m₁) → challOk m₀ m₁)
    (hct : ∀ ss, ctOk (fs.send ss h m).2) :
    GuardedSafeS RespOk Q (InvFS' epReq)
      (fun res s => (∀ ssv' e, res = some (ssv', e) → (ssv' = none → epReq h.1) ∧ ctOk e) ∧
        InvFS' epReq s)
      ((hooksFS cka prng fs Δcka mo j).fsSend ctx P t ssv h m pair) := by
  dsimp only [hooksFS]
  cases ssv with
  | some ss =>
    exact guardedSafeS_pure _ fun _ hs =>
      ⟨(by rintro _ _ ⟨⟩; exact ⟨fun h => (by cases h), hct ss⟩), hs⟩
  | none =>
    have hh : epReq h.1 := hssv rfl
    refine guardedSafeS_get_bind fun s hs => ?_
    rcases s.ext with _ | ⟨ss, rs⟩
    · by_cases hc : (!ctx.safeCh (2 + Δcka) P && !s.fsSCorr) = true
      on_goal 1 =>
        simp only [hc, ↓reduceIte]; dsimp only [liftF, FSAEAD.corruptSenderQuery]
        refine guardedSafeS_bind_query hQ.cs fun r _ => ?_
        rcases r with _ | _
        · simp only [pure_bind, Bool.not_false, ↓reduceIte]
          exact guardedSafeS_pure none fun _ hs => ⟨by rintro _ _ ⟨⟩, hs⟩
        refine guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ hs => hs) fun _ => ?_
        simp only [pure_bind, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      on_goal 2 => simp only [hc, Bool.false_eq_true, ↓reduceIte, pure_bind, Bool.not_true]
      all_goals
        rcases pair with _ | ⟨m₀, m₁⟩
        on_goal 1 =>
          dsimp only [liftF, FSAEAD.transmitQuery]
          refine guardedSafeS_bind_query (hQ.t h m hh (hm rfl)) fun e? hr => ?_
        on_goal 2 =>
          dsimp only [liftF, FSAEAD.challengeQuery]
          refine guardedSafeS_bind_query (hQ.c h m₀ m₁ hh (hpair m₀ m₁ rfl)) fun e? hr => ?_
        all_goals
          rcases e? with _ | e
          · exact guardedSafeS_pure none fun _ hs => ⟨by rintro _ _ ⟨⟩, hs⟩
          · exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ hs => hs) fun _ =>
              guardedSafeS_pure _ fun _ hs =>
                ⟨by rintro _ _ ⟨⟩; exact ⟨fun _ => hh, by first | exact hQ.rt h m e hr | exact hQ.rc h m₀ m₁ e hr⟩, hs⟩
    · exact guardedSafeS_bind_true (guardedSafeS_set_true _ fun _ _ => hs) fun _ =>
        guardedSafeS_pure _ fun _ hs' => ⟨by rintro _ _ ⟨⟩; exact ⟨fun _ => hh, hct ss⟩, hs'⟩

include hQ in
private theorem gSafeS_fsRecv (ctx : Ctx Γ T Sig (Option SS) (Option RS) M E)
    (P : Party) (t : ℕ) (rsv : Option RS) (h : Header T) (e : E)
    (rec : Option (SM.Record M (Header T × E)))
    (hrsv : rsv = none → epReq h.1) (hdec : decOk h e) :
    GuardedSafeS RespOk Q (InvFS' epReq)
      (fun res s => (∀ rsv' i m, res = some (some (rsv', i, m)) → rsv' = none → epReq h.1) ∧
        InvFS' epReq s)
      ((hooksFS cka prng fs Δcka mo j).fsRecv ctx P t rsv h e rec) := by
  dsimp only [hooksFS]
  cases rsv with
  | some rs =>
    exact guardedSafeS_pure _ fun _ hs => ⟨fun _ _ _ hres hr => by
      subst hr; cases hrec : fs.receive rs h e <;> simp [hrec] at hres, hs⟩
  | none =>
    have hh : epReq h.1 := hrsv rfl
    refine guardedSafeS_get_bind fun s hs => ?_
    rcases s.ext with _ | ⟨ss, rs⟩
    · by_cases hm : (s.fsTrans.find? (fun x => x.2 == (h, e))).isSome = true
      on_goal 1 =>
        simp only [hm, ↓reduceIte]; dsimp only [liftF, FSAEAD.deliverQuery]
        refine guardedSafeS_bind_query (hQ.d h e hh hdec) fun res _ => ?_
      on_goal 2 =>
        simp only [hm, Bool.false_eq_true, ↓reduceIte]; dsimp only [liftF, FSAEAD.injectQuery]
        refine guardedSafeS_bind_query (hQ.i h e hh hdec) fun res _ => ?_
      all_goals
        rcases res with _ | (_ | ⟨i, mo'⟩)
        · exact guardedSafeS_pure none fun _ hs => ⟨by rintro _ _ _ ⟨⟩, hs⟩
        · exact guardedSafeS_pure (some none) fun _ hs => ⟨by rintro _ _ _ ⟨⟩, hs⟩
        · refine guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ hs => hs) fun _ => ?_
          cases mo' <;> cases rec <;> exact guardedSafeS_pure _ fun _ hs => ⟨fun _ _ _ _ _ => hh, hs⟩
    · dsimp only
      rcases fs.receive rs h e with _ | ⟨rs', i, m⟩
      · exact guardedSafeS_pure (some none) fun _ hs' => ⟨by rintro _ _ _ ⟨⟩, hs'⟩
      · exact guardedSafeS_bind_true (guardedSafeS_set_true _ fun _ _ => hs) fun _ =>
          guardedSafeS_pure _ fun _ hs' => ⟨fun _ _ _ _ _ => hh, hs'⟩

include hQ in
theorem gSafeS_reveal (ctx : Ctx Γ T Sig (Option SS) (Option RS) M E)
    (P : Party) (vp : PartyState Γ T Sig (Option SS) (Option RS)) :
    GuardedSafeS RespOk Q (InvFS' epReq) (fun _ s => InvFS' epReq s)
      ((hooksFS cka prng fs Δcka mo j).reveal ctx P vp) := by
  dsimp only [hooksFS]
  rcases vp.vS with _ | (_ | ss)
  on_goal 1 => simp only [pure_bind]
  on_goal 3 => simp only [pure_bind]
  on_goal 2 =>
    refine guardedSafeS_get_bind fun s _ => ?_
    rcases s.ext with _ | _
    on_goal 2 => simp only [pure_bind]
    on_goal 1 =>
      dsimp only [liftF, FSAEAD.corruptSenderQuery]
      refine guardedSafeS_bind_query hQ.cs fun r _ => ?_
      rcases r with _ | _
      · simp only [pure_bind]; exact guardedSafeS_pure_true none
      refine guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ hs => hs) fun _ => ?_
      simp only [pure_bind]
  all_goals
    rcases vp.vR mo.tStar with _ | (_ | rs)
    · simp only [pure_bind]; exact guardedSafeS_pure_true _
    · refine guardedSafeS_get_bind fun s _ => ?_
      cases s.ext with
      | some _ => simp only [pure_bind]; exact guardedSafeS_pure_true _
      | none =>
        split_ifs
        · simp only [pure_bind]; exact guardedSafeS_pure_true none
        · dsimp only [liftF, FSAEAD.corruptReceiverQuery]
          refine guardedSafeS_bind_query hQ.cr fun r _ => ?_
          cases r with
          | none => simp only [pure_bind]; exact guardedSafeS_pure_true none
          | some _ =>
            exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ hs => hs) fun _ =>
              guardedSafeS_pure_true _
    · simp only [pure_bind]; exact guardedSafeS_pure_true _

include hQ hEp in
theorem gSafeS_vSend (ctx : Ctx Γ T Sig (Option SS) (Option RS) M E) (P : Party)
    (s : VP Γ T Sig (Option SS) (Option RS)) (hs : InvVP' epReq s)
    (m : M) (pair : Option (M × M)) (r : Option CCoins)
    (hm : pair = none → transOk m)
    (hpair : ∀ m₀ m₁, pair = some (m₀, m₁) → challOk m₀ m₁)
    (hct : ∀ ss h', ctOk (fs.send ss h' m).2) (hdef : ctOk default) :
    GuardedSafeS RespOk Q (InvFS' epReq)
      (fun res s' => (∀ vp' c, res = some (vp', c) → InvVP' epReq vp' ∧ ctOk c.2) ∧
        InvFS' epReq s')
      (vSend (hooksFS cka prng fs Δcka mo j) ctx P s m pair r) := by
  unfold vSend
  by_cases h1 : s.id.sendsIn (s.tcur + 1) = true
  on_goal 1 =>
    simp only [h1, ↓reduceIte]
    refine guardedSafeS_bind_and
      (gSafeS_startSend hQ hEp cka prng fs Δcka j ctx P (s.tcur + 1) s.γ s.root r)
      fun res hres => ?_
    rcases res with _ | ⟨γ', T', σ', ss⟩
    · simp only [pure_bind]; exact guardedSafeS_pure none fun _ hfs => ⟨by rintro _ _ ⟨⟩, hfs⟩
    simp only [pure_bind]
    refine guardedSafeS_bind_and
      (gSafeS_fsSend hQ cka prng fs Δcka j ctx P (s.tcur + 1) ss (s.tcur + 1, some T') m pair
        (fun hss => hres γ' T' σ' ss rfl hss) hm hpair (fun ss' => hct ss' _))
      fun res' hres' => ?_
  on_goal 2 =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte, pure_bind]
    have h1f : s.id.sendsIn (s.tcur + 1) = false := Bool.eq_false_iff.mpr h1
    rcases hv : s.vS with _ | v
    · exact guardedSafeS_pure _ fun _ hfs => ⟨by
        rintro _ _ ⟨⟩; exact ⟨⟨fun _ h => (by rw [hv] at h; cases h), hs.vR_ext⟩, hdef⟩, hfs⟩
    refine guardedSafeS_bind_and
      (gSafeS_fsSend hQ cka prng fs Δcka j ctx P s.tcur v (s.tcur, s.curCkaMsg) m pair
        (fun hv0 => by subst hv0; exact hs.vS_ext h1f hv) hm hpair (fun ss' => hct ss' _))
      fun res' hres' => ?_
  all_goals
    rcases res' with _ | ⟨v', e⟩
    · exact guardedSafeS_pure none fun _ hfs => ⟨by rintro _ _ ⟨⟩, hfs⟩
    · exact guardedSafeS_pure _ fun _ hfs => ⟨by
        rintro _ _ ⟨⟩; have h := hres' v' e rfl
        exact ⟨⟨fun _ hv' => h.1 (Option.some.inj hv'), hs.vR_ext⟩, h.2⟩, hfs⟩

include hQ hEp in
theorem gSafeS_vRecv (ctx : Ctx Γ T Sig (Option SS) (Option RS) M E) (P : Party)
    (s : VP Γ T Sig (Option SS) (Option RS)) (hs : InvVP' epReq s)
    (c : Header T × E) (rec : Option (SM.Record M (Header T × E))) (hdec : decOk c.1 c.2) :
    GuardedSafeS RespOk Q (InvFS' epReq)
      (fun res s' => (∀ vp' t' i' m', res = some (some (vp', t', i', m')) → InvVP' epReq vp') ∧
        InvFS' epReq s')
      (vRecv (hooksFS cka prng fs Δcka mo j) ctx P s c rec) := by
  unfold vRecv
  by_cases h1 : (s.id.sendsIn c.1.1 || decide (s.tcur + 1 < c.1.1)) = true
  · simp only [h1, ↓reduceIte]
    exact guardedSafeS_pure (some none) fun _ hfs => ⟨by rintro _ _ _ _ ⟨⟩, hfs⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    have hsend_f : s.id.sendsIn c.1.1 = false := by
      cases hsnd : s.id.sendsIn c.1.1 <;> simp_all
    have hupd : ∀ {v' : Option RS}, (v' = none → epReq c.1.1) →
        ∀ t'', Function.update s.vR c.1.1 (some v') t'' = some none → epReq t'' := fun hv' t'' ht'' => by
      by_cases htt'' : t'' = c.1.1
      · subst htt''; simp only [Function.update_self, Option.some.injEq] at ht''; exact hv' ht''
      · simp only [Function.update_of_ne htt''] at ht''; exact hs.vR_ext t'' ht''
    by_cases h2 : c.1.1 = s.tcur + 1
    on_goal 1 =>
      rw [if_pos h2]
      rcases c.1.2 with _ | Tn
      · simp only [pure_bind]
        exact guardedSafeS_pure (some none) fun _ hfs => ⟨by rintro _ _ _ _ ⟨⟩, hfs⟩
      refine guardedSafeS_bind_and
        (gSafeS_startRecv hQ hEp cka prng fs Δcka j ctx P c.1.1 s.γ s.root Tn)
        fun res hres => ?_
      rcases res with _ | (_ | ⟨γ', σ', rs⟩)
      · simp only [pure_bind]; exact guardedSafeS_pure none fun _ hfs => ⟨by rintro _ _ _ _ ⟨⟩, hfs⟩
      · simp only [pure_bind]
        exact guardedSafeS_pure (some none) fun _ hfs => ⟨by rintro _ _ _ _ ⟨⟩, hfs⟩
      simp only [pure_bind, Function.update_self]
      refine guardedSafeS_bind_and
        (gSafeS_fsRecv hQ cka prng fs Δcka j ctx P c.1.1 rs c.1 c.2 rec
          (fun hrs => hres γ' σ' rs rfl hrs) hdec)
        fun res' hres' => ?_
    on_goal 2 =>
      rw [if_neg h2]; simp only [pure_bind]
      rcases hv : s.vR c.1.1 with _ | v
      · exact guardedSafeS_pure (some none) fun _ hfs => ⟨by rintro _ _ _ _ ⟨⟩, hfs⟩
      refine guardedSafeS_bind_and
        (gSafeS_fsRecv hQ cka prng fs Δcka j ctx P c.1.1 v c.1 c.2 rec
          (fun hv0 => by subst hv0; exact hs.vR_ext c.1.1 hv) hdec)
        fun res' hres' => ?_
    all_goals
      rcases res' with _ | (_ | ⟨v', i, m⟩)
      · exact guardedSafeS_pure none fun _ hfs => ⟨by rintro _ _ _ _ ⟨⟩, hfs⟩
      · exact guardedSafeS_pure (some none) fun _ hfs => ⟨by rintro _ _ _ _ ⟨⟩, hfs⟩
      · exact guardedSafeS_pure _ fun _ hfs => ⟨by
          rintro _ _ _ _ ⟨⟩
          first
          | exact ⟨hs.vS_ext, hupd (hres' v' i m rfl)⟩
          | refine ⟨fun hnext _ => (by rw [sendsIn_succ_of_false s.id c.1.1 hsend_f] at hnext; cases hnext),
              fun t'' ht'' => by
                simp only [Function.update_idem] at ht''
                exact hupd (hres' v' i m rfl) t'' ht''⟩, hfs⟩

theorem gSafeS_liftH_true {α : Type} {x : HM (FSpec SS RS T M E) FSSt α}
    (hx : GuardedSafeS RespOk Q (InvFS' epReq) (fun _ s => InvFS' epReq s) x) :
    GuardedSafeS RespOk Q (InvE' epReq) (fun _ es => InvE' epReq es)
      (liftH x : EM (FSpec SS RS T M E) Γ T Sig (Option SS) (Option RS) M E FSSt α) :=
  fun es hes => (hx es.h hes.fs).bind fun _ hp => GuardedSafePost.pure ⟨hes.vp, hp⟩

theorem gSafeS_liftH_and {α : Type} {C : α → Prop} {x : HM (FSpec SS RS T M E) FSSt α}
    (hx : GuardedSafeS RespOk Q (InvFS' epReq) (fun a s => C a ∧ InvFS' epReq s) x) :
    GuardedSafeS RespOk Q (InvE' epReq) (fun a es => C a ∧ InvE' epReq es)
      (liftH x : EM (FSpec SS RS T M E) Γ T Sig (Option SS) (Option RS) M E FSSt α) :=
  fun es hes => (hx es.h hes.fs).bind fun _ hp => GuardedSafePost.pure ⟨hp.1, ⟨hes.vp, hp.2⟩⟩

theorem gSafeS_abortE :
    GuardedSafeS RespOk Q (InvE' epReq) (fun _ es => InvE' epReq es)
      (abortE : EM (FSpec SS RS T M E) Γ T Sig (Option SS) (Option RS) M E FSSt Unit) :=
  guardedSafeS_modify_true _ fun _ hes => ⟨hes.vp, hes.fs⟩

theorem gSafeS_commitE (s : Ctx Γ T Sig (Option SS) (Option RS) M E)
    (hs : ∀ P, InvVP' epReq (s.st P)) (P : Party)
    (old new : VP Γ T Sig (Option SS) (Option RS)) (hnew : InvVP' epReq new) (pos : SM.Pos) :
    GuardedSafeS RespOk Q (InvE' epReq)
      (fun s₁? es => (∀ s₁, s₁? = some s₁ → ∀ P', InvVP' epReq (s₁.st P')) ∧ InvE' epReq es)
      (commitE (hooksFS cka prng fs Δcka mo j) s P old new pos) := by
  unfold commitE; dsimp only [hooksFS]
  refine guardedSafeS_bind_and
    (gSafeS_liftH_and (epReq := epReq) (guardedSafeS_pure (some new) fun _ hfs => ⟨rfl, hfs⟩))
    fun _ hres => ?_
  subst hres
  exact guardedSafeS_pure _ fun _ hes' => ⟨fun _ hs₁ P' => by
    cases hs₁; dsimp only
    by_cases hP' : P' = P <;> simp [hP', hnew, invVP'_accept hs P hnew pos P'], hes'⟩

private theorem gSafeS_abortNone {α : Type} :
    GuardedSafeS RespOk Q (InvE' epReq) (fun _ es => InvE' epReq es)
      (abortE >>= fun _ => pure (none : Option α) :
        EM (FSpec SS RS T M E) Γ T Sig (Option SS) (Option RS) M E FSSt (Option α)) :=
  guardedSafeS_bind_true (gSafeS_abortE (epReq := epReq)) fun _ => guardedSafeS_pure_true none

private theorem gSafeS_ite_pure {σ α : Type} {I' : σ → Prop} {P : α → σ → Prop} {c : Prop}
    [Decidable c] {a : α} {e : StateT σ (OracleComp (RSpec SS RS T M E)) α}
    (ha : ∀ s, I' s → P a s) (he : ¬ c → GuardedSafeS RespOk Q I' P e) :
    GuardedSafeS RespOk Q I' P (if c then pure a else e) := by
  split; · exact guardedSafeS_pure a ha
  · rename_i hc; exact he hc

private theorem gSafeS_abortNoneCt :
    GuardedSafeS RespOk Q (InvE' epReq)
      (fun res es => (∀ c : Header T × E, res = some c → ctOk c.2) ∧ InvE' epReq es)
      (abortE >>= fun _ => pure none :
        EM (FSpec SS RS T M E) Γ T Sig (Option SS) (Option RS) M E FSSt (Option (Header T × E))) :=
  guardedSafeS_bind_true (gSafeS_abortE (epReq := epReq)) fun _ =>
    guardedSafeS_pure none fun _ h => ⟨by rintro _ ⟨⟩, h⟩

private theorem gSafeS_pureNoneCt :
    GuardedSafeS RespOk Q (InvE' epReq)
      (fun res es => (∀ c : Header T × E, res = some c → ctOk c.2) ∧ InvE' epReq es)
      (pure none :
        EM (FSpec SS RS T M E) Γ T Sig (Option SS) (Option RS) M E FSSt (Option (Header T × E))) :=
  guardedSafeS_pure none fun _ h => ⟨by rintro _ ⟨⟩, h⟩

include hQ hEp in
theorem gSafeS_transmitE (q : Party × M × Option CCoins) (hm : transOk q.2.1)
    (hct : ∀ ss h', ctOk (fs.send ss h' q.2.1).2) (hdef : ctOk default) :
    GuardedSafeS RespOk Q (InvE' epReq)
      (fun res es => (∀ c, res = some c → ctOk c.2) ∧ InvE' epReq es)
      (transmitE (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep mo.policy q) := by
  rcases q with ⟨P, m, r⟩; unfold transmitE
  refine guardedSafeS_get_bind fun es hes =>
    gSafeS_ite_pure (fun _ h => ⟨by rintro _ ⟨⟩, h⟩) fun _ => ?_
  cases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with
  | none => exact gSafeS_pureNoneCt (epReq := epReq)
  | some s₁ =>
    have hst₁ : ∀ P', InvVP' epReq (s₁.st P') := by rw [epMgmt_st (2 + Δcka) qep hep]; exact hes.vp
    dsimp only; split
    · exact gSafeS_abortNoneCt (epReq := epReq)
    · refine guardedSafeS_bind_and
        (gSafeS_liftH_and (epReq := epReq)
          (gSafeS_vSend hQ hEp cka prng fs Δcka j s₁ P (s₁.st P) (hst₁ P) m none r
            (fun _ => hm) (by rintro _ _ ⟨⟩) hct hdef))
        fun res hres => ?_
      rcases res with _ | ⟨st', c⟩
      · exact gSafeS_abortNoneCt (epReq := epReq)
      · have h' := hres st' c rfl
        exact guardedSafeS_bind_true
          (guardedSafeS_modify_true _ fun _ h =>
            ⟨invVP'_record (2 + Δcka) hst₁ P h'.1 _ false, h.fs⟩)
          fun _ => guardedSafeS_pure (some c) fun _ h => ⟨by rintro _ ⟨⟩; exact h'.2, h⟩

include hQ hEp in
theorem gSafeS_challE (q : Party × M × M × Option CCoins) (heq : challOk q.2.1 q.2.2.1)
    (hct : ∀ ss h' (b : Bool) (t : ℕ),
      ctOk (fs.send ss h' (((mo.cfg (M := M)).challMsg t).getD (if b then q.2.2.1 else q.2.1))).2)
    (hdef : ctOk default) :
    GuardedSafeS RespOk Q (InvE' epReq)
      (fun res es => (∀ c, res = some c → ctOk c.2) ∧ InvE' epReq es)
      (challE (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep mo.cfg mo.policy q) := by
  rcases q with ⟨P, m₀, m₁, r⟩; unfold challE
  refine guardedSafeS_get_bind fun es hes =>
    gSafeS_ite_pure (fun _ h => ⟨by rintro _ ⟨⟩, h⟩) fun _ => ?_
  cases hep : es.g.epMgmt (2 + Δcka) qep P r.isSome with
  | none => exact gSafeS_pureNoneCt (epReq := epReq)
  | some s₁ =>
    have hst₁ : ∀ P', InvVP' epReq (s₁.st P') := by rw [epMgmt_st (2 + Δcka) qep hep]; exact hes.vp
    refine gSafeS_ite_pure (fun _ h => ⟨by rintro _ ⟨⟩, h⟩) fun _ => ?_
    dsimp only; split
    · exact gSafeS_abortNoneCt (epReq := epReq)
    · refine guardedSafeS_bind_and
        (gSafeS_liftH_and (epReq := epReq)
          (gSafeS_vSend hQ hEp cka prng fs Δcka j s₁ P (s₁.st P) (hst₁ P) _
            (some (m₀, m₁)) r (by rintro ⟨⟩) (by rintro _ _ ⟨⟩; exact heq)
            (fun ss h' => hct ss h' es.g.b (s₁.epoch P)) hdef))
        fun res hres => ?_
      rcases res with _ | ⟨st', c⟩
      · exact gSafeS_abortNoneCt (epReq := epReq)
      · have h' := hres st' c rfl
        exact guardedSafeS_bind_true
          (guardedSafeS_modify_true _ fun _ h =>
            ⟨invVP'_record (2 + Δcka) hst₁ P h'.1 _ true, h.fs⟩)
          fun _ => guardedSafeS_pure (some c) fun _ h => ⟨by rintro _ ⟨⟩; exact h'.2, h⟩

omit [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K] in
private theorem gSafeS_optFlagRej (cond : Bool) (g : ESt → ESt)
    (hg : ∀ es, InvE' epReq es → InvE' epReq (g es)) :
    GuardedSafeS RespOk Q (InvE' epReq) (fun _ es => InvE' epReq es)
      (if cond = true then
        (modify g : EM (FSpec SS RS T M E) Γ T Sig (Option SS) (Option RS) M E FSSt PUnit) >>=
          fun _ => pure (some (RecvResult.rejected : RecvResult M))
       else pure (some (RecvResult.rejected : RecvResult M))) := by
  cases cond
  · exact guardedSafeS_pure_true _
  · exact guardedSafeS_bind_true (guardedSafeS_modify_true g hg) fun _ => guardedSafeS_pure_true _

include hQ hEp in
theorem gSafeS_deliverE (q : Party × (Header T × E)) (hdec : decOk q.2.1 q.2.2) :
    GuardedSafeS RespOk Q (InvE' epReq) (fun _ es => InvE' epReq es)
      (deliverE (hooksFS cka prng fs Δcka mo j) fs.maxSkip mo.cfg q) := by
  rcases q with ⟨P, c⟩; unfold deliverE
  refine guardedSafeS_get_bind fun es hes => gSafeS_ite_pure (fun _ h => h) fun _ => ?_
  dsimp only
  cases es.g.inTransit P.other c with
  | none => exact guardedSafeS_pure_true none
  | some r =>
    refine guardedSafeS_bind_and
      (gSafeS_liftH_and (epReq := epReq)
        (gSafeS_vRecv hQ hEp cka prng fs Δcka j es.g P (es.g.st P) (hes.vp P) c (some r) hdec))
      fun res hres => ?_
    rcases res with _ | (_ | ⟨st', t', i', m'⟩)
    · exact gSafeS_abortNone (epReq := epReq)
    · dsimp only; exact gSafeS_optFlagRej (epReq := epReq) _ _ fun _ h => ⟨h.vp, h.fs⟩
    · refine guardedSafeS_bind_and
        (gSafeS_commitE cka prng fs Δcka j es.g hes.vp P (es.g.st P) st' (hres st' t' i' m' rfl) r.pos)
        fun s₁? hs₁? => ?_
      rcases s₁? with _ | s₁
      · exact guardedSafeS_pure_true none
      · exact guardedSafeS_bind_true
          (guardedSafeS_modify_true _ fun _ h' =>
            ⟨fun P' => by split_ifs <;> exact hs₁? s₁ rfl P', h'.fs⟩)
          fun _ => guardedSafeS_pure_true _

include hQ hEp in
theorem gSafeS_injectE (q : Party × (Header T × E)) (hdec : decOk q.2.1 q.2.2) :
    GuardedSafeS RespOk Q (InvE' epReq) (fun _ es => InvE' epReq es)
      (injectE (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep mo.cfg q) := by
  rcases q with ⟨P, c⟩; unfold injectE
  refine guardedSafeS_get_bind fun es hes => gSafeS_ite_pure (fun _ h => h) fun _ => ?_
  refine guardedSafeS_bind_and
    (gSafeS_liftH_and (epReq := epReq)
      (gSafeS_vRecv hQ hEp cka prng fs Δcka j es.g P (es.g.st P) (hes.vp P) c none hdec))
    fun res hres => ?_
  rcases res with _ | (_ | ⟨st', t', i', m'⟩)
  · exact gSafeS_abortNone (epReq := epReq)
  · exact guardedSafeS_pure_true (some RecvResult.rejected)
  · refine gSafeS_ite_pure (fun _ h => h) fun _ => ?_
    dsimp only; split
    · refine guardedSafeS_bind_and
        (gSafeS_commitE cka prng fs Δcka j es.g hes.vp P (es.g.st P) st'
          (hres st' t' i' m' rfl) ⟨P.other, t', i'⟩)
        fun s₁? hs₁? => ?_
      rcases s₁? with _ | s₁
      · exact guardedSafeS_pure_true none
      · exact guardedSafeS_bind_true
          (guardedSafeS_modify_true _ fun _ h' => ⟨hs₁? s₁ rfl, h'.fs⟩)
          fun _ => guardedSafeS_pure_true _
    · exact gSafeS_optFlagRej (epReq := epReq) _ _ fun _ h => ⟨h.vp, h.fs⟩

include hQ in
theorem gSafeS_corrE (P : Party) :
    GuardedSafeS RespOk Q (InvE' epReq) (fun _ es => InvE' epReq es)
      (corrE (hooksFS cka prng fs Δcka mo j) mo.policy P) := by
  unfold corrE
  refine guardedSafeS_get_bind fun es hes => gSafeS_ite_pure (fun _ h => h) fun _ => ?_
  dsimp only; split
  · exact gSafeS_abortNone (epReq := epReq)
  · refine guardedSafeS_bind_true
      (gSafeS_liftH_true (epReq := epReq) (gSafeS_reveal hQ cka prng fs Δcka j es.g P (es.g.st P)))
      fun res => ?_
    rcases res with _ | st
    · exact gSafeS_abortNone (epReq := epReq)
    · exact guardedSafeS_bind_true (guardedSafeS_modify_true _ fun _ h => ⟨hes.vp, h.fs⟩)
        fun _ => guardedSafeS_pure_true (some st)

include hQ in
theorem gSafeS_coinsE (n : ℕ) :
    GuardedSafeS RespOk Q (InvE' epReq) (fun _ es => InvE' epReq es)
      (coinsE n : EM (FSpec SS RS T M E) Γ T Sig (Option SS) (Option RS) M E FSSt (Fin (n + 1))) :=
  fun _ hes => (GuardedSafePost.query (hQ.u n)).bind fun _ _ => GuardedSafePost.pure hes

include hQ hEp in
theorem gSafePost_runFS
    {RespB : (t : (unifSpec + SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain) →
      (unifSpec + SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Range t → Prop}
    {badQ : (unifSpec + SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain → Prop}
    (b : Bool) (B : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (hB : GuardedSafePost RespB badQ (fun _ => True) B)
    (htrans : ∀ q, ¬ badQ (.inr (.inl (.inl (.inl (.inl q))))) → transOk q.2.1)
    (hchall : ∀ q, ¬ badQ (.inr (.inl (.inl (.inl (.inr q))))) → challOk q.2.1 q.2.2.1)
    (hdel : ∀ q, ¬ badQ (.inr (.inl (.inl (.inr q)))) → decOk q.2.1 q.2.2)
    (hinj : ∀ q, ¬ badQ (.inr (.inl (.inr q))) → decOk q.2.1 q.2.2)
    (hct_t : ∀ (q : Party × M × Option CCoins) ss h', transOk q.2.1 → ctOk (fs.send ss h' q.2.1).2)
    (hct_c : ∀ (q : Party × M × M × Option CCoins) ss h' (b' : Bool) (t : ℕ),
      challOk q.2.1 q.2.2.1 →
      ctOk (fs.send ss h' (((mo.cfg (M := M)).challMsg t).getD (if b' then q.2.2.1 else q.2.1))).2)
    (hdef : ctOk default)
    (hRu : ∀ u a, RespB (.inl u) a)
    (hRt : ∀ q res, (∀ c, res = some c → ctOk c.2) → RespB (.inr (.inl (.inl (.inl (.inl q))))) res)
    (hRc : ∀ q res, (∀ c, res = some c → ctOk c.2) → RespB (.inr (.inl (.inl (.inl (.inr q))))) res)
    (hRd : ∀ q res, RespB (.inr (.inl (.inl (.inr q)))) res)
    (hRi : ∀ q res, RespB (.inr (.inl (.inr q))) res)
    (hRk : ∀ P res, RespB (.inr (.inr P)) res) :
    GuardedSafePost RespOk Q (fun _ => True) (runFS cka prng fs lam Δcka qep mo j b B) := by
  unfold runFS engRun
  refine (gSafeS_initFS hQ hEp cka prng fs lam j {} (invFS'_empty epReq)).bind fun p hp => ?_
  rcases p with ⟨vs, h⟩
  rcases vs with _ | ⟨vA, vB⟩
  · exact GuardedSafePost.pure trivial
  · rcases hp.1 vA vB rfl with ⟨hvA, hvB⟩
    have hes₀ : InvE' epReq
        ({ g := { st := fun P => match P with | .A => vA | .B => vB, b }, h } : ESt) :=
      ⟨fun P => by cases P <;> assumption, hp.2⟩
    have hsim : GuardedSafePost RespOk Q (fun r => InvE' epReq r.2)
        ((simulateQ (implE (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep fs.maxSkip mo.cfg
          mo.policy) B).run
          { g := { st := fun P => match P with | .A => vA | .B => vB, b }, h }) := by
      refine GuardedSafePost.simulateQ_run hB ?_ hes₀
      rintro (u | ((((q | q) | q) | q) | P)) hpt
      · exact fun es hes => (gSafeS_coinsE hQ u es hes).mono fun r hr => ⟨hRu u r.1, hr⟩
      · exact fun es hes =>
          (gSafeS_transmitE hQ hEp cka prng fs Δcka qep j q (htrans q hpt)
            (fun ss h' => hct_t q ss h' (htrans q hpt)) hdef es hes).mono
            fun r hr => ⟨hRt q r.1 hr.1, hr.2⟩
      · exact fun es hes =>
          (gSafeS_challE hQ hEp cka prng fs Δcka qep j q (hchall q hpt)
            (fun ss h' b' t => hct_c q ss h' b' t (hchall q hpt)) hdef es hes).mono
            fun r hr => ⟨hRc q r.1 hr.1, hr.2⟩
      · exact fun es hes =>
          (gSafeS_deliverE hQ hEp cka prng fs Δcka j q (hdel q hpt) es hes).mono
            fun r hr => ⟨hRd q r.1, hr⟩
      · exact fun es hes =>
          (gSafeS_injectE hQ hEp cka prng fs Δcka qep j q (hinj q hpt) es hes).mono
            fun r hr => ⟨hRi q r.1, hr⟩
      · exact fun es hes =>
          (gSafeS_corrE hQ cka prng fs Δcka j P es hes).mono fun r hr => ⟨hRk P r.1, hr⟩
    exact hsim.bind fun _ _ => GuardedSafePost.pure (P := fun _ => True) trivial

end GuardedRedFS

/-! ## `SafePost` `redFS` wrappers -/

section RedFS

open ReductionsQueries

variable {KC Γ CCoins T I : Type} {KR Sig K : Type} {SS RS M E Pub : Type}
  [DecidableEq T] [DecidableEq M] [DecidableEq E] [DecidableEq I] [Inhabited E] [DecidableEq Pub]
  [SampleableType KR] [SampleableType KC] [SampleableType CCoins] [SampleableType I]
  [SampleableType K]

/-- Predicate bundling the assumptions that `Q` holds on no uniform sampling, corruption,
or epoch-`tStar` FS-AEAD queries satisfying `transOk` / `challOk`. -/
structure ValidQGen (Q : (RSpec SS RS T M E).Domain → Prop) (mo : Mode)
    (transOk : M → Prop) (challOk : M → M → Prop) : Prop where
  u : ∀ u, ¬ Q (.inl u)
  cs : ¬ Q (.inr (.inl (.inl (.inl (.inr ())))))
  cr : ¬ Q (.inr (.inl (.inl (.inr ()))))
  t : ∀ h m, h.1 = mo.tStar → transOk m → ¬ Q (.inr (.inl (.inl (.inl (.inl (.inl ⟨h, m⟩))))))
  c : ∀ h m₀ m₁, h.1 = mo.tStar → challOk m₀ m₁ →
    ¬ Q (.inr (.inl (.inl (.inl (.inl (.inr ⟨h, m₀, m₁⟩))))))
  d : ∀ h e, h.1 = mo.tStar → ¬ Q (.inr (.inl (.inr ⟨h, e⟩)))
  i : ∀ h e, h.1 = mo.tStar → ¬ Q (.inr (.inr ⟨h, e⟩))

abbrev ValidQ (Q : (RSpec SS RS T M E).Domain → Prop) (mo : Mode) (pubOf : M → Pub) : Prop :=
  ValidQGen (SS := SS) (RS := RS) (E := E) Q mo (fun _ => True) (fun m₀ m₁ => pubOf m₀ = pubOf m₁)

theorem ValidQGen.toGuarded {Q : (RSpec SS RS T M E).Domain → Prop} {mo : Mode}
    {transOk : M → Prop} {challOk : M → M → Prop}
    (h : ValidQGen (SS := SS) (RS := RS) (E := E) Q mo transOk challOk) :
    GuardedValidQ (SS := SS) (RS := RS) (E := E) (fun _ _ => True) Q (· = mo.tStar)
      transOk challOk (fun _ _ => True) (fun _ => True) where
  u := h.u; cs := h.cs; cr := h.cr; t := h.t; c := h.c
  d h' e ht _ := h.d h' e ht; i h' e ht _ := h.i h' e ht
  rt _ _ _ _ := trivial; rc _ _ _ _ _ := trivial

variable {Q : (RSpec SS RS T M E).Domain → Prop} {mo : Mode}
  {transOk : M → Prop} {challOk : M → M → Prop} {pubOf : M → Pub}
  (hQ : ValidQGen (SS := SS) (RS := RS) (E := E) Q mo transOk challOk)
  (hQ₀ : ValidQ (SS := SS) (RS := RS) (E := E) Q mo pubOf)
  (cka : CKAScheme KC Γ CCoins T I) (prng : PRFPRNG KR Sig I K)
  (fs : FSAEADScheme K SS RS (Header T) M E) (lam : I) (Δcka qep : ℕ) (j : ℕ)

include hQ in
theorem safePost_sampleT (α : Type) [SampleableType α] :
    SafePost Q (fun _ => True) (sampleT (tspec := FSpec SS RS T M E) α) :=
  SafePost.ofGuarded (gSafePost_sampleT hQ.toGuarded α)

include hQ in
theorem safeS_initFS :
    SafeS Q (InvFS mo.tStar)
      (fun vs s => (∀ vA vB, vs = some (vA, vB) → InvVP mo.tStar vA ∧ InvVP mo.tStar vB) ∧
        InvFS mo.tStar s)
      (initFS cka prng fs lam mo j) :=
  safeS_ofGuarded (gSafeS_initFS hQ.toGuarded rfl cka prng fs lam j)

include hQ in
theorem safeS_reveal (ctx : Ctx Γ T Sig (Option SS) (Option RS) M E)
    (P : Party) (vp : PartyState Γ T Sig (Option SS) (Option RS)) :
    SafeS Q (InvFS mo.tStar) (fun _ s => InvFS mo.tStar s)
      ((hooksFS cka prng fs Δcka mo j).reveal ctx P vp) :=
  safeS_ofGuarded (gSafeS_reveal hQ.toGuarded cka prng fs Δcka j ctx P vp)

include hQ in
theorem safeS_vSendGen (ctx : Ctx Γ T Sig (Option SS) (Option RS) M E) (P : Party)
    (s : VP Γ T Sig (Option SS) (Option RS)) (hs : InvVP mo.tStar s)
    (m : M) (pair : Option (M × M)) (r : Option CCoins)
    (hm : pair = none → transOk m) (hpair : ∀ m₀ m₁, pair = some (m₀, m₁) → challOk m₀ m₁) :
    SafeS Q (InvFS mo.tStar)
      (fun res s' => (∀ vp' c, res = some (vp', c) → InvVP mo.tStar vp') ∧ InvFS mo.tStar s')
      (vSend (hooksFS cka prng fs Δcka mo j) ctx P s m pair r) :=
  safeS_ofGuarded fun s₀ hs₀ =>
    (gSafeS_vSend hQ.toGuarded rfl cka prng fs Δcka j ctx P s hs m pair r hm hpair
      (fun _ _ => trivial) trivial s₀ hs₀).mono fun _ hp =>
        ⟨fun vp' c h => (hp.1 vp' c h).1, hp.2⟩

include hQ₀ in
theorem safeS_vSend (ctx : Ctx Γ T Sig (Option SS) (Option RS) M E) (P : Party)
    (s : VP Γ T Sig (Option SS) (Option RS)) (hs : InvVP mo.tStar s)
    (m : M) (pair : Option (M × M)) (r : Option CCoins)
    (hpair : ∀ m₀ m₁, pair = some (m₀, m₁) → pubOf m₀ = pubOf m₁) :
    SafeS Q (InvFS mo.tStar)
      (fun res s' => (∀ vp' c, res = some (vp', c) → InvVP mo.tStar vp') ∧ InvFS mo.tStar s')
      (vSend (hooksFS cka prng fs Δcka mo j) ctx P s m pair r) :=
  safeS_vSendGen hQ₀ cka prng fs Δcka j ctx P s hs m pair r (fun _ => trivial) hpair

include hQ in
theorem safeS_vRecv (ctx : Ctx Γ T Sig (Option SS) (Option RS) M E) (P : Party)
    (s : VP Γ T Sig (Option SS) (Option RS)) (hs : InvVP mo.tStar s)
    (c : Header T × E) (rec : Option (SM.Record M (Header T × E))) :
    SafeS Q (InvFS mo.tStar)
      (fun res s' => (∀ vp' t' i' m', res = some (some (vp', t', i', m')) → InvVP mo.tStar vp') ∧
        InvFS mo.tStar s')
      (vRecv (hooksFS cka prng fs Δcka mo j) ctx P s c rec) :=
  safeS_ofGuarded (gSafeS_vRecv hQ.toGuarded rfl cka prng fs Δcka j ctx P s hs c rec trivial)

theorem safeS_liftH_true {α : Type} {x : HM (FSpec SS RS T M E) (FSState T Sig K I SS RS E) α}
    (hx : SafeS Q (InvFS mo.tStar) (fun _ s => InvFS mo.tStar s) x) :
    SafeS Q (InvE mo.tStar) (fun _ es => InvE mo.tStar es)
      (liftH x : EM (FSpec SS RS T M E) Γ T Sig (Option SS) (Option RS) M E _ α) :=
  safeS_ofGuarded (gSafeS_liftH_true (epReq := (· = mo.tStar)) (safeS_toGuarded hx))

theorem safeS_liftH_and {α : Type} {C : α → Prop}
    {x : HM (FSpec SS RS T M E) (FSState T Sig K I SS RS E) α}
    (hx : SafeS Q (InvFS mo.tStar) (fun a s => C a ∧ InvFS mo.tStar s) x) :
    SafeS Q (InvE mo.tStar) (fun a es => C a ∧ InvE mo.tStar es)
      (liftH x : EM (FSpec SS RS T M E) Γ T Sig (Option SS) (Option RS) M E _ α) :=
  safeS_ofGuarded (gSafeS_liftH_and (epReq := (· = mo.tStar)) (safeS_toGuarded hx))

theorem safeS_abortE :
    SafeS Q (InvE mo.tStar) (fun _ es => InvE mo.tStar es)
      (abortE : EM (FSpec SS RS T M E) Γ T Sig (Option SS) (Option RS) M E
        (FSState T Sig K I SS RS E) Unit) :=
  safeS_ofGuarded (gSafeS_abortE (epReq := (· = mo.tStar)))

theorem safeS_commitE (s : Ctx Γ T Sig (Option SS) (Option RS) M E)
    (hs : ∀ P, InvVP mo.tStar (s.st P)) (P : Party)
    (old new : VP Γ T Sig (Option SS) (Option RS)) (hnew : InvVP mo.tStar new) (pos : SM.Pos) :
    SafeS Q (InvE mo.tStar)
      (fun s₁? es => (∀ s₁, s₁? = some s₁ → ∀ P', InvVP mo.tStar (s₁.st P')) ∧ InvE mo.tStar es)
      (commitE (hooksFS cka prng fs Δcka mo j) s P old new pos) :=
  safeS_ofGuarded (gSafeS_commitE (epReq := (· = mo.tStar)) cka prng fs Δcka j s hs P old new hnew pos)

include hQ in
theorem safeS_transmitEGen (q : Party × M × Option CCoins) (hm : transOk q.2.1) :
    SafeS Q (InvE mo.tStar) (fun _ es => InvE mo.tStar es)
      (transmitE (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep mo.policy q) :=
  safeS_ofGuarded fun es hes =>
    (gSafeS_transmitE hQ.toGuarded rfl cka prng fs Δcka qep j q hm
      (fun _ _ => trivial) trivial es hes).mono fun _ hp => hp.2

include hQ₀ in
theorem safeS_transmitE (q : Party × M × Option CCoins) :
    SafeS Q (InvE mo.tStar) (fun _ es => InvE mo.tStar es)
      (transmitE (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep mo.policy q) :=
  safeS_transmitEGen hQ₀ cka prng fs Δcka qep j q trivial

include hQ in
theorem safeS_challEGen (q : Party × M × M × Option CCoins) (heq : challOk q.2.1 q.2.2.1) :
    SafeS Q (InvE mo.tStar) (fun _ es => InvE mo.tStar es)
      (challE (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep mo.cfg mo.policy q) :=
  safeS_ofGuarded fun es hes =>
    (gSafeS_challE hQ.toGuarded rfl cka prng fs Δcka qep j q heq
      (fun _ _ _ _ => trivial) trivial es hes).mono fun _ hp => hp.2

include hQ₀ in
theorem safeS_challE (q : Party × M × M × Option CCoins) (heq : pubOf q.2.1 = pubOf q.2.2.1) :
    SafeS Q (InvE mo.tStar) (fun _ es => InvE mo.tStar es)
      (challE (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep mo.cfg mo.policy q) :=
  safeS_challEGen hQ₀ cka prng fs Δcka qep j q heq

include hQ in
theorem safeS_deliverE (q : Party × (Header T × E)) :
    SafeS Q (InvE mo.tStar) (fun _ es => InvE mo.tStar es)
      (deliverE (hooksFS cka prng fs Δcka mo j) fs.maxSkip mo.cfg q) :=
  safeS_ofGuarded (gSafeS_deliverE hQ.toGuarded rfl cka prng fs Δcka j q trivial)

include hQ in
theorem safeS_injectE (q : Party × (Header T × E)) :
    SafeS Q (InvE mo.tStar) (fun _ es => InvE mo.tStar es)
      (injectE (hooksFS cka prng fs Δcka mo j) (2 + Δcka) qep mo.cfg q) :=
  safeS_ofGuarded (gSafeS_injectE hQ.toGuarded rfl cka prng fs Δcka qep j q trivial)

include hQ in
theorem safeS_coinsE (n : ℕ) :
    SafeS Q (InvE mo.tStar) (fun _ es => InvE mo.tStar es)
      (coinsE n : EM (FSpec SS RS T M E) Γ T Sig (Option SS) (Option RS) M E
        (FSState T Sig K I SS RS E) (Fin (n + 1))) :=
  safeS_ofGuarded (gSafeS_coinsE hQ.toGuarded n)

include hQ in
theorem safePost_runFSGen
    {badQ : (unifSpec + SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain → Prop}
    [DecidablePred badQ] (b : Bool) (B : SchemeAdversary Γ T Sig SS RS M CCoins E)
    (hB : B.IsQueryBoundP badQ 0)
    (htrans : ∀ q, ¬ badQ (.inr (.inl (.inl (.inl (.inl q))))) → transOk q.2.1)
    (hchall : ∀ q, ¬ badQ (.inr (.inl (.inl (.inl (.inr q))))) → challOk q.2.1 q.2.2.1) :
    SafePost Q (fun _ => True) (runFS cka prng fs lam Δcka qep mo j b B) :=
  SafePost.ofGuarded (gSafePost_runFS (RespB := fun _ _ => True) hQ.toGuarded rfl cka prng fs lam
    Δcka qep j b B (GuardedSafePost.of_isQueryBoundP hB) htrans hchall
    (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial) trivial (fun _ _ => trivial) (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial))

theorem safePost_redFSAuthGen {Q : (RSpec SS RS T M E).Domain → Prop}
    {transOk : M → Prop} {challOk : M → M → Prop}
    {badQ : (unifSpec + SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain → Prop}
    [DecidablePred badQ] (tL : Option ℕ) (t : ℕ)
    (hQ : ValidQGen (SS := SS) (RS := RS) (E := E) Q ⟨true, tL, t⟩ transOk challOk)
    (B : SchemeAdversary Γ T Sig SS RS M CCoins E) (hB : B.IsQueryBoundP badQ 0)
    (htrans : ∀ q, ¬ badQ (.inr (.inl (.inl (.inl (.inl q))))) → transOk q.2.1)
    (hchall : ∀ q, ¬ badQ (.inr (.inl (.inl (.inl (.inr q))))) → challOk q.2.1 q.2.2.1) :
    SafePost Q (fun _ => True) (redFSAuth cka prng fs lam Δcka qep j tL t B) :=
  (safePost_runFSGen hQ cka prng fs lam Δcka qep j false B hB htrans hchall).bind fun _ _ =>
    safePost_sampleT hQ Bool

theorem safePost_redFSPrivBothGen {Q : (RSpec SS RS T M E).Domain → Prop}
    {transOk : M → Prop} {challOk : M → M → Prop}
    {badQ : (unifSpec + SM.spec (PartyState Γ T Sig SS RS) M CCoins (Header T × E)).Domain → Prop}
    [DecidablePred badQ] (tL : Option ℕ) (t : ℕ)
    (hQ : ValidQGen (SS := SS) (RS := RS) (E := E) Q ⟨false, tL, t⟩ transOk challOk)
    (B : SchemeAdversary Γ T Sig SS RS M CCoins E) (hB : B.IsQueryBoundP badQ 0)
    (htrans : ∀ q, ¬ badQ (.inr (.inl (.inl (.inl (.inl q))))) → transOk q.2.1)
    (hchall : ∀ q, ¬ badQ (.inr (.inl (.inl (.inl (.inr q))))) → challOk q.2.1 q.2.2.1) :
    SafePost Q (fun _ => True) (redFSPriv cka prng fs lam Δcka qep tL t B) ∧
      SafePost Q (fun _ => True) (redFSPrivCoin cka prng fs lam Δcka qep tL t B) := by
  have hrun := safePost_runFSGen hQ cka prng fs lam Δcka qep 0 false B hB htrans hchall
  refine ⟨?_, hrun.bind fun _ _ => safePost_sampleT hQ Bool⟩
  unfold redFSPriv
  refine hrun.bind fun res _ => ?_
  rcases res with _ | ⟨_, _⟩
  · exact safePost_sampleT hQ Bool
  · dsimp only; split_ifs
    · exact SafePost.pure trivial
    · exact safePost_sampleT hQ Bool

theorem validQ_unequalPubChall {M' : Type} (mo : Mode) :
    ValidQ (SS := SS) (RS := RS) (T := T) (M := Pub × M') (E := E) (Pub := Pub)
      (fun t => FSAEAD.unequalPubChall (SS := SS) (RS := RS) (AD := Header T) (Pub := Pub)
        (M := M') (C := E) t = true)
      mo Prod.fst where
  u _ := by simp [FSAEAD.unequalPubChall]
  cs := by simp [FSAEAD.unequalPubChall]
  cr := by simp [FSAEAD.unequalPubChall]
  t _ _ _ _ := by simp [FSAEAD.unequalPubChall]
  c _ _ _ _ heq := by simp [FSAEAD.unequalPubChall, heq]
  d _ _ _ := by simp [FSAEAD.unequalPubChall]
  i _ _ _ := by simp [FSAEAD.unequalPubChall]

theorem validQ_offClass (mo : Mode) (pubOf : M → Pub) :
    ValidQ (SS := SS) (RS := RS) (T := T) (M := M) (E := E) (Pub := Pub)
      (fun t => FSAEAD.queryADOutsideClass (SS := SS) (RS := RS) (AD := Header T) (Msg := M)
        (C := E) (fun h : Header T => h.1) mo.tStar t = true)
      mo pubOf where
  u _ := by simp [FSAEAD.queryADOutsideClass]
  cs := by simp [FSAEAD.queryADOutsideClass]
  cr := by simp [FSAEAD.queryADOutsideClass]
  t _ _ ht _ := by simp [FSAEAD.queryADOutsideClass, ht]
  c _ _ _ ht _ := by simp [FSAEAD.queryADOutsideClass, ht]
  d _ _ ht := by simp [FSAEAD.queryADOutsideClass, ht]
  i _ _ ht := by simp [FSAEAD.queryADOutsideClass, ht]

end RedFS

section Targets

variable {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]

private theorem qsm_chall_eq {Pt : Type} {ℓ : ℕ}
    (q : Party × (LibsignalMsgPublicPart × Plain ℓ) × (LibsignalMsgPublicPart × Plain ℓ) ×
      Option (BitVec 256))
    (h : ¬ QSM (St := LibsignalSim.Fig8St Pt) (Coins := BitVec 256) (C := LibsignalSim.Fig8C Pt)
      (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) (.inr (.inl (.inl (.inl (.inr q)))))) :
    q.2.1.1 = q.2.2.1.1 := by
  simpa [QSM, SM.unequalPubChall] using h

theorem auth_restricted_proof (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (maxSkip : ℕ) (lam : Pt) (qep : ℕ)
    (A : SM.Adversary (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
      (LibsignalSim.Fig8C Pt))
    (heq : SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) A)
    (j : ℕ) (tL : Option ℕ) (t : ℕ) :
    FSAEAD.EqualPubChallenges (redFSAuth (dhScheme Dh) (rootPRNG C.F encPt)
        (lFS C codec ℓ encT idOf maxSkip) lam 1 qep j tL t (Thm1.challSim (2 + 1) qep A)) ∧
      FSAEAD.AllQueriesInOneADClass (fun h : Header Pt => h.1) (redFSAuth (dhScheme Dh)
        (rootPRNG C.F encPt) (lFS C codec ℓ encT idOf maxSkip) lam 1 qep j tL t
        (Thm1.challSim (2 + 1) qep A)) := by
  let fs := lFS C codec ℓ encT idOf maxSkip
  have heqB := challSim_equalPub (2 + 1) qep (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) A
  exact ⟨SafePost.to_isQueryBoundP (safePost_redFSAuthGen (dhScheme Dh) (rootPRNG C.F encPt)
      fs lam 1 qep j tL t (validQ_unequalPubChall ⟨true, tL, t⟩) _ heqB (fun _ _ => trivial)
      qsm_chall_eq),
    ⟨t, SafePost.to_isQueryBoundP (safePost_redFSAuthGen (dhScheme Dh) (rootPRNG C.F encPt)
      fs lam 1 qep j tL t
      (validQ_offClass ⟨true, tL, t⟩ (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1))
      _ heqB (fun _ _ => trivial) qsm_chall_eq)⟩⟩

theorem priv_restricted_proof (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → List (BitVec 8))
    (C : Crypto) (codec : SignalMessageProtoCodec) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (maxSkip : ℕ) (lam : Pt) (qep : ℕ)
    (A : SM.Adversary (LibsignalSim.Fig8St Pt) (LibsignalMsgPublicPart × Plain ℓ) (BitVec 256)
      (LibsignalSim.Fig8C Pt))
    (heq : SM.EqualPubChalls (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) A)
    (tL : Option ℕ) (i : ℕ)
    (blank : LibsignalMsgPublicPart × Plain ℓ → LibsignalMsgPublicPart × Plain ℓ)
    (hblank : ∀ m, (blank m).1 = m.1) :
    let fs := lFS C codec ℓ encT idOf maxSkip
    let B := ThmB.privRedB (2 + 1) qep i blank A
    (FSAEAD.EqualPubChallenges (redFSPriv (dhScheme Dh) (rootPRNG C.F encPt) fs lam 1 qep tL i B) ∧
      FSAEAD.AllQueriesInOneADClass (fun h : Header Pt => h.1)
        (redFSPriv (dhScheme Dh) (rootPRNG C.F encPt) fs lam 1 qep tL i B)) ∧
    (FSAEAD.EqualPubChallenges
        (redFSPrivCoin (dhScheme Dh) (rootPRNG C.F encPt) fs lam 1 qep tL i B) ∧
      FSAEAD.AllQueriesInOneADClass (fun h : Header Pt => h.1)
        (redFSPrivCoin (dhScheme Dh) (rootPRNG C.F encPt) fs lam 1 qep tL i B)) := by
  dsimp only; let fs := lFS C codec ℓ encT idOf maxSkip
  have heqB := privRedB_equalPub_local (2 + 1) qep i
    (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1) blank hblank A
  have h1 := safePost_redFSPrivBothGen (dhScheme Dh) (rootPRNG C.F encPt) fs lam 1 qep tL i
    (validQ_unequalPubChall ⟨false, tL, i⟩) _ heqB (fun _ _ => trivial) qsm_chall_eq
  have h2 := safePost_redFSPrivBothGen (dhScheme Dh) (rootPRNG C.F encPt) fs lam 1 qep tL i
    (validQ_offClass ⟨false, tL, i⟩ (fun m : LibsignalMsgPublicPart × Plain ℓ => m.1))
    _ heqB (fun _ _ => trivial) qsm_chall_eq
  exact ⟨⟨SafePost.to_isQueryBoundP h1.1, ⟨i, SafePost.to_isQueryBoundP h2.1⟩⟩,
    ⟨SafePost.to_isQueryBoundP h1.2, ⟨i, SafePost.to_isQueryBoundP h2.2⟩⟩⟩

end Targets
end CryptoGames.LibsignalSM.Proofs.RestrictedReds
