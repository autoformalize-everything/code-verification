/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.LiftModelCapsAtomic  -- proof-setup: allow-public-import e2eKeyIndTargetIface and QueryBounded appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.ReSampDist  -- proof-setup: allow-public-import SampFn, reSampC and reSampR appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import unifSampR and atomicBaseRand appear in exported signatures
import Computational.Proofs.WordRAM.Form1.LiftCapTransfer2

/-!
# Macro-Free Re-Sampled Sampler & `CoinSwap` Coupling (`ReSampModelLink`, SC1)

Untrusted, proofs only. Provides:
1. `atomicSampFn` / `atomicSampFn_deq`: word-by-word atomic base sampler function (`w`-bit
   `.rand` draws) and its distributional equality to `atomicBaseSamplers ℓ Pt`.
2. `inlCoins`, `CoinSwap`, `coinSwap_eval_reSampC`, `coinSwap_eval_reSampR`: tree-level
   coin-swap coupling preserving `IsQueryBoundP` for every non-`.inl` predicate, plus
   `reSampR_keyInd_queryBounded_iff`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.ReSampModelLink

open OracleSpec OracleComp
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction iterM findML anyML
  mapML consumeFirstML foldML AtomicBaseUnif atomicBaseSamplers e2eKeyIndTargetIface)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand atomicSampR_deq)
open Computational.Proofs.WordRAM.Form1.LiftCapTransfer2 (isQueryBoundP_bind_of_zero
  isQueryBoundP_of_bind_of_zero)

/-! ## 1. Atomic macro-free sampler function -/

/-- Macro-free word-by-word atomic base sampler function (`w`-bit `.rand` draws, low bits kept). -/
@[expose] def atomicSampFn (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hw : 0 < w) :
    (s : (atomicBaseSamplers ℓ Pt).Samp) → ((atomicBaseSamplers ℓ Pt).sDom s).denote →
      ProbComp ((atomicBaseSamplers ℓ Pt).sTy s).denote :=
  fun s _ => unifSampR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) s

/-- `atomicSampFn ℓ Pt w hw` agrees in distribution (`=ᵈ`) with `atomicBaseSamplers ℓ Pt`. -/
theorem atomicSampFn_deq (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (w : ℕ) (hw : 0 < w) :
    ∀ s x, atomicSampFn ℓ Pt w hw s x =ᵈ (atomicBaseSamplers ℓ Pt).samp s x :=
  atomicSampR_deq w hw

/-! ## 2. Tree-level coin-swap coupling (`CoinSwap`) & game-query bound invariance -/

section CoinSwap

variable {ιW : Type} {W : OracleSpec ιW}

/-- Coin-forwarding implementation into the left `.inl` summand of `unifSpec + W`. -/
@[expose] def inlCoins : QueryImpl unifSpec (OracleComp (unifSpec + W)) :=
  fun n => liftM ((unifSpec + W).query (.inl n))

private theorem isQueryBoundP_inlCoins {α : Type} {P : (unifSpec + W).Domain → Prop}
    [DecidablePred P] (hP : ∀ n, ¬ P (.inl n)) (p : ProbComp α) :
    IsQueryBoundP (simulateQ (inlCoins (W := W)) p) P 0 := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n _ ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, inlCoins]
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (hP n), fun u => by simp [hP n, ih u]⟩

private theorem support_inlCoins {α : Type} (p : ProbComp α) :
    support (simulateQ (inlCoins (W := W)) p) = support p := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n _ ih =>
    ext a
    simp only [simulateQ_bind, simulateQ_spec_query, inlCoins, mem_support_bind_iff,
      mem_support_query, true_and, ih]

/-- Tree-level coupling on `OracleComp (unifSpec + W)` allowing coin-only `.inl` subcomputations
to be swapped whenever their supports coincide. Preserves `IsQueryBoundP` for **every** predicate
`P` vanishing on `.inl`. -/
inductive CoinSwap : {α : Type} → OracleComp (unifSpec + W) α → OracleComp (unifSpec + W) α → Prop
  | pure {α : Type} (x : α) : CoinSwap (pure x) (pure x)
  | query_bind {α : Type} (t : (unifSpec + W).Domain)
      {ka kb : (unifSpec + W).Range t → OracleComp (unifSpec + W) α} :
      (∀ u, CoinSwap (ka u) (kb u)) →
      CoinSwap ((liftM ((unifSpec + W).query t) : OracleComp (unifSpec + W) _) >>= ka)
        ((liftM ((unifSpec + W).query t) : OracleComp (unifSpec + W) _) >>= kb)
  | coin_bind {α β : Type} (p q : ProbComp β) (hsupp : support p = support q)
      {ka kb : β → OracleComp (unifSpec + W) α} :
      (∀ x, CoinSwap (ka x) (kb x)) →
      CoinSwap (simulateQ (inlCoins (W := W)) p >>= ka) (simulateQ (inlCoins (W := W)) q >>= kb)

theorem CoinSwap.refl {α : Type} (oa : OracleComp (unifSpec + W) α) : CoinSwap oa oa := by
  induction oa using OracleComp.inductionOn with
  | pure x => exact .pure x
  | query_bind t _ ih => exact .query_bind t ih

theorem CoinSwap.bind {α β : Type} {a b : OracleComp (unifSpec + W) α}
    {f g : α → OracleComp (unifSpec + W) β}
    (h : CoinSwap a b) (hfg : ∀ x, CoinSwap (f x) (g x)) : CoinSwap (a >>= f) (b >>= g) := by
  induction h with
  | pure x => simpa using hfg x
  | query_bind t _ ih => rw [bind_assoc, bind_assoc]; exact .query_bind t ih
  | coin_bind p q hsupp _ ih => rw [bind_assoc, bind_assoc]; exact .coin_bind p q hsupp ih

theorem CoinSwap.map {α β : Type} {a b : OracleComp (unifSpec + W) α}
    (h : CoinSwap a b) (f : α → β) : CoinSwap (f <$> a) (f <$> b) := by
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]; exact h.bind fun _ => .pure _

theorem CoinSwap.coin {α : Type} {p q : ProbComp α} (h : p =ᵈ q) :
    CoinSwap (simulateQ (inlCoins (W := W)) p) (simulateQ (inlCoins (W := W)) q) := by
  rw [← bind_pure (simulateQ (inlCoins (W := W)) p), ← bind_pure (simulateQ (inlCoins (W := W)) q)]
  exact .coin_bind p q (OracleComp.support_eq_of_evalDistEq h) fun x => .pure x

/-- **`CoinSwap` preserves `IsQueryBoundP` for every predicate `P` vanishing on `.inl`.** -/
theorem CoinSwap.isQueryBoundP_iff {α : Type} {a b : OracleComp (unifSpec + W) α}
    (h : CoinSwap a b) {P : (unifSpec + W).Domain → Prop} [DecidablePred P]
    (hP : ∀ n, ¬ P (.inl n)) :
    ∀ k : ℕ, IsQueryBoundP a P k ↔ IsQueryBoundP b P k := by
  induction h with
  | pure _ => intro _; exact Iff.rfl
  | query_bind t _ ih =>
    intro k
    rw [isQueryBoundP_query_bind_iff, isQueryBoundP_query_bind_iff]
    exact and_congr Iff.rfl (forall_congr' fun u => ih u _)
  | coin_bind p q hsupp _ ih =>
    intro k
    have hp0 := isQueryBoundP_inlCoins (W := W) hP p
    have hq0 := isQueryBoundP_inlCoins (W := W) hP q
    refine ⟨fun hL => isQueryBoundP_bind_of_zero hq0 fun x hx => ?_,
      fun hR => isQueryBoundP_bind_of_zero hp0 fun x hx => ?_⟩
    · rw [support_inlCoins, ← hsupp, ← support_inlCoins (W := W)] at hx
      exact (ih x k).1 (isQueryBoundP_of_bind_of_zero hp0 hL x hx)
    · rw [support_inlCoins, hsupp, ← support_inlCoins (W := W)] at hx
      exact (ih x k).2 (isQueryBoundP_of_bind_of_zero hq0 hR x hx)

theorem CoinSwap.iterM {α : Type} {f g : α → OracleComp (unifSpec + W) α}
    (h : ∀ a, CoinSwap (f a) (g a)) :
    ∀ (n : ℕ) (a : α), CoinSwap (iterM f n a) (iterM g n a)
  | 0, _ => .refl _
  | n + 1, a => (h a).bind fun b => CoinSwap.iterM h n b

theorem CoinSwap.findML {α : Type} {p q : α → OracleComp (unifSpec + W) Bool}
    (h : ∀ a, CoinSwap (p a) (q a)) :
    ∀ l : List α, CoinSwap (findML p l) (findML q l)
  | [] => .refl _
  | x :: xs => (h x).bind fun b => by cases b <;> simpa using (by
      first | exact CoinSwap.findML h xs | exact .refl _)

theorem CoinSwap.anyML {α : Type} {p q : α → OracleComp (unifSpec + W) Bool}
    (h : ∀ a, CoinSwap (p a) (q a)) :
    ∀ l : List α, CoinSwap (anyML p l) (anyML q l)
  | [] => .refl _
  | x :: xs => (h x).bind fun b => by cases b <;> simpa using (by
      first | exact CoinSwap.anyML h xs | exact .refl _)

theorem CoinSwap.mapML {α β : Type} {f g : α → OracleComp (unifSpec + W) β}
    (h : ∀ a, CoinSwap (f a) (g a)) :
    ∀ l : List α, CoinSwap (mapML f l) (mapML g l)
  | [] => .refl _
  | x :: xs => (h x).bind fun _ => (CoinSwap.mapML h xs).bind fun _ => .refl _

theorem CoinSwap.consumeFirstML {α : Type} {p q : α → OracleComp (unifSpec + W) Bool}
    (mark : α → α) (h : ∀ a, CoinSwap (p a) (q a)) :
    ∀ l : List α, CoinSwap (consumeFirstML p mark l) (consumeFirstML q mark l)
  | [] => .refl _
  | x :: xs => (h x).bind fun b => by cases b <;> simpa using (by
      first | exact (CoinSwap.consumeFirstML mark h xs).map _ | exact .refl _)

theorem CoinSwap.foldML {α β : Type} {f g : α → β → OracleComp (unifSpec + W) β}
    (h : ∀ a b, CoinSwap (f a b) (g a b)) :
    ∀ (b : β) (l : List α), CoinSwap (foldML f b l) (foldML g b l)
  | _, [] => .refl _
  | b, x :: xs => (h x b).bind fun b' => CoinSwap.foldML h b' xs

theorem CoinSwap.simulateQ_run {κ' : Type} {G' : OracleSpec κ'} {σ' : Type}
    {impl₁ impl₂ : QueryImpl G' (StateT σ' (OracleComp (unifSpec + W)))}
    (h : ∀ q s, CoinSwap ((impl₁ q).run s) ((impl₂ q).run s)) {α : Type}
    (oa : OracleComp G' α) (s : σ') :
    CoinSwap ((simulateQ impl₁ oa).run s) ((simulateQ impl₂ oa).run s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ => exact .refl _
  | query_bind t _ ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    exact (h t s).bind fun p => ih p.1 p.2

variable {S : Sig} {O : Ops S} {I : Iface S (unifSpec + W)} (f : SampFn I)

theorem coinSwap_eval_reSampC (hfwd : (fun n => I.fwdU n) = inlCoins (W := W))
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) (ρ : Env Γ) :
    CoinSwap ((reSampC f c).eval ρ) (c.eval ρ) := by
  induction c with
  | ret _ | query _ _ => exact .refl _
  | bind _ _ ihc ihk => exact (ihc ρ).bind fun x => ihk (.cons x ρ)
  | ite _ _ _ ihc ihd => simp only [reSampC, Comp.eval]; split <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt _ _ _ ihn ihs => simp only [reSampC, Comp.eval]; split <;> [exact ihn ρ; exact ihs _]
  | caseSum _ _ _ ihl ihr => simp only [reSampC, Comp.eval]; split <;> [exact ihl _; exact ihr _]
  | sample s e =>
    simp only [reSampC, Comp.eval, Iface.liftP, reSampI, hfwd]
    exact CoinSwap.coin (hf s (e.eval ρ))
  | iter n e _ ih => exact CoinSwap.iterM (fun a => ih (.cons a ρ)) n (e.eval ρ)
  | findM _ _ _ ih => exact CoinSwap.findML (fun x => ih (.cons x ρ)) _
  | anyM _ _ _ ih => exact CoinSwap.anyML (fun x => ih (.cons x ρ)) _
  | mapM _ _ _ ih => exact CoinSwap.mapML (fun x => ih (.cons x ρ)) _
  | consumeFirstM _ _ _ _ ih => exact CoinSwap.consumeFirstML _ (fun x => ih (.cons x ρ)) _
  | foldM _ _ _ _ ih => exact CoinSwap.foldML (fun x acc => ih (.cons x (.cons acc ρ))) _ _

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

theorem coinSwap_eval_reSampR (hfwd : (fun n => I.fwdU n) = inlCoins (W := W))
    (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    CoinSwap ((reSampR f R).eval Adv x) (R.eval Adv x) := by
  refine (coinSwap_eval_reSampC f hfwd hf R.init _).bind fun ⟨a, s⟩ => ?_
  refine (CoinSwap.simulateQ_run (fun q _ => ?_) (Adv a) s).bind fun ⟨_, _⟩ =>
    coinSwap_eval_reSampC f hfwd hf R.finish _
  rcases q with _ | _
  · exact .refl _
  · exact (coinSwap_eval_reSampC f hfwd hf R.handle _).bind fun _ => .refl _

/-- **`SignalPqxdh.QueryBounded` invariance** under `reSampR` on `e2eKeyIndTargetIface`. -/
theorem reSampR_keyInd_queryBounded_iff {S : SignalPqxdh.Setup} {ℓ : ℕ} {Pt : Type}
    {O : Ops (_root_.ReductionDsl.atomicSig ℓ Pt)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (_root_.ReductionDsl.atomicSig ℓ Pt) G}
    {rIn aIn aOut : Ty (_root_.ReductionDsl.atomicSig ℓ Pt)}
    (f : SampFn (e2eKeyIndTargetIface S ℓ Pt))
    (hf : ∀ s x, f s x =ᵈ (e2eKeyIndTargetIface S ℓ Pt).smp.samp s x)
    (R : CostedReduction O (e2eKeyIndTargetIface S ℓ Pt) G Cd rIn aIn aOut .bool)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    (b : SignalPqxdh.QueryBudget) :
    SignalPqxdh.QueryBounded (⟨(reSampR f R).eval Adv x⟩ : SignalPqxdh.KeyIndAdversary S) b ↔
      SignalPqxdh.QueryBounded (⟨R.eval Adv x⟩ : SignalPqxdh.KeyIndAdversary S) b := by
  have hCS := coinSwap_eval_reSampR f rfl hf R Adv x
  refine and_congr (hCS.isQueryBoundP_iff (fun _ => by simp [SignalPqxdh.isKeyIndRoQuery]) b.q_ro)
    (and_congr (hCS.isQueryBoundP_iff (fun _ => by simp [SignalPqxdh.isKeyIndSendQuery]) S.N_send_tot)
    (and_congr (hCS.isQueryBoundP_iff (fun _ => by simp [SignalPqxdh.isKeyIndRecvQuery]) S.N_recv_tot)
    (and_congr (hCS.isQueryBoundP_iff (fun _ => by simp [SignalPqxdh.isGameQuery]) b.q_total)
      (hCS.isQueryBoundP_iff (fun _ => by simp [SignalPqxdh.isKeyIndOnlineQuery]) b.q_on))))

end CoinSwap

end Computational.Proofs.WordRAM.Form1.ReSampModelLink
