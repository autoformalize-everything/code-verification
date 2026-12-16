/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Linux.Effects
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.Shallow.Origins

/-!
# Constant-Time Call-Site Composition & Public-Layout Discharge (`ProofLib.V4.Shallow`)

- **Layer / Role**: ISA-agnostic shallow verification layer (`prooflib-core`, `Role::Proof`,
  zero `Arm64` and zero target-ISA imports).
- **Exports**:
  - `AsmCore.ctTrace?` / `AsmCore.ctTraceEquiv` algebraic composition lemmas (`nil`, `cons`,
    `append`, `flatten`, `flatMap`, `replicate`, `refl_of_clean`, `symm`, `trans`).
  - `CtCallSummary` combinators (`empty`, `reparam`, `ofCleanEffect`, `ofCleanTrace`, `seq`,
    `seqList`, `cond`, `loop`, `composeTrace_noninterference`) preserving `∀ pub, ∃ ctDelta, ∀ sec`.
  - `PublicLayout` relation on `Origins`, preservation across all `MemState` operations, and
    public-address / offset discharge lemmas for `AsmCore.Effect` and `LeakEvent`.
  - `CtCallStep`, `ct_call_site_step`, and `wpOp_ct_leak_erased_collapse` bridging
    `CtCallSummary`, `PublicLayout`, and `V4Arch.emitLeak`.
-/

namespace ProofLib.V4.Shallow

open ProofLib.V4

public section

/-! ## 1. `AsmCore.ctTrace?` & `AsmCore.ctTraceEquiv` Composition Helpers -/

section TraceHelpers
variable {DivW : Type}

theorem ctTrace?_nil :
    AsmCore.ctTrace? ([] : List (AsmCore.Effect DivW)) = some [] := rfl

theorem ctTrace?_cons (e : AsmCore.Effect DivW) (tr : List (AsmCore.Effect DivW)) :
    AsmCore.ctTrace? (e :: tr) =
      (do let e' ← AsmCore.ctEffect? e; let tr' ← AsmCore.ctTrace? tr; pure (e' :: tr')) := by
  simp [AsmCore.ctTrace?, List.mapM_cons]

theorem ctTrace?_cons_some {e e' : AsmCore.Effect DivW} {tr tr' : List (AsmCore.Effect DivW)}
    (he : AsmCore.ctEffect? e = some e') (ht : AsmCore.ctTrace? tr = some tr') :
    AsmCore.ctTrace? (e :: tr) = some (e' :: tr') := by
  rw [ctTrace?_cons, he, ht]; rfl

theorem ctTrace?_singleton {e e' : AsmCore.Effect DivW} (he : AsmCore.ctEffect? e = some e') :
    AsmCore.ctTrace? [e] = some [e'] :=
  ctTrace?_cons_some he ctTrace?_nil

theorem ctTrace?_append (tr₁ tr₂ : List (AsmCore.Effect DivW)) :
    AsmCore.ctTrace? (tr₁ ++ tr₂) =
      match AsmCore.ctTrace? tr₁, AsmCore.ctTrace? tr₂ with
      | some t₁, some t₂ => some (t₁ ++ t₂)
      | _, _ => none := by
  induction tr₁ with
  | nil => simp only [List.nil_append, ctTrace?_nil]; cases AsmCore.ctTrace? tr₂ <;> rfl
  | cons e rest ih =>
      simp only [List.cons_append, ctTrace?_cons, ih]
      cases AsmCore.ctEffect? e with
      | none => rfl
      | some e' =>
          cases AsmCore.ctTrace? rest with
          | none => rfl
          | some t₁ => cases AsmCore.ctTrace? tr₂ <;> rfl

theorem ctTrace?_append_some {tr₁ tr₂ t₁ t₂ : List (AsmCore.Effect DivW)}
    (h₁ : AsmCore.ctTrace? tr₁ = some t₁) (h₂ : AsmCore.ctTrace? tr₂ = some t₂) :
    AsmCore.ctTrace? (tr₁ ++ tr₂) = some (t₁ ++ t₂) := by
  rw [ctTrace?_append, h₁, h₂]

theorem ctTrace?_replicate (n : Nat) {e e' : AsmCore.Effect DivW}
    (he : AsmCore.ctEffect? e = some e') :
    AsmCore.ctTrace? (List.replicate n e) = some (List.replicate n e') := by
  induction n with
  | zero => exact ctTrace?_nil
  | succ k ih => simp only [List.replicate_succ]; exact ctTrace?_cons_some he ih

theorem ctTrace?_flatten (trs : List (List (AsmCore.Effect DivW)))
    (h : ∀ tr ∈ trs, ∃ t, AsmCore.ctTrace? tr = some t) :
    ∃ t, AsmCore.ctTrace? trs.flatten = some t := by
  induction trs with
  | nil => exact ⟨[], ctTrace?_nil⟩
  | cons tr rest ih =>
      obtain ⟨t₁, ht₁⟩ := h tr (by simp)
      obtain ⟨t₂, ht₂⟩ := ih (fun tr' hmem => h tr' (List.mem_cons_of_mem _ hmem))
      exact ⟨t₁ ++ t₂, by simp only [List.flatten_cons]; exact ctTrace?_append_some ht₁ ht₂⟩

theorem ctTrace?_flatMap {α : Type} (xs : List α) (f : α → List (AsmCore.Effect DivW))
    (h : ∀ x ∈ xs, ∃ t, AsmCore.ctTrace? (f x) = some t) :
    ∃ t, AsmCore.ctTrace? (xs.flatMap f) = some t := by
  induction xs with
  | nil => exact ⟨[], ctTrace?_nil⟩
  | cons x rest ih =>
      obtain ⟨t₁, ht₁⟩ := h x (by simp)
      obtain ⟨t₂, ht₂⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      exact ⟨t₁ ++ t₂, by simp only [List.flatMap_cons]; exact ctTrace?_append_some ht₁ ht₂⟩

theorem ctTraceEquiv_nil : AsmCore.ctTraceEquiv ([] : List (AsmCore.Effect DivW)) [] :=
  ⟨[], ctTrace?_nil, ctTrace?_nil⟩

theorem ctTraceEquiv_refl_of_clean {tr : List (AsmCore.Effect DivW)}
    (h : ∃ t, AsmCore.ctTrace? tr = some t) : AsmCore.ctTraceEquiv tr tr := by
  rcases h with ⟨t, ht⟩; exact ⟨t, ht, ht⟩

theorem ctTraceEquiv_of_eq_of_clean {tr₁ tr₂ : List (AsmCore.Effect DivW)}
    (heq : tr₁ = tr₂) (hclean : ∃ t, AsmCore.ctTrace? tr₁ = some t) :
    AsmCore.ctTraceEquiv tr₁ tr₂ := by
  subst heq; exact ctTraceEquiv_refl_of_clean hclean

theorem ctTraceEquiv_symm {tr₁ tr₂ : List (AsmCore.Effect DivW)}
    (h : AsmCore.ctTraceEquiv tr₁ tr₂) : AsmCore.ctTraceEquiv tr₂ tr₁ := by
  rcases h with ⟨t, h₁, h₂⟩; exact ⟨t, h₂, h₁⟩

theorem ctTraceEquiv_trans {tr₁ tr₂ tr₃ : List (AsmCore.Effect DivW)}
    (h₁₂ : AsmCore.ctTraceEquiv tr₁ tr₂) (h₂₃ : AsmCore.ctTraceEquiv tr₂ tr₃) :
    AsmCore.ctTraceEquiv tr₁ tr₃ := by
  rcases h₁₂ with ⟨t₁, h₁, h₂⟩; rcases h₂₃ with ⟨t₂, h₂', h₃⟩
  rw [h₂] at h₂'; cases h₂'; exact ⟨t₁, h₁, h₃⟩

theorem ctTraceEquiv_cons {e₁ e₂ : AsmCore.Effect DivW} {tr₁ tr₂ : List (AsmCore.Effect DivW)}
    (he : AsmCore.ctEffectEquiv e₁ e₂) (ht : AsmCore.ctTraceEquiv tr₁ tr₂) :
    AsmCore.ctTraceEquiv (e₁ :: tr₁) (e₂ :: tr₂) := by
  rcases he with ⟨e', he₁, he₂⟩; rcases ht with ⟨t', ht₁, ht₂⟩
  exact ⟨e' :: t', ctTrace?_cons_some he₁ ht₁, ctTrace?_cons_some he₂ ht₂⟩

theorem ctTraceEquiv_append {tr₁a tr₁b tr₂a tr₂b : List (AsmCore.Effect DivW)}
    (ha : AsmCore.ctTraceEquiv tr₁a tr₂a) (hb : AsmCore.ctTraceEquiv tr₁b tr₂b) :
    AsmCore.ctTraceEquiv (tr₁a ++ tr₁b) (tr₂a ++ tr₂b) := by
  rcases ha with ⟨ta, h₁a, h₂a⟩; rcases hb with ⟨tb, h₁b, h₂b⟩
  exact ⟨ta ++ tb, ctTrace?_append_some h₁a h₁b, ctTrace?_append_some h₂a h₂b⟩

end TraceHelpers

/-! ## 2. `CtCallSummary` Compositional Combinators -/

/-- Zero-effect identity `CtCallSummary`. -/
@[expose] def CtCallSummary.empty {Pub Sec : Type} (DivW : Type) :
    CtCallSummary Pub Sec DivW where
  ctDelta := fun _ => []
  summary := fun _ _ =>
    { params := [], pre := fun _ _ _ => True
      post := fun _ _ _ rets outs fresh => rets = [] ∧ outs = [] ∧ fresh = []
      consumed := [], ctDelta := some [] }
  ctDelta_eq := fun _ _ => rfl
  ctDelta_clean := fun _ => ⟨[], ctTrace?_nil⟩

/-- Contravariantly reparameterize the public and secret input spaces of a `CtCallSummary`. -/
@[expose] def CtCallSummary.reparam {Pub Pub' Sec Sec' DivW : Type}
    (fPub : Pub' → Pub) (fSec : Sec' → Sec) (S : CtCallSummary Pub Sec DivW) :
    CtCallSummary Pub' Sec' DivW where
  ctDelta := fun pub' => S.ctDelta (fPub pub')
  summary := fun pub' sec' => S.summary (fPub pub') (fSec sec')
  ctDelta_eq := fun pub' sec' => S.ctDelta_eq (fPub pub') (fSec sec')
  ctDelta_clean := fun pub' => S.ctDelta_clean (fPub pub')

section CtCombinators
variable {Pub Sec DivW : Type}

/-- Lift a public clean trace `Pub → List (AsmCore.Effect DivW)` into a `CtCallSummary`. -/
@[expose] def CtCallSummary.ofCleanTrace
    (delta : Pub → List (AsmCore.Effect DivW))
    (hclean : ∀ pub, ∃ t, AsmCore.ctTrace? (delta pub) = some t)
    (base : Pub → Sec → CallSummary DivW := fun _ _ =>
      { params := [], pre := fun _ _ _ => True, post := fun _ _ _ _ _ _ => True }) :
    CtCallSummary Pub Sec DivW where
  ctDelta := delta
  summary := fun pub sec => { base pub sec with ctDelta := some (delta pub) }
  ctDelta_eq := fun _ _ => rfl
  ctDelta_clean := hclean

/-- Lift a single public clean effect `Pub → AsmCore.Effect DivW` into a `CtCallSummary`. -/
@[expose] def CtCallSummary.ofCleanEffect
    (eff : Pub → AsmCore.Effect DivW)
    (hclean : ∀ pub, ∃ e', AsmCore.ctEffect? (eff pub) = some e')
    (base : Pub → Sec → CallSummary DivW := fun _ _ =>
      { params := [], pre := fun _ _ _ => True, post := fun _ _ _ _ _ _ => True }) :
    CtCallSummary Pub Sec DivW :=
  CtCallSummary.ofCleanTrace (fun pub => [eff pub])
    (fun pub => by obtain ⟨e', he'⟩ := hclean pub; exact ⟨[e'], ctTrace?_singleton he'⟩)
    base

/-- Sequential composition of two `CtCallSummary`s, concatenating their public `ctDelta` traces
    and pairing their parameter slices, preconditions, postconditions, and consumed indices. -/
@[expose] def CtCallSummary.seq (S₁ S₂ : CtCallSummary Pub Sec DivW) :
    CtCallSummary Pub Sec DivW where
  ctDelta := fun pub => S₁.ctDelta pub ++ S₂.ctDelta pub
  summary := fun pub sec =>
    let c₁ := S₁.summary pub sec
    let c₂ := S₂.summary pub sec
    { params := c₁.params ++ c₂.params
      pre := fun args ext ins =>
        c₁.pre args (ext.take c₁.params.length) (ins.take c₁.params.length) ∧
        c₂.pre args (ext.drop c₁.params.length) (ins.drop c₁.params.length)
      post := fun args ext ins rets outs fresh =>
        ∃ rets₁ rets₂ outs₁ outs₂ fresh₁ fresh₂,
          rets = rets₁ ++ rets₂ ∧ outs = outs₁ ++ outs₂ ∧ fresh = fresh₁ ++ fresh₂ ∧
          c₁.post args (ext.take c₁.params.length) (ins.take c₁.params.length)
            rets₁ outs₁ fresh₁ ∧
          c₂.post args (ext.drop c₁.params.length) (ins.drop c₁.params.length)
            rets₂ outs₂ fresh₂
      consumed := c₁.consumed ++ c₂.consumed.map (· + c₁.params.length)
      ctDelta := some (S₁.ctDelta pub ++ S₂.ctDelta pub) }
  ctDelta_eq := fun _ _ => rfl
  ctDelta_clean := fun pub => by
    obtain ⟨t₁, ht₁⟩ := S₁.ctDelta_clean pub; obtain ⟨t₂, ht₂⟩ := S₂.ctDelta_clean pub
    exact ⟨t₁ ++ t₂, ctTrace?_append_some ht₁ ht₂⟩

theorem CtCallSummary.seq_ctDelta (S₁ S₂ : CtCallSummary Pub Sec DivW) (pub : Pub) :
    (S₁.seq S₂).ctDelta pub = S₁.ctDelta pub ++ S₂.ctDelta pub := rfl

theorem CtCallSummary.seq_sound (S₁ S₂ : CtCallSummary Pub Sec DivW) :
    ∀ pub : Pub, ∃ δ : List (AsmCore.Effect DivW),
      δ = S₁.ctDelta pub ++ S₂.ctDelta pub ∧ AsmCore.ctTraceEquiv δ δ ∧
      ∀ sec : Sec, ((S₁.seq S₂).summary pub sec).ctDelta = some δ :=
  fun pub => ⟨S₁.ctDelta pub ++ S₂.ctDelta pub, rfl,
    ctTraceEquiv_refl_of_clean ((S₁.seq S₂).ctDelta_clean pub),
    fun sec => (S₁.seq S₂).ctDelta_eq pub sec⟩

theorem ctCallSummary_seq_noninterference (S₁ S₂ : CtCallSummary Pub Sec DivW)
    (pub : Pub) (sec₁ sec₂ : Sec) (tr₁ tr₂ : List (AsmCore.Effect DivW))
    (h₁ : ((S₁.seq S₂).summary pub sec₁).ctDelta = some tr₁)
    (h₂ : ((S₁.seq S₂).summary pub sec₂).ctDelta = some tr₂) :
    AsmCore.ctTraceEquiv tr₁ tr₂ :=
  (S₁.seq S₂).noninterference pub sec₁ sec₂ tr₁ tr₂ h₁ h₂

/-- N-ary sequential composition of a list of `CtCallSummary`s with flattened clean `ctDelta`. -/
@[expose] def CtCallSummary.seqList :
    List (CtCallSummary Pub Sec DivW) → CtCallSummary Pub Sec DivW
  | [] => CtCallSummary.empty DivW
  | S :: rest => S.seq (CtCallSummary.seqList rest)

theorem CtCallSummary.seqList_ctDelta (Ss : List (CtCallSummary Pub Sec DivW)) (pub : Pub) :
    (CtCallSummary.seqList Ss).ctDelta pub = Ss.flatMap (fun S => S.ctDelta pub) := by
  induction Ss with
  | nil => rfl
  | cons S rest ih => simp only [CtCallSummary.seqList, CtCallSummary.seq_ctDelta, List.flatMap_cons, ih]

theorem CtCallSummary.seqList_sound (Ss : List (CtCallSummary Pub Sec DivW)) :
    ∀ pub : Pub, ∃ δ : List (AsmCore.Effect DivW),
      δ = Ss.flatMap (fun S => S.ctDelta pub) ∧ AsmCore.ctTraceEquiv δ δ ∧
      ∀ sec : Sec, ((CtCallSummary.seqList Ss).summary pub sec).ctDelta = some δ :=
  fun pub => ⟨(CtCallSummary.seqList Ss).ctDelta pub, CtCallSummary.seqList_ctDelta Ss pub,
    ctTraceEquiv_refl_of_clean ((CtCallSummary.seqList Ss).ctDelta_clean pub),
    fun sec => (CtCallSummary.seqList Ss).ctDelta_eq pub sec⟩

theorem CtCallSummary.seqList_noninterference (Ss : List (CtCallSummary Pub Sec DivW))
    (pub : Pub) (sec₁ sec₂ : Sec) (tr₁ tr₂ : List (AsmCore.Effect DivW))
    (h₁ : ((CtCallSummary.seqList Ss).summary pub sec₁).ctDelta = some tr₁)
    (h₂ : ((CtCallSummary.seqList Ss).summary pub sec₂).ctDelta = some tr₂) :
    AsmCore.ctTraceEquiv tr₁ tr₂ :=
  (CtCallSummary.seqList Ss).noninterference pub sec₁ sec₂ tr₁ tr₂ h₁ h₂

/-- Public-condition branching between two `CtCallSummary`s. -/
@[expose] def CtCallSummary.cond (c : Pub → Bool) (S₁ S₂ : CtCallSummary Pub Sec DivW) :
    CtCallSummary Pub Sec DivW where
  ctDelta := fun pub => if c pub then S₁.ctDelta pub else S₂.ctDelta pub
  summary := fun pub sec => if c pub then S₁.summary pub sec else S₂.summary pub sec
  ctDelta_eq := fun pub sec => by
    by_cases hc : c pub = true <;> simp [hc, S₁.ctDelta_eq, S₂.ctDelta_eq]
  ctDelta_clean := fun pub => by
    by_cases hc : c pub = true
    · simp [hc]; exact S₁.ctDelta_clean pub
    · simp [hc]; exact S₂.ctDelta_clean pub

theorem CtCallSummary.cond_true (c : Pub → Bool) (S₁ S₂ : CtCallSummary Pub Sec DivW)
    {pub : Pub} (hc : c pub = true) :
    (CtCallSummary.cond c S₁ S₂).ctDelta pub = S₁.ctDelta pub := by
  simp [CtCallSummary.cond, hc]

theorem CtCallSummary.cond_false (c : Pub → Bool) (S₁ S₂ : CtCallSummary Pub Sec DivW)
    {pub : Pub} (hc : c pub = false) :
    (CtCallSummary.cond c S₁ S₂).ctDelta pub = S₂.ctDelta pub := by
  simp [CtCallSummary.cond, hc]

/-- Public-iteration-count loop of `CtCallSummary` steps over `List.range (iters pub)`. -/
@[expose] def CtCallSummary.loop (iters : Pub → Nat) (step : Nat → CtCallSummary Pub Sec DivW) :
    CtCallSummary Pub Sec DivW where
  ctDelta := fun pub => (List.range (iters pub)).flatMap (fun i => (step i).ctDelta pub)
  summary := fun pub sec =>
    (CtCallSummary.seqList ((List.range (iters pub)).map step)).summary pub sec
  ctDelta_eq := fun pub sec => by
    rw [(CtCallSummary.seqList ((List.range (iters pub)).map step)).ctDelta_eq pub sec]
    rw [CtCallSummary.seqList_ctDelta, List.flatMap_map]
  ctDelta_clean := fun pub =>
    ctTrace?_flatMap (List.range (iters pub)) (fun i => (step i).ctDelta pub)
      (fun i _ => (step i).ctDelta_clean pub)

theorem CtCallSummary.loop_zero (iters : Pub → Nat) (step : Nat → CtCallSummary Pub Sec DivW)
    {pub : Pub} (hz : iters pub = 0) :
    (CtCallSummary.loop iters step).ctDelta pub = [] := by
  simp [CtCallSummary.loop, hz]

theorem CtCallSummary.loop_succ (iters : Pub → Nat) (step : Nat → CtCallSummary Pub Sec DivW)
    {pub : Pub} {n : Nat} (hs : iters pub = n + 1) :
    (CtCallSummary.loop iters step).ctDelta pub =
      (List.range n).flatMap (fun i => (step i).ctDelta pub) ++ (step n).ctDelta pub := by
  simp [CtCallSummary.loop, hs, List.range_succ, List.flatMap_append]

theorem CtCallSummary.loop_noninterference (iters : Pub → Nat)
    (step : Nat → CtCallSummary Pub Sec DivW)
    (pub : Pub) (sec₁ sec₂ : Sec) (tr₁ tr₂ : List (AsmCore.Effect DivW))
    (h₁ : ((CtCallSummary.loop iters step).summary pub sec₁).ctDelta = some tr₁)
    (h₂ : ((CtCallSummary.loop iters step).summary pub sec₂).ctDelta = some tr₂) :
    AsmCore.ctTraceEquiv tr₁ tr₂ :=
  (CtCallSummary.loop iters step).noninterference pub sec₁ sec₂ tr₁ tr₂ h₁ h₂

end CtCombinators

/-- Discharge `AsmCore.ctTraceEquiv (tr₁a ++ tr₁b) (tr₂a ++ tr₂b)` directly from two
    `CtCallSummary` call-site hypotheses (even across distinct public/secret input types). -/
theorem CtCallSummary.composeTrace_noninterference {Pub₁ Sec₁ Pub₂ Sec₂ DivW : Type}
    (S₁ : CtCallSummary Pub₁ Sec₁ DivW) (S₂ : CtCallSummary Pub₂ Sec₂ DivW)
    (pub₁ : Pub₁) (sec₁a sec₁b : Sec₁) (pub₂ : Pub₂) (sec₂a sec₂b : Sec₂)
    (tr₁a tr₁b tr₂a tr₂b : List (AsmCore.Effect DivW))
    (h₁a : (S₁.summary pub₁ sec₁a).ctDelta = some tr₁a)
    (h₁b : (S₂.summary pub₂ sec₂a).ctDelta = some tr₁b)
    (h₂a : (S₁.summary pub₁ sec₁b).ctDelta = some tr₂a)
    (h₂b : (S₂.summary pub₂ sec₂b).ctDelta = some tr₂b) :
    AsmCore.ctTraceEquiv (tr₁a ++ tr₁b) (tr₂a ++ tr₂b) :=
  ctTraceEquiv_append
    (S₁.noninterference pub₁ sec₁a sec₁b tr₁a tr₂a h₁a h₂a)
    (S₂.noninterference pub₂ sec₂a sec₂b tr₁b tr₂b h₁b h₂b)

/-! ## 3. Public-Layout & Public-Address Offset Discharge Helpers -/

/-- Two origin tables share a public layout when every live origin present at the same
    `OriginId` has the exact same `(base, len)` extent. -/
@[expose] def PublicLayout (os₁ os₂ : Origins) : Prop :=
  ∀ (i : OriginId) (o₁ o₂ : Origin),
    os₁[i]? = some (some o₁) → os₂[i]? = some (some o₂) → o₁.ext = o₂.ext

theorem PublicLayout.refl (os : Origins) : PublicLayout os os := by
  intro i o₁ o₂ h₁ h₂; rw [h₁] at h₂; cases h₂; rfl

theorem PublicLayout.symm {os₁ os₂ : Origins} (h : PublicLayout os₁ os₂) :
    PublicLayout os₂ os₁ :=
  fun i o₂ o₁ h₂ h₁ => (h i o₁ o₂ h₁ h₂).symm

theorem PublicLayout.of_origins_eq {os₁ os₂ : Origins} (h : os₁ = os₂) :
    PublicLayout os₁ os₂ := by
  subst h; exact PublicLayout.refl _

theorem PublicLayout.base_eq {os₁ os₂ : Origins} (h : PublicLayout os₁ os₂)
    {i : OriginId} {o₁ o₂ : Origin}
    (h₁ : os₁[i]? = some (some o₁)) (h₂ : os₂[i]? = some (some o₂)) :
    o₁.ext.base = o₂.ext.base :=
  congrArg Extent.base (h i o₁ o₂ h₁ h₂)

theorem PublicLayout.len_eq {os₁ os₂ : Origins} (h : PublicLayout os₁ os₂)
    {i : OriginId} {o₁ o₂ : Origin}
    (h₁ : os₁[i]? = some (some o₁)) (h₂ : os₂[i]? = some (some o₂)) :
    o₁.ext.len = o₂.ext.len :=
  congrArg Extent.len (h i o₁ o₂ h₁ h₂)

private theorem getElem?_free_some {st : MemState} {oid i : OriginId} {o : Origin}
    (h : (st.free oid).origins[i]? = some (some o)) : st.origins[i]? = some (some o) := by
  simp only [MemState.free] at h
  by_cases heq : oid = i
  · subst heq
    by_cases hlt : oid < st.origins.length
    · simp [List.getElem?_set_self hlt] at h
    · have hnone : (st.origins.set oid none)[oid]? = none :=
        List.getElem?_eq_none (by rw [List.length_set]; exact Nat.le_of_not_lt hlt)
      rw [hnone] at h; cases h
  · rwa [List.getElem?_set_ne heq] at h

private theorem getElem?_applyConsumed_some (st : MemState) (σ : List Slice) :
    ∀ (consumed : List Nat) {i : OriginId} {o : Origin},
      (st.applyConsumed σ consumed).origins[i]? = some (some o) → st.origins[i]? = some (some o)
  | [], _, _, h => h
  | k :: ks, i, o, h => by
      simp only [MemState.applyConsumed] at h
      cases hσ : σ[k]? with
      | none => rw [hσ] at h; exact getElem?_applyConsumed_some st σ ks h
      | some s =>
          rw [hσ] at h
          exact getElem?_free_some (getElem?_applyConsumed_some (st.free s.origin) σ ks h)

private theorem applyFresh_origins_length (st : MemState) :
    ∀ (fresh : List (Origin × Bytes)),
      (st.applyFresh fresh).origins.length = st.origins.length + fresh.length
  | [] => by simp [MemState.applyFresh]
  | (o, bs) :: rest => by
      simp only [MemState.applyFresh]
      rw [applyFresh_origins_length (st.alloc o bs).1 rest]
      simp [MemState.alloc]; omega

private theorem applyCall_origins_length (st : MemState) (ps : List Bool) (σ : List Slice)
    (outs : List Bytes) (consumed : List Nat) (fresh : List (Origin × Bytes)) :
    (st.applyCall ps σ outs consumed fresh).origins.length = st.origins.length + fresh.length := by
  simp only [MemState.applyCall]
  rw [applyFresh_origins_length, applyConsumed_origins_length, applyWrites_origins]

section LayoutPreservation
variable {st₁ st₂ : MemState}

theorem PublicLayout.preserve_writeOrigin (h : PublicLayout st₁.origins st₂.origins)
    (oid₁ oid₂ : OriginId) (bs₁ bs₂ : Bytes) :
    PublicLayout (st₁.writeOrigin oid₁ bs₁).origins (st₂.writeOrigin oid₂ bs₂).origins := h

theorem PublicLayout.preserve_writeSlice (h : PublicLayout st₁.origins st₂.origins)
    (s₁ s₂ : Slice) (bs₁ bs₂ : Bytes) :
    PublicLayout (st₁.writeSlice s₁ bs₁).origins (st₂.writeSlice s₂ bs₂).origins := h

theorem PublicLayout.preserve_storeVal (h : PublicLayout st₁.origins st₂.origins)
    (w₁ w₂ : MemW) (s₁ s₂ : Slice) (v₁ v₂ : Val) :
    PublicLayout (st₁.storeVal w₁ s₁ v₁).origins (st₂.storeVal w₂ s₂ v₂).origins := h

theorem PublicLayout.preserve_applyWrites (h : PublicLayout st₁.origins st₂.origins)
    (ps₁ ps₂ : List Bool) (σ₁ σ₂ : List Slice) (outs₁ outs₂ : List Bytes) :
    PublicLayout (st₁.applyWrites ps₁ σ₁ outs₁).origins (st₂.applyWrites ps₂ σ₂ outs₂).origins := by
  rw [applyWrites_origins, applyWrites_origins]; exact h

theorem PublicLayout.preserve_free_pair (h : PublicLayout st₁.origins st₂.origins)
    (oid₁ oid₂ : OriginId) :
    PublicLayout (st₁.free oid₁).origins (st₂.free oid₂).origins :=
  fun i o₁ o₂ h₁ h₂ => h i o₁ o₂ (getElem?_free_some h₁) (getElem?_free_some h₂)

theorem PublicLayout.preserve_free (h : PublicLayout st₁.origins st₂.origins) (oid : OriginId) :
    PublicLayout (st₁.free oid).origins (st₂.free oid).origins :=
  h.preserve_free_pair oid oid

theorem PublicLayout.preserve_applyConsumed (h : PublicLayout st₁.origins st₂.origins)
    (σ₁ σ₂ : List Slice) (consumed₁ consumed₂ : List Nat) :
    PublicLayout
      (st₁.applyConsumed σ₁ consumed₁).origins (st₂.applyConsumed σ₂ consumed₂).origins :=
  fun i o₁ o₂ h₁ h₂ =>
    h i o₁ o₂ (getElem?_applyConsumed_some st₁ σ₁ consumed₁ h₁)
      (getElem?_applyConsumed_some st₂ σ₂ consumed₂ h₂)

theorem PublicLayout.preserve_alloc (h : PublicLayout st₁.origins st₂.origins)
    (hlen : st₁.origins.length = st₂.origins.length)
    {o₁ o₂ : Origin} (hext : o₁.ext = o₂.ext) (bs₁ bs₂ : Bytes) :
    PublicLayout (st₁.alloc o₁ bs₁).1.origins (st₂.alloc o₂ bs₂).1.origins := by
  intro i x₁ x₂ h₁ h₂
  simp only [MemState.alloc] at h₁ h₂
  by_cases hlt : i < st₁.origins.length
  · rw [List.getElem?_append_left hlt] at h₁
    rw [List.getElem?_append_left (hlen ▸ hlt)] at h₂
    exact h i x₁ x₂ h₁ h₂
  · have hge₁ : st₁.origins.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge₁] at h₁
    rw [List.getElem?_append_right (hlen ▸ hge₁)] at h₂
    have hi : i - st₁.origins.length = 0 := by
      cases hk : i - st₁.origins.length with
      | zero => rfl
      | succ m => rw [hk] at h₁; simp at h₁
    have hi₂ : i - st₂.origins.length = 0 := by rw [← hlen]; exact hi
    rw [hi] at h₁; rw [hi₂] at h₂
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h₁ h₂
    subst h₁; subst h₂; exact hext

end LayoutPreservation

theorem PublicLayout.preserve_applyFresh :
    ∀ {st₁ st₂ : MemState} (_h : PublicLayout st₁.origins st₂.origins)
      (_hlen : st₁.origins.length = st₂.origins.length)
      (fresh₁ fresh₂ : List (Origin × Bytes))
      (_hfresh : fresh₁.map (fun p => p.1.ext) = fresh₂.map (fun p => p.1.ext)),
      PublicLayout (st₁.applyFresh fresh₁).origins (st₂.applyFresh fresh₂).origins
  | _, _, h, _, [], [], _ => h
  | _, _, _, _, [], _ :: _, hfresh => by cases hfresh
  | _, _, _, _, _ :: _, [], hfresh => by cases hfresh
  | st₁, st₂, h, hlen, (o₁, bs₁) :: rest₁, (o₂, bs₂) :: rest₂, hfresh => by
      simp only [List.map_cons, List.cons.injEq] at hfresh
      rcases hfresh with ⟨hext, hrest⟩
      simp only [MemState.applyFresh]
      apply PublicLayout.preserve_applyFresh (h.preserve_alloc hlen hext bs₁ bs₂) _ rest₁ rest₂ hrest
      simp [MemState.alloc, hlen]

theorem PublicLayout.preserve_applyCall {st₁ st₂ : MemState}
    (h : PublicLayout st₁.origins st₂.origins) (hlen : st₁.origins.length = st₂.origins.length)
    (ps₁ ps₂ : List Bool) (σ₁ σ₂ : List Slice) (outs₁ outs₂ : List Bytes)
    (consumed₁ consumed₂ : List Nat) (fresh₁ fresh₂ : List (Origin × Bytes))
    (hfresh : fresh₁.map (fun p => p.1.ext) = fresh₂.map (fun p => p.1.ext)) :
    PublicLayout
      (st₁.applyCall ps₁ σ₁ outs₁ consumed₁ fresh₁).origins
      (st₂.applyCall ps₂ σ₂ outs₂ consumed₂ fresh₂).origins := by
  simp only [MemState.applyCall]
  apply PublicLayout.preserve_applyFresh _ _ fresh₁ fresh₂ hfresh
  · exact (h.preserve_applyWrites ps₁ ps₂ σ₁ σ₂ outs₁ outs₂).preserve_applyConsumed
      σ₁ σ₂ consumed₁ consumed₂
  · rw [applyConsumed_origins_length, applyConsumed_origins_length,
      applyWrites_origins, applyWrites_origins, hlen]

section AddrDischarge
variable {os₁ os₂ : Origins} {addr₁ addr₂ : BitVec 64} {s : Slice}

theorem resolves_public_addr_of_layout {n : Nat}
    (hlay : PublicLayout os₁ os₂) (h₁ : Resolves os₁ addr₁ n s) (h₂ : Resolves os₂ addr₂ n s) :
    addr₁ = addr₂ :=
  resolves_public_addr h₁ h₂ (fun _ _ ho₁ ho₂ => hlay.base_eq ho₁ ho₂)

theorem resolves_public_offset_eq {o₁ o₂ : Origin} {off₁ off₂ : Nat}
    (hbase : o₁.ext.base = o₂.ext.base) (hoff : off₁ = off₂) :
    o₁.ext.base + BitVec.ofNat 64 off₁ = o₂.ext.base + BitVec.ofNat 64 off₂ := by
  rw [hbase, hoff]

theorem resolves_public_offset_of_layout {oid : OriginId} {o₁ o₂ : Origin} {off₁ off₂ : Nat}
    (hlay : PublicLayout os₁ os₂)
    (ho₁ : os₁[oid]? = some (some o₁)) (ho₂ : os₂[oid]? = some (some o₂)) (hoff : off₁ = off₂) :
    o₁.ext.base + BitVec.ofNat 64 off₁ = o₂.ext.base + BitVec.ofNat 64 off₂ :=
  resolves_public_offset_eq (hlay.base_eq ho₁ ho₂) hoff

theorem ct_memRead_effect_eq {DivW : Type} {n : Nat}
    (hlay : PublicLayout os₁ os₂) (h₁ : Resolves os₁ addr₁ n s) (h₂ : Resolves os₂ addr₂ n s) :
    (AsmCore.Effect.memRead addr₁ n : AsmCore.Effect DivW) = .memRead addr₂ n ∧
    AsmCore.ctTraceEquiv
      ([AsmCore.Effect.memRead addr₁ n] : List (AsmCore.Effect DivW)) [.memRead addr₂ n] := by
  have haddr := resolves_public_addr_of_layout hlay h₁ h₂
  subst haddr; exact ⟨rfl, ⟨[.memRead addr₁ n], ctTrace?_singleton rfl, ctTrace?_singleton rfl⟩⟩

theorem ct_memWrite_effect_eq {DivW : Type} {n : Nat}
    (hlay : PublicLayout os₁ os₂) (h₁ : Resolves os₁ addr₁ n s) (h₂ : Resolves os₂ addr₂ n s) :
    (AsmCore.Effect.memWrite addr₁ n : AsmCore.Effect DivW) = .memWrite addr₂ n ∧
    AsmCore.ctTraceEquiv
      ([AsmCore.Effect.memWrite addr₁ n] : List (AsmCore.Effect DivW)) [.memWrite addr₂ n] := by
  have haddr := resolves_public_addr_of_layout hlay h₁ h₂
  subst haddr; exact ⟨rfl, ⟨[.memWrite addr₁ n], ctTrace?_singleton rfl, ctTrace?_singleton rfl⟩⟩

theorem ct_memRead_leakEvent_eq {w : MemW} (hlay : PublicLayout os₁ os₂)
    (h₁ : Resolves os₁ addr₁ w.bytes s) (h₂ : Resolves os₂ addr₂ w.bytes s) :
    LeakEvent.memRead addr₁ w = LeakEvent.memRead addr₂ w ∧
    (LeakEvent.memRead addr₁ w).preservesCT := by
  have haddr := resolves_public_addr_of_layout hlay h₁ h₂
  subst haddr; exact ⟨rfl, LeakEvent.preservesCT_memRead addr₁ w⟩

theorem ct_memWrite_leakEvent_eq {w : MemW} (hlay : PublicLayout os₁ os₂)
    (h₁ : Resolves os₁ addr₁ w.bytes s) (h₂ : Resolves os₂ addr₂ w.bytes s) :
    LeakEvent.memWrite addr₁ w = LeakEvent.memWrite addr₂ w ∧
    (LeakEvent.memWrite addr₁ w).preservesCT := by
  have haddr := resolves_public_addr_of_layout hlay h₁ h₂
  subst haddr; exact ⟨rfl, LeakEvent.preservesCT_memWrite addr₁ w⟩

end AddrDischarge

/-! ## 4. Call-Site CT Composition Bridge (`CtCallStep`) -/

/-- Post-call witness for one constant-time call site under a shared `PublicLayout`:
    preserves `PublicLayout` and origin-table lengths, establishes `AsmCore.ctTraceEquiv`
    for the call delta, and appends cleanly onto equivalent prefix traces. -/
structure CtCallStep {DivW : Type}
    (st₁' st₂' : MemState) (pref₁ pref₂ δ₁ δ₂ : List (AsmCore.Effect DivW)) : Prop where
  layout : PublicLayout st₁'.origins st₂'.origins
  originsLen : st₁'.origins.length = st₂'.origins.length
  deltaEquiv : AsmCore.ctTraceEquiv δ₁ δ₂
  traceEquiv : AsmCore.ctTraceEquiv (pref₁ ++ δ₁) (pref₂ ++ δ₂)

/-- Advance both runs across one constant-time call site backed by `S : CtCallSummary`,
    packaging `InstOk`, `PublicLayout` preservation, and `CtCallSummary.noninterference`. -/
theorem ct_call_site_step {Pub Sec DivW : Type}
    (S : CtCallSummary Pub Sec DivW) (pub : Pub) (sec₁ sec₂ : Sec) {st₁ st₂ : MemState}
    (hlay : PublicLayout st₁.origins st₂.origins) (hlen : st₁.origins.length = st₂.origins.length)
    (σ : List Slice)
    (_hinst₁ : InstOk st₁ (S.summary pub sec₁) σ) (_hinst₂ : InstOk st₂ (S.summary pub sec₂) σ)
    (outs₁ outs₂ : List Bytes) (fresh₁ fresh₂ : List (Origin × Bytes))
    (hfresh : fresh₁.map (fun p => p.1.ext) = fresh₂.map (fun p => p.1.ext))
    {pref₁ pref₂ δ₁ δ₂ : List (AsmCore.Effect DivW)}
    (hpref : AsmCore.ctTraceEquiv pref₁ pref₂)
    (hδ₁ : (S.summary pub sec₁).ctDelta = some δ₁) (hδ₂ : (S.summary pub sec₂).ctDelta = some δ₂) :
    CtCallStep
      (st₁.applyCall (S.summary pub sec₁).params σ outs₁ (S.summary pub sec₁).consumed fresh₁)
      (st₂.applyCall (S.summary pub sec₂).params σ outs₂ (S.summary pub sec₂).consumed fresh₂)
      pref₁ pref₂ δ₁ δ₂ := by
  have hdelta := S.noninterference pub sec₁ sec₂ δ₁ δ₂ hδ₁ hδ₂
  have hfreshLen : fresh₁.length = fresh₂.length := by simpa using congrArg List.length hfresh
  refine ⟨?_, ?_, hdelta, ctTraceEquiv_append hpref hdelta⟩
  · exact hlay.preserve_applyCall hlen
      (S.summary pub sec₁).params (S.summary pub sec₂).params σ σ outs₁ outs₂
      (S.summary pub sec₁).consumed (S.summary pub sec₂).consumed fresh₁ fresh₂ hfresh
  · rw [applyCall_origins_length, applyCall_origins_length, hlen, hfreshLen]

section LeakBridge
variable {Prop_ : Type} (A : V4Arch Prop_)

theorem wpOp_load_traced_eq_emitLeak_erased
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (addrVar : VarId) (env : List Val) (k : List Val → Prop_) :
    wpOp A .traced envCtx cfg ab onExit (.load w addrVar) env k =
      A.logic.sepConj (A.emitLeak .traced (.memRead (envGet env addrVar).as64 w))
        (wpOp A .erased envCtx cfg ab onExit (.load w addrVar) env k) := by
  simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]

theorem wpOp_store_traced_eq_emitLeak_erased
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (addrVar valVar : VarId) (env : List Val) (k : List Val → Prop_) :
    wpOp A .traced envCtx cfg ab onExit (.store w addrVar valVar) env k =
      A.logic.sepConj (A.emitLeak .traced (.memWrite (envGet env addrVar).as64 w))
        (wpOp A .erased envCtx cfg ab onExit (.store w addrVar valVar) env k) := by
  simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]

theorem emitLeak_memRead_public_eq {os₁ os₂ : Origins} {addr₁ addr₂ : BitVec 64}
    {w : MemW} {s : Slice} (hlay : PublicLayout os₁ os₂)
    (h₁ : Resolves os₁ addr₁ w.bytes s) (h₂ : Resolves os₂ addr₂ w.bytes s) :
    A.emitLeak .traced (.memRead addr₁ w) = A.emitLeak .traced (.memRead addr₂ w) ∧
    A.emitLeak .erased (.memRead addr₁ w) = A.logic.emp ∧
    A.emitLeak .erased (.memRead addr₂ w) = A.logic.emp := by
  have haddr := resolves_public_addr_of_layout hlay h₁ h₂
  subst haddr; exact ⟨rfl, A.emitLeak_erased _, A.emitLeak_erased _⟩

theorem emitLeak_memWrite_public_eq {os₁ os₂ : Origins} {addr₁ addr₂ : BitVec 64}
    {w : MemW} {s : Slice} (hlay : PublicLayout os₁ os₂)
    (h₁ : Resolves os₁ addr₁ w.bytes s) (h₂ : Resolves os₂ addr₂ w.bytes s) :
    A.emitLeak .traced (.memWrite addr₁ w) = A.emitLeak .traced (.memWrite addr₂ w) ∧
    A.emitLeak .erased (.memWrite addr₁ w) = A.logic.emp ∧
    A.emitLeak .erased (.memWrite addr₂ w) = A.logic.emp := by
  have haddr := resolves_public_addr_of_layout hlay h₁ h₂
  subst haddr; exact ⟨rfl, A.emitLeak_erased _, A.emitLeak_erased _⟩

/-- Connect `V4Arch.emitLeak` under `.traced` vs `.erased` for `LeakEvent.memRead` (`.load`)
    and `LeakEvent.memWrite` (`.store`) at resolved public addresses: `.traced` leakage terms
    match across runs sharing a `PublicLayout`, `.erased` leakage collapses to `emp`, and
    `wpOp` in `.traced` mode factors as `emitLeak .traced ∗ wpOp .erased`. -/
theorem wpOp_ct_leak_erased_collapse
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {os₁ os₂ : Origins} {w : MemW} {s : Slice}
    (hlay : PublicLayout os₁ os₂) (addrVar valVar : VarId) (env₁ env₂ : List Val)
    (hres₁ : Resolves os₁ (envGet env₁ addrVar).as64 w.bytes s)
    (hres₂ : Resolves os₂ (envGet env₂ addrVar).as64 w.bytes s)
    (k₁ k₂ : List Val → Prop_) :
    (A.emitLeak .traced (.memRead (envGet env₁ addrVar).as64 w) =
       A.emitLeak .traced (.memRead (envGet env₂ addrVar).as64 w) ∧
     A.emitLeak .erased (.memRead (envGet env₁ addrVar).as64 w) = A.logic.emp ∧
     wpOp A .traced envCtx cfg ab onExit (.load w addrVar) env₁ k₁ =
       A.logic.sepConj (A.emitLeak .traced (.memRead (envGet env₂ addrVar).as64 w))
         (wpOp A .erased envCtx cfg ab onExit (.load w addrVar) env₁ k₁)) ∧
    (A.emitLeak .traced (.memWrite (envGet env₁ addrVar).as64 w) =
       A.emitLeak .traced (.memWrite (envGet env₂ addrVar).as64 w) ∧
     A.emitLeak .erased (.memWrite (envGet env₁ addrVar).as64 w) = A.logic.emp ∧
     wpOp A .traced envCtx cfg ab onExit (.store w addrVar valVar) env₁ k₂ =
       A.logic.sepConj (A.emitLeak .traced (.memWrite (envGet env₂ addrVar).as64 w))
         (wpOp A .erased envCtx cfg ab onExit (.store w addrVar valVar) env₁ k₂)) := by
  have haddr := resolves_public_addr_of_layout hlay hres₁ hres₂
  refine ⟨⟨?_, A.emitLeak_erased _, ?_⟩, ⟨?_, A.emitLeak_erased _, ?_⟩⟩
  · rw [haddr]
  · rw [wpOp_load_traced_eq_emitLeak_erased, haddr]
  · rw [haddr]
  · rw [wpOp_store_traced_eq_emitLeak_erased, haddr]

end LeakBridge

end

end ProofLib.V4.Shallow
