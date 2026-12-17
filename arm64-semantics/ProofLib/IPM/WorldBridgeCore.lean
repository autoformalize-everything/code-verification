/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.IPM.CorePkg
public import ProofLib.Logic.WorldCore
public meta import Lean
public meta import ProofLib.IPM.CorePkg

/-!
# Architecture-Neutral IPM Weakest-Precondition, World-Memory, & Registration Bridge (`ProofLib.IPM.WorldBridgeCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, zero ISA-specific imports).
- **Purpose**: Provides the ISA-neutral `WpAtG` machine weakest-precondition combinator and laws
  (`wpAtG_{mono,wand,frame,bind,refl}`, `reaches_iff_wpAtG`, `ElimBupd`/`ElimUninit` instances),
  `EnvsEntails` world-memory bridge lemmas (`ptsToU*_uninit_of_fullG`, `ptsToUninit_merge_entailsG`,
  `merge_spatial_uninitG`, `ptsTo_merge_entailsG`, `merge_spatial_ptsToG`,
  `elim_spatial_stackBelow_shrinkG`), and `IpmOpsNames` registration/synthesis plumbing.
-/

public section

set_option autoImplicit false

namespace AtomSep.IPM

open AtomSep

/-! ## 1. Universe-Polymorphic `ElimBupd` & Generic Machine Weakest Precondition (`WpAtG`) -/

section GenericWpAt

variable {Prop_ : Type} [L : IpmLogic Prop_]

/-- Universe-polymorphic `ElimBupd` constructor for a universal quantifier combinator `fa`. -/
theorem elimBupd_sepForallG {α : Sort _} (fa : (α → Prop_) → Prop_)
    (hfa_intro : ∀ {P : Prop_} {Φ : α → Prop_}, (∀ x, L.Entails P (Φ x)) → L.Entails P (fa Φ))
    (hfa_elim : ∀ (Φ : α → Prop_) (x : α), L.Entails (fa Φ) (Φ x))
    (Φ : α → Prop_) [∀ x, ElimBupd (Φ x)] :
    ElimBupd (fa Φ) where
  elim_bupd := by
    apply hfa_intro; intro x
    exact L.entails_trans (L.bupd_mono (hfa_elim Φ x))
      (ElimBupd.elim_bupd (Prop_ := Prop_) (Q := Φ x))

/-- First-class `Prop_`-valued weakest precondition parameterized over an execution-continuation
    family `execAt : BitVec 64 → Prop_`. -/
@[expose] def WpAtG (execAt : BitVec 64 → Prop_) (pc : BitVec 64)
    (post : BitVec 64 → Prop_) : Prop_ :=
  L.sepImp (L.sepForallT fun pc' : BitVec 64 => L.sepImp (post pc') (execAt pc')) (execAt pc)

instance instElimBupdWpAtG (execAt : BitVec 64 → Prop_) [∀ pc, ElimBupd (execAt pc)]
    (pc : BitVec 64) (post : BitVec 64 → Prop_) :
    ElimBupd (WpAtG (L := L) execAt pc post) := by
  unfold WpAtG; infer_instance

instance instElimUninitWpAtG (execAt : BitVec 64 → Prop_) [∀ pc, ElimUninit (execAt pc)]
    (pc : BitVec 64) (post : BitVec 64 → Prop_) :
    ElimUninit (WpAtG (L := L) execAt pc post) := by
  unfold WpAtG; infer_instance

/-- Generic equivalence between a continuation-style `reaches` judgment and `P ⊢ WpAtG execAt pc post`. -/
theorem reaches_iff_wpAtG {execAt : BitVec 64 → Prop_}
    {reaches : BitVec 64 → Prop_ → (BitVec 64 → Prop_) → Prop}
    {pc : BitVec 64} {P : Prop_} {post : BitVec 64 → Prop_}
    (hiff : reaches pc P post ↔
      L.Entails (L.sepConj P (L.sepForallT fun pc' => L.sepImp (post pc') (execAt pc')))
        (execAt pc)) :
    reaches pc P post ↔ L.Entails P (WpAtG (L := L) execAt pc post) := by
  rw [hiff]
  constructor
  · intro h; exact L.sepImp_intro h
  · intro h; exact L.sepImp_elim h

theorem reaches_of_wpAtG {execAt : BitVec 64 → Prop_}
    {reaches : BitVec 64 → Prop_ → (BitVec 64 → Prop_) → Prop}
    {pc : BitVec 64} {P : Prop_} {post : BitVec 64 → Prop_}
    (hiff : reaches pc P post ↔
      L.Entails (L.sepConj P (L.sepForallT fun pc' => L.sepImp (post pc') (execAt pc')))
        (execAt pc))
    (h : L.Entails P (WpAtG (L := L) execAt pc post)) :
    reaches pc P post :=
  (reaches_iff_wpAtG hiff).mpr h

theorem wpAtG_of_reaches {execAt : BitVec 64 → Prop_}
    {reaches : BitVec 64 → Prop_ → (BitVec 64 → Prop_) → Prop}
    {pc : BitVec 64} {P : Prop_} {post : BitVec 64 → Prop_}
    (hiff : reaches pc P post ↔
      L.Entails (L.sepConj P (L.sepForallT fun pc' => L.sepImp (post pc') (execAt pc')))
        (execAt pc))
    (h : reaches pc P post) :
    L.Entails P (WpAtG (L := L) execAt pc post) :=
  (reaches_iff_wpAtG hiff).mp h

/-- Postcondition monotonicity for `WpAtG`. -/
theorem wpAtG_mono {execAt : BitVec 64 → Prop_} {pc : BitVec 64}
    {post1 post2 : BitVec 64 → Prop_}
    (hpost : ∀ pc', L.Entails (post1 pc') (post2 pc')) :
    L.Entails (WpAtG (L := L) execAt pc post1) (WpAtG (L := L) execAt pc post2) := by
  unfold WpAtG
  refine IpmLogic.sepImp_mono ?_ (L.entails_refl _)
  apply L.sepForallT_intro; intro pc'
  exact L.entails_trans (L.sepForallT_elim _ pc')
    (IpmLogic.sepImp_mono (hpost pc') (L.entails_refl _))

/-- Magic-wand consequence rule for `WpAtG`. -/
theorem wpAtG_wand {execAt : BitVec 64 → Prop_} {pc : BitVec 64}
    {post1 post2 : BitVec 64 → Prop_} :
    L.Entails
      (L.sepConj (WpAtG (L := L) execAt pc post1)
        (L.sepForallT fun pc' => L.sepImp (post1 pc') (post2 pc')))
      (WpAtG (L := L) execAt pc post2) := by
  unfold WpAtG
  apply L.sepImp_intro
  rw [L.sepConj_assoc]
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ ?_) (IpmLogic.sepImp_mp _ _)
  apply L.sepForallT_intro; intro pc'
  apply L.sepImp_intro
  rw [L.sepConj_assoc,
      L.sepConj_comm (L.sepForallT fun pc' => L.sepImp (post2 pc') (execAt pc')) _,
      ← L.sepConj_assoc]
  refine L.entails_trans
    (IpmLogic.sepConj_mono_left _
      (L.entails_trans (IpmLogic.sepConj_mono_left _ (L.sepForallT_elim _ pc'))
        (IpmLogic.sepImp_mp _ _))) ?_
  rw [L.sepConj_comm]
  exact L.entails_trans (IpmLogic.sepConj_mono_left _ (L.sepForallT_elim _ pc'))
    (IpmLogic.sepImp_mp _ _)

/-- Frame rule for `WpAtG`. -/
theorem wpAtG_frame {execAt : BitVec 64 → Prop_} {pc : BitVec 64}
    {post : BitVec 64 → Prop_} (R : Prop_) :
    L.Entails (L.sepConj (WpAtG (L := L) execAt pc post) R)
      (WpAtG (L := L) execAt pc (fun pc' => L.sepConj (post pc') R)) := by
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ ?_) wpAtG_wand
  apply L.sepForallT_intro; intro pc'
  apply L.sepImp_intro
  rw [L.sepConj_comm]
  exact L.entails_refl _

/-- Sequential bind rule for `WpAtG`. -/
theorem wpAtG_bind {execAt : BitVec 64 → Prop_} {pc : BitVec 64}
    {post1 post2 : BitVec 64 → Prop_} :
    L.Entails
      (L.sepConj (WpAtG (L := L) execAt pc post1)
        (L.sepForallT fun pc' => L.sepImp (post1 pc') (WpAtG (L := L) execAt pc' post2)))
      (WpAtG (L := L) execAt pc post2) := by
  unfold WpAtG
  apply L.sepImp_intro
  rw [L.sepConj_assoc]
  refine L.entails_trans (IpmLogic.sepConj_mono_right _ ?_) (IpmLogic.sepImp_mp _ _)
  apply L.sepForallT_intro; intro pc'
  apply L.sepImp_intro
  rw [L.sepConj_assoc,
      L.sepConj_comm (L.sepForallT fun pc' => L.sepImp (post2 pc') (execAt pc')) _,
      ← L.sepConj_assoc]
  refine L.entails_trans
    (IpmLogic.sepConj_mono_left _
      (L.entails_trans (IpmLogic.sepConj_mono_left _ (L.sepForallT_elim _ pc'))
        (IpmLogic.sepImp_mp _ _))) ?_
  exact IpmLogic.sepImp_mp _ _

/-- Reflexivity (zero-step stop) for `WpAtG`. -/
theorem wpAtG_refl {execAt : BitVec 64 → Prop_} {pc : BitVec 64}
    (post : BitVec 64 → Prop_) :
    L.Entails (post pc) (WpAtG (L := L) execAt pc post) := by
  unfold WpAtG
  apply L.sepImp_intro
  rw [L.sepConj_comm]
  exact L.entails_trans (IpmLogic.sepConj_mono_left _ (L.sepForallT_elim _ pc))
    (IpmLogic.sepImp_mp _ _)

end GenericWpAt

/-! ## 2. Generic `EnvsEntails` World-Memory & Stack Bridge Lemmas -/

namespace EnvsEntails

section GenericWorldBridge

variable {Prop_ : Type} [L : IpmLogic Prop_]

/-- Enter IPM mode directly on any `reaches` goal equivalent to `WpAtG`. -/
theorem start_reachesG {execAt : BitVec 64 → Prop_}
    {reaches : BitVec 64 → Prop_ → (BitVec 64 → Prop_) → Prop}
    {pc : BitVec 64} {P : Prop_} {post : BitVec 64 → Prop_}
    (hiff : reaches pc P post ↔
      L.Entails (L.sepConj P (L.sepForallT fun pc' => L.sepImp (post pc') (execAt pc')))
        (execAt pc))
    (name : String)
    (h : EnvsEntails .empty (.leaf name P) (WpAtG (L := L) execAt pc post)) :
    reaches pc P post :=
  reaches_of_wpAtG hiff (start_entails name h)

/-- Reclaim exclusive `ptsToU8G addr .full v` into `L.ptsToUninit addr 1` via `L.bupd`. -/
theorem ptsToU8_uninit_of_fullG (addr : BitVec 64) (v : BitVec 8) :
    L.Entails (ptsToU8G (L := L) addr .full v) (L.bupd (L.ptsToUninit addr 1)) :=
  ptsToU8_to_uninit addr v

/-- Reclaim exclusive `ptsToU16G addr .full v` into `L.ptsToUninit addr 2` via `L.bupd`. -/
theorem ptsToU16_uninit_of_fullG (addr : BitVec 64) (v : BitVec 16) :
    L.Entails (ptsToU16G (L := L) addr .full v) (L.bupd (L.ptsToUninit addr 2)) :=
  ptsToU16_to_uninit addr v

/-- Reclaim exclusive `ptsToU32G addr .full v` into `L.ptsToUninit addr 4` via `L.bupd`. -/
theorem ptsToU32_uninit_of_fullG (addr : BitVec 64) (v : BitVec 32) :
    L.Entails (ptsToU32G (L := L) addr .full v) (L.bupd (L.ptsToUninit addr 4)) :=
  ptsToU32_to_uninit addr v

/-- Reclaim exclusive `ptsToU64G addr .full v` into `L.ptsToUninit addr 8` via `L.bupd`. -/
theorem ptsToU64_uninit_of_fullG (addr : BitVec 64) (v : BitVec 64) :
    L.Entails (ptsToU64G (L := L) addr .full v) (L.bupd (L.ptsToUninit addr 8)) :=
  ptsToU64_to_uninit addr v

/-- Reclaim exclusive `ptsToU128G addr .full v` into `L.ptsToUninit addr 16` via `L.bupd`. -/
theorem ptsToU128_uninit_of_fullG (addr : BitVec 64) (v : BitVec 128) :
    L.Entails (ptsToU128G (L := L) addr .full v) (L.bupd (L.ptsToUninit addr 16)) :=
  ptsToU128_to_uninit addr v

/-- Merge two adjacent `L.ptsToUninit` ranges into `L.ptsToUninit a1 outCap`, automatically
    deriving `outCap ≤ 2 ^ 64` from `L.ptsToUninit_va_bound` and `L.vaLimit_lt`. -/
theorem ptsToUninit_merge_entailsG {a1 a2 : BitVec 64} {n1 n2 outCap : Nat}
    (haddr : a1 + BitVec.ofNat 64 n1 = a2) (hsum : n1 + n2 = outCap) :
    L.Entails (L.sepConj (L.ptsToUninit a1 n1) (L.ptsToUninit a2 n2))
      (L.ptsToUninit a1 outCap) := by
  subst haddr; subst hsum
  exact ptsToUninit_merge

/-- Merge two adjacent spatial `L.ptsToUninit` hypotheses in `Δs` into one `L.ptsToUninit a1 outCap` leaf. -/
theorem merge_spatial_uninitG (name : String) {Δp Δs Δs1 Δs2 : Env Prop_}
    {a1 a2 : BitVec 64} {n1 n2 outCap : Nat} {Q : Prop_}
    (hpull1 : Δs.interp = L.sepConj (L.ptsToUninit a1 n1) Δs1.interp)
    (hpull2 : Δs1.interp = L.sepConj (L.ptsToUninit a2 n2) Δs2.interp)
    (haddr : a1 + BitVec.ofNat 64 n1 = a2) (hsum : n1 + n2 = outCap)
    (h : EnvsEntails Δp (Env.mkNode Δs2 (.leaf name (L.ptsToUninit a1 outCap))) Q) :
    EnvsEntails Δp Δs Q := by
  refine combine_spatial "__merge_uninit" hpull1 hpull2 ?_
  refine elim_spatial_entails name
    (by rw [Env.interp_mkNode, Env.interp]; exact L.sepConj_comm Δs2.interp _)
    (ptsToUninit_merge_entailsG haddr hsum) h

/-- Merge two adjacent `L.ptsTo` ranges with matching `Dfrac` into `L.ptsTo a1 dq outBs`. -/
theorem ptsTo_merge_entailsG {a1 a2 : BitVec 64} {dq : Dfrac}
    {bs1 bs2 outBs : List (BitVec 8)}
    (haddr : a1 + BitVec.ofNat 64 bs1.length = a2) (happ : bs1 ++ bs2 = outBs) :
    L.Entails (L.sepConj (L.ptsTo a1 dq bs1) (L.ptsTo a2 dq bs2))
      (L.ptsTo a1 dq outBs) := by
  subst haddr; subst happ
  exact ptsTo_merge

/-- Merge two adjacent spatial `L.ptsTo` hypotheses in `Δs` into one `L.ptsTo a1 dq outBs` leaf. -/
theorem merge_spatial_ptsToG (name : String) {Δp Δs Δs1 Δs2 : Env Prop_}
    {a1 a2 : BitVec 64} {dq : Dfrac} {bs1 bs2 outBs : List (BitVec 8)} {Q : Prop_}
    (hpull1 : Δs.interp = L.sepConj (L.ptsTo a1 dq bs1) Δs1.interp)
    (hpull2 : Δs1.interp = L.sepConj (L.ptsTo a2 dq bs2) Δs2.interp)
    (haddr : a1 + BitVec.ofNat 64 bs1.length = a2) (happ : bs1 ++ bs2 = outBs)
    (h : EnvsEntails Δp (Env.mkNode Δs2 (.leaf name (L.ptsTo a1 dq outBs))) Q) :
    EnvsEntails Δp Δs Q := by
  refine combine_spatial "__merge_ptsTo" hpull1 hpull2 ?_
  refine elim_spatial_entails name
    (by rw [Env.interp_mkNode, Env.interp]; exact L.sepConj_comm Δs2.interp _)
    (ptsTo_merge_entailsG haddr happ) h

/-- Shrink a spatial `StackBelowG sp cap` leaf to `StackBelowG sp need` (`need ≤ cap`) inside `EnvsEntails`. -/
theorem elim_spatial_stackBelow_shrinkG (name : String) {Δp Δs Δs' : Env Prop_}
    {sp : BitVec 64} {cap need : Nat} {Q : Prop_}
    (hpull : Δs.interp = L.sepConj (StackBelowG (L := L) sp cap) Δs'.interp)
    (hle : need ≤ cap)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name (StackBelowG (L := L) sp need))) Q) :
    EnvsEntails Δp Δs Q :=
  elim_spatial_entails name hpull (stackBelowG_shrink hle) h

end GenericWorldBridge

end EnvsEntails

end AtomSep.IPM

end

/-! ## 3. Architecture-Neutral IPM Registration & Synthesis Plumbing -/

public meta section

namespace AtomSep.IPM.Engine

open Lean Meta AtomSep.IPM

/-- Attach concrete `reaches?` and `startReaches?` hooks to an `IpmOpsNames` descriptor. -/
def IpmOpsNames.withReaches (ops : IpmOpsNames) (reaches startReaches : Name) : IpmOpsNames :=
  { ops with reaches? := some reaches, startReaches? := some startReaches }

/-- Attach concrete `ptsTo` byte-slice focus combinator hooks to an `IpmOpsNames` descriptor. -/
def IpmOpsNames.withFocusLemmas (ops : IpmOpsNames)
    (focusWand focusZeroWand focusRoWand focusRoZeroWand focusRoPers focusRoZeroPers : Name) :
    IpmOpsNames :=
  { ops with
    ptsToFocusWand? := some focusWand
    ptsToFocusZeroWand? := some focusZeroWand
    ptsToFocusRoWand? := some focusRoWand
    ptsToFocusRoZeroWand? := some focusRoZeroWand
    ptsToFocusRoPers? := some focusRoPers
    ptsToFocusRoZeroPers? := some focusRoZeroPers }

/-- Synthesize `Persistent P` for a registered `IpmOpsNames` descriptor. -/
def trySynthPersistentOps? (ops : IpmOpsNames) (p : Expr) : MetaM (Option Expr) :=
  trySynthPersistentCtx? (IpmCtx.ofOps ops) p

/-- Synthesize `ElimBupd Q` for a registered `IpmOpsNames` descriptor. -/
def trySynthElimBupdOps? (ops : IpmOpsNames) (q : Expr) : MetaM (Option Expr) :=
  trySynthElimBupdCtx? (IpmCtx.ofOps ops) q

/-- Synthesize `ElimUninit Q` for a registered `IpmOpsNames` descriptor. -/
def trySynthElimUninitOps? (ops : IpmOpsNames) (q : Expr) : MetaM (Option Expr) :=
  trySynthElimUninitCtx? (IpmCtx.ofOps ops) q

end AtomSep.IPM.Engine

namespace AtomSep.IPM.CoreOps

open Lean Meta AtomSep.IPM AtomSep.IPM.Engine

/-- Synthesize `ElimModal P ?P' Q` for a registered `IpmOpsNames` descriptor, returning `(P', inst)`. -/
def trySynthElimModalOps? (ops : IpmOpsNames) (p q : Expr) : MetaM (Option (Expr × Expr)) :=
  trySynthElimModalCtx? (IpmCtx.ofOps ops) p q

/-- Synthesize `CombineSepAs P1 P2 ?Q` for a registered `IpmOpsNames` descriptor, returning `(Q, inst)`. -/
def trySynthCombineSepAsOps? (ops : IpmOpsNames) (p1 p2 : Expr) : MetaM (Option (Expr × Expr)) :=
  trySynthCombineSepAsCtx? (IpmCtx.ofOps ops) p1 p2

end AtomSep.IPM.CoreOps

end
