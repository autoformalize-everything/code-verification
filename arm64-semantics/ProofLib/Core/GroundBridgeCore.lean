/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.WorldCore
public import ProofLib.Core.GroundDefs
import Iris.BI.DerivedLaws

/-!
# ISA-Neutral Ground Partial-Heap Bridge (`ProofLib.Core.GroundBridgeCore`)

- **Layer / Role**: Internal engine model (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**: Bridges byte-granular ground partial heaps (`GroundCell`, `GroundHeap`) to the
  ISA-neutral step-indexed camera `WorldURCore V DivW` parameterized over any
  `V : LinuxCpuView State Regs` and division-width tag `DivW : Type`:
  1. Exact embedding `groundWorldCore : GroundHeap → WorldURCore V DivW` and projection
     `extractGroundHeapCore : Memory → MachineFragCore Regs LinuxUR → GhostUR → GroundHeap`
     across both physical data memory (`DataCellUR`) and authoritative
     `Nat → Option (List (BitVec 8))` ghost maps (`.authNatMap`).
  2. Composition, compatibility, disjointness, and sub-heap extraction lemmas for physical
     ground heaps, frozen pools, register fragments, and `.authNatMap` ghost state.
  3. State-independent exact holding predicate `GroundHoldsExactCore` and state-indexed holding
     predicate `GroundHoldsAtRawCore` with introduction, peeling, framing, and `bupd` elimination
     rules.
  4. World-level continuation extraction (`ground_continuation_extract_core`) and initial-state
     satisfaction (`ground_initial_sat_core`) helpers for ground adequacy.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process

/-! ## Camera Helpers (`agreeValOpt`, `DFrac`, `MachineFragCore`, `GhostUR`) -/

private local instance instAssocCMRA {M : Type _} [Iris.CMRA M] :
    Std.Associative (Iris.ORA.op (α := M)) :=
  ⟨fun _ _ _ => Iris.ORA.assoc.symm⟩

private local instance instCommCMRA {M : Type _} [Iris.CMRA M] :
    Std.Commutative (Iris.ORA.op (α := M)) :=
  ⟨fun _ _ => Iris.ORA.comm⟩

private theorem ucmra_unit_right_id {M : Type _} [Iris.UCMRA M] {x : M} :
    x • Iris.UORA.unit = x :=
  Iris.ORA.comm.trans Iris.UORA.unit_left_id

private theorem dfrac_not_valid_op_own_one (dq : Iris.DFrac) :
    ¬ ✓ (dq • Iris.DFrac.own 1) := by
  cases dq with
  | own q =>
    intro hv
    have hle : q.val + (1 : Iris.Qp).val ≤ 1 := hv
    have hpos : 0 < q.val := q.property
    have h1 : (1 : Iris.Qp).val = 1 := rfl
    grind
  | discard =>
    intro hv
    have hlt : (1 : Iris.Qp).val < 1 := hv
    have h1 : (1 : Iris.Qp).val = 1 := rfl
    grind
  | ownDiscard q =>
    intro hv
    have hlt : q.val + (1 : Iris.Qp).val < 1 := hv
    have hpos : 0 < q.val := q.property
    have h1 : (1 : Iris.Qp).val = 1 := rfl
    grind

private theorem dfrac_not_validN_op_own_one (dq : Iris.DFrac) :
    ¬ ✓{0} (dq • Iris.DFrac.own 1) := fun hv =>
  dfrac_not_valid_op_own_one dq (Iris.ORA.Discrete.discrete_valid hv)

private theorem dfrac_not_validN_own_one_op (dq : Iris.DFrac) :
    ¬ ✓{0} (Iris.DFrac.own 1 • dq) := fun hv =>
  dfrac_not_validN_op_own_one dq (Iris.ORA.comm (x := Iris.DFrac.own 1) (y := dq) ▸ hv)

private theorem opt_none_op_id {α : Type} [Iris.CMRA α] (x : Option α) :
    (none : Option α) • x = x := by
  cases x <;> rfl

private theorem opt_op_none_id {α : Type} [Iris.CMRA α] (x : Option α) :
    x • (none : Option α) = x := by
  cases x <;> rfl

private theorem vaAccount_unit_left_id (va : VaAccount) :
    ({} : VaAccount) • va = va :=
  Iris.UORA.unit_left_id

private theorem vaAccount_unit_right_id (va : VaAccount) :
    va • ({} : VaAccount) = va :=
  ucmra_unit_right_id

private theorem cmra_validN_op_right {M : Type _} [Iris.CMRA M] {n : Nat} {x y : M}
    (h : ✓{n} (x • y)) : ✓{n} y :=
  Iris.ORA.validN_op_left (Iris.ORA.comm (x := x) (y := y) ▸ h)

private theorem ghostUR_op_car (g1 g2 : GhostUR) (s : GhostSchemaRaw) (γ : Nat) :
    ((g1 • g2) s).car γ = (g1 s).car γ • (g2 s).car γ := rfl

private theorem ghostSingleton_authNatMap_car (γ γ' : Nat) (x : GhostSlotCMRA .authNatMap) :
    (ghostSingleton .authNatMap γ x .authNatMap).car γ' =
      (Iris.GenMap.singleton γ x).car γ' := by
  simp [ghostSingleton, Iris.discreteFunSingleton]

/-- Extract the unique agreed value from a valid discrete `Iris.Agree`. -/
@[expose] noncomputable def agreeValOpt {α : Type} (ag : Iris.Agree (DiscreteVal α)) : Option α :=
  letI := Classical.propDecidable
  if h : ∃ a : α, ag = Iris.toAgree ⟨a⟩ then some (Classical.choose h) else none

theorem agreeValOpt_toAgree {α : Type} (a : α) :
    agreeValOpt (Iris.toAgree (DiscreteVal.mk a)) = some a := by
  classical
  unfold agreeValOpt
  have hex : ∃ a' : α, Iris.toAgree (DiscreteVal.mk a) = Iris.toAgree ⟨a'⟩ := ⟨a, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hspec := Classical.choose_spec hex
  have hinj := Iris.Agree.toAgree_inj hspec
  exact congrArg Option.some (congrArg DiscreteVal.val hinj.symm)

theorem agreeValOpt_eq_some_iff {α : Type} {ag : Iris.Agree (DiscreteVal α)} {a : α} :
    agreeValOpt ag = some a ↔ ag = Iris.toAgree ⟨a⟩ := by
  constructor
  · intro h
    classical
    unfold agreeValOpt at h
    split at h
    · rename_i hex
      injection h with heq
      rw [← heq]
      exact Classical.choose_spec hex
    · nomatch h
  · rintro rfl
    exact agreeValOpt_toAgree a

theorem agreeValOpt_of_validN {α : Type} {ag : Iris.Agree (DiscreteVal α)} (hv : ✓{0} ag) :
    ∃ a : α, agreeValOpt ag = some a ∧ ag = Iris.toAgree ⟨a⟩ := by
  obtain ⟨⟨a⟩, ha⟩ := Iris.Agree.toAgree_uninj (Iris.ORA.Discrete.discrete_valid hv)
  exact ⟨a, agreeValOpt_eq_some_iff.mpr ha.symm, ha.symm⟩

/-! ## Exact Embedding `GroundHeap → WorldURCore` -/

/-- Translate a `GroundCell` into its canonical `DataCellUR` element. -/
@[expose] def groundCellToDataCell : GroundCell → DataCellUR
  | .rw b => .inr (.own 1, Iris.toAgree ⟨b⟩)
  | .ro b => .inr (.discard, Iris.toAgree ⟨b⟩)
  | .protNone => .inl (.excl ⟨.protNone⟩)
  | .lazy => .inl (.excl ⟨.lazyFree⟩)

/-- Pure-data `MachineFragCore Regs LinuxUR` owning only `dataMem` from a ground physical map. -/
@[expose] def groundPhysFragCore {Regs : Type} (phys : BitVec 64 → Option GroundCell) :
    MachineFragCore Regs LinuxUR :=
  { dataMem := fun a => (phys a).map groundCellToDataCell, os := {} }

theorem groundPhysFragCore_empty {Regs : Type} :
    groundPhysFragCore (Regs := Regs) (fun _ => none) = Iris.UORA.unit :=
  MachineFragCore.extLinux rfl rfl (funext fun _ => rfl) (funext fun _ => rfl) (funext fun _ => rfl)
    rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem machineRelPropCore_groundPhysFragCore {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {phys : BitVec 64 → Option GroundCell}
    (hm : GroundHeap.PhysMatches phys (V.stateMem s)) :
    MachineRelPropCore V s (groundPhysFragCore phys) := by
  refine ⟨trivial, trivial, ?_, (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
    trivial, Nat.zero_le _, (fun _ _ h => nomatch h), Nat.zero_le _,
    trivial, trivial, trivial, trivial, ?_, trivial, trivial,
    (fun _ h => nomatch h), trivial, trivial, (fun _ h => nomatch h)⟩
  · intro a c hc
    dsimp only [groundPhysFragCore] at hc
    cases hpa : phys a with
    | none => rw [hpa] at hc; nomatch hc
    | some gc =>
      rw [hpa] at hc
      injection hc with hceq; subst hceq
      have hg := hm a gc hpa
      cases gc with
      | rw b =>
        obtain ⟨hr, hp, hlf⟩ := hg
        exact ⟨Iris.DFrac.valid_own_one, b, rfl, hlf, hr, hp⟩
      | ro b =>
        obtain ⟨hr, hp, hlf⟩ := hg
        exact ⟨trivial, b, rfl, hlf, hr, hp⟩
      | protNone => exact hg
      | lazy => exact hg
  · exact ⟨.gib64, fun g' _ => by cases g' <;> exact VaPool.empty_unit,
      Or.inl VaPool.empty_unit⟩

theorem groundPhysFragCore_op_of_disjoint {Regs : Type} {h1 h2 : GroundHeap} (hd : h1.Disjoint h2) :
    groundPhysFragCore (Regs := Regs) (h1.union h2).phys =
      groundPhysFragCore h1.phys • groundPhysFragCore h2.phys := by
  refine MachineFragCore.extLinux rfl rfl ?_ (funext fun _ => rfl) (funext fun _ => rfl)
    rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  funext a
  change ((h1.union h2).phys a).map groundCellToDataCell =
    ((h1.phys a).map groundCellToDataCell) • ((h2.phys a).map groundCellToDataCell)
  dsimp only [GroundHeap.union]
  rcases hd.1 a with h1n | h2n | ⟨b, h1ro, h2ro⟩
  · rw [h1n]; cases h2.phys a <;> rfl
  · rw [h2n]; cases h1.phys a <;> rfl
  · rw [h1ro, h2ro]
    change some (Iris.Csum.inr (Iris.DFrac.discard, Iris.toAgree (DiscreteVal.mk b))) =
      some (Iris.Csum.inr ((Iris.DFrac.discard • Iris.DFrac.discard),
        Iris.toAgree (DiscreteVal.mk b) • Iris.toAgree (DiscreteVal.mk b)))
    rw [Iris.Agree.idemp]
    rfl

/-- Build the `Iris.View NatMapViewRel` element for ghost name `γ` from a `GroundHeap`. -/
@[expose] noncomputable def groundNatMapView (h : GroundHeap) (hv : h.GhostValid) (γ : Nat) :
    Iris.View NatMapViewRel where
  auth := (h.auth γ).map fun m => (.own 1, Iris.toAgree ⟨m⟩)
  frag :=
    { car := fun k => (h.frag γ k).map fun bs => (.own 1, Iris.toAgree ⟨bs⟩)
      bound := by
        obtain ⟨BK, hBK⟩ := hv.2.1 γ
        exact ⟨BK, fun k hk => by simp [hBK k hk]⟩ }

theorem groundNatMapView_validN (h : GroundHeap) (hv : h.GhostValid) (γ : Nat) :
    ✓{0} (groundNatMapView h hv γ) := by
  dsimp only [groundNatMapView]
  cases ha : h.auth γ with
  | none =>
    simp only [Option.map_none]
    refine ⟨⟨fun k => h.frag γ k⟩, fun k x hx => ?_⟩
    dsimp only at hx
    cases hfk : h.frag γ k with
    | none => rw [hfk] at hx; nomatch hx
    | some bs =>
      rw [hfk] at hx; injection hx with heq; subst heq
      exact ⟨Iris.DFrac.valid_own_one, bs, rfl, hfk⟩
  | some m =>
    simp only [Option.map_some]
    refine ⟨Iris.DFrac.valid_own_one.validN, ⟨m⟩, .rfl, fun k x hx => ?_⟩
    dsimp only at hx
    cases hfk : h.frag γ k with
    | none => rw [hfk] at hx; nomatch hx
    | some bs =>
      rw [hfk] at hx; injection hx with heq; subst heq
      exact ⟨Iris.DFrac.valid_own_one, bs, rfl, hv.2.2 γ m k bs ha hfk⟩

/-- Embed a `GroundHeap`'s ghost component into `AtomSep.GhostUR` (zero on non-`.authNatMap` schemas). -/
@[expose] noncomputable def groundGhostUR (h : GroundHeap) (hv : h.GhostValid) : GhostUR :=
  letI := Classical.propDecidable
  fun s =>
    match s with
    | .authNatMap =>
      { car := fun γ =>
          if h.auth γ = none ∧ ∀ k, h.frag γ k = none then none
          else some (groundNatMapView h hv γ)
        bound := by
          obtain ⟨B, hB⟩ := hv.1
          exact ⟨B, fun γ hγ => by simp [hB γ hγ]⟩ }
    | .exclNat => Iris.UORA.unit
    | .exclBytes => Iris.UORA.unit
    | .agreeBytes => Iris.UORA.unit
    | .dfracNat => Iris.UORA.unit
    | .dfracBytes => Iris.UORA.unit

theorem groundGhostUR_authNatMap_car_none {h : GroundHeap} {hv : h.GhostValid} {γ : Nat}
    (he : h.auth γ = none ∧ ∀ k, h.frag γ k = none) :
    (groundGhostUR h hv .authNatMap).car γ = none := by
  dsimp only [groundGhostUR]; split
  · rfl
  · contradiction

theorem groundGhostUR_authNatMap_car_some {h : GroundHeap} {hv : h.GhostValid} {γ : Nat}
    (hne : ¬ (h.auth γ = none ∧ ∀ k, h.frag γ k = none)) :
    (groundGhostUR h hv .authNatMap).car γ = some (groundNatMapView h hv γ) := by
  dsimp only [groundGhostUR]; split
  · contradiction
  · rfl

theorem groundGhostUR_validN (h : GroundHeap) (hv : h.GhostValid) :
    ✓{0} (groundGhostUR h hv) := by
  intro s
  cases s with
  | authNatMap =>
    intro γ
    change ✓{0} ((groundGhostUR h hv .authNatMap).car γ)
    by_cases he : h.auth γ = none ∧ ∀ k, h.frag γ k = none
    · rw [groundGhostUR_authNatMap_car_none he]; trivial
    · rw [groundGhostUR_authNatMap_car_some he]; exact groundNatMapView_validN h hv γ
  | exclNat | exclBytes | agreeBytes | dfracNat | dfracBytes =>
    exact Iris.UORA.unit_valid.validN

theorem groundGhostUR_empty :
    groundGhostUR GroundHeap.empty GroundHeap.empty_ghostValid = Iris.UORA.unit := by
  funext s
  cases s with
  | authNatMap =>
    apply Iris.GenMap.ext; funext γ
    exact groundGhostUR_authNatMap_car_none ⟨rfl, fun _ => rfl⟩
  | exclNat | exclBytes | agreeBytes | dfracNat | dfracBytes => rfl

theorem groundGhostUR_op_of_disjoint {h1 h2 : GroundHeap}
    (hd : h1.Disjoint h2) (hv1 : h1.GhostValid) (hv2 : h2.GhostValid) :
    groundGhostUR (h1.union h2) (GroundHeap.ghostValid_union hd hv1 hv2) =
      groundGhostUR h1 hv1 • groundGhostUR h2 hv2 := by
  funext s
  cases s with
  | exclNat | exclBytes | agreeBytes | dfracNat | dfracBytes =>
    exact Iris.UORA.unit_left_id.symm
  | authNatMap =>
    apply Iris.GenMap.ext; funext γ
    rw [ghostUR_op_car]
    have hunion_empty :
        ((h1.union h2).auth γ = none ∧ ∀ k, (h1.union h2).frag γ k = none) ↔
        ((h1.auth γ = none ∧ ∀ k, h1.frag γ k = none) ∧
         (h2.auth γ = none ∧ ∀ k, h2.frag γ k = none)) := by
      constructor
      · rintro ⟨ha, hf⟩
        dsimp only [GroundHeap.union] at ha hf
        have ha1 : h1.auth γ = none := by cases h : h1.auth γ <;> simp_all
        have ha2 : h2.auth γ = none := by rw [ha1] at ha; exact ha
        refine ⟨⟨ha1, fun k => ?_⟩, ⟨ha2, fun k => ?_⟩⟩
        · have := hf k; cases h : h1.frag γ k <;> simp_all
        · have := hf k; cases h : h1.frag γ k <;> simp_all
      · rintro ⟨⟨ha1, hf1⟩, ⟨ha2, hf2⟩⟩
        exact ⟨by simp [GroundHeap.union, ha1, ha2], fun k => by simp [GroundHeap.union, hf1 k, hf2 k]⟩
    by_cases he1 : h1.auth γ = none ∧ ∀ k, h1.frag γ k = none
    · by_cases he2 : h2.auth γ = none ∧ ∀ k, h2.frag γ k = none
      · have he12 := hunion_empty.mpr ⟨he1, he2⟩
        rw [groundGhostUR_authNatMap_car_none he12,
            groundGhostUR_authNatMap_car_none he1,
            groundGhostUR_authNatMap_car_none he2]; rfl
      · have hne12 : ¬ ((h1.union h2).auth γ = none ∧ ∀ k, (h1.union h2).frag γ k = none) :=
          fun h => he2 (hunion_empty.mp h).2
        rw [groundGhostUR_authNatMap_car_some hne12,
            groundGhostUR_authNatMap_car_none he1,
            groundGhostUR_authNatMap_car_some he2, opt_none_op_id]
        congr 1
        dsimp only [groundNatMapView, GroundHeap.union]
        rw [he1.1]
        congr 1
        apply Iris.GenMap.ext; funext k
        simp [he1.2 k]
    · by_cases he2 : h2.auth γ = none ∧ ∀ k, h2.frag γ k = none
      · have hne12 : ¬ ((h1.union h2).auth γ = none ∧ ∀ k, (h1.union h2).frag γ k = none) :=
          fun h => he1 (hunion_empty.mp h).1
        rw [groundGhostUR_authNatMap_car_some hne12,
            groundGhostUR_authNatMap_car_some he1,
            groundGhostUR_authNatMap_car_none he2, opt_op_none_id]
        congr 1
        dsimp only [groundNatMapView, GroundHeap.union]
        congr 1
        · cases h1.auth γ <;> simp [he2.1]
        · apply Iris.GenMap.ext; funext k
          cases h1f : h1.frag γ k <;> simp [h1f, he2.2 k]
      · have hne12 : ¬ ((h1.union h2).auth γ = none ∧ ∀ k, (h1.union h2).frag γ k = none) :=
          fun h => he1 (hunion_empty.mp h).1
        rw [groundGhostUR_authNatMap_car_some hne12,
            groundGhostUR_authNatMap_car_some he1,
            groundGhostUR_authNatMap_car_some he2]
        change some _ = some (groundNatMapView h1 hv1 γ • groundNatMapView h2 hv2 γ)
        congr 1
        dsimp only [groundNatMapView, Iris.View.Op]
        change Iris.View.mk _ _ = Iris.View.mk _ _
        congr 1
        · dsimp only [GroundHeap.union]
          rcases hd.2.1 γ with h1a | h2a
          · rw [h1a]; cases h2.auth γ <;> rfl
          · rw [h2a]; cases h1.auth γ <;> rfl
        · apply Iris.GenMap.ext; funext k
          change ((h1.union h2).frag γ k).map _ =
            Iris.ORA.op ((h1.frag γ k).map _) ((h2.frag γ k).map _)
          dsimp only [GroundHeap.union]
          rcases hd.2.2.1 γ k with h1f | h2f
          · rw [h1f]; cases h2.frag γ k <;> rfl
          · rw [h2f]; cases h1.frag γ k <;> rfl

/-- Embed a valid `GroundHeap` into `WorldURCore V DivW`. -/
@[expose] noncomputable def groundWorldCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    (h : GroundHeap) (hv : h.GhostValid) : WorldURCore V DivW :=
  (◯V (groundPhysFragCore h.phys), ((Iris.UORA.unit : StopTraceURCore State DivW), groundGhostUR h hv))

theorem groundWorldCore_empty {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    groundWorldCore V DivW GroundHeap.empty GroundHeap.empty_ghostValid = Iris.UORA.unit := by
  refine Prod.ext ?_ (Prod.ext rfl groundGhostUR_empty)
  exact congrArg Iris.View.Frag groundPhysFragCore_empty

theorem groundWorldCore_op_of_disjoint {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) {h1 h2 : GroundHeap}
    (hd : h1.Disjoint h2) (hv1 : h1.GhostValid) (hv2 : h2.GhostValid) :
    groundWorldCore V DivW (h1.union h2) (GroundHeap.ghostValid_union hd hv1 hv2) =
      groundWorldCore V DivW h1 hv1 • groundWorldCore V DivW h2 hv2 := by
  refine Prod.ext ?_ (Prod.ext Iris.UORA.unit_left_id.symm
    (groundGhostUR_op_of_disjoint hd hv1 hv2))
  exact congrArg Iris.View.Frag (groundPhysFragCore_op_of_disjoint hd)

theorem worldURCore_validN_of_rel_ghost {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    {s : State} {f : MachineFragCore Regs LinuxUR} {g : GhostUR}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s))
    (hrel : MachineRelPropCore V s f) (hg : ✓{0} g) :
    ✓{0} ((◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)) : WorldURCore V DivW) :=
  ⟨(Iris.View.frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mpr ⟨⟨(s, false)⟩, hva, hsig, hrel⟩,
   ⟨Iris.UORA.unit_valid.validN, hg⟩⟩

theorem groundWorldCore_validN_of_matches {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) {s : State} {h : GroundHeap}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s)) (hm : h.Matches (V.stateMem s)) :
    ✓{0} (groundWorldCore V DivW h hm.2) :=
  worldURCore_validN_of_rel_ghost V DivW hva hsig (machineRelPropCore_groundPhysFragCore V hm.1)
    (groundGhostUR_validN h hm.2)

/-! ## Projection `WorldURCore → GroundHeap` (`extractGroundHeapCore`) -/

/-- Project `DataCellUR` data memory at `m` to a ground physical map. -/
@[expose] def physOfDataMem (m : Memory) (dm : BitVec 64 → Option DataCellUR) :
    BitVec 64 → Option GroundCell := fun a =>
  match dm a with
  | none => none
  | some (.inl (.excl ⟨.uninit⟩)) => some (.rw (m.read8 a))
  | some (.inl (.excl ⟨.protNone⟩)) => some .protNone
  | some (.inl (.excl ⟨.lazyFree⟩)) => some .lazy
  | some (.inr (.own q, _)) => if q.val = 1 then some (.rw (m.read8 a)) else some (.ro (m.read8 a))
  | some (.inr (.discard, _)) => some (.ro (m.read8 a))
  | some (.inr (.ownDiscard _, _)) => some (.ro (m.read8 a))
  | some (.inl .invalid) => none
  | some .invalid => none

/-- Project `.authNatMap` authoritative maps from `GhostUR`. -/
@[expose] noncomputable def authOfGhost (g : GhostUR) :
    Nat → Option (Nat → Option (List (BitVec 8))) := fun γ =>
  match (g .authNatMap).car γ with
  | some v =>
    match v.auth with
    | some (_, ag) => agreeValOpt ag
    | none => none
  | none => none

/-- Project `.authNatMap` fragment entries from `GhostUR`. -/
@[expose] noncomputable def fragOfGhost (g : GhostUR) :
    Nat → Nat → Option (List (BitVec 8)) := fun γ k =>
  match (g .authNatMap).car γ with
  | some v =>
    match v.frag.car k with
    | some (_, ag) => agreeValOpt ag
    | none => none
  | none => none

/-- Extract a `GroundHeap` from a concrete `(m, f, g)` triple. -/
@[expose] noncomputable def extractGroundHeapCore {Regs : Type}
    (m : Memory) (f : MachineFragCore Regs LinuxUR) (g : GhostUR) : GroundHeap where
  phys := physOfDataMem m f.dataMem
  auth := authOfGhost g
  frag := fragOfGhost g

theorem physOfDataMem_matches_core {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {f : MachineFragCore Regs LinuxUR} (hrel : MachineRelPropCore V s f) :
    GroundHeap.PhysMatches (physOfDataMem (V.stateMem s) f.dataMem) (V.stateMem s) := by
  intro a c hc
  dsimp only [physOfDataMem] at hc
  cases hdm : f.dataMem a with
  | none => rw [hdm] at hc; nomatch hc
  | some cell =>
    rw [hdm] at hc
    have hcell := hrel.2.2.1 a cell hdm
    rcases cell with (⟨⟨tag⟩⟩ | _) | ⟨dq, ag⟩ | _
    · cases tag with
      | uninit =>
        injection hc with heq; subst heq
        exact ⟨rfl, hcell.1, hcell.2⟩
      | protNone =>
        injection hc with heq; subst heq
        exact hcell
      | lazyFree =>
        injection hc with heq; subst heq
        exact hcell
    · nomatch hc
    · obtain ⟨_, b, _, hnlf, hr8, hperm⟩ := hcell
      cases dq with
      | own q =>
        dsimp only at hc
        split at hc
        · injection hc with heq; subst heq
          exact ⟨rfl, hperm, hnlf⟩
        · injection hc with heq; subst heq
          exact ⟨rfl, by rw [hperm]; rfl, hnlf⟩
      | discard =>
        injection hc with heq; subst heq
        exact ⟨rfl, hperm, hnlf⟩
      | ownDiscard q =>
        injection hc with heq; subst heq
        exact ⟨rfl, by rw [hperm]; rfl, hnlf⟩
    · nomatch hc

theorem ghostOf_ghostValid_core {Regs : Type} {m : Memory}
    {f : MachineFragCore Regs LinuxUR} {g : GhostUR} (hg : ✓{0} g) :
    (extractGroundHeapCore m f g).GhostValid := by
  dsimp only [extractGroundHeapCore, GroundHeap.GhostValid]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := (g .authNatMap).bound
    refine ⟨B, fun γ hγ => ⟨?_, fun k => ?_⟩⟩
    · simp [authOfGhost, hB γ hγ]
    · simp [fragOfGhost, hB γ hγ]
  · intro γ
    cases hγ : (g .authNatMap).car γ with
    | none => exact ⟨0, fun k _ => by simp [fragOfGhost, hγ]⟩
    | some v =>
      obtain ⟨BK, hBK⟩ := v.frag.bound
      exact ⟨BK, fun k hk => by simp [fragOfGhost, hγ, hBK k hk]⟩
  · intro γ mp k bs ha hf
    dsimp only [authOfGhost] at ha
    dsimp only [fragOfGhost] at hf
    cases hγ : (g .authNatMap).car γ with
    | none => rw [hγ] at ha; nomatch ha
    | some v =>
      rw [hγ] at ha hf; dsimp only at ha hf
      have hv : ✓{0} v := by
        have := hg .authNatMap γ
        rwa [hγ] at this
      cases hva : v.auth with
      | none => rw [hva] at ha; nomatch ha
      | some pa =>
        rcases pa with ⟨dqa, aga⟩
        rw [hva] at ha; dsimp only at ha
        have haga : aga = Iris.toAgree ⟨mp⟩ := agreeValOpt_eq_some_iff.mp ha
        cases hvf : v.frag.car k with
        | none => rw [hvf] at hf; nomatch hf
        | some pf =>
          rcases pf with ⟨dqf, agf⟩
          rw [hvf] at hf; dsimp only at hf
          have hagf : agf = Iris.toAgree ⟨bs⟩ := agreeValOpt_eq_some_iff.mp hf
          dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hv
          rw [hva] at hv
          obtain ⟨_, ⟨mp'⟩, hdist, hrelv⟩ := hv
          have hmp_eq : mp' = mp := by
            have hd := hdist.symm.trans (Iris.OFE.Dist.of_eq haga)
            exact congrArg DiscreteVal.val (Iris.toAgree.inj hd)
          subst hmp_eq
          obtain ⟨_, bs', hagf', hmk⟩ := hrelv k (dqf, agf) hvf
          have hbs_eq : bs' = bs := by
            have := hagf'.symm.trans hagf
            exact congrArg DiscreteVal.val (Iris.Agree.toAgree_inj this)
          subst hbs_eq
          exact hmk

theorem extractGroundHeapCore_matches {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {f : MachineFragCore Regs LinuxUR} {g : GhostUR}
    (hrel : MachineRelPropCore V s f) (hg : ✓{0} g) :
    (extractGroundHeapCore (V.stateMem s) f g).Matches (V.stateMem s) :=
  ⟨physOfDataMem_matches_core V hrel, ghostOf_ghostValid_core hg⟩

theorem extractGroundHeapCore_groundWorld {Regs : Type} {m : Memory} {h : GroundHeap}
    (hm : h.Matches m) :
    extractGroundHeapCore m (groundPhysFragCore (Regs := Regs) h.phys) (groundGhostUR h hm.2) = h := by
  apply GroundHeap.ext
  · funext a
    dsimp only [extractGroundHeapCore, physOfDataMem, groundPhysFragCore]
    cases hpa : h.phys a with
    | none => rfl
    | some gc =>
      have hg := hm.1 a gc hpa
      cases gc with
      | rw b =>
        change (if (1 : Rat) = 1 then some (GroundCell.rw (m.read8 a)) else _) = some (GroundCell.rw b)
        simp [hg.1]
      | ro b =>
        change some (GroundCell.ro (m.read8 a)) = some (GroundCell.ro b)
        rw [hg.1]
      | protNone => rfl
      | lazy => rfl
  · funext γ
    dsimp only [extractGroundHeapCore, authOfGhost]
    by_cases he : h.auth γ = none ∧ ∀ k, h.frag γ k = none
    · rw [groundGhostUR_authNatMap_car_none he, he.1]
    · rw [groundGhostUR_authNatMap_car_some he]
      dsimp only [groundNatMapView]
      cases ha : h.auth γ with
      | none => rfl
      | some mp => exact agreeValOpt_toAgree mp
  · funext γ k
    dsimp only [extractGroundHeapCore, fragOfGhost]
    by_cases he : h.auth γ = none ∧ ∀ k, h.frag γ k = none
    · rw [groundGhostUR_authNatMap_car_none he, he.2 k]
    · rw [groundGhostUR_authNatMap_car_some he]
      dsimp only [groundNatMapView]
      cases hf : h.frag γ k with
      | none => rfl
      | some bs => exact agreeValOpt_toAgree bs

/-! ## Composition & Compatibility Lemmas -/

theorem machineRelPropCore_op_groundPhys {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {f : MachineFragCore Regs LinuxUR}
    {phys : BitVec 64 → Option GroundCell}
    (hrel : MachineRelPropCore V s f)
    (hm : GroundHeap.PhysMatches phys (V.stateMem s))
    (hdisj : ∀ a, physOfDataMem (V.stateMem s) f.dataMem a = none ∨ phys a = none ∨
      ∃ b, physOfDataMem (V.stateMem s) f.dataMem a = some (.ro b) ∧ phys a = some (.ro b)) :
    MachineRelPropCore V s (f • groundPhysFragCore phys) := by
  rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc,
    hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel _ (f.regs • none); rwa [opt_op_none_id]
  · change DfracAgreeOptRel _ (f.tpidr • none); rwa [opt_op_none_id]
  · intro a c hc
    change (f.dataMem a • (phys a).map groundCellToDataCell) = some c at hc
    cases hfa : f.dataMem a with
    | none =>
      rw [hfa, opt_none_op_id] at hc
      exact (machineRelPropCore_groundPhysFragCore V hm).2.2.1 a c hc
    | some c1 =>
      cases hpa : phys a with
      | none =>
        rw [hfa, hpa, Option.map_none, opt_op_none_id] at hc
        injection hc with heq; subst heq
        exact hdata a c1 hfa
      | some gc =>
        have hcell1 := hdata a c1 hfa
        have hgc := hm a gc hpa
        rcases hdisj a with hfn | hpn | ⟨b, hfro, hpro⟩
        · dsimp only [physOfDataMem] at hfn
          rw [hfa] at hfn
          rcases c1 with (⟨⟨tag⟩⟩ | _) | ⟨dq1, ag1⟩ | _
          · cases tag <;> nomatch hfn
          · exact False.elim hcell1
          · cases dq1 with
            | own q => dsimp only at hfn; split at hfn <;> nomatch hfn
            | discard => nomatch hfn
            | ownDiscard _ => nomatch hfn
          · exact False.elim hcell1
        · rw [hpa] at hpn; nomatch hpn
        · rw [hpa] at hpro; injection hpro with heq; subst heq
          dsimp only [physOfDataMem] at hfro
          rw [hfa] at hfro
          rw [hfa, hpa, Option.map_some] at hc
          change some (c1 • groundCellToDataCell (.ro b)) = some c at hc
          injection hc with hceq; subst hceq
          rcases c1 with (⟨⟨tag⟩⟩ | _) | ⟨dq1, ag1⟩ | _
          · cases tag <;> nomatch hfro
          · exact False.elim hcell1
          · obtain ⟨hdq1, b1, rfl, hnlf, hr8, hperm1⟩ := hcell1
            obtain ⟨hr8', hperm', _⟩ := hgc
            have hb_eq : b1 = b := hr8.symm.trans hr8'
            subst hb_eq
            change DataCellRel (V.stateMem s) a (.inr (dq1 • .discard,
              Iris.toAgree (DiscreteVal.mk b1) • Iris.toAgree (DiscreteVal.mk b1)))
            rw [Iris.Agree.idemp]
            cases dq1 with
            | own q =>
              dsimp only at hfro
              by_cases hq1 : q.val = 1
              · simp only [hq1, ↓reduceIte] at hfro; nomatch hfro
              · have hqle : q.val ≤ 1 := hdq1
                have hqlt : q.val < 1 := by grind
                exact ⟨hqlt, b1, rfl, hnlf, hr8, hperm1⟩
            | discard =>
              exact ⟨trivial, b1, rfl, hnlf, hr8, hperm1⟩
            | ownDiscard q =>
              exact ⟨hdq1, b1, rfl, hnlf, hr8, hperm1⟩
          · exact False.elim hcell1
  · intro a ag hag
    change Iris.ORA.op (f.codeMem a) (none : Option CodeCellUR) = some ag at hag
    rw [opt_op_none_id] at hag; exact hcode a ag hag
  · intro a ag hag
    change Iris.ORA.op (f.anonMem a) (none : Option (Iris.Agree (DiscreteVal Bool))) = some ag at hag
    rw [opt_op_none_id] at hag; exact hanon a ag hag
  · change ExclOptRel _ (f.brk • none); rwa [opt_op_none_id]
  · change f.physBudget.val + 0 ≤ (V.stateOs s).physMemAvail; simpa using hphys
  · intro fd x hx
    change Iris.ORA.op (f.fds fd) (none : Option (Iris.DFrac × Iris.Agree (DiscreteVal FdEntry))) = some x at hx
    rw [opt_op_none_id] at hx; exact hfds fd x hx
  · change f.fdCredit.val + 0 ≤ freeDynamicFds (V.stateOs s).fs; simpa using hfdc
  · change ExclOptRel (StdinViewRel (V.stateOs s) (f.stdout • none)) (f.stdin • none)
    rw [opt_op_none_id, opt_op_none_id]; exact hstdin
  · change ExclOptRel (StdoutViewRel (V.stateOs s) (f.stderr • none)) (f.stdout • none)
    rw [opt_op_none_id, opt_op_none_id]; exact hstdout
  · change ExclOptRel (StderrViewRel (V.stateOs s)) (f.stderr • none); rwa [opt_op_none_id]
  · change DfracAgreeOptRel _ (f.fsEntries • none); rwa [opt_op_none_id]
  · change VaSlotsRelCore V.vaCfg (V.stateMem s) (f.vaSlots • {}); rwa [vaAccount_unit_right_id]
  · change ExclOptRel _ (f.sigActions • none); rwa [opt_op_none_id]
  · change ExclOptRel _ (f.sigAltStack • none); rwa [opt_op_none_id]
  · intro k hk
    change ExclBound.opOpt f.exclBound.bound none = some k at hk
    cases hf_b : f.exclBound.bound
    · rw [hf_b] at hk; nomatch hk
    · rw [hf_b] at hk; exact hexcl k (hf_b.trans hk)
  · change ExclOptRel _ (f.sigMask • none); rwa [opt_op_none_id]
  · refine ⟨by change ExclOptRel _ (f.sigPending • none); rw [opt_op_none_id]; exact hsp.1, fun ag hag => ?_⟩
    change Iris.ORA.op f.oomMode (none : Option (Iris.Agree (DiscreteVal Bool))) = some ag at hag
    rw [opt_op_none_id] at hag; exact hsp.2 ag hag

/-- Frozen read-only/read-execute pool fragment over `frozenDom` (identical to `memPoolFrag`
    whenever `frozenDom` contains only non-`lazyFree` `Perm.rx` / `Perm.ro` bytes). -/
@[expose] def frozenPoolFragCore {Regs : Type} (m : Memory) (frozenDom : BitVec 64 → Bool) :
    MachineFragCore Regs LinuxUR where
  dataMem := fun a =>
    if frozenDom a && (m.perm a == some Perm.ro || m.perm a == some Perm.rx) && !m.isLazyFree a then
      some (.inr (.discard, Iris.toAgree ⟨m.read8 a⟩))
    else
      none
  codeMem := fun a =>
    if frozenDom a && m.perm a == some Perm.rx && !m.isLazyFree a then
      some (Iris.toAgree ⟨m.read8 a⟩)
    else
      none
  os := {}

theorem frozenPoolFragCore_idemp {Regs : Type} (m : Memory) (frozenDom : BitVec 64 → Bool) :
    frozenPoolFragCore (Regs := Regs) m frozenDom • frozenPoolFragCore m frozenDom =
      frozenPoolFragCore m frozenDom := by
  refine MachineFragCore.extLinux rfl rfl ?_ ?_ (funext fun _ => rfl)
    rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · funext a
    change (frozenPoolFragCore (Regs := Regs) m frozenDom).dataMem a •
      (frozenPoolFragCore (Regs := Regs) m frozenDom).dataMem a = _
    dsimp only [frozenPoolFragCore]
    split
    · change some (Iris.Csum.inr (Iris.DFrac.discard • Iris.DFrac.discard,
        Iris.toAgree (DiscreteVal.mk (m.read8 a)) • Iris.toAgree (DiscreteVal.mk (m.read8 a)))) = _
      rw [Iris.DFrac.op_discard, Iris.Agree.idemp]
    · rfl
  · funext a
    change (frozenPoolFragCore (Regs := Regs) m frozenDom).codeMem a •
      (frozenPoolFragCore (Regs := Regs) m frozenDom).codeMem a = _
    dsimp only [frozenPoolFragCore]
    split
    · change some (Iris.toAgree (DiscreteVal.mk (m.read8 a)) • Iris.toAgree (DiscreteVal.mk (m.read8 a))) = _
      rw [Iris.Agree.idemp]
    · rfl

theorem machineRelPropCore_op_frozenPool {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {f : MachineFragCore Regs LinuxUR} {frozenDom : BitVec 64 → Bool}
    (hrel : MachineRelPropCore V s f)
    (hfrozen : ∀ a, frozenDom a = true →
      ((V.stateMem s).perm a = some Perm.rx ∨ (V.stateMem s).perm a = some Perm.ro) ∧
      (V.stateMem s).isLazyFree a = false) :
    MachineRelPropCore V s (frozenPoolFragCore (V.stateMem s) frozenDom • f) := by
  rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc,
    hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel _ (none • f.regs); rwa [opt_none_op_id]
  · change DfracAgreeOptRel _ (none • f.tpidr); rwa [opt_none_op_id]
  · intro a c hc
    change ((frozenPoolFragCore (Regs := Regs) (V.stateMem s) frozenDom).dataMem a • f.dataMem a) = some c at hc
    by_cases hdom : frozenDom a = true
    · obtain ⟨hperm_rxro, hnlf⟩ := hfrozen a hdom
      have hmp : (frozenPoolFragCore (Regs := Regs) (V.stateMem s) frozenDom).dataMem a =
          some (.inr (.discard, Iris.toAgree ⟨(V.stateMem s).read8 a⟩)) := by
        dsimp only [frozenPoolFragCore]
        have hro_t : ((V.stateMem s).perm a == some Perm.ro || (V.stateMem s).perm a == some Perm.rx) = true := by
          rcases hperm_rxro with h | h <;> rw [h] <;> decide
        simp [hdom, hro_t, hnlf]
      rw [hmp] at hc
      cases hfa : f.dataMem a with
      | none =>
        rw [hfa, opt_op_none_id] at hc
        injection hc with heq; subst heq
        refine ⟨trivial, (V.stateMem s).read8 a, rfl, hnlf, rfl, ?_⟩
        rcases hperm_rxro with h | h <;> rw [h] <;> decide
      | some c2 =>
        have hcell2 := hdata a c2 hfa
        rcases c2 with (⟨⟨tag⟩⟩ | _) | ⟨dq2, ag2⟩ | _
        · cases tag <;> rcases hperm_rxro with h | h <;>
            (dsimp only [DataCellRel] at hcell2; rw [h] at hcell2;
             first | cases hcell2.1 | cases hcell2)
        · exact False.elim hcell2
        · obtain ⟨_, b2, rfl, _, hr8, hperm2⟩ := hcell2
          cases dq2 with
          | discard =>
            rw [hfa] at hc
            change some (Iris.Csum.inr (Iris.ORA.op Iris.DFrac.discard Iris.DFrac.discard,
              Iris.ORA.op (Iris.toAgree (DiscreteVal.mk ((V.stateMem s).read8 a)))
                (Iris.toAgree (DiscreteVal.mk b2)))) = some c at hc
            rw [hr8, Iris.Agree.idemp] at hc
            injection hc with heq; subst heq
            exact ⟨trivial, b2, rfl, hnlf, hr8, hperm2⟩
          | own _ | ownDiscard _ =>
            rcases hperm_rxro with h | h <;> (rw [h] at hperm2; nomatch hperm2)
        · exact False.elim hcell2
    · have hdom_f : frozenDom a = false := Bool.eq_false_iff.mpr hdom
      have hmp : (frozenPoolFragCore (Regs := Regs) (V.stateMem s) frozenDom).dataMem a = none := by
        simp [frozenPoolFragCore, hdom_f]
      rw [hmp, opt_none_op_id] at hc
      exact hdata a c hc
  · intro a ag hag
    change ((frozenPoolFragCore (Regs := Regs) (V.stateMem s) frozenDom).codeMem a • f.codeMem a) = some ag at hag
    by_cases hrx : (frozenDom a && ((V.stateMem s).perm a == some Perm.rx) && !(V.stateMem s).isLazyFree a) = true
    · have hmp : (frozenPoolFragCore (Regs := Regs) (V.stateMem s) frozenDom).codeMem a =
          some (Iris.toAgree ⟨(V.stateMem s).read8 a⟩) := by
        dsimp only [frozenPoolFragCore]; rw [hrx]; rfl
      have hperm_rx : (V.stateMem s).perm a = some Perm.rx := by
        have h1 : ((V.stateMem s).perm a == some Perm.rx) = true := by
          simp only [Bool.and_eq_true] at hrx; exact hrx.1.2
        exact eq_of_beq h1
      have hnlf : (V.stateMem s).isLazyFree a = false := by
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hrx; exact hrx.2
      rw [hmp] at hag
      cases hfa : f.codeMem a with
      | none =>
        rw [hfa, opt_op_none_id] at hag
        injection hag with heq; subst heq
        exact ⟨(V.stateMem s).read8 a, rfl, hperm_rx, hnlf, rfl⟩
      | some ag2 =>
        obtain ⟨b2, rfl, _, _, hr8⟩ := hcode a ag2 hfa
        rw [hfa] at hag
        change some (Iris.ORA.op (Iris.toAgree (DiscreteVal.mk ((V.stateMem s).read8 a)))
          (Iris.toAgree (DiscreteVal.mk b2))) = some ag at hag
        rw [hr8, Iris.Agree.idemp] at hag
        injection hag with heq; subst heq
        exact ⟨b2, rfl, hperm_rx, hnlf, hr8⟩
    · have hrx_f : (frozenDom a && ((V.stateMem s).perm a == some Perm.rx) && !(V.stateMem s).isLazyFree a) = false :=
        Bool.eq_false_iff.mpr hrx
      have hmp : (frozenPoolFragCore (Regs := Regs) (V.stateMem s) frozenDom).codeMem a = none := by
        dsimp only [frozenPoolFragCore]; rw [hrx_f]; rfl
      rw [hmp, opt_none_op_id] at hag
      exact hcode a ag hag
  · intro a ag hag
    change Iris.ORA.op (none : Option (Iris.Agree (DiscreteVal Bool))) (f.anonMem a) = some ag at hag
    rw [opt_none_op_id] at hag; exact hanon a ag hag
  · change ExclOptRel _ (none • f.brk); rwa [opt_none_op_id]
  · change 0 + f.physBudget.val ≤ (V.stateOs s).physMemAvail; simpa using hphys
  · intro fd x hx
    change Iris.ORA.op (none : Option (Iris.DFrac × Iris.Agree (DiscreteVal FdEntry))) (f.fds fd) = some x at hx
    rw [opt_none_op_id] at hx; exact hfds fd x hx
  · change 0 + f.fdCredit.val ≤ freeDynamicFds (V.stateOs s).fs; simpa using hfdc
  · change ExclOptRel _ (none • f.stdin); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.stdout); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.stderr); rwa [opt_none_op_id]
  · change DfracAgreeOptRel _ (none • f.fsEntries); rwa [opt_none_op_id]
  · change VaSlotsRelCore V.vaCfg (V.stateMem s) ({} • f.vaSlots); rwa [vaAccount_unit_left_id]
  · change ExclOptRel _ (none • f.sigActions); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.sigAltStack); rwa [opt_none_op_id]
  · intro k hk
    change ExclBound.opOpt none f.exclBound.bound = some k at hk
    exact hexcl k hk
  · change ExclOptRel _ (none • f.sigMask); rwa [opt_none_op_id]
  · refine ⟨by change ExclOptRel _ (none • f.sigPending); rw [opt_none_op_id]; exact hsp.1, fun ag hag => ?_⟩
    change Iris.ORA.op (none : Option (Iris.Agree (DiscreteVal Bool))) f.oomMode = some ag at hag
    rw [opt_none_op_id] at hag; exact hsp.2 ag hag

theorem machineRelPropCore_op_regs {State Regs : Type} (V : LinuxCpuView State Regs)
    {s : State} {f : MachineFragCore Regs LinuxUR}
    (hregs_none : f.regs = none) (hrel : MachineRelPropCore V s f) :
    MachineRelPropCore V s (fragRegsCore (V.stateRegs s) • f) := by
  rcases hrel with ⟨_, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc,
    hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ExclOptRel _ (Iris.ORA.op (some (Iris.Excl.excl ⟨V.stateRegs s⟩)) f.regs)
    rw [hregs_none, opt_op_none_id]; rfl
  · change DfracAgreeOptRel _ (none • f.tpidr); rwa [opt_none_op_id]
  · intro a c hc; change Iris.ORA.op (none : Option DataCellUR) (f.dataMem a) = some c at hc
    rw [opt_none_op_id] at hc; exact hdata a c hc
  · intro a ag hag; change Iris.ORA.op (none : Option CodeCellUR) (f.codeMem a) = some ag at hag
    rw [opt_none_op_id] at hag; exact hcode a ag hag
  · intro a ag hag; change Iris.ORA.op (none : Option (Iris.Agree (DiscreteVal Bool))) (f.anonMem a) = some ag at hag
    rw [opt_none_op_id] at hag; exact hanon a ag hag
  · change ExclOptRel _ (none • f.brk); rwa [opt_none_op_id]
  · change 0 + f.physBudget.val ≤ (V.stateOs s).physMemAvail; simpa using hphys
  · intro fd x hx; change Iris.ORA.op (none : Option (Iris.DFrac × Iris.Agree (DiscreteVal FdEntry))) (f.fds fd) = some x at hx
    rw [opt_none_op_id] at hx; exact hfds fd x hx
  · change 0 + f.fdCredit.val ≤ freeDynamicFds (V.stateOs s).fs; simpa using hfdc
  · change ExclOptRel _ (none • f.stdin); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.stdout); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.stderr); rwa [opt_none_op_id]
  · change DfracAgreeOptRel _ (none • f.fsEntries); rwa [opt_none_op_id]
  · change VaSlotsRelCore V.vaCfg (V.stateMem s) ({} • f.vaSlots); rwa [vaAccount_unit_left_id]
  · change ExclOptRel _ (none • f.sigActions); rwa [opt_none_op_id]
  · change ExclOptRel _ (none • f.sigAltStack); rwa [opt_none_op_id]
  · intro k hk
    change ExclBound.opOpt none f.exclBound.bound = some k at hk
    exact hexcl k hk
  · change ExclOptRel _ (none • f.sigMask); rwa [opt_none_op_id]
  · refine ⟨by change ExclOptRel _ (none • f.sigPending); rw [opt_none_op_id]; exact hsp.1, fun ag hag => ?_⟩
    change Iris.ORA.op (none : Option (Iris.Agree (DiscreteVal Bool))) f.oomMode = some ag at hag
    rw [opt_none_op_id] at hag; exact hsp.2 ag hag

theorem ghostUR_validN_op_groundGhost {g : GhostUR} {h : GroundHeap}
    (hg : ✓{0} g) (hv : h.GhostValid)
    (hdisj_a : ∀ γ, authOfGhost g γ = none ∨ h.auth γ = none)
    (hdisj_f : ∀ γ k, fragOfGhost g γ k = none ∨ h.frag γ k = none)
    (hdisj_af : ∀ γ mp k bs,
      ((authOfGhost g γ = some mp ∧ h.frag γ k = some bs) ∨
       (h.auth γ = some mp ∧ fragOfGhost g γ k = some bs)) → mp k = some bs) :
    ✓{0} (g • groundGhostUR h hv) := by
  intro s
  cases s with
  | exclNat | exclBytes | agreeBytes | dfracNat | dfracBytes =>
    change ✓{0} (Iris.ORA.op (g _) Iris.UORA.unit)
    rw [ucmra_unit_right_id]
    exact hg _
  | authNatMap =>
    intro γ
    change ✓{0} (((g • groundGhostUR h hv) .authNatMap).car γ)
    rw [ghostUR_op_car]
    cases hgγ : (g .authNatMap).car γ with
    | none =>
      rw [opt_none_op_id]
      by_cases he : h.auth γ = none ∧ ∀ k, h.frag γ k = none
      · rw [groundGhostUR_authNatMap_car_none he]; trivial
      · rw [groundGhostUR_authNatMap_car_some he]; exact groundNatMapView_validN h hv γ
    | some v1 =>
      have hv1 : ✓{0} v1 := by
        have := hg .authNatMap γ; rwa [hgγ] at this
      by_cases he : h.auth γ = none ∧ ∀ k, h.frag γ k = none
      · rw [groundGhostUR_authNatMap_car_none he, opt_op_none_id]; exact hv1
      · rw [groundGhostUR_authNatMap_car_some he]
        change ✓{0} (v1 • groundNatMapView h hv γ)
        dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op]
        have hfrag_disj : ∀ k, v1.frag.car k = none ∨ h.frag γ k = none := by
          intro k
          cases hfk : v1.frag.car k with
          | none => exact .inl rfl
          | some pf =>
            rcases pf with ⟨dqf, agf⟩
            have hvf : ✓{0} agf := by
              cases hva : v1.auth with
              | none =>
                dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hv1; rw [hva] at hv1
                obtain ⟨_, hrelv⟩ := hv1
                obtain ⟨_, bs', rfl, _⟩ := hrelv k (dqf, agf) hfk
                exact Iris.Agree.toAgree_validN
              | some pa =>
                dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hv1; rw [hva] at hv1
                obtain ⟨_, _, _, hrelv⟩ := hv1
                obtain ⟨_, bs', rfl, _⟩ := hrelv k (dqf, agf) hfk
                exact Iris.Agree.toAgree_validN
            obtain ⟨bs1, hbs1, _⟩ := agreeValOpt_of_validN hvf
            have hfg : fragOfGhost g γ k = some bs1 := by
              simp [fragOfGhost, hgγ, hfk, hbs1]
            rcases hdisj_f γ k with h1n | h2n
            · rw [hfg] at h1n; nomatch h1n
            · exact .inr h2n
        cases hv1a : v1.auth with
        | some pa1 =>
          rcases pa1 with ⟨dq1, ag1⟩
          dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hv1; rw [hv1a] at hv1
          obtain ⟨hdq1, ⟨mp1⟩, hdist1, hrelv1⟩ := hv1
          have hag1 : ag1 = Iris.toAgree ⟨mp1⟩ := Iris.OFE.Discrete.discrete_0 hdist1
          have hauth1 : authOfGhost g γ = some mp1 := by
            simp [authOfGhost, hgγ, hv1a, hag1, agreeValOpt_toAgree]
          have hha_none : h.auth γ = none := by
            rcases hdisj_a γ with h1n | h2n
            · rw [hauth1] at h1n; nomatch h1n
            · exact h2n
          have hv2a : (groundNatMapView h hv γ).auth = none := by
            simp [groundNatMapView, hha_none]
          rw [hv2a]
          dsimp only [Iris.optionOp]
          refine ⟨hdq1, ⟨mp1⟩, hdist1, fun k x hx => ?_⟩
          change (v1.frag.car k • (groundNatMapView h hv γ).frag.car k) = some x at hx
          rcases hfrag_disj k with h1n | h2n
          · rw [h1n, opt_none_op_id] at hx
            dsimp only [groundNatMapView] at hx
            cases hfk : h.frag γ k with
            | none => rw [hfk] at hx; nomatch hx
            | some bs =>
              rw [hfk] at hx; injection hx with heq; subst heq
              exact ⟨Iris.DFrac.valid_own_one, bs, rfl,
                hdisj_af γ mp1 k bs (.inl ⟨hauth1, hfk⟩)⟩
          · have hv2f : (groundNatMapView h hv γ).frag.car k = none := by
              simp [groundNatMapView, h2n]
            rw [hv2f, opt_op_none_id] at hx
            exact hrelv1 k x hx
        | none =>
          dsimp only [Iris.optionOp]
          dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hv1; rw [hv1a] at hv1
          obtain ⟨⟨mp1⟩, hrelv1⟩ := hv1
          cases hha : h.auth γ with
          | some mp2 =>
            have hv2a : (groundNatMapView h hv γ).auth = some (.own 1, Iris.toAgree ⟨mp2⟩) := by
              simp [groundNatMapView, hha]
            rw [hv2a]
            refine ⟨Iris.DFrac.valid_own_one.validN (n := 0), ⟨mp2⟩, .rfl, fun k x hx => ?_⟩
            change (v1.frag.car k • (groundNatMapView h hv γ).frag.car k) = some x at hx
            rcases hfrag_disj k with h1n | h2n
            · rw [h1n, opt_none_op_id] at hx
              dsimp only [groundNatMapView] at hx
              cases hfk : h.frag γ k with
              | none => rw [hfk] at hx; nomatch hx
              | some bs =>
                rw [hfk] at hx; injection hx with heq; subst heq
                exact ⟨Iris.DFrac.valid_own_one, bs, rfl, hv.2.2 γ mp2 k bs hha hfk⟩
            · have hv2f : (groundNatMapView h hv γ).frag.car k = none := by
                simp [groundNatMapView, h2n]
              rw [hv2f, opt_op_none_id] at hx
              obtain ⟨hdqf, bs1, hagf, _⟩ := hrelv1 k x hx
              have hfg : fragOfGhost g γ k = some bs1 := by
                rcases x with ⟨dqx, agx⟩
                dsimp only at hagf
                simp [fragOfGhost, hgγ, hx, hagf, agreeValOpt_toAgree]
              exact ⟨hdqf, bs1, hagf, hdisj_af γ mp2 k bs1 (.inr ⟨hha, hfg⟩)⟩
          | none =>
            have hv2a : (groundNatMapView h hv γ).auth = none := by
              simp [groundNatMapView, hha]
            rw [hv2a]
            let mp_comb : Nat → Option (List (BitVec 8)) := fun k =>
              match v1.frag.car k with
              | some _ => mp1 k
              | none => h.frag γ k
            refine ⟨⟨mp_comb⟩, fun k x hx => ?_⟩
            change (v1.frag.car k • (groundNatMapView h hv γ).frag.car k) = some x at hx
            rcases hfrag_disj k with h1n | h2n
            · rw [h1n, opt_none_op_id] at hx
              dsimp only [groundNatMapView] at hx
              cases hfk : h.frag γ k with
              | none => rw [hfk] at hx; nomatch hx
              | some bs =>
                rw [hfk] at hx; injection hx with heq; subst heq
                exact ⟨Iris.DFrac.valid_own_one, bs, rfl, by simp [mp_comb, h1n, hfk]⟩
            · have hv2f : (groundNatMapView h hv γ).frag.car k = none := by
                simp [groundNatMapView, h2n]
              rw [hv2f, opt_op_none_id] at hx
              obtain ⟨hdqf, bs1, hagf, hmk1⟩ := hrelv1 k x hx
              exact ⟨hdqf, bs1, hagf, by simp only [mp_comb, hx]; exact hmk1⟩

/-! ## Disjointness & Sub-Heap Extraction from Products -/

theorem extractGroundHeapCore_disjoint_groundWorld {State Regs : Type}
    (V : LinuxCpuView State Regs) {s : State} {f : MachineFragCore Regs LinuxUR} {g : GhostUR}
    {hf : GroundHeap} {hfv : hf.GhostValid}
    (hrel : MachineRelPropCore V s (f • groundPhysFragCore hf.phys))
    (hg : ✓{0} (g • groundGhostUR hf hfv)) :
    (extractGroundHeapCore (V.stateMem s) f g).Disjoint hf := by
  refine ⟨fun a => ?_, fun γ => ?_, fun γ k => ?_, fun γ mp k bs hpair => ?_⟩
  · cases hfa : f.dataMem a with
    | none => exact .inl (by simp [extractGroundHeapCore, physOfDataMem, hfa])
    | some c1 =>
      cases hpa : hf.phys a with
      | none => exact .inr (.inl rfl)
      | some gc =>
        have hcomb : (f • groundPhysFragCore hf.phys).dataMem a =
            some (c1 • groundCellToDataCell gc) := by
          change (f.dataMem a • (hf.phys a).map groundCellToDataCell) = _
          rw [hfa, hpa]; rfl
        have hcell := hrel.2.2.1 a _ hcomb
        rcases c1 with (⟨⟨_⟩⟩ | _) | ⟨dq1, ag1⟩ | _
        · cases gc <;> exact False.elim hcell
        · cases gc <;> exact False.elim hcell
        · cases gc with
          | rw b =>
            obtain ⟨hdq, _⟩ := hcell
            exact False.elim (dfrac_not_valid_op_own_one dq1 hdq)
          | protNone | lazy => exact False.elim hcell
          | ro b =>
            obtain ⟨hdq, b', hag, _, hr8, _⟩ := hcell
            have hb : b' = b :=
              congrArg DiscreteVal.val (Iris.Agree.toAgree_inj
                (agree_eq_of_op_eq_toAgree (Iris.ORA.comm.trans hag)).symm)
            subst hb
            cases dq1 with
            | own q =>
              have hqlt : q.val < 1 := Iris.ORA.Valid.validN (n := 0) hdq
              have hne : q.val ≠ 1 := by grind
              exact .inr (.inr ⟨b', by simp [extractGroundHeapCore, physOfDataMem, hfa, hne, hr8], rfl⟩)
            | discard =>
              exact .inr (.inr ⟨b', by simp [extractGroundHeapCore, physOfDataMem, hfa, hr8], rfl⟩)
            | ownDiscard _ =>
              exact .inr (.inr ⟨b', by simp [extractGroundHeapCore, physOfDataMem, hfa, hr8], rfl⟩)
        · cases gc <;> exact False.elim hcell
  · cases ha : authOfGhost g γ with
    | none => exact .inl ha
    | some mp1 =>
      cases hfa : hf.auth γ with
      | none => exact .inr rfl
      | some mp2 =>
        exfalso
        dsimp only [authOfGhost] at ha
        cases hgγ : (g .authNatMap).car γ with
        | none => rw [hgγ] at ha; nomatch ha
        | some v1 =>
          rw [hgγ] at ha; dsimp only at ha
          cases hv1a : v1.auth with
          | none => rw [hv1a] at ha; nomatch ha
          | some pa1 =>
            rcases pa1 with ⟨dq1, ag1⟩
            have hne : ¬ (hf.auth γ = none ∧ ∀ k, hf.frag γ k = none) := fun h => by
              rw [hfa] at h; nomatch h.1
            have hvalid := hg .authNatMap γ
            rw [ghostUR_op_car, hgγ, groundGhostUR_authNatMap_car_some hne] at hvalid
            change ✓{0} (v1 • groundNatMapView hf hfv γ) at hvalid
            dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op] at hvalid
            have hv2a : (groundNatMapView hf hfv γ).auth = some (.own 1, Iris.toAgree ⟨mp2⟩) := by
              simp [groundNatMapView, hfa]
            rw [hv1a, hv2a] at hvalid
            exact dfrac_not_validN_op_own_one dq1 hvalid.1
  · cases hfg : fragOfGhost g γ k with
    | none => exact .inl hfg
    | some bs1 =>
      cases hff : hf.frag γ k with
      | none => exact .inr rfl
      | some bs2 =>
        exfalso
        dsimp only [fragOfGhost] at hfg
        cases hgγ : (g .authNatMap).car γ with
        | none => rw [hgγ] at hfg; nomatch hfg
        | some v1 =>
          rw [hgγ] at hfg; dsimp only at hfg
          cases hv1f : v1.frag.car k with
          | none => rw [hv1f] at hfg; nomatch hfg
          | some pf1 =>
            rcases pf1 with ⟨dq1, ag1⟩
            have hne : ¬ (hf.auth γ = none ∧ ∀ k, hf.frag γ k = none) := fun h => by
              have := h.2 k; rw [hff] at this; nomatch this
            have hvalid := hg .authNatMap γ
            rw [ghostUR_op_car, hgγ, groundGhostUR_authNatMap_car_some hne] at hvalid
            change ✓{0} (v1 • groundNatMapView hf hfv γ) at hvalid
            have hv_frag : ✓{0} ((v1 • groundNatMapView hf hfv γ).frag) := by
              dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hvalid
              cases hva : (v1 • groundNatMapView hf hfv γ).auth with
              | none =>
                rw [hva] at hvalid; obtain ⟨a, hrelv⟩ := hvalid
                exact Iris.IsViewRel.rel_validN 0 a _ hrelv
              | some _ =>
                rw [hva] at hvalid; obtain ⟨_, a, _, hrelv⟩ := hvalid
                exact Iris.IsViewRel.rel_validN 0 a _ hrelv
            have hvk := hv_frag k
            change ✓{0} (v1.frag.car k • (groundNatMapView hf hfv γ).frag.car k) at hvk
            have hv2f : (groundNatMapView hf hfv γ).frag.car k =
                some (.own 1, Iris.toAgree ⟨bs2⟩) := by
              simp [groundNatMapView, hff]
            rw [hv1f, hv2f] at hvk
            exact dfrac_not_validN_op_own_one dq1 hvk.1
  · rcases hpair with ⟨ha1, hff⟩ | ⟨haf, hfg⟩
    · dsimp only [extractGroundHeapCore, authOfGhost] at ha1
      cases hgγ : (g .authNatMap).car γ with
      | none => rw [hgγ] at ha1; nomatch ha1
      | some v1 =>
        rw [hgγ] at ha1; dsimp only at ha1
        cases hv1a : v1.auth with
        | none => rw [hv1a] at ha1; nomatch ha1
        | some pa1 =>
          rcases pa1 with ⟨dq1, ag1⟩
          rw [hv1a] at ha1; dsimp only at ha1
          have hag1 : ag1 = Iris.toAgree ⟨mp⟩ := agreeValOpt_eq_some_iff.mp ha1
          have hne : ¬ (hf.auth γ = none ∧ ∀ k, hf.frag γ k = none) := fun h => by
            have := h.2 k; rw [hff] at this; nomatch this
          have hvalid := hg .authNatMap γ
          rw [ghostUR_op_car, hgγ, groundGhostUR_authNatMap_car_some hne] at hvalid
          change ✓{0} (v1 • groundNatMapView hf hfv γ) at hvalid
          dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op] at hvalid
          have hfa_none : hf.auth γ = none := by
            cases hfa : hf.auth γ with
            | none => rfl
            | some mp2 =>
              have hv2a : (groundNatMapView hf hfv γ).auth = some (.own 1, Iris.toAgree ⟨mp2⟩) := by
                simp [groundNatMapView, hfa]
              rw [hv1a, hv2a] at hvalid
              exact False.elim (dfrac_not_validN_op_own_one dq1 hvalid.1)
          have hv2a : (groundNatMapView hf hfv γ).auth = none := by
            simp [groundNatMapView, hfa_none]
          rw [hv1a, hv2a] at hvalid
          dsimp only [Iris.optionOp] at hvalid
          obtain ⟨_, ⟨mp'⟩, hdist, hrelv⟩ := hvalid
          have hmp_eq : mp' = mp :=
            congrArg DiscreteVal.val (Iris.toAgree.inj (hdist.symm.trans (Iris.OFE.Dist.of_eq hag1)))
          subst hmp_eq
          have hv1f_none : v1.frag.car k = none := by
            cases hvf : v1.frag.car k with
            | none => rfl
            | some pf1 =>
              rcases pf1 with ⟨dqf1, agf1⟩
              have hv_frag := (Iris.IsViewRel.rel_validN 0 (⟨mp'⟩ : NatMapAuthCarrier) _ hrelv) k
              change ✓{0} (v1.frag.car k • (groundNatMapView hf hfv γ).frag.car k) at hv_frag
              have hv2f : (groundNatMapView hf hfv γ).frag.car k =
                  some (.own 1, Iris.toAgree ⟨bs⟩) := by
                simp [groundNatMapView, hff]
              rw [hvf, hv2f] at hv_frag
              exact False.elim (dfrac_not_validN_op_own_one dqf1 hv_frag.1)
          have hfk_comb : (v1.frag • (groundNatMapView hf hfv γ).frag).car k =
              some (.own 1, Iris.toAgree ⟨bs⟩) := by
            change v1.frag.car k • (groundNatMapView hf hfv γ).frag.car k = _
            rw [hv1f_none, opt_none_op_id]; simp [groundNatMapView, hff]
          obtain ⟨_, bs', hag', hmk⟩ := hrelv k _ hfk_comb
          have hbs_eq : bs' = bs :=
            congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag'.symm)
          subst hbs_eq
          exact hmk
    · dsimp only [extractGroundHeapCore, fragOfGhost] at hfg
      cases hgγ : (g .authNatMap).car γ with
      | none => rw [hgγ] at hfg; nomatch hfg
      | some v1 =>
        rw [hgγ] at hfg; dsimp only at hfg
        cases hv1f : v1.frag.car k with
        | none => rw [hv1f] at hfg; nomatch hfg
        | some pf1 =>
          rcases pf1 with ⟨dqf1, agf1⟩
          rw [hv1f] at hfg; dsimp only at hfg
          have hagf1 : agf1 = Iris.toAgree ⟨bs⟩ := agreeValOpt_eq_some_iff.mp hfg
          have hne : ¬ (hf.auth γ = none ∧ ∀ k, hf.frag γ k = none) := fun h => by
            rw [haf] at h; nomatch h.1
          have hvalid := hg .authNatMap γ
          rw [ghostUR_op_car, hgγ, groundGhostUR_authNatMap_car_some hne] at hvalid
          change ✓{0} (v1 • groundNatMapView hf hfv γ) at hvalid
          dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op] at hvalid
          have hv2a : (groundNatMapView hf hfv γ).auth = some (.own 1, Iris.toAgree ⟨mp⟩) := by
            simp [groundNatMapView, haf]
          have hv1a_none : v1.auth = none := by
            cases hva : v1.auth with
            | none => rfl
            | some pa1 =>
              rcases pa1 with ⟨dq1, ag1⟩
              rw [hva, hv2a] at hvalid
              exact False.elim (dfrac_not_validN_op_own_one dq1 hvalid.1)
          rw [hv1a_none, hv2a] at hvalid
          dsimp only [Iris.optionOp] at hvalid
          obtain ⟨_, ⟨mp'⟩, hdist, hrelv⟩ := hvalid
          have hmp_eq : mp' = mp :=
            congrArg DiscreteVal.val (Iris.toAgree.inj hdist.symm)
          subst hmp_eq
          have hff_none : hf.frag γ k = none := by
            cases hff : hf.frag γ k with
            | none => rfl
            | some bs2 =>
              have hv_frag := (Iris.IsViewRel.rel_validN 0 (⟨mp'⟩ : NatMapAuthCarrier) _ hrelv) k
              change ✓{0} (v1.frag.car k • (groundNatMapView hf hfv γ).frag.car k) at hv_frag
              have hv2f : (groundNatMapView hf hfv γ).frag.car k =
                  some (.own 1, Iris.toAgree ⟨bs2⟩) := by
                simp [groundNatMapView, hff]
              rw [hv1f, hv2f] at hv_frag
              exact False.elim (dfrac_not_validN_op_own_one dqf1 hv_frag.1)
          have hfk_comb : (v1.frag • (groundNatMapView hf hfv γ).frag).car k =
              some (dqf1, agf1) := by
            change v1.frag.car k • (groundNatMapView hf hfv γ).frag.car k = _
            have hv2f : (groundNatMapView hf hfv γ).frag.car k = none := by
              simp [groundNatMapView, hff_none]
            rw [hv1f, hv2f, opt_op_none_id]
          obtain ⟨_, bs', hag', hmk⟩ := hrelv k _ hfk_comb
          have hbs_eq : bs' = bs :=
            congrArg DiscreteVal.val (Iris.Agree.toAgree_inj (hag'.symm.trans hagf1))
          subst hbs_eq
          exact hmk

theorem extractGroundHeapCore_sub_op_groundWorld {State Regs : Type}
    (V : LinuxCpuView State Regs) {s : State} {f : MachineFragCore Regs LinuxUR} {g : GhostUR}
    {h1 : GroundHeap} {hv1 : h1.GhostValid}
    (hrel : MachineRelPropCore V s (groundPhysFragCore h1.phys • f))
    (hg : ✓{0} (groundGhostUR h1 hv1 • g)) :
    (h1.union (extractGroundHeapCore (V.stateMem s) f g)).Sub
      (extractGroundHeapCore (V.stateMem s) (groundPhysFragCore h1.phys • f)
        (groundGhostUR h1 hv1 • g)) := by
  refine ⟨fun a c hc => ?_, fun γ mp ha => ?_, fun γ k bs hf => ?_⟩
  · dsimp only [GroundHeap.union] at hc
    dsimp only [extractGroundHeapCore, physOfDataMem]
    have hdm : (groundPhysFragCore (Regs := Regs) h1.phys • f).dataMem a =
        (h1.phys a).map groundCellToDataCell • f.dataMem a := rfl
    rw [hdm]
    cases h1a : h1.phys a with
    | none =>
      rw [h1a] at hc; dsimp only at hc
      rw [Option.map_none, opt_none_op_id]
      exact .inl hc
    | some gc =>
      rw [h1a] at hc; dsimp only at hc; injection hc with heq; subst heq
      cases hfa : f.dataMem a with
      | none =>
        rw [Option.map_some, opt_op_none_id]
        have hcell := hrel.2.2.1 a (groundCellToDataCell gc) (by
          rw [hdm, h1a, hfa]; rfl)
        cases gc with
        | rw b =>
          obtain ⟨_, b', hag, _, hr8, _⟩ := hcell
          have : b' = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
          subst this
          exact .inl (by
            change (if (1 : Rat) = 1 then some (GroundCell.rw ((V.stateMem s).read8 a)) else _) = _
            simp [hr8])
        | ro b =>
          obtain ⟨_, b', hag, _, hr8, _⟩ := hcell
          have : b' = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
          subst this; exact .inl (by dsimp only [groundCellToDataCell]; rw [hr8])
        | protNone => exact .inl rfl
        | lazy => exact .inl rfl
      | some c2 =>
        have hcomb : (groundPhysFragCore (Regs := Regs) h1.phys • f).dataMem a =
            some (groundCellToDataCell gc • c2) := by
          rw [hdm, h1a, hfa]; rfl
        have hcell := hrel.2.2.1 a _ hcomb
        cases gc with
        | rw b =>
          rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, ag2⟩ | _
          · exact False.elim hcell
          · exact False.elim hcell
          · exact False.elim (dfrac_not_valid_op_own_one dq2 (Iris.ORA.comm (x := Iris.DFrac.own 1) (y := dq2) ▸ hcell.1))
          · exact False.elim hcell
        | protNone | lazy =>
          rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨_, _⟩ | _ <;> exact False.elim hcell
        | ro b =>
          rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, ag2⟩ | _
          · exact False.elim hcell
          · exact False.elim hcell
          · obtain ⟨_, b', hag, _, hr8, _⟩ := hcell
            have hb : b' = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj
              (agree_eq_of_op_eq_toAgree hag).symm)
            subst hb
            cases dq2 with
            | own _ => exact .inl (by change some (GroundCell.ro ((V.stateMem s).read8 a)) = some (GroundCell.ro b'); rw [hr8])
            | discard => exact .inl (by change some (GroundCell.ro ((V.stateMem s).read8 a)) = some (GroundCell.ro b'); rw [hr8])
            | ownDiscard _ => exact .inl (by change some (GroundCell.ro ((V.stateMem s).read8 a)) = some (GroundCell.ro b'); rw [hr8])
          · exact False.elim hcell
  · dsimp only [GroundHeap.union] at ha
    dsimp only [extractGroundHeapCore, authOfGhost]
    rw [ghostUR_op_car]
    cases h1a : h1.auth γ with
    | some mp1 =>
      rw [h1a] at ha; dsimp only at ha; injection ha with heq; subst heq
      have hne : ¬ (h1.auth γ = none ∧ ∀ k, h1.frag γ k = none) := fun h => by
        rw [h1a] at h; nomatch h.1
      have h1g := groundGhostUR_authNatMap_car_some (hv := hv1) hne
      rw [h1g]
      cases hgγ : (g .authNatMap).car γ with
      | none =>
        rw [opt_op_none_id]; dsimp only
        simp [groundNatMapView, h1a, agreeValOpt_toAgree]
      | some v2 =>
        have hv2a_none : v2.auth = none := by
          cases hva : v2.auth with
          | none => rfl
          | some pa2 =>
            rcases pa2 with ⟨dq2, ag2⟩
            have hvalid := hg .authNatMap γ
            rw [ghostUR_op_car, h1g, hgγ] at hvalid
            change ✓{0} (groundNatMapView h1 hv1 γ • v2) at hvalid
            dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op] at hvalid
            have hv1a : (groundNatMapView h1 hv1 γ).auth = some (.own 1, Iris.toAgree ⟨mp1⟩) := by
              simp [groundNatMapView, h1a]
            rw [hv1a, hva] at hvalid
            exact False.elim (dfrac_not_validN_own_one_op dq2 hvalid.1)
        change (match (groundNatMapView h1 hv1 γ • v2).auth with
          | some (_, ag) => agreeValOpt ag | none => none) = _
        have hop_a : (groundNatMapView h1 hv1 γ • v2).auth = (groundNatMapView h1 hv1 γ).auth • v2.auth := rfl
        rw [hop_a, hv2a_none, opt_op_none_id]
        simp [groundNatMapView, h1a, agreeValOpt_toAgree]
    | none =>
      rw [h1a] at ha; dsimp only [extractGroundHeapCore, authOfGhost] at ha
      cases hgγ : (g .authNatMap).car γ with
      | none => rw [hgγ] at ha; nomatch ha
      | some v2 =>
        rw [hgγ] at ha; dsimp only at ha
        by_cases he : h1.auth γ = none ∧ ∀ k, h1.frag γ k = none
        · rw [groundGhostUR_authNatMap_car_none he, opt_none_op_id]; exact ha
        · rw [groundGhostUR_authNatMap_car_some he]
          change (match (groundNatMapView h1 hv1 γ • v2).auth with
            | some (_, ag) => agreeValOpt ag | none => none) = _
          have hop_a : (groundNatMapView h1 hv1 γ • v2).auth = (groundNatMapView h1 hv1 γ).auth • v2.auth := rfl
          have hv1a : (groundNatMapView h1 hv1 γ).auth = none := by simp [groundNatMapView, h1a]
          rw [hop_a, hv1a, opt_none_op_id]; exact ha
  · dsimp only [GroundHeap.union] at hf
    dsimp only [extractGroundHeapCore, fragOfGhost]
    rw [ghostUR_op_car]
    cases h1f : h1.frag γ k with
    | some bs1 =>
      rw [h1f] at hf; dsimp only at hf; injection hf with heq; subst heq
      have hne : ¬ (h1.auth γ = none ∧ ∀ k, h1.frag γ k = none) := fun h => by
        have := h.2 k; rw [h1f] at this; nomatch this
      have h1g := groundGhostUR_authNatMap_car_some (hv := hv1) hne
      rw [h1g]
      cases hgγ : (g .authNatMap).car γ with
      | none =>
        rw [opt_op_none_id]; dsimp only
        simp [groundNatMapView, h1f, agreeValOpt_toAgree]
      | some v2 =>
        have hv2f_none : v2.frag.car k = none := by
          cases hvf : v2.frag.car k with
          | none => rfl
          | some pf2 =>
            rcases pf2 with ⟨dq2, ag2⟩
            have hvalid := hg .authNatMap γ
            rw [ghostUR_op_car, h1g, hgγ] at hvalid
            change ✓{0} (groundNatMapView h1 hv1 γ • v2) at hvalid
            have hv_frag : ✓{0} ((groundNatMapView h1 hv1 γ • v2).frag) := by
              dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hvalid
              cases hva : (groundNatMapView h1 hv1 γ • v2).auth with
              | none =>
                rw [hva] at hvalid; obtain ⟨a, hrelv⟩ := hvalid
                exact Iris.IsViewRel.rel_validN 0 a _ hrelv
              | some _ =>
                rw [hva] at hvalid; obtain ⟨_, a, _, hrelv⟩ := hvalid
                exact Iris.IsViewRel.rel_validN 0 a _ hrelv
            have hvk := hv_frag k
            change ✓{0} ((groundNatMapView h1 hv1 γ).frag.car k • v2.frag.car k) at hvk
            have hv1f : (groundNatMapView h1 hv1 γ).frag.car k =
                some (.own 1, Iris.toAgree ⟨bs1⟩) := by
              simp [groundNatMapView, h1f]
            rw [hv1f, hvf] at hvk
            exact False.elim (dfrac_not_validN_own_one_op dq2 hvk.1)
        change (match (groundNatMapView h1 hv1 γ).frag.car k • v2.frag.car k with
          | some (_, ag) => agreeValOpt ag | none => none) = _
        rw [hv2f_none, opt_op_none_id]
        simp [groundNatMapView, h1f, agreeValOpt_toAgree]
    | none =>
      rw [h1f] at hf; dsimp only [extractGroundHeapCore, fragOfGhost] at hf
      cases hgγ : (g .authNatMap).car γ with
      | none => rw [hgγ] at hf; nomatch hf
      | some v2 =>
        rw [hgγ] at hf; dsimp only at hf
        by_cases he : h1.auth γ = none ∧ ∀ k, h1.frag γ k = none
        · rw [groundGhostUR_authNatMap_car_none he, opt_none_op_id]; exact hf
        · rw [groundGhostUR_authNatMap_car_some he]
          change (match (groundNatMapView h1 hv1 γ).frag.car k • v2.frag.car k with
            | some (_, ag) => agreeValOpt ag | none => none) = _
          have hv1f : (groundNatMapView h1 hv1 γ).frag.car k = none := by
            simp [groundNatMapView, h1f]
          rw [hv1f, opt_none_op_id]; exact hf

/-! ## Exact & State-Indexed Holding Predicates (`GroundHoldsExactCore`, `GroundHoldsAtRawCore`) -/

/-- State-independent exact holding predicate: `P` holds directly at `groundWorldCore V DivW h hv`. -/
@[expose] def GroundHoldsExactCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    (h : GroundHeap) (P : Iris.UPred (WorldURCore V DivW)) : Prop :=
  ∃ (hv : h.GhostValid),
    ∀ (hw : ✓{0} (groundWorldCore V DivW h hv)), P 0 ⟨groundWorldCore V DivW h hv, hw⟩

/-- State-indexed holding predicate: `P` holds at some valid `(◯V f, ε, g)` matching `s` and
    projecting to `h` with `f.regs = none`. -/
@[expose] def GroundHoldsAtRawCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type)
    (s : State) (h : GroundHeap) (P : Iris.UPred (WorldURCore V DivW)) : Prop :=
  ∃ (f : MachineFragCore Regs LinuxUR) (g : GhostUR) (hv : ✓{0} g)
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s)) (_hregs : f.regs = none)
    (hrel : MachineRelPropCore V s f),
    h = extractGroundHeapCore (V.stateMem s) f g ∧
    P 0 ⟨(◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)),
      worldURCore_validN_of_rel_ghost V DivW hva hsig hrel hv⟩

namespace GroundHoldsExactCore

theorem ghostValid {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsExactCore V DivW h P) :
    h.GhostValid := hp.1

theorem entails {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {h : GroundHeap} {P Q : Iris.UPred (WorldURCore V DivW)}
    (hent : P ⊢ Q) (hp : GroundHoldsExactCore V DivW h P) :
    GroundHoldsExactCore V DivW h Q :=
  ⟨hp.1, fun hw => hent 0 ⟨groundWorldCore V DivW h hp.1, hw⟩ (hp.2 hw)⟩

theorem emp {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) :
    GroundHoldsExactCore V DivW GroundHeap.empty iprop(emp) :=
  ⟨GroundHeap.empty_ghostValid,
    fun _ => Iris.IncOrd.incN_ordN ⟨_, Iris.OFE.Dist.of_eq Iris.UORA.unit_left_id.symm⟩⟩

theorem pure {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {φ : Prop} (hφ : φ) :
    GroundHoldsExactCore V DivW GroundHeap.empty iprop(⌜φ⌝) :=
  ⟨GroundHeap.empty_ghostValid, fun _ => hφ⟩

theorem ownM {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {h : GroundHeap} (hv : h.GhostValid) :
    GroundHoldsExactCore V DivW h (UPred.ownM (groundWorldCore V DivW h hv)) :=
  ⟨hv, fun _ => Iris.ORA.ordN_refl _⟩

theorem sep {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {h1 h2 : GroundHeap} {P1 P2 : Iris.UPred (WorldURCore V DivW)}
    (hd : h1.Disjoint h2)
    (hp1 : GroundHoldsExactCore V DivW h1 P1) (hp2 : GroundHoldsExactCore V DivW h2 P2) :
    GroundHoldsExactCore V DivW (h1.union h2) iprop(P1 ∗ P2) := by
  obtain ⟨hv1, h1'⟩ := hp1
  obtain ⟨hv2, h2'⟩ := hp2
  refine ⟨GroundHeap.ghostValid_union hd hv1 hv2, fun hw => ?_⟩
  have heq := groundWorldCore_op_of_disjoint V DivW hd hv1 hv2
  have hw_op : ✓{0} (groundWorldCore V DivW h1 hv1 • groundWorldCore V DivW h2 hv2) := heq ▸ hw
  have hw1 : ✓{0} (groundWorldCore V DivW h1 hv1) := Iris.ORA.validN_op_left hw_op
  have hw2 : ✓{0} (groundWorldCore V DivW h2 hv2) := cmra_validN_op_right hw_op
  exact ⟨groundWorldCore V DivW h1 hv1, groundWorldCore V DivW h2 hv2,
    Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq heq.symm), h1' hw1, h2' hw2⟩

theorem exists_intro {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {α : Sort _} {h : GroundHeap} {Φ : α → Iris.UPred (WorldURCore V DivW)}
    (x : α) (hp : GroundHoldsExactCore V DivW h (Φ x)) :
    GroundHoldsExactCore V DivW h iprop(∃ y, Φ y) :=
  ⟨hp.1, fun hw => ⟨Φ x, ⟨x, rfl⟩, hp.2 hw⟩⟩

theorem to_holdsAt {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s))
    (hm : h.Matches (V.stateMem s))
    (hp : GroundHoldsExactCore V DivW h P) :
    GroundHoldsAtRawCore V DivW s h P := by
  obtain ⟨hv, hp'⟩ := hp
  refine ⟨groundPhysFragCore h.phys, groundGhostUR h hv, groundGhostUR_validN h hv,
    hva, hsig, rfl, machineRelPropCore_groundPhysFragCore V hm.1,
    (extractGroundHeapCore_groundWorld hm).symm,
    hp' (groundWorldCore_validN_of_matches V DivW hva hsig hm)⟩

theorem sep_holdsAt {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h1 h2 : GroundHeap} {P1 P2 : Iris.UPred (WorldURCore V DivW)}
    (hd : h1.Disjoint h2) (hm1 : h1.Matches (V.stateMem s))
    (hp1 : GroundHoldsExactCore V DivW h1 P1) (hp2 : GroundHoldsAtRawCore V DivW s h2 P2) :
    GroundHoldsAtRawCore V DivW s (h1.union h2) iprop(P1 ∗ P2) := by
  obtain ⟨hv1, hp1'⟩ := hp1
  obtain ⟨f2, g2, hvg2, hva, hsig, hregs2, hrel2, hh2, hp2'⟩ := hp2
  have hd_sym : h2.Disjoint h1 := GroundHeap.disjoint_symm hd
  have hrel_comb : MachineRelPropCore V s (groundPhysFragCore h1.phys • f2) := by
    rw [Iris.ORA.comm]
    refine machineRelPropCore_op_groundPhys V hrel2 hm1.1 (fun a => ?_)
    simpa [hh2, extractGroundHeapCore] using hd_sym.1 a
  have hg_comb : ✓{0} (groundGhostUR h1 hv1 • g2) := by
    rw [Iris.ORA.comm]
    refine ghostUR_validN_op_groundGhost hvg2 hv1
      (fun γ => by simpa [hh2, extractGroundHeapCore] using hd_sym.2.1 γ)
      (fun γ k => by simpa [hh2, extractGroundHeapCore] using hd_sym.2.2.1 γ k)
      (fun γ mp k bs h => hd_sym.2.2.2 γ mp k bs (by simpa [hh2, extractGroundHeapCore] using h))
  have hregs_comb : (groundPhysFragCore (Regs := Regs) h1.phys • f2).regs = none := by
    change Iris.ORA.op (none : Option (Iris.Excl (DiscreteVal Regs))) f2.regs = none
    rw [hregs2]; rfl
  have hextract_eq :
      extractGroundHeapCore (V.stateMem s) (groundPhysFragCore h1.phys • f2)
        (groundGhostUR h1 hv1 • g2) =
        h1.union h2 := by
    rw [hh2]
    apply GroundHeap.ext
    · funext a
      dsimp only [GroundHeap.union, extractGroundHeapCore, physOfDataMem]
      have hdm : (groundPhysFragCore (Regs := Regs) h1.phys • f2).dataMem a =
          (h1.phys a).map groundCellToDataCell • f2.dataMem a := rfl
      rw [hdm]
      cases h1a : h1.phys a with
      | none =>
        rw [Option.map_none, opt_none_op_id]
      | some gc =>
        cases hfa : f2.dataMem a with
        | none =>
          rw [Option.map_some, opt_op_none_id]
          have hg := hm1.1 a gc h1a
          cases gc with
          | rw b =>
            change (if (1 : Rat) = 1 then some (GroundCell.rw ((V.stateMem s).read8 a)) else _) =
              some (GroundCell.rw b)
            simp [hg.1]
          | ro b =>
            change some (GroundCell.ro ((V.stateMem s).read8 a)) = some (GroundCell.ro b)
            rw [hg.1]
          | protNone => rfl
          | lazy => rfl
        | some c2 =>
          have hcomb := hrel_comb.2.2.1 a (groundCellToDataCell gc • c2) (by
            rw [hdm, h1a, hfa]; rfl)
          cases gc with
          | rw b =>
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, _⟩ | _
            · exact False.elim hcomb
            · exact False.elim hcomb
            · exact False.elim (dfrac_not_valid_op_own_one dq2
                (Iris.ORA.comm (x := Iris.DFrac.own 1) (y := dq2) ▸ hcomb.1))
            · exact False.elim hcomb
          | protNone | lazy =>
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨_, _⟩ | _ <;> exact False.elim hcomb
          | ro b =>
            have hg := hm1.1 a (.ro b) h1a
            rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨dq2, _⟩ | _
            · exact False.elim hcomb
            · exact False.elim hcomb
            · cases dq2 <;> exact congrArg (Option.some ∘ GroundCell.ro) hg.1
            · exact False.elim hcomb
    · funext γ
      dsimp only [GroundHeap.union, extractGroundHeapCore, authOfGhost]
      rw [ghostUR_op_car]
      cases h1a : h1.auth γ with
      | some mp1 =>
        have hne : ¬ (h1.auth γ = none ∧ ∀ k, h1.frag γ k = none) := fun h => by rw [h1a] at h; nomatch h.1
        have h1g := groundGhostUR_authNatMap_car_some (hv := hv1) hne
        rw [h1g]
        cases hgγ : (g2 .authNatMap).car γ with
        | none => rw [opt_op_none_id]; dsimp only; simp [groundNatMapView, h1a, agreeValOpt_toAgree]
        | some v2 =>
          have hv2a_none : v2.auth = none := by
            cases hva : v2.auth with
            | none => rfl
            | some pa2 =>
              rcases pa2 with ⟨dq2, _⟩
              have hv := hg_comb .authNatMap γ
              rw [ghostUR_op_car, h1g, hgγ] at hv
              change ✓{0} (groundNatMapView h1 hv1 γ • v2) at hv
              dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op] at hv
              have hv1a : (groundNatMapView h1 hv1 γ).auth = some (.own 1, Iris.toAgree ⟨mp1⟩) := by
                simp [groundNatMapView, h1a]
              rw [hv1a, hva] at hv
              exact False.elim (dfrac_not_validN_own_one_op dq2 hv.1)
          change (match (groundNatMapView h1 hv1 γ • v2).auth with
            | some (_, ag) => agreeValOpt ag | none => none) = _
          have hop_a : (groundNatMapView h1 hv1 γ • v2).auth =
              (groundNatMapView h1 hv1 γ).auth • v2.auth := rfl
          rw [hop_a, hv2a_none, opt_op_none_id]
          simp [groundNatMapView, h1a, agreeValOpt_toAgree]
      | none =>
        by_cases he : h1.auth γ = none ∧ ∀ k, h1.frag γ k = none
        · rw [groundGhostUR_authNatMap_car_none he, opt_none_op_id]
        · rw [groundGhostUR_authNatMap_car_some he]
          cases hgγ : (g2 .authNatMap).car γ with
          | none => rw [opt_op_none_id]; dsimp only; simp [groundNatMapView, h1a]
          | some v2 =>
            change (match (groundNatMapView h1 hv1 γ • v2).auth with
              | some (_, ag) => agreeValOpt ag | none => none) = _
            have hop_a : (groundNatMapView h1 hv1 γ • v2).auth =
                (groundNatMapView h1 hv1 γ).auth • v2.auth := rfl
            have hv1a : (groundNatMapView h1 hv1 γ).auth = none := by simp [groundNatMapView, h1a]
            rw [hop_a, hv1a, opt_none_op_id]
    · funext γ k
      dsimp only [GroundHeap.union, extractGroundHeapCore, fragOfGhost]
      rw [ghostUR_op_car]
      cases h1f : h1.frag γ k with
      | some bs1 =>
        have hne : ¬ (h1.auth γ = none ∧ ∀ k, h1.frag γ k = none) := fun h => by
          have := h.2 k; rw [h1f] at this; nomatch this
        have h1g := groundGhostUR_authNatMap_car_some (hv := hv1) hne
        rw [h1g]
        cases hgγ : (g2 .authNatMap).car γ with
        | none => rw [opt_op_none_id]; dsimp only; simp [groundNatMapView, h1f, agreeValOpt_toAgree]
        | some v2 =>
          have hv2f_none : v2.frag.car k = none := by
            cases hvf : v2.frag.car k with
            | none => rfl
            | some pf2 =>
              rcases pf2 with ⟨dq2, _⟩
              have hv := hg_comb .authNatMap γ
              rw [ghostUR_op_car, h1g, hgγ] at hv
              change ✓{0} (groundNatMapView h1 hv1 γ • v2) at hv
              have hv_frag : ✓{0} ((groundNatMapView h1 hv1 γ • v2).frag) := by
                dsimp only [Iris.ORA.ValidN, Iris.View.ValidN] at hv
                cases hva : (groundNatMapView h1 hv1 γ • v2).auth with
                | none => rw [hva] at hv; obtain ⟨a, hr⟩ := hv; exact Iris.IsViewRel.rel_validN 0 a _ hr
                | some _ => rw [hva] at hv; obtain ⟨_, a, _, hr⟩ := hv; exact Iris.IsViewRel.rel_validN 0 a _ hr
              have hvk := hv_frag k
              change ✓{0} ((groundNatMapView h1 hv1 γ).frag.car k • v2.frag.car k) at hvk
              have hv1f : (groundNatMapView h1 hv1 γ).frag.car k =
                  some (.own 1, Iris.toAgree ⟨bs1⟩) := by simp [groundNatMapView, h1f]
              rw [hv1f, hvf] at hvk
              exact False.elim (dfrac_not_validN_own_one_op dq2 hvk.1)
          change (match (groundNatMapView h1 hv1 γ).frag.car k • v2.frag.car k with
            | some (_, ag) => agreeValOpt ag | none => none) = _
          rw [hv2f_none, opt_op_none_id]; simp [groundNatMapView, h1f, agreeValOpt_toAgree]
      | none =>
        by_cases he : h1.auth γ = none ∧ ∀ k, h1.frag γ k = none
        · rw [groundGhostUR_authNatMap_car_none he, opt_none_op_id]
        · rw [groundGhostUR_authNatMap_car_some he]
          cases hgγ : (g2 .authNatMap).car γ with
          | none => rw [opt_op_none_id]; dsimp only; simp [groundNatMapView, h1f]
          | some v2 =>
            change (match (groundNatMapView h1 hv1 γ).frag.car k • v2.frag.car k with
              | some (_, ag) => agreeValOpt ag | none => none) = _
            have hv1f : (groundNatMapView h1 hv1 γ).frag.car k = none := by simp [groundNatMapView, h1f]
            rw [hv1f, opt_none_op_id]
  refine ⟨groundPhysFragCore h1.phys • f2, groundGhostUR h1 hv1 • g2, hg_comb,
    hva, hsig, hregs_comb, hrel_comb, hextract_eq.symm, ?_⟩
  refine ⟨groundWorldCore V DivW h1 hv1, (◯V f2, ((Iris.UORA.unit : StopTraceURCore State DivW), g2)), ?_,
    hp1' (groundWorldCore_validN_of_matches V DivW hva hsig hm1), hp2'⟩
  exact Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq (Prod.ext rfl (Prod.ext Iris.UORA.unit_left_id rfl)))

theorem or_intro_left {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {h : GroundHeap} {P Q : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsExactCore V DivW h P) :
    GroundHoldsExactCore V DivW h iprop(P ∨ Q) :=
  ⟨hp.1, fun hw => Or.inl (hp.2 hw)⟩

theorem or_intro_right {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {h : GroundHeap} {P Q : Iris.UPred (WorldURCore V DivW)}
    (hq : GroundHoldsExactCore V DivW h Q) :
    GroundHoldsExactCore V DivW h iprop(P ∨ Q) :=
  ⟨hq.1, fun hw => Or.inr (hq.2 hw)⟩

end GroundHoldsExactCore

namespace GroundHoldsAtRawCore

theorem or_elim {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P Q : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h iprop(P ∨ Q)) :
    GroundHoldsAtRawCore V DivW s h P ∨ GroundHoldsAtRawCore V DivW s h Q := by
  obtain ⟨f, g, hvg, hva, hsig, hregs, hrel, hh, hPQ⟩ := hp
  rcases hPQ with hP | hQ
  · exact Or.inl ⟨f, g, hvg, hva, hsig, hregs, hrel, hh, hP⟩
  · exact Or.inr ⟨f, g, hvg, hva, hsig, hregs, hrel, hh, hQ⟩

theorem matches_mem {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h P) : h.Matches (V.stateMem s) := by
  obtain ⟨f, g, hvg, _, _, _, hrel, rfl, _⟩ := hp
  exact extractGroundHeapCore_matches V hrel hvg

theorem entails {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {P Q : Iris.UPred (WorldURCore V DivW)}
    (hent : P ⊢ Q) (hp : GroundHoldsAtRawCore V DivW s h P) :
    GroundHoldsAtRawCore V DivW s h Q := by
  obtain ⟨f, g, hvg, hva, hsig, hregs, hrel, hh, hP⟩ := hp
  exact ⟨f, g, hvg, hva, hsig, hregs, hrel, hh, hent 0 _ hP⟩

theorem exists_elim {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {α : Sort _} {s : State} {h : GroundHeap} {Φ : α → Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h iprop(∃ x, Φ x)) :
    ∃ x : α, GroundHoldsAtRawCore V DivW s h (Φ x) := by
  obtain ⟨f, g, hvg, hva, hsig, hregs, hrel, hh, Q, ⟨x, hQ⟩, hPx⟩ := hp
  subst hQ
  exact ⟨x, f, g, hvg, hva, hsig, hregs, hrel, hh, hPx⟩

theorem pure_elim {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {φ : Prop}
    (hp : GroundHoldsAtRawCore V DivW s h iprop(⌜φ⌝)) : φ := by
  obtain ⟨_, _, _, _, _, _, _, _, hφ⟩ := hp
  exact hφ

theorem pure_sep_elim {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {φ : Prop} {P : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h iprop(⌜φ⌝ ∗ P)) :
    φ ∧ GroundHoldsAtRawCore V DivW s h P := by
  obtain ⟨f, g, hvg, hva, hsig, hregs, hrel, hh, w1, w2, hdist, hφ, hP⟩ := hp
  have hle : w2 ≼ₒ{0} (◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)) :=
    (Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_right 0 w1 w2)).trans hdist
  exact ⟨hφ, f, g, hvg, hva, hsig, hregs, hrel, hh, Iris.UPred.mono P hP hle (Nat.le_refl 0)⟩

/-- Exact peeling of an `ownM (groundWorldCore V DivW h1 hv1)` left conjunct with zero excess junk. -/
theorem peel_ownM {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h h1 : GroundHeap} {hv1 : h1.GhostValid}
    {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h iprop(UPred.ownM (groundWorldCore V DivW h1 hv1) ∗ P2)) :
    ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAtRawCore V DivW s h2 P2 := by
  obtain ⟨f, g, hvg, hva, hsig, hregs, hrel, hh, w1, w2, hord, hinc_ord, hP2⟩ := hp
  obtain ⟨r0, hdist⟩ := Iris.OrdIncN.ordN_incN hord
  obtain ⟨r1, hinc⟩ := Iris.OrdIncN.ordN_incN hinc_ord
  let r := r1 • r0
  have heq : (◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)) =
      groundWorldCore V DivW h1 hv1 • (r • w2) := by
    have h1eq := Iris.OFE.Discrete.discrete_0 hdist
    have h2eq := Iris.OFE.Discrete.discrete_0 hinc
    dsimp only [r] at h1eq h2eq ⊢
    rw [h1eq, h2eq]
    ac_rfl
  rcases h_rw2 : r • w2 with ⟨mr, str, gr⟩
  rw [h_rw2] at heq
  have hmr_eq : (◯V f : MachineURCore V) = (◯V (groundPhysFragCore h1.phys) : MachineURCore V) • mr :=
    congrArg Prod.fst heq
  have hstr_eq : (Iris.UORA.unit : StopTraceURCore State DivW) = Iris.ORA.op Iris.UORA.unit str :=
    congrArg (fun p => p.2.1) heq
  have hgr_eq : g = groundGhostUR h1 hv1 • gr := congrArg (fun p => p.2.2) heq
  have hstr_unit : str = Iris.UORA.unit := by
    rw [Iris.UORA.unit_left_id] at hstr_eq; exact hstr_eq.symm
  subst hstr_unit
  rcases mr with ⟨ma, f2⟩
  have hma_none : ma = none := by
    have ha := congrArg Iris.View.auth hmr_eq
    change none = Iris.ORA.op none ma at ha
    rw [opt_none_op_id] at ha; exact ha.symm
  subst hma_none
  have hf_eq : f = groundPhysFragCore h1.phys • f2 := congrArg Iris.View.frag hmr_eq
  have hrel_op : MachineRelPropCore V s (groundPhysFragCore h1.phys • f2) := hf_eq ▸ hrel
  have hrel2 : MachineRelPropCore V s f2 :=
    machineRelPropCore_mono V hrel_op ⟨groundPhysFragCore h1.phys, Iris.ORA.comm⟩
  have hregs2 : f2.regs = none := by
    have hr := congrArg MachineFragCore.regs hf_eq
    rw [hregs] at hr
    change none = Iris.ORA.op none f2.regs at hr
    rw [opt_none_op_id] at hr; exact hr.symm
  have hg_op : ✓{0} (groundGhostUR h1 hv1 • gr) := hgr_eq ▸ hvg
  have hgr_v : ✓{0} gr := cmra_validN_op_right hg_op
  have hP2' : P2 0 ⟨(◯V f2, ((Iris.UORA.unit : StopTraceURCore State DivW), gr)),
      worldURCore_validN_of_rel_ghost V DivW hva hsig hrel2 hgr_v⟩ :=
    Iris.UPred.mono P2 hP2 (Iris.IncOrd.incN_ordN ⟨r, Iris.OFE.Dist.of_eq (h_rw2.symm.trans Iris.ORA.comm)⟩) (Nat.le_refl 0)
  have hd : h1.Disjoint (extractGroundHeapCore (V.stateMem s) f2 gr) :=
    GroundHeap.disjoint_symm
      (extractGroundHeapCore_disjoint_groundWorld V
        (Iris.ORA.comm (x := groundPhysFragCore h1.phys) (y := f2) ▸ hrel_op)
        (Iris.ORA.comm (x := groundGhostUR h1 hv1) (y := gr) ▸ hg_op))
  have hsub : (h1.union (extractGroundHeapCore (V.stateMem s) f2 gr)).Sub h := by
    rw [hh, hf_eq, hgr_eq]
    exact extractGroundHeapCore_sub_op_groundWorld V hrel_op hg_op
  exact ⟨extractGroundHeapCore (V.stateMem s) f2 gr, hd, hsub,
    f2, gr, hgr_v, hva, hsig, hregs2, hrel2, rfl, hP2'⟩

/-- Peel a `ptsToUninit` / `fragPtsToUninitCore` left conjunct cleanly with zero excess junk. -/
theorem peel_fragPtsToUninit {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : Iris.UPred (WorldURCore V DivW)} (hlen : len ≤ 2 ^ 64)
    (hp : GroundHoldsAtRawCore V DivW s h
      iprop(ownFragCore V DivW (fragPtsToUninitCore addr len) ∗ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if (a - addr).toNat < len then some (.rw ((V.stateMem s).read8 a)) else none }
    ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAtRawCore V DivW s h2 P2 := by
  intro h1
  obtain ⟨f, g, hvg, hva, hsig, hregs, hrel, hh, w1, w2, hord, hinc_ord, hP2⟩ := hp
  obtain ⟨r0, hdist⟩ := Iris.OrdIncN.ordN_incN hord
  obtain ⟨r1, hinc⟩ := Iris.OrdIncN.ordN_incN hinc_ord
  let r := r1 • r0
  have heq : (◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)) =
      machineFragWorldCore V DivW (fragPtsToUninitCore addr len) • (r • w2) := by
    have h1eq := Iris.OFE.Discrete.discrete_0 hdist
    have h2eq := Iris.OFE.Discrete.discrete_0 hinc
    dsimp only [r] at h1eq h2eq ⊢
    rw [h1eq, h2eq]
    ac_rfl
  rcases h_rw2 : r • w2 with ⟨mr, str, gr⟩
  rw [h_rw2] at heq
  have hmr_eq : (◯V f : MachineURCore V) =
      (◯V (fragPtsToUninitCore addr len) : MachineURCore V) • mr :=
    congrArg Prod.fst heq
  have hstr_eq : (Iris.UORA.unit : StopTraceURCore State DivW) = Iris.ORA.op Iris.UORA.unit str :=
    congrArg (fun p => p.2.1) heq
  have hgr_eq : g = Iris.ORA.op Iris.UORA.unit gr := congrArg (fun p => p.2.2) heq
  have hstr_unit : str = Iris.UORA.unit := by
    rw [Iris.UORA.unit_left_id] at hstr_eq; exact hstr_eq.symm
  subst hstr_unit
  rw [Iris.UORA.unit_left_id] at hgr_eq; subst hgr_eq
  rcases mr with ⟨ma, f2⟩
  have hma_none : ma = none := by
    have ha := congrArg Iris.View.auth hmr_eq
    change none = Iris.ORA.op none ma at ha; rw [opt_none_op_id] at ha; exact ha.symm
  subst hma_none
  have hf_eq : f = fragPtsToUninitCore addr len • f2 := congrArg Iris.View.frag hmr_eq
  have hrel_op : MachineRelPropCore V s (fragPtsToUninitCore addr len • f2) := hf_eq ▸ hrel
  have hrel2 : MachineRelPropCore V s f2 :=
    machineRelPropCore_mono V hrel_op ⟨fragPtsToUninitCore addr len, Iris.ORA.comm⟩
  have hregs2 : f2.regs = none := by
    have hr := congrArg MachineFragCore.regs hf_eq
    rw [hregs] at hr; change none = Iris.ORA.op none f2.regs at hr
    rw [opt_none_op_id] at hr; exact hr.symm
  have hf2_disj : ∀ a, (a - addr).toNat < len → f2.dataMem a = none := by
    intro a ha
    cases hfa : f2.dataMem a with
    | none => rfl
    | some c2 =>
      have hcomb : (fragPtsToUninitCore (Regs := Regs) addr len • f2).dataMem a =
          some (Iris.ORA.op (Iris.Csum.inl (Iris.Excl.excl ⟨DataExclTag.uninit⟩)) c2) := by
        change (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a • f2.dataMem a = _
        simp only [fragPtsToUninitCore, hlen, ↓reduceIte, ha, hfa]; rfl
      have hcell := hrel_op.2.2.1 a _ hcomb
      rcases c2 with (⟨⟨_⟩⟩ | _) | ⟨_, _⟩ | _ <;> exact False.elim hcell
  have hP2' : P2 0 ⟨(◯V f2, ((Iris.UORA.unit : StopTraceURCore State DivW), g)),
      worldURCore_validN_of_rel_ghost V DivW hva hsig hrel2 hvg⟩ :=
    Iris.UPred.mono P2 hP2 (Iris.IncOrd.incN_ordN ⟨r, Iris.OFE.Dist.of_eq (h_rw2.symm.trans Iris.ORA.comm)⟩) (Nat.le_refl 0)
  have hd : h1.Disjoint (extractGroundHeapCore (V.stateMem s) f2 g) := by
    refine ⟨fun a => ?_, fun _ => .inl rfl, fun _ _ => .inl rfl, fun _ _ _ _ hp => ?_⟩
    · by_cases ha : (a - addr).toNat < len
      · exact .inr (.inl (by simp [extractGroundHeapCore, physOfDataMem, hf2_disj a ha]))
      · exact .inl (by simp only [h1, ha, ↓reduceIte])
    · rcases hp with ⟨h1a, _⟩ | ⟨_, h1f⟩
      · nomatch h1a
      · nomatch h1f
  have hsub : (h1.union (extractGroundHeapCore (V.stateMem s) f2 g)).Sub h := by
    rw [hh, hf_eq]
    refine ⟨fun a c hc => ?_, fun γ mp ha => ha, fun γ k bs hf => hf⟩
    dsimp only [GroundHeap.union, h1, extractGroundHeapCore, physOfDataMem] at hc ⊢
    by_cases ha : (a - addr).toNat < len
    · simp only [ha, ↓reduceIte] at hc; injection hc with heq; subst heq
      have hcomb : (fragPtsToUninitCore (Regs := Regs) addr len • f2).dataMem a =
          some (.inl (.excl ⟨.uninit⟩)) := by
        change (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a • f2.dataMem a = _
        simp only [fragPtsToUninitCore, hlen, ↓reduceIte, ha, hf2_disj a ha]; rfl
      rw [hcomb]; exact .inl rfl
    · simp only [ha, ↓reduceIte] at hc
      have hcomb : (fragPtsToUninitCore (Regs := Regs) addr len • f2).dataMem a = f2.dataMem a := by
        change (fragPtsToUninitCore (Regs := Regs) addr len).dataMem a • f2.dataMem a = _
        simp only [fragPtsToUninitCore, hlen, ↓reduceIte, ha]; exact opt_none_op_id _
      rw [hcomb]; exact .inl hc
  exact ⟨extractGroundHeapCore (V.stateMem s) f2 g, hd, hsub,
    f2, g, hvg, hva, hsig, hregs2, hrel2, rfl, hP2'⟩

private theorem machineRelPropCore_of_ownFrag_sep {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {f1 : MachineFragCore Regs LinuxUR}
    {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h iprop(ownFragCore V DivW f1 ∗ P2)) :
    MachineRelPropCore V s f1 := by
  obtain ⟨f, g, _, _, _, _, hrel, _, w1, w2, hord, hinc_ord, _⟩ := hp
  obtain ⟨r0, hdist⟩ := Iris.OrdIncN.ordN_incN hord
  obtain ⟨r1, hinc⟩ := Iris.OrdIncN.ordN_incN hinc_ord
  have h1 := Iris.OFE.Discrete.discrete_0 hdist
  have h2 := Iris.OFE.Discrete.discrete_0 hinc
  dsimp only at h1 h2
  have hm : (◯V f : MachineURCore V) = (◯V f1 : MachineURCore V) • ((r1.1 • w2.1) • r0.1) := by
    have hcomb : (◯V f, ((Iris.UORA.unit : StopTraceURCore State DivW), g)) =
        machineFragWorldCore V DivW f1 • ((r1 • w2) • r0) := by
      rw [h1, h2]; ac_rfl
    exact congrArg Prod.fst hcomb
  rcases hrw : (r1.1 • w2.1) • r0.1 with ⟨ma, f2⟩
  rw [hrw] at hm
  have hma : ma = none := by
    have := congrArg Iris.View.auth hm
    cases ma with
    | none => rfl
    | some _ => exact nomatch this
  subst hma
  have hf_eq : f = f1 • f2 := congrArg Iris.View.frag hm
  exact machineRelPropCore_mono V (hf_eq ▸ hrel) ⟨f2, rfl⟩

theorem fragPtsTo_len_le {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {dq : Iris.DFrac}
    {bs : List (BitVec 8)} {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h iprop(ownFragCore V DivW (fragPtsToCore addr dq bs) ∗ P2)) :
    bs.length ≤ 2 ^ 64 := by
  have hrel := machineRelPropCore_of_ownFrag_sep hp
  exact Classical.byContradiction fun hgt => by
    have hcell := hrel.2.2.1 0#64 (.inr (.discard, badAgreeByte)) (by
      dsimp only [fragPtsToCore]; simp [hgt])
    obtain ⟨_, b, hag, _⟩ := hcell
    exact badAgreeByte_not_validN (hag ▸ Iris.Agree.toAgree_valid (a := DiscreteVal.mk b) 0)

theorem fragPtsToUninit_len_le {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h
      iprop(ownFragCore V DivW (fragPtsToUninitCore addr len) ∗ P2)) :
    len ≤ 2 ^ 64 := by
  have hrel := machineRelPropCore_of_ownFrag_sep hp
  exact Classical.byContradiction fun hgt =>
    hrel.2.2.1 0#64 .invalid (by dsimp only [fragPtsToUninitCore]; simp [hgt])

theorem fragProtNone_len_le {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h
      iprop(ownFragCore V DivW (fragProtNoneCore addr len) ∗ P2)) :
    len ≤ 2 ^ 64 := by
  have hrel := machineRelPropCore_of_ownFrag_sep hp
  exact Classical.byContradiction fun hgt =>
    hrel.2.2.1 0#64 .invalid (by dsimp only [fragProtNoneCore]; simp [hgt])

theorem fragLazyFree_len_le {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : Iris.UPred (WorldURCore V DivW)}
    (hp : GroundHoldsAtRawCore V DivW s h
      iprop(ownFragCore V DivW (fragLazyFreeCore addr len) ∗ P2)) :
    len ≤ 2 ^ 64 := by
  have hrel := machineRelPropCore_of_ownFrag_sep hp
  exact Classical.byContradiction fun hgt =>
    hrel.2.2.1 0#64 .invalid (by dsimp only [fragLazyFreeCore]; simp [hgt])

private theorem machineRelPropCore_of_ownFrag {State Regs : Type}
    {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {f1 : MachineFragCore Regs LinuxUR}
    (hp : GroundHoldsAtRawCore V DivW s h (ownFragCore V DivW f1)) :
    MachineRelPropCore V s f1 := by
  obtain ⟨f, _, _, _, _, _, hrel, _, hinc_ord⟩ := hp
  obtain ⟨r1, hinc⟩ := Iris.OrdIncN.ordN_incN hinc_ord
  have h1 := Iris.OFE.Discrete.discrete_0 hinc
  dsimp only at h1
  have hm : (◯V f : MachineURCore V) = (◯V f1 : MachineURCore V) • r1.1 := congrArg Prod.fst h1
  rcases hr : r1.1 with ⟨ma, f2⟩
  rw [hr] at hm
  have hma : ma = none := by
    have := congrArg Iris.View.auth hm
    cases ma with | none => rfl | some _ => exact nomatch this
  subst hma
  have hf_eq : f = f1 • f2 := congrArg Iris.View.frag hm
  exact machineRelPropCore_mono V (hf_eq ▸ hrel) ⟨f2, rfl⟩

theorem codeAt_sound {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hp : GroundHoldsAtRawCore V DivW s h (ownFragCore V DivW (fragCodeAtCore addr bs))) :
    bs.length ≤ 2 ^ 64 ∧
    ∀ i (hi : i < bs.length),
      (V.stateMem s).perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      (V.stateMem s).isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      (V.stateMem s).read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  have hrel := machineRelPropCore_of_ownFrag hp
  have hlen : bs.length ≤ 2 ^ 64 := Classical.byContradiction fun hgt => by
    have hcell := hrel.2.2.2.1 0#64 badAgreeByte (by dsimp only [fragCodeAtCore]; simp [hgt])
    obtain ⟨b, hag, _⟩ := hcell
    exact badAgreeByte_not_validN (hag ▸ Iris.Agree.toAgree_valid (a := DiscreteVal.mk b) 0)
  refine ⟨hlen, fun i hi => ?_⟩
  have hsub : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    rw [BitVec.add_comm addr (BitVec.ofNat 64 i), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hlen)
  have hcell := hrel.2.2.2.1 (addr + BitVec.ofNat 64 i) (Iris.toAgree ⟨bs[i]'hi⟩) (by
    dsimp only [fragCodeAtCore]; simp [hlen, hsub, hi])
  obtain ⟨b, hag, hperm, hnlf, hr8⟩ := hcell
  have hbeq : b = bs[i]'hi := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
  subst hbeq
  exact ⟨hperm, hnlf, hr8⟩

theorem ptsTo_discarded_sound {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hp : GroundHoldsAtRawCore V DivW s h (ownFragCore V DivW (fragPtsToCore addr .discard bs))) :
    bs.length ≤ 2 ^ 64 ∧
    ∀ i (hi : i < bs.length),
      ((V.stateMem s).perm (addr + BitVec.ofNat 64 i)).r = true ∧
      (V.stateMem s).isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      (V.stateMem s).read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi := by
  have hrel := machineRelPropCore_of_ownFrag hp
  have hlen : bs.length ≤ 2 ^ 64 := Classical.byContradiction fun hgt => by
    have hcell := hrel.2.2.1 0#64 (.inr (.discard, badAgreeByte)) (by
      dsimp only [fragPtsToCore]; simp [hgt])
    obtain ⟨_, b, hag, _⟩ := hcell
    exact badAgreeByte_not_validN (hag ▸ Iris.Agree.toAgree_valid (a := DiscreteVal.mk b) 0)
  refine ⟨hlen, fun i hi => ?_⟩
  have hsub : ((addr + BitVec.ofNat 64 i) - addr).toNat = i := by
    rw [BitVec.add_comm addr (BitVec.ofNat 64 i), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hi hlen)
  have hcell := hrel.2.2.1 (addr + BitVec.ofNat 64 i) (.inr (.discard, Iris.toAgree ⟨bs[i]'hi⟩)) (by
    dsimp only [fragPtsToCore]; simp [hlen, hsub, hi])
  obtain ⟨_, b, hag, hnlf, hr8, hperm⟩ := hcell
  have hbeq : b = bs[i]'hi := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
  subst hbeq
  exact ⟨hperm, hnlf, hr8⟩

theorem tpidrOwn_sound {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s : State} {h : GroundHeap} {dq : Iris.DFrac} {tp : BitVec 64}
    (hp : GroundHoldsAtRawCore V DivW s h (ownFragCore V DivW (fragTpidrCore dq tp))) :
    V.stateTpidr s = tp := by
  have hrel := machineRelPropCore_of_ownFrag hp
  exact (congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hrel.2.1.2)).symm

theorem tpidrOwn_full_holdsAt {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type)
    {s : State}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s)) :
    GroundHoldsAtRawCore V DivW s GroundHeap.empty
      (ownFragCore V DivW (fragTpidrCore (.own 1) (V.stateTpidr s))) := by
  have hrel : MachineRelPropCore V s (fragTpidrCore (.own 1) (V.stateTpidr s)) := by
    refine ⟨trivial, ⟨Iris.DFrac.valid_own_one, rfl⟩,
      (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
      (fun _ _ h => nomatch h), trivial, Nat.zero_le _, (fun _ _ h => nomatch h), Nat.zero_le _,
      trivial, trivial, trivial, trivial, ?_, trivial, trivial, (fun _ h => nomatch h),
      trivial, trivial, (fun _ h => nomatch h)⟩
    exact ⟨.gib64, fun g' _ => by cases g' <;> exact VaPool.empty_unit, Or.inl VaPool.empty_unit⟩
  refine ⟨fragTpidrCore (.own 1) (V.stateTpidr s), Iris.UORA.unit, Iris.UORA.unit_valid.validN,
    hva, hsig, rfl, hrel, ?_, Iris.ORA.ordN_refl _⟩
  exact GroundHeap.ext (funext fun _ => rfl) (funext fun _ => rfl) (funext fun _ => funext fun _ => rfl)

/-- Eliminate `bupd` from any valid initial fragment `f0` into a `GroundHoldsAtRawCore` witness. -/
theorem of_frag_bupd {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}
    {s0 : State} {f0 : MachineFragCore Regs LinuxUR} {rb : Regs}
    {P : Iris.UPred (WorldURCore V DivW)} (hns : NoStopUPredCore V DivW P)
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s0))
    (hsig : SigStateInvCore (V.stateOs s0))
    (hrel0 : MachineRelPropCore V s0 f0)
    (hupd : ownFragCore V DivW f0 ⊢ |==> iprop(ownFragCore V DivW (fragRegsCore rb) ∗ P)) :
    rb = V.stateRegs s0 ∧
      ∃ h, h.Matches (V.stateMem s0) ∧ GroundHoldsAtRawCore V DivW s0 h P := by
  let x0 : WorldURCore V DivW :=
    (◯V f0, ((Iris.UORA.unit : StopTraceURCore State DivW), Iris.UORA.unit))
  let xf : WorldURCore V DivW :=
    (authStateCore V s0, ((Iris.UORA.unit : StopTraceURCore State DivW), Iris.UORA.unit))
  have hv0 : ✓{0} x0 :=
    worldURCore_validN_of_rel_ghost V DivW hva hsig hrel0 Iris.UORA.unit_valid.validN
  have hvf : ✓{0} (x0 • xf) := by
    refine ⟨?_, ⟨Iris.UORA.unit_valid.validN, Iris.UORA.unit_valid.validN⟩⟩
    rw [Iris.ORA.comm]
    exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mpr ⟨hva, hsig, hrel0⟩
  have hown0 : ownFragCore V DivW f0 0 ⟨x0, hv0⟩ := Iris.ORA.ordN_refl _
  have hbupd := hupd 0 ⟨x0, hv0⟩ hown0
  rcases hbupd 0 xf (Nat.le_refl 0) hvf with ⟨y, hvy, w1, w2, hord, hinc_ord, hP⟩
  obtain ⟨r0, hdist⟩ := Iris.OrdIncN.ordN_incN hord
  obtain ⟨r1, hinc⟩ := Iris.OrdIncN.ordN_incN hinc_ord
  let r := r1 • r0
  have heq : y = machineFragWorldCore V DivW (fragRegsCore rb) • (r • w2) := by
    have h1 := Iris.OFE.Discrete.discrete_0 hdist
    have h2 := Iris.OFE.Discrete.discrete_0 hinc
    dsimp only [r] at h1 h2 ⊢
    rw [h1, h2]
    ac_rfl
  rcases h_rw2 : r • w2 with ⟨mr, str, gr⟩
  have hvy_op : ✓{0} ((machineFragWorldCore V DivW (fragRegsCore rb) • (mr, (str, gr))) • xf) := by
    rw [← h_rw2, ← heq]; exact hvy
  have hmr_v : ✓{0} (((◯V (fragRegsCore rb) : MachineURCore V) • mr) • authStateCore V s0) := hvy_op.1
  rcases mr with ⟨ma, f2⟩
  have hma_none : ma = none := by
    cases ma with
    | none => rfl
    | some pa =>
      rcases pa with ⟨dq, ag⟩
      have hcomm : ✓{0} (Iris.ORA.op
          (Iris.ORA.op (◯V (fragRegsCore rb) : MachineURCore V)
            (Iris.View.mk (some (dq, ag)) f2 : MachineURCore V))
          (authStateCore V s0)) := hmr_v
      dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op, authStateCore, Iris.optionOp] at hcomm
      exact False.elim (dfrac_not_validN_op_own_one dq hcomm.1)
  subst hma_none
  have hauth_rel : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s0) ∧
      SigStateInvCore (V.stateOs s0) ∧
      MachineRelPropCore V s0 (fragRegsCore rb • f2) := by
    have hcomm : ✓{0} (Iris.ORA.op (authStateCore V s0) (◯V (fragRegsCore rb • f2))) :=
      Iris.ORA.comm (x := (◯V (fragRegsCore rb • f2) : MachineURCore V)) (y := authStateCore V s0) ▸ hmr_v
    exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mp hcomm
  have hrel_op : MachineRelPropCore V s0 (fragRegsCore rb • f2) := hauth_rel.2.2
  have hregs_f2 : f2.regs = none := by
    cases hrf : f2.regs with
    | none => rfl
    | some e =>
      have h1 := hrel_op.1
      change ExclOptRel _ (Iris.ORA.op (some (Iris.Excl.excl ⟨rb⟩)) f2.regs) at h1
      rw [hrf] at h1; exact False.elim h1
  have hrb_eq : rb = V.stateRegs s0 := by
    have h1 := hrel_op.1
    change ExclOptRel _ (Iris.ORA.op (some (Iris.Excl.excl ⟨rb⟩)) f2.regs) at h1
    rw [hregs_f2, opt_op_none_id] at h1
    exact h1.symm
  have hrel2 : MachineRelPropCore V s0 f2 :=
    machineRelPropCore_mono V hrel_op ⟨fragRegsCore rb, Iris.ORA.comm⟩
  have hgr_v : ✓{0} gr := by
    have hg_tot : ✓{0} (Iris.ORA.op (Iris.ORA.op (Iris.UORA.unit : GhostUR) gr) Iris.UORA.unit) :=
      hvy_op.2.2
    rw [Iris.UORA.unit_left_id, ucmra_unit_right_id] at hg_tot
    exact hg_tot
  have hvy_rw2 : ✓{0} ((◯V f2 : MachineURCore V), (str, gr)) :=
    cmra_validN_op_right (Iris.ORA.validN_op_left hvy_op)
  have hP_rw2 : P 0 ⟨((◯V f2 : MachineURCore V), (str, gr)), hvy_rw2⟩ :=
    Iris.UPred.mono P hP (Iris.IncOrd.incN_ordN ⟨r, Iris.OFE.Dist.of_eq (h_rw2.symm.trans Iris.ORA.comm)⟩) (Nat.le_refl 0)
  have hP_clean : P 0 ⟨((◯V f2 : MachineURCore V), ((Iris.UORA.unit : StopTraceURCore State DivW), gr)),
      worldURCore_validN_of_rel_ghost V DivW hva hsig hrel2 hgr_v⟩ :=
    hns 0 _ hvy_rw2 hP_rw2
  exact ⟨hrb_eq, extractGroundHeapCore (V.stateMem s0) f2 gr,
    extractGroundHeapCore_matches V hrel2 hgr_v,
    f2, gr, hgr_v, hva, hsig, hregs_f2, hrel2, rfl, hP_clean⟩

end GroundHoldsAtRawCore

/-! ## Raw Exact-Fragment Helpers for Ground Construction -/

theorem groundPhysFragCore_fragPtsTo_full {Regs : Type} (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    groundPhysFragCore (Regs := Regs) (fun a =>
      if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none) =
      fragPtsToCore addr (.own 1) bs := by
  refine MachineFragCore.extLinux rfl rfl ?_ (funext fun _ => rfl) (funext fun _ => rfl)
    rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  funext a
  dsimp only [groundPhysFragCore, fragPtsToCore]
  simp only [hlen, ↓reduceIte]
  split <;> rfl

theorem groundPhysFragCore_fragPtsTo_discarded {Regs : Type} (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    groundPhysFragCore (Regs := Regs) (fun a =>
      if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none) =
      fragPtsToCore addr .discard bs := by
  refine MachineFragCore.extLinux rfl rfl ?_ (funext fun _ => rfl) (funext fun _ => rfl)
    rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  funext a
  dsimp only [groundPhysFragCore, fragPtsToCore]
  simp only [hlen, ↓reduceIte]
  split <;> rfl

theorem groundPhysFragCore_fragProtNone {Regs : Type} (addr : BitVec 64) (len : Nat)
    (hlen : len ≤ 2 ^ 64) :
    groundPhysFragCore (Regs := Regs) (fun a => if (a - addr).toNat < len then some .protNone else none) =
      fragProtNoneCore addr len := by
  refine MachineFragCore.extLinux rfl rfl ?_ (funext fun _ => rfl) (funext fun _ => rfl)
    rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  funext a
  dsimp only [groundPhysFragCore, fragProtNoneCore]
  simp only [hlen, ↓reduceIte]
  split <;> rfl

theorem groundPhysFragCore_fragLazyFree {Regs : Type} (addr : BitVec 64) (len : Nat)
    (hlen : len ≤ 2 ^ 64) :
    groundPhysFragCore (Regs := Regs) (fun a => if (a - addr).toNat < len then some .lazy else none) =
      fragLazyFreeCore addr len := by
  refine MachineFragCore.extLinux rfl rfl ?_ (funext fun _ => rfl) (funext fun _ => rfl)
    rfl rfl (funext fun _ => rfl) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  funext a
  dsimp only [groundPhysFragCore, fragLazyFreeCore]
  simp only [hlen, ↓reduceIte]
  split <;> rfl

theorem groundGhostUR_singletonFrag (γ k : Nat) (bs : List (BitVec 8)) :
    let h : GroundHeap := { frag := fun γ' k' => if γ' = γ ∧ k' = k then some bs else none }
    have hv : h.GhostValid :=
      ⟨⟨γ + 1, fun γ' hγ' => ⟨rfl, fun k' => by simp [h]; omega⟩⟩,
       fun γ' => ⟨k + 1, fun k' hk' => by simp [h]; omega⟩,
       fun _ _ _ _ ha => nomatch ha⟩
    groundGhostUR h hv =
      ghostSingleton .authNatMap γ
        (Iris.View.Frag (Iris.GenMap.singleton k ((.own 1 : Iris.DFrac), Iris.toAgree ⟨bs⟩))) := by
  intro h hv
  funext s
  cases s with
  | exclNat | exclBytes | agreeBytes | dfracNat | dfracBytes =>
    rfl
  | authNatMap =>
    apply Iris.GenMap.ext; funext γ'
    rw [ghostSingleton_authNatMap_car]
    by_cases hγ : γ' = γ
    · subst hγ
      have hne : ¬ (h.auth γ' = none ∧ ∀ k', h.frag γ' k' = none) := fun hc => by
        have := hc.2 k; simp [h] at this
      rw [groundGhostUR_authNatMap_car_some hne, Iris.GenMap.singleton_map_in]
      congr 1
      dsimp only [groundNatMapView, Iris.View.Frag]
      change Iris.View.mk none _ = Iris.View.mk none _
      congr 1
      apply Iris.GenMap.ext; funext k'
      by_cases hk : k' = k
      · subst hk; simp [h, Iris.GenMap.singleton_map_in]
      · simp [h, hk, Iris.GenMap.singleton_map_none hk]
    · have he : h.auth γ' = none ∧ ∀ k', h.frag γ' k' = none :=
        ⟨rfl, fun k' => by simp [h, hγ]⟩
      rw [groundGhostUR_authNatMap_car_none he, Iris.GenMap.singleton_map_none hγ]

theorem groundGhostUR_singletonAuth (γ : Nat) (m : Nat → Option (List (BitVec 8))) :
    let h : GroundHeap := { auth := fun γ' => if γ' = γ then some m else none }
    have hv : h.GhostValid :=
      ⟨⟨γ + 1, fun γ' hγ' => ⟨by simp [h]; omega, fun _ => rfl⟩⟩,
       fun _ => ⟨0, fun _ _ => rfl⟩,
       fun _ _ _ _ _ hf => nomatch hf⟩
    groundGhostUR h hv =
      ghostSingleton .authNatMap γ (Iris.View.Auth (.own 1) ⟨m⟩) := by
  intro h hv
  funext s
  cases s with
  | exclNat | exclBytes | agreeBytes | dfracNat | dfracBytes =>
    rfl
  | authNatMap =>
    apply Iris.GenMap.ext; funext γ'
    rw [ghostSingleton_authNatMap_car]
    by_cases hγ : γ' = γ
    · subst hγ
      have hne : ¬ (h.auth γ' = none ∧ ∀ k', h.frag γ' k' = none) := fun hc => by
        have := hc.1; simp [h] at this
      rw [groundGhostUR_authNatMap_car_some hne, Iris.GenMap.singleton_map_in]
      congr 1
      dsimp only [groundNatMapView, Iris.View.Auth]
      change Iris.View.mk _ _ = Iris.View.mk _ _
      congr 1
      · simp [h]
    · have he : h.auth γ' = none ∧ ∀ k', h.frag γ' k' = none :=
        ⟨by simp [h, hγ], fun _ => rfl⟩
      rw [groundGhostUR_authNatMap_car_none he, Iris.GenMap.singleton_map_none hγ]

/-! ## World-Level Helpers for Ground Adequacy (Model-Independent) -/

/-- Step-0 world extraction for a ground continuation over any `LinuxCpuView State Regs` and
    program-counter projection `statePc : State → BitVec 64`. -/
theorem ground_continuation_extract_core {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (statePc : State → BitVec 64)
    {h_frame : GroundHeap} {hm_frame_ghost : h_frame.GhostValid}
    {P_reg : BitVec 64 → Regs → Prop}
    {R_post : BitVec 64 → Regs → Iris.UPred (WorldURCore V DivW)}
    (hns : ∀ pc' rb', NoStopUPredCore V DivW (R_post pc' rb'))
    {pc' : BitVec 64} {box : DiscreteVal (StopPredCore State)} {horizon : Option Nat}
    {tr : List State} {sf : State} :
    let onStop : State → Prop := fun st =>
      ∃ h_post : GroundHeap,
        P_reg (statePc st) (V.stateRegs st) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches (V.stateMem st) ∧
        GroundHoldsAtRawCore V DivW st h_post (R_post (statePc st) (V.stateRegs st))
    iprop((((ownStopAllowedCore V DivW onStop ∗
          UPred.ownM (groundWorldCore V DivW h_frame hm_frame_ghost)) ∗
        (∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFragCore V DivW (fragRegsCore rb') ∗ R_post pc' rb')) ∗
        ⌜V.stateStatus sf = .Running ∧ statePc sf = pc' ∧ tr.getLast? = some sf⌝) ∗
        (StateInterpCore V DivW sf ∗ StopTraceInterpHCore V DivW box.val horizon tr)) ⊢
      (⌜V.stateStatus sf = .Running ∧ box.val tr sf⌝ : Iris.UPred (WorldURCore V DivW)) := by
  intro onStop n ⟨w, hw⟩ hsat
  have hw0_valid : ✓{0} w := Iris.ORA.validN_of_le (Nat.zero_le n) hw
  have hsat0 :
      iprop((((ownStopAllowedCore V DivW onStop ∗
            UPred.ownM (groundWorldCore V DivW h_frame hm_frame_ghost)) ∗
          (∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFragCore V DivW (fragRegsCore rb') ∗ R_post pc' rb')) ∗
          ⌜V.stateStatus sf = .Running ∧ statePc sf = pc' ∧ tr.getLast? = some sf⌝) ∗
          (StateInterpCore V DivW sf ∗ StopTraceInterpHCore V DivW box.val horizon tr)) 0 ⟨w, hw0_valid⟩ :=
    Iris.UPred.mono _ hsat (Iris.ORA.ordN_refl w) (Nat.zero_le n)
  rcases hsat0 with ⟨wA, wSI, hdw_ord, hA, hSI⟩
  rcases hA with ⟨wB, wPure, hdwA_ord, hB, hrun_pc⟩
  rcases hrun_pc with ⟨hsf_run, hsf_pc, _⟩
  rcases hB with ⟨wCF, wPost, hdwB_ord, hCF, Qpost, ⟨rb', hQpost⟩, hPost⟩
  subst hQpost
  rcases hCF with ⟨wStop, wFr, hdwCF_ord, hincStop_ord, hincFr_ord⟩
  rcases hPost with ⟨wPReg, wRegPost, hdwPost_ord, hPreg, hRegPost⟩
  rcases hRegPost with ⟨wRegs, wRPost, hdwRP_ord, hincRegs_ord, hRPost⟩
  rcases hSI with ⟨wState, wTrace, hdwSI_ord, hincState_ord, hincTrace_ord⟩
  obtain ⟨r0, hdw⟩ := Iris.OrdIncN.ordN_incN hdw_ord
  obtain ⟨r1, hdwA⟩ := Iris.OrdIncN.ordN_incN hdwA_ord
  obtain ⟨r2, hdwB⟩ := Iris.OrdIncN.ordN_incN hdwB_ord
  obtain ⟨r3, hdwCF⟩ := Iris.OrdIncN.ordN_incN hdwCF_ord
  obtain ⟨r4, hdwPost⟩ := Iris.OrdIncN.ordN_incN hdwPost_ord
  obtain ⟨r5, hdwRP⟩ := Iris.OrdIncN.ordN_incN hdwRP_ord
  obtain ⟨r6, hdwSI⟩ := Iris.OrdIncN.ordN_incN hdwSI_ord
  obtain ⟨rStop, hincStop⟩ := Iris.OrdIncN.ordN_incN hincStop_ord
  obtain ⟨rFr, hincFr⟩ := Iris.OrdIncN.ordN_incN hincFr_ord
  obtain ⟨rRegs, hincRegs⟩ := Iris.OrdIncN.ordN_incN hincRegs_ord
  obtain ⟨rState, hincState⟩ := Iris.OrdIncN.ordN_incN hincState_ord
  obtain ⟨rTrace, hincTrace⟩ := Iris.OrdIncN.ordN_incN hincTrace_ord
  let rRest : WorldURCore V DivW :=
    Iris.ORA.op r0 (Iris.ORA.op r1 (Iris.ORA.op r2 (Iris.ORA.op r3 (Iris.ORA.op r4
      (Iris.ORA.op r5 (Iris.ORA.op r6 (Iris.ORA.op rState (Iris.ORA.op rTrace
        (Iris.ORA.op rStop (Iris.ORA.op rFr (Iris.ORA.op rRegs (Iris.ORA.op wPure wPReg))))))))))))
  have hw_eq : w =
      Iris.ORA.op (authStateCore V sf, (authStopTraceHCore box.val horizon tr, (Iris.UORA.unit : GhostUR)))
        (Iris.ORA.op (Iris.UORA.unit, (fragStopAllowedCore onStop, (Iris.UORA.unit : GhostUR)))
          (Iris.ORA.op (groundWorldCore V DivW h_frame hm_frame_ghost)
            (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb'))
              (Iris.ORA.op wRPost rRest)))) := by
    have e0 := Iris.OFE.Discrete.discrete_0 hdw
    have e1 := Iris.OFE.Discrete.discrete_0 hdwA
    have e2 := Iris.OFE.Discrete.discrete_0 hdwB
    have e3 := Iris.OFE.Discrete.discrete_0 hdwCF
    have e4 := Iris.OFE.Discrete.discrete_0 hdwPost
    have e5 := Iris.OFE.Discrete.discrete_0 hdwRP
    have e6 := Iris.OFE.Discrete.discrete_0 hdwSI
    have e7 := Iris.OFE.Discrete.discrete_0 hincState
    have e8 := Iris.OFE.Discrete.discrete_0 hincTrace
    have e9 := Iris.OFE.Discrete.discrete_0 hincStop
    have e10 := Iris.OFE.Discrete.discrete_0 hincFr
    have e11 := Iris.OFE.Discrete.discrete_0 hincRegs
    dsimp only at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
    have hsi_eq :
        (authStateCore V sf, (authStopTraceHCore box.val horizon tr, (Iris.UORA.unit : GhostUR))) =
        Iris.ORA.op
          (authStateCore V sf, ((Iris.UORA.unit : StopTraceURCore State DivW), (Iris.UORA.unit : GhostUR)))
          ((Iris.UORA.unit : MachineURCore V), (authStopTraceHCore box.val horizon tr, (Iris.UORA.unit : GhostUR))) :=
      Prod.ext ucmra_unit_right_id.symm
        (Prod.ext Iris.UORA.unit_left_id.symm Iris.UORA.unit_left_id.symm)
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, hsi_eq]
    dsimp only [rRest, StateInterpCore, StopTraceInterpHCore, ownStopAllowedCore, ownStopTraceCore,
      ownFragCore, stopTraceWorldCore, fragStopAllowedCore]
    ac_rfl
  have hw0 : ✓{0} w := hw0_valid
  rw [hw_eq] at hw0
  have hstop_v : ✓{0} (Iris.ORA.op (authStopTraceHCore (DivW := DivW) box.val horizon tr)
      (fragStopAllowedCore onStop)) := by
    have hv_st : ✓{0} (Iris.ORA.op (authStopTraceHCore (DivW := DivW) box.val horizon tr)
        (Iris.ORA.op (fragStopAllowedCore onStop)
          (Iris.ORA.op (groundWorldCore V DivW h_frame hm_frame_ghost).2.1
            (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb')).2.1
              (Iris.ORA.op wRPost.2.1 rRest.2.1))))) := hw0.2.1
    exact Iris.ORA.validN_op_left
      (Iris.ORA.assoc (x := authStopTraceHCore (DivW := DivW) box.val horizon tr)
        (y := fragStopAllowedCore onStop) ▸ hv_st)
  have hbox_eq : box.val = fun _ st => onStop st := by
    have hrel_st := (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mp hstop_v
    have hag := hrel_st.1 (Iris.toAgree (DiscreteVal.mk (Sum.inl (fun (_ : List State) (st : State) => onStop st) : Sum (StopPredCore State) (State → Prop)))) rfl
    have heq : Sum.inl box.val = (Sum.inl (fun (_ : List State) (st : State) => onStop st) : Sum (StopPredCore State) (State → Prop)) :=
      congrArg DiscreteVal.val (Iris.toAgree.inj hag.symm)
    injection heq
  rcases wRPost with ⟨mPost, stPost, gPost⟩
  have hm_tot : ✓{0} (Iris.ORA.op (authStateCore V sf)
      (Iris.ORA.op (◯V (groundPhysFragCore h_frame.phys) : MachineURCore V)
        (Iris.ORA.op (◯V (fragRegsCore rb') : MachineURCore V) mPost))) := by
    have hv_m : ✓{0} (Iris.ORA.op (authStateCore V sf)
        (Iris.ORA.op (Iris.UORA.unit : MachineURCore V)
          (Iris.ORA.op (◯V (groundPhysFragCore h_frame.phys) : MachineURCore V)
            (Iris.ORA.op (◯V (fragRegsCore rb') : MachineURCore V)
              (Iris.ORA.op mPost rRest.1))))) := hw0.1
    rw [Iris.UORA.unit_left_id] at hv_m
    have hunit_m :
        Iris.ORA.op (authStateCore V sf)
          (Iris.ORA.op (◯V (groundPhysFragCore h_frame.phys) : MachineURCore V)
            (Iris.ORA.op (◯V (fragRegsCore rb') : MachineURCore V)
              (Iris.ORA.op mPost rRest.1))) =
        Iris.ORA.op
          (Iris.ORA.op (authStateCore V sf)
            (Iris.ORA.op (◯V (groundPhysFragCore h_frame.phys) : MachineURCore V)
              (Iris.ORA.op (◯V (fragRegsCore rb') : MachineURCore V) mPost)))
          rRest.1 := by ac_rfl
    exact Iris.ORA.validN_op_left (hunit_m ▸ hv_m)
  rcases mPost with ⟨maPost, fPost⟩
  have hmaPost_none : maPost = none := by
    cases maPost with
    | none => rfl
    | some pa =>
      rcases pa with ⟨dq, _⟩
      dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op, authStateCore, Iris.optionOp] at hm_tot
      exact False.elim (dfrac_not_validN_own_one_op dq hm_tot.1)
  subst hmaPost_none
  have hmach : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem sf) ∧
      SigStateInvCore (V.stateOs sf) ∧
      MachineRelPropCore V sf (groundPhysFragCore h_frame.phys • (fragRegsCore rb' • fPost)) :=
    (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mp hm_tot
  obtain ⟨hsf_va, hsf_sig, hrel_all⟩ := hmach
  have hrel_regs_post : MachineRelPropCore V sf (fragRegsCore rb' • fPost) :=
    machineRelPropCore_mono V hrel_all ⟨groundPhysFragCore h_frame.phys, Iris.ORA.comm⟩
  have hregs_post : fPost.regs = none := by
    cases hrf : fPost.regs with
    | none => rfl
    | some e =>
      have h1 := hrel_regs_post.1
      change ExclOptRel _ (Iris.ORA.op (some (Iris.Excl.excl ⟨rb'⟩)) fPost.regs) at h1
      rw [hrf] at h1; exact False.elim h1
  have hrb'_eq : rb' = V.stateRegs sf := by
    have h1 := hrel_regs_post.1
    change ExclOptRel _ (Iris.ORA.op (some (Iris.Excl.excl ⟨rb'⟩)) fPost.regs) at h1
    rw [hregs_post, opt_op_none_id] at h1; exact h1.symm
  have hrel_post_fr : MachineRelPropCore V sf (fPost • groundPhysFragCore h_frame.phys) :=
    machineRelPropCore_mono V hrel_all ⟨fragRegsCore rb', by ac_rfl⟩
  have hrel_post : MachineRelPropCore V sf fPost :=
    machineRelPropCore_mono V hrel_post_fr ⟨groundPhysFragCore h_frame.phys, rfl⟩
  have hg_post_fr : ✓{0} (gPost • groundGhostUR h_frame hm_frame_ghost) := by
    have hv_g : ✓{0} (Iris.ORA.op (Iris.UORA.unit : GhostUR)
        (Iris.ORA.op (Iris.UORA.unit : GhostUR)
          (Iris.ORA.op (groundGhostUR h_frame hm_frame_ghost)
            (Iris.ORA.op (Iris.UORA.unit : GhostUR)
              (Iris.ORA.op gPost rRest.2.2))))) := hw0.2.2
    rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id] at hv_g
    have heq_g :
        Iris.ORA.op (groundGhostUR h_frame hm_frame_ghost) (Iris.ORA.op gPost rRest.2.2) =
        Iris.ORA.op (Iris.ORA.op gPost (groundGhostUR h_frame hm_frame_ghost)) rRest.2.2 := by ac_rfl
    exact Iris.ORA.validN_op_left (heq_g ▸ hv_g)
  have hg_post : ✓{0} gPost := Iris.ORA.validN_op_left hg_post_fr
  have hwRPost_v : ✓{0} ((◯V fPost : MachineURCore V), (stPost, gPost)) := by
    have hperm :
        Iris.ORA.op (authStateCore V sf, (authStopTraceHCore box.val horizon tr, (Iris.UORA.unit : GhostUR)))
          (Iris.ORA.op (Iris.UORA.unit, (fragStopAllowedCore onStop, (Iris.UORA.unit : GhostUR)))
            (Iris.ORA.op (groundWorldCore V DivW h_frame hm_frame_ghost)
              (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb'))
                (Iris.ORA.op ((◯V fPost : MachineURCore V), (stPost, gPost)) rRest)))) =
        Iris.ORA.op ((◯V fPost : MachineURCore V), (stPost, gPost))
          (Iris.ORA.op (authStateCore V sf, (authStopTraceHCore box.val horizon tr, (Iris.UORA.unit : GhostUR)))
            (Iris.ORA.op (Iris.UORA.unit, (fragStopAllowedCore onStop, (Iris.UORA.unit : GhostUR)))
              (Iris.ORA.op (groundWorldCore V DivW h_frame hm_frame_ghost)
                (Iris.ORA.op (machineFragWorldCore V DivW (fragRegsCore rb')) rRest)))) := by ac_rfl
    exact Iris.ORA.validN_op_left (hperm ▸ hw0)
  have hRPost_clean : R_post pc' rb' 0
      ⟨(◯V fPost, ((Iris.UORA.unit : StopTraceURCore State DivW), gPost)),
       worldURCore_validN_of_rel_ghost V DivW hsf_va hsf_sig hrel_post hg_post⟩ :=
    hns pc' rb' 0 _ hwRPost_v hRPost
  let h_post : GroundHeap := extractGroundHeapCore (V.stateMem sf) fPost gPost
  have hd_post : h_post.Disjoint h_frame :=
    extractGroundHeapCore_disjoint_groundWorld V hrel_post_fr hg_post_fr
  have hm_post : h_post.Matches (V.stateMem sf) :=
    extractGroundHeapCore_matches V hrel_post hg_post
  have hm_frame_sf : h_frame.Matches (V.stateMem sf) := by
    have hrel_fr : MachineRelPropCore V sf (groundPhysFragCore h_frame.phys) :=
      machineRelPropCore_mono V hrel_post_fr ⟨fPost, Iris.ORA.comm⟩
    refine ⟨fun a c hc => ?_, hm_frame_ghost⟩
    have hcell := hrel_fr.2.2.1 a (groundCellToDataCell c) (by
      dsimp only [groundPhysFragCore]; rw [hc]; rfl)
    cases c with
    | rw b =>
      obtain ⟨_, b', hag, hnlf, hr8, hperm⟩ := hcell
      have : b' = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
      subst this; exact ⟨hr8, hperm, hnlf⟩
    | ro b =>
      obtain ⟨_, b', hag, hnlf, hr8, hperm⟩ := hcell
      have : b' = b := congrArg DiscreteVal.val (Iris.Agree.toAgree_inj hag.symm)
      subst this; exact ⟨hr8, hperm, hnlf⟩
    | protNone => exact hcell
    | lazy => exact hcell
  have hm_union_sf : (h_post.union h_frame).Matches (V.stateMem sf) :=
    GroundHeap.union_matches hd_post hm_post hm_frame_sf
  refine ⟨hsf_run, ?_⟩
  rw [hbox_eq]
  refine ⟨h_post, ?_, hd_post, hm_union_sf, ?_⟩
  · rw [hsf_pc, ← hrb'_eq]; exact hPreg
  · rw [hsf_pc, ← hrb'_eq]
    exact ⟨fPost, gPost, hg_post, hsf_va, hsf_sig, hregs_post, hrel_post, rfl, hRPost_clean⟩

/-- Construct an initial step-0 valid `WorldURCore V DivW` witnessing `StateInterpCore` and
    `StopTraceInterpCore` together with the frozen pool, entry registers, `P_pre`,
    `ownStopAllowedCore onStop`, and `groundWorldCore h_frame`. -/
theorem ground_initial_sat_core {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) {s0 : State}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {P_pre : Iris.UPred (WorldURCore V DivW)} {onStop : State → Prop}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s0))
    (hsig : SigStateInvCore (V.stateOs s0))
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches (V.stateMem s0))
    (hfrozen : ∀ a, frozenDom a = true →
      ((V.stateMem s0).perm a = some Perm.rx ∨ (V.stateMem s0).perm a = some Perm.ro) ∧
      (V.stateMem s0).isLazyFree a = false)
    (hpre : GroundHoldsAtRawCore V DivW s0 h_pre P_pre) :
    ∃ (x0 : WorldURCore V DivW) (hv0 : ✓{0} x0),
      iprop((StateInterpCore V DivW s0 ∗ StopTraceInterpCore V DivW (fun _ st => onStop st) [s0]) ∗
        ((ownFragCore V DivW (frozenPoolFragCore (V.stateMem s0) frozenDom) ∗
          ownFragCore V DivW (fragRegsCore (V.stateRegs s0)) ∗ P_pre) ∗
         (ownStopAllowedCore V DivW onStop ∗
          UPred.ownM (groundWorldCore V DivW h_frame (GroundHeap.matches_union_right hd hm).2))))
        0 ⟨x0, hv0⟩ := by
  have hm_frame : h_frame.Matches (V.stateMem s0) := GroundHeap.matches_union_right hd hm
  obtain ⟨f_pre, g_pre, hvg_pre, _, _, hregs_pre, hrel_pre, hh_pre, hP_pre⟩ := hpre
  let f_pre_fr : MachineFragCore Regs LinuxUR := f_pre • groundPhysFragCore h_frame.phys
  have hrel_pre_fr : MachineRelPropCore V s0 f_pre_fr := by
    refine machineRelPropCore_op_groundPhys V hrel_pre hm_frame.1 (fun a => ?_)
    simpa [hh_pre, extractGroundHeapCore] using hd.1 a
  have hregs_pre_fr : f_pre_fr.regs = none := by
    change f_pre.regs • none = none; rw [hregs_pre]; rfl
  let f_regs_pre_fr : MachineFragCore Regs LinuxUR := fragRegsCore (V.stateRegs s0) • f_pre_fr
  have hrel_regs_pre_fr : MachineRelPropCore V s0 f_regs_pre_fr :=
    machineRelPropCore_op_regs V hregs_pre_fr hrel_pre_fr
  let f0 : MachineFragCore Regs LinuxUR := frozenPoolFragCore (V.stateMem s0) frozenDom • f_regs_pre_fr
  have hrel0 : MachineRelPropCore V s0 f0 :=
    machineRelPropCore_op_frozenPool V hrel_regs_pre_fr hfrozen
  let g0 : GhostUR := g_pre • groundGhostUR h_frame hm_frame.2
  have hg0 : ✓{0} g0 :=
    ghostUR_validN_op_groundGhost hvg_pre hm_frame.2
      (fun γ => by simpa [hh_pre, extractGroundHeapCore] using hd.2.1 γ)
      (fun γ k => by simpa [hh_pre, extractGroundHeapCore] using hd.2.2.1 γ k)
      (fun γ mp k bs h => hd.2.2.2 γ mp k bs (by simpa [hh_pre, extractGroundHeapCore] using h))
  let onStopFull : StopPredCore State := fun _ st => onStop st
  let wSI : WorldURCore V DivW :=
    (authStateCore V s0, (authStopTraceCore onStopFull [s0], (Iris.UORA.unit : GhostUR)))
  let wPool : WorldURCore V DivW := machineFragWorldCore V DivW (frozenPoolFragCore (V.stateMem s0) frozenDom)
  let wRegs : WorldURCore V DivW := machineFragWorldCore V DivW (fragRegsCore (V.stateRegs s0))
  let wPre : WorldURCore V DivW := (◯V f_pre, ((Iris.UORA.unit : StopTraceURCore State DivW), g_pre))
  let wStop : WorldURCore V DivW := stopTraceWorldCore V DivW (fragStopAllowedCore onStop)
  let wFr : WorldURCore V DivW := groundWorldCore V DivW h_frame hm_frame.2
  let x0 : WorldURCore V DivW :=
    (Iris.ORA.op (authStateCore V s0) (◯V f0),
      (Iris.ORA.op (authStopTraceCore onStopFull [s0]) (fragStopAllowedCore onStop), g0))
  have hv0 : ✓{0} x0 := by
    refine ⟨?_, ⟨?_, hg0⟩⟩
    · exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore V) (n := 0)).mpr ⟨hva, hsig, hrel0⟩
    · refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mpr ⟨?_, ?_, ?_, EffFragCore.isErasedOnly_unit⟩
      · intro ag hag; injection hag with heq; subst heq; exact .rfl
      · intro _ h; exact nomatch h
      · intro _ _ h; exact nomatch h
  have hx0_eq : x0 = wSI • ((wPool • (wRegs • wPre)) • (wStop • wFr)) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change Iris.ORA.op (authStateCore V s0) (◯V f0) =
        Iris.ORA.op (authStateCore V s0)
          (Iris.ORA.op
            (Iris.ORA.op (◯V (frozenPoolFragCore (V.stateMem s0) frozenDom))
              (Iris.ORA.op (◯V (fragRegsCore (V.stateRegs s0))) (◯V f_pre)))
            (Iris.ORA.op Iris.UORA.unit (◯V (groundPhysFragCore h_frame.phys))))
      rw [Iris.UORA.unit_left_id]
      congr 1
      change (◯V (frozenPoolFragCore (V.stateMem s0) frozenDom • (fragRegsCore (V.stateRegs s0) •
          (f_pre • groundPhysFragCore h_frame.phys))) : MachineURCore V) =
        ◯V ((frozenPoolFragCore (V.stateMem s0) frozenDom • (fragRegsCore (V.stateRegs s0) • f_pre)) •
          groundPhysFragCore h_frame.phys)
      congr 1
      rw [← Iris.ORA.assoc, ← Iris.ORA.assoc]
    · change Iris.ORA.op (authStopTraceCore (DivW := DivW) onStopFull [s0]) (fragStopAllowedCore onStop) =
        Iris.ORA.op (authStopTraceCore (DivW := DivW) onStopFull [s0])
          (Iris.ORA.op
            (Iris.ORA.op (Iris.UORA.unit : StopTraceURCore State DivW)
              (Iris.ORA.op Iris.UORA.unit Iris.UORA.unit))
            (Iris.ORA.op (fragStopAllowedCore onStop) Iris.UORA.unit))
      rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id,
          ucmra_unit_right_id]
    · change Iris.ORA.op g_pre (groundGhostUR h_frame hm_frame.2) =
        Iris.ORA.op (Iris.UORA.unit : GhostUR)
          (Iris.ORA.op
            (Iris.ORA.op Iris.UORA.unit (Iris.ORA.op Iris.UORA.unit g_pre))
            (Iris.ORA.op Iris.UORA.unit (groundGhostUR h_frame hm_frame.2)))
      rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id,
          Iris.UORA.unit_left_id]
  have hown_self : ∀ w' : WorldURCore V DivW, ∀ hw' : ✓{0} w', (UPred.ownM w') 0 ⟨w', hw'⟩ :=
    fun _ _ => Iris.ORA.ordN_refl _
  have hsi_sat : iprop(StateInterpCore V DivW s0 ∗ StopTraceInterpCore V DivW onStopFull [s0]) 0 ⟨wSI,
      Iris.ORA.validN_op_left (hx0_eq ▸ hv0)⟩ := by
    have hsi_eq :
        iprop(StateInterpCore V DivW s0 ∗ StopTraceInterpCore V DivW onStopFull [s0]) = UPred.ownM wSI := by
      unfold StateInterpCore StateInterpOomCore StopTraceInterpCore StopTraceInterpHCore stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext ucmra_unit_right_id (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    rw [hsi_eq]; exact hown_self wSI _
  refine ⟨x0, hv0, wSI, (wPool • (wRegs • wPre)) • (wStop • wFr),
    Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq hx0_eq.symm), hsi_sat, ?_⟩
  refine ⟨wPool • (wRegs • wPre), wStop • wFr, Iris.ORA.ordN_refl _, ?_, ?_⟩
  · refine ⟨wPool, wRegs • wPre, Iris.ORA.ordN_refl _, hown_self wPool _, ?_⟩
    exact ⟨wRegs, wPre, Iris.ORA.ordN_refl _, hown_self wRegs _, hP_pre⟩
  · exact ⟨wStop, wFr, Iris.ORA.ordN_refl _, hown_self wStop _, hown_self wFr _⟩

end AtomSep
