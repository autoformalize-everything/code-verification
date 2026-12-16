/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Linux.State
public import ProofLib.Core.Dfrac
public import ProofLib.Core.SyscallDefsCore
public import Iris.Algebra.OFE
public import Iris.Algebra.CMRA
public import Iris.Algebra.Functions
public import Iris.Algebra.Frac
public import Iris.Algebra.DFrac
public import Iris.Algebra.Excl
public import Iris.Algebra.Agree
public import Iris.Algebra.Csum
public import Iris.Algebra.GenMap
public import Iris.Algebra.View
public import Iris.Algebra.UPred
public import Iris.Instances.UPred.Instance

/-!
# Architecture-Neutral Resource Algebras & View-Relation Primitives (`ProofLib.Core.WorldBase`)

- **Layer / Role**: Internal engine algebra leaf (`ProofLib:Proof`, zero ISA-specific imports).
- **Purpose**: Provides ISA-neutral Iris CMRAs, dynamic ghost-heap schemas, and Linux memory/slot
  view-relation building blocks shared across ISA backends (such as `ProofLib.Core.World`):
  1. Discrete COFE wrapper (`DiscreteVal`), agreement helpers (`agree_eq_of_op_eq_toAgree`,
     `badAgreeByte`), additive `Nat` camera (`NatAdd`), virtual-address slot pools (`VaPool`,
     `VaAccount`, `vaObsSlotCost`), and store-exclusive failure-bound camera (`ExclBound`).
  2. Authoritative `Nat ↦ List (BitVec 8)` ghost map view (`NatMapViewRel`, `natMap_*`) and
     dynamic ghost heap (`GhostSchemaRaw`, `GhostSlotCMRA`, `GhostUR`, `ghostSingleton`,
     `excl_update`, `dfrac_agree_*`).
  3. Byte-granular data/code cell cameras (`DataExclTag`, `DataCellUR`, `CodeCellUR`), memory
     cell view relation (`DataCellRel`, `dataCellRel_valid`, `dataCellRel_mono_left`), optional
     slot relations (`ExclOptRel`, `DfracAgreeOptRel`), and Linux FD helpers (`freeDynamicFds`,
     `stdioStdinFd`, `stdioOutFd`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore

/-! ## Discrete Value Wrapper & Additive `Nat` Camera -/

/-- Wrapper equipping any Lean type `α` with the discrete `COFE` (`x ≡{n}≡ y ↔ x = y`), avoiding
    orphan or diamond `OFE` instances on standard product/option/function types. -/
@[ext]
structure DiscreteVal (α : Type) where
  val : α
  deriving DecidableEq, Repr, Inhabited, BEq

instance instCOFEDiscreteVal (α : Type) : Iris.COFE (DiscreteVal α) :=
  Iris.COFE.ofDiscrete (DiscreteVal α)

instance instOFEDiscreteVal (α : Type) : Iris.OFE.Discrete (DiscreteVal α) :=
  ⟨fun h => h⟩

instance instDiscreteEDiscreteVal {α : Type} (x : DiscreteVal α) : Iris.OFE.DiscreteE x :=
  ⟨fun h => h⟩

/-- If `x • y = toAgree v` in `Iris.Agree`, then `x = toAgree v` (and `y = toAgree v`). -/
theorem agree_eq_of_op_eq_toAgree {α : Type} [Iris.OFE α] {x y : Iris.Agree α} {v : α}
    (h : x • y = Iris.toAgree v) : x = Iris.toAgree v := by
  have hv : ✓ (x • y) := by
    rw [h]
    exact Iris.Agree.toAgree_valid
  have hxy : x = y := Iris.Agree.op_inv hv
  calc
    x = x • x := Iris.Agree.idemp.symm
    _ = x • y := by rw [← hxy]
    _ = Iris.toAgree v := h

/-- Invalid element of `Iris.Agree (DiscreteVal (BitVec 8))` that remains `CoreId`, used to make
    over-2^64-length `codeAt` and `.discarded` `ptsTo` slices invalid while unconditionally
    preserving `CoreId`. -/
@[expose] def badAgreeByte : Iris.Agree (DiscreteVal (BitVec 8)) :=
  Iris.toAgree (DiscreteVal.mk 0#8) • Iris.toAgree (DiscreteVal.mk 1#8)

theorem badAgreeByte_not_validN : ¬ ✓{0} badAgreeByte := by
  intro hv
  have heq :
      Iris.OFE.Dist 0
        (Iris.toAgree (DiscreteVal.mk 0#8) : Iris.Agree (DiscreteVal (BitVec 8)))
        (Iris.toAgree (DiscreteVal.mk 1#8)) :=
    Iris.Agree.op_invN hv
  have hval : (⟨0#8⟩ : DiscreteVal (BitVec 8)) = ⟨1#8⟩ := Iris.toAgree.inj heq
  cases hval

theorem badAgreeByte_not_valid : ¬ ✓ badAgreeByte := by
  intro hv
  exact badAgreeByte_not_validN hv.validN

/-- Unital additive `Nat` camera (`op a b = a + b`, `unit = 0`, `core _ = 0`, always valid), used
    for physical-memory byte credits (`physBudget`) and free file-descriptor credits (`fdCredit`)
    whose upper bounds are enforced against machine state by the view relation. -/
@[ext]
structure NatAdd where
  val : Nat := 0
  deriving DecidableEq, Repr, Inhabited, BEq

namespace NatAdd

instance : Iris.COFE NatAdd := Iris.COFE.ofDiscrete NatAdd
instance : Iris.OFE.Discrete NatAdd := ⟨fun h => h⟩
instance (x : NatAdd) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

instance : Iris.CMRA NatAdd :=
  Iris.CMRA.ofDiscreteTotal
    (fun _ => ⟨0⟩)
    (fun a b => ⟨a.val + b.val⟩)
    (fun _ => True)
    (fun x y z => NatAdd.ext (Nat.add_assoc x.val y.val z.val).symm)
    (fun x y => NatAdd.ext (Nat.add_comm x.val y.val))
    (fun x => NatAdd.ext (Nat.zero_add x.val))
    (fun _ => rfl)
    (fun _ _ h => h)
    (fun _ _ => ⟨⟨0⟩, NatAdd.ext (Nat.zero_add _).symm⟩)

instance : Iris.ORA.Discrete NatAdd where
  discrete_valid h := h

instance : Iris.UCMRA NatAdd := Iris.UORA.ofUCMRAData {
  unit := ⟨0⟩
  unit_valid := trivial
  unit_left_id := by intro x; exact NatAdd.ext (Nat.zero_add x.val)
  pcore_unit := rfl
}

@[simp] theorem op_mk (a b : Nat) :
    Iris.ORA.op (⟨a⟩ : NatAdd) (⟨b⟩ : NatAdd) = ⟨a + b⟩ := rfl
@[simp] theorem unit_eq : (Iris.UORA.unit : NatAdd) = ⟨0⟩ := rfl

instance : Iris.ORA.CoreId (⟨0⟩ : NatAdd) where
  core_id := rfl

end NatAdd

/-- Per-granularity virtual-address slot count and redeemable VMA token multiset. -/
@[ext]
structure VaPool where
  val    : Nat := 0
  tokens : BitVec 64 → Nat → Nat := fun _ _ => 0
  deriving Inhabited

namespace VaPool

@[expose] def add (a b : VaPool) : VaPool :=
  ⟨a.val + b.val, fun addr sz => a.tokens addr sz + b.tokens addr sz⟩

@[expose] def Empty (p : VaPool) : Prop :=
  p.val = 0 ∧ ∀ addr sz, p.tokens addr sz = 0

theorem empty_unit : Empty {} := ⟨rfl, fun _ _ => rfl⟩

theorem empty_of_add {a b : VaPool} (h : Empty (add a b)) : Empty a ∧ Empty b := by
  rcases h with ⟨hv, ht⟩
  dsimp only [add] at hv ht
  refine ⟨⟨by omega, fun addr sz => ?_⟩, ⟨by omega, fun addr sz => ?_⟩⟩
  · have := ht addr sz; omega
  · have := ht addr sz; omega

end VaPool

/-- Unital camera combining per-`VaGranularity` virtual-address slot pools with an optional
    exclusive unmapped break window `brkWin`, mutually excluded when active and enforced against
    `AsmCore.Memory` by the machine view relation. -/
@[ext]
structure VaAccount where
  gib64  : VaPool := {}
  gib2   : VaPool := {}
  gib1   : VaPool := {}
  mib512 : VaPool := {}
  mib256 : VaPool := {}
  mib64  : VaPool := {}
  brkWin : Option (Iris.Excl (DiscreteVal (Nat × Nat))) := none
  deriving Inhabited

namespace VaAccount

@[expose] def pool (va : VaAccount) : VaGranularity → VaPool
  | .gib64  => va.gib64
  | .gib2   => va.gib2
  | .gib1   => va.gib1
  | .mib512 => va.mib512
  | .mib256 => va.mib256
  | .mib64  => va.mib64

@[expose] def ofPool : VaGranularity → VaPool → VaAccount
  | .gib64,  p => { gib64 := p }
  | .gib2,   p => { gib2 := p }
  | .gib1,   p => { gib1 := p }
  | .mib512, p => { mib512 := p }
  | .mib256, p => { mib256 := p }
  | .mib64,  p => { mib64 := p }

@[simp] theorem pool_unit (g : VaGranularity) : ({} : VaAccount).pool g = {} := by
  cases g <;> rfl

@[simp] theorem pool_ofPool_self (g : VaGranularity) (p : VaPool) :
    (ofPool g p).pool g = p := by
  cases g <;> rfl

theorem pool_ofPool_ne {g g' : VaGranularity} (p : VaPool) (hne : g' ≠ g) :
    (ofPool g p).pool g' = {} := by
  cases g <;> cases g' <;> first | exact absurd rfl hne | rfl

@[simp] theorem brkWin_ofPool (g : VaGranularity) (p : VaPool) :
    (ofPool g p).brkWin = none := by
  cases g <;> rfl

instance : Iris.COFE VaAccount := Iris.COFE.ofDiscrete VaAccount
instance : Iris.OFE.Discrete VaAccount := ⟨fun h => h⟩
instance (x : VaAccount) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

instance : Iris.CMRA VaAccount :=
  Iris.CMRA.ofDiscreteTotal
    (fun _ => {})
    (fun a b => ⟨VaPool.add a.gib64 b.gib64, VaPool.add a.gib2 b.gib2,
      VaPool.add a.gib1 b.gib1, VaPool.add a.mib512 b.mib512, VaPool.add a.mib256 b.mib256,
      VaPool.add a.mib64 b.mib64, a.brkWin • b.brkWin⟩)
    (fun x => ✓ x.brkWin)
    (by
      intro x y z
      apply VaAccount.ext
      · exact VaPool.ext (Nat.add_assoc x.gib64.val y.gib64.val z.gib64.val).symm
          (funext fun _ => funext fun _ => (Nat.add_assoc _ _ _).symm)
      · exact VaPool.ext (Nat.add_assoc x.gib2.val y.gib2.val z.gib2.val).symm
          (funext fun _ => funext fun _ => (Nat.add_assoc _ _ _).symm)
      · exact VaPool.ext (Nat.add_assoc x.gib1.val y.gib1.val z.gib1.val).symm
          (funext fun _ => funext fun _ => (Nat.add_assoc _ _ _).symm)
      · exact VaPool.ext (Nat.add_assoc x.mib512.val y.mib512.val z.mib512.val).symm
          (funext fun _ => funext fun _ => (Nat.add_assoc _ _ _).symm)
      · exact VaPool.ext (Nat.add_assoc x.mib256.val y.mib256.val z.mib256.val).symm
          (funext fun _ => funext fun _ => (Nat.add_assoc _ _ _).symm)
      · exact VaPool.ext (Nat.add_assoc x.mib64.val y.mib64.val z.mib64.val).symm
          (funext fun _ => funext fun _ => (Nat.add_assoc _ _ _).symm)
      · exact Iris.ORA.assoc (x := x.brkWin) (y := y.brkWin) (z := z.brkWin))
    (by
      intro x y
      apply VaAccount.ext
      · exact VaPool.ext (Nat.add_comm x.gib64.val y.gib64.val)
          (funext fun _ => funext fun _ => Nat.add_comm _ _)
      · exact VaPool.ext (Nat.add_comm x.gib2.val y.gib2.val)
          (funext fun _ => funext fun _ => Nat.add_comm _ _)
      · exact VaPool.ext (Nat.add_comm x.gib1.val y.gib1.val)
          (funext fun _ => funext fun _ => Nat.add_comm _ _)
      · exact VaPool.ext (Nat.add_comm x.mib512.val y.mib512.val)
          (funext fun _ => funext fun _ => Nat.add_comm _ _)
      · exact VaPool.ext (Nat.add_comm x.mib256.val y.mib256.val)
          (funext fun _ => funext fun _ => Nat.add_comm _ _)
      · exact VaPool.ext (Nat.add_comm x.mib64.val y.mib64.val)
          (funext fun _ => funext fun _ => Nat.add_comm _ _)
      · exact Iris.ORA.comm (x := x.brkWin) (y := y.brkWin))
    (by
      intro x
      apply VaAccount.ext
      · exact VaPool.ext (Nat.zero_add x.gib64.val) (funext fun _ => funext fun _ => Nat.zero_add _)
      · exact VaPool.ext (Nat.zero_add x.gib2.val) (funext fun _ => funext fun _ => Nat.zero_add _)
      · exact VaPool.ext (Nat.zero_add x.gib1.val) (funext fun _ => funext fun _ => Nat.zero_add _)
      · exact VaPool.ext (Nat.zero_add x.mib512.val) (funext fun _ => funext fun _ => Nat.zero_add _)
      · exact VaPool.ext (Nat.zero_add x.mib256.val) (funext fun _ => funext fun _ => Nat.zero_add _)
      · exact VaPool.ext (Nat.zero_add x.mib64.val) (funext fun _ => funext fun _ => Nat.zero_add _)
      · exact Iris.UORA.unit_left_id (x := x.brkWin))
    (fun _ => rfl)
    (fun _ _ h => Iris.ORA.valid_op_left h)
    (by
      intro _ _
      refine ⟨{}, ?_⟩
      apply VaAccount.ext
      · exact VaPool.ext (Nat.zero_add _).symm (funext fun _ => funext fun _ => (Nat.zero_add _).symm)
      · exact VaPool.ext (Nat.zero_add _).symm (funext fun _ => funext fun _ => (Nat.zero_add _).symm)
      · exact VaPool.ext (Nat.zero_add _).symm (funext fun _ => funext fun _ => (Nat.zero_add _).symm)
      · exact VaPool.ext (Nat.zero_add _).symm (funext fun _ => funext fun _ => (Nat.zero_add _).symm)
      · exact VaPool.ext (Nat.zero_add _).symm (funext fun _ => funext fun _ => (Nat.zero_add _).symm)
      · exact VaPool.ext (Nat.zero_add _).symm (funext fun _ => funext fun _ => (Nat.zero_add _).symm)
      · rfl)

instance : Iris.ORA.Discrete VaAccount where
  discrete_valid h := h

instance : Iris.UCMRA VaAccount := Iris.UORA.ofUCMRAData {
  unit := {}
  unit_valid := trivial
  unit_left_id := by
    intro x
    apply VaAccount.ext
    · exact VaPool.ext (Nat.zero_add x.gib64.val) (funext fun _ => funext fun _ => Nat.zero_add _)
    · exact VaPool.ext (Nat.zero_add x.gib2.val) (funext fun _ => funext fun _ => Nat.zero_add _)
    · exact VaPool.ext (Nat.zero_add x.gib1.val) (funext fun _ => funext fun _ => Nat.zero_add _)
    · exact VaPool.ext (Nat.zero_add x.mib512.val) (funext fun _ => funext fun _ => Nat.zero_add _)
    · exact VaPool.ext (Nat.zero_add x.mib256.val) (funext fun _ => funext fun _ => Nat.zero_add _)
    · exact VaPool.ext (Nat.zero_add x.mib64.val) (funext fun _ => funext fun _ => Nat.zero_add _)
    · exact Iris.UORA.unit_left_id (x := x.brkWin)
  pcore_unit := rfl
}

@[simp] theorem unit_eq : (Iris.UORA.unit : VaAccount) = {} := rfl

@[simp] theorem pool_op (a b : VaAccount) (g : VaGranularity) :
    (a • b).pool g = VaPool.add (a.pool g) (b.pool g) := by
  cases g <;> rfl

instance : Iris.ORA.CoreId ({} : VaAccount) where
  core_id := rfl

end VaAccount

theorem vaAccount_zero_op (x : VaAccount) : ({} : VaAccount) • x = x :=
  Iris.UORA.unit_left_id

theorem vaAccount_op_zero (x : VaAccount) : x • ({} : VaAccount) = x :=
  Iris.ORA.comm.trans Iris.UORA.unit_left_id

/-- Per-obstacle VA-slot weight in the interval-gap model (`2` for standard `≤ g.maxVmaBytes`
    mappings, `4` for `.gib2` triple `≤ 3 * g.slotBytes` mappings, `6` for `.mib64` medium
    `≤ 2 ^ 28 + 2 ^ 17` mappings, and `10` for `.mib64` large `≤ 2 ^ 29 + 2 ^ 17` mappings). -/
@[expose] def vaObsSlotCost (g : VaGranularity) (sz : Nat) : Nat :=
  match g with
  | .mib64 =>
    if sz ≤ g.maxVmaBytes then 2
    else if sz ≤ VaGranularity.mib64MedMaxVmaBytes then 6
    else 10
  | _      => if sz ≤ g.maxVmaBytes then 2 else 4

theorem vaObsSlotCost_eq_two_of_le (g : VaGranularity) {sz : Nat} (hle : sz ≤ g.maxVmaBytes) :
    vaObsSlotCost g sz = 2 := by
  cases g <;> simp [vaObsSlotCost, hle]

theorem vaObsSlotCost_ge_two (g : VaGranularity) (sz : Nat) :
    2 ≤ vaObsSlotCost g sz := by
  cases g with
  | mib64 =>
    dsimp only [vaObsSlotCost]
    split
    · omega
    · split <;> omega
  | gib64 | gib2 | gib1 | mib512 | mib256 => dsimp only [vaObsSlotCost]; split <;> omega

theorem vaObsSlotCost_mono (g : VaGranularity) {a b : Nat} (hab : a ≤ b) :
    vaObsSlotCost g a ≤ vaObsSlotCost g b := by
  cases g with
  | mib64 =>
    dsimp only [vaObsSlotCost, VaGranularity.maxVmaBytes, VaGranularity.mib64MedMaxVmaBytes]
    by_cases ha1 : a ≤ 2 ^ 26 <;> by_cases ha2 : a ≤ 2 ^ 28 + 2 ^ 17 <;>
      by_cases hb1 : b ≤ 2 ^ 26 <;> by_cases hb2 : b ≤ 2 ^ 28 + 2 ^ 17 <;>
      simp [ha1, ha2, hb1, hb2] <;> omega
  | gib64 | gib2 | gib1 | mib512 | mib256 =>
    dsimp only [vaObsSlotCost]; split <;> split <;> omega

theorem vaObsSlotCost_eq_vmaTokenSlotCost (g : VaGranularity) {sz : Nat}
    (hle : sz ≤ g.maxLargeVmaBytes) :
    vaObsSlotCost g sz = vmaTokenSlotCost g sz := by
  cases g with
  | mib64 => rfl
  | gib64 | gib2 | gib1 | mib512 | mib256 =>
    exact vaObsSlotCost_eq_two_of_le _ hle

/-- Unital idempotent min-bound camera (`op none y = y`, `op x none = x`,
    `op (some a) (some b) = some (Nat.min a b)`, `unit = none`, `core x = x`, always valid), used
    for persistent store-exclusive failure bounds (`exclBound` / `exclFuel`). -/
@[ext]
structure ExclBound where
  bound : Option Nat := none
  deriving DecidableEq, Repr, Inhabited, BEq

namespace ExclBound

instance : Iris.COFE ExclBound := Iris.COFE.ofDiscrete ExclBound
instance : Iris.OFE.Discrete ExclBound := ⟨fun h => h⟩
instance (x : ExclBound) : Iris.OFE.DiscreteE x := ⟨fun h => h⟩

@[expose] def opOpt : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (Nat.min a b)

instance : Iris.CMRA ExclBound :=
  Iris.CMRA.ofDiscreteTotal
    (fun x => x)
    (fun a b => ⟨opOpt a.bound b.bound⟩)
    (fun _ => True)
    (by
      intro x y z; ext
      rcases x with ⟨_ | a⟩ <;> rcases y with ⟨_ | b⟩ <;> rcases z with ⟨_ | c⟩ <;>
        simp [opOpt, Nat.min_assoc])
    (by
      intro x y; ext
      rcases x with ⟨_ | a⟩ <;> rcases y with ⟨_ | b⟩ <;>
        simp [opOpt, Nat.min_comm])
    (by
      intro x; ext
      rcases x with ⟨_ | a⟩ <;> simp [opOpt])
    (fun _ => rfl)
    (fun _ _ h => h)
    (fun _ y => ⟨y, rfl⟩)

instance : Iris.IsTotal ExclBound where
  total x := ⟨x, rfl⟩

instance : Iris.ORA.Discrete ExclBound where
  discrete_valid h := h

instance : Iris.UCMRA ExclBound := Iris.UORA.ofUCMRAData {
  unit := ⟨none⟩
  unit_valid := trivial
  unit_left_id := by intro x; rcases x with ⟨_ | a⟩ <;> rfl
  pcore_unit := rfl
}

@[simp] theorem unit_eq : (Iris.UORA.unit : ExclBound) = ⟨none⟩ := rfl

@[simp] theorem core_eq (x : ExclBound) : Iris.ORA.core x = x := rfl

instance (x : ExclBound) : Iris.ORA.CoreId x where
  core_id := rfl

end ExclBound

/-! ## Authoritative `Nat → Option (List (BitVec 8))` Ghost Map View -/

instance instCMRADiscreteGenMap {β : Type} [Iris.CMRA β] [Iris.ORA.Discrete β] :
    Iris.ORA.Discrete (Iris.GenMap β) where
  discrete_0 {_ _} h := Iris.GenMap.ext (Iris.OFE.Discrete.discrete_0 h)
  discrete_valid h k := Iris.ORA.Discrete.discrete_valid (h k)
  discrete_ord h k := Iris.ORA.Discrete.discrete_ord (h k)

abbrev NatMapAuthCarrier := DiscreteVal (Nat → Option (List (BitVec 8)))
abbrev NatMapFragElem := Iris.DFrac × Iris.Agree (DiscreteVal (List (BitVec 8)))
abbrev NatMapFragUR := Iris.GenMap NatMapFragElem

/-- View relation for authoritative `Nat ↦ List (BitVec 8)` ghost maps with discardable
    per-key fragments. -/
@[expose] def NatMapViewRel : Iris.ViewRel NatMapAuthCarrier NatMapFragUR :=
  fun _ a f =>
    ∀ k x, f.car k = some x →
      ✓ x.1 ∧ ∃ v, x.2 = Iris.toAgree ⟨v⟩ ∧ a.val k = some v

instance instIsViewRelNatMap : Iris.IsViewRel NatMapViewRel :=
  Iris.IsViewRel.ofMonoInc
    (mono := fun {n1 a1 b1 n2 a2 b2} hrel ha hb _ k x hx => by
      have ha_eq : a1 = a2 := ha
      subst ha_eq
      rcases hb with ⟨bf, hbf⟩
      have hcar : b1.car k = (b2 • bf).car k := by
        have hd := hbf k
        exact Iris.OFE.Discrete.discrete_0 (hd.le (Nat.zero_le n2))
      have hlookup : (b2.car k) • (bf.car k) = b1.car k := hcar.symm
      cases hbfk : bf.car k with
      | none =>
        rw [hx, hbfk] at hlookup
        exact hrel k x hlookup.symm
      | some z =>
        rw [hx, hbfk] at hlookup
        change some (x • z) = b1.car k at hlookup
        obtain ⟨hdq, v, hag, hmap⟩ := hrel k (x • z) hlookup.symm
        refine ⟨Iris.ORA.valid_op_left hdq, v, ?_, hmap⟩
        exact agree_eq_of_op_eq_toAgree hag)
    (rel_validN := fun n _ b hrel k => by
      cases hbk : b.car k with
      | none => trivial
      | some x =>
        obtain ⟨hdq, v, hag, _⟩ := hrel k x hbk
        refine ⟨hdq.validN, ?_⟩
        rw [hag]
        exact Iris.Agree.toAgree_validN)
    (rel_unit := fun _ => ⟨⟨fun _ => none⟩, fun _ _ h => nomatch h⟩)

instance instIsViewRelDiscreteNatMap : Iris.IsViewRelDiscrete NatMapViewRel where
  discrete _ _ _ h := h

/-! ## Dynamic Ghost Heap (`GhostSchemaRaw`, `GhostUR`) -/

/-- Internal ghost-camera schema selector. -/
inductive GhostSchemaRaw where
  | exclNat
  | exclBytes
  | agreeBytes
  | dfracNat
  | dfracBytes
  | authNatMap
  deriving DecidableEq, Repr, Inhabited

/-- Per-slot camera for each `GhostSchemaRaw`. -/
abbrev GhostSlotCMRA : GhostSchemaRaw → Type
  | .exclNat    => Iris.Excl (DiscreteVal Nat)
  | .exclBytes  => Iris.Excl (DiscreteVal (List (BitVec 8)))
  | .agreeBytes => Iris.Agree (DiscreteVal (List (BitVec 8)))
  | .dfracNat   => Iris.DFrac × Iris.Agree (DiscreteVal Nat)
  | .dfracBytes => Iris.DFrac × Iris.Agree (DiscreteVal (List (BitVec 8)))
  | .authNatMap => Iris.View NatMapViewRel

instance instCMRAGhostSlot (s : GhostSchemaRaw) : Iris.CMRA (GhostSlotCMRA s) := by
  cases s <;> infer_instance

instance instCMRADiscreteGhostSlot (s : GhostSchemaRaw) : Iris.ORA.Discrete (GhostSlotCMRA s) := by
  cases s <;> infer_instance

/-- Dynamic ghost heap mapping each schema `s` and ghost name `γ : Nat` to an optional slot. -/
abbrev GhostUR : Type := (s : GhostSchemaRaw) → Iris.GenMap (GhostSlotCMRA s)

/-- Build a single-slot `GhostUR` element at `(s, γ)`. -/
@[expose] def ghostSingleton (s : GhostSchemaRaw) (γ : Nat) (x : GhostSlotCMRA s) : GhostUR :=
  Iris.discreteFunSingleton s (Iris.GenMap.singleton γ x)

/-! ## Byte-Granular Memory Cells & Optional Slot View Relations -/

/-- Exclusive non-readable byte classification in `DataCellUR`:
    - `.uninit`: uninitialized writable byte (`Perm.rw`, `!isLazyFree`, arbitrary contents),
    - `.protNone`: mapped `PROT_NONE` guard/reservation byte (`Perm.protNone`, `!isLazyFree`),
    - `.lazyFree`: writable `MADV_FREE` byte (`Perm.rw`, `isLazyFree` unconstrained; reading fails
      closed until overwritten by a store, `MADV_DONTNEED`, or `MAP_FIXED` `mmap`). -/
inductive DataExclTag where
  | uninit
  | protNone
  | lazyFree
  deriving DecidableEq, Repr, Inhabited

/-- Per-byte data memory cell:
    - `.inl (.excl ⟨.uninit⟩)`: uninitialized writable byte (`s.mem.perm a = some .rw`,
      `!s.mem.isLazyFree a`, arbitrary byte),
    - `.inl (.excl ⟨.protNone⟩)`: mapped `PROT_NONE` guard byte (`s.mem.perm a = some .protNone`,
      `!s.mem.isLazyFree a`),
    - `.inl (.excl ⟨.lazyFree⟩)`: writable `MADV_FREE` byte (`s.mem.perm a = some .rw`,
      `s.mem.isLazyFree a` unconstrained),
    - `.inr (dq, toAgree ⟨b⟩)`: initialized byte `b` with `!s.mem.isLazyFree a`, writable `.rw`
      when `dq` owns a positive fraction and readable (`(s.mem.perm a).r = true`) when discarded. -/
abbrev DataCellUR : Type :=
  Iris.Csum (Iris.Excl (DiscreteVal DataExclTag)) (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 8)))

/-- Per-byte executable code cell (`s.mem.perm a = some .rx`, `!s.mem.isLazyFree a`, `read8 = b`). -/
abbrev CodeCellUR : Type :=
  Iris.Agree (DiscreteVal (BitVec 8))

/-- Count of closed (`none`) file-descriptor slots in `[3, 1024)` (`FsState.maxOpenFds = 1024`). -/
@[expose] def freeDynamicFds (fs : FsState) : Nat :=
  (List.range (FsState.maxOpenFds - 3)).countP fun i =>
    fs.fds (BitVec.ofNat 64 (i + 3)) == none

/-- Standard input descriptor at `fd = 0` at byte offset `pos`. -/
@[expose] def stdioStdinFd (pos : Nat) : FdEntry :=
  { path := "", accMode := .rdonly, append := false, cloexec := false, offset := pos, kind := .stdio }

/-- Standard output/error descriptor (`fd = 1` or `fd = 2`). -/
@[expose] def stdioOutFd : FdEntry :=
  { path := "", accMode := .wronly, append := false, cloexec := false, offset := 0, kind := .stdio }

/-- Per-byte tie between `DataCellUR` and `AsmCore.Memory` at address `a`. -/
@[expose] def DataCellRel (m : Memory) (a : BitVec 64) (c : DataCellUR) : Prop :=
  match c with
  | .inl (.excl ⟨.uninit⟩) =>
    m.perm a = some Perm.rw ∧ m.isLazyFree a = false
  | .inl (.excl ⟨.protNone⟩) =>
    m.perm a = some Perm.protNone ∧ m.isLazyFree a = false
  | .inl (.excl ⟨.lazyFree⟩) =>
    m.perm a = some Perm.rw
  | .inl .invalid =>
    False
  | .invalid =>
    False
  | .inr (dq, ag) =>
    ✓ dq ∧
    ∃ b : BitVec 8,
      ag = Iris.toAgree ⟨b⟩ ∧
      m.isLazyFree a = false ∧
      m.read8 a = b ∧
      match dq with
      | .discard => (m.perm a).r = true
      | .own _ | .ownDiscard _ => m.perm a = some Perm.rw

theorem dataCellRel_valid {m : Memory} {a : BitVec 64} {c : DataCellUR}
    (h : DataCellRel m a c) : ✓ c := by
  rcases c with (_ | _) | ⟨dq, ag⟩ | _
  · trivial
  · exact h.elim
  · obtain ⟨hdq, b, rfl, _⟩ := h
    exact ⟨hdq, Iris.Agree.toAgree_valid⟩
  · exact h.elim

theorem dataCellRel_mono_left {m : Memory} {a : BitVec 64} {c1 c2 : DataCellUR}
    (h : DataCellRel m a (c1 • c2)) : DataCellRel m a c1 := by
  rcases c1 with (⟨⟨_ | _ | _⟩⟩ | _) | ⟨dq1, ag1⟩ | _ <;>
    rcases c2 with (⟨⟨_ | _ | _⟩⟩ | _) | ⟨dq2, ag2⟩ | _
  all_goals try exact False.elim h
  obtain ⟨hdq, b, hag, hnlf, hr8, hperm⟩ := h
  have hdq1 : ✓ dq1 := Iris.ORA.valid_op_left hdq
  have hag1 : ag1 = Iris.toAgree ⟨b⟩ := agree_eq_of_op_eq_toAgree hag
  refine ⟨hdq1, b, hag1, hnlf, hr8, ?_⟩
  cases dq1 with
  | discard =>
    cases dq2 with
    | discard => exact hperm
    | own _ | ownDiscard _ =>
      change m.perm a = some Perm.rw at hperm
      rw [hperm]; rfl
  | own _ | ownDiscard _ =>
    cases dq2 <;> exact hperm

/-- Optional exclusive slot predicate. -/
@[expose] def ExclOptRel {α : Type} (P : α → Prop) (o : Option (Iris.Excl (DiscreteVal α))) : Prop :=
  match o with
  | none => True
  | some (.excl ⟨v⟩) => P v
  | some .invalid => False

/-- Optional discardable-fraction + agreement slot predicate. -/
@[expose] def DfracAgreeOptRel {α : Type} (target : α)
    (o : Option (Iris.DFrac × Iris.Agree (DiscreteVal α))) : Prop :=
  match o with
  | none => True
  | some (dq, ag) => ✓ dq ∧ ag = Iris.toAgree ⟨target⟩

/-! ## Concrete Ghost Camera Updates (`GhostSchemaRaw`) -/

theorem excl_update {α : Type} (v v' : α) :
    (Iris.Excl.excl (DiscreteVal.mk v)) ~~> (Iris.Excl.excl (DiscreteVal.mk v')) := by
  intro n mz h
  cases mz with
  | none => trivial
  | some z => cases z <;> exact False.elim h

theorem dfrac_agree_persist_update {α : Type} (dq : Iris.DFrac) (v : α) :
    ((dq, Iris.toAgree (DiscreteVal.mk v)) : Iris.DFrac × Iris.Agree (DiscreteVal α)) ~~>
      (Iris.DFrac.discard, Iris.toAgree (DiscreteVal.mk v)) := by
  intro n mz h
  cases mz with
  | none => exact ⟨Iris.DFrac.valid_discard.validN, Iris.Agree.toAgree_validN⟩
  | some p =>
    rcases p with ⟨dq2, ag2⟩
    exact ⟨Iris.DFrac.update_discard n (some dq2) h.1, h.2⟩

theorem dfrac_agree_own_one_update {α : Type} (v v' : α) :
    ((Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk v)) :
      Iris.DFrac × Iris.Agree (DiscreteVal α)) ~~>
      (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk v')) := by
  intro n mz h
  cases mz with
  | none => exact ⟨Iris.DFrac.valid_own_one.validN, Iris.Agree.toAgree_validN⟩
  | some p =>
    rcases p with ⟨dq2, _⟩
    exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dq2 (Iris.ORA.validN_of_le (Nat.zero_le n) h.1))

theorem natMap_auth_empty_valid :
    ✓ (●V (DiscreteVal.mk (fun _ : Nat => (none : Option (List (BitVec 8))))) :
        Iris.View NatMapViewRel) := by
  refine ⟨Iris.DFrac.valid_own_one, fun _ => ⟨⟨fun _ => none⟩, .rfl, ?_⟩⟩
  intro _ _ h
  cases h

theorem natMap_insert_update (m : Nat → Option (List (BitVec 8))) (k : Nat)
    (v : List (BitVec 8)) (hfresh : m k = none) :
    (●V (DiscreteVal.mk m) : Iris.View NatMapViewRel) ~~>
      Iris.ORA.op
        (●V (DiscreteVal.mk (fun k' => if k' = k then some v else m k')) : Iris.View NatMapViewRel)
        (◯V (Iris.GenMap.singleton k (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk v)))) := by
  have hunit : (●V (DiscreteVal.mk m) : Iris.View NatMapViewRel) =
      Iris.ORA.op (●V (DiscreteVal.mk m)) (◯V (Iris.UORA.unit : NatMapFragUR)) := by
    rfl
  rw [hunit]
  refine Iris.View.auth_one_op_frag_update (R := NatMapViewRel) fun _ bf hrel k' x hx => ?_
  have hbfk : bf.car k = none := by
    cases hc : bf.car k with
    | none => rfl
    | some y =>
      have hl : ((Iris.UORA.unit : NatMapFragUR) • bf).car k = some y := by
        rw [Iris.UORA.unit_left_id]; exact hc
      obtain ⟨_, v0, _, hm0⟩ := hrel k y hl
      change m k = some v0 at hm0
      rw [hfresh] at hm0
      cases hm0
  change (((Iris.GenMap.singleton k (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk v))).car k') •
    (bf.car k')) = some x at hx
  by_cases heq : k = k'
  · subst heq
    rw [Iris.GenMap.singleton_map_in, hbfk] at hx
    injection hx with hx_eq
    subst hx_eq
    exact ⟨Iris.DFrac.valid_own_one, v, rfl, by simp⟩
  · have hne : k' ≠ k := Ne.symm heq
    rw [Iris.GenMap.singleton_map_none hne] at hx
    have hl : ((Iris.UORA.unit : NatMapFragUR) • bf).car k' = some x := by
      rw [Iris.UORA.unit_left_id]
      cases hbfk' : bf.car k' with
      | none => rw [hbfk'] at hx; cases hx
      | some y => rw [hbfk'] at hx; exact hx
    obtain ⟨hdq, v0, hag, hm0⟩ := hrel k' x hl
    change m k' = some v0 at hm0
    exact ⟨hdq, v0, hag, by simp [hne, hm0]⟩

theorem natMap_update_key (m : Nat → Option (List (BitVec 8))) (k : Nat)
    (v v' : List (BitVec 8)) :
    Iris.ORA.op (●V (DiscreteVal.mk m) : Iris.View NatMapViewRel)
      (◯V (Iris.GenMap.singleton k (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk v)))) ~~>
      Iris.ORA.op
        (●V (DiscreteVal.mk (fun k' => if k' = k then some v' else m k')) : Iris.View NatMapViewRel)
        (◯V (Iris.GenMap.singleton k (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk v')))) := by
  refine Iris.View.auth_one_op_frag_update (R := NatMapViewRel) fun _ bf hrel k' x hx => ?_
  have hbfk : bf.car k = none := by
    cases hc : bf.car k with
    | none => rfl
    | some p2 =>
      rcases p2 with ⟨dq2, ag2⟩
      have hl : ((Iris.GenMap.singleton k (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk v))) • bf).car k =
          some (Iris.DFrac.own 1 • dq2, Iris.ORA.op (Iris.toAgree (DiscreteVal.mk v)) ag2) := by
        change (Iris.GenMap.singleton k (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk v))).car k •
          bf.car k = _
        rw [Iris.GenMap.singleton_map_in, hc]; rfl
      obtain ⟨hdq, _⟩ := hrel k _ hl
      exact False.elim (Iris.DFrac.own_whole_exclusive.exclusive0_l dq2 hdq.validN)
  change (((Iris.GenMap.singleton k (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk v'))).car k') •
    (bf.car k')) = some x at hx
  by_cases heq : k = k'
  · subst heq
    rw [Iris.GenMap.singleton_map_in, hbfk] at hx
    injection hx with hx_eq
    subst hx_eq
    exact ⟨Iris.DFrac.valid_own_one, v', rfl, by simp⟩
  · have hne : k' ≠ k := Ne.symm heq
    rw [Iris.GenMap.singleton_map_none hne] at hx
    have hl : ((Iris.GenMap.singleton k (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk v))) • bf).car k' =
        some x := by
      change (Iris.GenMap.singleton k (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk v))).car k' •
        bf.car k' = some x
      rw [Iris.GenMap.singleton_map_none hne]
      exact hx
    obtain ⟨hdq, v0, hag, hm0⟩ := hrel k' x hl
    change m k' = some v0 at hm0
    exact ⟨hdq, v0, hag, by simp [hne, hm0]⟩

theorem natMap_lookup_validN_zero {dqa dqf : Iris.DFrac}
    {m : Nat → Option (List (BitVec 8))} {k : Nat} {v : List (BitVec 8)}
    (hv : ✓{0} (Iris.ORA.op (Iris.View.Auth dqa (DiscreteVal.mk m) : Iris.View NatMapViewRel)
      (◯V (Iris.GenMap.singleton k (dqf, Iris.toAgree (DiscreteVal.mk v)))))) :
    m k = some v := by
  obtain ⟨_, a', ha', hrel⟩ := hv
  have hm_eq : (⟨m⟩ : NatMapAuthCarrier) = a' := Iris.toAgree.inj ha'
  subst hm_eq
  have hl : ((Iris.UORA.unit : NatMapFragUR) •
      Iris.GenMap.singleton k (dqf, Iris.toAgree (DiscreteVal.mk v))).car k =
      some (dqf, Iris.toAgree (DiscreteVal.mk v)) := by
    rw [Iris.UORA.unit_left_id, Iris.GenMap.singleton_map_in]
  obtain ⟨_, v', hv', hmk⟩ := hrel k _ hl
  have hveq : (⟨v⟩ : DiscreteVal (List (BitVec 8))) = ⟨v'⟩ :=
    Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) hv')
  cases hveq
  exact hmk

theorem natMap_frag_persist_update (k : Nat) (dq : Iris.DFrac) (v : List (BitVec 8)) :
    (◯V (Iris.GenMap.singleton k (dq, Iris.toAgree (DiscreteVal.mk v))) : Iris.View NatMapViewRel) ~~>
      ◯V (Iris.GenMap.singleton k (Iris.DFrac.discard, Iris.toAgree (DiscreteVal.mk v))) := by
  refine Iris.View.frag_update fun a _ bf hrel k' x hx => ?_
  change (((Iris.GenMap.singleton k (Iris.DFrac.discard, Iris.toAgree (DiscreteVal.mk v))).car k') •
    (bf.car k')) = some x at hx
  by_cases heq : k = k'
  · subst heq
    rw [Iris.GenMap.singleton_map_in] at hx
    cases hbfk : bf.car k with
    | none =>
      rw [hbfk] at hx
      injection hx with hx_eq
      subst hx_eq
      have hl : ((Iris.GenMap.singleton k (dq, Iris.toAgree (DiscreteVal.mk v))) • bf).car k =
          some (dq, Iris.toAgree (DiscreteVal.mk v)) := by
        change (Iris.GenMap.singleton k (dq, Iris.toAgree (DiscreteVal.mk v))).car k •
          bf.car k = _
        rw [Iris.GenMap.singleton_map_in, hbfk]; rfl
      obtain ⟨_, v0, hag, hm0⟩ := hrel k _ hl
      exact ⟨Iris.DFrac.valid_discard, v0, hag, hm0⟩
    | some p2 =>
      rcases p2 with ⟨dq2, ag2⟩
      rw [hbfk] at hx
      injection hx with hx_eq
      subst hx_eq
      have hl : ((Iris.GenMap.singleton k (dq, Iris.toAgree (DiscreteVal.mk v))) • bf).car k =
          some (dq • dq2, Iris.ORA.op (Iris.toAgree (DiscreteVal.mk v)) ag2) := by
        change (Iris.GenMap.singleton k (dq, Iris.toAgree (DiscreteVal.mk v))).car k •
          bf.car k = _
        rw [Iris.GenMap.singleton_map_in, hbfk]; rfl
      obtain ⟨hdq_op, v0, hag, hm0⟩ := hrel k _ hl
      have hdq' : ✓ (Iris.DFrac.discard • dq2) :=
        Iris.ORA.Discrete.discrete_valid (Iris.DFrac.update_discard 0 (some dq2) hdq_op.validN)
      exact ⟨hdq', v0, hag, hm0⟩
  · have hne : k' ≠ k := Ne.symm heq
    rw [Iris.GenMap.singleton_map_none hne] at hx
    have hl : ((Iris.GenMap.singleton k (dq, Iris.toAgree (DiscreteVal.mk v))) • bf).car k' =
        some x := by
      change (Iris.GenMap.singleton k (dq, Iris.toAgree (DiscreteVal.mk v))).car k' •
        bf.car k' = some x
      rw [Iris.GenMap.singleton_map_none hne]
      exact hx
    exact hrel k' x hl

end AtomSep
