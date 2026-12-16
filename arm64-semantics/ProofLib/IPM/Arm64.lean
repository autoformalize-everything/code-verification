/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic.Core
public import ProofLib.Logic.SepProp
public import ProofLib.Logic.World
public import ProofLib.Sep.Arm64
public import ProofLib.IPM.CorePkg
public import ProofLib.IPM.WorldBridgeCore
public meta import Lean
public meta import ProofLib.IPM.CorePkg
public meta import ProofLib.IPM.WorldBridgeCore

/-!
# AArch64 `AtomSep.SepProp` IPM Registration, `WpAt`, & Concrete Instances (`ProofLib.IPM.Arm64`)

- **Layer / Role**: Untrusted AArch64 IPM backend (`Role::Proof`, `0` TCB edits).
- **Purpose**: Instantiates the global `IpmLogic AtomSep.SepProp`, specializes the generic
  weakest-precondition and world-memory bridge from `ProofLib.IPM.WorldBridgeCore` to
  `AtomSep.SepProp` (`WpAt`, `reaches_iff_wpAt`, `EnvsEntails.*`), exposes concrete
  discrimination-tree wrapper instances, and registers `atomSepIpmOps` via
  `AtomSep.IPM.Engine.registerIpmOps`.
-/

public section

set_option autoImplicit false

namespace AtomSep.IPM

open Arm64 Arm64.Process AtomSep

/-- `IpmLogic` instance for sealed AArch64 `AtomSep.SepProp`. -/
@[reducible, default_instance low] instance instIpmLogicAtomSep : IpmLogic AtomSep.SepProp where
  Entails := AtomSep.Entails
  emp := AtomSep.emp
  pure := AtomSep.pure
  sepConj := AtomSep.sepConj
  sepImp := AtomSep.sepImp
  sepAnd := AtomSep.sepAnd
  sepOr := AtomSep.sepOr
  pers := AtomSep.pers
  bupd := AtomSep.bupd
  sepExistsT := fun Φ => AtomSep.sepExists Φ
  sepForallT := fun Φ => AtomSep.sepForall Φ
  Persistent := AtomSep.SepPersistent
  ptsTo := AtomSep.ptsTo
  ptsToUninit := AtomSep.ptsToUninit
  entails_refl := AtomSep.Entails.refl
  entails_trans := AtomSep.Entails.trans
  entails_antisymm := AtomSep.Entails.antisymm
  sepConj_assoc := AtomSep.sepConj_assoc
  sepConj_comm := AtomSep.sepConj_comm
  emp_sepConj := AtomSep.emp_sepConj
  sepConj_mono := AtomSep.sepConj_mono
  sepConj_elim_left := AtomSep.sepConj_elim_left
  pure_true := AtomSep.pure_true
  pure_intro := AtomSep.pure_intro
  pure_elim := AtomSep.pure_elim
  pure_sepConj_elim_left := AtomSep.pure_sepConj_elim_left
  pure_sepConj_intro_left := AtomSep.pure_sepConj_intro_left
  assert_pure_left := AtomSep.assert_pure_left
  sepImp_intro := AtomSep.sepImp_intro
  sepImp_elim := AtomSep.sepImp_elim
  sepAnd_intro := AtomSep.sepAnd_intro
  sepAnd_elim_left := AtomSep.sepAnd_elim_left
  sepAnd_elim_right := AtomSep.sepAnd_elim_right
  sepOr_intro_left := AtomSep.sepOr_intro_left
  sepOr_intro_right := AtomSep.sepOr_intro_right
  sepOr_elim := AtomSep.sepOr_elim
  sepOr_sepConj_left := AtomSep.sepOr_sepConj_left
  sepOr_sepConj_right := AtomSep.sepOr_sepConj_right
  sepExistsT_intro := fun Φ x => AtomSep.sepExists_intro Φ x
  sepExistsT_elim := fun h => AtomSep.sepExists_elim h
  sepExistsT_sepConj_left := fun Φ Q => AtomSep.sepExists_sepConj_left Φ Q
  sepForallT_intro := fun h => AtomSep.sepForall_intro h
  sepForallT_elim := fun Φ x => AtomSep.sepForall_elim Φ x
  pers_elim := AtomSep.pers_elim
  pers_mono := AtomSep.pers_mono
  pers_idem := AtomSep.pers_idem
  pers_emp := AtomSep.pers_emp
  pers_pure := AtomSep.pers_pure
  pers_sepConj := AtomSep.pers_sepConj
  pers_dup_box := AtomSep.pers_dup_box
  pers_eq_self := fun P h => @AtomSep.pers_eq_self P h
  persistent_of_pers_eq := fun _ h => ⟨AtomSep.Entails.of_eq h.symm⟩
  bupd_intro := AtomSep.bupd_intro
  bupd_mono := AtomSep.bupd_mono
  bupd_idemp := fun P => AtomSep.Entails.of_eq (AtomSep.bupd_trans P)
  bupd_frame_r := AtomSep.bupd_frame_r
  bupd_sepConj := AtomSep.bupd_sepConj
  ptsTo_nil := AtomSep.ptsTo_nil
  ptsTo_append := AtomSep.ptsTo_append
  ptsTo_length_le := AtomSep.ptsTo_length_le
  ptsToUninit_zero := AtomSep.ptsToUninit_zero
  ptsToUninit_add := AtomSep.ptsToUninit_add
  ptsToUninit_length_le := AtomSep.ptsToUninit_length_le
  vaLimit := Arm64.USER_VA_LIMIT
  vaLimit_lt := by decide
  ptsTo_va_bound := AtomSep.ptsTo_va_bound
  ptsToUninit_va_bound := AtomSep.ptsToUninit_va_bound
  ptsTo_uninit_of_full := AtomSep.ptsTo_uninit_of_full
  ptsTo_persist := AtomSep.ptsTo_persist
  ptsTo_discarded_pers := fun addr bs => by infer_instance

instance instElimBupdBupdAtomSep (Q : AtomSep.SepProp) : ElimBupd (|==> Q) where
  elim_bupd := Entails.of_eq (bupd_trans Q)

instance instElimBupdExecAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    ElimBupd (ExecAt onExit pc) where
  elim_bupd := ExecAt.bupd

instance instElimBupdSepImpAtomSep (P Q : AtomSep.SepProp) [ElimBupd Q] : ElimBupd (P -∗ Q) :=
  instElimBupdSepImp (Prop_ := AtomSep.SepProp) P Q

instance instElimBupdSepForall {α : Sort _} (Φ : α → AtomSep.SepProp) [∀ x, ElimBupd (Φ x)] :
    ElimBupd (∀ₛ x, Φ x) :=
  elimBupd_sepForallG AtomSep.sepForall (fun h => AtomSep.sepForall_intro h)
    AtomSep.sepForall_elim Φ

instance instElimUninitExecAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    ElimUninit (ExecAt onExit pc) where
  elim_uninit addr len _ h := ExecAt.materialize_uninit addr len h

instance instElimUninitSepImpAtomSep (A Q : AtomSep.SepProp) [ElimUninit Q] : ElimUninit (A -∗ Q) :=
  instElimUninitSepImp (Prop_ := AtomSep.SepProp) A Q

instance instElimModalBupdAtomSep (P Q : AtomSep.SepProp) [ElimBupd Q] :
    ElimModal (|==> P) P Q :=
  instElimModalBupd (Prop_ := AtomSep.SepProp) P Q

instance (priority := low) instCombineSepAsDefaultAtomSep (P1 P2 : AtomSep.SepProp) :
    CombineSepAs P1 P2 (P1 ∗ P2) where
  combine_sep_as := Entails.rfl

/-- First-class `AtomSep.SepProp`-valued machine weakest precondition equivalent to `AtomSep.Reaches`. -/
@[expose] def WpAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (post : BitVec 64 → AtomSep.SepProp) : AtomSep.SepProp :=
  (∀ₛ pc', post pc' -∗ ExecAt onExit pc') -∗ ExecAt onExit pc

instance instElimBupdWpAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (post : BitVec 64 → AtomSep.SepProp) : ElimBupd (WpAt onExit pc post) :=
  instElimBupdWpAtG (Prop_ := AtomSep.SepProp) (ExecAt onExit) pc post

instance instElimUninitWpAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (post : BitVec 64 → AtomSep.SepProp) : ElimUninit (WpAt onExit pc post) :=
  instElimUninitWpAtG (Prop_ := AtomSep.SepProp) (ExecAt onExit) pc post

/-- Exact equivalence between `AtomSep.Reaches` and `P ⊢ WpAt onExit pc post`. -/
theorem reaches_iff_wpAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : AtomSep.SepProp} {post : BitVec 64 → AtomSep.SepProp} :
    Reaches onExit pc P post ↔ (P ⊢ WpAt onExit pc post) :=
  reaches_iff_wpAtG (Prop_ := AtomSep.SepProp) Reaches.iff_execAt

theorem reaches_of_wpAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : AtomSep.SepProp} {post : BitVec 64 → AtomSep.SepProp}
    (h : P ⊢ WpAt onExit pc post) : Reaches onExit pc P post :=
  reaches_of_wpAtG (Prop_ := AtomSep.SepProp) Reaches.iff_execAt h

theorem wpAt_of_reaches {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : AtomSep.SepProp} {post : BitVec 64 → AtomSep.SepProp}
    (h : Reaches onExit pc P post) : P ⊢ WpAt onExit pc post :=
  wpAtG_of_reaches (Prop_ := AtomSep.SepProp) Reaches.iff_execAt h

theorem wpAt_mono {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {post1 post2 : BitVec 64 → AtomSep.SepProp}
    (hpost : ∀ pc', post1 pc' ⊢ post2 pc') :
    WpAt onExit pc post1 ⊢ WpAt onExit pc post2 :=
  wpAtG_mono (Prop_ := AtomSep.SepProp) hpost

theorem wpAt_wand {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {post1 post2 : BitVec 64 → AtomSep.SepProp} :
    (WpAt onExit pc post1 ∗ (∀ₛ pc', post1 pc' -∗ post2 pc')) ⊢ WpAt onExit pc post2 :=
  wpAtG_wand (Prop_ := AtomSep.SepProp)

theorem wpAt_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {post : BitVec 64 → AtomSep.SepProp} (R : AtomSep.SepProp) :
    (WpAt onExit pc post ∗ R) ⊢ WpAt onExit pc (fun pc' => post pc' ∗ R) :=
  wpAtG_frame (Prop_ := AtomSep.SepProp) R

theorem wpAt_bind {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {post1 post2 : BitVec 64 → AtomSep.SepProp} :
    (WpAt onExit pc post1 ∗ (∀ₛ pc', post1 pc' -∗ WpAt onExit pc' post2)) ⊢
      WpAt onExit pc post2 :=
  wpAtG_bind (Prop_ := AtomSep.SepProp)

theorem wpAt_refl {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (post : BitVec 64 → AtomSep.SepProp) :
    post pc ⊢ WpAt onExit pc post :=
  wpAtG_refl (Prop_ := AtomSep.SepProp) post

/-- Concrete AArch64 `AtomSep.SepProp` discrimination-tree wrapper for `instElimModalPtsToUninit`. -/
instance instElimModalPtsToUninitAtomSep (addr : BitVec 64) (len : Nat) (Q : SepProp) [ElimUninit Q] :
    ElimModal (ptsToUninit addr len)
      (∃ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ ∗ ptsTo addr .full bs) Q :=
  instElimModalPtsToUninit (Prop_ := SepProp) addr len Q

instance instCombinePtsToUninitCarbon (addr : BitVec 64) (m n : Nat) :
    CombineSepAs (ptsToUninit addr m) (ptsToUninit (addr + BitVec.ofNat 64 m) n)
      (ptsToUninit addr (m + n)) :=
  instCombinePtsToUninit (Prop_ := SepProp) addr m n

instance instCombinePtsToCarbon (addr : BitVec 64) (dq : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    CombineSepAs (ptsTo addr dq bs1) (ptsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2)
      (ptsTo addr dq (bs1 ++ bs2)) :=
  instCombinePtsTo (Prop_ := SepProp) addr dq bs1 bs2

namespace EnvsEntails

/-! ### `AtomSep.SepProp` Specializations (Zero-Friction Backwards Compatibility) -/

theorem start_reaches {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : AtomSep.SepProp} {post : BitVec 64 → AtomSep.SepProp} (name : String)
    (h : EnvsEntails .empty (.leaf name P) (WpAt onExit pc post)) :
    Reaches onExit pc P post :=
  start_reachesG (Prop_ := AtomSep.SepProp) Reaches.iff_execAt name h

theorem forall_intro {α : Sort _} {Δp Δs : Env AtomSep.SepProp} {Φ : α → AtomSep.SepProp}
    (h : ∀ x, EnvsEntails Δp Δs (Φ x)) : EnvsEntails Δp Δs (∀ₛ x, Φ x) :=
  forall_introG AtomSep.sepForall (fun h' => AtomSep.sepForall_intro h') h

theorem exists_intro {α : Sort _} {Δp Δs : Env AtomSep.SepProp} {Φ : α → AtomSep.SepProp} (x : α)
    (h : EnvsEntails Δp Δs (Φ x)) : EnvsEntails Δp Δs (∃ₛ x, Φ x) :=
  exists_introG AtomSep.sepExists AtomSep.sepExists_intro x h

theorem wand_intro_pers (name : String) {Δp Δs : Env AtomSep.SepProp} {P Q : AtomSep.SepProp}
    [hp : SepPersistent P]
    (h : EnvsEntails (Env.mkNode Δp (.leaf name P)) Δs Q) :
    EnvsEntails Δp Δs (P -∗ Q) :=
  wand_intro_persG name hp h

theorem elim_spatial_exists {α : Sort _} (name : String) {Δp Δs Δs' : Env AtomSep.SepProp}
    {Φ : α → AtomSep.SepProp} {Q : AtomSep.SepProp}
    (hpull : Δs.interp = (∃ₛ x, Φ x) ∗ Δs'.interp)
    (h : ∀ x, EnvsEntails Δp (Env.mkNode Δs' (.leaf name (Φ x))) Q) :
    EnvsEntails Δp Δs Q :=
  elim_spatial_existsG AtomSep.sepExists (fun h' => AtomSep.sepExists_elim h')
    AtomSep.sepExists_sepConj_left name hpull h

theorem elim_spatial_persistent (name : String) {Δp Δs Δs' : Env AtomSep.SepProp}
    {P Q : AtomSep.SepProp} [hp : SepPersistent P]
    (hpull : Δs.interp = P ∗ Δs'.interp)
    (h : EnvsEntails (Env.mkNode Δp (.leaf name P)) Δs' Q) :
    EnvsEntails Δp Δs Q :=
  elim_spatial_persistentG name hp hpull h

theorem elim_spatial_forall {α : Sort _} (name : String) {Δp Δs Δs' : Env AtomSep.SepProp}
    {Φ : α → AtomSep.SepProp} {Q : AtomSep.SepProp}
    (hpull : Δs.interp = (∀ₛ x, Φ x) ∗ Δs'.interp) (x : α)
    (h : EnvsEntails Δp (Env.mkNode Δs' (.leaf name (Φ x))) Q) :
    EnvsEntails Δp Δs Q :=
  elim_spatial_forallG AtomSep.sepForall AtomSep.sepForall_elim name hpull x h

theorem copy_pers_forall {α : Sort _} (name : String) {Δp Δp' Δs : Env AtomSep.SepProp}
    {Φ : α → AtomSep.SepProp} {Q : AtomSep.SepProp}
    (hpull : Δp.interp = (∀ₛ x, Φ x) ∗ Δp'.interp) (x : α)
    (h : EnvsEntails (Env.mkNode Δp (.leaf name (Φ x))) Δs Q) :
    EnvsEntails Δp Δs Q :=
  copy_pers_forallG AtomSep.sepForall AtomSep.sepForall_elim name hpull x h

/-- Focus a sub-slice `[off, off + len)` out of `AtomSep.ptsTo base .full bs`. -/
theorem ptsTo_focus_wand {base : BitVec 64} {bs : List (BitVec 8)} {off len endOff : Nat}
    (hend : off + len = endOff) (hbound : off + len ≤ bs.length) :
    ptsTo base .full bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len) ∗
      (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = len⌝ -∗
        ptsTo (base + BitVec.ofNat 64 off) .full bs' -∗
        ptsTo base .full (bs.take off ++ bs' ++ bs.drop endOff)) :=
  ptsTo_focus_wandG (Prop_ := AtomSep.SepProp) hend hbound

/-- Offset-0 specialized version of `ptsTo_focus_wand`. -/
theorem ptsTo_focus_zero_wand {base : BitVec 64} {bs : List (BitVec 8)} {len : Nat}
    (hbound : len ≤ bs.length) :
    ptsTo base .full bs ⊢
      ptsTo base .full (bs.take len) ∗
      (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = len⌝ -∗
        ptsTo base .full bs' -∗
        ptsTo base .full (bs' ++ bs.drop len)) :=
  ptsTo_focus_zero_wandG (Prop_ := AtomSep.SepProp) hbound

/-- Read-only / polymorphic-`Dfrac` sub-slice focusing for `AtomSep.ptsTo`. -/
theorem ptsTo_focus_ro_wand {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off len : Nat} (hbound : off + len ≤ bs.length) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
      (ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) -∗ ptsTo base dq bs) :=
  ptsTo_focus_ro_wandG (Prop_ := AtomSep.SepProp) hbound

/-- Offset-0 specialized read-only slice focusing for `AtomSep.ptsTo`. -/
theorem ptsTo_focus_ro_zero_wand {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {len : Nat} (hbound : len ≤ bs.length) :
    ptsTo base dq bs ⊢
      ptsTo base dq (bs.take len) ∗
      (ptsTo base dq (bs.take len) -∗ ptsTo base dq bs) :=
  ptsTo_focus_ro_zero_wandG (Prop_ := AtomSep.SepProp) hbound

/-- Single-byte read-only focusing exposing `[bs[off]]` directly. -/
theorem ptsTo_focus_byte_ro {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} (hlt : off < bs.length) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) dq [bs[off]] ∗
      (ptsTo (base + BitVec.ofNat 64 off) dq [bs[off]] -∗ ptsTo base dq bs) :=
  ptsTo_focus_byte_roG (Prop_ := AtomSep.SepProp) hlt

/-- Single-byte read-write focusing exposing `[bs[off]]` directly and restoring `bs.set off b`. -/
theorem ptsTo_focus_byte_rw {base : BitVec 64} {bs : List (BitVec 8)}
    {off : Nat} (hlt : off < bs.length) :
    ptsTo base .full bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) .full [bs[off]] ∗
      (∀ₛ b : BitVec 8,
        ptsTo (base + BitVec.ofNat 64 off) .full [b] -∗
        ptsTo base .full (bs.set off b)) :=
  ptsTo_focus_byte_rwG (Prop_ := AtomSep.SepProp) hlt

/-- Offset-0 single-byte read-only focusing exposing `[bs[0]]` directly at `base`. -/
theorem ptsTo_focus_byte_ro_zero {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlt : 0 < bs.length) :
    ptsTo base dq bs ⊢
      ptsTo base dq [bs[0]] ∗ (ptsTo base dq [bs[0]] -∗ ptsTo base dq bs) :=
  ptsTo_focus_byte_ro_zeroG (Prop_ := AtomSep.SepProp) hlt

/-- Offset-0 single-byte read-write focusing exposing `[bs[0]]` directly at `base`. -/
theorem ptsTo_focus_byte_rw_zero {base : BitVec 64} {bs : List (BitVec 8)}
    (hlt : 0 < bs.length) :
    ptsTo base .full bs ⊢
      ptsTo base .full [bs[0]] ∗
      (∀ₛ b : BitVec 8, ptsTo base .full [b] -∗ ptsTo base .full (bs.set 0 b)) :=
  ptsTo_focus_byte_rw_zeroG (Prop_ := AtomSep.SepProp) hlt

/-- Split a non-empty `AtomSep.ptsTo addr dq (b :: rest)` into its head byte and tail buffer. -/
theorem ptsTo_cons_eq (addr : BitVec 64) (dq : Dfrac) (b : BitVec 8) (rest : List (BitVec 8))
    (hlen : rest.length + 1 ≤ 2 ^ 64) :
    ptsTo addr dq (b :: rest) = ptsTo addr dq [b] ∗ ptsTo (addr + 1#64) dq rest :=
  ptsTo_cons_eqG (Prop_ := AtomSep.SepProp) addr dq b rest hlen

/-- Persistent/read-only sub-slice projection (drops the restoration wand). -/
theorem ptsTo_focus_ro_pers {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off len : Nat} (hbound : off + len ≤ bs.length) :
    ptsTo base dq bs ⊢ ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) :=
  ptsTo_focus_ro_persG (Prop_ := AtomSep.SepProp) hbound

/-- Offset-0 persistent/read-only sub-slice projection (drops the restoration wand). -/
theorem ptsTo_focus_ro_zero_pers {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {len : Nat} (hbound : len ≤ bs.length) :
    ptsTo base dq bs ⊢ ptsTo base dq (bs.take len) :=
  ptsTo_focus_ro_zero_persG (Prop_ := AtomSep.SepProp) hbound

instance instHasPersAndSepAtomSep : HasPersAndSep AtomSep.SepProp where
  pers_and_eq_sepConj := fun P Q => AtomSep.pers_and_eq_sepConj (□ P) Q

/-- AArch64-concrete wrapper for `elim_spatial_borrow_persG`. -/
theorem elim_spatial_borrow_pers (name : String) {Δp Δs Δs' : Env AtomSep.SepProp}
    {P R Q : AtomSep.SepProp} [hp : SepPersistent R]
    (hpull : Δs.interp = P ∗ Δs'.interp) (he : P ⊢ R)
    (h : EnvsEntails (Env.mkNode Δp (.leaf name R)) Δs Q) :
    EnvsEntails Δp Δs Q :=
  elim_spatial_borrow_persG name hp hpull he h

/-- Focus an uninitialized sub-slice `[off, off + len)` out of `ptsToUninit base cap`,
    yielding `ptsToUninit (base + off) len` and a restoration wand back to `ptsToUninit base cap`. -/
theorem ptsToUninit_focus_wand {base : BitVec 64} {cap off len : Nat}
    (hbound : off + len ≤ cap) :
    ptsToUninit base cap ⊢
      ptsToUninit (base + BitVec.ofNat 64 off) len ∗
      (ptsToUninit (base + BitVec.ofNat 64 off) len -∗ ptsToUninit base cap) :=
  ptsToUninit_focus_wandG (Prop_ := AtomSep.SepProp) hbound

/-- Offset-0 specialized version of `ptsToUninit_focus_wand` avoiding `+ 0#64` noise. -/
theorem ptsToUninit_focus_zero_wand {base : BitVec 64} {cap len : Nat}
    (hbound : len ≤ cap) :
    ptsToUninit base cap ⊢
      ptsToUninit base len ∗
      (ptsToUninit base len -∗ ptsToUninit base cap) :=
  ptsToUninit_focus_zero_wandG (Prop_ := AtomSep.SepProp) hbound

/-- Reclaim exclusive `ptsToU8 addr .full v` into `ptsToUninit addr 1` via `|==>`. -/
theorem ptsToU8_uninit_of_full (addr : BitVec 64) (v : BitVec 8) :
    ptsToU8 addr .full v ⊢ |==> ptsToUninit addr 1 :=
  ptsToU8_uninit_of_fullG (Prop_ := AtomSep.SepProp) addr v

/-- Reclaim exclusive `ptsToU16 addr .full v` into `ptsToUninit addr 2` via `|==>`. -/
theorem ptsToU16_uninit_of_full (addr : BitVec 64) (v : BitVec 16) :
    ptsToU16 addr .full v ⊢ |==> ptsToUninit addr 2 :=
  ptsToU16_uninit_of_fullG (Prop_ := AtomSep.SepProp) addr v

/-- Reclaim exclusive `ptsToU32 addr .full v` into `ptsToUninit addr 4` via `|==>`. -/
theorem ptsToU32_uninit_of_full (addr : BitVec 64) (v : BitVec 32) :
    ptsToU32 addr .full v ⊢ |==> ptsToUninit addr 4 :=
  ptsToU32_uninit_of_fullG (Prop_ := AtomSep.SepProp) addr v

/-- Reclaim exclusive `ptsToU64 addr .full v` into `ptsToUninit addr 8` via `|==>`. -/
theorem ptsToU64_uninit_of_full (addr : BitVec 64) (v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 :=
  ptsToU64_uninit_of_fullG (Prop_ := AtomSep.SepProp) addr v

/-- Reclaim exclusive `ptsToU128 addr .full v` into `ptsToUninit addr 16` via `|==>`. -/
theorem ptsToU128_uninit_of_full (addr : BitVec 64) (v : BitVec 128) :
    ptsToU128 addr .full v ⊢ |==> ptsToUninit addr 16 :=
  ptsToU128_uninit_of_fullG (Prop_ := AtomSep.SepProp) addr v

/-- Merge two adjacent `ptsToUninit` ranges into `ptsToUninit a1 outCap`, automatically deriving
    `outCap ≤ 2 ^ 64` from `ptsToUninit_length_le` / `ptsToUninit_va_bound`. -/
theorem ptsToUninit_merge_entails {a1 a2 : BitVec 64} {n1 n2 outCap : Nat}
    (haddr : a1 + BitVec.ofNat 64 n1 = a2) (hsum : n1 + n2 = outCap) :
    (ptsToUninit a1 n1 ∗ ptsToUninit a2 n2) ⊢ ptsToUninit a1 outCap :=
  ptsToUninit_merge_entailsG (Prop_ := AtomSep.SepProp) haddr hsum

/-- Merge two adjacent spatial `ptsToUninit` hypotheses in `Δs` into one `ptsToUninit a1 outCap` leaf. -/
theorem merge_spatial_uninit (name : String) {Δp Δs Δs1 Δs2 : Env AtomSep.SepProp}
    {a1 a2 : BitVec 64} {n1 n2 outCap : Nat} {Q : AtomSep.SepProp}
    (hpull1 : Δs.interp = ptsToUninit a1 n1 ∗ Δs1.interp)
    (hpull2 : Δs1.interp = ptsToUninit a2 n2 ∗ Δs2.interp)
    (haddr : a1 + BitVec.ofNat 64 n1 = a2) (hsum : n1 + n2 = outCap)
    (h : EnvsEntails Δp (Env.mkNode Δs2 (.leaf name (ptsToUninit a1 outCap))) Q) :
    EnvsEntails Δp Δs Q :=
  merge_spatial_uninitG (Prop_ := AtomSep.SepProp) name hpull1 hpull2 haddr hsum h

end EnvsEntails

end AtomSep.IPM

end

public meta section

namespace AtomSep.IPM.Engine

open Lean Meta AtomSep.IPM

/-- Built-in `IpmOpsNames` descriptor for `AtomSep.SepProp`. -/
def atomSepIpmOps : IpmOpsNames :=
  ({
    propTy            := ``AtomSep.SepProp
    ipmInst           := ``AtomSep.IPM.instIpmLogicAtomSep
    entails           := ``AtomSep.Entails
    entailsRefl       := ``AtomSep.Entails.refl
    entailsTrans      := ``AtomSep.Entails.trans
    entailsOfEq       := ``AtomSep.Entails.of_eq
    affineElim        := ``AtomSep.affine_elim
    emp               := ``AtomSep.emp
    pure              := ``AtomSep.pure
    sepConj           := ``AtomSep.sepConj
    sepImp            := ``AtomSep.sepImp
    sepImpMono        := ``AtomSep.sepImp_mono
    sepAnd            := ``AtomSep.sepAnd
    sepOr             := ``AtomSep.sepOr
    pers              := ``AtomSep.pers
    bupd              := ``AtomSep.bupd
    persistentClass   := ``AtomSep.SepPersistent
    ptsTo             := ``AtomSep.ptsTo
    ptsToUninit       := ``AtomSep.ptsToUninit
    sepExists         := ``AtomSep.sepExists
    sepExistsElim     := ``AtomSep.sepExists_elim
    sepExistsIntro    := ``AtomSep.sepExists_intro
    sepExistsSepConjL := ``AtomSep.sepExists_sepConj_left
    sepForall         := ``AtomSep.sepForall
    sepForallIntro    := ``AtomSep.sepForall_intro
    sepForallElim     := ``AtomSep.sepForall_elim
    persEmpSimp       := ``AtomSep.pers_emp
    persSepConjSimp   := ``AtomSep.pers_sepConj
    empSepConjSimp    := ``AtomSep.emp_sepConj
    sepConjEmpSimp    := ``AtomSep.sepConj_emp
  } : IpmOpsNames)
    |>.withReaches ``AtomSep.Reaches ``EnvsEntails.start_reaches
    |>.withFocusLemmas
      ``EnvsEntails.ptsTo_focus_wand
      ``EnvsEntails.ptsTo_focus_zero_wand
      ``EnvsEntails.ptsTo_focus_ro_wand
      ``EnvsEntails.ptsTo_focus_ro_zero_wand
      ``EnvsEntails.ptsTo_focus_ro_pers
      ``EnvsEntails.ptsTo_focus_ro_zero_pers

run_meta registerIpmOps atomSepIpmOps

/-- Synthesize `AtomSep.SepPersistent P` if available. -/
def trySynthPersistent? (p : Expr) : MetaM (Option Expr) :=
  trySynthPersistentOps? atomSepIpmOps p

/-- Synthesize `ElimBupd Q` if available (AtomSep default). -/
def trySynthElimBupd? (q : Expr) : MetaM (Option Expr) :=
  trySynthElimBupdOps? atomSepIpmOps q

/-- Synthesize `ElimUninit Q` if available (AtomSep default). -/
def trySynthElimUninit? (q : Expr) : MetaM (Option Expr) :=
  trySynthElimUninitOps? atomSepIpmOps q

end AtomSep.IPM.Engine

namespace AtomSep.IPM.CoreOps

open Lean Meta AtomSep.IPM AtomSep.IPM.Engine

/-- Synthesize `ElimModal P ?P' Q` for `AtomSep.SepProp`, returning `(P', inst)`. -/
def trySynthElimModal? (p q : Expr) : MetaM (Option (Expr × Expr)) :=
  trySynthElimModalOps? atomSepIpmOps p q

/-- Synthesize `CombineSepAs P1 P2 ?Q` for `AtomSep.SepProp`, returning `(Q, inst)`. -/
def trySynthCombineSepAs? (p1 p2 : Expr) : MetaM (Option (Expr × Expr)) :=
  trySynthCombineSepAsOps? atomSepIpmOps p1 p2

end AtomSep.IPM.CoreOps

end
