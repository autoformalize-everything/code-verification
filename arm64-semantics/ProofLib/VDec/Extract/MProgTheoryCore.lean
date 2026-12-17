/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.MonadicSoundW
public import ProofLib.Pure.Bytes
import ProofLib.BV.Addr

/-!
# Architecture-Neutral High-Level `MProgOkW` Theory (`VDec.Extract.MProgTheoryCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Architecture-neutral core of `VDec.Extract.MProgTheory` (zero `AtomSep`/`SepProp`
  imports): provides sub-resource consequence/update/pure/existential rules, `ptsTo` reclamation,
  `RWRegion` & stack-alloca push/pop/permutation/unpacking rules, `hpre`-first exact `ptsTo` /
  `ptsToUninit` load & store combinators, sub-slice `ptsTo` loads (`readMem`, `readMem16`,
  `readMem32`, `readMemN`) and stores (`writeMem`) with zero `2^64` proof obligations, and
  read-only (`ro`) region `base + off` loads for any `W : VDecWorld`.
-/

set_option autoImplicit false

public section

namespace VDec.Extract

open AsmCore AtomSep VDec.IR

/-! ## 0. Missing `MProg` Bind `@[simp]` Law -/

/-- `MProg.loadN` binds directly into `MProg.readMemN`. -/
@[simp] theorem MProg.bind_loadN {β : Type} (addr : BitVec 64) (len : Nat)
    (f : List (BitVec 8) → MProg β) :
    (MProg.loadN addr len >>= f) = .readMemN addr len f := rfl

/-! ## Private `VDecWorld` BI, `ptsTo`, `ptsToUninit`, & `regionsOwnW` Helpers -/

private theorem mprogOkW_bupd_pre {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P P' : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    (hpre : W.Entails P (W.bupd P'))
    (hok : MProgOkW W callees ro tailPost p rw P' Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  MProgOkCoreW.bupd
    (W.entails_trans
      (W.sepConj_mono_right (rwRegionsOwnW W rw)
        (W.entails_trans (W.sepConj_mono_right (regionsOwnW W ro) hpre)
          (W.bupd_frame_l (regionsOwnW W ro) P')))
      (W.bupd_frame_l (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P')))
    hok

private theorem mprogOkW_conseq_pre {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P P' : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    (hpre : W.Entails P P')
    (hok : MProgOkW W callees ro tailPost p rw P' Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  mprogOkW_bupd_pre (W.entails_trans hpre (W.bupd_intro _)) hok

private theorem mprogOkW_assert_pure {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P : W.Prop_}
    {Q : α → List RWRegion → W.Prop_} {φ : Prop}
    (hφ : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P)) (W.pure φ))
    (hk : φ → MProgOkW W callees ro tailPost p rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim := by
  have hmove : W.sepConj (W.pure φ)
      (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P)) =
      W.sepConj (rwRegionsOwnW W rw)
        (W.sepConj (regionsOwnW W ro) (W.sepConj (W.pure φ) P)) := by
    rw [W.sepConj_left_comm (W.pure φ) (rwRegionsOwnW W rw),
        W.sepConj_left_comm (W.pure φ) (regionsOwnW W ro)]
  exact MProgOkCoreW.bupd
    (W.entails_trans (W.assert_pure_left hφ) (W.entails_trans (W.entails_of_eq hmove) (W.bupd_intro _)))
    (MProgOkCoreW.pure_left hk)

private theorem mprogOkW_pull_pure_keep {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P : W.Prop_}
    {Q : α → List RWRegion → W.Prop_} {φ : Prop}
    (hφ : W.Entails P (W.pure φ))
    (hk : φ → MProgOkW W callees ro tailPost p rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  mprogOkW_conseq_pre (W.assert_pure_left hφ) (MProgOkCoreW.pure_left hk)

/-- Focus a sub-slice `[off, off + patch.length)` out of `W.ptsTo base .full bs` and restore
    the updated `W.ptsTo base .full (AtomSep.Pure.writeSlice bs off patch)` after overwriting. -/
theorem _root_.VDec.IR.VDecWorld.ptsTo_focus_write (W : VDecWorld) {base addr : BitVec 64}
    {bs patch : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + patch.length ≤ bs.length) :
    ∃ R : W.Prop_,
      W.Entails (W.ptsTo base .full bs)
        (W.sepConj (W.ptsTo addr .full (AtomSep.Pure.readSlice bs off patch.length)) R) ∧
      W.Entails (W.sepConj (W.ptsTo addr .full patch) R)
        (W.ptsTo base .full (AtomSep.Pure.writeSlice bs off patch)) := by
  let pre := bs.take off
  let mid := AtomSep.Pure.readSlice bs off patch.length
  let suf := bs.drop (off + patch.length)
  have hsplit : bs = pre ++ mid ++ suf := AtomSep.Pure.split_slice_three hbnd
  have hpreLen : pre.length = off := List.length_take_of_le (by omega)
  have hmidLen : mid.length = patch.length := AtomSep.Pure.readSlice_length hbnd
  have hsufLen : suf.length = bs.length - (off + patch.length) := List.length_drop
  let R := W.sepConj (W.pure (bs.length ≤ 2 ^ 64))
    (W.sepConj (W.ptsTo base .full pre)
      (W.ptsTo (base + BitVec.ofNat 64 (off + patch.length)) .full suf))
  refine ⟨R, ?_, ?_⟩
  · refine W.entails_trans (W.assert_pure_left (W.ptsTo_length_le base .full bs)) ?_
    refine W.pure_sepConj_elim_left fun h64 => ?_
    have hlen1 : (pre ++ mid).length + suf.length ≤ 2 ^ 64 := by
      rw [List.length_append]; omega
    have hlen2 : pre.length + mid.length ≤ 2 ^ 64 := by omega
    have hpremidLen : (pre ++ mid).length = off + patch.length := by
      rw [List.length_append, hpreLen, hmidLen]
    have h1 : W.ptsTo base .full bs = W.ptsTo base .full ((pre ++ mid) ++ suf) :=
      congrArg (W.ptsTo base .full) hsplit
    rw [h1, W.ptsTo_append hlen1, hpremidLen, W.ptsTo_append hlen2, hpreLen, ← haddr,
      W.sepConj_assoc, W.sepConj_left_comm]
    exact W.sepConj_mono_right _ (W.pure_sepConj_intro_left h64 W.entails_refl)
  · dsimp only [R]
    rw [W.sepConj_left_comm]
    refine W.pure_sepConj_elim_left fun h64 => ?_
    have hlen1 : (pre ++ patch).length + suf.length ≤ 2 ^ 64 := by
      rw [List.length_append]; omega
    have hlen2 : pre.length + patch.length ≤ 2 ^ 64 := by omega
    have hprepatchLen : (pre ++ patch).length = off + patch.length := by
      rw [List.length_append, hpreLen]
    have hws : AtomSep.Pure.writeSlice bs off patch = (pre ++ patch) ++ suf := by
      simp only [AtomSep.Pure.writeSlice, pre, suf, List.append_assoc]
    rw [hws, W.ptsTo_append hlen1, hprepatchLen, W.ptsTo_append hlen2, hpreLen, ← haddr,
      W.sepConj_assoc, W.sepConj_left_comm]
    exact W.entails_refl

/-- Split `W.ptsToUninit base n` at byte offset `off ≤ n` without requiring `n ≤ 2^64`. -/
theorem _root_.VDec.IR.VDecWorld.ptsToUninit_split_step (W : VDecWorld) {base next : BitVec 64}
    {n off rem : Nat}
    (hle : off ≤ n)
    (hrem : n - off = rem)
    (hnext : base + BitVec.ofNat 64 off = next) :
    W.Entails (W.ptsToUninit base n)
      (W.sepConj (W.ptsToUninit base off) (W.ptsToUninit next rem)) := by
  refine W.entails_trans (W.assert_pure_left (W.ptsToUninit_length_le base n)) ?_
  refine W.pure_sepConj_elim_left fun h64 => ?_
  have hsum : off + rem = n := by omega
  have hsum64 : off + rem ≤ 2 ^ 64 := by omega
  rw [← hsum, W.ptsToUninit_add hsum64, hnext]
  exact W.entails_refl

/-- Merge two adjacent `W.ptsToUninit` ranges back into one when `n1 + n2 ≤ 2^64`. -/
theorem _root_.VDec.IR.VDecWorld.ptsToUninit_remerge_eq (W : VDecWorld) {base next : BitVec 64}
    {n1 n2 total : Nat}
    (h64 : total ≤ 2 ^ 64)
    (hnext : base + BitVec.ofNat 64 n1 = next)
    (hsum : n1 + n2 = total) :
    W.sepConj (W.ptsToUninit base n1) (W.ptsToUninit next n2) = W.ptsToUninit base total := by
  subst hsum; subst hnext
  exact (W.ptsToUninit_add h64).symm

/-- Focus any `(base, dq, bs) ∈ ro` out of `regionsOwnW W ro` and restore it unchanged. -/
theorem regionsOwnW_focus_mem (W : VDecWorld) {ro : List SepRegion}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hmem : (base, dq, bs) ∈ ro) :
    ∃ R : W.Prop_,
      W.Entails (regionsOwnW W ro) (W.sepConj (W.ptsTo base dq bs) R) ∧
      W.Entails (W.sepConj (W.ptsTo base dq bs) R) (regionsOwnW W ro) := by
  induction ro with
  | nil => cases hmem
  | cons hd rest ih =>
      rcases hd with ⟨b0, dq0, bs0⟩
      rcases List.mem_cons.mp hmem with heq | htail
      · cases heq
        exact ⟨regionsOwnW W rest, W.entails_refl, W.entails_refl⟩
      · obtain ⟨R, hfwd, hbwd⟩ := ih htail
        refine ⟨W.sepConj (W.ptsTo b0 dq0 bs0) R, ?_, ?_⟩
        · dsimp only [regionsOwnW]
          refine W.entails_trans (W.sepConj_mono_right _ hfwd) ?_
          rw [W.sepConj_left_comm]
          exact W.entails_refl
        · dsimp only [regionsOwnW]
          rw [W.sepConj_left_comm]
          exact W.sepConj_mono_right _ hbwd

/-! ## 1. Sub-resource Consequence, Pure/Existential Elimination (`VDecWorld`) -/

/-- Rewrite a sub-resource `A` inside `P` (`W.Entails P (W.sepConj A R)`) via a pure entailment
    `W.Entails A B`, preserving `rw`, `ro`, and frame `R`. -/
theorem MProgOkW.conseq_sub {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P A B R : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    (hpre : W.Entails P (W.sepConj A R))
    (hent : W.Entails A B)
    (hk : MProgOkW W callees ro tailPost p rw (W.sepConj B R) Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  mprogOkW_conseq_pre (W.entails_trans hpre (W.sepConj_mono_left R hent)) hk

/-- Rewrite a sub-resource `A` inside `P` via a basic update `W.Entails A (W.bupd B)`, preserving
    `rw`, `ro`, and frame `R`. -/
theorem MProgOkW.bupd_sub {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P A B R : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    (hpre : W.Entails P (W.sepConj A R))
    (hupd : W.Entails A (W.bupd B))
    (hk : MProgOkW W callees ro tailPost p rw (W.sepConj B R) Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  mprogOkW_bupd_pre
    (W.entails_trans hpre (W.entails_trans (W.sepConj_mono_left R hupd) (W.bupd_frame_r B R))) hk

/-- Eliminate an existential framed inside `P` (`W.Entails P (W.sepConj (W.sepExists Φ) R)`). -/
theorem MProgOkW.exists_sub {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α β : Type} {p : MProg α} {rw : List RWRegion} {P R : W.Prop_}
    {Φ : β → W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hpre : W.Entails P (W.sepConj (W.sepExists Φ) R))
    (hk : ∀ x : β, MProgOkW W callees ro tailPost p rw (W.sepConj (Φ x) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  mprogOkW_conseq_pre
    (W.entails_trans hpre (W.entails_of_eq (W.sepExists_sepConj_l Φ R)))
    (MProgOkCoreW.exists_left hk)

/-- Extract a pure fact framed inside `P` (`W.Entails P (W.sepConj (W.pure φ) R)`). -/
theorem MProgOkW.pull_pure {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {φ : Prop} {P R : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    (hpre : W.Entails P (W.sepConj (W.pure φ) R))
    (hk : φ → MProgOkW W callees ro tailPost p rw R Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  mprogOkW_conseq_pre hpre (MProgOkCoreW.pure_left hk)

/-- Eliminate a standalone pure precondition `W.pure φ`, leaving `W.emp`. -/
theorem MProgOkW.pure_single {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {φ : Prop}
    {Q : α → List RWRegion → W.Prop_}
    (h : φ → MProgOkW W callees ro tailPost p rw W.emp Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw (W.pure φ) Q tailReclaim :=
  mprogOkW_conseq_pre (W.entails_of_eq (W.sepConj_emp (W.pure φ)).symm)
    (MProgOkCoreW.pure_left h)

/-- Eliminate a standalone contradictory precondition `W.pure False`. -/
theorem MProgOkW.false_left {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion}
    {Q : α → List RWRegion → W.Prop_} :
    MProgOkW W callees ro tailPost p rw (W.pure False) Q tailReclaim :=
  MProgOkW.pure_single False.elim

/-- Equality-framed existential elimination (`P = W.sepConj (W.sepExists Φ) R`). -/
theorem MProgOkW.exists_sub_eq {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α β : Type} {p : MProg α} {rw : List RWRegion} {P R : W.Prop_}
    {Φ : β → W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hpre : P = W.sepConj (W.sepExists Φ) R)
    (hk : ∀ x : β, MProgOkW W callees ro tailPost p rw (W.sepConj (Φ x) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  MProgOkW.exists_sub (W.entails_of_eq hpre) hk

/-- Equality-framed pure extraction (`P = W.sepConj (W.pure φ) R`). -/
theorem MProgOkW.pure_sub_eq {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {φ : Prop} {P R : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    (hpre : P = W.sepConj (W.pure φ) R)
    (hk : φ → MProgOkW W callees ro tailPost p rw R Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  MProgOkW.pull_pure (W.entails_of_eq hpre) hk

/-! ## 2. Reclaiming `W.ptsTo` to `W.ptsToUninit` Inside `P` -/

/-- Reclaim exclusive initialized memory `W.ptsTo addr .full bs` inside `P` back into uninitialized
    memory `W.ptsToUninit addr n` via `W.ptsTo_uninit_of_full`. -/
theorem MProgOkW.reclaim_ptsTo {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P R : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (hpre : W.Entails P (W.sepConj (W.ptsTo addr .full bs) R))
    (hlen : bs.length = n := by simp)
    (hk : MProgOkW W callees ro tailPost p rw (W.sepConj (W.ptsToUninit addr n) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  MProgOkW.bupd_sub hpre (hlen ▸ W.ptsTo_uninit_of_full addr bs) hk

/-- Reclaim a 1-byte `W.ptsTo addr .full [b]` cell inside `P` to `W.ptsToUninit addr 1`. -/
theorem MProgOkW.reclaim_ptsTo_u8 {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P R : W.Prop_}
    {Q : α → List RWRegion → W.Prop_} {addr : BitVec 64} {b : BitVec 8}
    (hpre : W.Entails P (W.sepConj (W.ptsTo addr .full [b]) R))
    (hk : MProgOkW W callees ro tailPost p rw (W.sepConj (W.ptsToUninit addr 1) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  MProgOkW.reclaim_ptsTo hpre rfl hk

/-- Reclaim a 2-byte `W.ptsTo addr .full (AsmCore.leBytes16 v)` cell inside `P`. -/
theorem MProgOkW.reclaim_ptsTo_u16 {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P R : W.Prop_}
    {Q : α → List RWRegion → W.Prop_} {addr : BitVec 64} {v : BitVec 16}
    (hpre : W.Entails P (W.sepConj (W.ptsTo addr .full (AsmCore.leBytes16 v)) R))
    (hk : MProgOkW W callees ro tailPost p rw (W.sepConj (W.ptsToUninit addr 2) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  MProgOkW.reclaim_ptsTo hpre (by simp [AsmCore.leBytes16]) hk

/-- Reclaim a 4-byte `W.ptsTo addr .full (AsmCore.leBytes32 v)` cell inside `P`. -/
theorem MProgOkW.reclaim_ptsTo_u32 {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P R : W.Prop_}
    {Q : α → List RWRegion → W.Prop_} {addr : BitVec 64} {v : BitVec 32}
    (hpre : W.Entails P (W.sepConj (W.ptsTo addr .full (AsmCore.leBytes32 v)) R))
    (hk : MProgOkW W callees ro tailPost p rw (W.sepConj (W.ptsToUninit addr 4) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  MProgOkW.reclaim_ptsTo hpre (by simp [AsmCore.leBytes32]) hk

/-- Reclaim an 8-byte `W.ptsTo addr .full (AsmCore.leBytes64 v)` cell inside `P`. -/
theorem MProgOkW.reclaim_ptsTo_u64 {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P R : W.Prop_}
    {Q : α → List RWRegion → W.Prop_} {addr : BitVec 64} {v : BitVec 64}
    (hpre : W.Entails P (W.sepConj (W.ptsTo addr .full (AsmCore.leBytes64 v)) R))
    (hk : MProgOkW W callees ro tailPost p rw (W.sepConj (W.ptsToUninit addr 8) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  MProgOkW.reclaim_ptsTo hpre (by simp [AsmCore.leBytes64]) hk

/-- Reclaim a 16-byte `W.ptsTo addr .full (AsmCore.leBytes64 v1 ++ AsmCore.leBytes64 v2)` cell. -/
theorem MProgOkW.reclaim_ptsTo_pair64 {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P R : W.Prop_}
    {Q : α → List RWRegion → W.Prop_} {addr : BitVec 64} {v1 v2 : BitVec 64}
    (hpre : W.Entails P (W.sepConj (W.ptsTo addr .full (AsmCore.leBytes64 v1 ++ AsmCore.leBytes64 v2)) R))
    (hk : MProgOkW W callees ro tailPost p rw (W.sepConj (W.ptsToUninit addr 16) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim :=
  MProgOkW.reclaim_ptsTo hpre (by simp [AsmCore.leBytes64]) hk

/-! ## 3. `RWRegion` & Stack-Alloca Manipulation (`VDecWorld`) -/

/-- `rwRegionsOwnW W` is invariant under arbitrary list permutations of `rw`. -/
theorem rwRegionsOwnW_perm (W : VDecWorld) {rw1 rw2 : List RWRegion} (h : rw1.Perm rw2) :
    rwRegionsOwnW W rw1 = rwRegionsOwnW W rw2 := by
  induction h with
  | nil => rfl
  | cons x _ ih =>
      rcases x with ⟨base, obs⟩
      simp only [rwRegionsOwnW, ih]
  | swap x y l =>
      rcases x with ⟨b1, obs1⟩
      rcases y with ⟨b2, obs2⟩
      simp only [rwRegionsOwnW]
      exact W.sepConj_left_comm _ _ _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Permute the `rw : List RWRegion` list in an `MProgOkW` goal by any `List.Perm`. -/
theorem MProgOkW.rw_perm {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw1 rw2 : List RWRegion} {P : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    (hperm : rw1.Perm rw2)
    (hk : MProgOkW W callees ro tailPost p rw2 P Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw1 P Q tailReclaim :=
  MProgOkCoreW.bupd (rw' := rw2) (P' := P)
    (by rw [rwRegionsOwnW_perm W hperm]; exact W.bupd_intro _) hk

/-- Swap the leading two regions of `rw` in an `MProgOkW` goal. -/
theorem MProgOkW.rw_swap {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {a b : RWRegion} {rw : List RWRegion} {P : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    (hk : MProgOkW W callees ro tailPost p (b :: a :: rw) P Q tailReclaim) :
    MProgOkW W callees ro tailPost p (a :: b :: rw) P Q tailReclaim :=
  MProgOkW.rw_perm (List.Perm.swap b a rw) hk

private theorem sepConj_pull_third (W : VDecWorld) (A B C D : W.Prop_) :
    W.sepConj A (W.sepConj B (W.sepConj C D)) =
      W.sepConj C (W.sepConj A (W.sepConj B D)) := by
  rw [W.sepConj_left_comm B C D, W.sepConj_left_comm A C (W.sepConj B D)]

/-- Move an initialized `W.ptsTo addr .full bs` resource from `P` onto the front of `rw` as
    `RWRegion.init addr bs :: rw`. -/
theorem MProgOkW.push_rw_init {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {addr : BitVec 64} {bs : List (BitVec 8)}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hpre : W.Entails P (W.sepConj (W.ptsTo addr .full bs) R))
    (hk : MProgOkW W callees ro tailPost p (RWRegion.init addr bs :: rw) R Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim := by
  refine MProgOkCoreW.bupd (rw' := RWRegion.init addr bs :: rw) (P' := R) ?_ hk
  refine W.entails_trans ?_ (W.bupd_intro _)
  have h1 : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
      (W.sepConj (W.ptsTo addr .full bs)
        (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) R))) := by
    refine W.entails_trans (W.sepConj_mono_right _ (W.sepConj_mono_right _ hpre)) ?_
    rw [sepConj_pull_third]
    exact W.entails_refl
  have h2 : W.Entails
      (W.sepConj (W.ptsTo addr .full bs)
        (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) R)))
      (W.sepConj (rwBytesOwnW W addr (bs.map some))
        (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) R))) :=
    W.sepConj_mono_left _ (ptsTo_to_rwBytesOwnW W addr bs)
  refine W.entails_trans h1 (W.entails_trans h2 ?_)
  simp only [rwRegionsOwnW, RWRegion.init, W.sepConj_assoc]
  exact W.entails_refl

/-- Pop a leading initialized `RWRegion.init addr bs` from `rw` into
    `W.sepConj (W.ptsTo addr .full bs) P`. -/
theorem MProgOkW.pop_rw_init {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {addr : BitVec 64} {bs : List (BitVec 8)}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hk : MProgOkW W callees ro tailPost p rw (W.sepConj (W.ptsTo addr .full bs) P) Q tailReclaim) :
    MProgOkW W callees ro tailPost p (RWRegion.init addr bs :: rw) P Q tailReclaim := by
  refine MProgOkCoreW.bupd (rw' := rw) (P' := W.sepConj (W.ptsTo addr .full bs) P) ?_ hk
  refine W.entails_trans ?_ (W.bupd_intro _)
  simp only [rwRegionsOwnW, RWRegion.init]
  refine W.entails_trans
    (W.sepConj_mono_left _ (W.sepConj_mono_left _ (rwBytesOwnW_to_ptsTo W addr bs))) ?_
  rw [W.sepConj_assoc, ← sepConj_pull_third]
  exact W.entails_refl

/-- Move an uninitialized `W.ptsToUninit addr n` resource from `P` onto the front of `rw` as
    `RWRegion.uninit addr n :: rw`. -/
theorem MProgOkW.push_rw_uninit {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {addr : BitVec 64} {n : Nat}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hpre : W.Entails P (W.sepConj (W.ptsToUninit addr n) R))
    (hk : MProgOkW W callees ro tailPost p (RWRegion.uninit addr n :: rw) R Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim := by
  refine MProgOkCoreW.bupd (rw' := RWRegion.uninit addr n :: rw) (P' := R) ?_ hk
  refine W.entails_trans ?_ (W.bupd_intro _)
  have h1 : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
      (W.sepConj (W.ptsToUninit addr n)
        (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) R))) := by
    refine W.entails_trans (W.sepConj_mono_right _ (W.sepConj_mono_right _ hpre)) ?_
    rw [sepConj_pull_third]
    exact W.entails_refl
  have h2 : W.Entails
      (W.sepConj (W.ptsToUninit addr n)
        (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) R)))
      (W.sepConj (rwBytesOwnW W addr (List.replicate n none))
        (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) R))) :=
    W.sepConj_mono_left _ (ptsToUninit_to_rwBytesOwnW W addr n)
  refine W.entails_trans h1 (W.entails_trans h2 ?_)
  simp only [rwRegionsOwnW, RWRegion.uninit, W.sepConj_assoc]
  exact W.entails_refl

/-- Move a leading uninitialized stack alloca `(base, List.replicate n none)` out of `rw` into
    `W.sepConj (W.ptsToUninit base n) P`. -/
theorem MProgOkW.uninit_alloca_to_pre {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {base : BitVec 64} {n : Nat} {rw : List RWRegion}
    {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hok : MProgOkW W callees ro tailPost p rw (W.sepConj (W.ptsToUninit base n) P) Q tailReclaim) :
    MProgOkW W callees ro tailPost p ((base, List.replicate n none) :: rw) P Q tailReclaim := by
  refine MProgOkCoreW.bupd (rw' := rw) (P' := W.sepConj (W.ptsToUninit base n) P) ?_ hok
  refine W.entails_trans ?_ (W.bupd_intro _)
  simp only [rwRegionsOwnW]
  refine W.entails_trans
    (W.sepConj_mono_left _ (W.sepConj_mono_left _ (rwBytesOwnW_to_ptsToUninit_exact W base n))) ?_
  rw [W.sepConj_assoc, ← sepConj_pull_third]
  exact W.entails_refl

/-- Alias for `MProgOkW.uninit_alloca_to_pre`. -/
theorem MProgOkW.pop_rw_uninit {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {addr : BitVec 64} {n : Nat} {rw : List RWRegion}
    {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hk : MProgOkW W callees ro tailPost p rw (W.sepConj (W.ptsToUninit addr n) P) Q tailReclaim) :
    MProgOkW W callees ro tailPost p (RWRegion.uninit addr n :: rw) P Q tailReclaim :=
  MProgOkW.uninit_alloca_to_pre hk

/-- Move a leading uninitialized stack alloca out of `rw` into `W.emp`, avoiding a trailing `emp`. -/
theorem MProgOkW.uninit_alloca_to_pre_emp {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {base : BitVec 64} {n : Nat} {rw : List RWRegion}
    {Q : α → List RWRegion → W.Prop_}
    (hok : MProgOkW W callees ro tailPost p rw (W.ptsToUninit base n) Q tailReclaim) :
    MProgOkW W callees ro tailPost p ((base, List.replicate n none) :: rw) W.emp Q tailReclaim :=
  MProgOkW.uninit_alloca_to_pre (mprogOkW_conseq_pre (W.entails_of_eq (W.sepConj_emp _)) hok)

/-- Convert `rwRegionsOwnW W (allocasToRWRegions ab allocas idx)` directly into
    `allocasUninitW W ab allocas idx` (no `bupd` required). -/
theorem rwRegionsOwnW_allocasToRWRegions_to_allocasUninitW (W : VDecWorld)
    (ab : AllocaId → BitVec 64) :
    ∀ (allocas : List Nat) (idx : Nat),
      W.Entails (rwRegionsOwnW W (allocasToRWRegions ab allocas idx))
        (allocasUninitW W ab allocas idx)
  | [], _ => W.entails_refl
  | sz :: rest, idx =>
      W.sepConj_mono (rwBytesOwnW_to_ptsToUninit_exact W (ab idx) sz)
        (rwRegionsOwnW_allocasToRWRegions_to_allocasUninitW W ab rest (idx + 1))

/-- Unpack any prefix `allocasToRWRegions ab allocas idx` from `rw` directly into
    `W.sepConj (allocasUninitW W ab allocas idx) P`. -/
theorem MProgOkW.unpack_allocas {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {ab : AllocaId → BitVec 64} {allocas : List Nat} {idx : Nat}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hk : MProgOkW W callees ro tailPost p rw (W.sepConj (allocasUninitW W ab allocas idx) P) Q
      tailReclaim) :
    MProgOkW W callees ro tailPost p (allocasToRWRegions ab allocas idx ++ rw) P Q tailReclaim := by
  refine MProgOkCoreW.bupd (rw' := rw) (P' := W.sepConj (allocasUninitW W ab allocas idx) P) ?_ hk
  refine W.entails_trans ?_ (W.bupd_intro _)
  rw [rwRegionsOwnW_append]
  refine W.entails_trans
    (W.sepConj_mono_left _ (W.sepConj_mono_left _
      (rwRegionsOwnW_allocasToRWRegions_to_allocasUninitW W ab allocas idx))) ?_
  rw [W.sepConj_assoc, ← sepConj_pull_third]
  exact W.entails_refl

/-- Unpack a single stack alloca `allocasToRWRegions ab [sz] 0 ++ rw` directly into
    `W.sepConj (W.ptsToUninit (ab 0) sz) P`. -/
theorem MProgOkW.unpack_alloca1 {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {ab : AllocaId → BitVec 64} {sz : Nat}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hk : MProgOkW W callees ro tailPost p rw (W.sepConj (W.ptsToUninit (ab 0) sz) P) Q tailReclaim) :
    MProgOkW W callees ro tailPost p (allocasToRWRegions ab [sz] 0 ++ rw) P Q tailReclaim :=
  MProgOkW.unpack_allocas
    (mprogOkW_conseq_pre (by simp only [allocasUninitW, W.sepConj_emp]; exact W.entails_refl) hk)

/-- Unpack two stack allocas `allocasToRWRegions ab [sz0, sz1] 0 ++ rw` directly into
    `W.sepConj (W.ptsToUninit (ab 0) sz0) (W.sepConj (W.ptsToUninit (ab 1) sz1) P)`. -/
theorem MProgOkW.unpack_alloca2 {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {ab : AllocaId → BitVec 64} {sz0 sz1 : Nat}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hk : MProgOkW W callees ro tailPost p rw
      (W.sepConj (W.ptsToUninit (ab 0) sz0) (W.sepConj (W.ptsToUninit (ab 1) sz1) P)) Q
      tailReclaim) :
    MProgOkW W callees ro tailPost p (allocasToRWRegions ab [sz0, sz1] 0 ++ rw) P Q tailReclaim :=
  MProgOkW.unpack_allocas
    (mprogOkW_conseq_pre
      (by simp only [allocasUninitW, W.sepConj_emp, W.sepConj_assoc]; exact W.entails_refl) hk)

/-! ## 4. Exact `hpre`-First `ptsTo` / `ptsToUninit` Load & Store Combinators (`VDecWorld`) -/

/-- Step `MProg.readMem` from an exact-size `W.ptsTo addr dq bs` in `P`. -/
theorem MProgOkW.load_ptsTo {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr : BitVec 64} {w : MemWidth} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hpre : W.Entails P (W.sepConj (W.ptsTo addr dq bs) R))
    (hlen : bs.length = w.bytes := by simp)
    (hk : MProgOkW W callees ro tailPost (k bs) rw (W.sepConj (W.ptsTo addr dq bs) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem addr w k) rw P Q tailReclaim :=
  MProgOkCoreW.readMemPtsTo hlen hpre hk

/-- Step 16-byte `MProg.readMem16` from an exact-size `W.ptsTo addr dq bs` in `P`. -/
theorem MProgOkW.load16_ptsTo {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hpre : W.Entails P (W.sepConj (W.ptsTo addr dq bs) R))
    (hlen : bs.length = 16 := by simp)
    (hk : MProgOkW W callees ro tailPost (k bs) rw (W.sepConj (W.ptsTo addr dq bs) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem16 addr k) rw P Q tailReclaim :=
  MProgOkCoreW.readMem16PtsTo hlen hpre hk

/-- Step 32-byte `MProg.readMem32` from an exact-size `W.ptsTo addr dq bs` in `P`. -/
theorem MProgOkW.load32_ptsTo {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hpre : W.Entails P (W.sepConj (W.ptsTo addr dq bs) R))
    (hlen : bs.length = 32 := by simp)
    (hk : MProgOkW W callees ro tailPost (k bs) rw (W.sepConj (W.ptsTo addr dq bs) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem32 addr k) rw P Q tailReclaim :=
  MProgOkCoreW.readMem32PtsTo hlen hpre hk

/-- Step `len`-byte `MProg.readMemN` from an exact-size `W.ptsTo addr dq bs` in `P`. -/
theorem MProgOkW.loadN_ptsTo {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr : BitVec 64} {len : Nat} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hpre : W.Entails P (W.sepConj (W.ptsTo addr dq bs) R))
    (hlen : bs.length = len := by simp)
    (hk : MProgOkW W callees ro tailPost (k bs) rw (W.sepConj (W.ptsTo addr dq bs) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMemN addr len k) rw P Q tailReclaim :=
  MProgOkCoreW.readMemNPtsTo hlen hpre hk

/-- Step `MProg.writeMem` into an exact-size `W.ptsTo addr .full oldBs` in `P`. -/
theorem MProgOkW.store_ptsTo {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {oldBs : List (BitVec 8)}
    (hpre : W.Entails P (W.sepConj (W.ptsTo addr .full oldBs) R))
    (hlen : patch.length = oldBs.length := by simp)
    (hk : MProgOkW W callees ro tailPost k rw (W.sepConj (W.ptsTo addr .full patch) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim := by
  refine MProgOkW.push_rw_init hpre ?_
  have hw : writeRWRegions (RWRegion.init addr oldBs :: rw) addr patch =
      some (RWRegion.init addr patch :: rw) := by
    simp [writeRWRegions, RWRegion.init, writeOptSlice, hlen]
  exact MProgOkCoreW.writeMem hw (MProgOkW.pop_rw_init hk)

/-- Step `MProg.writeMem` into an exact-size `W.ptsToUninit addr n` in `P`. -/
theorem MProgOkW.store_ptsToUninit {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {n : Nat}
    (hpre : W.Entails P (W.sepConj (W.ptsToUninit addr n) R))
    (hlen : patch.length = n := by simp)
    (hk : MProgOkW W callees ro tailPost k rw (W.sepConj (W.ptsTo addr .full patch) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim := by
  refine MProgOkW.push_rw_uninit hpre ?_
  have hw : writeRWRegions (RWRegion.uninit addr n :: rw) addr patch =
      some (RWRegion.init addr patch :: rw) := by
    simp [writeRWRegions, RWRegion.uninit, RWRegion.init, writeOptSlice, hlen]
  exact MProgOkCoreW.writeMem hw (MProgOkW.pop_rw_init hk)

/-! ## 5. Sub-slice `ptsTo` Loads (`readMem`, `readMem16`, `readMem32`, `readMemN`) (`VDecWorld`) -/

/-- Read a `w`-byte slice at `addr = base + off` from `W.ptsTo base dq bs` in `P`. -/
theorem MProgOkW.readMem_ptsTo_slice_at {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {w : MemWidth} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + w.bytes ≤ bs.length)
    (hpre : W.Entails P (W.sepConj (W.ptsTo base dq bs) R))
    (hk : MProgOkW W callees ro tailPost
      (k (AtomSep.Pure.readSlice bs off w.bytes)) rw
      (W.sepConj (W.ptsTo base dq bs) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem addr w k) rw P Q tailReclaim := by
  obtain ⟨Rfoc, hfwd, hbwd⟩ := W.ptsTo_focus haddr hbnd
  have hlen : (AtomSep.Pure.readSlice bs off w.bytes).length = w.bytes :=
    AtomSep.Pure.readSlice_length hbnd
  refine MProgOkCoreW.readMemPtsTo (dq := dq) (bs := AtomSep.Pure.readSlice bs off w.bytes)
    (R := W.sepConj Rfoc R) hlen ?_ ?_
  · exact W.entails_trans hpre
      (W.entails_trans (W.sepConj_mono_left R hfwd) (W.entails_of_eq (W.sepConj_assoc _ _ _)))
  · refine mprogOkW_conseq_pre ?_ hk
    rw [← W.sepConj_assoc]
    exact W.sepConj_mono_left R hbwd

/-- Read a single byte at `addr = base + off` from `W.ptsTo base dq bs` in `P`. -/
theorem MProgOkW.readMem_ptsTo_byte_at {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hoff : off < bs.length)
    (hpre : W.Entails P (W.sepConj (W.ptsTo base dq bs) R))
    (hk : MProgOkW W callees ro tailPost (k [bs[off]'hoff]) rw
      (W.sepConj (W.ptsTo base dq bs) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem addr .B8 k) rw P Q tailReclaim := by
  have hslice : AtomSep.Pure.readSlice bs off 1 = [bs[off]'hoff] := by
    rw [AtomSep.Pure.readSlice, List.drop_eq_getElem_cons hoff]; rfl
  refine MProgOkW.readMem_ptsTo_slice_at haddr (by show off + 1 ≤ bs.length; omega) hpre ?_
  show MProgOkW W callees ro tailPost (k (AtomSep.Pure.readSlice bs off 1)) rw
    (W.sepConj (W.ptsTo base dq bs) R) Q tailReclaim
  rw [hslice]
  exact hk

/-- Equality-framed variant of `MProgOkW.readMem_ptsTo_slice_at`. -/
theorem MProgOkW.readMem_ptsTo_slice_at_eq {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {w : MemWidth} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + w.bytes ≤ bs.length)
    (heq : P = W.sepConj (W.ptsTo base dq bs) R)
    (hk : MProgOkW W callees ro tailPost
      (k (AtomSep.Pure.readSlice bs off w.bytes)) rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem addr w k) rw P Q tailReclaim :=
  MProgOkW.readMem_ptsTo_slice_at haddr hbnd (W.entails_of_eq heq)
    (mprogOkW_conseq_pre (W.entails_of_eq heq.symm) hk)

/-- Equality-framed variant of `MProgOkW.readMem_ptsTo_byte_at`. -/
theorem MProgOkW.readMem_ptsTo_byte_at_eq {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hoff : off < bs.length)
    (heq : P = W.sepConj (W.ptsTo base dq bs) R)
    (hk : MProgOkW W callees ro tailPost (k [bs[off]'hoff]) rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem addr .B8 k) rw P Q tailReclaim :=
  MProgOkW.readMem_ptsTo_byte_at haddr hoff (W.entails_of_eq heq)
    (mprogOkW_conseq_pre (W.entails_of_eq heq.symm) hk)

/-- Zero-offset (`addr = base`) specialization of `MProgOkW.readMem_ptsTo_slice_at`. -/
theorem MProgOkW.readMem_ptsTo_slice_zero {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {base : BitVec 64} {w : MemWidth} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hbnd : w.bytes ≤ bs.length)
    (hpre : W.Entails P (W.sepConj (W.ptsTo base dq bs) R))
    (hk : MProgOkW W callees ro tailPost
      (k (AtomSep.Pure.readSlice bs 0 w.bytes)) rw
      (W.sepConj (W.ptsTo base dq bs) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem base w k) rw P Q tailReclaim :=
  MProgOkW.readMem_ptsTo_slice_at (off := 0) (by simp) (by omega) hpre hk

/-- Zero-offset (`addr = base`) specialization of `MProgOkW.readMem_ptsTo_byte_at`. -/
theorem MProgOkW.readMem_ptsTo_byte_zero {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hoff : 0 < bs.length)
    (hpre : W.Entails P (W.sepConj (W.ptsTo base dq bs) R))
    (hk : MProgOkW W callees ro tailPost (k [bs[0]'hoff]) rw
      (W.sepConj (W.ptsTo base dq bs) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem base .B8 k) rw P Q tailReclaim :=
  MProgOkW.readMem_ptsTo_byte_at (off := 0) (by simp) hoff hpre hk

/-- Read a 16-byte slice at `addr = base + off` from `W.ptsTo base dq bs` in `P`. -/
theorem MProgOkW.readMem16_ptsTo_slice_at {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ bs.length)
    (hpre : W.Entails P (W.sepConj (W.ptsTo base dq bs) R))
    (hk : MProgOkW W callees ro tailPost
      (k (AtomSep.Pure.readSlice bs off 16)) rw
      (W.sepConj (W.ptsTo base dq bs) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem16 addr k) rw P Q tailReclaim := by
  obtain ⟨Rfoc, hfwd, hbwd⟩ := W.ptsTo_focus haddr hbnd
  have hlen : (AtomSep.Pure.readSlice bs off 16).length = 16 :=
    AtomSep.Pure.readSlice_length hbnd
  refine MProgOkCoreW.readMem16PtsTo (dq := dq) (bs := AtomSep.Pure.readSlice bs off 16)
    (R := W.sepConj Rfoc R) hlen ?_ ?_
  · exact W.entails_trans hpre
      (W.entails_trans (W.sepConj_mono_left R hfwd) (W.entails_of_eq (W.sepConj_assoc _ _ _)))
  · refine mprogOkW_conseq_pre ?_ hk
    rw [← W.sepConj_assoc]
    exact W.sepConj_mono_left R hbwd

/-- Equality-framed variant of `MProgOkW.readMem16_ptsTo_slice_at`. -/
theorem MProgOkW.readMem16_ptsTo_slice_at_eq {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ bs.length)
    (heq : P = W.sepConj (W.ptsTo base dq bs) R)
    (hk : MProgOkW W callees ro tailPost
      (k (AtomSep.Pure.readSlice bs off 16)) rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem16 addr k) rw P Q tailReclaim :=
  MProgOkW.readMem16_ptsTo_slice_at haddr hbnd (W.entails_of_eq heq)
    (mprogOkW_conseq_pre (W.entails_of_eq heq.symm) hk)

/-- Zero-offset (`addr = base`) specialization of `MProgOkW.readMem16_ptsTo_slice_at`. -/
theorem MProgOkW.readMem16_ptsTo_slice_zero {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hbnd : 16 ≤ bs.length)
    (hpre : W.Entails P (W.sepConj (W.ptsTo base dq bs) R))
    (hk : MProgOkW W callees ro tailPost
      (k (AtomSep.Pure.readSlice bs 0 16)) rw
      (W.sepConj (W.ptsTo base dq bs) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem16 base k) rw P Q tailReclaim :=
  MProgOkW.readMem16_ptsTo_slice_at (off := 0) (by simp) (by omega) hpre hk

/-- Read a 32-byte slice at `addr = base + off` from `W.ptsTo base dq bs` in `P`. -/
theorem MProgOkW.readMem32_ptsTo_slice_at {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 32 ≤ bs.length)
    (hpre : W.Entails P (W.sepConj (W.ptsTo base dq bs) R))
    (hk : MProgOkW W callees ro tailPost
      (k (AtomSep.Pure.readSlice bs off 32)) rw
      (W.sepConj (W.ptsTo base dq bs) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem32 addr k) rw P Q tailReclaim := by
  obtain ⟨Rfoc, hfwd, hbwd⟩ := W.ptsTo_focus haddr hbnd
  have hlen : (AtomSep.Pure.readSlice bs off 32).length = 32 :=
    AtomSep.Pure.readSlice_length hbnd
  refine MProgOkCoreW.readMem32PtsTo (dq := dq) (bs := AtomSep.Pure.readSlice bs off 32)
    (R := W.sepConj Rfoc R) hlen ?_ ?_
  · exact W.entails_trans hpre
      (W.entails_trans (W.sepConj_mono_left R hfwd) (W.entails_of_eq (W.sepConj_assoc _ _ _)))
  · refine mprogOkW_conseq_pre ?_ hk
    rw [← W.sepConj_assoc]
    exact W.sepConj_mono_left R hbwd

/-- Equality-framed variant of `MProgOkW.readMem32_ptsTo_slice_at`. -/
theorem MProgOkW.readMem32_ptsTo_slice_at_eq {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 32 ≤ bs.length)
    (heq : P = W.sepConj (W.ptsTo base dq bs) R)
    (hk : MProgOkW W callees ro tailPost
      (k (AtomSep.Pure.readSlice bs off 32)) rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem32 addr k) rw P Q tailReclaim :=
  MProgOkW.readMem32_ptsTo_slice_at haddr hbnd (W.entails_of_eq heq)
    (mprogOkW_conseq_pre (W.entails_of_eq heq.symm) hk)

/-- Zero-offset (`addr = base`) specialization of `MProgOkW.readMem32_ptsTo_slice_at`. -/
theorem MProgOkW.readMem32_ptsTo_slice_zero {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {base : BitVec 64} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hbnd : 32 ≤ bs.length)
    (hpre : W.Entails P (W.sepConj (W.ptsTo base dq bs) R))
    (hk : MProgOkW W callees ro tailPost
      (k (AtomSep.Pure.readSlice bs 0 32)) rw
      (W.sepConj (W.ptsTo base dq bs) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem32 base k) rw P Q tailReclaim :=
  MProgOkW.readMem32_ptsTo_slice_at (off := 0) (by simp) (by omega) hpre hk

/-- Read a `len`-byte slice at `addr = base + off` from `W.ptsTo base dq bs` in `P`. -/
theorem MProgOkW.readMemN_ptsTo_slice_at {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {len : Nat} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ bs.length)
    (hpre : W.Entails P (W.sepConj (W.ptsTo base dq bs) R))
    (hk : MProgOkW W callees ro tailPost
      (k (AtomSep.Pure.readSlice bs off len)) rw
      (W.sepConj (W.ptsTo base dq bs) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMemN addr len k) rw P Q tailReclaim := by
  obtain ⟨Rfoc, hfwd, hbwd⟩ := W.ptsTo_focus haddr hbnd
  have hlen : (AtomSep.Pure.readSlice bs off len).length = len :=
    AtomSep.Pure.readSlice_length hbnd
  refine MProgOkCoreW.readMemNPtsTo (dq := dq) (bs := AtomSep.Pure.readSlice bs off len)
    (R := W.sepConj Rfoc R) hlen ?_ ?_
  · exact W.entails_trans hpre
      (W.entails_trans (W.sepConj_mono_left R hfwd) (W.entails_of_eq (W.sepConj_assoc _ _ _)))
  · refine mprogOkW_conseq_pre ?_ hk
    rw [← W.sepConj_assoc]
    exact W.sepConj_mono_left R hbwd

/-- Equality-framed variant of `MProgOkW.readMemN_ptsTo_slice_at`. -/
theorem MProgOkW.readMemN_ptsTo_slice_at_eq {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {len : Nat} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ bs.length)
    (heq : P = W.sepConj (W.ptsTo base dq bs) R)
    (hk : MProgOkW W callees ro tailPost
      (k (AtomSep.Pure.readSlice bs off len)) rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMemN addr len k) rw P Q tailReclaim :=
  MProgOkW.readMemN_ptsTo_slice_at haddr hbnd (W.entails_of_eq heq)
    (mprogOkW_conseq_pre (W.entails_of_eq heq.symm) hk)

/-- Zero-offset (`addr = base`) specialization of `MProgOkW.readMemN_ptsTo_slice_at`. -/
theorem MProgOkW.readMemN_ptsTo_slice_zero {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {base : BitVec 64} {len : Nat} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (hbnd : len ≤ bs.length)
    (hpre : W.Entails P (W.sepConj (W.ptsTo base dq bs) R))
    (hk : MProgOkW W callees ro tailPost
      (k (AtomSep.Pure.readSlice bs 0 len)) rw
      (W.sepConj (W.ptsTo base dq bs) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMemN base len k) rw P Q tailReclaim :=
  MProgOkW.readMemN_ptsTo_slice_at (off := 0) (by simp) (by omega) hpre hk

/-! ## 6. Sub-slice `ptsTo` & `ptsToUninit` Stores (`writeMem`) (`VDecWorld`) -/

/-- Step `MProg.writeMem` at `addr = base + off` into a sub-slice of `W.ptsTo base .full bs`. -/
theorem MProgOkW.writeMem_ptsTo_slice_at {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + patch.length ≤ bs.length)
    (hpre : W.Entails P (W.sepConj (W.ptsTo base .full bs) R))
    (hk : MProgOkW W callees ro tailPost k rw
      (W.sepConj (W.ptsTo base .full (AtomSep.Pure.writeSlice bs off patch)) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim := by
  obtain ⟨Rfoc, hfwd, hbwd⟩ := W.ptsTo_focus_write haddr hbnd
  have hlen : patch.length = (AtomSep.Pure.readSlice bs off patch.length).length :=
    (AtomSep.Pure.readSlice_length hbnd).symm
  refine MProgOkW.store_ptsTo (oldBs := AtomSep.Pure.readSlice bs off patch.length)
    (R := W.sepConj Rfoc R) ?_ hlen ?_
  · exact W.entails_trans hpre
      (W.entails_trans (W.sepConj_mono_left R hfwd) (W.entails_of_eq (W.sepConj_assoc _ _ _)))
  · refine mprogOkW_conseq_pre ?_ hk
    rw [← W.sepConj_assoc]
    exact W.sepConj_mono_left R hbwd

/-- Equality-framed variant of `MProgOkW.writeMem_ptsTo_slice_at`. -/
theorem MProgOkW.writeMem_ptsTo_slice_at_eq {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {bs : List (BitVec 8)} {off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + patch.length ≤ bs.length)
    (heq : P = W.sepConj (W.ptsTo base .full bs) R)
    (hk : MProgOkW W callees ro tailPost k rw
      (W.sepConj (W.ptsTo base .full (AtomSep.Pure.writeSlice bs off patch)) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim :=
  MProgOkW.writeMem_ptsTo_slice_at haddr hbnd (W.entails_of_eq heq) hk

/-- Zero-offset (`addr = base`) specialization of `MProgOkW.writeMem_ptsTo_slice_at`. -/
theorem MProgOkW.writeMem_ptsTo_slice_zero {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {base : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {bs : List (BitVec 8)}
    (hbnd : patch.length ≤ bs.length)
    (hpre : W.Entails P (W.sepConj (W.ptsTo base .full bs) R))
    (hk : MProgOkW W callees ro tailPost k rw
      (W.sepConj (W.ptsTo base .full (AtomSep.Pure.writeSlice bs 0 patch)) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.writeMem base patch k) rw P Q tailReclaim :=
  MProgOkW.writeMem_ptsTo_slice_at (off := 0) (by simp) (by omega) hpre hk

/-- Step a store directly into an exact-size `W.ptsToUninit base n` in `P`. -/
theorem MProgOkW.writeMem_ptsToUninit_exact {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_} {n : Nat}
    (haddr : addr = base)
    (hlen : patch.length = n)
    (hpre : W.Entails P (W.sepConj (W.ptsToUninit base n) R))
    (hk : MProgOkW W callees ro tailPost k rw (W.sepConj (W.ptsTo base .full patch) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim := by
  subst haddr
  exact MProgOkW.store_ptsToUninit hpre hlen hk

/-- Step a store at `base` into the leading `patch.length` bytes of `W.ptsToUninit base n`. -/
theorem MProgOkW.writeMem_ptsToUninit_prefix {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base nextAddr : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_} {n rem : Nat}
    (haddr : addr = base)
    (hbnd : patch.length ≤ n)
    (hrem : n - patch.length = rem)
    (hnext : base + BitVec.ofNat 64 patch.length = nextAddr)
    (hpre : W.Entails P (W.sepConj (W.ptsToUninit base n) R))
    (hk : MProgOkW W callees ro tailPost k rw
      (W.sepConj (W.ptsTo base .full patch) (W.sepConj (W.ptsToUninit nextAddr rem) R))
      Q tailReclaim) :
    MProgOkW W callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim := by
  subst haddr
  refine MProgOkW.store_ptsToUninit (n := patch.length)
    (R := W.sepConj (W.ptsToUninit nextAddr rem) R) ?_ rfl hk
  exact W.entails_trans hpre
    (W.entails_trans (W.sepConj_mono_left R (W.ptsToUninit_split_step hbnd hrem hnext))
      (W.entails_of_eq (W.sepConj_assoc _ _ _)))

/-- Step a store at `base + off` into the trailing `patch.length` bytes of `W.ptsToUninit base n`. -/
theorem MProgOkW.writeMem_ptsToUninit_suffix {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_} {n off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (heq : off + patch.length = n)
    (hpre : W.Entails P (W.sepConj (W.ptsToUninit base n) R))
    (hk : MProgOkW W callees ro tailPost k rw
      (W.sepConj (W.ptsToUninit base off) (W.sepConj (W.ptsTo addr .full patch) R))
      Q tailReclaim) :
    MProgOkW W callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim := by
  have hle : off ≤ n := by omega
  have hrem : n - off = patch.length := by omega
  refine MProgOkW.store_ptsToUninit (n := patch.length)
    (R := W.sepConj (W.ptsToUninit base off) R) ?_ rfl
    (mprogOkW_conseq_pre (W.entails_of_eq (W.sepConj_left_comm _ _ _)) hk)
  refine W.entails_trans hpre
    (W.entails_trans (W.sepConj_mono_left R (W.ptsToUninit_split_step hle hrem haddr.symm)) ?_)
  rw [W.sepConj_assoc, W.sepConj_left_comm]
  exact W.entails_refl

/-- Step a store at `base + off` into an arbitrary interior window of `W.ptsToUninit base n`. -/
theorem MProgOkW.writeMem_ptsToUninit_at {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base sufAddr : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {n off sufLen : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + patch.length ≤ n)
    (hsufLen : n - (off + patch.length) = sufLen)
    (hsufAddr : base + BitVec.ofNat 64 (off + patch.length) = sufAddr)
    (hpre : W.Entails P (W.sepConj (W.ptsToUninit base n) R))
    (hk : MProgOkW W callees ro tailPost k rw
      (W.sepConj (W.ptsToUninit base off)
        (W.sepConj (W.ptsTo addr .full patch) (W.sepConj (W.ptsToUninit sufAddr sufLen) R)))
      Q tailReclaim) :
    MProgOkW W callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim := by
  have hle1 : off ≤ n := by omega
  have hle2 : patch.length ≤ n - off := by omega
  have hrem2 : (n - off) - patch.length = sufLen := by omega
  have hnext2 : addr + BitVec.ofNat 64 patch.length = sufAddr := by
    rw [haddr, ← hsufAddr, BitVec.ofNat_add, BitVec.add_assoc]
  refine MProgOkW.store_ptsToUninit (n := patch.length)
    (R := W.sepConj (W.ptsToUninit base off) (W.sepConj (W.ptsToUninit sufAddr sufLen) R))
    ?_ rfl (mprogOkW_conseq_pre (W.entails_of_eq (W.sepConj_left_comm _ _ _)) hk)
  refine W.entails_trans hpre ?_
  refine W.entails_trans (W.sepConj_mono_left R (W.ptsToUninit_split_step hle1 rfl haddr.symm)) ?_
  refine W.entails_trans
    (W.sepConj_mono_left R (W.sepConj_mono_right (W.ptsToUninit base off)
      (W.ptsToUninit_split_step hle2 hrem2 hnext2))) ?_
  rw [W.sepConj_assoc, W.sepConj_assoc, W.sepConj_left_comm]
  exact W.entails_refl

/-- Step a store at `base + off` into `W.ptsToUninit base n` and immediately reclaim the written
    bytes so `W.sepConj (W.ptsToUninit base n) R` stays intact. -/
theorem MProgOkW.writeMem_ptsToUninit_keep_at {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {n off : Nat}
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + patch.length ≤ n)
    (hpre : W.Entails P (W.sepConj (W.ptsToUninit base n) R))
    (hk : MProgOkW W callees ro tailPost k rw (W.sepConj (W.ptsToUninit base n) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.writeMem addr patch k) rw P Q tailReclaim := by
  refine mprogOkW_conseq_pre hpre ?_
  refine mprogOkW_pull_pure_keep
    (W.entails_trans (W.sepConj_elim_left _ _) (W.ptsToUninit_length_le base n)) fun hn => ?_
  refine MProgOkW.writeMem_ptsToUninit_at haddr hbnd rfl rfl W.entails_refl ?_
  refine MProgOkW.reclaim_ptsTo (addr := addr) (bs := patch)
    (R := W.sepConj (W.ptsToUninit base off)
      (W.sepConj (W.ptsToUninit (base + BitVec.ofNat 64 (off + patch.length))
        (n - (off + patch.length))) R))
    (W.entails_of_eq (W.sepConj_left_comm _ _ _)) rfl ?_
  refine mprogOkW_conseq_pre ?_ hk
  have h12 : off + patch.length ≤ 2 ^ 64 := by omega
  have hmerge1 :
      W.sepConj (W.ptsToUninit base off) (W.ptsToUninit addr patch.length) =
        W.ptsToUninit base (off + patch.length) :=
    W.ptsToUninit_remerge_eq h12 haddr.symm rfl
  have hmerge2 :
      W.sepConj (W.ptsToUninit base (off + patch.length))
        (W.ptsToUninit (base + BitVec.ofNat 64 (off + patch.length))
          (n - (off + patch.length))) =
        W.ptsToUninit base n :=
    W.ptsToUninit_remerge_eq hn rfl (by omega)
  rw [W.sepConj_left_comm, ← W.sepConj_assoc, hmerge1, ← W.sepConj_assoc, hmerge2]
  exact W.entails_refl

/-- Zero-offset (`addr = base`) specialization of `MProgOkW.writeMem_ptsToUninit_keep_at`. -/
theorem MProgOkW.writeMem_ptsToUninit_keep_zero {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {base : BitVec 64} {patch : List (BitVec 8)} {k : MProg α}
    {rw : List RWRegion} {P R : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {n : Nat}
    (hbnd : patch.length ≤ n)
    (hpre : W.Entails P (W.sepConj (W.ptsToUninit base n) R))
    (hk : MProgOkW W callees ro tailPost k rw (W.sepConj (W.ptsToUninit base n) R) Q tailReclaim) :
    MProgOkW W callees ro tailPost (.writeMem base patch k) rw P Q tailReclaim :=
  MProgOkW.writeMem_ptsToUninit_keep_at (off := 0) (by simp) (by omega) hpre hk

/-! ## 7. Read-Only (`ro`) Region `base + off` Loads (`VDecWorld`) -/

private theorem bv64_add_ofNat_sub_self (base : BitVec 64) (off : Nat) :
    (base + BitVec.ofNat 64 off - base).toNat = off % 2 ^ 64 := by
  have h : base + BitVec.ofNat 64 off - base = BitVec.ofNat 64 off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [h, BitVec.toNat_ofNat]

/-- Extract `bs.length ≤ 2 ^ 64` for any entry `(base, dq, bs) ∈ ro` without consuming ownership. -/
theorem MProgOkW.extract_ro_length_le {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hmem : (base, dq, bs) ∈ ro)
    (hk : bs.length ≤ 2 ^ 64 → MProgOkW W callees ro tailPost p rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P Q tailReclaim := by
  obtain ⟨Rro, hfwd, _⟩ := regionsOwnW_focus_mem W hmem
  refine mprogOkW_assert_pure ?_ hk
  refine W.entails_trans (W.sepConj_elim_right _ _)
    (W.entails_trans (W.sepConj_elim_left _ _)
      (W.entails_trans hfwd (W.entails_trans (W.sepConj_elim_left _ _)
        (W.ptsTo_length_le base dq bs))))

private theorem rwRegionsOwnW_ptsTo_noOverlap_all (W : VDecWorld)
    (rw : List RWRegion) (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.ptsTo base dq bs))
      (W.pure (∀ r ∈ rw, ∀ off w, 0 < w → off + w ≤ bs.length →
        ¬ ((base + BitVec.ofNat 64 off - r.1).toNat + w ≤ r.2.length))) := by
  induction rw with
  | nil => exact W.pure_intro fun _ h => by cases h
  | cons hd rest ih =>
      rcases hd with ⟨a1, obs1⟩
      dsimp only [rwRegionsOwnW]
      have hhd : W.Entails (W.sepConj (W.sepConj (rwBytesOwnW W a1 obs1) (rwRegionsOwnW W rest))
            (W.ptsTo base dq bs))
          (W.pure (∀ off w, 0 < w → off + w ≤ bs.length →
            ¬ ((base + BitVec.ofNat 64 off - a1).toNat + w ≤ obs1.length))) := by
        rw [W.sepConj_assoc, W.sepConj_left_comm (rwBytesOwnW W a1 obs1) (rwRegionsOwnW W rest)]
        exact W.entails_trans (W.sepConj_elim_right _ _)
          (rwBytesOwnW_ptsTo_noOverlap W a1 obs1 base dq bs)
      have htl : W.Entails (W.sepConj (W.sepConj (rwBytesOwnW W a1 obs1) (rwRegionsOwnW W rest))
            (W.ptsTo base dq bs))
          (W.pure (∀ r ∈ rest, ∀ off w, 0 < w → off + w ≤ bs.length →
            ¬ ((base + BitVec.ofNat 64 off - r.1).toNat + w ≤ r.2.length))) := by
        rw [W.sepConj_assoc]
        exact W.entails_trans (W.sepConj_elim_right _ _) ih
      refine W.entails_trans (W.assert_pure_left hhd) (W.pure_sepConj_elim_left fun h1 => ?_)
      refine W.entails_trans htl (W.pure_elim fun h2 => W.pure_intro fun r hr => ?_)
      rcases List.mem_cons.mp hr with rfl | hmem
      · exact h1
      · exact h2 r hmem

private theorem readRWRegions_miss_of_noOverlap (rw : List RWRegion) (addr : BitVec 64)
    (w : MemWidth) (hno : ∀ r ∈ rw, ¬ ((addr - r.1).toNat + w.bytes ≤ r.2.length)) :
    readRWRegions rw addr w = .miss := by
  induction rw with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨b, obs⟩
      have h1 := hno (b, obs) (by simp)
      simp only [readRWRegions, decide_eq_false_iff_not.mpr h1, Bool.false_eq_true, ↓reduceIte]
      exact ih fun r hr => hno r (List.mem_cons_of_mem _ hr)

private theorem readRWRegions16_miss_of_noOverlap (rw : List RWRegion) (addr : BitVec 64)
    (hno : ∀ r ∈ rw, ¬ ((addr - r.1).toNat + 16 ≤ r.2.length)) :
    readRWRegions16 rw addr = .miss := by
  induction rw with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨b, obs⟩
      have h1 := hno (b, obs) (by simp)
      simp only [readRWRegions16, decide_eq_false_iff_not.mpr h1, Bool.false_eq_true, ↓reduceIte]
      exact ih fun r hr => hno r (List.mem_cons_of_mem _ hr)

private theorem readRWRegions32_miss_of_noOverlap (rw : List RWRegion) (addr : BitVec 64)
    (hno : ∀ r ∈ rw, ¬ ((addr - r.1).toNat + 32 ≤ r.2.length)) :
    readRWRegions32 rw addr = .miss := by
  induction rw with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨b, obs⟩
      have h1 := hno (b, obs) (by simp)
      simp only [readRWRegions32, decide_eq_false_iff_not.mpr h1, Bool.false_eq_true, ↓reduceIte]
      exact ih fun r hr => hno r (List.mem_cons_of_mem _ hr)

private theorem readRWRegionsN_miss_of_noOverlap (rw : List RWRegion) (addr : BitVec 64) (len : Nat)
    (hno : ∀ r ∈ rw, ¬ ((addr - r.1).toNat + len ≤ r.2.length)) :
    readRWRegionsN rw addr len = .miss := by
  induction rw with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨b, obs⟩
      have h1 := hno (b, obs) (by simp)
      simp only [readRWRegionsN, decide_eq_false_iff_not.mpr h1, Bool.false_eq_true, ↓reduceIte]
      exact ih fun r hr => hno r (List.mem_cons_of_mem _ hr)

private theorem regionsOwnW_readMemRegionsN_agree (W : VDecWorld) (ro : List SepRegion)
    {base addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {len : Nat}
    (hmem : (base, dq, bs) ∈ ro)
    (hbnd : (addr - base).toNat + len ≤ bs.length) :
    W.Entails (regionsOwnW W ro)
      (W.pure (readMemRegionsN (sepRegionsToMem ro) addr len =
        some (AtomSep.Pure.readSlice bs (addr - base).toNat len))) := by
  induction ro with
  | nil => cases hmem
  | cons hd rest ih =>
      rcases hd with ⟨b0, dq0, bs0⟩
      simp only [sepRegionsToMem, List.map_cons, readMemRegionsN]
      by_cases hhit : (addr - b0).toNat + len ≤ bs0.length
      · simp only [decide_eq_true hhit, ↓reduceIte]
        rcases List.mem_cons.mp hmem with heq | htail
        · cases heq
          exact W.pure_intro rfl
        · obtain ⟨Rrest, hfwd, _⟩ := regionsOwnW_focus_mem W htail
          have haddr0 : addr = b0 + BitVec.ofNat 64 (addr - b0).toNat := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
          have haddr1 : addr = base + BitVec.ofNat 64 (addr - base).toNat := by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
          obtain ⟨R0, hf0, _⟩ := W.ptsTo_focus haddr0 hhit
          obtain ⟨R1, hf1, _⟩ := W.ptsTo_focus haddr1 hbnd
          have hlen0 : (AtomSep.Pure.readSlice bs0 (addr - b0).toNat len).length = len :=
            AtomSep.Pure.readSlice_length hhit
          have hlen1 : (AtomSep.Pure.readSlice bs (addr - base).toNat len).length = len :=
            AtomSep.Pure.readSlice_length hbnd
          dsimp only [regionsOwnW]
          have hpair : W.Entails
              (W.sepConj (W.ptsTo b0 dq0 bs0) (regionsOwnW W rest))
              (W.sepConj (W.ptsTo addr dq0 (AtomSep.Pure.readSlice bs0 (addr - b0).toNat len))
                (W.ptsTo addr dq (AtomSep.Pure.readSlice bs (addr - base).toNat len))) :=
            W.sepConj_mono
              (W.entails_trans hf0 (W.sepConj_elim_left _ _))
              (W.entails_trans hfwd (W.entails_trans (W.sepConj_elim_left _ _)
                (W.entails_trans hf1 (W.sepConj_elim_left _ _))))
          refine W.entails_trans hpair
            (W.entails_trans (W.ptsTo_agree (by omega)) (W.pure_elim fun h => W.pure_intro (congrArg some h)))
      · simp only [decide_eq_false_iff_not.mpr hhit, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hmem with heq | htail
        · cases heq; exact absurd hbnd hhit
        · dsimp only [regionsOwnW]
          exact W.entails_trans (W.sepConj_elim_right _ _) (ih htail)

private theorem readMemRegions_eq_readMemRegionsN (mem : List ReadRegion) (addr : BitVec 64)
    (w : MemWidth) :
    readMemRegions mem addr w = readMemRegionsN mem addr w.bytes := by
  induction mem with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨b, bs⟩
      simp only [readMemRegions, readMemRegionsN, ih]

private theorem readMemRegions16_eq_readMemRegionsN (mem : List ReadRegion) (addr : BitVec 64) :
    readMemRegions16 mem addr = readMemRegionsN mem addr 16 := by
  induction mem with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨b, bs⟩
      simp only [readMemRegions16, readMemRegionsN, ih]

private theorem readMemRegions32_eq_readMemRegionsN (mem : List ReadRegion) (addr : BitVec 64) :
    readMemRegions32 mem addr = readMemRegionsN mem addr 32 := by
  induction mem with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨b, bs⟩
      simp only [readMemRegions32, readMemRegionsN, ih]

private theorem readRWRegionsN_zero_eq (rw : List RWRegion) (addr : BitVec 64) :
    readRWRegionsN rw addr 0 = .miss ∨ readRWRegionsN rw addr 0 = .hit [] := by
  induction rw with
  | nil => exact Or.inl rfl
  | cons hd rest ih =>
      rcases hd with ⟨b, obs⟩
      simp only [readRWRegionsN, Nat.add_zero]
      by_cases h : (addr - b).toNat ≤ obs.length
      · simp only [decide_eq_true h, ↓reduceIte, readOptSlice, List.take_zero, readOptBytes]
        exact Or.inr trivial
      · simp only [decide_eq_false_iff_not.mpr h, Bool.false_eq_true, ↓reduceIte]
        exact ih

/-- Step `MProg.readMem` at `addr = base + off` from any `(base, dq, bs) ∈ ro` over `W : VDecWorld`
    (zero `off < 2 ^ 64` or `bs.length ≤ 2 ^ 64` obligation). -/
theorem MProgOkW.readMem_ro_mem_at {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {w : MemWidth} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {off : Nat}
    (hmem : (base, dq, bs) ∈ ro)
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + w.bytes ≤ bs.length)
    (hk : MProgOkW W callees ro tailPost (k (AtomSep.Pure.readSlice bs off w.bytes))
      rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem addr w k) rw P Q tailReclaim := by
  refine MProgOkW.extract_ro_length_le hmem fun hlen => ?_
  have hwpos : 0 < w.bytes := by cases w <;> decide
  have hoff64 : off < 2 ^ 64 := by omega
  have hsub : (addr - base).toNat = off := by
    rw [haddr, bv64_add_ofNat_sub_self, Nat.mod_eq_of_lt hoff64]
  obtain ⟨Rro, hfwd, _⟩ := regionsOwnW_focus_mem W hmem
  refine mprogOkW_assert_pure
    (φ := ∀ r ∈ rw, ¬ ((addr - r.1).toNat + w.bytes ≤ r.2.length)) ?_ fun hno => ?_
  · have h1 : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.sepConj (rwRegionsOwnW W rw) (W.ptsTo base dq bs)) :=
      W.sepConj_mono_right _
        (W.entails_trans (W.sepConj_elim_left _ _) (W.entails_trans hfwd (W.sepConj_elim_left _ _)))
    refine W.entails_trans h1
      (W.entails_trans (rwRegionsOwnW_ptsTo_noOverlap_all W rw base dq bs)
        (W.pure_elim fun hall => W.pure_intro fun r hr => ?_))
    rw [haddr]
    exact hall r hr off w.bytes hwpos hbnd
  · refine mprogOkW_assert_pure
      (φ := readMemRegionsN (sepRegionsToMem ro) addr w.bytes =
        some (AtomSep.Pure.readSlice bs (addr - base).toNat w.bytes)) ?_ fun hro => ?_
    · exact W.entails_trans (W.sepConj_elim_right _ _)
        (W.entails_trans (W.sepConj_elim_left _ _)
          (regionsOwnW_readMemRegionsN_agree W ro hmem (by rw [hsub]; exact hbnd)))
    · have hread : readStateMem (sepRegionsToMem ro) rw addr w =
          some (AtomSep.Pure.readSlice bs off w.bytes) := by
        rw [readStateMem, readRWRegions_miss_of_noOverlap rw addr w hno,
          readMemRegions_eq_readMemRegionsN, hro, hsub]
      exact MProgOkCoreW.readMem hread hk

/-- Step a 1-byte `.B8` `MProg.readMem` at `addr = base + off` from any `(base, dq, bs) ∈ ro`. -/
theorem MProgOkW.readMem_ro_byte_at {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {off : Nat}
    (hmem : (base, dq, bs) ∈ ro)
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hoff : off < bs.length)
    (hk : MProgOkW W callees ro tailPost (k [bs[off]'hoff]) rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem addr .B8 k) rw P Q tailReclaim := by
  have hslice : AtomSep.Pure.readSlice bs off 1 = [bs[off]'hoff] := by
    rw [AtomSep.Pure.readSlice, List.drop_eq_getElem_cons hoff]; rfl
  refine MProgOkW.readMem_ro_mem_at hmem haddr (by show off + 1 ≤ bs.length; omega) ?_
  show MProgOkW W callees ro tailPost (k (AtomSep.Pure.readSlice bs off 1)) rw P Q tailReclaim
  rw [hslice]
  exact hk

/-- Step 16-byte `MProg.readMem16` at `addr = base + off` from any `(base, dq, bs) ∈ ro`. -/
theorem MProgOkW.readMem16_ro_mem_at {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {off : Nat}
    (hmem : (base, dq, bs) ∈ ro)
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 16 ≤ bs.length)
    (hk : MProgOkW W callees ro tailPost (k (AtomSep.Pure.readSlice bs off 16))
      rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem16 addr k) rw P Q tailReclaim := by
  refine MProgOkW.extract_ro_length_le hmem fun hlen => ?_
  have hoff64 : off < 2 ^ 64 := by omega
  have hsub : (addr - base).toNat = off := by
    rw [haddr, bv64_add_ofNat_sub_self, Nat.mod_eq_of_lt hoff64]
  obtain ⟨Rro, hfwd, _⟩ := regionsOwnW_focus_mem W hmem
  refine mprogOkW_assert_pure
    (φ := ∀ r ∈ rw, ¬ ((addr - r.1).toNat + 16 ≤ r.2.length)) ?_ fun hno => ?_
  · have h1 : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.sepConj (rwRegionsOwnW W rw) (W.ptsTo base dq bs)) :=
      W.sepConj_mono_right _
        (W.entails_trans (W.sepConj_elim_left _ _) (W.entails_trans hfwd (W.sepConj_elim_left _ _)))
    refine W.entails_trans h1
      (W.entails_trans (rwRegionsOwnW_ptsTo_noOverlap_all W rw base dq bs)
        (W.pure_elim fun hall => W.pure_intro fun r hr => ?_))
    rw [haddr]
    exact hall r hr off 16 (by decide) hbnd
  · refine mprogOkW_assert_pure
      (φ := readMemRegionsN (sepRegionsToMem ro) addr 16 =
        some (AtomSep.Pure.readSlice bs (addr - base).toNat 16)) ?_ fun hro => ?_
    · exact W.entails_trans (W.sepConj_elim_right _ _)
        (W.entails_trans (W.sepConj_elim_left _ _)
          (regionsOwnW_readMemRegionsN_agree W ro hmem (by rw [hsub]; exact hbnd)))
    · have hread : readStateMem16 (sepRegionsToMem ro) rw addr =
          some (AtomSep.Pure.readSlice bs off 16) := by
        rw [readStateMem16, readRWRegions16_miss_of_noOverlap rw addr hno,
          readMemRegions16_eq_readMemRegionsN, hro, hsub]
      exact MProgOkCoreW.readMem16 hread hk

/-- Step 32-byte `MProg.readMem32` at `addr = base + off` from any `(base, dq, bs) ∈ ro`. -/
theorem MProgOkW.readMem32_ro_mem_at {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {off : Nat}
    (hmem : (base, dq, bs) ∈ ro)
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + 32 ≤ bs.length)
    (hk : MProgOkW W callees ro tailPost (k (AtomSep.Pure.readSlice bs off 32))
      rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMem32 addr k) rw P Q tailReclaim := by
  refine MProgOkW.extract_ro_length_le hmem fun hlen => ?_
  have hoff64 : off < 2 ^ 64 := by omega
  have hsub : (addr - base).toNat = off := by
    rw [haddr, bv64_add_ofNat_sub_self, Nat.mod_eq_of_lt hoff64]
  obtain ⟨Rro, hfwd, _⟩ := regionsOwnW_focus_mem W hmem
  refine mprogOkW_assert_pure
    (φ := ∀ r ∈ rw, ¬ ((addr - r.1).toNat + 32 ≤ r.2.length)) ?_ fun hno => ?_
  · have h1 : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.sepConj (rwRegionsOwnW W rw) (W.ptsTo base dq bs)) :=
      W.sepConj_mono_right _
        (W.entails_trans (W.sepConj_elim_left _ _) (W.entails_trans hfwd (W.sepConj_elim_left _ _)))
    refine W.entails_trans h1
      (W.entails_trans (rwRegionsOwnW_ptsTo_noOverlap_all W rw base dq bs)
        (W.pure_elim fun hall => W.pure_intro fun r hr => ?_))
    rw [haddr]
    exact hall r hr off 32 (by decide) hbnd
  · refine mprogOkW_assert_pure
      (φ := readMemRegionsN (sepRegionsToMem ro) addr 32 =
        some (AtomSep.Pure.readSlice bs (addr - base).toNat 32)) ?_ fun hro => ?_
    · exact W.entails_trans (W.sepConj_elim_right _ _)
        (W.entails_trans (W.sepConj_elim_left _ _)
          (regionsOwnW_readMemRegionsN_agree W ro hmem (by rw [hsub]; exact hbnd)))
    · have hread : readStateMem32 (sepRegionsToMem ro) rw addr =
          some (AtomSep.Pure.readSlice bs off 32) := by
        rw [readStateMem32, readRWRegions32_miss_of_noOverlap rw addr hno,
          readMemRegions32_eq_readMemRegionsN, hro, hsub]
      exact MProgOkCoreW.readMem32 hread hk

/-- Step `len`-byte `MProg.readMemN` at `addr = base + off` from any `(base, dq, bs) ∈ ro`
    (zero `2 ^ 64` obligation, including `len = 0`). -/
theorem MProgOkW.readMemN_ro_mem_at {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {α : Type} {addr base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {len : Nat} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {off : Nat}
    (hmem : (base, dq, bs) ∈ ro)
    (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ bs.length)
    (hk : MProgOkW W callees ro tailPost (k (AtomSep.Pure.readSlice bs off len))
      rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost (.readMemN addr len k) rw P Q tailReclaim := by
  refine MProgOkW.extract_ro_length_le hmem fun hlen => ?_
  cases len with
  | zero =>
      have hsub_le : (addr - base).toNat + 0 ≤ bs.length := by
        rw [haddr, bv64_add_ofNat_sub_self]
        exact Nat.le_trans (Nat.mod_le off (2 ^ 64)) (by omega)
      refine mprogOkW_assert_pure
        (φ := readMemRegionsN (sepRegionsToMem ro) addr 0 =
          some (AtomSep.Pure.readSlice bs (addr - base).toNat 0)) ?_ fun hro => ?_
      · exact W.entails_trans (W.sepConj_elim_right _ _)
          (W.entails_trans (W.sepConj_elim_left _ _)
            (regionsOwnW_readMemRegionsN_agree W ro hmem hsub_le))
      · have hread : readStateMemN (sepRegionsToMem ro) rw addr 0 =
            some (AtomSep.Pure.readSlice bs off 0) := by
          rcases readRWRegionsN_zero_eq rw addr with hmiss | hhit
          · rw [readStateMemN, hmiss, hro]
            simp [AtomSep.Pure.readSlice]
          · rw [readStateMemN, hhit]
            simp [AtomSep.Pure.readSlice]
        exact MProgOkCoreW.readMemN hread hk
  | succ n =>
      have hoff64 : off < 2 ^ 64 := by omega
      have hsub : (addr - base).toNat = off := by
        rw [haddr, bv64_add_ofNat_sub_self, Nat.mod_eq_of_lt hoff64]
      obtain ⟨Rro, hfwd, _⟩ := regionsOwnW_focus_mem W hmem
      refine mprogOkW_assert_pure
        (φ := ∀ r ∈ rw, ¬ ((addr - r.1).toNat + (n + 1) ≤ r.2.length)) ?_ fun hno => ?_
      · have h1 : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
            (W.sepConj (rwRegionsOwnW W rw) (W.ptsTo base dq bs)) :=
          W.sepConj_mono_right _
            (W.entails_trans (W.sepConj_elim_left _ _)
              (W.entails_trans hfwd (W.sepConj_elim_left _ _)))
        refine W.entails_trans h1
          (W.entails_trans (rwRegionsOwnW_ptsTo_noOverlap_all W rw base dq bs)
            (W.pure_elim fun hall => W.pure_intro fun r hr => ?_))
        rw [haddr]
        exact hall r hr off (n + 1) (Nat.succ_pos n) hbnd
      · refine mprogOkW_assert_pure
          (φ := readMemRegionsN (sepRegionsToMem ro) addr (n + 1) =
            some (AtomSep.Pure.readSlice bs (addr - base).toNat (n + 1))) ?_ fun hro => ?_
        · exact W.entails_trans (W.sepConj_elim_right _ _)
            (W.entails_trans (W.sepConj_elim_left _ _)
              (regionsOwnW_readMemRegionsN_agree W ro hmem (by rw [hsub]; exact hbnd)))
        · have hread : readStateMemN (sepRegionsToMem ro) rw addr (n + 1) =
              some (AtomSep.Pure.readSlice bs off (n + 1)) := by
            rw [readStateMemN, readRWRegionsN_miss_of_noOverlap rw addr (n + 1) hno, hro, hsub]
          exact MProgOkCoreW.readMemN hread hk

end VDec.Extract
