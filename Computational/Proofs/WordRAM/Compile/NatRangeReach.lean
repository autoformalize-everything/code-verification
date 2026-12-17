/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import

/-! # Value-range reachability for compiler holes (`NatRangeReach`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NatRangeReach

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Env Ops Iface GameCodec CostedReduction)
open Interface (wireEval AnsPred gsupp)
open Spec (compFitsW)
open NatRange
  (IfHooks OpHooks Sat Shp aComp aComp_sound envSat_cons sat_mono)

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {κ' : Type} {G : OracleSpec κ'} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- Second component of a product shape. -/
@[expose] def Shp.snd {t u : Ty S} (s : Shp (.prod t u)) : Shp u := (show Shp t × Shp u from s).2

/-- Per-program value-range obligations for `R` at word width `w` and epoch shape `σA`. -/
structure RangeOK (w : Nat) (H : OpHooks O) (Gh : IfHooks I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (qFuel : Nat) (σA : Nat → Shp R.σ)
    (xA : Shp rIn) (qA : Shp Cd.Q) (bA : Shp aOut) : Prop where
  init_ok : (aComp w H Gh (.cons xA .nil) R.init).2
  init_out : Shp.Le R.σ (Shp.snd (aComp w H Gh (.cons xA .nil) R.init).1) (σA 0)
  step_ok : ∀ k, k < qFuel → (aComp w H Gh (.cons (σA k) (.cons qA .nil)) R.handle).2
  step_out : ∀ k, k < qFuel →
    Shp.Le R.σ (Shp.snd (aComp w H Gh (.cons (σA k) (.cons qA .nil)) R.handle).1) (σA (k + 1))
  fin_ok : ∀ k, k ≤ qFuel → (aComp w H Gh (.cons (σA k) (.cons bA .nil)) R.finish).2

/-- Value-range reach predicate at remaining fuel `n`. -/
@[expose] def NatReach (enc : (b : S.Base) → S.den b → List Bool)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (qFuel : Nat) (σA : Nat → Shp R.σ)
    (n : Nat) (s : R.σ.denote) : Prop := Sat enc R.σ (σA (qFuel - n)) s

/-- Value-range compiler holes for `CodecHolesRB`. -/
theorem natRange_holes (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (H : OpHooks O) (Gh : IfHooks I) (hH : H.Sound enc) (hS : Gh.SmpSound enc)
    (hA : Gh.AnsSound enc A) (R : CostedReduction O I G Cd rIn aIn aOut out) (qFuel : Nat)
    (σA : Nat → Shp R.σ) (xA : Shp rIn) (qA : Shp Cd.Q) (bA : Shp aOut)
    (hok : RangeOK w H Gh R qFuel σA xA qA bA) (x : rIn.denote) (hx : Sat enc rIn xA x)
    (Q_in : G.Domain → Prop) (hQ : ∀ t, Q_in t → Sat enc Cd.Q qA (Cd.qenc t))
    (hb : ∀ b : aOut.denote, Sat enc aOut bA b) {X : Type} (Inv : Nat → X → R.σ.denote → Prop) :
    let Reach := NatReach enc R qFuel σA
    compFitsW w enc A R.init (.cons x .nil) ∧
    (∀ n t snap s, n < qFuel → Q_in t → Inv (n + 1) snap s → Reach (n + 1) s →
      compFitsW w enc A R.handle (.cons s (.cons (Cd.qenc t) .nil))) ∧
    (∀ n snap s b, n ≤ qFuel → Inv n snap s → Reach n s →
      compFitsW w enc A R.finish (.cons s (.cons b .nil))) ∧
    (∀ v ∈ gsupp I A (wireEval R.init (.cons x .nil)), Reach qFuel v.2) ∧
    (∀ n s, n < qFuel → Reach (n + 1) s → ∀ t, Q_in t →
      ∀ v ∈ gsupp I A (wireEval R.handle (.cons s (.cons (Cd.qenc t) .nil))), Reach n v.2) := by
  have sI := aComp_sound w enc A H Gh hH hS hA R.init (.cons xA .nil) (.cons x .nil) (envSat_cons enc hx trivial) hok.init_ok
  have hStep := fun n s (hn : n < qFuel) (hs : NatReach enc R qFuel σA (n + 1) s) t (ht : Q_in t) =>
    aComp_sound w enc A H Gh hH hS hA R.handle (.cons (σA (qFuel - (n + 1))) (.cons qA .nil))
      (.cons s (.cons (Cd.qenc t) .nil)) (envSat_cons enc hs (envSat_cons enc (hQ t ht) trivial)) (hok.step_ok _ (by omega))
  refine ⟨sI.1, fun n t _ s hn ht _ hs => (hStep n s hn hs t ht).1,
    fun n _ s b hn _ hs => (aComp_sound w enc A H Gh hH hS hA R.finish (.cons (σA (qFuel - n)) (.cons bA .nil))
      (.cons s (.cons b .nil)) (envSat_cons enc hs (envSat_cons enc (hb b) trivial)) (hok.fin_ok _ (by omega))).1,
    fun v hv => by show Sat enc R.σ (σA (qFuel - qFuel)) v.2; rw [Nat.sub_self]; exact sat_mono enc R.σ _ _ v.2 hok.init_out (sI.2 v hv).2,
    fun n s hn hs t ht v hv => by
      show Sat enc R.σ (σA (qFuel - n)) v.2; rw [show qFuel - n = qFuel - (n + 1) + 1 by omega]
      exact sat_mono enc R.σ _ _ v.2 (hok.step_out _ (by omega)) ((hStep n s hn hs t ht).2 v hv).2⟩

end Computational.Proofs.WordRAM.Compile.NatRangeReach
