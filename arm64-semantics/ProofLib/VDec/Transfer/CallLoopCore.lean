/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.MonadicRefinesCore
public import ProofLib.VDec.Transfer.ImperativeCore

/-!
# Architecture-Neutral Call-Containing `MProg` Loops & Stack-Alloca Promotion (`VDec.Transfer.CallLoopCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Architecture-neutral core of `VDec.Transfer.CallLoop` (zero `AtomSep`/`SepProp`
  imports): provides context-factored `whileStepMCtx`, call-containing loop refinement bridges
  (`whileStepM_typedRefines_of_rec`, `whileStepM_typedRefines_of_rec_k`,
  `whileStepMCtx_typedRefines_of_rec_k`), structured Hoare rules (`MProgOkW.whileCallLoop_ok`,
  `MProgOkW.forCallCountdown_ok`), and scoped stack-alloca value promotion
  (`setRWAt`, `MProgOkW.call_alloca_out`, `MProgOkW.call_alloca_inout`,
  `MProgOkW.call_sret_struct`, `MProgOkW.withLocalAllocaM`, `MProgOkW.ret_alloca1`,
  `MProgOkW.withSretStructM`) for any `W : VDecWorld`.
-/

public section

set_option autoImplicit false

namespace VDec.Transfer

open AsmCore VDec.IR VDec.Extract VDec.High

/-! ## Context-Factored `whileStepMCtx` -/

/-- Context-factored `whileStepM`: holds read-only loop-invariant context `ctx : Ctx` outside
    the mutable loop state `σ`, reducing definitionally (`rfl`) to `whileStepM (step ctx)`. -/
@[expose] def whileStepMCtx {Ctx σ ρ : Type} (ctx : Ctx)
    (step : Ctx → σ → MProg (VDec.High.LoopStep σ ρ)) (fuel : Nat) (init : σ) : MProg ρ :=
  whileStepM (step ctx) fuel init

theorem whileStepMCtx_eq_whileStepM {Ctx σ ρ : Type} (ctx : Ctx)
    (step : Ctx → σ → MProg (VDec.High.LoopStep σ ρ)) (fuel : Nat) (init : σ) :
    whileStepMCtx ctx step fuel init = whileStepM (step ctx) fuel init := rfl

@[simp] theorem whileStepMCtx_zero {Ctx σ ρ : Type} (ctx : Ctx)
    (step : Ctx → σ → MProg (VDec.High.LoopStep σ ρ)) (s : σ) :
    whileStepMCtx ctx step 0 s = .fail := rfl

@[simp] theorem whileStepMCtx_succ {Ctx σ ρ : Type} (ctx : Ctx)
    (step : Ctx → σ → MProg (VDec.High.LoopStep σ ρ)) (fuel : Nat) (s : σ) :
    whileStepMCtx ctx step (fuel + 1) s =
      (step ctx s).bind (fun
        | .cont s' => whileStepMCtx ctx step fuel s'
        | .done r => .ret r) := rfl

theorem whileStepMCtx_congr {Ctx σ ρ : Type} (ctx : Ctx)
    (step₁ step₂ : Ctx → σ → MProg (VDec.High.LoopStep σ ρ))
    (hstep : ∀ s, step₁ ctx s = step₂ ctx s) (fuel : Nat) (s : σ) :
    whileStepMCtx ctx step₁ fuel s = whileStepMCtx ctx step₂ fuel s :=
  whileStepM_congr (step₁ ctx) (step₂ ctx) hstep fuel s

theorem whileStepMCtx_ok_rwW {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {Ctx σ ρ : Type} (ctx : Ctx)
    (step : Ctx → σ → MProg (VDec.High.LoopStep σ ρ))
    (Inv : σ → List RWRegion → W.Prop_)
    (meas : σ → List RWRegion → Nat)
    (Post : ρ → List RWRegion → W.Prop_)
    (hstep : ∀ s rw,
      MProgOkW W callees ro tailPost (step ctx s) rw (Inv s rw)
        (fun res rw' =>
          W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
            (match res with
            | .cont s' => W.sepConj (W.pure (meas s' rw' < meas s rw)) (Inv s' rw')
            | .done r => Post r rw'))) tailReclaim)
    {fuel : Nat} {s : σ} {rw : List RWRegion}
    (hfuel : meas s rw < fuel) :
    MProgOkW W callees ro tailPost (whileStepMCtx ctx step fuel s) rw (Inv s rw)
      (fun r rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) (Post r rw')))
      tailReclaim :=
  whileStepM_ok_rwW (step ctx) Inv meas Post hstep hfuel

theorem whileStepMCtx_okW {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {Ctx σ ρ : Type} (ctx : Ctx)
    (step : Ctx → σ → MProg (VDec.High.LoopStep σ ρ))
    (Inv : σ → List RWRegion → W.Prop_)
    (meas : σ → Nat)
    (Post : ρ → List RWRegion → W.Prop_)
    (hstep : ∀ s rw,
      MProgOkW W callees ro tailPost (step ctx s) rw (Inv s rw)
        (fun res rw' =>
          W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
            (match res with
            | .cont s' => W.sepConj (W.pure (meas s' < meas s)) (Inv s' rw')
            | .done r => Post r rw'))) tailReclaim)
    {fuel : Nat} {s : σ} {rw : List RWRegion}
    (hfuel : meas s < fuel) :
    MProgOkW W callees ro tailPost (whileStepMCtx ctx step fuel s) rw (Inv s rw)
      (fun r rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) (Post r rw')))
      tailReclaim :=
  whileStepM_okW (step ctx) Inv meas Post hstep hfuel

theorem MProgOkW.whileStepMCtx_inv {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {Ctx σ ρ : Type} (ctx : Ctx)
    (step : Ctx → σ → MProg (VDec.High.LoopStep σ ρ))
    (Inv : σ → List RWRegion → W.Prop_)
    (meas : σ → Nat)
    (Post : ρ → List RWRegion → W.Prop_)
    (hstep : ∀ s rw,
      MProgOkW W callees ro tailPost (step ctx s) rw (Inv s rw)
        (fun res rw' =>
          W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
            (match res with
            | .cont s' => W.sepConj (W.pure (meas s' < meas s)) (Inv s' rw')
            | .done r => Post r rw'))) tailReclaim)
    {fuel : Nat} {s : σ} {rw : List RWRegion}
    (hfuel : meas s < fuel) :
    MProgOkW W callees ro tailPost (whileStepMCtx ctx step fuel s) rw (Inv s rw)
      (fun r rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro) (Post r rw')))
      tailReclaim :=
  whileStepMCtx_okW ctx step Inv meas Post hstep hfuel

/-! ## Call-Containing Structured `whileStepM` Loops -/

/-- Refinement bridge connecting any 1-fuel-per-iteration call-containing recursive function
    `f : Nat → σ → MProg γ` with exit fuel `exitFuel` to a clean, fuel-free `whileStepM` loop
    bound to `exitCont`. -/
theorem whileStepM_typedRefines_of_rec {σ ρ γ : Type}
    (f : Nat → σ → MProg γ)
    (step : σ → MProg (LoopStep σ ρ))
    (exitCont : ρ → MProg γ)
    (exitFuel : Nat)
    (hstep : ∀ fuel s,
      MProgTypedRefines
        ((step s).bind fun
          | .cont s' => f (fuel + exitFuel) s'
          | .done r => exitCont r)
        (f (fuel + exitFuel + 1) s)) :
    ∀ (iters : Nat) (s : σ),
      MProgTypedRefines ((whileStepM step iters s).bind exitCont) (f (iters + exitFuel) s)
  | 0, _ => .fail_left _
  | iters + 1, s => by
      simp only [whileStepM_succ, MProg.bind_assoc]
      have h1 : MProgTypedRefines
          ((step s).bind fun a =>
            (match a with
              | .cont s' => whileStepM step iters s'
              | .done r => .ret r).bind exitCont)
          ((step s).bind fun
            | .cont s' => f (iters + exitFuel) s'
            | .done r => exitCont r) := by
        refine MProgTypedRefines.bind_congr (.refl _) fun res => ?_
        cases res with
        | cont s' => exact whileStepM_typedRefines_of_rec f step exitCont exitFuel hstep iters s'
        | done r => simpa only [MProg.ret_bind] using .refl (exitCont r)
      have h2 := hstep iters s
      have heq : iters + 1 + exitFuel = iters + exitFuel + 1 := by omega
      rw [heq]
      exact .trans h1 h2

/-- Multi-block (`k`-fuel-per-iteration) variant of `whileStepM_typedRefines_of_rec`. -/
theorem whileStepM_typedRefines_of_rec_k {σ ρ γ : Type}
    (f : Nat → σ → MProg γ)
    (step : σ → MProg (LoopStep σ ρ))
    (exitCont : ρ → MProg γ)
    (k exitFuel : Nat)
    (hstep : ∀ fuel s,
      MProgTypedRefines
        ((step s).bind fun
          | .cont s' => f (fuel + exitFuel) s'
          | .done r => exitCont r)
        (f (fuel + exitFuel + k) s)) :
    ∀ (iters : Nat) (s : σ),
      MProgTypedRefines ((whileStepM step iters s).bind exitCont) (f (iters * k + exitFuel) s)
  | 0, _ => .fail_left _
  | iters + 1, s => by
      simp only [whileStepM_succ, MProg.bind_assoc]
      have h1 : MProgTypedRefines
          ((step s).bind fun a =>
            (match a with
              | .cont s' => whileStepM step iters s'
              | .done r => .ret r).bind exitCont)
          ((step s).bind fun
            | .cont s' => f (iters * k + exitFuel) s'
            | .done r => exitCont r) := by
        refine MProgTypedRefines.bind_congr (.refl _) fun res => ?_
        cases res with
        | cont s' =>
            exact whileStepM_typedRefines_of_rec_k f step exitCont k exitFuel hstep iters s'
        | done r => simpa only [MProg.ret_bind] using .refl (exitCont r)
      have h2 := hstep (iters * k) s
      have heq : (iters + 1) * k + exitFuel = iters * k + exitFuel + k := by
        rw [Nat.succ_mul]; omega
      rw [heq]
      exact .trans h1 h2

/-- Context-factored multi-block (`k`-fuel-per-iteration) variant of
    `whileStepM_typedRefines_of_rec_k`. -/
theorem whileStepMCtx_typedRefines_of_rec_k {Ctx σ ρ γ : Type} (ctx : Ctx)
    (f : Nat → σ → MProg γ)
    (step : Ctx → σ → MProg (LoopStep σ ρ))
    (exitCont : ρ → MProg γ)
    (k exitFuel : Nat)
    (hstep : ∀ fuel s,
      MProgTypedRefines
        ((step ctx s).bind fun
          | .cont s' => f (fuel + exitFuel) s'
          | .done r => exitCont r)
        (f (fuel + exitFuel + k) s))
    (iters : Nat) (s : σ) :
    MProgTypedRefines ((whileStepMCtx ctx step iters s).bind exitCont) (f (iters * k + exitFuel) s) :=
  whileStepM_typedRefines_of_rec_k f (step ctx) exitCont k exitFuel hstep iters s

/-- Structured Hoare invariant rule for call-containing loops over `evalMonadicFuel` /
    fuel-indexed monadic SCC functions on any `W : VDecWorld`. -/
theorem MProgOkW.whileCallLoop_ok {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {σ ρ γ : Type}
    (f : Nat → σ → MProg γ)
    (step : σ → MProg (LoopStep σ ρ))
    (exitCont : ρ → MProg γ)
    (exitFuel : Nat)
    (Inv : σ → List RWRegion → W.Prop_)
    (meas : σ → List RWRegion → Nat)
    (Post : ρ → List RWRegion → W.Prop_)
    {Q : γ → List RWRegion → W.Prop_}
    (hstep_ref : ∀ fuel s,
      MProgTypedRefines
        ((step s).bind fun
          | .cont s' => f (fuel + exitFuel) s'
          | .done r => exitCont r)
        (f (fuel + exitFuel + 1) s))
    (hbody : ∀ s rw,
      MProgOkW W callees ro tailPost (step s) rw (Inv s rw)
        (fun res rw' =>
          W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
            (match res with
            | .cont s' => W.sepConj (W.pure (meas s' rw' < meas s rw)) (Inv s' rw')
            | .done r => Post r rw'))) tailReclaim)
    (hexit : ∀ r rw', MProgOkW W callees ro tailPost (exitCont r) rw' (Post r rw') Q tailReclaim)
    {fuel : Nat} {s : σ} {rw : List RWRegion}
    (hfuel : meas s rw + exitFuel < fuel) :
    MProgOkW W callees ro tailPost (f fuel s) rw (Inv s rw) Q tailReclaim := by
  have hiters : fuel = (fuel - exitFuel) + exitFuel := by omega
  rw [hiters]
  refine MProgOkW.of_typedRefines
    (whileStepM_typedRefines_of_rec f step exitCont exitFuel hstep_ref (fuel - exitFuel) s) ?_
  refine MProgOkW.bind (whileStepM_ok_rwW step Inv meas Post hbody (by omega)) ?_
  intro r rw'
  exact hexit r rw'

/-- Specialized counted-loop Hoare rule for call-containing countdown loops on any `W : VDecWorld`. -/
theorem MProgOkW.forCallCountdown_ok {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {σ ρ γ : Type}
    (f : Nat → Nat → σ → MProg γ)
    (iterBody : Nat → σ → MProg (σ × ρ))
    (exitCont : ρ → MProg γ)
    (exitFuel : Nat)
    (Inv : Nat → σ → List RWRegion → W.Prop_)
    (Post : ρ → List RWRegion → W.Prop_)
    {Q : γ → List RWRegion → W.Prop_}
    (bound : Nat)
    (hstep_ref : ∀ fuel rem s, 0 < rem → rem ≤ bound →
      MProgTypedRefines
        ((iterBody rem s).bind fun (s', r) =>
          if rem = 1 then exitCont r else f (fuel + exitFuel) (rem - 1) s')
        (f (fuel + exitFuel + 1) rem s))
    (hbody : ∀ rem s rw, 0 < rem → rem ≤ bound →
      MProgOkW W callees ro tailPost (iterBody rem s) rw (Inv rem s rw)
        (fun (s', r) rw' =>
          W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
            (if rem = 1 then Post r rw' else Inv (rem - 1) s' rw'))) tailReclaim)
    (hexit : ∀ r rw', MProgOkW W callees ro tailPost (exitCont r) rw' (Post r rw') Q tailReclaim)
    {fuel rem : Nat} {s : σ} {rw : List RWRegion}
    (hpos : 0 < rem)
    (hbound : rem ≤ bound)
    (hfuel : rem + exitFuel < fuel) :
    MProgOkW W callees ro tailPost (f fuel rem s) rw (Inv rem s rw) Q tailReclaim := by
  let step : Nat × σ → MProg (LoopStep (Nat × σ) ρ) := fun (rem, s) =>
    if rem = 0 ∨ bound < rem then .fail
    else (iterBody rem s).bind fun (s', r) =>
      if rem = 1 then .ret (.done r) else .ret (.cont (rem - 1, s'))
  have hmain : MProgOkW W callees ro tailPost (f fuel rem s) rw
      (W.sepConj (W.pure (0 < rem ∧ rem ≤ bound)) (Inv rem s rw)) Q tailReclaim :=
    MProgOkW.whileCallLoop_ok
      (f := fun fl (st : Nat × σ) => f fl st.1 st.2)
      (step := step)
      (exitCont := exitCont)
      (exitFuel := exitFuel)
      (Inv := fun (st : Nat × σ) rw =>
        W.sepConj (W.pure (0 < st.1 ∧ st.1 ≤ bound)) (Inv st.1 st.2 rw))
      (meas := fun (st : Nat × σ) _ => st.1)
      (Post := Post)
      (by
        intro fuel' ⟨rem', s'⟩
        by_cases hbad : rem' = 0 ∨ bound < rem'
        · simp only [step, hbad, ↓reduceIte, MProg.fail_bind]; exact .fail_left _
        · simp only [step, hbad, ↓reduceIte, MProg.bind_assoc]
          refine .trans ?_ (hstep_ref fuel' rem' s' (by omega) (by omega))
          refine MProgTypedRefines.bind_congr (.refl _) fun ⟨s'', r''⟩ => ?_
          split <;> simp [MProg.ret_bind] <;> exact .refl _)
      (by
        intro ⟨rem', s'⟩ rw'
        refine MProgOkW.pure_left fun ⟨hrem, hle⟩ => ?_
        have hok : ¬ (rem' = 0 ∨ bound < rem') := by omega
        simp only [step, hok, ↓reduceIte]
        refine MProgOkW.bind (hbody rem' s' rw' hrem hle) ?_
        intro ⟨s'', r''⟩ rw''
        by_cases h1 : rem' = 1
        · simp only [h1, ↓reduceIte]
          exact MProgOkW.ret (W.bupd_intro _)
        · simp only [h1, ↓reduceIte]
          refine MProgOkW.ret (W.entails_trans ?_ (W.bupd_intro _))
          have hlt : rem' - 1 < rem' := by omega
          have hrange' : 0 < rem' - 1 ∧ rem' - 1 ≤ bound := by omega
          dsimp only
          exact W.sepConj_mono_right _ (W.sepConj_mono_right _
            (W.pure_sepConj_intro_left hlt (W.pure_sepConj_intro_left hrange' W.entails_refl))))
      hexit (fuel := fuel) (s := (rem, s)) (rw := rw) hfuel
  exact MProgOkW.conseq_pre (W.pure_sepConj_intro_left ⟨hpos, hbound⟩ W.entails_refl) hmain

/-! ## Stack-Alloca Value Promotion (`withLocalAllocaM`, `withSretStructM`, `call_alloca_*`) -/

/-- Replace the `idx`-th region of `rw` with `reg`. -/
@[expose] def setRWAt (rw : List RWRegion) (idx : Nat) (reg : RWRegion) : List RWRegion :=
  rw.set idx reg

theorem rwRegionShapes_setRWAt {rw : List RWRegion} {idx : Nat} {reg : RWRegion}
    (hi : idx < rw.length)
    (hsh : reg.1 = rw[idx].1 ∧ reg.2.length = rw[idx].2.length) :
    rwRegionShapes (setRWAt rw idx reg) = rwRegionShapes rw := by
  simp only [setRWAt, rwRegionShapes]
  apply List.ext_getElem
  · simp
  · intro k _ _
    simp only [List.getElem_map, List.getElem_set]
    split
    · rename_i heq; subst heq; exact Prod.ext hsh.1 hsh.2
    · rfl

theorem AllocaRegionsMatch_setRWAt {ab : AllocaId → BitVec 64} {allocas : List Nat}
    {rw : List RWRegion} {idx : Nat} {reg : RWRegion}
    (hm : AllocaRegionsMatch ab allocas rw)
    (hi : idx < rw.length)
    (hsh : reg.1 = rw[idx].1 ∧ reg.2.length = rw[idx].2.length) :
    AllocaRegionsMatch ab allocas (setRWAt rw idx reg) :=
  AllocaRegionsMatch_of_shapes (rwRegionShapes_setRWAt hi hsh) hm

/-- Head-alloca out-param call rule (`W.ptsToUninit base sz` → `W.ptsTo base .full outBs`) over
    any `W : VDecWorld`. -/
theorem MProgOkW.call_alloca_out {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {sym : SymId} {args : List Val} {rc : Nat} {k : List Val → MProg α}
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {rwRest : List RWRegion}
    {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {spec : IRCallSpecW W} {sz : Nat} {outBs : List (BitVec 8)}
    {PostVal : List Val → Prop}
    (hlen : obs.length = sz)
    (hcall : callees.hasCall sym spec)
    (hpre : W.Entails (W.ptsToUninit base sz) (W.bupd (spec.pre args)))
    (hpost : ∀ rv : List Val, WellTypedRetVals rc rv →
      W.Entails (spec.post args rv) (W.bupd (W.sepConj (W.pure (PostVal rv)) (W.ptsTo base .full outBs))))
    (hk : ∀ rv : List Val, WellTypedRetVals rc rv → PostVal rv →
      MProgOkW W callees ro tailPost (k rv) (RWRegion.init base outBs :: rwRest) P Q tailReclaim) :
    MProgOkW W callees ro tailPost (.call sym args rc k) ((base, obs) :: rwRest) P Q tailReclaim := by
  refine MProgOkW.call hcall
    (R := W.sepConj (rwRegionsOwnW W rwRest) (W.sepConj (regionsOwnW W ro) P))
    (rwOf := fun _ => RWRegion.init base outBs :: rwRest)
    (pOf := fun rv => W.sepConj (W.pure (PostVal rv)) P) ?_ ?_ ?_
  · simp only [rwRegionsOwnW, W.sepConj_assoc]
    have h1 : W.Entails (rwBytesOwnW W base obs) (W.bupd (spec.pre args)) :=
      W.entails_trans (hlen ▸ rwBytesOwnW_to_ptsToUninit W base obs) (W.bupd_bind hpre)
    exact W.entails_trans (W.sepConj_mono_left _ h1) (W.bupd_frame_r _ _)
  · intro rv hrlen hall
    refine W.entails_trans (W.sepConj_mono_left _ (hpost rv ⟨hrlen, hall⟩))
      (W.entails_trans (W.bupd_frame_r _ _) (W.bupd_mono ?_))
    simp only [rwRegionsOwnW, RWRegion.init]
    have hmove : W.sepConj (W.sepConj (W.pure (PostVal rv)) (W.ptsTo base .full outBs))
        (W.sepConj (rwRegionsOwnW W rwRest) (W.sepConj (regionsOwnW W ro) P)) =
      W.sepConj (W.ptsTo base .full outBs)
        (W.sepConj (rwRegionsOwnW W rwRest)
          (W.sepConj (regionsOwnW W ro) (W.sepConj (W.pure (PostVal rv)) P))) := by
      rw [W.sepConj_assoc, W.sepConj_left_comm (W.pure (PostVal rv)) (W.ptsTo base .full outBs),
        W.sepConj_left_comm (W.pure (PostVal rv)) (rwRegionsOwnW W rwRest),
        W.sepConj_left_comm (W.pure (PostVal rv)) (regionsOwnW W ro)]
    rw [hmove, W.sepConj_assoc]
    exact W.sepConj_mono_left _ (ptsTo_to_rwBytesOwnW W base outBs)
  · intro rv hrlen hall
    exact MProgOkW.pure_left fun hpv => hk rv ⟨hrlen, hall⟩ hpv

/-- Head-alloca in-out call rule (`W.ptsTo base .full inBs` → `W.ptsTo base .full outBs`) over
    any `W : VDecWorld`. -/
theorem MProgOkW.call_alloca_inout {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {sym : SymId} {args : List Val} {rc : Nat} {k : List Val → MProg α}
    {base : BitVec 64} {inBs outBs : List (BitVec 8)} {rwRest : List RWRegion}
    {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {spec : IRCallSpecW W} {PostVal : List Val → Prop}
    (hcall : callees.hasCall sym spec)
    (hpre : W.Entails (W.ptsTo base .full inBs) (W.bupd (spec.pre args)))
    (hpost : ∀ rv : List Val, WellTypedRetVals rc rv →
      W.Entails (spec.post args rv) (W.bupd (W.sepConj (W.pure (PostVal rv)) (W.ptsTo base .full outBs))))
    (hk : ∀ rv : List Val, WellTypedRetVals rc rv → PostVal rv →
      MProgOkW W callees ro tailPost (k rv) (RWRegion.init base outBs :: rwRest) P Q tailReclaim) :
    MProgOkW W callees ro tailPost (.call sym args rc k) (RWRegion.init base inBs :: rwRest) P Q
      tailReclaim := by
  refine MProgOkW.call hcall
    (R := W.sepConj (rwRegionsOwnW W rwRest) (W.sepConj (regionsOwnW W ro) P))
    (rwOf := fun _ => RWRegion.init base outBs :: rwRest)
    (pOf := fun rv => W.sepConj (W.pure (PostVal rv)) P) ?_ ?_ ?_
  · simp only [rwRegionsOwnW, RWRegion.init, W.sepConj_assoc]
    have h1 : W.Entails (rwBytesOwnW W base (inBs.map some)) (W.bupd (spec.pre args)) :=
      W.entails_trans (rwBytesOwnW_to_ptsTo W base inBs) hpre
    exact W.entails_trans (W.sepConj_mono_left _ h1) (W.bupd_frame_r _ _)
  · intro rv hrlen hall
    refine W.entails_trans (W.sepConj_mono_left _ (hpost rv ⟨hrlen, hall⟩))
      (W.entails_trans (W.bupd_frame_r _ _) (W.bupd_mono ?_))
    simp only [rwRegionsOwnW, RWRegion.init]
    have hmove : W.sepConj (W.sepConj (W.pure (PostVal rv)) (W.ptsTo base .full outBs))
        (W.sepConj (rwRegionsOwnW W rwRest) (W.sepConj (regionsOwnW W ro) P)) =
      W.sepConj (W.ptsTo base .full outBs)
        (W.sepConj (rwRegionsOwnW W rwRest)
          (W.sepConj (regionsOwnW W ro) (W.sepConj (W.pure (PostVal rv)) P))) := by
      rw [W.sepConj_assoc, W.sepConj_left_comm (W.pure (PostVal rv)) (W.ptsTo base .full outBs),
        W.sepConj_left_comm (W.pure (PostVal rv)) (rwRegionsOwnW W rwRest),
        W.sepConj_left_comm (W.pure (PostVal rv)) (regionsOwnW W ro)]
    rw [hmove, W.sepConj_assoc]
    exact W.sepConj_mono_left _ (ptsTo_to_rwBytesOwnW W base outBs)
  · intro rv hrlen hall
    exact MProgOkW.pure_left fun hpv => hk rv ⟨hrlen, hall⟩ hpv

/-- Typed `StructCodec S` `sret` / out-param call rule over any `W : VDecWorld`. -/
theorem MProgOkW.call_sret_struct {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {S α : Type}
    {codec : StructCodec S}
    {sym : SymId} {args : List Val} {rc : Nat} {k : List Val → MProg α}
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {rwRest : List RWRegion}
    {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {spec : IRCallSpecW W} {PostVal : List Val → S → Prop}
    (hlen : obs.length = codec.size)
    (hcall : callees.hasCall sym spec)
    (hpre : W.Entails (W.ptsToUninit base codec.size) (W.bupd (spec.pre args)))
    (hpost : ∀ rv : List Val, WellTypedRetVals rc rv →
      W.Entails (spec.post args rv)
        (W.bupd (W.sepExists fun v : S => W.sepConj (W.pure (PostVal rv v)) (structOwnW W codec base v))))
    (hk : ∀ (rv : List Val) (v : S), WellTypedRetVals rc rv → PostVal rv v →
      MProgOkW W callees ro tailPost (k rv) ((base, codec.encode v) :: rwRest) P Q tailReclaim) :
    MProgOkW W callees ro tailPost (.call sym args rc k) ((base, obs) :: rwRest) P Q tailReclaim := by
  refine MProgOkW.call hcall
    (R := W.sepConj (rwRegionsOwnW W rwRest) (W.sepConj (regionsOwnW W ro) P))
    (rwOf := fun _ => rwRest)
    (pOf := fun rv => W.sepConj
      (W.sepExists fun v : S => W.sepConj (W.pure (PostVal rv v)) (rwBytesOwnW W base (codec.encode v))) P)
    ?_ ?_ ?_
  · simp only [rwRegionsOwnW, W.sepConj_assoc]
    have h1 : W.Entails (rwBytesOwnW W base obs) (W.bupd (spec.pre args)) :=
      W.entails_trans (hlen ▸ rwBytesOwnW_to_ptsToUninit W base obs) (W.bupd_bind hpre)
    exact W.entails_trans (W.sepConj_mono_left _ h1) (W.bupd_frame_r _ _)
  · intro rv hrlen hall
    refine W.entails_trans (W.sepConj_mono_left _ (hpost rv ⟨hrlen, hall⟩))
      (W.entails_trans (W.bupd_frame_r _ _) (W.bupd_mono ?_))
    have hconv : W.Entails
        (W.sepExists fun v : S => W.sepConj (W.pure (PostVal rv v)) (structOwnW W codec base v))
        (W.sepExists fun v : S => W.sepConj (W.pure (PostVal rv v)) (rwBytesOwnW W base (codec.encode v))) :=
      W.sepExists_elim fun v =>
        W.sepExists_intro v (by rw [structOwnW_eq_rwBytesOwnW]; exact W.entails_refl)
    refine W.entails_trans (W.sepConj_mono_left _ hconv) ?_
    rw [W.sepConj_left_comm _ (rwRegionsOwnW W rwRest),
        W.sepConj_left_comm _ (regionsOwnW W ro)]
    exact W.entails_refl
  · intro rv hrlen hall
    rw [W.sepExists_sepConj_l]
    refine MProgOkW.exists_left fun v => ?_
    rw [W.sepConj_assoc]
    refine MProgOkW.pure_left fun hpv => ?_
    refine MProgOkW.bupd (rw' := (base, codec.encode v) :: rwRest) (P' := P) ?_
      (hk rv v ⟨hrlen, hall⟩ hpv)
    refine W.entails_trans ?_ (W.bupd_intro _)
    simp only [rwRegionsOwnW]
    rw [W.sepConj_assoc,
        W.sepConj_left_comm (regionsOwnW W ro) (rwBytesOwnW W base (codec.encode v)),
        W.sepConj_left_comm (rwRegionsOwnW W rwRest) (rwBytesOwnW W base (codec.encode v))]
    exact W.entails_refl

/-- Scoped local stack-alloca combinator (`withLocalAllocaM`) over any `W : VDecWorld`. -/
theorem MProgOkW.withLocalAllocaM {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {ab : AllocaId → BitVec 64} {sz : Nat}
    {p : MProg α} {rwCaller : List RWRegion} {P : W.Prop_}
    {post : α → W.Prop_}
    (hp : MProgOkW W callees ro tailPost p (RWRegion.uninit (ab 0) sz :: rwCaller) P
      (fun a rw' =>
        match rw' with
        | (base', obs') :: _ =>
            W.sepConj (W.pure (base' = ab 0 ∧ obs'.length = sz))
              (W.sepConj (rwBytesOwnW W base' obs') (post a))
        | [] => W.pure False) tailReclaim) :
    MProgOkW W callees ro tailPost p (allocasToRWRegions ab [sz] 0 ++ rwCaller) P
      (fun a _ => W.sepConj (post a) (allocasUninitW W ab [sz] 0)) tailReclaim := by
  simp only [allocasToRWRegions, List.singleton_append]
  refine MProgOkW.conseq W.entails_refl ?_ (fun _ => W.entails_refl) hp
  intro a rw'
  cases rw' with
  | nil => exact W.pure_elim False.elim
  | cons hd _ =>
      rcases hd with ⟨base', obs'⟩
      refine W.pure_sepConj_elim_left fun ⟨hbase, hlen⟩ => ?_
      subst hbase
      simp only [allocasUninitW, W.sepConj_emp]
      refine W.entails_trans
        (W.sepConj_mono_left (post a) (hlen ▸ rwBytesOwnW_to_ptsToUninit W (ab 0) obs'))
        (W.entails_trans (W.bupd_frame_r _ _) (W.bupd_mono ?_))
      rw [W.sepConj_comm]
      exact W.entails_refl

/-- One-line return rule inside `MProgOkW.withLocalAllocaM` over any `W : VDecWorld`. -/
theorem MProgOkW.ret_alloca1 {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type} {a : α}
    {ab : AllocaId → BitVec 64} {sz : Nat}
    {obs : List (Option (BitVec 8))} {rwCaller : List RWRegion}
    {P : W.Prop_} {post : α → W.Prop_}
    (hlen : obs.length = sz)
    (hpost : W.Entails (W.sepConj (rwRegionsOwnW W rwCaller) (W.sepConj (regionsOwnW W ro) P))
      (W.bupd (post a))) :
    MProgOkW W callees ro tailPost (.ret a) ((ab 0, obs) :: rwCaller) P
      (fun x rw' =>
        match rw' with
        | (base', obs') :: _ =>
            W.sepConj (W.pure (base' = ab 0 ∧ obs'.length = sz))
              (W.sepConj (rwBytesOwnW W base' obs') (post x))
        | [] => W.pure False) tailReclaim := by
  refine MProgOkW.ret ?_
  dsimp only [rwRegionsOwnW]
  rw [W.sepConj_assoc]
  exact W.entails_trans (W.sepConj_mono_right _ hpost)
    (W.entails_trans (W.bupd_frame_l _ _)
      (W.bupd_mono (W.pure_sepConj_intro_left ⟨rfl, hlen⟩ W.entails_refl)))

/-- Scoped `sret` / `&mut tmp` struct value-promotion combinator over any `W : VDecWorld`. -/
theorem MProgOkW.withSretStructM {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {S α : Type}
    (codec : StructCodec S)
    {ab : AllocaId → BitVec 64}
    {sym : SymId} {args : List Val} {rc : Nat} {k : List Val → MProg α}
    {rwCaller : List RWRegion} {P : W.Prop_} {post : α → W.Prop_}
    {spec : IRCallSpecW W} {PostVal : List Val → S → Prop}
    (hcall : callees.hasCall sym spec)
    (hpre : W.Entails (W.ptsToUninit (ab 0) codec.size) (W.bupd (spec.pre args)))
    (hpost : ∀ rv : List Val, WellTypedRetVals rc rv →
      W.Entails (spec.post args rv)
        (W.bupd (W.sepExists fun v : S => W.sepConj (W.pure (PostVal rv v)) (structOwnW W codec (ab 0) v))))
    (hk : ∀ (rv : List Val) (v : S), WellTypedRetVals rc rv → PostVal rv v →
      MProgOkW W callees ro tailPost (k rv) ((ab 0, codec.encode v) :: rwCaller) P
        (fun a rw' =>
          match rw' with
          | (base', obs') :: _ =>
              W.sepConj (W.pure (base' = ab 0 ∧ obs'.length = codec.size))
                (W.sepConj (rwBytesOwnW W base' obs') (post a))
          | [] => W.pure False) tailReclaim) :
    MProgOkW W callees ro tailPost (.call sym args rc k)
      (allocasToRWRegions ab [codec.size] 0 ++ rwCaller) P
      (fun a _ => W.sepConj (post a) (allocasUninitW W ab [codec.size] 0)) tailReclaim :=
  MProgOkW.withLocalAllocaM <|
    MProgOkW.call_sret_struct (codec := codec) (by simp) hcall hpre hpost hk

end VDec.Transfer
