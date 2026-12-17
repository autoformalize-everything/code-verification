/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Transfer.CallLoopCore
public import ProofLib.VDec.Extract.MonadicRefines
public import ProofLib.VDec.Transfer.Imperative

/-!
# Call-Containing `MProg` Loops & Stack-Alloca Value Promotion (`VDec.Transfer.CallLoop`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Re-exports `VDec.Transfer.CallLoopCore` together with ARM64 `MProgOk`
  specializations for call-containing loops and stack-alloca value promotion.
-/

public section

set_option autoImplicit false

namespace VDec.Transfer

open Arm64 AtomSep VDec.IR VDec.Extract VDec.High

theorem whileStepMCtx_ok_rw {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {Ctx σ ρ : Type} (ctx : Ctx)
    (step : Ctx → σ → MProg (VDec.High.LoopStep σ ρ))
    (Inv : σ → List RWRegion → SepProp)
    (meas : σ → List RWRegion → Nat)
    (Post : ρ → List RWRegion → SepProp)
    (hstep : ∀ s rw,
      MProgOk callees ro tailPost (step ctx s) rw (Inv s rw)
        (fun res rw' =>
          rwRegionsOwn rw' ∗ regionsOwn ro ∗
            match res with
            | .cont s' => ⌜meas s' rw' < meas s rw⌝ ∗ Inv s' rw'
            | .done r => Post r rw') tailReclaim)
    {fuel : Nat} {s : σ} {rw : List RWRegion}
    (hfuel : meas s rw < fuel) :
    MProgOk callees ro tailPost (whileStepMCtx ctx step fuel s) rw (Inv s rw)
      (fun r rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ Post r rw') tailReclaim :=
  whileStepM_ok_rw (step ctx) Inv meas Post hstep hfuel

theorem whileStepMCtx_ok {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {Ctx σ ρ : Type} (ctx : Ctx)
    (step : Ctx → σ → MProg (VDec.High.LoopStep σ ρ))
    (Inv : σ → List RWRegion → SepProp)
    (meas : σ → Nat)
    (Post : ρ → List RWRegion → SepProp)
    (hstep : ∀ s rw,
      MProgOk callees ro tailPost (step ctx s) rw (Inv s rw)
        (fun res rw' =>
          rwRegionsOwn rw' ∗ regionsOwn ro ∗
            match res with
            | .cont s' => ⌜meas s' < meas s⌝ ∗ Inv s' rw'
            | .done r => Post r rw') tailReclaim)
    {fuel : Nat} {s : σ} {rw : List RWRegion}
    (hfuel : meas s < fuel) :
    MProgOk callees ro tailPost (whileStepMCtx ctx step fuel s) rw (Inv s rw)
      (fun r rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ Post r rw') tailReclaim :=
  whileStepM_ok (step ctx) Inv meas Post hstep hfuel

theorem MProgOk.whileStepMCtx_inv {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {Ctx σ ρ : Type} (ctx : Ctx)
    (step : Ctx → σ → MProg (VDec.High.LoopStep σ ρ))
    (Inv : σ → List RWRegion → SepProp)
    (meas : σ → Nat)
    (Post : ρ → List RWRegion → SepProp)
    (hstep : ∀ s rw,
      MProgOk callees ro tailPost (step ctx s) rw (Inv s rw)
        (fun res rw' =>
          rwRegionsOwn rw' ∗ regionsOwn ro ∗
            match res with
            | .cont s' => ⌜meas s' < meas s⌝ ∗ Inv s' rw'
            | .done r => Post r rw') tailReclaim)
    {fuel : Nat} {s : σ} {rw : List RWRegion}
    (hfuel : meas s < fuel) :
    MProgOk callees ro tailPost (whileStepMCtx ctx step fuel s) rw (Inv s rw)
      (fun r rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ Post r rw') tailReclaim :=
  whileStepMCtx_ok ctx step Inv meas Post hstep hfuel

theorem MProgOk.whileCallLoop_ok {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {σ ρ γ : Type}
    (f : Nat → σ → MProg γ)
    (step : σ → MProg (LoopStep σ ρ))
    (exitCont : ρ → MProg γ)
    (exitFuel : Nat)
    (Inv : σ → List RWRegion → SepProp)
    (meas : σ → List RWRegion → Nat)
    (Post : ρ → List RWRegion → SepProp)
    {Q : γ → List RWRegion → SepProp}
    (hstep_ref : ∀ fuel s,
      MProgTypedRefines
        ((step s).bind fun
          | .cont s' => f (fuel + exitFuel) s'
          | .done r => exitCont r)
        (f (fuel + exitFuel + 1) s))
    (hbody : ∀ s rw,
      MProgOk callees ro tailPost (step s) rw (Inv s rw)
        (fun res rw' =>
          rwRegionsOwn rw' ∗ regionsOwn ro ∗
            match res with
            | .cont s' => ⌜meas s' rw' < meas s rw⌝ ∗ Inv s' rw'
            | .done r => Post r rw') tailReclaim)
    (hexit : ∀ r rw', MProgOk callees ro tailPost (exitCont r) rw' (Post r rw') Q tailReclaim)
    {fuel : Nat} {s : σ} {rw : List RWRegion}
    (hfuel : meas s rw + exitFuel < fuel) :
    MProgOk callees ro tailPost (f fuel s) rw (Inv s rw) Q tailReclaim :=
  mprogOk_ofW (MProgOkW.whileCallLoop_ok (W := arm64VDecWorld) (callees := callees.toW)
    f step exitCont exitFuel Inv meas Post hstep_ref
    (fun s rw => by
      have h := mprogOk_toW (hbody s rw)
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
      exact h)
    (fun r rw' => mprogOk_toW (hexit r rw')) hfuel)

theorem MProgOk.forCallCountdown_ok {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {σ ρ γ : Type}
    (f : Nat → Nat → σ → MProg γ)
    (iterBody : Nat → σ → MProg (σ × ρ))
    (exitCont : ρ → MProg γ)
    (exitFuel : Nat)
    (Inv : Nat → σ → List RWRegion → SepProp)
    (Post : ρ → List RWRegion → SepProp)
    {Q : γ → List RWRegion → SepProp}
    (bound : Nat)
    (hstep_ref : ∀ fuel rem s, 0 < rem → rem ≤ bound →
      MProgTypedRefines
        ((iterBody rem s).bind fun (s', r) =>
          if rem = 1 then exitCont r else f (fuel + exitFuel) (rem - 1) s')
        (f (fuel + exitFuel + 1) rem s))
    (hbody : ∀ rem s rw, 0 < rem → rem ≤ bound →
      MProgOk callees ro tailPost (iterBody rem s) rw (Inv rem s rw)
        (fun (s', r) rw' =>
          rwRegionsOwn rw' ∗ regionsOwn ro ∗
            if rem = 1 then Post r rw' else Inv (rem - 1) s' rw') tailReclaim)
    (hexit : ∀ r rw', MProgOk callees ro tailPost (exitCont r) rw' (Post r rw') Q tailReclaim)
    {fuel rem : Nat} {s : σ} {rw : List RWRegion}
    (hpos : 0 < rem)
    (hbound : rem ≤ bound)
    (hfuel : rem + exitFuel < fuel) :
    MProgOk callees ro tailPost (f fuel rem s) rw (Inv rem s rw) Q tailReclaim :=
  mprogOk_ofW (MProgOkW.forCallCountdown_ok (W := arm64VDecWorld) (callees := callees.toW)
    f iterBody exitCont exitFuel Inv Post bound hstep_ref
    (fun rem s rw hp hb => by
      have h := mprogOk_toW (hbody rem s rw hp hb)
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
      exact h)
    (fun r rw' => mprogOk_toW (hexit r rw')) hpos hbound hfuel)

theorem MProgOk.call_alloca_out {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {sym : SymId} {args : List Val} {rc : Nat} {k : List Val → MProg α}
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {rwRest : List RWRegion}
    {P : SepProp} {Q : α → List RWRegion → SepProp}
    {spec : IRCallSpec} {sz : Nat} {outBs : List (BitVec 8)}
    {PostVal : List Val → Prop}
    (hlen : obs.length = sz)
    (hcall : callees.hasCall sym spec)
    (hpre : ptsToUninit base sz ⊢ |==> spec.pre args)
    (hpost : ∀ rv : List Val, WellTypedRetVals rc rv →
      spec.post args rv ⊢ |==> (⌜PostVal rv⌝ ∗ ptsTo base .full outBs))
    (hk : ∀ rv : List Val, WellTypedRetVals rc rv → PostVal rv →
      MProgOk callees ro tailPost (k rv) (RWRegion.init base outBs :: rwRest) P Q tailReclaim) :
    MProgOk callees ro tailPost (.call sym args rc k) ((base, obs) :: rwRest) P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.call_alloca_out (W := arm64VDecWorld) (callees := callees.toW)
    (spec := spec.toW) hlen hcall hpre hpost (fun rv hwt hpv => mprogOk_toW (hk rv hwt hpv)))

theorem MProgOk.call_alloca_inout {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {sym : SymId} {args : List Val} {rc : Nat} {k : List Val → MProg α}
    {base : BitVec 64} {inBs outBs : List (BitVec 8)} {rwRest : List RWRegion}
    {P : SepProp} {Q : α → List RWRegion → SepProp}
    {spec : IRCallSpec} {PostVal : List Val → Prop}
    (hcall : callees.hasCall sym spec)
    (hpre : ptsTo base .full inBs ⊢ |==> spec.pre args)
    (hpost : ∀ rv : List Val, WellTypedRetVals rc rv →
      spec.post args rv ⊢ |==> (⌜PostVal rv⌝ ∗ ptsTo base .full outBs))
    (hk : ∀ rv : List Val, WellTypedRetVals rc rv → PostVal rv →
      MProgOk callees ro tailPost (k rv) (RWRegion.init base outBs :: rwRest) P Q tailReclaim) :
    MProgOk callees ro tailPost (.call sym args rc k) (RWRegion.init base inBs :: rwRest) P Q
      tailReclaim :=
  mprogOk_ofW (MProgOkW.call_alloca_inout (W := arm64VDecWorld) (callees := callees.toW)
    (spec := spec.toW) hcall hpre hpost (fun rv hwt hpv => mprogOk_toW (hk rv hwt hpv)))

theorem MProgOk.call_sret_struct {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {S α : Type}
    {codec : StructCodec S}
    {sym : SymId} {args : List Val} {rc : Nat} {k : List Val → MProg α}
    {base : BitVec 64} {obs : List (Option (BitVec 8))} {rwRest : List RWRegion}
    {P : SepProp} {Q : α → List RWRegion → SepProp}
    {spec : IRCallSpec} {PostVal : List Val → S → Prop}
    (hlen : obs.length = codec.size)
    (hcall : callees.hasCall sym spec)
    (hpre : ptsToUninit base codec.size ⊢ |==> spec.pre args)
    (hpost : ∀ rv : List Val, WellTypedRetVals rc rv →
      spec.post args rv ⊢ |==> (∃ₛ v : S, ⌜PostVal rv v⌝ ∗ structOwn codec base v))
    (hk : ∀ (rv : List Val) (v : S), WellTypedRetVals rc rv → PostVal rv v →
      MProgOk callees ro tailPost (k rv) ((base, codec.encode v) :: rwRest) P Q tailReclaim) :
    MProgOk callees ro tailPost (.call sym args rc k) ((base, obs) :: rwRest) P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.call_sret_struct (W := arm64VDecWorld) (callees := callees.toW)
    (codec := codec) (spec := spec.toW) hlen hcall hpre
    (fun rv hwt => by
      have h := hpost rv hwt
      simp only [structOwnW, structOwn, rwBytesOwnW_arm64_eq] at h ⊢
      exact h)
    (fun rv v hwt hpv => mprogOk_toW (hk rv v hwt hpv)))

theorem MProgOk.withLocalAllocaM {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {ab : AllocaId → BitVec 64} {sz : Nat}
    {p : MProg α} {rwCaller : List RWRegion} {P : SepProp}
    {post : α → SepProp}
    (hp : MProgOk callees ro tailPost p (RWRegion.uninit (ab 0) sz :: rwCaller) P
      (fun a rw' =>
        match rw' with
        | (base', obs') :: _ =>
            ⌜base' = ab 0 ∧ obs'.length = sz⌝ ∗ rwBytesOwn base' obs' ∗ post a
        | [] => ⌜False⌝) tailReclaim) :
    MProgOk callees ro tailPost p (allocasToRWRegions ab [sz] 0 ++ rwCaller) P
      (fun a _ => post a ∗ allocasUninit ab [sz] 0) tailReclaim := by
  have h := MProgOkW.withLocalAllocaM (W := arm64VDecWorld) (callees := callees.toW) (post := post)
    (by
      have hpW := mprogOk_toW hp
      have heq : (fun (a : α) (rw' : List RWRegion) =>
          match rw' with
          | (base', obs') :: _ =>
              ⌜base' = ab 0 ∧ obs'.length = sz⌝ ∗ rwBytesOwn base' obs' ∗ post a
          | [] => ⌜False⌝) =
        (fun (a : α) (rw' : List RWRegion) =>
          match rw' with
          | (base', obs') :: _ =>
              arm64VDecWorld.sepConj (arm64VDecWorld.pure (base' = ab 0 ∧ obs'.length = sz))
                (arm64VDecWorld.sepConj (rwBytesOwnW arm64VDecWorld base' obs') (post a))
          | [] => arm64VDecWorld.pure False) := by
        funext a rw'; cases rw' with
        | nil => rfl
        | cons hd _ => simp only [rwBytesOwnW_arm64_eq]; rfl
      exact heq ▸ hpW)
  have h2 : MProgOk callees ro tailPost p (allocasToRWRegions ab [sz] 0 ++ rwCaller) P
      (fun a _ => post a ∗ allocasUninitW arm64VDecWorld ab [sz] 0) tailReclaim :=
    mprogOk_ofW h
  simpa only [allocasUninitW_arm64_eq] using h2

theorem MProgOk.ret_alloca1 {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type} {a : α}
    {ab : AllocaId → BitVec 64} {sz : Nat}
    {obs : List (Option (BitVec 8))} {rwCaller : List RWRegion}
    {P : SepProp} {post : α → SepProp}
    (hlen : obs.length = sz)
    (hpost : rwRegionsOwn rwCaller ∗ regionsOwn ro ∗ P ⊢ |==> post a) :
    MProgOk callees ro tailPost (.ret a) ((ab 0, obs) :: rwCaller) P
      (fun x rw' =>
        match rw' with
        | (base', obs') :: _ =>
            ⌜base' = ab 0 ∧ obs'.length = sz⌝ ∗ rwBytesOwn base' obs' ∗ post x
        | [] => ⌜False⌝) tailReclaim := by
  have h := mprogOk_ofW (MProgOkW.ret_alloca1 (W := arm64VDecWorld) (callees := callees.toW)
    (tailPost := tailPost) (tailReclaim := tailReclaim) (ab := ab) (post := post) hlen
    (by simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]; exact hpost))
  have heq : (fun (x : α) (rw' : List RWRegion) =>
      match rw' with
      | (base', obs') :: _ =>
          arm64VDecWorld.sepConj (arm64VDecWorld.pure (base' = ab 0 ∧ obs'.length = sz))
            (arm64VDecWorld.sepConj (rwBytesOwnW arm64VDecWorld base' obs') (post x))
      | [] => arm64VDecWorld.pure False) =
    (fun (x : α) (rw' : List RWRegion) =>
      match rw' with
      | (base', obs') :: _ =>
          ⌜base' = ab 0 ∧ obs'.length = sz⌝ ∗ rwBytesOwn base' obs' ∗ post x
      | [] => ⌜False⌝) := by
    funext x rw'; cases rw' with
    | nil => rfl
    | cons hd _ => simp only [rwBytesOwnW_arm64_eq]; rfl
  exact heq ▸ h

theorem MProgOk.withSretStructM {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {S α : Type}
    (codec : StructCodec S)
    {ab : AllocaId → BitVec 64}
    {sym : SymId} {args : List Val} {rc : Nat} {k : List Val → MProg α}
    {rwCaller : List RWRegion} {P : SepProp} {post : α → SepProp}
    {spec : IRCallSpec} {PostVal : List Val → S → Prop}
    (hcall : callees.hasCall sym spec)
    (hpre : ptsToUninit (ab 0) codec.size ⊢ |==> spec.pre args)
    (hpost : ∀ rv : List Val, WellTypedRetVals rc rv →
      spec.post args rv ⊢ |==> (∃ₛ v : S, ⌜PostVal rv v⌝ ∗ structOwn codec (ab 0) v))
    (hk : ∀ (rv : List Val) (v : S), WellTypedRetVals rc rv → PostVal rv v →
      MProgOk callees ro tailPost (k rv) ((ab 0, codec.encode v) :: rwCaller) P
        (fun a rw' =>
          match rw' with
          | (base', obs') :: _ =>
              ⌜base' = ab 0 ∧ obs'.length = codec.size⌝ ∗ rwBytesOwn base' obs' ∗ post a
          | [] => ⌜False⌝) tailReclaim) :
    MProgOk callees ro tailPost (.call sym args rc k)
      (allocasToRWRegions ab [codec.size] 0 ++ rwCaller) P
      (fun a _ => post a ∗ allocasUninit ab [codec.size] 0) tailReclaim :=
  MProgOk.withLocalAllocaM <|
    MProgOk.call_sret_struct (codec := codec) (by simp) hcall hpre hpost hk

end VDec.Transfer
