/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Transfer.CrossOptCore
public import ProofLib.VDec.Transfer.Sim
public import ProofLib.VDec.Transfer.AutoEquiv
public import ProofLib.VDec.Extract.MonadicRefines
public import ProofLib.VDec.High.Norm
import ProofLib.Sep.Tactics

/-!
# Cross-Optimization Relational Proof-Sharing Framework (`VDec.Transfer.CrossOpt`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: AArch64 specialization and `AtomSep.AbiCallOk` lifting layer built on the
  architecture-neutral `VDecWorld`-parametric core in `VDec.Transfer.CrossOptCore`:
  1. Thin AArch64 `SepProp` aliases (`MProgOkFCore`, `MProgOkF`, `wpFrameF`, `TailRel`,
     `EnvRelFrame`, `MProgSimEnv`) and `rwRegionsOwn`-phrased combinator wrappers.
  2. End-to-end `AtomSep.AbiCallOk` lifting (`liftFnAtom_crossOpt_monadic_sound`,
     `liftFnAtom_crossOpt_monadic_sret_sound`, plus `_alloca` variants).
  3. AArch64 `vdec_fuse` + `vdec_norm` hook for `vdec_tv_mprog_env`.
-/

public section

set_option autoImplicit false

namespace VDec.Transfer

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract VDec.High

/-! ## 1. AArch64 Specializations of `CrossOptCore` Judgments & Combinators -/

/-- AArch64 specialization of `MProgOkFCoreW`. -/
abbrev MProgOkFCore (callees : CalleeEnv) (ro : List SepRegion)
    (tailPost : List Val → SepProp) (tailReclaim : Option SepProp)
    {α : Type} (p : MProg α) (rw : List RWRegion) (P : SepProp)
    (Q : α → List RWRegion → SepProp) : Prop :=
  MProgOkFCoreW callees.toW ro tailPost tailReclaim p rw P Q

/-- AArch64 specialization of `MProgOkFW`. -/
abbrev MProgOkF (callees : CalleeEnv) (ro : List SepRegion)
    (tailPost : List Val → SepProp := fun _ => ⌜False⌝)
    {α : Type} (p : MProg α) (rw : List RWRegion) (P : SepProp)
    (Q : α → List RWRegion → SepProp)
    (tailReclaim : Option SepProp := none) : Prop :=
  MProgOkFW callees.toW ro tailPost p rw P Q tailReclaim

/-- AArch64 specialization of `wpFrameFW`. -/
abbrev wpFrameF (callees : CalleeEnv) (ro : List SepRegion)
    (tailPost : List Val → SepProp) {β : Type}
    (k : MProg β) (rw : List RWRegion) (Q : β → List RWRegion → SepProp)
    (tailReclaim : Option SepProp := none) : SepProp :=
  wpFrameFW callees.toW ro tailPost k rw Q tailReclaim

/-- AArch64 specialization of `TailRelW`. -/
abbrev TailRel := @TailRelW arm64VDecWorld

/-- AArch64 specialization of `EnvRelFrameW`. -/
abbrev EnvRelFrame := EnvRelFrameW arm64VDecWorld

/-- AArch64 specialization of `MProgSimEnvW`. -/
abbrev MProgSimEnv {α β : Type}
    (calleesSrc calleesBin : CalleeEnv)
    (roSrc roBin : List SepRegion)
    (R_rw : List RWRegion → List RWRegion → Prop)
    (R_val : α → β → Prop)
    (pSrc : MProg α) (pBin : MProg β) : Prop :=
  MProgSimEnvW calleesSrc.toW calleesBin.toW roSrc roBin R_rw R_val pSrc pBin

/-- Soundness bridge from `MProgOkF` to `VDec.Extract.MProgOk` (zero TCB). -/
theorem MProgOkF.to_mprogOk {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P : SepProp}
    {Q : α → List RWRegion → SepProp}
    (h : MProgOkF callees ro tailPost p rw P Q tailReclaim) :
    MProgOk callees ro tailPost p rw P
      (fun a rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ Q a rw') tailReclaim := by
  have hw := mprogOk_ofW (MProgOkFW.to_mprogOkW h)
  simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at hw
  exact hw

theorem MProgOkF.conseq {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost tailPost' : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw : List RWRegion} {P P' : SepProp}
    {Q Q' : α → List RWRegion → SepProp}
    (hpre : P' ⊢ P)
    (hpost : ∀ a rw', Q a rw' ⊢ |==> Q' a rw')
    (htail : ∀ rv, tailPost rv ⊢ tailPost' rv)
    (h : MProgOkF callees ro tailPost p rw P Q tailReclaim) :
    MProgOkF callees ro tailPost' p rw P' Q' tailReclaim :=
  MProgOkFW.conseq hpre hpost htail h

theorem MProgOkF.bind {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α β : Type} {p : MProg α} {f : α → MProg β}
    {rw : List RWRegion} {P : SepProp}
    {Q1 : α → List RWRegion → SepProp} {Q2 : β → List RWRegion → SepProp}
    (hp : MProgOkF callees ro tailPost p rw P Q1 tailReclaim)
    (hk : ∀ a rw', MProgOkF callees ro tailPost (f a) rw' (Q1 a rw') Q2 tailReclaim) :
    MProgOkF callees ro tailPost (p.bind f) rw P Q2 tailReclaim :=
  MProgOkFW.bind hp hk

theorem MProgOkF.of_wpFrameF {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {β : Type}
    {k : MProg β} {rw : List RWRegion} {Q : β → List RWRegion → SepProp} :
    MProgOkF callees ro tailPost k rw (wpFrameF callees ro tailPost k rw Q tailReclaim) Q tailReclaim :=
  MProgOkFW.of_wpFrameF

theorem MProgOkF.bind_inv {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α β : Type}
    {p : MProg α} {f : α → MProg β}
    {rw : List RWRegion} {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hok : MProgOkF callees ro tailPost (p.bind f) rw P Q tailReclaim) :
    MProgOkF callees ro tailPost p rw P
      (fun a rw' => wpFrameF callees ro tailPost (f a) rw' Q tailReclaim) tailReclaim :=
  MProgOkFW.bind_inv hok

theorem MProgOkF.of_evalMProgPure {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {p : MProg α} {rw rw' : List RWRegion} {a : α} {P : SepProp}
    {Q : α → List RWRegion → SepProp}
    (heval : evalMProgPure (sepRegionsToMem ro) p rw = some (a, rw'))
    (hpost : P ⊢ |==> Q a rw') :
    MProgOkF callees ro tailPost p rw P Q tailReclaim :=
  MProgOkFW.of_evalMProgPure heval hpost

theorem MProgOkF.of_typedRefines {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type} {p q : MProg α}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    (href : MProgTypedRefines p q)
    (hok : MProgOkF callees ro tailPost p rw P Q tailReclaim) :
    MProgOkF callees ro tailPost q rw P Q tailReclaim :=
  MProgOkFW.of_typedRefines href hok

theorem MProgOkF.noTail_weaken {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {m : MProg α} {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    (hok : MProgOkF callees ro (fun _ => ⌜False⌝) m rw P Q (some ⌜False⌝)) :
    MProgOkF callees ro tailPost m rw P Q tailReclaim :=
  MProgOkFW.noTail_weaken hok

theorem MProgOkF.whileStepM_ok {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {σ ρ : Type}
    (step : σ → MProg (VDec.High.LoopStep σ ρ))
    (Inv : σ → List RWRegion → SepProp)
    (meas : σ → List RWRegion → Nat)
    (Post : ρ → List RWRegion → SepProp)
    (hstep : ∀ s rw,
      MProgOkF callees ro tailPost (step s) rw (Inv s rw)
        (fun res rw' =>
          match res with
          | .cont s' => ⌜meas s' rw' < meas s rw⌝ ∗ Inv s' rw'
          | .done r => Post r rw') tailReclaim)
    {fuel : Nat} {s : σ} {rw : List RWRegion} (hfuel : meas s rw < fuel) :
    MProgOkF callees ro tailPost (whileStepM step fuel s) rw (Inv s rw) Post tailReclaim :=
  MProgOkFW.whileStepM_ok (W := arm64VDecWorld) step Inv meas Post hstep hfuel

theorem TailRel.refl (tp : List Val → SepProp) (tr : Option SepProp) :
    TailRel tp tp tr tr :=
  TailRelW.refl (W := arm64VDecWorld) tp tr

theorem TailRel.trans {tp1 tp2 tp3 : List Val → SepProp} {tr1 tr2 tr3 : Option SepProp}
    (h12 : TailRel tp1 tp2 tr1 tr2) (h23 : TailRel tp2 tp3 tr2 tr3) :
    TailRel tp1 tp3 tr1 tr3 :=
  TailRelW.trans (W := arm64VDecWorld) h12 h23

theorem TailRel.noTail (tpBin : List Val → SepProp) (trBin : Option SepProp) :
    TailRel (fun _ => ⌜False⌝) tpBin (some ⌜False⌝) trBin :=
  TailRelW.noTail (W := arm64VDecWorld) tpBin trBin

theorem EnvRelFrame.eq (ro : List SepRegion) :
    EnvRelFrame ro ro (Eq : List RWRegion → List RWRegion → Prop) :=
  EnvRelFrameW.eq ro

theorem EnvRelFrame.roAppend {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop}
    (hEF : EnvRelFrame roSrc roBin R_rw) (roExtra : List SepRegion) :
    EnvRelFrame roSrc (roExtra ++ roBin) R_rw :=
  EnvRelFrameW.roAppend hEF roExtra

theorem MProgSimEnv.refl {α : Type} (callees : CalleeEnv) (ro : List SepRegion) (p : MProg α) :
    MProgSimEnv callees callees ro ro Eq Eq p p :=
  MProgSimEnvW.refl callees.toW ro p

theorem MProgSimEnv.comp {α β γ : Type}
    {c1 c2 c3 : CalleeEnv} {ro1 ro2 ro3 : List SepRegion}
    {R_rw1 R_rw2 : List RWRegion → List RWRegion → Prop}
    {R_val1 : α → β → Prop} {R_val2 : β → γ → Prop}
    {p1 : MProg α} {p2 : MProg β} {p3 : MProg γ}
    (h12 : MProgSimEnv c1 c2 ro1 ro2 R_rw1 R_val1 p1 p2)
    (h23 : MProgSimEnv c2 c3 ro2 ro3 R_rw2 R_val2 p2 p3) :
    MProgSimEnv c1 c3 ro1 ro3
      (fun r1 r3 => ∃ r2, R_rw1 r1 r2 ∧ R_rw2 r2 r3)
      (fun a c => ∃ b, R_val1 a b ∧ R_val2 b c)
      p1 p3 :=
  MProgSimEnvW.comp h12 h23

theorem MProgSimEnv.trans {α β γ : Type}
    {c1 c2 c3 : CalleeEnv} {ro1 ro2 ro3 : List SepRegion}
    {R_rw1 R_rw2 R_rw : List RWRegion → List RWRegion → Prop}
    {R_val1 : α → β → Prop} {R_val2 : β → γ → Prop} {R_val : α → γ → Prop}
    {p1 : MProg α} {p2 : MProg β} {p3 : MProg γ}
    (hR_rw_intro : ∀ r1 r3, R_rw r1 r3 → ∃ r2, R_rw1 r1 r2 ∧ R_rw2 r2 r3)
    (hR_rw_elim : ∀ r1 r2 r3, R_rw1 r1 r2 → R_rw2 r2 r3 → R_rw r1 r3)
    (hR_val : ∀ a b c, R_val1 a b → R_val2 b c → R_val a c)
    (h12 : MProgSimEnv c1 c2 ro1 ro2 R_rw1 R_val1 p1 p2)
    (h23 : MProgSimEnv c2 c3 ro2 ro3 R_rw2 R_val2 p2 p3) :
    MProgSimEnv c1 c3 ro1 ro3 R_rw R_val p1 p3 :=
  MProgSimEnvW.trans hR_rw_intro hR_rw_elim hR_val h12 h23

theorem MProgSimEnv.weaken_val {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop}
    {R_val1 R_val2 : α → β → Prop}
    {pSrc : MProg α} {pBin : MProg β}
    (hw : ∀ a b, R_val1 a b → R_val2 a b)
    (hsim : MProgSimEnv cSrc cBin roSrc roBin R_rw R_val1 pSrc pBin) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val2 pSrc pBin :=
  MProgSimEnvW.weaken_val hw hsim

theorem MProgSimEnv.of_eq_left {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    {pSrc₁ pSrc₂ : MProg α} {pBin : MProg β}
    (h : pSrc₁ = pSrc₂)
    (hsim : MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc₂ pBin) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc₁ pBin :=
  MProgSimEnvW.of_eq_left h hsim

theorem MProgSimEnv.of_eq_right {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    {pSrc : MProg α} {pBin₁ pBin₂ : MProg β}
    (h : pBin₁ = pBin₂)
    (hsim : MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc pBin₁) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc pBin₂ :=
  MProgSimEnvW.of_eq_right h hsim

theorem MProgSimEnv.of_typedRefines_left {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    {pSrc₁ pSrc₂ : MProg α} {pBin : MProg β}
    (href : MProgTypedRefines pSrc₁ pSrc₂)
    (hsim : MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc₂ pBin) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc₁ pBin :=
  MProgSimEnvW.of_typedRefines_left href hsim

theorem MProgSimEnv.of_typedRefines_right {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    {pSrc : MProg α} {pBin₁ pBin₂ : MProg β}
    (href : MProgTypedRefines pBin₁ pBin₂)
    (hsim : MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc pBin₁) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc pBin₂ :=
  MProgSimEnvW.of_typedRefines_right href hsim

theorem MProgSimEnv.fail_left {α β : Type}
    (cSrc cBin : CalleeEnv) (roSrc roBin : List SepRegion)
    (R_rw : List RWRegion → List RWRegion → Prop) (R_val : α → β → Prop)
    (pBin : MProg β) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val .fail pBin :=
  MProgSimEnvW.fail_left cSrc.toW cBin.toW roSrc roBin R_rw R_val pBin

theorem MProgSimEnv.ret {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    {a : α} {b : β} (hval : R_val a b) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val (.ret a) (.ret b) :=
  MProgSimEnvW.ret hval

theorem MProgSimEnv.bind {α β α' β' : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop}
    {R_val : α → β → Prop} {R_val' : α' → β' → Prop}
    {pSrc : MProg α} {pBin : MProg β}
    {fSrc : α → MProg α'} {fBin : β → MProg β'}
    (hp : MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc pBin)
    (hf : ∀ a b, R_val a b → MProgSimEnv cSrc cBin roSrc roBin R_rw R_val' (fSrc a) (fBin b)) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val' (pSrc.bind fSrc) (pBin.bind fBin) :=
  MProgSimEnvW.bind hp hf

theorem MProgSimEnv.bind_eq {α α' β' : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val' : α' → β' → Prop}
    {pSrc pBin : MProg α} {fSrc : α → MProg α'} {fBin : α → MProg β'}
    (hp : MProgSimEnv cSrc cBin roSrc roBin R_rw Eq pSrc pBin)
    (hf : ∀ a, MProgSimEnv cSrc cBin roSrc roBin R_rw R_val' (fSrc a) (fBin a)) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val' (pSrc.bind fSrc) (pBin.bind fBin) :=
  MProgSimEnvW.bind_eq hp hf

theorem MProgSimEnv.ite {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    {c : Bool} {pSrc1 pSrc2 : MProg α} {pBin1 pBin2 : MProg β}
    (ht : c = true → MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc1 pBin1)
    (hf : c = false → MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc2 pBin2) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (if c then pSrc1 else pSrc2) (if c then pBin1 else pBin2) :=
  MProgSimEnvW.ite ht hf

theorem MProgSimEnv.ite_congr {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    {c₁ c₂ : Bool} {pSrc1 pSrc2 : MProg α} {pBin1 pBin2 : MProg β}
    (hc : c₁ = c₂)
    (ht : c₁ = true → MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc1 pBin1)
    (hf : c₁ = false → MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc2 pBin2) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (if c₁ then pSrc1 else pSrc2) (if c₂ then pBin1 else pBin2) :=
  MProgSimEnvW.ite_congr hc ht hf

theorem MProgSimEnv.ite_prop {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    {c : Prop} [Decidable c] {pSrc1 pSrc2 : MProg α} {pBin1 pBin2 : MProg β}
    (ht : c → MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc1 pBin1)
    (hf : ¬ c → MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc2 pBin2) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (if c then pSrc1 else pSrc2) (if c then pBin1 else pBin2) :=
  MProgSimEnvW.ite_prop ht hf

theorem MProgSimEnv.ite_prop_congr {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂] {pSrc1 pSrc2 : MProg α} {pBin1 pBin2 : MProg β}
    (hc : c₁ ↔ c₂)
    (ht : c₁ → MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc1 pBin1)
    (hf : ¬ c₁ → MProgSimEnv cSrc cBin roSrc roBin R_rw R_val pSrc2 pBin2) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (if c₁ then pSrc1 else pSrc2) (if c₂ then pBin1 else pBin2) :=
  MProgSimEnvW.ite_prop_congr hc ht hf

theorem MProgSimEnv.undef64 {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    {kSrc : BitVec 64 → MProg α} {kBin : BitVec 64 → MProg β}
    (hk : ∀ v, MProgSimEnv cSrc cBin roSrc roBin R_rw R_val (kSrc v) (kBin v)) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val (.undef64 kSrc) (.undef64 kBin) :=
  MProgSimEnvW.undef64 hk

theorem MProgSimEnv.readMem_rw {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    {addrSrc addrBin : BitVec 64} {w : MemWidth}
    {kSrc : List (BitVec 8) → MProg α} {kBin : List (BitVec 8) → MProg β}
    (hread : ∀ rwSrc rwBin bs, R_rw rwSrc rwBin →
      readStateMem (sepRegionsToMem roSrc) rwSrc addrSrc w = some bs →
      readStateMem (sepRegionsToMem roBin) rwBin addrBin w = some bs)
    (hk : ∀ bs, MProgSimEnv cSrc cBin roSrc roBin R_rw R_val (kSrc bs) (kBin bs)) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (.readMem addrSrc w kSrc) (.readMem addrBin w kBin) :=
  MProgSimEnvW.readMem_rw hread hk

theorem MProgSimEnv.readMem_ro {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    {addrSrc addrBin : BitVec 64} {w : MemWidth} {bs : List (BitVec 8)}
    {kSrc : List (BitVec 8) → MProg α} {kBin : List (BitVec 8) → MProg β}
    (hsrcRead : ∀ rwSrc rwBin, R_rw rwSrc rwBin →
      readStateMem (sepRegionsToMem roSrc) rwSrc addrSrc w = some bs)
    (hbinRead : ∀ rwSrc rwBin, R_rw rwSrc rwBin →
      readStateMem (sepRegionsToMem roBin) rwBin addrBin w = some bs)
    (hk : MProgSimEnv cSrc cBin roSrc roBin R_rw R_val (kSrc bs) (kBin bs)) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (.readMem addrSrc w kSrc) (.readMem addrBin w kBin) :=
  MProgSimEnvW.readMem_ro hsrcRead hbinRead hk

theorem MProgSimEnv.readMem16_rw {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    {addrSrc addrBin : BitVec 64}
    {kSrc : List (BitVec 8) → MProg α} {kBin : List (BitVec 8) → MProg β}
    (hread : ∀ rwSrc rwBin bs, R_rw rwSrc rwBin →
      readStateMem16 (sepRegionsToMem roSrc) rwSrc addrSrc = some bs →
      readStateMem16 (sepRegionsToMem roBin) rwBin addrBin = some bs)
    (hk : ∀ bs, MProgSimEnv cSrc cBin roSrc roBin R_rw R_val (kSrc bs) (kBin bs)) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (.readMem16 addrSrc kSrc) (.readMem16 addrBin kBin) :=
  MProgSimEnvW.readMem16_rw hread hk

theorem MProgSimEnv.readMem32_rw {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    {addrSrc addrBin : BitVec 64}
    {kSrc : List (BitVec 8) → MProg α} {kBin : List (BitVec 8) → MProg β}
    (hread : ∀ rwSrc rwBin bs, R_rw rwSrc rwBin →
      readStateMem32 (sepRegionsToMem roSrc) rwSrc addrSrc = some bs →
      readStateMem32 (sepRegionsToMem roBin) rwBin addrBin = some bs)
    (hk : ∀ bs, MProgSimEnv cSrc cBin roSrc roBin R_rw R_val (kSrc bs) (kBin bs)) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (.readMem32 addrSrc kSrc) (.readMem32 addrBin kBin) :=
  MProgSimEnvW.readMem32_rw hread hk

theorem MProgSimEnv.readMemN_rw {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    {addrSrc addrBin : BitVec 64} {len : Nat}
    {kSrc : List (BitVec 8) → MProg α} {kBin : List (BitVec 8) → MProg β}
    (hread : ∀ rwSrc rwBin bs, R_rw rwSrc rwBin →
      readStateMemN (sepRegionsToMem roSrc) rwSrc addrSrc len = some bs →
      readStateMemN (sepRegionsToMem roBin) rwBin addrBin len = some bs)
    (hk : ∀ bs, MProgSimEnv cSrc cBin roSrc roBin R_rw R_val (kSrc bs) (kBin bs)) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (.readMemN addrSrc len kSrc) (.readMemN addrBin len kBin) :=
  MProgSimEnvW.readMemN_rw hread hk

theorem MProgSimEnv.writeMem {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    {addrSrc addrBin : BitVec 64} {patchSrc patchBin : List (BitVec 8)}
    {kSrc : MProg α} {kBin : MProg β}
    (hwrite : ∀ rwSrc rwBin rwSrc', R_rw rwSrc rwBin →
      writeRWRegions rwSrc addrSrc patchSrc = some rwSrc' →
      ∃ rwBin', writeRWRegions rwBin addrBin patchBin = some rwBin' ∧ R_rw rwSrc' rwBin')
    (hk : MProgSimEnv cSrc cBin roSrc roBin R_rw R_val kSrc kBin) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (.writeMem addrSrc patchSrc kSrc) (.writeMem addrBin patchBin kBin) :=
  MProgSimEnvW.writeMem hwrite hk

theorem MProgSimEnv.call_map {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    (hEF : EnvRelFrame roSrc roBin R_rw)
    {symSrc symBin : SymId} {argsSrc argsBin : List Val} {rc : Nat}
    {kSrc : List Val → MProg α} {kBin : List Val → MProg β}
    (hcallee : ∀ spec, cSrc.hasCall symSrc spec →
      ∃ specBin, cBin.hasCall symBin specBin ∧
        (spec.pre argsSrc ⊢ |==> specBin.pre argsBin) ∧
        (∀ rv, WellTypedRetVals rc rv → specBin.post argsBin rv ⊢ |==> spec.post argsSrc rv))
    (hk : ∀ rv, WellTypedRetVals rc rv →
      MProgSimEnv cSrc cBin roSrc roBin R_rw R_val (kSrc rv) (kBin rv)) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (.call symSrc argsSrc rc kSrc) (.call symBin argsBin rc kBin) :=
  MProgSimEnvW.call_map hEF
    (fun spec hs =>
      let ⟨sb, hcb, h1, h2⟩ := hcallee spec.ofW hs
      ⟨sb.toW, hcb, h1, h2⟩)
    hk

theorem MProgSimEnv.call_map_same_spec {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    (hEF : EnvRelFrame roSrc roBin R_rw)
    {symSrc symBin : SymId} {args : List Val} {rc : Nat}
    {kSrc : List Val → MProg α} {kBin : List Val → MProg β}
    (hcallee : ∀ spec, cSrc.hasCall symSrc spec → cBin.hasCall symBin spec)
    (hk : ∀ rv, WellTypedRetVals rc rv →
      MProgSimEnv cSrc cBin roSrc roBin R_rw R_val (kSrc rv) (kBin rv)) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (.call symSrc args rc kSrc) (.call symBin args rc kBin) :=
  MProgSimEnvW.call_map_same_spec hEF (fun spec hs => hcallee spec.ofW hs) hk

theorem MProgSimEnv.doCall0_map {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop}
    (hEF : EnvRelFrame roSrc roBin R_rw)
    {symSrc symBin : SymId} {args : List Val}
    (hcallee : ∀ spec, cSrc.hasCall symSrc spec → cBin.hasCall symBin spec) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw Eq (doCall0 symSrc args) (doCall0 symBin args) :=
  MProgSimEnvW.doCall0_map hEF (fun spec hs => hcallee spec.ofW hs)

theorem MProgSimEnv.doCall1_map {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop}
    (hEF : EnvRelFrame roSrc roBin R_rw)
    {symSrc symBin : SymId} {args : List Val}
    (hcallee : ∀ spec, cSrc.hasCall symSrc spec → cBin.hasCall symBin spec) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw Eq (doCall1 symSrc args) (doCall1 symBin args) :=
  MProgSimEnvW.doCall1_map hEF (fun spec hs => hcallee spec.ofW hs)

theorem MProgSimEnv.doCall2_map {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop}
    (hEF : EnvRelFrame roSrc roBin R_rw)
    {symSrc symBin : SymId} {args : List Val}
    (hcallee : ∀ spec, cSrc.hasCall symSrc spec → cBin.hasCall symBin spec) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw Eq (doCall2 symSrc args) (doCall2 symBin args) :=
  MProgSimEnvW.doCall2_map hEF (fun spec hs => hcallee spec.ofW hs)

theorem MProgSimEnv.tailCall_map {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    (hEF : EnvRelFrame roSrc roBin R_rw)
    {symSrc symBin : SymId} {argsSrc argsBin : List Val}
    (hcallee : ∀ spec, cSrc.hasCall symSrc spec →
      ∃ specBin, cBin.hasCall symBin specBin ∧
        (spec.pre argsSrc ⊢ |==> specBin.pre argsBin) ∧
        (∀ rv, specBin.post argsBin rv ⊢ spec.post argsSrc rv)) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (.tailCall symSrc argsSrc) (.tailCall symBin argsBin) :=
  MProgSimEnvW.tailCall_map hEF
    (fun spec hs =>
      let ⟨sb, hcb, h1, h2⟩ := hcallee spec.ofW hs
      ⟨sb.toW, hcb, h1, h2⟩)

theorem MProgSimEnv.callNoRet_map {α β : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : α → β → Prop}
    (hEF : EnvRelFrame roSrc roBin R_rw)
    {symSrc symBin : SymId} {argsSrc argsBin : List Val}
    (hcallee : ∀ spec, cSrc.hasCall symSrc spec →
      ∃ specBin, cBin.hasCall symBin specBin ∧
        (spec.pre argsSrc ⊢ |==> specBin.pre argsBin) ∧
        (∀ rv, specBin.post argsBin rv ⊢ ⌜False⌝)) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (.callNoRet symSrc argsSrc) (.callNoRet symBin argsBin) :=
  MProgSimEnvW.callNoRet_map hEF
    (fun spec hs =>
      let ⟨sb, hcb, h1, h2⟩ := hcallee spec.ofW hs
      ⟨sb.toW, hcb, h1, h2⟩)

theorem MProgSimEnv.call_right_spec {α β γ : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : β → γ → Prop}
    {pInline : MProg α} {kSrc : α → MProg β}
    {symBin : SymId} {argsBin : List Val} {rc : Nat} {kBin : List Val → MProg γ}
    {specBin : IRCallSpec} {PostVal : α → List Val → Prop}
    (hcallBin : cBin.hasCall symBin specBin)
    (hstep : ∀ rwSrc rwBin, R_rw rwSrc rwBin →
      ∃ (a : α) (rwSrc' : List RWRegion) (R_keep : SepProp) (rwBinOf : List Val → List RWRegion),
        evalMProgPure (sepRegionsToMem roSrc) pInline rwSrc = some (a, rwSrc') ∧
        (rwRegionsOwn rwBin ∗ regionsOwn roBin ⊢ |==> (specBin.pre argsBin ∗ R_keep)) ∧
        (∀ rv, WellTypedRetVals rc rv →
          (specBin.post argsBin rv ∗ R_keep ⊢
            |==> (rwRegionsOwn (rwBinOf rv) ∗ regionsOwn roBin ∗ ⌜PostVal a rv⌝)) ∧
          (PostVal a rv → R_rw rwSrc' (rwBinOf rv))))
    (hk : ∀ a rv, WellTypedRetVals rc rv → PostVal a rv →
      MProgSimEnv cSrc cBin roSrc roBin R_rw R_val (kSrc a) (kBin rv)) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (pInline.bind kSrc) (.call symBin argsBin rc kBin) := by
  refine MProgSimEnvW.call_right_spec (specBin := specBin.toW) hcallBin ?_ hk
  intro rwSrc rwBin hR
  obtain ⟨a, rwSrc', R_keep, rwBinOf, heval, hpre, hpost⟩ := hstep rwSrc rwBin hR
  refine ⟨a, rwSrc', R_keep, rwBinOf, heval, ?_, ?_⟩
  · simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
    exact hpre
  · intro rv hwt
    obtain ⟨hp, hr⟩ := hpost rv hwt
    refine ⟨?_, hr⟩
    simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
    exact hp

theorem MProgSimEnv.call_right_doCall1_spec {α β γ : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : β → γ → Prop}
    {pInline : MProg α} {kSrc : α → MProg β}
    {symBin : SymId} {argsBin : List Val} {kBin : BitVec 64 → MProg γ}
    {specBin : IRCallSpec} {PostVal : α → BitVec 64 → Prop}
    (hcallBin : cBin.hasCall symBin specBin)
    (hstep : ∀ rwSrc rwBin, R_rw rwSrc rwBin →
      ∃ (a : α) (rwSrc' : List RWRegion) (R_keep : SepProp) (rwBinOf : BitVec 64 → List RWRegion),
        evalMProgPure (sepRegionsToMem roSrc) pInline rwSrc = some (a, rwSrc') ∧
        (rwRegionsOwn rwBin ∗ regionsOwn roBin ⊢ |==> (specBin.pre argsBin ∗ R_keep)) ∧
        (∀ r0 : BitVec 64,
          (specBin.post argsBin [.i64 r0] ∗ R_keep ⊢
            |==> (rwRegionsOwn (rwBinOf r0) ∗ regionsOwn roBin ∗ ⌜PostVal a r0⌝)) ∧
          (PostVal a r0 → R_rw rwSrc' (rwBinOf r0))))
    (hk : ∀ a r0, PostVal a r0 →
      MProgSimEnv cSrc cBin roSrc roBin R_rw R_val (kSrc a) (kBin r0)) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (pInline.bind kSrc) ((doCall1 symBin argsBin).bind kBin) := by
  refine MProgSimEnvW.call_right_doCall1_spec (specBin := specBin.toW) hcallBin ?_ hk
  intro rwSrc rwBin hR
  obtain ⟨a, rwSrc', R_keep, rwBinOf, heval, hpre, hpost⟩ := hstep rwSrc rwBin hR
  refine ⟨a, rwSrc', R_keep, rwBinOf, heval, ?_, ?_⟩
  · simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
    exact hpre
  · intro r0
    obtain ⟨hp, hr⟩ := hpost r0
    refine ⟨?_, hr⟩
    simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
    exact hp

theorem MProgSimEnv.call_right_doCall0_spec {α β γ : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop} {R_val : β → γ → Prop}
    {pInline : MProg α} {kSrc : α → MProg β}
    {symBin : SymId} {argsBin : List Val} {kBin : Unit → MProg γ}
    {specBin : IRCallSpec}
    (hcallBin : cBin.hasCall symBin specBin)
    (hstep : ∀ rwSrc rwBin, R_rw rwSrc rwBin →
      ∃ (a : α) (rwSrc' rwBin' : List RWRegion) (R_keep : SepProp),
        evalMProgPure (sepRegionsToMem roSrc) pInline rwSrc = some (a, rwSrc') ∧
        (rwRegionsOwn rwBin ∗ regionsOwn roBin ⊢ |==> (specBin.pre argsBin ∗ R_keep)) ∧
        (specBin.post argsBin [] ∗ R_keep ⊢ |==> (rwRegionsOwn rwBin' ∗ regionsOwn roBin)) ∧
        R_rw rwSrc' rwBin')
    (hk : ∀ a, MProgSimEnv cSrc cBin roSrc roBin R_rw R_val (kSrc a) (kBin ())) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (pInline.bind kSrc) ((doCall0 symBin argsBin).bind kBin) := by
  refine MProgSimEnvW.call_right_doCall0_spec (specBin := specBin.toW) hcallBin ?_ hk
  intro rwSrc rwBin hR
  obtain ⟨a, rwSrc', rwBin', R_keep, heval, hpre, hpost, hR'⟩ := hstep rwSrc rwBin hR
  refine ⟨a, rwSrc', rwBin', R_keep, heval, ?_, ?_, hR'⟩
  · simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
    exact hpre
  · simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
    exact hpost

theorem MProgSimEnv.call_left_spec {α β γ : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop}
    {R_val : α → β → Prop} {R_ret : List Val → γ → Prop}
    (hEF : EnvRelFrame roSrc roBin R_rw)
    {symSrc : SymId} {argsSrc : List Val} {rc : Nat}
    {kSrc : List Val → MProg α}
    {bodyBin : MProg γ} {kBin : γ → MProg β}
    (hbody : ∀ (spec : IRCallSpec) (rwSrc rwBin : List RWRegion) (P R F : SepProp)
      (recombine : List RWRegion → List RWRegion)
      (rwOf : List Val → List RWRegion) (pOf : List Val → SepProp),
      R_rw rwSrc rwBin →
      cSrc.hasCall symSrc spec →
      (rwRegionsOwn rwBin ∗ regionsOwn roBin ⊢ (rwRegionsOwn rwSrc ∗ regionsOwn roSrc) ∗ F) →
      (∀ rwSrc', R_rw rwSrc' (recombine rwSrc') ∧
        ((rwRegionsOwn rwSrc' ∗ regionsOwn roSrc) ∗ F ⊢
          rwRegionsOwn (recombine rwSrc') ∗ regionsOwn roBin)) →
      (rwRegionsOwn rwSrc ∗ regionsOwn roSrc ∗ P ⊢ |==> (spec.pre argsSrc ∗ R)) →
      (∀ rv, WellTypedRetVals rc rv →
        spec.post argsSrc rv ∗ R ⊢ |==> (rwRegionsOwn (rwOf rv) ∗ regionsOwn roSrc ∗ pOf rv)) →
      MProgOkF cBin roBin (fun _ => ⌜False⌝) bodyBin rwBin P
        (fun g rwBin' =>
          ∃ₛ rv, ⌜WellTypedRetVals rc rv ∧ R_ret rv g ∧ rwBin' = recombine (rwOf rv)⌝ ∗ pOf rv)
        (some ⌜False⌝))
    (hk : ∀ rv g, WellTypedRetVals rc rv → R_ret rv g →
      MProgSimEnv cSrc cBin roSrc roBin R_rw R_val (kSrc rv) (kBin g)) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_val
      (.call symSrc argsSrc rc kSrc) (bodyBin.bind kBin) := by
  refine MProgSimEnvW.call_left_spec hEF ?_ hk
  intro spec rwSrc rwBin P R F recombine rwOf pOf hR hcall hsplit hrec hpre hpost
  simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at hsplit hrec hpre hpost
  exact hbody spec.ofW rwSrc rwBin P R F recombine rwOf pOf hR hcall hsplit hrec hpre hpost

theorem sim_whileStepM_rel_fuel {σ₁ σ₂ ρ₁ ρ₂ : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop}
    (R_st : σ₁ → σ₂ → Prop) (R_exit : ρ₁ → ρ₂ → Prop)
    (stepSrc : σ₁ → MProg (VDec.High.LoopStep σ₁ ρ₁))
    (stepBin : σ₂ → MProg (VDec.High.LoopStep σ₂ ρ₂))
    (hstep : ∀ s₁ s₂, R_st s₁ s₂ →
      MProgSimEnv cSrc cBin roSrc roBin R_rw
        (fun r₁ r₂ =>
          match r₁, r₂ with
          | .cont s₁', .cont s₂' => R_st s₁' s₂'
          | .done v₁, .done v₂ => R_exit v₁ v₂
          | _, _ => False)
        (stepSrc s₁) (stepBin s₂))
    {f₁ f₂ : Nat} (hle : f₁ ≤ f₂) {s₁ : σ₁} {s₂ : σ₂} (hrel : R_st s₁ s₂) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_exit
      (whileStepM stepSrc f₁ s₁) (whileStepM stepBin f₂ s₂) :=
  sim_whileStepM_rel_fuelW R_st R_exit stepSrc stepBin hstep hle hrel

theorem sim_whileStepM_rel {σ₁ σ₂ ρ₁ ρ₂ : Type}
    {cSrc cBin : CalleeEnv} {roSrc roBin : List SepRegion}
    {R_rw : List RWRegion → List RWRegion → Prop}
    (R_st : σ₁ → σ₂ → Prop) (R_exit : ρ₁ → ρ₂ → Prop)
    (stepSrc : σ₁ → MProg (VDec.High.LoopStep σ₁ ρ₁))
    (stepBin : σ₂ → MProg (VDec.High.LoopStep σ₂ ρ₂))
    (hstep : ∀ s₁ s₂, R_st s₁ s₂ →
      MProgSimEnv cSrc cBin roSrc roBin R_rw
        (fun r₁ r₂ =>
          match r₁, r₂ with
          | .cont s₁', .cont s₂' => R_st s₁' s₂'
          | .done v₁, .done v₂ => R_exit v₁ v₂
          | _, _ => False)
        (stepSrc s₁) (stepBin s₂))
    {fuel : Nat} {s₁ : σ₁} {s₂ : σ₂} (hrel : R_st s₁ s₂) :
    MProgSimEnv cSrc cBin roSrc roBin R_rw R_exit
      (whileStepM stepSrc fuel s₁) (whileStepM stepBin fuel s₂) :=
  sim_whileStepM_relW R_st R_exit stepSrc stepBin hstep hrel

theorem AllocaPrefixRel.envRelFrame (ro : List SepRegion)
    (ab : AllocaId → BitVec 64) (allocas : List Nat) :
    EnvRelFrame ro ro (AllocaPrefixRel ab allocas) :=
  AllocaPrefixRel.envRelFrameW ro ab allocas

theorem rwRegionsOwn_mergeHeadPair {b0 : BitVec 64} {n0 n1 : Nat} (hle : n0 + n1 ≤ 2 ^ 64)
    (rw : List RWRegion) :
    rwRegionsOwn (mergeHeadPair b0 n0 n1 rw) = rwRegionsOwn rw := by
  have h := rwRegionsOwnW_mergeHeadPair (W := arm64VDecWorld) (b0 := b0) hle rw
  simp only [rwRegionsOwnW_arm64_eq] at h
  exact h

theorem rwRegionsOwn_splitHeadPair {b0 : BitVec 64} {n0 n1 : Nat} (hle : n0 + n1 ≤ 2 ^ 64)
    (rw : List RWRegion) :
    rwRegionsOwn (splitHeadPair b0 n0 n1 rw) = rwRegionsOwn rw := by
  have h := rwRegionsOwnW_splitHeadPair (W := arm64VDecWorld) (b0 := b0) hle rw
  simp only [rwRegionsOwnW_arm64_eq] at h
  exact h

theorem AllocaSplitMergeRel.envRelFrame (ro : List SepRegion)
    {b0 : BitVec 64} {n0 n1 : Nat} (hle : n0 + n1 ≤ 2 ^ 64) :
    EnvRelFrame ro ro (AllocaSplitMergeRel b0 n0 n1) :=
  AllocaSplitMergeRel.envRelFrameW ro hle

theorem AllocaMergeSplitRel.envRelFrame (ro : List SepRegion)
    {b0 : BitVec 64} {n0 n1 : Nat} (hle : n0 + n1 ≤ 2 ^ 64) :
    EnvRelFrame ro ro (AllocaMergeSplitRel b0 n0 n1) :=
  AllocaMergeSplitRel.envRelFrameW ro hle

theorem AllocaSplitMergePadRel.envRelFrame (ro : List SepRegion)
    {b0 : BitVec 64} {n0 n1 : Nat} {pad : List (Option (BitVec 8))}
    (hle : n0 + pad.length + n1 ≤ 2 ^ 64) :
    EnvRelFrame ro ro (AllocaSplitMergePadRel b0 n0 n1 pad) :=
  AllocaSplitMergePadRel.envRelFrameW ro hle

/-! ## 6. End-to-End `AtomSep.AbiCallOk` Cross-Opt Lifting Theorems -/

/-- Helper collapsing the postcondition existential of `MProgSimEnv` into `MProgOk`'s target
    postcondition via `hpost`. -/
private theorem crossOpt_mprogOk_post {cBin : CalleeEnv} {roBin : List SepRegion}
    {tpBin : List Val → SepProp} {trBin : Option SepProp}
    {pBin : MProg (List Val)} {rwBin : List RWRegion} {P : SepProp}
    {R_rw : List RWRegion → List RWRegion → Prop}
    {postFrame : List Val → List RWRegion → SepProp}
    {finalPost : List Val → SepProp}
    (hbin : MProgOkF cBin roBin tpBin pBin rwBin P
      (fun rv rwBin' => ∃ₛ rvSrc, ∃ₛ rwSrc', ⌜rvSrc = rv ∧ R_rw rwSrc' rwBin'⌝ ∗ postFrame rvSrc rwSrc')
      trBin)
    (hpost : ∀ rv rwSrc' rwBin', R_rw rwSrc' rwBin' →
      rwRegionsOwn rwBin' ∗ regionsOwn roBin ∗ postFrame rv rwSrc' ⊢ |==> finalPost rv) :
    MProgOk cBin roBin tpBin pBin rwBin P (fun rv _ => finalPost rv) trBin := by
  refine MProgOk.conseq Entails.rfl ?_ (fun _ => Entails.rfl) hbin.to_mprogOk
  intro rv rwBin'
  have hpull :
      rwRegionsOwn rwBin' ∗ regionsOwn roBin ∗
        (∃ₛ rvSrc, ∃ₛ rwSrc', ⌜rvSrc = rv ∧ R_rw rwSrc' rwBin'⌝ ∗ postFrame rvSrc rwSrc') ⊢
      ∃ₛ rvSrc, ∃ₛ rwSrc', ⌜rvSrc = rv ∧ R_rw rwSrc' rwBin'⌝ ∗
        (rwRegionsOwn rwBin' ∗ regionsOwn roBin ∗ postFrame rvSrc rwSrc') := by
    rw [sepExists_sepConj_right, sepExists_sepConj_right]
    refine sepExists_elim fun rvSrc => ?_
    rw [sepExists_sepConj_right, sepExists_sepConj_right]
    refine sepExists_elim fun rwSrc' => ?_
    have hp : rwRegionsOwn rwBin' ∗ regionsOwn roBin ∗
        (⌜rvSrc = rv ∧ R_rw rwSrc' rwBin'⌝ ∗ postFrame rvSrc rwSrc') ⊢
        ⌜rvSrc = rv ∧ R_rw rwSrc' rwBin'⌝ ∗
          (rwRegionsOwn rwBin' ∗ regionsOwn roBin ∗ postFrame rvSrc rwSrc') := by sep_perm
    refine Entails.trans hp ?_
    refine Entails.trans
      (sepExists_intro
        (fun rs => ⌜rvSrc = rv ∧ R_rw rs rwBin'⌝ ∗
          (rwRegionsOwn rwBin' ∗ regionsOwn roBin ∗ postFrame rvSrc rs)) rwSrc') ?_
    exact sepExists_intro
      (fun rvs => ∃ₛ rs, ⌜rvs = rv ∧ R_rw rs rwBin'⌝ ∗
        (rwRegionsOwn rwBin' ∗ regionsOwn roBin ∗ postFrame rvs rs)) rvSrc
  refine Entails.trans hpull (sepExists_elim fun rvSrc => sepExists_elim fun rwSrc' =>
    pure_sepConj_elim_left fun ⟨hrv, hR'⟩ => ?_)
  subst hrv
  exact hpost rvSrc rwSrc' rwBin' hR'

/-- Standard-ABI (`x0..x(n-1)`) end-to-end `CodeAtom → AtomSep.AbiCallOk` cross-optimization
    lifting theorem: verify a clean high-level `srcProg` ONCE in `MProgOkF`, prove `MProgSimEnv`
    to the target binary's `binHigh` (handling differing `CalleeEnv`s, `ro` tables, stack
    `allocas`, and loop layouts), and obtain `AtomSep.AbiCallOk` for the target binary. -/
theorem liftFnAtom_crossOpt_monadic_sound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (calleesSrc calleesBin : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint}
    (roSrc roBin : MachineRegs → List SepRegion)
    (rwSrcIn : MachineRegs → (AllocaId → BitVec 64) → List RWRegion)
    (rwBinIn : MachineRegs → List RWRegion)
    (frameIn : MachineRegs → SepProp)
    (postFrame : MachineRegs → List Val → List RWRegion → SepProp)
    (fuelBin : MachineRegs → Nat)
    (R_rw : MachineRegs → (AllocaId → BitVec 64) → List RWRegion → List RWRegion → Prop)
    (srcProg : MachineRegs → (AllocaId → BitVec 64) → MProg (List Val))
    (binHigh : MachineRegs → (AllocaId → BitVec 64) → MProg (List Val))
    (tailPostSrc : MachineRegs → (AllocaId → BitVec 64) → List Val → SepProp := fun _ _ _ => ⌜False⌝)
    (tailReclaimSrc : MachineRegs → (AllocaId → BitVec 64) → Option SepProp := fun _ _ => some ⌜False⌝)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs calleesBin m.sretSyms .sysv m.symSimdSigs)
    (hpre : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ |==> (rwRegionsOwn (rwBinIn rb) ∗ regionsOwn (roBin rb) ∗ frameIn rb))
    (hR0 : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      R_rw rb ab (rwSrcIn rb ab) (allocasToRWRegions ab fn.allocas 0 ++ rwBinIn rb))
    (hTail : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      TailRel (tailPostSrc rb ab)
        (allocaTailPost ab fn.allocas (abiCallPost abiSpec (readCallArgVals rb argCount) retCount))
        (tailReclaimSrc rb ab)
        (allocaTailReclaim ab fn.allocas) := by intro _ _; exact TailRel.noTail _ _)
    (hsrc : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      MProgOkF calleesSrc (roSrc rb) (tailPostSrc rb ab) (srcProg rb ab) (rwSrcIn rb ab)
        (frameIn rb) (postFrame rb) (tailReclaimSrc rb ab))
    (hsim : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      MProgSimEnv calleesSrc calleesBin (roSrc rb) (roBin rb) (R_rw rb ab) Eq
        (srcProg rb ab) (binHigh rb ab))
    (hpost : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64) (rv : List Val)
      (rwSrc' rwBin' : List RWRegion),
      R_rw rb ab rwSrc' rwBin' →
      rwRegionsOwn rwBin' ∗ regionsOwn (roBin rb) ∗ postFrame rb rv rwSrc' ⊢
        |==> (abiCallPost abiSpec (readCallArgVals rb argCount) retCount rv ∗
          allocasUninit ab fn.allocas 0))
    (hBinHigh : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      binHigh rb ab =
        evalMonadicFuel fn calleesBin.symAddr ab (fuelBin rb) fn.entry
          (readCallArgVals rb argCount) := by intro _ _; rfl)
    (harg : argCount ≤ 8 := by decide)
    (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack calleesBin.hasCallAddr :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec := by
  refine liftFnAtom_monadic_sound atom m hints fn calleesBin abiSpec argCount retCount
    roBin rwBinIn frameIn fuelBin
    hctx hdec hall64 hentryBin hlocs hrets hstack honly hcallees hpre ?_ harg hret hcallAddr
  intro rb ab
  rw [← hBinHigh rb ab]
  have hbin := hsim rb ab _ _ _ _ _ _ _ _ (hR0 rb ab) (hTail rb ab) (hsrc rb ab)
  exact crossOpt_mprogOk_post hbin (fun rv rwSrc' rwBin' hR' => hpost rb ab rv rwSrc' rwBin' hR')

/-- Stack-alloca-invariant variant of `liftFnAtom_crossOpt_monadic_sound`, supplying
    `AllocaBaseOk fn.allocas ab` and `CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab`. -/
theorem liftFnAtom_crossOpt_monadic_sound_alloca
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (calleesSrc calleesBin : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint}
    (roSrc roBin : MachineRegs → List SepRegion)
    (rwSrcIn : MachineRegs → (AllocaId → BitVec 64) → List RWRegion)
    (rwBinIn : MachineRegs → List RWRegion)
    (frameIn : MachineRegs → SepProp)
    (postFrame : MachineRegs → List Val → List RWRegion → SepProp)
    (fuelBin : MachineRegs → Nat)
    (R_rw : MachineRegs → (AllocaId → BitVec 64) → List RWRegion → List RWRegion → Prop)
    (srcProg : MachineRegs → (AllocaId → BitVec 64) → MProg (List Val))
    (binHigh : MachineRegs → (AllocaId → BitVec 64) → MProg (List Val))
    (tailPostSrc : MachineRegs → (AllocaId → BitVec 64) → List Val → SepProp := fun _ _ _ => ⌜False⌝)
    (tailReclaimSrc : MachineRegs → (AllocaId → BitVec 64) → Option SepProp := fun _ _ => some ⌜False⌝)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs calleesBin m.sretSyms .sysv m.symSimdSigs)
    (hpre : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ |==> (rwRegionsOwn (rwBinIn rb) ∗ regionsOwn (roBin rb) ∗ frameIn rb))
    (hR0 : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      AllocaBaseOk fn.allocas ab →
      CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab →
      R_rw rb ab (rwSrcIn rb ab) (allocasToRWRegions ab fn.allocas 0 ++ rwBinIn rb))
    (hTail : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      TailRel (tailPostSrc rb ab)
        (allocaTailPost ab fn.allocas (abiCallPost abiSpec (readCallArgVals rb argCount) retCount))
        (tailReclaimSrc rb ab)
        (allocaTailReclaim ab fn.allocas) := by intro _ _; exact TailRel.noTail _ _)
    (hsrc : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      AllocaBaseOk fn.allocas ab →
      CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab →
      MProgOkF calleesSrc (roSrc rb) (tailPostSrc rb ab) (srcProg rb ab) (rwSrcIn rb ab)
        (frameIn rb) (postFrame rb) (tailReclaimSrc rb ab))
    (hsim : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      AllocaBaseOk fn.allocas ab →
      CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab →
      MProgSimEnv calleesSrc calleesBin (roSrc rb) (roBin rb) (R_rw rb ab) Eq
        (srcProg rb ab) (binHigh rb ab))
    (hpost : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64) (rv : List Val)
      (rwSrc' rwBin' : List RWRegion),
      AllocaBaseOk fn.allocas ab →
      CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab →
      R_rw rb ab rwSrc' rwBin' →
      rwRegionsOwn rwBin' ∗ regionsOwn (roBin rb) ∗ postFrame rb rv rwSrc' ⊢
        |==> (abiCallPost abiSpec (readCallArgVals rb argCount) retCount rv ∗
          allocasUninit ab fn.allocas 0))
    (hBinHigh : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      binHigh rb ab =
        evalMonadicFuel fn calleesBin.symAddr ab (fuelBin rb) fn.entry
          (readCallArgVals rb argCount) := by intro _ _; rfl)
    (harg : argCount ≤ 8 := by decide)
    (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack calleesBin.hasCallAddr :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec := by
  refine liftFnAtom_monadic_sound_alloca atom m hints fn calleesBin abiSpec argCount retCount
    roBin rwBinIn frameIn fuelBin
    hctx hdec hall64 hentryBin hlocs hrets hstack honly hcallees hpre ?_
    harg hret halign hnonnull hcallAddr
  intro rb ab hab hdisj
  rw [← hBinHigh rb ab]
  have hbin := hsim rb ab hab hdisj _ _ _ _ _ _ _ _
    (hR0 rb ab hab hdisj) (hTail rb ab) (hsrc rb ab hab hdisj)
  exact crossOpt_mprogOk_post hbin
    (fun rv rwSrc' rwBin' hR' => hpost rb ab rv rwSrc' rwBin' hab hdisj hR')

/-- Alignment-agnostic stack-alloca-invariant variant of `liftFnAtom_crossOpt_monadic_sound`:
    supplies `AllocaBaseBoundsOk fn.allocas ab` and `CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab`
    without requiring `hints.layout.allAllocasAligned8 = true` (supporting 4-byte- or 1-byte-aligned
    C/Rust stack locals). -/
theorem liftFnAtom_crossOpt_monadic_sound_alloca_bounds
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (calleesSrc calleesBin : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint}
    (roSrc roBin : MachineRegs → List SepRegion)
    (rwSrcIn : MachineRegs → (AllocaId → BitVec 64) → List RWRegion)
    (rwBinIn : MachineRegs → List RWRegion)
    (frameIn : MachineRegs → SepProp)
    (postFrame : MachineRegs → List Val → List RWRegion → SepProp)
    (fuelBin : MachineRegs → Nat)
    (R_rw : MachineRegs → (AllocaId → BitVec 64) → List RWRegion → List RWRegion → Prop)
    (srcProg : MachineRegs → (AllocaId → BitVec 64) → MProg (List Val))
    (binHigh : MachineRegs → (AllocaId → BitVec 64) → MProg (List Val))
    (tailPostSrc : MachineRegs → (AllocaId → BitVec 64) → List Val → SepProp := fun _ _ _ => ⌜False⌝)
    (tailReclaimSrc : MachineRegs → (AllocaId → BitVec 64) → Option SepProp := fun _ _ => some ⌜False⌝)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs calleesBin m.sretSyms .sysv m.symSimdSigs)
    (hpre : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ |==> (rwRegionsOwn (rwBinIn rb) ∗ regionsOwn (roBin rb) ∗ frameIn rb))
    (hR0 : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      AllocaBaseBoundsOk fn.allocas ab →
      CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab →
      R_rw rb ab (rwSrcIn rb ab) (allocasToRWRegions ab fn.allocas 0 ++ rwBinIn rb))
    (hTail : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      TailRel (tailPostSrc rb ab)
        (allocaTailPost ab fn.allocas (abiCallPost abiSpec (readCallArgVals rb argCount) retCount))
        (tailReclaimSrc rb ab)
        (allocaTailReclaim ab fn.allocas) := by intro _ _; exact TailRel.noTail _ _)
    (hsrc : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      AllocaBaseBoundsOk fn.allocas ab →
      CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab →
      MProgOkF calleesSrc (roSrc rb) (tailPostSrc rb ab) (srcProg rb ab) (rwSrcIn rb ab)
        (frameIn rb) (postFrame rb) (tailReclaimSrc rb ab))
    (hsim : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      AllocaBaseBoundsOk fn.allocas ab →
      CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab →
      MProgSimEnv calleesSrc calleesBin (roSrc rb) (roBin rb) (R_rw rb ab) Eq
        (srcProg rb ab) (binHigh rb ab))
    (hpost : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64) (rv : List Val)
      (rwSrc' rwBin' : List RWRegion),
      AllocaBaseBoundsOk fn.allocas ab →
      CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab →
      R_rw rb ab rwSrc' rwBin' →
      rwRegionsOwn rwBin' ∗ regionsOwn (roBin rb) ∗ postFrame rb rv rwSrc' ⊢
        |==> (abiCallPost abiSpec (readCallArgVals rb argCount) retCount rv ∗
          allocasUninit ab fn.allocas 0))
    (hBinHigh : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      binHigh rb ab =
        evalMonadicFuel fn calleesBin.symAddr ab (fuelBin rb) fn.entry
          (readCallArgVals rb argCount) := by intro _ _; rfl)
    (harg : argCount ≤ 8 := by decide)
    (hret : retCount ≤ 2 := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack calleesBin.hasCallAddr :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec := by
  refine liftFnAtom_monadic_sound_alloca_bounds atom m hints fn calleesBin abiSpec argCount retCount
    roBin rwBinIn frameIn fuelBin
    hctx hdec hall64 hentryBin hlocs hrets hstack honly hcallees hpre ?_
    harg hret hnonnull hcallAddr
  intro rb ab hab hdisj
  rw [← hBinHigh rb ab]
  have hbin := hsim rb ab hab hdisj _ _ _ _ _ _ _ _
    (hR0 rb ab hab hdisj) (hTail rb ab) (hsrc rb ab hab hdisj)
  exact crossOpt_mprogOk_post hbin
    (fun rv rwSrc' rwBin' hR' => hpost rb ab rv rwSrc' rwBin' hab hdisj hR')

/-- Indirect-result (`x8` `sret`) end-to-end `CodeAtom → AtomSep.AbiCallOk` cross-optimization
    lifting theorem (for Rust functions returning structs/enums via `x8`). -/
theorem liftFnAtom_crossOpt_monadic_sret_sound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (calleesSrc calleesBin : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint}
    (roSrc roBin : MachineRegs → List SepRegion)
    (rwSrcIn : MachineRegs → (AllocaId → BitVec 64) → List RWRegion)
    (rwBinIn : MachineRegs → List RWRegion)
    (frameIn : MachineRegs → SepProp)
    (postFrame : MachineRegs → List Val → List RWRegion → SepProp)
    (fuelBin : MachineRegs → Nat)
    (R_rw : MachineRegs → (AllocaId → BitVec 64) → List RWRegion → List RWRegion → Prop)
    (srcProg : MachineRegs → (AllocaId → BitVec 64) → MProg (List Val))
    (binHigh : MachineRegs → (AllocaId → BitVec 64) → MProg (List Val))
    (tailPostSrc : MachineRegs → (AllocaId → BitVec 64) → List Val → SepProp := fun _ _ _ => ⌜False⌝)
    (tailReclaimSrc : MachineRegs → (AllocaId → BitVec 64) → Option SepProp := fun _ _ => some ⌜False⌝)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs calleesBin m.sretSyms .sysv m.symSimdSigs)
    (hpre : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ |==> (rwRegionsOwn (rwBinIn rb) ∗ regionsOwn (roBin rb) ∗ frameIn rb))
    (hR0 : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      R_rw rb ab (rwSrcIn rb ab) (allocasToRWRegions ab fn.allocas 0 ++ rwBinIn rb))
    (hTail : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      TailRel (tailPostSrc rb ab)
        (allocaTailPost ab fn.allocas (abiCallPostSret abiSpec (readCallArgValsSret rb argCount) retCount))
        (tailReclaimSrc rb ab)
        (allocaTailReclaim ab fn.allocas) := by intro _ _; exact TailRel.noTail _ _)
    (hsrc : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      MProgOkF calleesSrc (roSrc rb) (tailPostSrc rb ab) (srcProg rb ab) (rwSrcIn rb ab)
        (frameIn rb) (postFrame rb) (tailReclaimSrc rb ab))
    (hsim : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      MProgSimEnv calleesSrc calleesBin (roSrc rb) (roBin rb) (R_rw rb ab) Eq
        (srcProg rb ab) (binHigh rb ab))
    (hpost : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64) (rv : List Val)
      (rwSrc' rwBin' : List RWRegion),
      R_rw rb ab rwSrc' rwBin' →
      rwRegionsOwn rwBin' ∗ regionsOwn (roBin rb) ∗ postFrame rb rv rwSrc' ⊢
        |==> (abiCallPostSret abiSpec (readCallArgValsSret rb argCount) retCount rv ∗
          allocasUninit ab fn.allocas 0))
    (hBinHigh : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      binHigh rb ab =
        evalMonadicFuel fn calleesBin.symAddr ab (fuelBin rb) fn.entry
          (readCallArgValsSret rb argCount) := by intro _ _; rfl)
    (harg : argCount ≤ 8 := by decide)
    (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack calleesBin.hasCallAddr :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec := by
  refine liftFnAtom_monadic_sret_sound atom m hints fn calleesBin abiSpec argCount retCount
    roBin rwBinIn frameIn fuelBin
    hctx hdec hall64 hentryBin hlocs hrets hstack honly hcallees hpre ?_ harg hret hcallAddr
  intro rb ab
  rw [← hBinHigh rb ab]
  have hbin := hsim rb ab _ _ _ _ _ _ _ _ (hR0 rb ab) (hTail rb ab) (hsrc rb ab)
  exact crossOpt_mprogOk_post hbin (fun rv rwSrc' rwBin' hR' => hpost rb ab rv rwSrc' rwBin' hR')

/-- Stack-alloca-invariant variant of `liftFnAtom_crossOpt_monadic_sret_sound`. -/
theorem liftFnAtom_crossOpt_monadic_sret_sound_alloca
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (calleesSrc calleesBin : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint}
    (roSrc roBin : MachineRegs → List SepRegion)
    (rwSrcIn : MachineRegs → (AllocaId → BitVec 64) → List RWRegion)
    (rwBinIn : MachineRegs → List RWRegion)
    (frameIn : MachineRegs → SepProp)
    (postFrame : MachineRegs → List Val → List RWRegion → SepProp)
    (fuelBin : MachineRegs → Nat)
    (R_rw : MachineRegs → (AllocaId → BitVec 64) → List RWRegion → List RWRegion → Prop)
    (srcProg : MachineRegs → (AllocaId → BitVec 64) → MProg (List Val))
    (binHigh : MachineRegs → (AllocaId → BitVec 64) → MProg (List Val))
    (tailPostSrc : MachineRegs → (AllocaId → BitVec 64) → List Val → SepProp := fun _ _ _ => ⌜False⌝)
    (tailReclaimSrc : MachineRegs → (AllocaId → BitVec 64) → Option SepProp := fun _ _ => some ⌜False⌝)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs calleesBin m.sretSyms .sysv m.symSimdSigs)
    (hpre : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ |==> (rwRegionsOwn (rwBinIn rb) ∗ regionsOwn (roBin rb) ∗ frameIn rb))
    (hR0 : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      AllocaBaseOk fn.allocas ab →
      CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab →
      R_rw rb ab (rwSrcIn rb ab) (allocasToRWRegions ab fn.allocas 0 ++ rwBinIn rb))
    (hTail : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      TailRel (tailPostSrc rb ab)
        (allocaTailPost ab fn.allocas (abiCallPostSret abiSpec (readCallArgValsSret rb argCount) retCount))
        (tailReclaimSrc rb ab)
        (allocaTailReclaim ab fn.allocas) := by intro _ _; exact TailRel.noTail _ _)
    (hsrc : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      AllocaBaseOk fn.allocas ab →
      CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab →
      MProgOkF calleesSrc (roSrc rb) (tailPostSrc rb ab) (srcProg rb ab) (rwSrcIn rb ab)
        (frameIn rb) (postFrame rb) (tailReclaimSrc rb ab))
    (hsim : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      AllocaBaseOk fn.allocas ab →
      CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab →
      MProgSimEnv calleesSrc calleesBin (roSrc rb) (roBin rb) (R_rw rb ab) Eq
        (srcProg rb ab) (binHigh rb ab))
    (hpost : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64) (rv : List Val)
      (rwSrc' rwBin' : List RWRegion),
      AllocaBaseOk fn.allocas ab →
      CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab →
      R_rw rb ab rwSrc' rwBin' →
      rwRegionsOwn rwBin' ∗ regionsOwn (roBin rb) ∗ postFrame rb rv rwSrc' ⊢
        |==> (abiCallPostSret abiSpec (readCallArgValsSret rb argCount) retCount rv ∗
          allocasUninit ab fn.allocas 0))
    (hBinHigh : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      binHigh rb ab =
        evalMonadicFuel fn calleesBin.symAddr ab (fuelBin rb) fn.entry
          (readCallArgValsSret rb argCount) := by intro _ _; rfl)
    (harg : argCount ≤ 8 := by decide)
    (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack calleesBin.hasCallAddr :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec := by
  refine liftFnAtom_monadic_sret_sound_alloca atom m hints fn calleesBin abiSpec argCount retCount
    roBin rwBinIn frameIn fuelBin
    hctx hdec hall64 hentryBin hlocs hrets hstack honly hcallees hpre ?_
    harg hret halign hnonnull hcallAddr
  intro rb ab hab hdisj
  rw [← hBinHigh rb ab]
  have hbin := hsim rb ab hab hdisj _ _ _ _ _ _ _ _
    (hR0 rb ab hab hdisj) (hTail rb ab) (hsrc rb ab hab hdisj)
  exact crossOpt_mprogOk_post hbin
    (fun rv rwSrc' rwBin' hR' => hpost rb ab rv rwSrc' rwBin' hab hdisj hR')

/-- Alignment-agnostic indirect-result (`x8` `sret`) stack-alloca-invariant variant of
    `liftFnAtom_crossOpt_monadic_sret_sound`: supplies `AllocaBaseBoundsOk fn.allocas ab`
    without requiring `hints.layout.allAllocasAligned8 = true`. -/
theorem liftFnAtom_crossOpt_monadic_sret_sound_alloca_bounds
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (calleesSrc calleesBin : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint}
    (roSrc roBin : MachineRegs → List SepRegion)
    (rwSrcIn : MachineRegs → (AllocaId → BitVec 64) → List RWRegion)
    (rwBinIn : MachineRegs → List RWRegion)
    (frameIn : MachineRegs → SepProp)
    (postFrame : MachineRegs → List Val → List RWRegion → SepProp)
    (fuelBin : MachineRegs → Nat)
    (R_rw : MachineRegs → (AllocaId → BitVec 64) → List RWRegion → List RWRegion → Prop)
    (srcProg : MachineRegs → (AllocaId → BitVec 64) → MProg (List Val))
    (binHigh : MachineRegs → (AllocaId → BitVec 64) → MProg (List Val))
    (tailPostSrc : MachineRegs → (AllocaId → BitVec 64) → List Val → SepProp := fun _ _ _ => ⌜False⌝)
    (tailReclaimSrc : MachineRegs → (AllocaId → BitVec 64) → Option SepProp := fun _ _ => some ⌜False⌝)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs calleesBin m.sretSyms .sysv m.symSimdSigs)
    (hpre : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ |==> (rwRegionsOwn (rwBinIn rb) ∗ regionsOwn (roBin rb) ∗ frameIn rb))
    (hR0 : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      AllocaBaseBoundsOk fn.allocas ab →
      CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab →
      R_rw rb ab (rwSrcIn rb ab) (allocasToRWRegions ab fn.allocas 0 ++ rwBinIn rb))
    (hTail : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      TailRel (tailPostSrc rb ab)
        (allocaTailPost ab fn.allocas (abiCallPostSret abiSpec (readCallArgValsSret rb argCount) retCount))
        (tailReclaimSrc rb ab)
        (allocaTailReclaim ab fn.allocas) := by intro _ _; exact TailRel.noTail _ _)
    (hsrc : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      AllocaBaseBoundsOk fn.allocas ab →
      CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab →
      MProgOkF calleesSrc (roSrc rb) (tailPostSrc rb ab) (srcProg rb ab) (rwSrcIn rb ab)
        (frameIn rb) (postFrame rb) (tailReclaimSrc rb ab))
    (hsim : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      AllocaBaseBoundsOk fn.allocas ab →
      CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab →
      MProgSimEnv calleesSrc calleesBin (roSrc rb) (roBin rb) (R_rw rb ab) Eq
        (srcProg rb ab) (binHigh rb ab))
    (hpost : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64) (rv : List Val)
      (rwSrc' rwBin' : List RWRegion),
      AllocaBaseBoundsOk fn.allocas ab →
      CallerRWDisjointAlloca (rwBinIn rb) fn.allocas ab →
      R_rw rb ab rwSrc' rwBin' →
      rwRegionsOwn rwBin' ∗ regionsOwn (roBin rb) ∗ postFrame rb rv rwSrc' ⊢
        |==> (abiCallPostSret abiSpec (readCallArgValsSret rb argCount) retCount rv ∗
          allocasUninit ab fn.allocas 0))
    (hBinHigh : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      binHigh rb ab =
        evalMonadicFuel fn calleesBin.symAddr ab (fuelBin rb) fn.entry
          (readCallArgValsSret rb argCount) := by intro _ _; rfl)
    (harg : argCount ≤ 8 := by decide)
    (hret : retCount ≤ 2 := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack calleesBin.hasCallAddr :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec := by
  refine liftFnAtom_monadic_sret_sound_alloca_bounds atom m hints fn calleesBin abiSpec argCount retCount
    roBin rwBinIn frameIn fuelBin
    hctx hdec hall64 hentryBin hlocs hrets hstack honly hcallees hpre ?_
    harg hret hnonnull hcallAddr
  intro rb ab hab hdisj
  rw [← hBinHigh rb ab]
  have hbin := hsim rb ab hab hdisj _ _ _ _ _ _ _ _
    (hR0 rb ab hab hdisj) (hTail rb ab) (hsrc rb ab hab hdisj)
  exact crossOpt_mprogOk_post hbin
    (fun rv rwSrc' rwBin' hR' => hpost rb ab rv rwSrc' rwBin' hab hdisj hR')


/-! ## 7. AArch64 `vdec_fuse` + `vdec_norm` & `CalleeEnv` Hooks for `vdec_tv_mprog_env` -/

macro_rules
  | `(tactic| vdec_tv_mprog_env_arch_norm) =>
      `(tactic| (try vdec_fuse at *; try vdec_norm at *))

macro_rules
  | `(tactic| vdec_tv_mprog_env_arch_step) =>
      `(tactic|
        first
          | (exact MProgSimEnv.doCall0_map (by assumption) (by assumption))
          | (exact MProgSimEnv.doCall1_map (by assumption) (by assumption))
          | (exact MProgSimEnv.doCall2_map (by assumption) (by assumption))
          | (refine MProgSimEnv.call_map_same_spec (by assumption) (by assumption) (fun _ _ => ?_)))

end VDec.Transfer
