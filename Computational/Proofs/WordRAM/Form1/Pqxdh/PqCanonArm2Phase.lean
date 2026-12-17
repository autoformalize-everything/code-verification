/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`compileRed2B`, `RedCode2` in statements)
public import Computational.Proofs.WordRAM.Compile.CompileSim2
-- proof-setup: allow-public-import (`withKindFuels2` in statements)
public import Computational.Proofs.WordRAM.Form1.KindFuel

/-!
# Generic 2-Stage Arm Phase Helpers (`PqCanonArm2Phase`)

Untrusted, proofs only. Provides `phaseOKG_map_id`, `phaseOKG_rel_mono`, `preRel_mono`, and
the compiled 2-stage transducer abbreviation `arm2T`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase

open OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMSnapshot TwoStageRAMTransducer)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec TwoStageCostedReduction)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.TwoStage (PreRel)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels2)

section Helpers

variable {S : Sig} {O : Ops S} {ιT : Type} {T : OracleSpec ιT} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- `PhaseOKG` with a result map `m` is `PhaseOKG` at `id` with the relation pulled back
along `m` (definitional). -/
theorem phaseOKG_map_id {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : _root_.MainSecurity.RAMProgram numRegs} {fuel : ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {Γ : List (Ty S)} {t : Ty S}
    {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : PhaseOKG w M enc A p fuel snap bs cm ρ m Rel) :
    PhaseOKG w M enc A p fuel snap bs cm ρ id (fun out v => Rel out (m v)) := h

/-- Monotonicity of `PhaseOKG` in the postcondition relation. -/
theorem phaseOKG_rel_mono {w : ℕ} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : _root_.MainSecurity.RAMProgram numRegs} {fuel : ℕ}
    {snap : RAMSnapshot numRegs} {bs : List Bool} {Γ : List (Ty S)} {t : Ty S}
    {cm : Comp O I Γ t} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel₁ Rel₂ : List Bool × RAMSnapshot numRegs → β → Prop}
    (hRel : ∀ out b, Rel₁ out b → Rel₂ out b)
    (h : PhaseOKG w M enc A p fuel snap bs cm ρ m Rel₁) :
    PhaseOKG w M enc A p fuel snap bs cm ρ m Rel₂ := by
  obtain ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    hload, hP, hpre, hfits, hok, hS, hhalt, hF, hsuf⟩ := h
  refine ⟨c0, lP, lB, lS, tP, tS, hw, gP, gS, offs, dst, room, time, hb, PreS, ptr, len,
    hload, hP, hpre, hfits, hok, hS, hhalt, hF, fun v c' hpc hFD hv => ?_⟩
  obtain ⟨s1, s2, s3, s4⟩ := hsuf v c' hpc hFD hv
  exact ⟨s1, s2, s3, hRel _ _ s4⟩

end Helpers

section PreRelMono

variable {S : Sig} {O : Ops S} {ιT : Type} {T : OracleSpec ιT} {I : Iface S T}
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

/-- Monotonicity of `TwoStage.PreRel` in its two invariants. -/
theorem preRel_mono {r : ℕ} (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (t : κ) (game : _root_.MainSecurity.GameWireCodec G)
    (cCh : _root_.MainSecurity.WireCodec ch.denote)
    {Inv₁ Inv₁' : RAMSnapshot r → R.σ.denote → Prop}
    {InvP InvP' : RAMSnapshot r → R.π.denote → R.σ.denote → Prop}
    (h₁ : ∀ snap s, Inv₁ snap s → Inv₁' snap s)
    (hP : ∀ snap pv s, InvP snap pv s → InvP' snap pv s)
    (p : List Bool × RAMSnapshot r)
    (o : (Cd.R.denote × R.σ.denote) ⊕ (ch.denote × R.π.denote × R.σ.denote))
    (h : PreRel R t game cCh Inv₁ InvP p o) : PreRel R t game cCh Inv₁' InvP' p o := by
  rcases o with ⟨v, s'⟩ | ⟨c, pv, s'⟩
  · obtain ⟨resp, h1, h2, h3⟩ := h
    exact ⟨resp, h1, h2, h₁ _ _ h3⟩
  · obtain ⟨chBits, h1, h2, h3⟩ := h
    exact ⟨chBits, h1, h2, hP _ _ _ h3⟩

end PreRelMono

section Bridge

variable {S₀ : Sig} {O : Ops S₀} {ιT : Type} {T : OracleSpec ιT} {J : Iface S₀ T}
  [BitCodec (Σ g : J.Tag, (J.dom g).denote)]
  [BitCodec (Σ q : (Σ g : J.Tag, (J.dom g).denote), (wireSpec J).Range q)]
  {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S₀ G} {rIn ch rIn2 out : Ty S₀}

/-- The compiled 2-stage canonical transducer with per-kind handler fuels. -/
abbrev arm2T (B w : ℕ) (E : ExtCode O) (EC : ExtCodeC O J)
    (Rd : TwoStageCostedReduction O J G Cd rIn .unit .bool ch rIn2 out) (rc : RedCode2)
    (ksPre ksPost : List ℕ) : TwoStageRAMTransducer :=
  withKindFuels2 (compileRed2B B w E EC Rd rc) ksPre ksPost

end Bridge

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonArm2Phase
