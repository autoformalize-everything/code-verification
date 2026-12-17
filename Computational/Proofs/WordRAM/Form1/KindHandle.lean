/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.T1Phases  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.KindFuel  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.GenOKCAt  -- proof-setup: allow-public-import

/-!
# Form-1: per-query handle phases (`phaseOKG_of_genOKCF`)

Untrusted. Connects the input-specialized compiler bound (`GenOKCF` in `GenOKCAt`) to `PhaseOKG`
at any per-environment body budget `tB ≥ F ρ`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.KindHandle

open _root_.MainSecurity (BitCodec RAMMacros RAMSnapshot)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockAt blockAt_append)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg)
open Computational.Proofs.WordRAM.Compile.CompileSim (PhaseOKG DesSerOKG)
open Computational.Proofs.WordRAM.Form1.GenOKCAt (GenOKCF)
open OracleComp OracleSpec

/-- **`PhaseOKG` from `GenOKCF` and `DesSerOKG`** at a per-env body budget `tB ≥ F ρ`. -/
theorem phaseOKG_of_genOKCF {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {Γ : List (Ty S)} {t : Ty S}
    {cm : Comp O I Γ t} {g : Gen} {lB req : Nat} {F : Env Γ → Nat}
    (hg : GenOKCF w M enc A g lB req F cm) (pc : PhaseCode) (hreq : req ≤ pc.room)
    (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ) (tB : Nat) (hF : F ρ ≤ tB)
    {β : Type} (m : t.denote → β) (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hds : DesSerOKG I w M enc A pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB tB snap bs
      cm ρ m Rel)
    (hfits : compFitsW w enc A cm ρ) :
    PhaseOKG w M enc A (phaseProg pc (g pc.offs pc.dst pc.pre.length))
      (pc.tPre + tB + pc.tSuf + 1) snap bs cm ρ m Rel := by
  obtain ⟨hl, time, htb, ok⟩ := hg
  have hblk : BlockAt (phaseProg pc (g pc.offs pc.dst pc.pre.length)) pc.pre.length
      (g pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  have hok := ok _ pc.offs pc.dst pc.room pc.pre.length hreq hblk
  have ht : time ρ ≤ tB := (htb ρ).trans hF
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hds
  have hlen : (g pc.offs pc.dst pc.pre.length).length = lB := hl _ _ _
  refine ⟨c0, pc.pre.length, lB, pc.suf.length, tP, tS, hw, gP, gS, pc.offs, pc.dst, pc.room, time,
    hb, PreS, pc.ptr, pc.len, hload, hP,
    Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head hpre ht, hfits, hok, hS,
    ?_, by omega, fun v c' hpc hD hv => hsuf (time ρ) ht v c' hpc hD hv⟩
  simp only [phaseProg, List.append_assoc]
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega)]
  simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0
    by omega]

end Computational.Proofs.WordRAM.Form1.KindHandle
