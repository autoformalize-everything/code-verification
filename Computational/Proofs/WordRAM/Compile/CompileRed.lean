/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Compose
public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Compiled  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.StatefulChal  -- proof-setup: allow-public-import

/-!
# The generic compiled transducer of a single-stage `CostedReduction`

Untrusted. Generic 3-phase compiler (`PhaseCode`, `compilePhase`, `DesSerOK`, `compileRed`,
`RedHolesR`, `compileRed_eval_eqR*`, `compileRed_descBits_le`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileRed

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMSnapshot RAMInstr ramLoad
  OracleRAMTransducer TransducerWireSpec ramProgramBits)
open _root_.ReductionDsl (Sig Ty Env Ops Comp Iface GameCodec CostedReduction bits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt blockAt_append)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Slots FrameDiscipline wireSpec
  wireBridge AnsPred compSize gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre compFitsW)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltOut haltSnap)
open Computational.Proofs.WordRAM.Compile.Guard (AnswersIn)
open Computational.Proofs.WordRAM.Compile.Simulation (transducer_eval_eq_liftN)
open Computational.Proofs.WordRAM.Compile.Transducer (PhaseOK phaseOK_coup mkTransducer)
open Computational.Proofs.WordRAM.Compile.Compiled (coup_restrict_map)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Simulation (wireRedR)
open Computational.Proofs.WordRAM.Compile.StatefulChal (implA answersIn_implA
  transducer_eval_eq_stateful_of_kernel)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode ExtOK)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC ExtOKC compileComp compLen
  compReq CompXB GenOKC compileComp_ok)
open Computational.Proofs.WordRAM.Compile.CodeSize (wideSum ramProgramBits_le_wide)
open Computational.Proofs.WordRAM.Compile.DescBits (bits_mono)
open OracleComp OracleSpec

/-! ## 1. One phase: codec prefix, compiled body, codec suffix, `halt` -/

section Phase

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Codec code and layout of one phase: the deserialization prefix `pre`, the serialization
suffix `suf`, the halt registers, the body frame (`offs`, `dst`, `room`), and static time caps
for the prefix (`tPre`), the suffix (`tSuf`) and the body's extra time (`xMax`). -/
structure PhaseCode where
  pre : RAMProgram numRegs
  suf : RAMProgram numRegs
  ptr : Fin numRegs
  len : Fin numRegs
  offs : Slots
  dst : Nat
  room : Nat
  tPre : Nat
  tSuf : Nat
  xMax : Nat

/-- The phase program `pre ++ body ++ suf ++ [halt ptr len]`. -/
@[expose] def phaseProg (pc : PhaseCode) (body : List (RAMInstr numRegs)) : RAMProgram numRegs :=
  pc.pre ++ body ++ (pc.suf ++ [.halt pc.ptr pc.len])

/-- The compiled phase program for `cm`. -/
@[expose] def compilePhase (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I) (pc : PhaseCode)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) : RAMProgram numRegs :=
  phaseProg pc (compileComp w E EC cm pc.offs pc.dst pc.pre.length)

/-- Fuel of a phase: prefix, body (`B * cost + xMax`), suffix, and the final `halt`. -/
@[expose] def phaseFuel (B : Nat) (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) : Nat :=
  pc.tPre + (B * cm.cost + pc.xMax) + pc.tSuf + 1

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

/-- **Codec obligation (Des/Ser hole) of one phase.** For the phase program `p` whose body has
length `lB`, on input `bs` from `snap`: the prefix (`[0, |pre|)`) loads and deserializes into a
`FramePre` frame for `ρ` (for every body-time head `≤ tB`), within `pc.tPre`; the suffix
(`[|pre| + lB, |pre| + lB + |suf|)`) runs within `tS` with `tS + hw ≤ pc.tSuf`; and every
frame-disciplined body exit is accepted by the suffix, whose halt output fits (`≤ hw` words) and is
`Rel`-related to `m v`. -/
@[expose] def DesSerOK (I : Iface S T) [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (pc : PhaseCode)
    (p : RAMProgram numRegs) (lB tB : Nat) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} (t : Ty S) (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) : Prop :=
  ∃ (c0 : RAMCfg numRegs) (tP tS hw : Nat) (gP gS : RAMCfg numRegs → RAMCfg numRegs) (hb : Nat)
    (PreS : RAMCfg numRegs → Prop),
    ramLoad w snap bs = some c0 ∧ tP ≤ pc.tPre ∧ tS + hw ≤ pc.tSuf ∧
    BlockSpec (spec := wireSpec I) w M p 0 pc.pre.length (fun c => c = c0) (fun _ _ => True) tP
      (fun c => pure (some (gP c))) ∧
    FramePre w enc ρ pc.offs hb pc.dst pc.room tB (gP c0) ∧
    BlockSpec (spec := wireSpec I) w M p (pc.pre.length + lB) pc.suf.length PreS
      (fun _ _ => True) tS (fun c => pure (some (gS c))) ∧
    ∀ tm, tm ≤ tB → ∀ v c', c'.pc = pc.pre.length + lB →
      FrameDiscipline w enc t hb pc.dst pc.room tm (gP c0) v c' →
      PreS c' ∧
      MainSecurity.Fits w ((gS c').data.regs pc.ptr +
        MainSecurity.wordsFor w ((gS c').data.regs pc.len)) ∧
      MainSecurity.wordsFor w ((gS c').data.regs pc.len) ≤ hw ∧
      Rel (haltOut w pc.ptr pc.len (gS c'), haltSnap w pc.ptr pc.len (gS c')) (m v)

/-- **`PhaseOK` from a correct generator and the codec obligation.** -/
theorem phaseOK_of_genOKC {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {B : Nat} {Γ : List (Ty S)} {t : Ty S} {cm : Comp O I Γ t} {g : Gen}
    {lB req : Nat} {X : Env Γ → Nat} (hg : GenOKC w M enc A B g lB req X cm) (pc : PhaseCode)
    (hreq : req ≤ pc.room) (snap : RAMSnapshot numRegs) (bs : List Bool) (ρ : Env Γ)
    (hX : X ρ ≤ pc.xMax) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop)
    (hds : DesSerOK I w M enc pc (phaseProg pc (g pc.offs pc.dst pc.pre.length)) lB
      (B * cm.cost + pc.xMax) snap bs t ρ m Rel)
    (hfits : compFitsW w enc A cm ρ) :
    PhaseOK w M enc A (phaseProg pc (g pc.offs pc.dst pc.pre.length))
      (pc.tPre + (B * cm.cost + pc.xMax) + pc.tSuf + 1) snap bs cm ρ m Rel := by
  obtain ⟨hl, time, htb, ok⟩ := hg
  have hblk : BlockAt (phaseProg pc (g pc.offs pc.dst pc.pre.length)) pc.pre.length
      (g pc.offs pc.dst pc.pre.length) := blockAt_append _ _ _
  have hok := (ok _ pc.offs pc.dst pc.room pc.pre.length hreq hblk).toCompOK
  have ht : time ρ ≤ B * cm.cost + pc.xMax := by have := htb ρ; omega
  obtain ⟨c0, tP, tS, hw, gP, gS, hb, PreS, hload, htP, htS, hP, hpre, hS, hsuf⟩ := hds
  have hlen : (g pc.offs pc.dst pc.pre.length).length = lB := hl _ _ _
  refine ⟨c0, pc.pre.length, lB, pc.suf.length, tP, tS, hw, gP, gS, pc.offs, pc.dst,
    pc.room, time, hb, PreS, pc.ptr, pc.len, hload, hP,
    Computational.Proofs.WordRAM.Compile.Compose.FramePre.mono_head hpre ht, hfits, hok, hS,
    ?_, by omega, fun v c' hpc hD => hsuf (time ρ) ht v c' hpc hD⟩
  simp only [phaseProg, List.append_assoc]
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega)]
  simp [hlen, show pc.pre.length + lB + pc.suf.length - pc.pre.length - lB - pc.suf.length = 0
    by omega]

end Phase

/-! ## 2. The generic compiled transducer -/

section Red

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

/-- Codec code of the three phases. -/
structure RedCode where
  init : PhaseCode
  step : PhaseCode
  fin : PhaseCode

/-- **The compiled transducer** of `R` at word size `w`, body time constant `28`. -/
@[expose] def compileRed (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (rc : RedCode) : OracleRAMTransducer :=
  mkTransducer (compilePhase w E EC rc.init R.init) (compilePhase w E EC rc.step R.handle)
    (compilePhase w E EC rc.fin R.finish) (phaseFuel 28 rc.init R.init)
    (phaseFuel 28 rc.step R.handle) (phaseFuel 28 rc.fin R.finish)

variable [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

end Red

/-! ## 3. Description length -/

section Size

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

theorem compilePhase_length (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I) (pc : PhaseCode)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    (compilePhase w E EC pc cm).length =
      pc.pre.length + (compileComp w E EC cm pc.offs pc.dst pc.pre.length).length +
        pc.suf.length + 1 := by
  simp only [compilePhase, phaseProg, List.length_append, List.length_singleton]
  omega

/-- Program bits from a length cap `L` and a wide-field cap `Wd` (small fields `≤ N`). -/
theorem ramProgramBits_le_caps {p : RAMProgram numRegs} {L N Wd : Nat} (hL : p.length ≤ L)
    (hW : wideSum N p ≤ Wd) :
    ramProgramBits p ≤ 28 * (L + 2) * bits (L + numRegs + N) + 5 * Wd := by
  have h := ramProgramBits_le_wide N p
  have hb : bits (p.length + numRegs + N) ≤ bits (L + numRegs + N) := bits_mono (by omega)
  have hm : 28 * (p.length + 2) * bits (p.length + numRegs + N) ≤
      28 * (L + 2) * bits (L + numRegs + N) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hb
  omega

end Size

end Computational.Proofs.WordRAM.Compile.CompileRed
