/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompileCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileRed2  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeAssemble  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.DslWordCodecProofs  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore

/-!
# Concrete codec phases for the compiled two-stage transducer (`CompileCodec2`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileCodec2

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMSnapshot RAMInstr
  RAMBinOp ramLoad Fits TwoStageRAMTransducer)
open _root_.ReductionDsl (Sig Ty Env Ops Iface GameCodec TwoStageCostedReduction)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp FrameDiscipline
  wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.Spec (FramePre)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll straight_spec)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open Computational.Proofs.WordRAM.Compile.PhaseSim (haltSnap haltOut)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regSt regOut regLen DesOK DesPre
  DesPost SerHaltPre SerHaltPost serPreCode serPostCode det_post stStoreCode finLoadCode
  finLoadCode_safe pairLoadCode InvN fits_mono)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode phaseProg DesSerOK)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2 compileRed2)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode frameDiscipline_mono
  blockAt_whole initPC handlePC)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compLen compReq)
open Computational.Proofs.WordRAM.Compile.CompileSim (DesSerOKG)
open OracleSpec

/-! ## 1. Generic assembly -/

section Glue

variable {S : Sig} {ι : Type} {T : OracleSpec ι} {I : ReductionDsl.Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

@[expose] def DesSerOKV (I : ReductionDsl.Iface S T) [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (pc : PhaseCode)
    (p : RAMProgram numRegs) (lB tB : Nat) (snap : RAMSnapshot numRegs) (bs : List Bool)
    {Γ : List (Ty S)} (t : Ty S) (ρ : Env Γ) {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (G : t.denote → Prop) : Prop :=
  ∃ (c0 : RAMCfg numRegs) (tP tS hw : Nat) (gP gS : RAMCfg numRegs → RAMCfg numRegs) (hb : Nat)
    (PreS : RAMCfg numRegs → Prop),
    ramLoad w snap bs = some c0 ∧ tP ≤ pc.tPre ∧ tS + hw ≤ pc.tSuf ∧
    BlockSpec (spec := wireSpec I) w M p 0 pc.pre.length (fun c => c = c0) (fun _ _ => True) tP
      (fun c => pure (some (gP c))) ∧
    FramePre w enc ρ pc.offs hb pc.dst pc.room tB (gP c0) ∧
    BlockSpec (spec := wireSpec I) w M p (pc.pre.length + lB) pc.suf.length PreS
      (fun _ _ => True) tS (fun c => pure (some (gS c))) ∧
    ∀ tm, tm ≤ tB → ∀ v c', c'.pc = pc.pre.length + lB →
      FrameDiscipline w enc t hb pc.dst pc.room tm (gP c0) v c' → G v →
      PreS c' ∧
      MainSecurity.Fits w ((gS c').data.regs pc.ptr + MainSecurity.wordsFor w ((gS c').data.regs pc.len)) ∧
      MainSecurity.wordsFor w ((gS c').data.regs pc.len) ≤ hw ∧
      Rel (haltOut w pc.ptr pc.len (gS c'), haltSnap w pc.ptr pc.len (gS c')) (m v)

theorem desSerOK_of_V {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : Nat} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S)} {t : Ty S} {ρ : Env Γ} {β : Type} {m : t.denote → β}
    {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : DesSerOKV I w M enc pc p lB tB snap bs t ρ m Rel (fun _ => True)) :
    DesSerOK I w M enc pc p lB tB snap bs t ρ m Rel :=
  let ⟨c0, tP, tS, hw, gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ⟨c0, tP, tS, hw, gP, gS, hb, PreS, h1, h2, h3, h4, h5, h6, fun tm htm v c' hpc hD => h7 tm htm v c' hpc hD trivial⟩

theorem desSerOKG_of_V {O : Ops S} {w : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    {pc : PhaseCode} {p : RAMProgram numRegs} {lB tB : Nat} {snap : RAMSnapshot numRegs}
    {bs : List Bool} {Γ : List (Ty S)} {t : Ty S} {cm : ReductionDsl.Comp O I Γ t} {ρ : Env Γ}
    {β : Type} {m : t.denote → β} {Rel : List Bool × RAMSnapshot numRegs → β → Prop}
    (h : DesSerOKV I w M enc pc p lB tB snap bs t ρ m Rel
      (fun v => v ∈ Computational.Proofs.WordRAM.Compile.Interface.gsupp I A
        (Computational.Proofs.WordRAM.Compile.Interface.wireEval cm ρ))) :
    DesSerOKG I w M enc A pc p lB tB snap bs cm ρ m Rel := h

theorem desSerOK_haltV (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (pc : PhaseCode) (body : RAMProgram numRegs) (lB tB : Nat)
    (lD HB Hm tD tS tSH : Nat) {Qt St : Ty S} (des sufH : RAMProgram numRegs)
    (glueS glueL : List (RAMInstr numRegs)) (hb : Nat)
    (hlD : des.length = lD) (hlB : body.length = lB)
    (hpre : pc.pre = des ++ glueS) (hsuf : pc.suf = glueL ++ sufH)
    (hptr : pc.ptr = regOut) (hlen : pc.len = regLen)
    (htP : tD + glueS.length ≤ pc.tPre) (htS : glueL.length + tSH ≤ pc.tSuf)
    (InD : List Bool → Qt.denote → Prop)
    (hDes : DesOK (spec := wireSpec I) w M enc (phaseProg pc body) 0 lD HB tD Qt InD)
    (Out : List Bool → St.denote → Prop) (Pser : St.denote → Prop)
    (hH_in : ∃ (tSH' hw' : Nat) (gH : RAMCfg numRegs → RAMCfg numRegs),
      tSH' + hw' ≤ tSH ∧
      BlockSpec (spec := wireSpec I) w M (phaseProg pc body)
        (lD + glueS.length + lB + glueL.length) sufH.length
        (fun c => ∃ v, Pser v ∧ SerHaltPre w enc HB Hm tS St v c)
        (fun c c' => ∀ v, Pser v → SerHaltPre w enc HB Hm tS St v c → SerHaltPost w hw' Out v c c')
        tSH' (fun c => pure (some (gH c))))
    (snap : RAMSnapshot numRegs) (bs : List Bool) (c0 : RAMCfg numRegs)
    (hload : ramLoad w snap bs = some c0) (q : Qt.denote) (hq : InD bs q)
    (hDpre : DesPre w HB tD bs c0)
    {Γ : List (ReductionDsl.Ty S)} (ρ : Env Γ) {t : Ty S} {β : Type} (m : t.denote → β)
    (Rel : List Bool × RAMSnapshot numRegs → β → Prop) (G : t.denote → Prop)
    (hmid : ∀ cD, DesPost w enc HB tD Qt q c0 cD →
      SafeAll w glueS cD ∧ FramePre w enc ρ pc.offs hb pc.dst pc.room tB (execs glueS cD) ∧
      ∀ v c', FrameDiscipline w enc t hb pc.dst pc.room tB (execs glueS cD) v c' → G v →
        SafeAll w glueL c' ∧ ∃ u, Pser u ∧ SerHaltPre w enc HB Hm tS St u (execs glueL c') ∧
          ∀ c'', Out (haltOut w regOut regLen c'') u →
            c''.data.regs regHp = (execs glueL c').data.regs regHp →
            c''.data.regs regFp = (execs glueL c').data.regs regFp →
            c''.data.regs Computational.Proofs.WordRAM.Compile.Phase.regSt =
              (execs glueL c').data.regs Computational.Proofs.WordRAM.Compile.Phase.regSt →
            (∀ a, a < (execs glueL c').data.regs regHp → c''.data.mem a = (execs glueL c').data.mem a) →
            Rel (haltOut w regOut regLen c'', haltSnap w regOut regLen c'') (m v)) :
    DesSerOKV I w M enc pc (phaseProg pc body) lB tB snap bs t ρ m Rel G := by
  set P := phaseProg pc body with hPdef
  have h0 : BlockAt P 0 (des ++ glueS ++ body ++ glueL ++ sufH ++ [.halt pc.ptr pc.len]) := by
    rw [hPdef]; simp only [phaseProg, hpre, hsuf, List.append_assoc]; exact blockAt_whole _
  have hgS : BlockAt P lD glueS := by blk_get h0
  have hgL : BlockAt P (lD + glueS.length + lB) glueL := by blk_get h0
  have hpl : pc.pre.length = lD + glueS.length := by simp [hpre, hlD]
  have hsl : pc.suf.length = glueL.length + sufH.length := by simp [hsuf]
  obtain ⟨gD, hD⟩ := hDes bs q hq
  have hPre := det_seq (o := 0)
    (block_mono hD (Pre' := fun c => c = c0) (fun _ _ h => h ▸ hDpre) (fun _ _ _ _ _ h => h) le_rfl)
    (by simpa using straight_spec (spec := wireSpec I) w M P glueS lD hgS)
    (by rintro _ - rfl - hpost; exact (hmid _ hpost).1)
  obtain ⟨-, hPpost, -⟩ := det_post hPre (Computational.Proofs.WordRAM.Compile.PhaseSim.ramLoad_pc hload) rfl
  obtain ⟨-, hFP, hFD⟩ := hmid _ hPpost
  set c1 := execs glueS (gD c0)
  obtain ⟨tSH', hw', gH, hSH_le, hH⟩ := hH_in
  let FD : t.denote → RAMCfg numRegs → Prop := fun v c' =>
    FrameDiscipline w enc t hb pc.dst pc.room tB c1 v c' ∧ G v
  have hSfx := det_seq (block_mono (straight_spec (spec := wireSpec I) w M P glueL _ hgL)
      (Pre' := fun c => ∃ v, FD v c) (fun c _ h => (hFD h.choose c h.choose_spec.1 h.choose_spec.2).1)
      (fun _ _ _ _ _ h => h) le_rfl) hH (fun _ _ ⟨v, hv, hg⟩ _ _ =>
        let ⟨u, hPu, hu, _⟩ := (hFD v _ hv hg).2; ⟨u, hPu, hu⟩)
  refine ⟨c0, tD + glueS.length, glueL.length + tSH', hw', fun c => execs glueS (gD c),
    fun c => gH (execs glueL c), hb, fun c => ∃ v, FD v c, hload, htP, by omega,
    hpl ▸ block_mono hPre (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl, hFP,
    hpl ▸ hsl ▸ block_mono hSfx (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) le_rfl, ?_⟩
  intro tm htm v c' hpc hv hg; rw [hpl] at hpc
  have hv' := frameDiscipline_mono hv htm
  obtain ⟨-, u, hPu, hSH, hR⟩ := hFD v c' hv' hg
  obtain ⟨-, -, hHpost⟩ := (det_post hSfx (c := c') hpc ⟨v, hv', hg⟩).2
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hHpost u hPu hSH
  exact ⟨⟨v, hv', hg⟩, by rw [hptr, hlen]; exact o2, by rw [hlen]; exact o7, by rw [hptr, hlen]; exact hR _ o1 o3 o4 o5 o6⟩

end Glue

/-! ## 2. Helpers -/

section Helpers

@[expose] def cdLoadCode (dst : Nat) : List (RAMInstr numRegs) := [.load regSt regFp] ++ finLoadCode dst

theorem cdLoadCode_exec (dst : Nat) (c : RAMCfg numRegs) :
    (execs (cdLoadCode dst) c).data.regs regX = c.data.mem (c.data.regs regFp + dst) ∧
    (execs (cdLoadCode dst) c).data.regs regSt = c.data.mem (c.data.regs regFp) ∧
    (execs (cdLoadCode dst) c).data.regs regHp = c.data.regs regHp ∧
    (execs (cdLoadCode dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (cdLoadCode dst) c).data.mem = c.data.mem := by
  simp [cdLoadCode, finLoadCode, exec, RAMData.set, Function.update, RAMBinOp.eval, regFp, regHp, regSt, regX, regC]

theorem cdLoadCode_safe (w dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w dst)
    (h2 : Fits w (c.data.regs regFp + dst)) : SafeAll w (cdLoadCode dst) c :=
  ⟨trivial, finLoadCode_safe w dst _ h1 (by simpa [exec, RAMData.set, Function.update, regFp, regSt] using h2)⟩

theorem upd3_apply (m : Nat → Nat) (a b c FB : Nat) :
    Function.update (Function.update (Function.update m FB a) (FB + 1) b) (FB + 2) c FB = a ∧
    Function.update (Function.update (Function.update m FB a) (FB + 1) b) (FB + 2) c (FB + 1) = b ∧
    Function.update (Function.update (Function.update m FB a) (FB + 1) b) (FB + 2) c (FB + 2) = c ∧
    ∀ z, (z < FB ∨ FB + 2 < z) →
      Function.update (Function.update (Function.update m FB a) (FB + 1) b) (FB + 2) c z = m z := by
  refine ⟨?_, ?_, Function.update_self .., fun z hz => ?_⟩ <;>
    (simp only [Function.update_apply]; split_ifs <;> first | rfl | omega)

@[expose] def store3Code (FB : Nat) (rA rB rC : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const regFp FB, .store regFp rA, .const regLen 1, .bin .add regOut regFp regLen,
    .store regOut rB, .bin .add regOut regOut regLen, .store regOut rC]

@[expose] def splitCode (src : Fin numRegs) : List (RAMInstr numRegs) :=
  [.const regT 1, .bin .add regC src regT, .load regC regC, .load regT src]

@[expose] def resGlue (FB : Nat) : List (RAMInstr numRegs) := splitCode regSt ++ store3Code FB regC regT regX

@[expose] def finGlue (FB : Nat) : List (RAMInstr numRegs) := splitCode regX ++ store3Code FB regSt regT regC

theorem resGlue_exec (FB : Nat) (c : RAMCfg numRegs) :
    (execs (resGlue FB) c).data.regs regFp = FB ∧
    (execs (resGlue FB) c).data.regs regHp = c.data.regs regHp ∧
    (execs (resGlue FB) c).data.mem =
      Function.update (Function.update (Function.update c.data.mem FB
        (c.data.mem (c.data.regs regSt + 1))) (FB + 1) (c.data.mem (c.data.regs regSt))) (FB + 2)
        (c.data.regs regX) := by
  simp [resGlue, splitCode, store3Code, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regHp, regSt, regX, regC, regT, regOut, regLen]

theorem resGlue_safe (w FB : Nat) (c : RAMCfg numRegs) (h1 : Fits w (FB + 2))
    (h2 : Fits w (c.data.regs regSt + 1)) : SafeAll w (resGlue FB) c := by
  simp [resGlue, splitCode, store3Code, SafeAll, Prims.Safe, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regSt, regX, regC, regT, regOut, regLen]
  exact ⟨fits_mono (by omega) h1, by simpa [regSt] using h2, fits_mono (by omega) h1,
    fits_mono (by omega) h1, fits_mono (by omega) h1, h1⟩

theorem finGlue_exec (FB : Nat) (c : RAMCfg numRegs) :
    (execs (finGlue FB) c).data.regs regFp = FB ∧
    (execs (finGlue FB) c).data.regs regHp = c.data.regs regHp ∧
    (execs (finGlue FB) c).data.regs regSt = c.data.regs regSt ∧
    (execs (finGlue FB) c).data.mem =
      Function.update (Function.update (Function.update c.data.mem FB (c.data.regs regSt))
        (FB + 1) (c.data.mem (c.data.regs regX))) (FB + 2) (c.data.mem (c.data.regs regX + 1)) := by
  simp [finGlue, splitCode, store3Code, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regHp, regSt, regX, regC, regT, regOut, regLen]

theorem finGlue_safe (w FB : Nat) (c : RAMCfg numRegs) (h1 : Fits w (FB + 2))
    (h2 : Fits w (c.data.regs regX + 1)) : SafeAll w (finGlue FB) c := by
  simp [finGlue, splitCode, store3Code, SafeAll, Prims.Safe, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regSt, regX, regC, regT, regOut, regLen]
  exact ⟨fits_mono (by omega) h1, by simpa [regX] using h2, fits_mono (by omega) h1,
    fits_mono (by omega) h1, fits_mono (by omega) h1, h1⟩

theorem upd2_apply (m : Nat → Nat) (a b hp : Nat) :
    Function.update (Function.update m hp a) (hp + 1) b hp = a ∧
    Function.update (Function.update m hp a) (hp + 1) b (hp + 1) = b ∧
    ∀ z, z < hp → Function.update (Function.update m hp a) (hp + 1) b z = m z := by
  refine ⟨?_, Function.update_self .., fun z hz => ?_⟩ <;>
    (simp only [Function.update_apply]; split_ifs <;> first | rfl | omega)

@[expose] def preLoadCode (dst : Nat) : List (RAMInstr numRegs) :=
  [.const regC dst, .bin .add regC regFp regC, .load regC regC, .load regOut regC,
    .const regT 1, .bin .add regC regC regT, .load regC regC, .load regLen regC,
    .bin .add regC regC regT, .load regSt regC,
    .copy regX regHp, .store regHp regOut, .bin .add regHp regHp regT,
    .store regHp regLen, .bin .add regHp regHp regT]

theorem preLoadCode_exec (dst : Nat) (c : RAMCfg numRegs) :
    let p := c.data.mem (c.data.regs regFp + dst)
    let q := c.data.mem (p + 1)
    let hp := c.data.regs regHp
    (execs (preLoadCode dst) c).data.regs regX = hp ∧
    (execs (preLoadCode dst) c).data.regs regSt = c.data.mem (q + 1) ∧
    (execs (preLoadCode dst) c).data.regs regHp = hp + 2 ∧
    (execs (preLoadCode dst) c).data.regs regFp = c.data.regs regFp ∧
    (execs (preLoadCode dst) c).data.mem =
      Function.update (Function.update c.data.mem hp (c.data.mem p)) (hp + 1) (c.data.mem q) := by
  simp [preLoadCode, exec, RAMData.set, Function.update, RAMBinOp.eval, regFp, regHp,
    regSt, regX, regC, regT, regOut, regLen]

theorem preLoadCode_safe (w dst : Nat) (c : RAMCfg numRegs) (h1 : Fits w dst)
    (h2 : Fits w (c.data.regs regFp + dst))
    (hp : c.data.mem (c.data.regs regFp + dst) ≤ c.data.regs regHp)
    (hq : c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) ≤ c.data.regs regHp)
    (hhp : Fits w (c.data.regs regHp + 2)) : SafeAll w (preLoadCode dst) c := by
  have f1 : Fits w 1 := fits_mono (by omega) hhp
  have fp1 : Fits w (c.data.mem (c.data.regs regFp + dst) + 1) := fits_mono (by omega) hhp
  have fq1 : Fits w (c.data.mem (c.data.mem (c.data.regs regFp + dst) + 1) + 1) := fits_mono (by omega) hhp
  have fhp1 : Fits w (c.data.regs regHp + 1) := fits_mono (by omega) hhp
  simp [preLoadCode, SafeAll, Prims.Safe, exec, RAMData.set, Function.update,
    RAMBinOp.eval, regFp, regHp, regSt, regX, regC, regT, regOut, regLen]
  exact ⟨h1, by simpa [regFp] using h2, f1, by simpa [regFp] using fp1,
    by simpa [regFp] using fq1, by simpa [regHp] using fhp1, by simpa [regHp] using hhp⟩

end Helpers

/-! ## 2b. In-place 1-bit stage-1 tag pack/shift code -/

section Shift1Code

open Computational.Proofs.WordRAM.RamLib.Run (InR)
open Computational.Proofs.WordRAM.RamLib.Instr (goto condHolds spec_branch)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP SmallF)

abbrev sR2 : Fin numRegs := ⟨2, by decide⟩
abbrev sR6 : Fin numRegs := ⟨6, by decide⟩
abbrev sR7 : Fin numRegs := ⟨7, by decide⟩
abbrev sR8 : Fin numRegs := ⟨8, by decide⟩
abbrev sR9 : Fin numRegs := ⟨9, by decide⟩
abbrev sR10 : Fin numRegs := ⟨10, by decide⟩
abbrev sR11 : Fin numRegs := ⟨11, by decide⟩

@[expose] def shift1Prologue (w : Nat) : List (RAMInstr numRegs) :=
  [.const sR7 1, .const sR8 (w - 1), .bin .shiftLeft sR9 sR7 sR8, .bin .sub sR10 sR9 sR7,
   .copy sR2 regHp, .load regT sR2, .bin .and regT regT sR7, .bin .add regX sR2 sR7]

@[expose] def shift1Body : List (RAMInstr numRegs) :=
  [.load sR6 regX, .bin .and sR11 sR6 sR10, .bin .shiftLeft sR11 sR11 sR7,
   .bin .or sR11 regT sR11, .store sR2 sR11, .bin .and regT sR6 sR9,
   .bin .shiftRight regT regT sR8, .copy sR2 regX, .bin .add regX regX sR7]

@[expose] def shift1Loop (oL : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq regX regC) (oL + shift1Body.length + 2) :: shift1Body ++ [.jump oL]

@[expose] def shift1Code (w o : Nat) : List (RAMInstr numRegs) :=
  .branch (.eq regHp regC) (o + 21) :: shift1Prologue w ++ shift1Loop (o + 9) ++ [.store sR2 regT]

@[simp] theorem shift1Prologue_length (w : Nat) : (shift1Prologue w).length = 8 := rfl
@[simp] theorem shift1Body_length : shift1Body.length = 9 := rfl
@[simp] theorem shift1Loop_length (oL : Nat) : (shift1Loop oL).length = 11 := rfl
@[simp] theorem shift1Code_length (w o : Nat) : (shift1Code w o).length = 21 := rfl

theorem sp_shift1Code {N w o : Nat} (hw : w ≤ N) (ho : o + 21 ≤ N) : SmallP N (shift1Code w o) := by
  simp only [shift1Code, shift1Prologue, shift1Loop, shift1Body, SmallP, SmallF,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil, true_and, and_true]; omega

end Shift1Code

/-! ## 3. Phase codes -/

section Codes

variable {S : Sig}

@[expose] def cdPC (cc : CodecCode S) (w FB dst room xMax lB : Nat) (Bt Ot : Ty S) : PhaseCode where
  pre := cc.des Bt 0 ++ stStoreCode FB
  suf := cdLoadCode dst ++ (serPreCode ++ (cc.ser Ot (cc.desLen Bt + 5 + lB + 4 + 2) ++ serPostCode w))
  ptr := regOut; len := regLen; offs := [0, 1]; dst := dst; room := room
  tPre := cc.tD + 5; tSuf := 4 + (cc.tS + 5); xMax := xMax

@[expose] def resPC (cc : CodecCode S) (w FB dst room xMax lB : Nat) (Yt Rt : Ty S) : PhaseCode where
  pre := cc.des Yt 0 ++ resGlue FB
  suf := pairLoadCode dst ++ (serPreCode ++ (cc.ser Rt (cc.desLen Yt + 11 + lB + 7 + 2) ++ serPostCode w))
  ptr := regOut; len := regLen; offs := [0, 1, 2]; dst := dst; room := room
  tPre := cc.tD + 11; tSuf := 7 + (cc.tS + 5); xMax := xMax

@[expose] def fin2PC (cc : CodecCode S) (w FB dst room xMax lB : Nat) (Bt Yt Ot : Ty S) : PhaseCode where
  pre := cc.des (.prod Bt Yt) 0 ++ finGlue FB
  suf := finLoadCode dst ++ (serPreCode ++ (cc.ser Ot (cc.desLen (.prod Bt Yt) + 11 + lB + 3 + 2) ++ serPostCode w))
  ptr := regOut; len := regLen; offs := [0, 1, 2]; dst := dst; room := room
  tPre := cc.tD + 11; tSuf := 3 + (cc.tS + 5); xMax := xMax

@[expose] def prePC (cc : CodecCode S) (w FB dst room xMax lB : Nat) (Qt Rt Ct : Ty S) : PhaseCode where
  pre := cc.des Qt 0 ++ stStoreCode FB
  suf := preLoadCode dst ++ (serPreCode ++ ((cc.ser (.sum Rt Ct) (cc.desLen Qt + 5 + lB + 15 + 2) ++
    shift1Code w (cc.desLen Qt + 5 + lB + 15 + 2 + cc.serLen (.sum Rt Ct))) ++ serPostCode w))
  ptr := regOut; len := regLen; offs := [0, 1]; dst := dst; room := room
  tPre := cc.tD + 5; tSuf := 15 + (12 * cc.tS + 6); xMax := xMax

section Caps

open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallP SmallF smallP_append wideSum_of_smallP)
open Computational.Proofs.WordRAM.Compile.CodeSizePhase (sp_stStore sp_pairLoad sp_serPre sp_serPost sp_finLoad)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall PCCaps)

theorem sp_cdLoad {N dst : Nat} (hdst : dst ≤ N) : SmallP N (cdLoadCode dst) := by
  simp only [cdLoadCode, finLoadCode, SmallP, SmallF, List.cons_append, List.nil_append, true_and, and_true]; exact hdst

theorem sp_resGlue {N FB : Nat} (hFB : FB ≤ N) (h1 : 1 ≤ N) : SmallP N (resGlue FB) := by
  simp only [resGlue, splitCode, store3Code, SmallP, SmallF, List.cons_append, List.nil_append, true_and, and_true]; omega

theorem sp_finGlue {N FB : Nat} (hFB : FB ≤ N) (h1 : 1 ≤ N) : SmallP N (finGlue FB) := by
  simp only [finGlue, splitCode, store3Code, SmallP, SmallF, List.cons_append, List.nil_append, true_and, and_true]; omega

theorem sp_preLoad {N dst : Nat} (hdst : dst ≤ N) (h1 : 1 ≤ N) : SmallP N (preLoadCode dst) := by
  simp only [preLoadCode, SmallP, SmallF, true_and, and_true]; omega

private theorem pcCaps_of {N L : Nat} {pc : PhaseCode} (hN : 15 ≤ N)
    (hpre : SmallP N pc.pre) (hsuf : SmallP N pc.suf)
    (hlen : pc.pre.length + pc.suf.length ≤ L) (hoffs : ∀ o ∈ pc.offs, o ≤ N) : PCCaps N L pc :=
  ⟨hlen, by rw [wideSum_of_smallP hN hpre, wideSum_of_smallP hN hsuf], hoffs⟩

theorem cdPC_caps {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {w FB dst room xMax lB : Nat} {Bt Ot : Ty S} (hw : w ≤ N) (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Bt + 5 + lB + 4 + 2 + cc.serLen Ot ≤ N) :
    PCCaps N (cc.desLen Bt + cc.serLen Ot + 14) (cdPC cc w FB dst room xMax lB Bt Ot) :=
  pcCaps_of hN (smallP_append.mpr ⟨hc.1 Bt 0 (by omega), sp_stStore hFB (by omega)⟩)
    (smallP_append.mpr ⟨sp_cdLoad hdst, smallP_append.mpr ⟨sp_serPre, smallP_append.mpr ⟨hc.2 Ot _ (by omega), sp_serPost hw⟩⟩⟩)
    (by simp only [cdPC, List.length_append, cc.des_length, cc.ser_length, stStoreCode, cdLoadCode, finLoadCode, serPreCode, serPostCode, List.length_cons, List.length_nil]; omega)
    (by simp only [cdPC, List.mem_cons, List.not_mem_nil, or_false]; omega)

theorem resPC_caps {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {w FB dst room xMax lB : Nat} {Yt Rt : Ty S} (hw : w ≤ N) (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Yt + 11 + lB + 7 + 2 + cc.serLen Rt ≤ N) :
    PCCaps N (cc.desLen Yt + cc.serLen Rt + 23) (resPC cc w FB dst room xMax lB Yt Rt) :=
  pcCaps_of hN (smallP_append.mpr ⟨hc.1 Yt 0 (by omega), sp_resGlue hFB (by omega)⟩)
    (smallP_append.mpr ⟨sp_pairLoad hdst (by omega), smallP_append.mpr ⟨sp_serPre, smallP_append.mpr ⟨hc.2 Rt _ (by omega), sp_serPost hw⟩⟩⟩)
    (by simp only [resPC, List.length_append, cc.des_length, cc.ser_length, resGlue, splitCode, store3Code, pairLoadCode, serPreCode, serPostCode, List.length_cons, List.length_nil]; omega)
    (by simp only [resPC, List.mem_cons, List.not_mem_nil, or_false]; omega)

theorem fin2PC_caps {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {w FB dst room xMax lB : Nat} {Bt Yt Ot : Ty S} (hw : w ≤ N) (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen (.prod Bt Yt) + 11 + lB + 3 + 2 + cc.serLen Ot ≤ N) :
    PCCaps N (cc.desLen (.prod Bt Yt) + cc.serLen Ot + 19) (fin2PC cc w FB dst room xMax lB Bt Yt Ot) :=
  pcCaps_of hN (smallP_append.mpr ⟨hc.1 (.prod Bt Yt) 0 (by omega), sp_finGlue hFB (by omega)⟩)
    (smallP_append.mpr ⟨sp_finLoad hdst, smallP_append.mpr ⟨sp_serPre, smallP_append.mpr ⟨hc.2 Ot _ (by omega), sp_serPost hw⟩⟩⟩)
    (by simp only [fin2PC, List.length_append, cc.des_length, cc.ser_length, finGlue, splitCode, store3Code, finLoadCode, serPreCode, serPostCode, List.length_cons, List.length_nil]; omega)
    (by simp only [fin2PC, List.mem_cons, List.not_mem_nil, or_false]; omega)

theorem prePC_caps {N : Nat} (hN : 15 ≤ N) {cc : CodecCode S} (hc : CodecSmall cc N)
    {w FB dst room xMax lB : Nat} {Qt Rt Ct : Ty S} (hw : w ≤ N) (hFB : FB ≤ N) (hdst : dst ≤ N)
    (hend : cc.desLen Qt + 5 + lB + 15 + 2 + cc.serLen (.sum Rt Ct) + 21 ≤ N) :
    PCCaps N (cc.desLen Qt + cc.serLen (.sum Rt Ct) + 46) (prePC cc w FB dst room xMax lB Qt Rt Ct) :=
  pcCaps_of hN (smallP_append.mpr ⟨hc.1 Qt 0 (by omega), sp_stStore hFB (by omega)⟩)
    (smallP_append.mpr ⟨sp_preLoad hdst (by omega), smallP_append.mpr ⟨sp_serPre,
      smallP_append.mpr ⟨smallP_append.mpr ⟨hc.2 (.sum Rt Ct) _ (by omega), sp_shift1Code hw (by omega)⟩, sp_serPost hw⟩⟩⟩)
    (by simp only [prePC, List.length_append, cc.des_length, cc.ser_length, stStoreCode, preLoadCode, serPreCode, shift1Code_length, serPostCode, List.length_cons, List.length_nil]; omega)
    (by simp only [prePC, List.mem_cons, List.not_mem_nil, or_false]; omega)

end Caps

end Codes

/-! ## 5. The compiled two-stage transducer with concrete codec phases -/

section Codec2

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S}

@[expose] def codecRC2 (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (FB HB dst xI xP xC xR xO xF : Nat) : RedCode2 where
  init := initPC cc w FB HB dst (compReq E EC R.init) xI (compLen E EC R.init) rIn aIn
  pre := prePC cc w FB dst (compReq E EC R.handlePre) xP (compLen E EC R.handlePre) C.Q C.R ch
  cd := cdPC cc w FB dst (compReq E EC R.chDone) xC (compLen E EC R.chDone) aOut ch
  res := resPC cc w FB dst (compReq E EC R.resume) xR (compLen E EC R.resume) rIn2 C.R
  post := handlePC cc w FB dst (compReq E EC R.handlePost) xO (compLen E EC R.handlePost) C.Q C.R
  fin := fin2PC cc w FB dst (compReq E EC R.finish) xF (compLen E EC R.finish) aOut rIn2 out

@[expose] def compileCodec2 (w : Nat) (E : ExtCode O) (EC : ExtCodeC O I)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) (cc : CodecCode S)
    (FB HB dst xI xP xC xR xO xF : Nat) : TwoStageRAMTransducer :=
  compileRed2 w E EC R (codecRC2 w E EC R cc FB HB dst xI xP xC xR xO xF)

abbrev Inv1N (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (HB Δ q₁ q₂ : Nat)
    (σ : Ty S) (n : Nat) (snap : RAMSnapshot numRegs) (s : σ.denote) : Prop :=
  InvN w enc HB Δ (q₁ + q₂ + 1) σ (n + q₂ + 1) snap s

abbrev Inv2N (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (HB Δ q₁ q₂ : Nat)
    (σ : Ty S) (n : Nat) (snap : RAMSnapshot numRegs) (s : σ.denote) : Prop :=
  InvN w enc HB Δ (q₁ + q₂ + 1) σ n snap s

abbrev InvPN (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (HB Δ q₁ q₂ : Nat)
    (π σ : Ty S) (snap : RAMSnapshot numRegs) (pv : π.denote) (s : σ.denote) : Prop :=
  InvN w enc HB Δ (q₁ + q₂ + 1) (.prod π σ) (q₂ + 1) snap (pv, s)

end Codec2

end Computational.Proofs.WordRAM.Compile.CompileCodec2
