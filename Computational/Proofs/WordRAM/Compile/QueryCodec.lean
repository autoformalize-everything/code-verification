/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Codec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeMacroWord  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.MacroExtDet
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # Wrappers from `OpIface.SerI` / `MacroWord.Des` to `Codec.SerFOK` / `Codec.DesFOK` (`QueryCodec`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.QueryCodec

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMBinOp Fits
  writeWords packBits)
open _root_.ReductionDsl (Sig Ty SigCodec)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr ValFitsW)
open Computational.Proofs.WordRAM.Compile.ExprCompile (blockAt_cast)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT regOut regSt Repr_valFitsW)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs Safe SafeAll execs_cons execs_nil
  straight_spec Repr_stable)
open Computational.Proofs.WordRAM.Compile.Templates.Common (det_seq block_mono)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPost DesFPre DesFOK)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ)
open Computational.Proofs.WordRAM.Compile.MacroExtDet (DetB QFree noQ_of_block DetB.queries)
open Computational.Proofs.WordRAM.Compile.MacroWord.Nav (rR rT rONE rZ rWR rSB navFrom fne_of)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc det_param DetB.len_eq)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (desCode desAlloc desTime dst
  Repr_lower_all)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComp (desSz desCode_length desTime_le
  des_det_valFlat)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (SerIPre SerIPost DesIPre DesIPost
  SerI qfree_desCode ne_of_not_scratch)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (SmallF SmallP smallP_append)
open Computational.Proofs.WordRAM.Compile.CodeSizeMacroWord (sp_desCode)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyNodes)
open OracleSpec

export Computational.Proofs.WordRAM.Compile.MacroWord.Des (ValFlat valFlat_of_tyFlat)

/-! ## 1. Exact word length of loose word encodings without `nat` / `tbl` -/

@[expose] def NoNatTbl {S : Sig} : Ty S → Prop
  | .base _ | .unit | .bool => True
  | .nat | .tbl _ => False
  | .opt t | .list t => NoNatTbl t
  | .prod t u | .sum t u => NoNatTbl t ∧ NoNatTbl u

theorem NoNatTbl.noTbl {S : Sig} : ∀ {t : Ty S}, NoNatTbl t → t.NoTbl
  | .base _, _ | .unit, _ | .bool, _ => trivial
  | .nat, h | .tbl _, h => h.elim
  | .opt t, h | .list t, h => NoNatTbl.noTbl (t := t) h
  | .prod t u, h | .sum t u, h => ⟨NoNatTbl.noTbl (t := t) h.1, NoNatTbl.noTbl (t := u) h.2⟩

theorem forall₂_flatten_length {α : Type} {R : α → List Nat → Prop} {f : α → List Nat}
    (hf : ∀ x ws, R x ws → ws.length = (f x).length) :
    ∀ {l : List α} {cs : List (List Nat)},
      List.Forall₂ R l cs → cs.flatten.length = (l.flatMap f).length
  | [], [], _ => rfl
  | x :: _, c :: _, .cons hx hxs => by
      simp only [List.flatten_cons, List.flatMap_cons, List.length_append, hf x c hx,
        forall₂_flatten_length hf hxs]

theorem looseWordEnc_length {S : Sig} [SigCodec S] {W : Nat} (hW : 0 < W) :
    ∀ (t : Ty S), NoNatTbl t → ∀ (v : t.denote) (ws : List Nat),
      t.LooseWordEnc W v ws → ws.length = (t.wordEnc W v).length
  | .base _, _, _, _, ⟨_, rfl, hpl, _⟩ => by
      simp [ReductionDsl.Ty.wordEnc, hpl, DslWordCodecProofs.packBits_length hW]
  | .unit, _, _, _, rfl | .opt _, _, none, _, rfl => rfl
  | .bool, _, b, _, rfl => by cases b <;> rfl
  | .nat, h, _, _, _ | .tbl _, h, _, _, _ => h.elim
  | .opt t, h, some a, _, ⟨ws', rfl, hl⟩ => by
      simp [ReductionDsl.Ty.wordEnc, looseWordEnc_length hW t h a ws' hl]
  | .prod t u, h, v, _, ⟨w₁, w₂, rfl, h₁, h₂⟩ => by
      simp [ReductionDsl.Ty.wordEnc, looseWordEnc_length hW t h.1 v.1 w₁ h₁,
        looseWordEnc_length hW u h.2 v.2 w₂ h₂]
  | .sum t _, h, .inl a, _, ⟨ws', rfl, hl⟩ => by
      simp [ReductionDsl.Ty.wordEnc, looseWordEnc_length hW t h.1 a ws' hl]
  | .sum _ u, h, .inr b, _, ⟨ws', rfl, hl⟩ => by
      simp [ReductionDsl.Ty.wordEnc, looseWordEnc_length hW u h.2 b ws' hl]
  | .list t, h, _, _, ⟨_, rfl, hcs⟩ => by
      simp [ReductionDsl.Ty.wordEnc,
        forall₂_flatten_length (fun x ws hx => looseWordEnc_length hW t h x ws hx) hcs]

private theorem desAlloc_le_wordEnc {S : Sig} [SigCodec S] {w : Nat} (hw : 0 < w) :
    ∀ (t : Ty S) (v : t.denote), desAlloc w t v ≤ 2 * tyNodes t + (t.wordEnc w v).length
  | .base _, _ => by
      simp [desAlloc, tyNodes, sEnc, ReductionDsl.Ty.wordEnc, DslWordCodecProofs.packBits_length hw]
      bound_solve
  | .unit, _ | .bool, _ | .nat, _ | .list _, _ | .tbl _, _ | .opt _, none => by
      simp [desAlloc, tyNodes]
  | .opt t, some a => by
      have := desAlloc_le_wordEnc hw t a
      simp only [desAlloc, tyNodes, ReductionDsl.Ty.wordEnc, List.length_cons] at *; bound_solve
  | .prod t u, v => by
      have := desAlloc_le_wordEnc hw t v.1; have := desAlloc_le_wordEnc hw u v.2
      simp only [desAlloc, tyNodes, ReductionDsl.Ty.wordEnc, List.length_append] at *; bound_solve
  | .sum t _, .inl a => by
      have := desAlloc_le_wordEnc hw t a
      simp only [desAlloc, tyNodes, ReductionDsl.Ty.wordEnc, List.length_cons] at *; bound_solve
  | .sum _ u, .inr b => by
      have := desAlloc_le_wordEnc hw u b
      simp only [desAlloc, tyNodes, ReductionDsl.Ty.wordEnc, List.length_cons] at *; bound_solve

/-! ## 2. `SerI` → `SerFOK` wrappers -/

@[expose] def SerKeep (i : Fin numRegs) : Prop := i = regFp ∨ i = regSt ∨ i = regOut
@[expose] def DesKeep (i : Fin numRegs) : Prop := i = regFp ∨ i = regSt ∨ i = regOut ∨ i = regQ

@[expose] def serWrapTagPro (w tag : Nat) : List (RAMInstr numRegs) :=
  [.const rONE 1, .const rZ 0, .const rWR w, .copy rR regX, .copy rSB regHp, .copy regQ regC,
   .const rT tag, .store regC rT, .bin .add regC regC rONE]

@[expose] def serWrapEpi : List (RAMInstr numRegs) :=
  [.bin .sub regQ regC regQ, .bin .mul regQ regQ rWR]

@[expose] def serWrapTagCode (w tag : Nat) (code : Nat → List (RAMInstr numRegs)) (o : Nat) :
    List (RAMInstr numRegs) :=
  serWrapTagPro w tag ++ code (o + 9) ++ serWrapEpi

theorem serWrapTagCode_length {w tag len : Nat} {code : Nat → List (RAMInstr numRegs)}
    (hl : ∀ o, (code o).length = len) (o : Nat) :
    (serWrapTagCode w tag code o).length = len + 11 := by
  simp [serWrapTagCode, serWrapTagPro, serWrapEpi, hl]

private theorem writeWords_update_cons (mem : Nat → Nat) (c0 tag : Nat) (ws : List Nat) :
    writeWords (Function.update mem c0 tag) (c0 + 1) ws = writeWords mem c0 (tag :: ws) := by
  funext i; simp only [writeWords, List.length_cons, Function.update_apply]
  by_cases h1 : c0 + 1 ≤ i ∧ i < c0 + 1 + ws.length
  · rw [ite_eq_left h1, ite_eq_left (⟨by bound_solve, by bound_solve⟩ : c0 ≤ i ∧ i < c0 + (ws.length + 1)),
      show i - c0 = (i - (c0 + 1)) + 1 by bound_solve]; rfl
  · by_cases heq : i = c0
    · subst heq; simp
    · simp only [h1, ite_false]; cond_solve

@[expose] def SerWrapTagOut {S : Sig} [SigCodec S] (w tag : Nat) {t : Ty S} (S0 : SerI w t)
    (n : Nat) (wsFull : List Nat) (v : t.denote) : Prop :=
  ∃ ws, wsFull = tag :: ws ∧ t.LooseWordEnc w v ws ∧ ws.length = S0.words v ∧
    n = wsFull.length * w ∧ ValFitsW w sEnc t v

private theorem serWrapTagPro_exec (w tag : Nat) (c : RAMCfg numRegs) :
    let c1 := execs (serWrapTagPro w tag) c
    c1.data.mem = Function.update c.data.mem (c.data.regs regC) tag ∧ c1.data.regs rONE = 1 ∧
    c1.data.regs rZ = 0 ∧ c1.data.regs rWR = w ∧ c1.data.regs rR = c.data.regs regX ∧
    c1.data.regs rSB = c.data.regs regHp ∧ c1.data.regs regQ = c.data.regs regC ∧
    c1.data.regs regC = c.data.regs regC + 1 ∧ c1.data.regs regHp = c.data.regs regHp ∧
    c1.data.regs regFp = c.data.regs regFp ∧ c1.data.regs regSt = c.data.regs regSt ∧
    c1.data.regs regOut = c.data.regs regOut ∧ c1.queries = c.queries := by
  simp (config := {decide := true}) [serWrapTagPro, execs_cons, execs_nil, exec, RAMData.set,
    RAMBinOp.eval]

private theorem serWrapEpi_exec (c : RAMCfg numRegs) :
    let c' := execs serWrapEpi c
    c'.data.mem = c.data.mem ∧
    c'.data.regs regQ = (c.data.regs regC - c.data.regs regQ) * c.data.regs rWR ∧
    c'.data.regs regC = c.data.regs regC ∧ c'.data.regs regHp = c.data.regs regHp ∧
    c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regSt = c.data.regs regSt ∧
    c'.data.regs regOut = c.data.regs regOut ∧ c'.queries = c.queries := by
  simp (config := {decide := true}) [serWrapEpi, execs_cons, execs_nil, exec, RAMData.set,
    RAMBinOp.eval]

section SerFOK

variable {S : Sig} [SigCodec S] {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

theorem SerI.toSerFHOK_tag_gen {w tag : Nat} (hw : 0 < w) (htag : Fits w tag) {t : Ty S}
    (S0 : SerI w t) (hstk : S0.stk = 0) (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat)
    (hblk : BlockAt p o (serWrapTagCode w tag S0.code o))
    (hS tS : t.denote → Nat) (hhS : ∀ v, (1 + S0.words v) * w ≤ hS v)
    (htS : ∀ v, S0.time v + 11 ≤ tS v) :
    ∀ v : t.denote, ∃ g : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := spec) w M p o (S0.len + 11)
        (fun c => Repr w sEnc hb (c.data.regs regHp) c.data.mem t v (c.data.regs regX) ∧
          c.data.regs regHp ≤ c.data.regs regC ∧ Fits w (c.data.regs regC + hS v))
        (SerFPost regC regQ SerKeep (hS v) (SerWrapTagOut w tag S0) v) (tS v)
        (fun c => pure (some (g c))) := by
  intro v; have hrC : MacroWord.Nav.rC = regC := rfl
  have hmul := Nat.le_mul_of_pos_right (1 + S0.words v) hw
  have hhSv := hhS v; have htSv := htS v; simp only [serWrapTagCode, List.append_assoc] at hblk
  have hBody : BlockAt p (o + 9) (S0.code (o + 9)) := blockAt_cast _ hblk.right.left rfl
  have hEpi : BlockAt p (o + (9 + S0.len)) serWrapEpi :=
    blockAt_cast _ hblk.right.right (by rw [S0.code_length]; simp [serWrapTagPro]; bound_solve)
  obtain ⟨gS, hSB⟩ := S0.ok (spec := spec) M p (o + 9) hb v hBody
  have hNQ := noQ_of_block hBody (S0.qfree (o + 9)); rw [S0.code_length] at hNQ
  have hSBq : BlockSpec (spec := spec) w M p (o + 9) S0.len (SerIPre w hb t v S0.stk (S0.words v))
      (fun c c' => c' = gS c ∧ SerIPost w t v S0.stk (S0.words v) c c' ∧ c'.queries = c.queries)
      (S0.time v) (fun c => pure (some (gS c))) :=
    hSB.mono' (fun _ h => h) (fun c hpc hpre h2 => ⟨h2, DetB.queries hSB hNQ hpc hpre⟩) le_rfl
  have h1 := block_mono (straight_spec (spec := spec) w M p (serWrapTagPro w tag) o hblk.left)
    (Pre' := fun c => Repr w sEnc hb (c.data.regs regHp) c.data.mem t v (c.data.regs regX) ∧
      c.data.regs regHp ≤ c.data.regs regC ∧ Fits w (c.data.regs regC + hS v))
    (Post' := fun c c1 => c1 = execs (serWrapTagPro w tag) c ∧
      (Repr w sEnc hb (c.data.regs regHp) c.data.mem t v (c.data.regs regX) ∧
        c.data.regs regHp ≤ c.data.regs regC ∧ Fits w (c.data.regs regC + hS v)))
    (fun c _ ⟨_, _, hF⟩ => by
      have hf1 : Fits w 1 := Phase.fits_mono (by bound_solve) hF
      simp (config := {decide := true}) [serWrapTagPro, SafeAll, Safe, exec, RAMData.set,
        RAMBinOp.eval, hf1, (show Fits w w from Nat.lt_two_pow_self),
        Phase.fits_mono (Nat.zero_le 1) hf1, htag,
        Phase.fits_mono (by bound_solve : c.data.regs regC + 1 ≤ c.data.regs regC + hS v) hF])
    (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl
  have h12 := det_seq h1 hSBq fun c _ _ _ ⟨_, hR, hcur, hF⟩ => by
    obtain ⟨hm, h1', h0', hwr, hR', hsb, -, hC, hhp, -, -, -, -⟩ := serWrapTagPro_exec w tag c
    exact ⟨h1', h0', hwr, by rw [hhp, hsb], by rw [hsb, hstk, hrC, hC]; bound_solve,
      by rw [hm, hhp, hR']
         exact Repr_stable w sEnc (fun _ _ _ => Function.update_of_ne (by bound_solve) tag c.data.mem) t _ _ hR,
      by rw [hrC, hC]; exact Phase.fits_mono (by bound_solve) hF⟩
  have h123 := det_seq h12 (straight_spec (spec := spec) w M p serWrapEpi (o + (9 + S0.len)) hEpi)
    fun c _ _ _ ⟨⟨_, _, _, hF⟩, _, _, ⟨ws, _, _, _, hC2, _, hK2⟩, _⟩ => by
      rw [hrC] at hC2
      obtain ⟨-, -, -, hwr1, -, -, hQ1, hC1, -, -, -, -, -⟩ := serWrapTagPro_exec w tag c
      have hQ2 := (hK2 regQ (by decide)).trans hQ1; have hWR2 := (hK2 rWR (by decide)).trans hwr1
      have hd : (gS (execs (serWrapTagPro w tag) c)).data.regs regC -
          (gS (execs (serWrapTagPro w tag) c)).data.regs regQ = 1 + S0.words v := by
        rw [hC2, hC1, hQ2]; bound_solve
      have hsub := Phase.fits_mono (by bound_solve : 1 + S0.words v ≤ c.data.regs regC + hS v) hF
      have hmulF := Phase.fits_mono (by bound_solve : (1 + S0.words v) * w ≤ c.data.regs regC + hS v) hF
      simp (config := {decide := true}) only [serWrapEpi, SafeAll, Safe, exec, RAMData.set,
        RAMBinOp.eval, Function.update_apply, hd, hWR2, hsub, hmulF, ite_true, ite_false, and_self]
  rw [show (serWrapTagPro w tag).length + S0.len + serWrapEpi.length = S0.len + 11 by
    simp [serWrapTagPro, serWrapEpi]; bound_solve] at h123
  refine ⟨_, block_mono h123 (fun _ _ h => h) ?_ (by simp [serWrapTagPro, serWrapEpi]; bound_solve)⟩
  rintro c c' - ⟨hR, _, -⟩ - ⟨⟨⟨-, -⟩, -, -, ⟨ws, hl, hwsl, hm2, hC2, -, hK2⟩, hq2⟩, rfl, -⟩
  rw [hrC] at hC2 hm2
  obtain ⟨hm1, -, -, hwr1, -, -, hQ1, hC1, hhp1, hfp1, hst1, hout1, hq1⟩ := serWrapTagPro_exec w tag c
  obtain ⟨hm3, hQ3, hC3, hhp3, hfp3, hst3, hout3, hq3⟩ := serWrapEpi_exec (gS (execs (serWrapTagPro w tag) c))
  have hQ2 := (hK2 regQ (by decide)).trans hQ1; have hWR2 := (hK2 rWR (by decide)).trans hwr1
  refine ⟨tag :: ws,
    ⟨ws, rfl, hl, hwsl, by rw [hQ3, hC2, hC1, hQ2, hWR2]; simp [hwsl]; congr 1; bound_solve,
      Repr_valFitsW w sEnc hb _ _ t _ _ hR⟩,
    by simp [hwsl]; bound_solve,
    by rw [hm3, ← writeWords_update_cons, ← hm1]; funext a; rw [hm2 a (by rw [hstk]; bound_solve), hC1],
    by rw [hC3, hC2, hC1]; simp [hwsl]; bound_solve, by rw [hhp3, hK2 regHp (by decide), hhp1],
    by rw [hq3, hq2, hq1], ?_⟩
  rintro i (rfl | rfl | rfl)
  · rw [hfp3, hK2 regFp (by decide), hfp1]
  · rw [hst3, hK2 regSt (by decide), hst1]
  · rw [hout3, hK2 regOut (by decide), hout1]

end SerFOK

/-! ## 3. `desCode` (`ValFlat`) → `Codec.DesFOK` wrappers -/

@[expose] def desWrapPro (w : Nat) : List (RAMInstr numRegs) :=
  [.const rONE 1, .const rZ 0, .const rWR w, .copy rSB regC, .copy rR regHp,
   .bin .add regHp regHp rONE]

@[expose] def desWrapEpi : List (RAMInstr numRegs) := [.load regX rR]

@[expose] def desWrapCode (w : Nat) (code : Nat → List (RAMInstr numRegs)) (o : Nat) :
    List (RAMInstr numRegs) := desWrapPro w ++ code (o + 6) ++ desWrapEpi

theorem desWrapCode_length {w len : Nat} {code : Nat → List (RAMInstr numRegs)}
    (hl : ∀ o, (code o).length = len) (o : Nat) : (desWrapCode w code o).length = len + 7 := by
  simp [desWrapCode, desWrapPro, desWrapEpi, hl]

private theorem desWrapPro_exec (w : Nat) (c : RAMCfg numRegs) :
    let c1 := execs (desWrapPro w) c
    c1.data.mem = c.data.mem ∧ c1.data.regs rONE = 1 ∧ c1.data.regs rZ = 0 ∧
    c1.data.regs rWR = w ∧ c1.data.regs rSB = c.data.regs regC ∧
    c1.data.regs rR = c.data.regs regHp ∧ c1.data.regs regHp = c.data.regs regHp + 1 ∧
    c1.data.regs regFp = c.data.regs regFp ∧ c1.data.regs regSt = c.data.regs regSt ∧
    c1.data.regs regOut = c.data.regs regOut ∧ c1.data.regs regQ = c.data.regs regQ ∧
    c1.queries = c.queries := by
  simp (config := {decide := true}) [desWrapPro, execs_cons, execs_nil, exec, RAMData.set,
    RAMBinOp.eval]

private theorem desWrapEpi_exec (c : RAMCfg numRegs) :
    let c' := execs desWrapEpi c
    c'.data.mem = c.data.mem ∧ c'.data.regs regX = c.data.mem (c.data.regs rR) ∧
    c'.data.regs regHp = c.data.regs regHp ∧ c'.data.regs regFp = c.data.regs regFp ∧
    c'.data.regs regSt = c.data.regs regSt ∧ c'.data.regs regOut = c.data.regs regOut ∧
    c'.data.regs regQ = c.data.regs regQ ∧ c'.queries = c.queries := by
  simp (config := {decide := true}) [desWrapEpi, execs_cons, execs_nil, exec, RAMData.set]

section DesFOK

variable {S : Sig} [SigCodec S] {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

@[expose] def DesValFlatIn {S : Sig} [SigCodec S] (w : Nat) (t : Ty S) (bs : List Bool)
    (v : t.denote) : Prop :=
  bs = @BitCodec.encode _ (t.wordCodec w) v ∧ ValFitsW w sEnc t v ∧ ValFlat t v

theorem desValFlat_toDesFOK_gen {w : Nat} (hw : 0 < w) {t : Ty S} (hno : t.NoTbl)
    (M : RAMMacros) (p : RAMProgram numRegs) (o hb : Nat)
    (hblk : BlockAt p o (desWrapCode w (fun o' => desCode t o' [] false) o))
    (tD : Nat → Nat) (htD : ∀ n, tyNodes t * (2 * tyNodes t + 28) + 7 * (n / w) + 10 ≤ tD n) :
    DesFOK (spec := spec) w M sEnc p o (desSz t [] false + 7) hb regC regT regX DesKeep t tD
      (DesValFlatIn w t) := by
  rintro bs v ⟨rfl, hvf, hvflat⟩
  set bsE := @BitCodec.encode _ (t.wordCodec w) v
  have hmax : max w 1 = w := Nat.max_eq_left hw
  have hpk : packBits w bsE = t.wordEnc w v := by
    simpa [hmax] using DslWordCodecProofs.packBits_encode w t v
      (by rw [hmax]; exact DslWordCodecProofs.wFits_of_valFitsW hw t v hvf)
  have hwe : (t.wordEnc w v).length = bsE.length / w := by
    rw [show bsE.length = (t.wordEnc w v).length * w by
      simpa [hmax] using DslWordCodecProofs.encode_length w t v, Nat.mul_div_cancel _ hw]
  have hl : t.LooseWordEnc w v (packBits w bsE) :=
    hpk ▸ DslWordCodecProofs.looseWordEnc_wordEnc hw t hno v
  have halloc' := desAlloc_le_wordEnc hw t v; have htime' := desTime_le w t v [] false
  simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at htime'
  have hmul : tyNodes t * (2 * tyNodes t + 14) + 14 * tyNodes t = tyNodes t * (2 * tyNodes t + 28) := by
    nat_ring
  have htd := htD bsE.length
  have halloc : desAlloc w t v + 3 ≤ tD bsE.length := by bound_solve
  have htime : desTime w t v [] false + 7 ≤ tD bsE.length := by bound_solve
  simp only [desWrapCode, List.append_assoc] at hblk
  have hBody : BlockAt p (o + 6) (desCode t (o + 6) [] false) := blockAt_cast _ hblk.right.left rfl
  have hEpi : BlockAt p (o + (6 + desSz t [] false)) desWrapEpi :=
    blockAt_cast _ hblk.right.right (by rw [desCode_length]; simp [desWrapPro]; bound_solve)
  have hD0 : ∃ g, DetB (spec := spec) w M p (o + 6) (desSz t [] false)
      (DesIPre w (packBits w bsE) (desAlloc w t v)) g
      (DesIPost w t v (packBits w bsE) (desAlloc w t v)) (desTime w t v [] false) := by
    refine det_param (spec := spec) (DesIPre w (packBits w bsE) (desAlloc w t v))
      (fun c => c.data.regs rR) (fun R c => c.data.regs rR = R ∧ DesIPre w (packBits w bsE) (desAlloc w t v) c)
      (DesIPost w t v (packBits w bsE) (desAlloc w t v)) (fun _ h => ⟨rfl, h⟩) fun R => ?_
    obtain ⟨g, hg⟩ := des_det_valFlat (spec := spec) (M := M) (p := p) hw t (o + 6) [] false R v
      (packBits w bsE) hvflat hvf hl hBody
    have hd : ∀ (mem : Nat → Nat), dst mem R [] false = R := fun _ => Nat.add_zero R
    exact ⟨g, DetB.len_eq (hg.mono' (fun _ ⟨e, h1, h0, hwr, hlt, hsb, hds, hbuf, hfit⟩ =>
      { hR := e, one := h1, zero := h0, wr := hwr, nav := trivial, dlt := by rw [hd, ← e]; exact hlt,
        sb := hsb, dsb := by rw [hd, ← e]; exact hds, buf := hbuf, fit := hfit })
      (fun _ _ _ ⟨q1, q2, q3, q4, q5⟩ e => by
        simp only [hd] at q3 q4; subst e
        exact ⟨q1, q5 _ (fne_of rfl) (fne_of rfl) (fne_of rfl) (fne_of rfl) (fne_of rfl)
            (fne_of rfl) (fne_of rfl) (fne_of rfl), q2,
          fun _ hle => Repr_lower_all hle t v _ q3, q4,
          fun i hi hh => q5 i (ne_of_not_scratch hi rfl) (ne_of_not_scratch hi rfl)
            (ne_of_not_scratch hi rfl) (ne_of_not_scratch hi rfl) (ne_of_not_scratch hi rfl)
            (ne_of_not_scratch hi rfl) (ne_of_not_scratch hi rfl) hh⟩) le_rfl) (desCode_length t (o + 6) [] false)⟩
  obtain ⟨gD, hDB⟩ := hD0
  have hNQ := noQ_of_block hBody (qfree_desCode t (o + 6) [] false); rw [desCode_length] at hNQ
  have hDBq : BlockSpec (spec := spec) w M p (o + 6) (desSz t [] false)
      (DesIPre w (packBits w bsE) (desAlloc w t v))
      (fun c c' => c' = gD c ∧ DesIPost w t v (packBits w bsE) (desAlloc w t v) c c' ∧
        c'.queries = c.queries) (desTime w t v [] false) (fun c => pure (some (gD c))) :=
    hDB.mono' (fun _ h => h) (fun c hpc hpre h2 => ⟨h2, DetB.queries hDB hNQ hpc hpre⟩) le_rfl
  have h1 := block_mono (straight_spec (spec := spec) w M p (desWrapPro w) o hblk.left)
    (Pre' := DesFPre w hb regC regT (tD bsE.length) bsE)
    (Post' := fun c c1 => c1 = execs (desWrapPro w) c ∧ DesFPre w hb regC regT (tD bsE.length) bsE c)
    (fun c _ ⟨_, _, _, _, _, hF⟩ => by
      have hf1 : Fits w 1 := Phase.fits_mono (by bound_solve) hF
      simp (config := {decide := true}) [desWrapPro, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval,
        hf1, (show Fits w w from Nat.lt_two_pow_self), Phase.fits_mono (Nat.zero_le 1) hf1,
        Phase.fits_mono (by bound_solve : c.data.regs regHp + 1 ≤ c.data.regs regHp + tD bsE.length) hF])
    (fun _ _ _ hc _ h => ⟨h, hc⟩) le_rfl
  have h12 := det_seq h1 hDBq fun c _ _ _ ⟨_, _, hW, hbelow, _, _, hF⟩ => by
    obtain ⟨hm, h1', h0', hwr, hsb, hR', hhp, -, -, -, -, -⟩ := desWrapPro_exec w c
    exact ⟨h1', h0', hwr, by rw [hR', hhp]; bound_solve, by rw [hsb, hhp]; bound_solve,
      Or.inr (by rw [hsb, hR']; exact hbelow),
      fun i hi => by rw [hm, hsb]; exact hW i hi, by rw [hhp]; exact Phase.fits_mono (by bound_solve) hF⟩
  have h123 := det_seq h12 (straight_spec (spec := spec) w M p desWrapEpi (o + (6 + desSz t [] false)) hEpi)
    (fun _ _ _ _ _ => by simp [desWrapEpi, SafeAll, Safe])
  rw [show ((desWrapPro w).length + desSz t [] false) + desWrapEpi.length = desSz t [] false + 7 by
    simp [desWrapPro, desWrapEpi]; bound_solve] at h123
  refine ⟨_, block_mono h123 (fun _ _ h => h) ?_ (by simp [desWrapPro, desWrapEpi]; bound_solve)⟩
  rintro c c' - ⟨-, -, -, -, hbhp, -⟩ - ⟨⟨⟨-, -⟩, -, -, ⟨hhp2, hrR2, -, hRepr2, hmem2, hK2⟩, hq2⟩, rfl, -⟩
  obtain ⟨hm1, -, -, -, -, hR1, hhp1, hfp1, hst1, hout1, hQ1, hq1⟩ := desWrapPro_exec w c
  obtain ⟨hm3, hX3, hhp3, hfp3, hst3, hout3, hQ3, hq3⟩ := desWrapEpi_exec (gD (execs (desWrapPro w) c))
  refine ⟨by rw [hm3, hhp3, hhp2, hX3, hrR2]; exact hRepr2 hb (by rw [hhp1]; bound_solve),
    by rw [hhp3, hhp2, hhp1]; bound_solve, by rw [hhp3, hhp2, hhp1]; bound_solve,
    fun a _ => by rw [hm3, hmem2 a (by rw [hR1]; bound_solve) (Or.inl (by rw [hhp1]; bound_solve)), hm1],
    by rw [hq3, hq2, hq1], ?_⟩
  rintro i (rfl | rfl | rfl | rfl)
  · rw [hfp3, hK2 regFp (by decide) (by decide), hfp1]
  · rw [hst3, hK2 regSt (by decide) (by decide), hst1]
  · rw [hout3, hK2 regOut (by decide) (by decide), hout1]
  · rw [hQ3, hK2 regQ (by decide) (by decide), hQ1]

end DesFOK

/-! ## 4. Code-size (`SmallP N`) bounds for query blocks -/

section CodeSize

variable {S : Sig}

theorem sp_serWrapTagPro {N w tag : Nat} (hN : 1 ≤ N) (hw : w ≤ N) (htag : tag ≤ N) :
    SmallP N (serWrapTagPro w tag) := by simp [serWrapTagPro, SmallP, SmallF]; bound_solve

theorem sp_serWrapEpi (N : Nat) : SmallP N serWrapEpi := by simp [serWrapEpi, SmallP, SmallF]

theorem sp_desWrap_flat {N w o : Nat} (t : Ty S) (hN : 1 ≤ N) (hw : w ≤ N)
    (hend : o + (desSz t [] false + 7) ≤ N) :
    SmallP N (desWrapCode w (fun o' => desCode t o' [] false) o) :=
  smallP_append.2 ⟨smallP_append.2 ⟨by simp [desWrapPro, SmallP, SmallF]; bound_solve,
    sp_desCode N t (o + 6) [] false (by rw [desCode_length]; bound_solve)⟩,
    by simp [desWrapEpi, SmallP, SmallF]⟩

end CodeSize

end Computational.Proofs.WordRAM.Compile.QueryCodec
