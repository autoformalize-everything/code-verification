/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroExtIface  -- proof-setup: allow-public-import

/-! # Generic macro-call code for `.op` nodes (`MacroSpec`, `opFin`, `opFin_det`, `gen_op`). Untrusted. -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.MacroExt

open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMData RAMInstr RAMCond RAMBinOp
  Fits wordsFor unpackWords wordBits writeWords packBits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr)
open RamLib.Spec (BlockSpec BlockAt)
open RamLib.Instr (macroRun macroCfg macroOK)
open Interface (numRegs regHp regFp Slots Repr FrameDiscipline ValFitsW exprFitsW opFitsK)
open Spec (FramePre ExprOK)
open Prims (exec execs Safe SafeAll execs_pc)
open Compose (Mid FinPost pre_of_mid disc_repr seq_det FramePre.mono_head Mid.ofDisc Mid.refl)
open ExprCompile (Gen GenOK ExtCode ExtOK codeUn)
open MacroExtDet (DetB det_straight det_seq det_vac det_macro QFree QFree.append noQ_of_block
  DetB.queries NoQ isQuery)
open MacroExtIface (rR rX rC rT rONE rZ rWR rSB rBuf rBits rOutL SerI DesI SerIPre SerIPost
  DesIPre DesIPost Scratch SerScratch det_param DetB.len_eq det_point blockAt_app fits_mono
  fits_pos unpackWords_list writeWords_in writeWords_out packBits_length wordsFor_mul_ge
  repr_valFitsW)
open OracleComp OracleSpec

variable {S : Sig} {O : Ops S}

private theorem det_seq' {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)] {r w : Nat}
    {M : RAMMacros} {p : RAMProgram r} {o o' la lb tA tB : Nat} {PA PB : RAMCfg r → Prop}
    {gA gB : RAMCfg r → RAMCfg r} {QA QB : RAMCfg r → RAMCfg r → Prop}
    (hA : DetB (spec := spec) w M p o la PA gA QA tA)
    (hB : DetB (spec := spec) w M p o' lb PB gB QB tB) (he : o' = o + la)
    (hmid : ∀ c, PA c → QA c (gA c) → PB (gA c)) :
    DetB (spec := spec) w M p o (la + lb) PA (fun c => gB (gA c))
      (fun c c' => QA c (gA c) ∧ QB (gA c) c') (tA + tB) :=
  det_seq hA (he ▸ hB) (fun c _ hp hq => hmid c hp hq)

private theorem wordsFor_mul' {w : Nat} (hw : 0 < w) (n : Nat) : wordsFor w (w * n) = n := by
  unfold wordsFor; simp only [show ¬(w = 0) by omega, ite_false]
  rw [show w * n + w - 1 = (w - 1) + w * n by cases n <;> [simp; (rw [Nat.mul_succ]; omega)],
    Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem ExprOK.unaryDet {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {p : RAMProgram numRegs} {Γ : List (Ty S)} {t ta : Ty S} (e : Expr O Γ t) (a : Expr O Γ ta)
    (offs : Slots) (dst room o la lf : Nat) (tA tF : Env Γ → Nat) (hroom : 2 ≤ room)
    (hA : ExprOK w M enc p o la a offs (dst + 1) (room - 1) tA)
    (hfits : ∀ ρ, exprFitsW w enc e ρ → exprFitsW w enc a ρ)
    (hF : ∀ (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
      [BitCodec (Σ q : spec.Domain, spec.Range q)], ∃ g, DetB (spec := spec) w M p (o + la) lf
        (fun c => FramePre w enc ρ offs hb dst room (tF ρ) c ∧ exprFitsW w enc e ρ ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem ta (a.eval ρ)
            (c.data.mem (c.data.regs regFp + (dst + 1))))
        g (fun c c' => c'.queries = c.queries ∧ FinPost w enc t hb dst (tF ρ) (e.eval ρ) c c')
        (tF ρ)) :
    ExprOK w M enc p o (la + lf) e offs dst room (fun ρ => tA ρ + tF ρ) := by
  intro ρ hb ι spec _ _
  obtain ⟨gA, hA⟩ := hA ρ hb (spec := spec); obtain ⟨gF, hF⟩ := hF ρ hb (spec := spec)
  have hA' := hA.mono
    (Pre' := fun c => c.pc = o ∧ FramePre w enc ρ offs hb dst room (tA ρ + tF ρ) c ∧ exprFitsW w enc e ρ)
    (fun c h => ⟨h.1, FramePre.mono_head (pre_of_mid (dst' := dst + 1) (room' := room - 1)
      h.2.1 (Mid.refl dst room c) (Nat.zero_le _) (by omega) (by omega)) (by omega), hfits ρ h.2.2⟩)
    (fun _ _ _ h => h) le_rfl
  have key : ∀ c, FramePre w enc ρ offs hb dst room (tA ρ + tF ρ) c →
      FrameDiscipline w enc ta hb (dst + 1) (room - 1) (tA ρ) c (a.eval ρ) (gA c) →
      Mid dst room (tA ρ) c (gA c) ∧ FramePre w enc ρ offs hb dst room (tF ρ) (gA c) ∧
      Repr w enc hb ((gA c).data.regs regHp) (gA c).data.mem ta (a.eval ρ)
        ((gA c).data.mem ((gA c).data.regs regFp + (dst + 1))) := fun c hP hd =>
    let hm := (Mid.ofDisc hd).widen (dst := dst) (room := room) (by omega) (by omega)
    ⟨hm, FramePre.mono_head (pre_of_mid hP hm (by omega) le_rfl le_rfl) (by omega), disc_repr hd⟩
  have hAll := seq_det hA' hF fun c _ hP ⟨_, hd⟩ =>
    let ⟨_, k2, k3⟩ := key c hP.1 hd; ⟨k2, hP.2, k3⟩
  refine ⟨fun c => gF (gA c), hAll.mono (fun _ h => h) ?_ le_rfl⟩
  rintro c _ ⟨-, hP, _⟩ ⟨hpc, rfl, ⟨hq, hd⟩, hqF, hfin⟩
  exact ⟨hpc, rfl, by rw [hqF, hq], hfin.discipline (key c hP hd).1 (by omega) le_rfl⟩

@[expose] def macroW0 : Nat := 64

structure MacroSpec (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    {O : Ops S} (o : O.Op) where
  ImgD : (O.dom o).denote → List Nat → Prop
  ImgC : (O.cod o).denote → List Nat → Prop
  ser : SerI w enc (O.dom o) ImgD
  des : DesI w enc (O.cod o) ImgC
  id : Nat
  resBits : (O.cod o).denote → List Bool
  cost_le : M.cost id ≤ O.cost o
  run : ∀ (x : (O.dom o).denote) (ws : List Nat), ValFitsW w enc (O.dom o) x → ImgD x ws →
    M.run id (ws.flatMap (wordBits w)) = pure (some (resBits (O.eval o x)))
  img : ∀ y, ValFitsW w enc (O.cod o) y → ImgC y (packBits w (resBits y))
  words_le : ∀ x, ValFitsW w enc (O.dom o) x → ValFitsW w enc (O.cod o) (O.eval o x) →
    ser.words x + (packBits w (resBits (O.eval o x))).length + 1 ≤ opFitsK * (O.ioW o x + 1)
  w0_le : macroW0 ≤ w

@[expose] def opPre (w stk dst : Nat) : List (RAMInstr numRegs) :=
  [.const rONE 1, .const rZ 0, .const rWR w, .const rT (dst + 1), .bin .add rT regFp rT,
   .load rR rT, .copy rSB regHp, .const rT stk, .bin .add rC rSB rT, .copy rBuf rC]

@[expose] def opMid : List (RAMInstr numRegs) :=
  [.bin .sub rBits rC rBuf, .bin .mul rBits rBits rWR, .copy rX rC]

@[expose] def opPost (dst : Nat) : List (RAMInstr numRegs) :=
  [.bin .sub rT rWR rONE, .bin .add rOutL rOutL rT, .bin .div rOutL rOutL rWR,
   .copy rSB rX, .bin .add regHp rX rOutL, .const rT dst, .bin .add rR regFp rT]

@[expose] def opFin {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (id : Nat) {t u : Ty S}
    {ImgD : t.denote → List Nat → Prop} {ImgC : u.denote → List Nat → Prop}
    (ser : SerI w enc t ImgD) (des : DesI w enc u ImgC) (dst oF : Nat) :
    List (RAMInstr numRegs) :=
  opPre w ser.stk dst ++ (ser.code (oF + 10) ++ (opMid ++
    ([.macro id rBuf rBits rX rOutL] ++ (opPost dst ++ des.code (oF + 21 + ser.len)))))

@[expose] def opFinLen {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {t u : Ty S}
    {ImgD : t.denote → List Nat → Prop} {ImgC : u.denote → List Nat → Prop}
    (ser : SerI w enc t ImgD) (des : DesI w enc u ImgC) : Nat := 21 + ser.len + des.len

@[expose] def opReq (ra : Nat) : Nat := max 2 (ra + 1)

section Spec

variable {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}

@[expose] def MacroSpec.gen {o : O.Op} (I : MacroSpec w M enc o) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => opFin I.id I.ser I.des dst oF)

@[expose] def MacroSpec.opLen {o : O.Op} (I : MacroSpec w M enc o) (la : Nat) : Nat :=
  la + opFinLen I.ser I.des

@[expose] def MacroSpec.outW {o : O.Op} (I : MacroSpec w M enc o) (y : (O.cod o).denote) : Nat :=
  (packBits w (I.resBits y)).length

@[expose] def macroOpX {o : O.Op} (I : MacroSpec w M enc o) (x : (O.dom o).denote) : Nat :=
  let y := O.eval o x
  21 + I.ser.time x + I.des.time y + I.ser.stk + I.ser.words x + I.outW y + I.des.alloc y

end Spec

@[expose] def macroExtCode {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    (base : ExtCode O) (I : (o : O.Op) → MacroSpec w M enc o) : ExtCode O :=
  { base with op := fun o ga la => (I o).gen ga la, opLen := fun o la => (I o).opLen la,
              opReq := fun _ ra => opReq ra, opX := fun o x => macroOpX (I o) x }

theorem opFin_length {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (id : Nat) {t u : Ty S}
    {ImgD : t.denote → List Nat → Prop} {ImgC : u.denote → List Nat → Prop}
    (ser : SerI w enc t ImgD) (des : DesI w enc u ImgC) (dst oF : Nat) :
    (opFin id ser des dst oF).length = opFinLen ser des := by
  simp only [opFin, opFinLen, opPre, opMid, opPost, List.length_append, List.length_cons,
    List.length_nil, ser.code_length, des.code_length]; omega

theorem qfree_lit {is : List (RAMInstr numRegs)} (h : is.all (fun i => !isQuery i) = true) :
    QFree is := fun i hi => by simpa using List.all_eq_true.1 h i hi

theorem qfree_opFin {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} (id : Nat) {t u : Ty S}
    {ImgD : t.denote → List Nat → Prop} {ImgC : u.denote → List Nat → Prop}
    (ser : SerI w enc t ImgD) (des : DesI w enc u ImgC) (dst oF : Nat) :
    QFree (opFin id ser des dst oF) :=
  (qfree_lit rfl).append ((ser.qfree _).append ((qfree_lit rfl).append
    ((qfree_lit rfl).append ((qfree_lit rfl).append (des.qfree _)))))

section Helpers

theorem opPre_safe {w stk dst : Nat} {c : RAMCfg numRegs} (hw : 0 < w) (hd1 : Fits w (dst + 1))
    (hfd1 : Fits w (c.data.regs regFp + (dst + 1))) (hstk : Fits w stk)
    (hhstk : Fits w (c.data.regs regHp + stk)) : SafeAll w (opPre w stk dst) c := by
  have h1 : Fits w 1 := Nat.one_lt_two_pow hw.ne'
  have h0 : Fits w 0 := Nat.two_pow_pos w
  have hww : Fits w w := Nat.lt_two_pow_self
  simp +decide [opPre, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, h1, h0, hww, hd1, hfd1, hstk, hhstk]

theorem opPre_facts (w stk dst : Nat) (c : RAMCfg numRegs) :
    let c' := execs (opPre w stk dst) c
    c'.data.mem = c.data.mem ∧ c'.data.regs regHp = c.data.regs regHp ∧
    c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs rONE = 1 ∧ c'.data.regs rZ = 0 ∧
    c'.data.regs rWR = w ∧ c'.data.regs rR = c.data.mem (c.data.regs regFp + (dst + 1)) ∧
    c'.data.regs rSB = c.data.regs regHp ∧ c'.data.regs rC = c.data.regs regHp + stk ∧
    c'.data.regs rBuf = c.data.regs regHp + stk := by
  simp +decide [opPre, execs, exec, RAMData.set, RAMBinOp.eval]

theorem opMid_safe {w n : Nat} {c : RAMCfg numRegs} (hC : c.data.regs rC = c.data.regs rBuf + n)
    (hWR : c.data.regs rWR = w) (hn : Fits w n) (hnw : Fits w (n * w)) : SafeAll w opMid c := by
  have hsub : c.data.regs rC - c.data.regs rBuf = n := by omega
  simp +decide [opMid, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, hsub, hWR, hn, hnw]

theorem opMid_facts {w n : Nat} {c : RAMCfg numRegs} (hC : c.data.regs rC = c.data.regs rBuf + n)
    (hWR : c.data.regs rWR = w) :
    let c' := execs opMid c
    c'.data.mem = c.data.mem ∧ c'.data.regs rBits = n * w ∧ c'.data.regs rX = c.data.regs rBuf + n ∧
    ∀ i, i ≠ rBits → i ≠ rX → c'.data.regs i = c.data.regs i := by
  have hsub : c.data.regs rC - c.data.regs rBuf = n := by omega
  exact ⟨by simp [opMid, execs, exec, RAMData.set],
    by simp +decide [opMid, execs, exec, RAMData.set, RAMBinOp.eval, hsub, hWR],
    by simp +decide [opMid, execs, exec, RAMData.set, RAMBinOp.eval, hC],
    fun _ hi1 hi2 => by simp [opMid, execs, exec, RAMData.set, Function.update_of_ne hi1, Function.update_of_ne hi2]⟩

theorem opPost_safe {w L dst : Nat} {c : RAMCfg numRegs} (hw : 0 < w)
    (hWR : c.data.regs rWR = w) (hONE : c.data.regs rONE = 1) (hOutL : c.data.regs rOutL = L)
    (hL : Fits w (L + (w - 1))) (hhp : Fits w (c.data.regs rX + (L + (w - 1)) / w))
    (hdst : Fits w dst) (hfdst : Fits w (c.data.regs regFp + dst)) : SafeAll w (opPost dst) c := by
  have hw1 : Fits w (w - 1) := fits_mono (Nat.lt_two_pow_self (n := w)) (by omega)
  have hdiv : Fits w ((L + (w - 1)) / w) := fits_mono hL (Nat.div_le_self _ _)
  simp +decide [opPost, SafeAll, Safe, exec, RAMData.set, RAMBinOp.eval, hWR, hONE, hOutL, hw1,
    hL, hdiv, hhp, hdst, hfdst]

theorem opPost_facts {w L dst : Nat} {c : RAMCfg numRegs}
    (hWR : c.data.regs rWR = w) (hONE : c.data.regs rONE = 1) (hOutL : c.data.regs rOutL = L) :
    let c' := execs (opPost dst) c
    c'.data.mem = c.data.mem ∧ c'.data.regs rSB = c.data.regs rX ∧
    c'.data.regs regHp = c.data.regs rX + (L + (w - 1)) / w ∧
    c'.data.regs rR = c.data.regs regFp + dst ∧ c'.data.regs regFp = c.data.regs regFp ∧
    c'.data.regs rONE = c.data.regs rONE ∧ c'.data.regs rZ = c.data.regs rZ ∧
    c'.data.regs rWR = c.data.regs rWR := by
  simp +decide [opPost, execs, exec, RAMData.set, RAMBinOp.eval, hWR, hONE, hOutL]

theorem ceil_eq_wordsFor {w : Nat} (hw : 0 < w) (L : Nat) : (L + (w - 1)) / w = wordsFor w L := by
  unfold wordsFor; simp only [show ¬(w = 0) by omega, ite_false]; congr 1; omega

end Helpers

theorem opFin_det {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} (o : O.Op) (I : MacroSpec w M enc o) (a : Expr O Γ (O.dom o))
    {p : RAMProgram numRegs} (offs : Slots) (dst room oF : Nat) (hroom : 2 ≤ room)
    (hblk : BlockAt p oF (opFin I.id I.ser I.des dst oF))
    (ρ : Env Γ) (hb : Nat) {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] :
    let tF := M.cost I.id + macroOpX I (a.eval ρ)
    ∃ g, DetB (spec := spec) w M p oF (opFinLen I.ser I.des)
      (fun c => FramePre w enc ρ offs hb dst room tF c ∧ exprFitsW w enc (Expr.op o a) ρ ∧
        Repr w enc hb (c.data.regs regHp) c.data.mem (O.dom o) (a.eval ρ)
          (c.data.mem (c.data.regs regFp + (dst + 1))))
      g (fun c c' => c'.queries = c.queries ∧
        FinPost w enc (O.cod o) hb dst tF ((Expr.op o a).eval ρ) c c') tF := by
  intro tF
  have hNQ : NoQ p oF (oF + opFinLen I.ser I.des) := by
    have := noQ_of_block hblk (qfree_opFin I.id I.ser I.des dst oF); rwa [opFin_length] at this
  obtain ⟨hb1, hr1⟩ := blockAt_app hblk (by rfl : (opPre w I.ser.stk dst).length = 10)
  obtain ⟨hb2, hr2⟩ := blockAt_app hr1 (I.ser.code_length _)
  obtain ⟨hb3, hr3⟩ := blockAt_app hr2 (by rfl : opMid.length = 3)
  obtain ⟨hb4, hr4⟩ := blockAt_app (n := 1) (b₁ := [_]) hr3 rfl
  obtain ⟨hb5, hb6⟩ := blockAt_app hr4 (by rfl : (opPost dst).length = 7)
  have hm4 : p[oF + 13 + I.ser.len]? = some (.macro I.id rBuf rBits rX rOutL) := by
    have := hb4.singleton; rwa [show oF + 10 + I.ser.len + 3 = oF + 13 + I.ser.len by omega] at this
  have hb5' : BlockAt p (oF + 14 + I.ser.len) (opPost dst) := by
    rwa [show oF + 10 + I.ser.len + 3 + 1 = oF + 14 + I.ser.len by omega] at hb5
  have hb6' : BlockAt p (oF + 21 + I.ser.len) (I.des.code (oF + 21 + I.ser.len)) := by
    rwa [show oF + 10 + I.ser.len + 3 + 1 + 7 = oF + 21 + I.ser.len by omega] at hb6
  refine det_point _ _ fun c0 hpc0 hpre0 => ?_
  obtain ⟨⟨-, -, hb0, hwin, hbh, hfit0, -⟩, ⟨-, hyFits, hK⟩, hrepr0⟩ := hpre0
  let x := a.eval ρ; let y := O.eval o x; let n := I.ser.words x; let bits := I.resBits y
  let wsOut := packBits w bits; let outW := wsOut.length; let stk := I.ser.stk
  let hp0 := c0.data.regs regHp; let fp0 := c0.data.regs regFp
  have hXeq : macroOpX I x = 21 + I.ser.time x + I.des.time y + stk + n + outW + I.des.alloc y := rfl
  have htFeq : tF = M.cost I.id + macroOpX I x := rfl
  have hw : 0 < w := fits_pos hfit0 (by omega)
  have hxFits : ValFitsW w enc (O.dom o) x := repr_valFitsW (O.dom o) x _ hrepr0
  have hwle : n + outW + 1 ≤ opFitsK * (O.ioW o x + 1) := I.words_le x hxFits hyFits
  have hWide : Fits w ((n + outW + 1) * w) := fits_mono hK
    (calc (n + outW + 1) * w ≤ opFitsK * (O.ioW o x + 1) * w := Nat.mul_le_mul_right w hwle
      _ = opFitsK * w * (O.ioW o x + 1) := by rw [Nat.mul_right_comm])
  have hbitsLe : bits.length ≤ outW * w := by have := wordsFor_mul_ge hw bits.length; rwa [← packBits_length hw] at this
  have hX : stk + n + outW ≤ tF := by rw [htFeq, hXeq]; omega
  have hhpOut : Fits w (c0.data.regs regHp + stk + n + outW) := fits_mono hfit0 (by omega)
  let c1 := execs (opPre w stk dst) c0
  have hsafe1 : SafeAll w (opPre w stk dst) c0 :=
    opPre_safe hw (fits_mono hfit0 (by omega)) (fits_mono hfit0 (by omega))
      (fits_mono hfit0 (by omega)) (fits_mono hfit0 (by omega))
  obtain ⟨m1, r1Hp, r1Fp, r1One, r1Z, r1WR, r1R, r1SB, r1C, r1Buf⟩ := opPre_facts w stk dst c0
  have hpc1 : c1.pc = oF + 10 := by simp [c1, hpc0, opPre]
  have d1 : DetB (spec := spec) w M p oF 10 (fun c => c = c0) (execs (opPre w stk dst)) (fun _ _ => True) 10 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (opPre w stk dst) oF hb1).mono'
      (fun _ h => h ▸ hsafe1) (fun _ _ _ _ => trivial) le_rfl
  have hSerPre : SerIPre w enc hb (O.dom o) x stk n c1 :=
    ⟨r1One, r1Z, r1WR, by rw [show c1.data.regs regHp = hp0 from r1Hp, show c1.data.regs rSB = hp0 from r1SB],
      by rw [show c1.data.regs rSB = hp0 from r1SB, show c1.data.regs rC = hp0 + stk from r1C],
      by rw [r1Hp, m1, r1R]; exact hrepr0, by rw [r1C]; exact fits_mono hfit0 (by omega)⟩
  obtain ⟨gSer, hSer⟩ := I.ser.ok (spec := spec) M p (oF + 10) hb x hb2
  let c2 := gSer c1
  obtain ⟨hpc2, ⟨ws, hwsL, hwsLen, m2, r2C, r2SB, r2o⟩, -⟩ := hSer.facts hpc1 hSerPre
  change ws.length = n at hwsLen
  have d2 : DetB (spec := spec) w M p (oF + 10) I.ser.len (fun c => c = c1) gSer (fun _ _ => True) (I.ser.time x) :=
    hSer.mono' (fun _ h => h ▸ hSerPre) (fun _ _ _ _ => trivial) le_rfl
  have r2Hp : c2.data.regs regHp = hp0 := (r2o regHp (by decide)).trans r1Hp
  have r2Fp : c2.data.regs regFp = fp0 := (r2o regFp (by decide)).trans r1Fp
  have r2One : c2.data.regs rONE = 1 := (r2o rONE (by decide)).trans r1One
  have r2Z : c2.data.regs rZ = 0 := (r2o rZ (by decide)).trans r1Z
  have r2WR : c2.data.regs rWR = w := (r2o rWR (by decide)).trans r1WR
  have r2Buf : c2.data.regs rBuf = hp0 + stk := (r2o rBuf (by decide)).trans r1Buf
  have r2C' : c2.data.regs rC = c2.data.regs rBuf + n := by rw [r2C, r1C, r2Buf]
  let c3 := execs opMid c2
  have hsafe3 : SafeAll w opMid c2 :=
    opMid_safe r2C' r2WR (fits_mono hfit0 (by omega)) (fits_mono hWide (Nat.mul_le_mul_right w (by omega)))
  obtain ⟨m3, r3Bits, r3X, r3o⟩ := opMid_facts r2C' r2WR
  have hpc3 : c3.pc = oF + 13 + I.ser.len := by
    dsimp only [c3, c2]; rw [execs_pc, hpc2]; simp only [opMid, List.length_cons, List.length_nil]; omega
  have d3 : DetB (spec := spec) w M p (oF + 10 + I.ser.len) 3 (fun c => c = c2) (execs opMid) (fun _ _ => True) 3 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) opMid (oF + 10 + I.ser.len) hb3).mono'
      (fun _ h => h ▸ hsafe3) (fun _ _ _ _ => trivial) le_rfl
  have r3Buf : c3.data.regs rBuf = hp0 + stk := (r3o rBuf (by decide) (by decide)).trans r2Buf
  have r3Fp : c3.data.regs regFp = fp0 := (r3o regFp (by decide) (by decide)).trans r2Fp
  have r3One : c3.data.regs rONE = 1 := (r3o rONE (by decide) (by decide)).trans r2One
  have r3Z : c3.data.regs rZ = 0 := (r3o rZ (by decide) (by decide)).trans r2Z
  have r3WR : c3.data.regs rWR = w := (r3o rWR (by decide) (by decide)).trans r2WR
  have r3X' : c3.data.regs rX = hp0 + stk + n := by rw [r3X, r2Buf]
  have hwf_nw : wordsFor w (c3.data.regs rBits) = n := by rw [r3Bits, Nat.mul_comm]; exact wordsFor_mul' hw n
  have hunpack : unpackWords w c3.data.mem (c3.data.regs rBuf) (c3.data.regs rBits) = ws.flatMap (wordBits w) := by
    rw [r3Buf, r3Bits, Nat.mul_comm, ← hwsLen]
    refine unpackWords_list hw c3.data.mem (hp0 + stk) ws fun i hi => ?_
    rw [m3, m2 _ (by rw [show c1.data.regs rSB = hp0 from r1SB]; omega), m1,
      show c1.data.regs rC = hp0 + stk from r1C]
    exact writeWords_in c0.data.mem (hp0 + stk) ws i hi
  have hmrun : macroRun (spec := spec) w M c3 rBuf rBits I.id = pure (some bits) := by
    simp only [macroRun, hunpack, I.run x ws hxFits hwsL, simulateQ_pure]; rfl
  let tMac := 1 + M.cost I.id + n + outW
  let c4 := macroCfg w M c3 rBuf rBits rX rOutL I.id bits
  have d4 : DetB (spec := spec) w M p (oF + 13 + I.ser.len) 1 (fun c => c = c3)
      (fun c => macroCfg w M c rBuf rBits rX rOutL I.id bits) (fun _ _ => True) tMac :=
    det_macro I.id rBuf rBits rX rOutL hm4 tMac (by omega) (fun _ => bits)
      (fun _ hc => by subst hc; rw [r3Buf, hwf_nw]; exact fits_mono hfit0 (by omega))
      (fun _ hc => hc ▸ hmrun)
      (fun _ hc => by
        subst hc; exact ⟨fits_mono hWide (hbitsLe.trans (Nat.mul_le_mul_right w (by omega))),
          by rw [r3X']; exact hhpOut⟩)
      (fun _ hc => by subst hc; rw [hwf_nw])
  have r4OutL : c4.data.regs rOutL = bits.length := by simp [c4, macroCfg]
  have r4X : c4.data.regs rX = hp0 + stk + n := by simp [c4, macroCfg, r3X']
  have r4Fp : c4.data.regs regFp = fp0 := by
    simp [c4, macroCfg, Function.update_of_ne (by decide : regFp ≠ rOutL), r3Fp]
  have r4One : c4.data.regs rONE = 1 := by simp [c4, macroCfg, r3One]
  have r4Z : c4.data.regs rZ = 0 := by simp [c4, macroCfg, r3Z]
  have r4WR : c4.data.regs rWR = w := by simp [c4, macroCfg, r3WR]
  have m4 : c4.data.mem = writeWords c3.data.mem (hp0 + stk + n) wsOut := by simp [c4, macroCfg, r3X', wsOut]
  have hceil : (bits.length + (w - 1)) / w = outW := by rw [ceil_eq_wordsFor hw, ← packBits_length hw]
  let c5 := execs (opPost dst) c4
  have hsafe5 : SafeAll w (opPost dst) c4 :=
    opPost_safe hw r4WR r4One r4OutL
      (fits_mono hWide (calc bits.length + (w - 1) ≤ outW * w + w := by omega
        _ = (outW + 1) * w := by rw [Nat.succ_mul]
        _ ≤ (n + outW + 1) * w := Nat.mul_le_mul_right w (by omega)))
      (by rw [r4X, hceil]; exact fits_mono hfit0 (by omega))
      (fits_mono hfit0 (by omega)) (by rw [r4Fp]; exact fits_mono hfit0 (by omega))
  obtain ⟨m5, r5SB, r5Hp, r5R, r5Fp, r5One, r5Z, r5WR⟩ := opPost_facts (dst := dst) r4WR r4One r4OutL
  rw [hceil] at r5Hp
  have hpc5 : c5.pc = oF + 21 + I.ser.len := by
    have h4pc : c4.pc = c3.pc + 1 := rfl; have h5pc : c5.pc = c4.pc + 7 := execs_pc (opPost dst) c4; omega
  have d5 : DetB (spec := spec) w M p (oF + 14 + I.ser.len) 7 (fun c => c = c4)
      (execs (opPost dst)) (fun _ _ => True) 7 :=
    (det_straight (spec := spec) (w := w) (M := M) (p := p) (opPost dst) (oF + 14 + I.ser.len) hb5').mono'
      (fun _ h => h ▸ hsafe5) (fun _ _ _ _ => trivial) le_rfl
  have hDesPre : DesIPre w wsOut (I.des.alloc y) c5 :=
    ⟨r5One.trans r4One, r5Z.trans r4Z, r5WR.trans r4WR, by rw [r5R, r4Fp, r5Hp, r4X]; omega,
      by rw [r5SB, r4X, r5Hp]; omega, Or.inl (by rw [r5R, r4Fp, r5SB, r4X]; omega),
      fun i hi => by rw [m5, m4, r5SB, r4X]; exact writeWords_in c3.data.mem (hp0 + stk + n) wsOut i hi,
      by rw [r5Hp, r4X]; exact fits_mono hfit0 (by omega)⟩
  obtain ⟨gDes, hDes⟩ := I.des.ok (spec := spec) M p (oF + 21 + I.ser.len) y wsOut hyFits (I.img y hyFits) hb6'
  let c6 := gDes c5
  obtain ⟨-, ⟨r6Hp, -, -, hRepr6, m6, r6o⟩, -⟩ := hDes.facts hpc5 hDesPre
  have d6 : DetB (spec := spec) w M p (oF + 21 + I.ser.len) I.des.len (fun c => c = c5) gDes
      (fun _ _ => True) (I.des.time y) := hDes.mono' (fun _ h => h ▸ hDesPre) (fun _ _ _ _ => trivial) le_rfl
  have d16 := det_seq' (det_seq' (det_seq' (det_seq' (det_seq' d1 d2 rfl (fun _ hp _ => by rw [hp]))
    d3 (by omega) (fun _ hp _ => by rw [hp])) d4 (by omega) (fun _ hp _ => by rw [hp]))
    d5 (by omega) (fun _ hp _ => by rw [hp])) d6 (by omega) (fun _ hp _ => by rw [hp])
  have dAll : DetB (spec := spec) w M p oF (opFinLen I.ser I.des) (fun c => c = c0)
      (fun c => gDes (execs (opPost dst) (macroCfg w M (execs opMid (gSer (execs (opPre w stk dst) c)))
        rBuf rBits rX rOutL I.id bits))) (fun _ _ => True) tF :=
    DetB.len_eq (d16.mono' (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)) (by simp only [opFinLen]; omega)
  have hq6 : c6.queries = c0.queries := DetB.queries dAll hNQ hpc0 rfl
  have hFin : FinPost w enc (O.cod o) hb dst tF ((Expr.op o a).eval ρ) c0 c6 := by
    have r6Fp : c6.data.regs regFp = fp0 := (r6o regFp (by decide) (by decide)).trans (r5Fp.trans r4Fp)
    have hHp5 : c5.data.regs regHp = hp0 + stk + n + outW := by rw [r5Hp, r4X]
    have hR5 : c5.data.regs rR = fp0 + dst := by rw [r5R, r4Fp]
    refine ⟨r6Fp, by rw [r6Hp, hHp5]; omega, by rw [r6Hp, hHp5]; omega, fun addr hlt hne => ?_, ?_⟩
    · change addr < hp0 at hlt
      rw [m6 addr (by rw [hR5]; exact hne) (Or.inl (by rw [hHp5]; omega)), m5, m4,
        writeWords_out _ _ _ _ (Or.inl (by omega)), m3,
        m2 addr (by rw [show c1.data.regs rSB = hp0 from r1SB]; omega),
        show c1.data.regs rC = hp0 + stk from r1C, writeWords_out _ _ _ _ (Or.inl (by omega)), m1]
    · have hr := hRepr6 hb (by rw [hHp5]; omega); rwa [← r6Hp, hR5] at hr
  exact ⟨_, dAll.mono' (fun _ h => h) (fun _ _ _ _ e => by subst e; exact ⟨hq6, hFin⟩) le_rfl⟩

theorem gen_op {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {Γ : List (Ty S)} (o : O.Op) (I : MacroSpec w M enc o) (hB : 1 ≤ B) (a : Expr O Γ (O.dom o))
    (ga : Gen) (la ra : Nat) (Xa : Env Γ → Nat) (hA : GenOK w M enc B ga la ra Xa a) :
    GenOK w M enc B (I.gen ga la) (I.opLen la) (opReq ra)
      (fun ρ => Xa ρ + macroOpX I (a.eval ρ)) (Expr.op o a) := by
  obtain ⟨hlA, tA, hbA, okA⟩ := hA
  let tF : Env Γ → Nat := fun ρ => M.cost I.id + macroOpX I (a.eval ρ)
  refine ⟨fun offs dst oC => by simp only [MacroSpec.gen, codeUn, MacroSpec.opLen, List.length_append, hlA, opFin_length],
    fun ρ => tA ρ + tF ρ, fun ρ => by
      have := hbA ρ; have := I.cost_le; have := Nat.mul_le_mul_right (O.cost o) hB
      simp only [tF, Expr.cost, Nat.mul_add, Nat.one_mul] at this ⊢; omega, ?_⟩
  intro p offs dst room oC hr hblk; simp only [MacroSpec.gen, codeUn] at hblk
  have hroom2 : 2 ≤ room := by unfold opReq at hr; omega
  have hroomA : ra ≤ room - 1 := by unfold opReq at hr; omega
  exact ExprOK.unaryDet (Expr.op o a) a offs dst room oC la (opFinLen I.ser I.des) tA tF hroom2
    (okA p offs (dst + 1) (room - 1) oC hroomA hblk.left) (fun _ h => h.1)
    (fun ρ hb => opFin_det o I a offs dst room (oC + la) hroom2 (hlA offs (dst + 1) oC ▸ hblk.right) ρ hb)

end Computational.Proofs.WordRAM.Compile.MacroExt
