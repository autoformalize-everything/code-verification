/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import

/-! # `compileExpr` code size → `ramProgramBits` (untrusted) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSizeCompile

open _root_.MainSecurity (natFieldBits RAMInstr RAMCond RAMProgram ramInstrBits ramProgramBits)
open _root_.ReductionDsl (Sig Ty Var Ops Expr bits)
open Computational.Proofs.WordRAM.Compile.DescBits (InstrFieldsLe natFieldBits_le_bits bits_mono)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideSum wideSum_append
  wideSum_cons wideBits_eq_zero exprLitW exprNodes exprLitW_le exprNodes_le ramProgramBits_le_wide)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs Slots exprSize)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode compileExpr exprLen exprReq
  codeBin codeTern codeUn codeIte codeLet codeCaseOpt codeCaseSum)

/-! ## 1. Small non-register fields -/

@[expose] def SmallF (N : Nat) : RAMInstr numRegs → Prop
  | .const _ v => v ≤ N
  | .jump t | .branch _ t => t ≤ N
  | .macro m _ _ _ _ => m ≤ N
  | _ => True

@[expose] def SmallP (N : Nat) : List (RAMInstr numRegs) → Prop
  | [] => True
  | i :: p => SmallF N i ∧ SmallP N p

theorem smallP_append {N : Nat} {p q : List (RAMInstr numRegs)} :
    SmallP N (p ++ q) ↔ SmallP N p ∧ SmallP N q := by
  induction p with
  | nil => simp [SmallP]
  | cons _ _ ih => simp only [List.cons_append, SmallP, ih, and_assoc]

theorem fin_le {N : Nat} (hN : 15 ≤ N) (x : Fin numRegs) : x.val ≤ N := by
  have := x.isLt; simp only [numRegs] at this; omega

theorem instrFieldsLe_of_smallF {N : Nat} (hN : 15 ≤ N) {i : RAMInstr numRegs}
    (h : SmallF N i) : InstrFieldsLe N i := by
  rcases i with ⟨d, v⟩ | ⟨d, s⟩ | ⟨_, d, i, j⟩ | ⟨d, a⟩ | ⟨a, s⟩ | t | ⟨⟨i, j⟩ | ⟨i, j⟩, t⟩ |
      ⟨d, s⟩ | ⟨p, l, o, n⟩ | ⟨m, p, l, o, n⟩ | ⟨p, l⟩ <;>
    simp only [SmallF] at h <;> simp only [InstrFieldsLe, fin_le hN, and_true, h]

theorem wideSum_of_smallP {N : Nat} (hN : 15 ≤ N) {p : List (RAMInstr numRegs)}
    (h : SmallP N p) : wideSum N p = 0 := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    simp only [SmallP] at h
    rw [wideSum_cons, wideBits_eq_zero (instrFieldsLe_of_smallF hN h.1), ih h.2]

theorem wideBits_const {N : Nat} (hN : 15 ≤ N) (d : Fin numRegs) (v : Nat) :
    wideBits N (.const d v : RAMInstr numRegs) ≤ 2 * bits v + 2 := by
  have hd := fin_le hN d; unfold wideBits; split
  · omega
  · rename_i h; simp only [fmax] at h ⊢
    rw [show max d.val v = v by omega]; exact natFieldBits_le_bits v

theorem wideSum_lit {N : Nat} (hN : 15 ≤ N) {a b : List (RAMInstr numRegs)} {i : RAMInstr numRegs}
    (d : Fin numRegs) (v : Nat) (ha : SmallP N a) (hi : SmallF N i) (hb : SmallP N b) :
    wideSum N (a ++ [.const d v, i] ++ b) ≤ 2 * bits v + 2 := by
  rw [wideSum_append, wideSum_append, wideSum_of_smallP hN ha, wideSum_of_smallP hN hb,
    wideSum_cons, wideSum_cons, wideBits_eq_zero (instrFieldsLe_of_smallF hN hi)]
  have := wideBits_const hN d v; simp only [wideSum, List.map_nil, List.sum_nil]; omega

/-! ## 2. Template pieces are small -/

section Pieces

open Computational.Proofs.WordRAM.Compile.Templates.Scalar (binFin unFin constFin boxFin box2
  Src projFin copyFin addOp subOp ltOp eqOp notOp andOp mulKOp divKOp modKOp)
open Computational.Proofs.WordRAM.Compile.Templates.Lists (lenTail nilCode takeTail consTail)
open Computational.Proofs.WordRAM.Compile.Templates.Tables (tconstTail tgetTail tgetSetup
  tgetBody tgetFin tsetTail tsetSetup tsetBody tsetFin)
open Computational.Proofs.WordRAM.Compile.Templates.Loop (loopCode)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (iteHead sumHead payloadCopy)
open Computational.Proofs.WordRAM.Compile.Prims (loadSlot storeSlot loadOff storeOff alloc constR)

macro "sp_tac" : tactic =>
  `(tactic| (simp only [SmallP, SmallF, List.cons_append, List.nil_append, List.append_assoc,
      loadSlot, storeSlot, loadOff, storeOff, alloc, constR, true_and, and_true] <;> omega))

theorem sp_binAdd {w N dst : Nat} (h : dst + 2 ≤ N) : SmallP N (binFin (addOp w) dst) := by
  simp only [binFin, addOp]; sp_tac
theorem sp_binSub {w N dst : Nat} (h : dst + 2 ≤ N) : SmallP N (binFin (subOp w) dst) := by
  simp only [binFin, subOp]; sp_tac
theorem sp_constFin {N k dst : Nat} (h : dst ≤ N) (hk : k ≤ N) : SmallP N (constFin k dst) := by
  simp only [constFin]; sp_tac
theorem sp_copyFin {N k dst : Nat} (h : dst ≤ N) (hk : k ≤ N) : SmallP N (copyFin k dst) := by
  simp only [copyFin]; sp_tac
theorem sp_projFin {N i dst : Nat} (h : dst + 1 ≤ N) (hi : i ≤ 1) : SmallP N (projFin i dst) := by
  simp only [projFin]; sp_tac
theorem sp_boxSS {N dst : Nat} (h : dst + 2 ≤ N) :
    SmallP N (boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst) := by
  simp only [boxFin, box2, Src.code]; sp_tac
theorem sp_boxCS {N dst v : Nat} (h : dst + 2 ≤ N) (hv : v ≤ 1) :
    SmallP N (boxFin (.const v) (.slot (dst + 1)) dst) := by
  simp only [boxFin, box2, Src.code]; sp_tac
theorem sp_boxSC {N dst : Nat} (h : dst + 2 ≤ N) :
    SmallP N (boxFin (.slot (dst + 1)) (.const 0) dst) := by
  simp only [boxFin, box2, Src.code]; sp_tac

theorem wideSum_natLit {N n dst : Nat} (hN : 15 ≤ N) (h : dst ≤ N) :
    wideSum N (constFin n dst) ≤ 2 * bits n + 2 := by
  simp only [constFin, constR, storeSlot, List.cons_append, List.nil_append]; rw [wideSum_cons]
  have := wideBits_const hN Templates.Scalar.r2 n
  have := wideSum_of_smallP hN (p := [RAMInstr.const Templates.Scalar.r4 dst,
    .bin .add Templates.Scalar.r4 Interface.regFp Templates.Scalar.r4,
    .store Templates.Scalar.r4 Templates.Scalar.r2]) (by sp_tac)
  omega

theorem sp_lenTail {N dst : Nat} (h : dst ≤ N) : SmallP N (lenTail dst) := by
  simp only [lenTail]; sp_tac
theorem sp_nilCode {N dst : Nat} (h : dst ≤ N) (h2 : 2 ≤ N) : SmallP N (nilCode dst) := by
  simp only [nilCode]; sp_tac
theorem sp_takeTail {N dst : Nat} (h : dst ≤ N) (h2 : 2 ≤ N) : SmallP N (takeTail dst) := by
  simp only [takeTail]; sp_tac
theorem sp_tconstTail {N dst : Nat} (h : dst ≤ N) (h2 : 2 ≤ N) : SmallP N (tconstTail dst) := by
  simp only [tconstTail]; sp_tac
theorem sp_tsetTail {N w dst o : Nat} (h : dst ≤ N) (hw : w ≤ N) (h15 : 15 ≤ N)
    (ho : o + 52 ≤ N) : SmallP N (tsetTail w dst o) := by
  simp only [tsetTail, tsetSetup, loopCode, tsetBody, tsetFin, List.length_cons, List.length_nil]
  sp_tac
theorem sp_iteHead {N dst : Nat} (h : dst + 1 ≤ N) : SmallP N (iteHead dst) := by
  simp only [iteHead]; sp_tac
theorem sp_sumHead {N dst : Nat} (h : dst + 1 ≤ N) : SmallP N (sumHead dst) := by
  simp only [sumHead]; sp_tac
theorem sp_payloadCopy {N dst i k : Nat} (h : dst + 1 ≤ N) (hk : dst + k ≤ N) (hi : i ≤ N) :
    SmallP N (payloadCopy dst i k) := by
  simp only [payloadCopy]; sp_tac

end Pieces

theorem sp_branch {N t : Nat} (c : RAMCond numRegs) (h : t ≤ N) : SmallP N [.branch c t] := ⟨h, trivial⟩
theorem sp_jump {N t : Nat} (h : t ≤ N) : SmallP N [.jump t] := ⟨h, trivial⟩

theorem wideSum_branch {N t : Nat} (hN : 15 ≤ N) (c : RAMCond numRegs) (h : t ≤ N) :
    wideSum N [RAMInstr.branch c t] = 0 := wideSum_of_smallP hN (sp_branch c h)
theorem wideSum_jump {N t : Nat} (hN : 15 ≤ N) (h : t ≤ N) :
    wideSum N [(RAMInstr.jump t : RAMInstr numRegs)] = 0 := wideSum_of_smallP hN (sp_jump h)

/-! ## 3. Generators with bounded length and wide bits -/

section GenWSec

variable {S : Sig} {O : Ops S}

open Computational.Proofs.WordRAM.Compile.Templates.Scalar (binFin unFin constFin boxFin
  projFin copyFin varSlot addOp subOp ltOp eqOp notOp andOp mulKOp divKOp modKOp r2 r3
  copyFin_length)
open Computational.Proofs.WordRAM.Compile.Templates.Lists (lenTail nilCode takeTail consTail
  takeTail_length)
open Computational.Proofs.WordRAM.Compile.Templates.ListAppend (appendLTail appendLTail_length
  appSetup appBody appFin r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15)
open Computational.Proofs.WordRAM.Compile.Templates.Tables (tconstTail tgetTail tgetTail_length
  tgetSetup tgetBody tgetFin tsetTail tsetTail_length)
open Computational.Proofs.WordRAM.Compile.Templates.Loop (loopCode)
open Computational.Proofs.WordRAM.Compile.Templates.Branch (iteHead sumHead payloadCopy
  iteHead_length sumHead_length payloadCopy_length)
open Computational.Proofs.WordRAM.Compile.Prims (loadSlot storeSlot loadOff storeOff alloc constR)
open Computational.Proofs.WordRAM.Compile.Interface (regFp regHp)

@[expose] def GenW (N : Nat) (g : Gen) (len req L : Nat) : Prop :=
  ∀ (offs : Slots) (dst o : Nat), (∀ k ∈ offs, k ≤ N) → dst + req ≤ N → o + len ≤ N →
    (g offs dst o).length = len ∧ wideSum N (g offs dst o) ≤ L

@[expose] def FinW (N : Nat) (fin : Slots → Nat → Nat → List (RAMInstr numRegs)) (len req L : Nat) :
    Prop :=
  ∀ (offs : Slots) (dst o : Nat), dst + req ≤ N → o + len ≤ N →
    (fin offs dst o).length = len ∧ wideSum N (fin offs dst o) ≤ L

theorem offs_cons {N d : Nat} {offs : Slots} (hd : d ≤ N) (h : ∀ k ∈ offs, k ≤ N) :
    ∀ k ∈ d :: offs, k ≤ N := fun k hk =>
  (List.mem_cons.mp hk).elim (fun e => e ▸ hd) (h k)

theorem varSlot_le {N : Nat} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (offs : Slots) (v : Var Γ t), (∀ k ∈ offs, k ≤ N) →
      varSlot offs v ≤ N
  | _, _, [], v, _ => by cases v <;> simp only [varSlot] <;> omega
  | _, _, k :: _, .zero, h => h k (by simp)
  | _, _, _ :: offs, .succ v, h => varSlot_le offs v (fun k hk => h k (by simp [hk]))

theorem genW_leaf {N len : Nat} (fin : Slots → Nat → List (RAMInstr numRegs)) (Lf : Nat)
    (hF : ∀ (offs : Slots) dst, (∀ k ∈ offs, k ≤ N) → dst + 1 ≤ N →
      (fin offs dst).length = len ∧ wideSum N (fin offs dst) ≤ Lf) :
    GenW N (fun offs dst _ => fin offs dst) len 1 Lf := fun offs dst _ ho hd _ => hF offs dst ho hd

theorem genW_bin {N : Nat} {ga gb : Gen} {la lb ra rb La Lb : Nat}
    {fin : Slots → Nat → Nat → List (RAMInstr numRegs)} {lf rf Lf L : Nat}
    (hA : GenW N ga la ra La) (hB : GenW N gb lb rb Lb) (hF : FinW N fin lf rf Lf)
    (hL : La + Lb + Lf ≤ L) :
    GenW N (codeBin ga gb la lb fin) (la + lb + lf) (max rf (max (ra + 1) (rb + 2))) L := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hA offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hB offs (dst + 2) (o + la) ho (by omega) (by omega)
  obtain ⟨h5, h6⟩ := hF offs dst (o + la + lb) (by omega) (by omega)
  simp only [codeBin, List.length_append, wideSum_append]; exact ⟨by omega, by omega⟩

theorem genW_tern {N : Nat} {ga gb gc : Gen} {la lb lc ra rb rc La Lb Lc : Nat}
    {fin : Slots → Nat → Nat → List (RAMInstr numRegs)} {lf rf Lf L : Nat}
    (hA : GenW N ga la ra La) (hB : GenW N gb lb rb Lb) (hC : GenW N gc lc rc Lc)
    (hF : FinW N fin lf rf Lf) (hL : La + Lb + Lc + Lf ≤ L) :
    GenW N (codeTern ga gb gc la lb lc fin) (la + lb + lc + lf)
      (max rf (max (ra + 1) (max (rb + 2) (rc + 3)))) L := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hA offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hB offs (dst + 2) (o + la) ho (by omega) (by omega)
  obtain ⟨h7, h8⟩ := hC offs (dst + 3) (o + la + lb) ho (by omega) (by omega)
  obtain ⟨h5, h6⟩ := hF offs dst (o + la + lb + lc) (by omega) (by omega)
  simp only [codeTern, List.length_append, wideSum_append]; exact ⟨by omega, by omega⟩

theorem genW_un {N : Nat} {ga : Gen} {la ra La : Nat}
    {fin : Slots → Nat → Nat → List (RAMInstr numRegs)} {lf rf Lf L : Nat}
    (hA : GenW N ga la ra La) (hF : FinW N fin lf rf Lf) (hL : La + Lf ≤ L) :
    GenW N (codeUn ga la fin) (la + lf) (max rf (ra + 1)) L := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hA offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨h5, h6⟩ := hF offs dst (o + la) (by omega) (by omega)
  simp only [codeUn, List.length_append, wideSum_append]; exact ⟨by omega, by omega⟩

theorem genW_ite {N : Nat} (hN : 15 ≤ N) {gc ga gb : Gen} {lc la lb rc ra rb Lc La Lb : Nat}
    (hC : GenW N gc lc rc Lc) (hA : GenW N ga la ra La) (hB : GenW N gb lb rb Lb) :
    GenW N (codeIte gc ga gb lc la lb) (lc + 4 + (lb + 2 + la))
      (max 2 (max (rc + 1) (max ra rb))) (Lc + La + Lb) := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hC offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hB offs dst (o + (lc + 4) + 1) ho (by omega) (by omega)
  obtain ⟨h5, h6⟩ := hA offs dst (o + (lc + 4) + lb + 2) ho (by omega) (by omega)
  have e1 := wideSum_of_smallP hN (sp_iteHead (N := N) (dst := dst) (by omega))
  have e2 := wideSum_branch hN (.lt r3 r2) (t := o + (lc + 4) + lb + 2) (by omega)
  have e3 := wideSum_jump hN (t := o + (lc + 4) + (lb + 2 + la)) (by omega)
  simp only [codeIte, List.length_append, wideSum_append, e1, e2, e3, iteHead_length,
    List.length_cons, List.length_nil]
  exact ⟨by omega, by omega⟩

theorem genW_let {N : Nat} (hN : 15 ≤ N) {gx gb : Gen} {lx lb rx rb Lx Lb : Nat}
    (hX : GenW N gx lx rx Lx) (hB : GenW N gb lb rb Lb) :
    GenW N (codeLet gx gb lx lb) (lx + lb + 6) (max 3 (max (rx + 1) (rb + 2))) (Lx + Lb) := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hX offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hB ((dst + 1) :: offs) (dst + 2) (o + lx) (offs_cons (by omega) ho) (by omega) (by omega)
  have e1 := wideSum_of_smallP hN (sp_copyFin (N := N) (k := dst + 2) (dst := dst) (by omega) (by omega))
  simp only [codeLet, List.length_append, wideSum_append, e1, copyFin_length]
  exact ⟨by omega, by omega⟩

theorem genW_caseOpt {N : Nat} (hN : 15 ≤ N) {ge gn gs : Gen}
    {le ln ls re rn rs Le Ln Ls : Nat}
    (hE : GenW N ge le re Le) (hNn : GenW N gn ln rn Ln) (hS : GenW N gs ls rs Ls) :
    GenW N (codeCaseOpt ge gn gs le ln ls) (le + 4 + (ln + 2 + (9 + ls + 6)))
      (max 4 (max (re + 1) (max rn (rs + 3)))) (Le + Ln + Ls) := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hE offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hNn offs dst (o + (le + 4) + 1) ho (by omega) (by omega)
  obtain ⟨h5, h6⟩ := hS ((dst + 2) :: offs) (dst + 3) (o + (le + 4) + ln + 2 + 9)
    (offs_cons (by omega) ho) (by omega) (by omega)
  have e1 := wideSum_of_smallP hN (sp_iteHead (N := N) (dst := dst) (by omega))
  have e2 := wideSum_branch hN (.lt r3 r2) (t := o + (le + 4) + ln + 2) (by omega)
  have e3 := wideSum_jump hN (t := o + (le + 4) + (ln + 2 + (9 + ls + 6))) (by omega)
  have e4 := wideSum_of_smallP hN (sp_payloadCopy (N := N) (dst := dst) (i := 0) (k := 2) (by omega) (by omega) (by omega))
  have e5 := wideSum_of_smallP hN (sp_copyFin (N := N) (k := dst + 3) (dst := dst) (by omega) (by omega))
  simp only [codeCaseOpt, List.length_append, wideSum_append, e1, e2, e3, e4, e5,
    iteHead_length, payloadCopy_length, copyFin_length, List.length_cons, List.length_nil]
  exact ⟨by omega, by omega⟩

theorem genW_caseSum {N : Nat} (hN : 15 ≤ N) {ge gl gr : Gen}
    {le ll lr re rl rr Le Ll Lr : Nat}
    (hE : GenW N ge le re Le) (hL : GenW N gl ll rl Ll) (hR : GenW N gr lr rr Lr) :
    GenW N (codeCaseSum ge gl gr le ll lr) (le + 7 + ((9 + ll + 6) + 2 + (9 + lr + 6)))
      (max 4 (max (re + 1) (max (rl + 3) (rr + 3)))) (Le + Ll + Lr) := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hE offs (dst + 1) o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hL ((dst + 2) :: offs) (dst + 3) (o + (le + 7) + 1 + 9)
    (offs_cons (by omega) ho) (by omega) (by omega)
  obtain ⟨h5, h6⟩ := hR ((dst + 2) :: offs) (dst + 3) (o + (le + 7) + (9 + ll + 6) + 2 + 9)
    (offs_cons (by omega) ho) (by omega) (by omega)
  have e1 := wideSum_of_smallP hN (sp_sumHead (N := N) (dst := dst) (by omega))
  have e2 := wideSum_branch hN (.lt r3 r2) (t := o + (le + 7) + (9 + ll + 6) + 2) (by omega)
  have e3 := wideSum_jump hN (t := o + (le + 7) + ((9 + ll + 6) + 2 + (9 + lr + 6))) (by omega)
  have e4 := wideSum_of_smallP hN (sp_payloadCopy (N := N) (dst := dst) (i := 1) (k := 2) (by omega) (by omega) (by omega))
  have e5 := wideSum_of_smallP hN (sp_copyFin (N := N) (k := dst + 3) (dst := dst) (by omega) (by omega))
  simp only [codeCaseSum, List.length_append, wideSum_append, e1, e2, e3, e4, e5,
    sumHead_length, payloadCopy_length, copyFin_length, List.length_cons, List.length_nil]
  exact ⟨by omega, by omega⟩

theorem genW_len {N : Nat} (hN : 15 ≤ N) {gl : Gen} {ll rl Ll : Nat} (hL : GenW N gl ll rl Ll) :
    GenW N (fun offs dst o => gl offs dst o ++ lenTail dst) (ll + 5) (max 1 rl) Ll := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hL offs dst o ho (by omega) (by omega)
  have e1 := wideSum_of_smallP hN (sp_lenTail (N := N) (dst := dst) (by omega))
  simp only [List.length_append, wideSum_append, e1]
  exact ⟨by simp only [h1, lenTail, List.length_cons, List.length_nil], by omega⟩

theorem genW_take {N : Nat} (hN : 15 ≤ N) {gn gl : Gen} {ln ll rn rl Ln Ll : Nat}
    (hNn : GenW N gn ln rn Ln) (hL : GenW N gl ll rl Ll) :
    GenW N (fun offs dst o => gn offs dst o ++ gl offs (dst + 1) (o + ln) ++ takeTail dst)
      (ln + ll + 19) (max 2 (max rn (rl + 1))) (Ln + Ll) := by
  intro offs dst o ho hd hl
  obtain ⟨h1, h2⟩ := hNn offs dst o ho (by omega) (by omega)
  obtain ⟨h3, h4⟩ := hL offs (dst + 1) (o + ln) ho (by omega) (by omega)
  have e1 := wideSum_of_smallP hN (sp_takeTail (N := N) (dst := dst) (by omega) (by omega))
  simp only [List.length_append, wideSum_append, e1, takeTail_length]
  exact ⟨by omega, by omega⟩

section Fin
variable {N w : Nat} (hN : 15 ≤ N)
include hN

theorem finW_add : FinW N (fun _ dst _ => binFin (addOp w) dst) 10 3 0 := fun _ _ _ hd _ =>
  ⟨rfl, (wideSum_of_smallP hN (sp_binAdd (by omega))).le⟩
theorem finW_sub : FinW N (fun _ dst _ => binFin (subOp w) dst) 10 3 0 := fun _ _ _ hd _ =>
  ⟨rfl, (wideSum_of_smallP hN (sp_binSub (by omega))).le⟩
theorem finW_and : FinW N (fun _ dst _ => binFin (andOp w) dst) 10 3 0 := fun _ _ _ hd _ =>
  ⟨rfl, (wideSum_of_smallP hN (by simp only [binFin, andOp]; sp_tac)).le⟩
theorem finW_lt : FinW N (fun _ dst _ => binFin (ltOp w) dst) 11 3 0 := fun _ _ _ hd _ =>
  ⟨rfl, (wideSum_of_smallP hN (by simp only [binFin, ltOp]; sp_tac)).le⟩
theorem finW_eq : FinW N (fun _ dst _ => binFin (eqOp w) dst) 15 3 0 := fun _ _ _ hd _ =>
  ⟨rfl, (wideSum_of_smallP hN (by simp only [binFin, eqOp]; sp_tac)).le⟩
theorem finW_not : FinW N (fun _ dst _ => unFin (notOp w) dst) 8 2 0 := fun _ _ _ hd _ =>
  ⟨rfl, (wideSum_of_smallP hN (by simp only [unFin, notOp]; sp_tac)).le⟩
theorem finW_mulK (k : Nat) :
    FinW N (fun _ dst _ => unFin (mulKOp w k) dst) 8 2 (2 * bits k + 2) := fun _ _ _ hd _ =>
  ⟨rfl, by simp only [unFin, mulKOp]; exact wideSum_lit hN _ k (by sp_tac) trivial (by sp_tac)⟩
theorem finW_divK (k : Nat) :
    FinW N (fun _ dst _ => unFin (divKOp w k) dst) 8 2 (2 * bits k + 2) := fun _ _ _ hd _ =>
  ⟨rfl, by simp only [unFin, divKOp]; exact wideSum_lit hN _ k (by sp_tac) trivial (by sp_tac)⟩
theorem finW_modK (k : Nat) :
    FinW N (fun _ dst _ => unFin (modKOp w k) dst) 8 2 (2 * bits k + 2) := fun _ _ _ hd _ =>
  ⟨rfl, by simp only [unFin, modKOp]; exact wideSum_lit hN _ k (by sp_tac) trivial (by sp_tac)⟩
theorem finW_pair :
    FinW N (fun _ dst _ => boxFin (.slot (dst + 1)) (.slot (dst + 2)) dst) 18 3 0 :=
  fun _ _ _ hd _ => ⟨rfl, (wideSum_of_smallP hN (sp_boxSS (by omega))).le⟩
theorem finW_proj {i : Nat} (hi : i ≤ 1) : FinW N (fun _ dst _ => projFin i dst) 9 2 0 :=
  fun _ _ _ hd _ => ⟨rfl, (wideSum_of_smallP hN (sp_projFin (by omega) hi)).le⟩
theorem finW_boxCS {v : Nat} (hv : v ≤ 1) :
    FinW N (fun _ dst _ => boxFin (.const v) (.slot (dst + 1)) dst) 16 2 0 :=
  fun _ _ _ hd _ => ⟨rfl, (wideSum_of_smallP hN (sp_boxCS (by omega) hv)).le⟩
theorem finW_some : FinW N (fun _ dst _ => boxFin (.slot (dst + 1)) (.const 0) dst) 16 2 0 :=
  fun _ _ _ hd _ => ⟨rfl, (wideSum_of_smallP hN (sp_boxSC (by omega))).le⟩
theorem finW_cons : FinW N (fun _ dst _ => consTail dst) 28 3 0 := fun _ _ _ hd _ =>
  ⟨rfl, (wideSum_of_smallP hN (by simp only [consTail]; sp_tac)).le⟩
theorem finW_tconst : FinW N (fun _ dst _ => tconstTail dst) 13 2 0 := fun _ _ _ hd _ =>
  ⟨rfl, (wideSum_of_smallP hN (sp_tconstTail (by omega) (by omega))).le⟩
theorem finW_tget (hw : w ≤ N) : FinW N (fun _ dst o => tgetTail w dst o) 26 3 0 :=
  fun _ _ _ hd ho => ⟨tgetTail_length _ _ _,
    (wideSum_of_smallP hN (by
      simp only [tgetTail, tgetSetup, loopCode, tgetBody, tgetFin, List.length_cons, List.length_nil]
      sp_tac)).le⟩
theorem finW_appendL (K : Nat) :
    FinW N (fun _ dst o => appendLTail K dst o) 37 3 (2 * bits K + 2) := fun _ dst o hd ho =>
  ⟨appendLTail_length _ _ _, by
    have e : appendLTail K dst o =
        [.const r2 dst, .bin .add r2 regFp r2, .const r6 1, .const r11 2,
          .bin .add r3 r2 r6, .load r3 r3, .bin .add r4 r2 r11, .load r4 r4,
          .load r5 r3, .load r7 r4, .bin .add r15 r3 r6, .load r15 r15] ++
        [RAMInstr.const r8 K, .bin .sub r9 r8 r5] ++
        ([.bin .sub r9 r8 r9, .bin .sub r13 r8 r9, .bin .sub r13 r13 r7, .bin .sub r13 r8 r13,
          .copy r12 regHp, .store r12 r13, .bin .add r14 r12 r6, .bin .add regHp regHp r11,
          .const r10 0] ++ loopCode r9 r10 (o + 23) appBody ++ appFin) := by
      simp [appendLTail, appSetup, r2, r3, Templates.ListAppend.r2, Templates.ListAppend.r3]
    dsimp only; rw [e]; refine wideSum_lit hN _ K (by sp_tac) trivial ?_
    simp only [loopCode, appBody, appFin, List.length_cons, List.length_nil]; sp_tac⟩
theorem finW_tset (hw : w ≤ N) : FinW N (fun _ dst o => tsetTail w dst o) 52 4 0 :=
  fun _ _ _ hd ho => ⟨tsetTail_length _ _ _,
    (wideSum_of_smallP hN (sp_tsetTail (by omega) hw hN (by omega))).le⟩

end Fin

structure ExtW (N : Nat) (E : ExtCode O) : Prop where
  findB : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (E.findB K ga la gb lb) (E.findBLen K la lb) (E.findBReq K ra rb)
      (2 * bits K + 2 + La + Lb)
  anyB : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (E.anyB K ga la gb lb) (E.anyBLen K la lb) (E.anyBReq K ra rb)
      (2 * bits K + 2 + La + Lb)
  mapB : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (E.mapB K ga la gb lb) (E.mapBLen K la lb) (E.mapBReq K ra rb)
      (2 * bits K + 2 + La + Lb)
  foldrB : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat) (gc : Gen)
    (lc rc Lc : Nat), GenW N ga la ra La → GenW N gb lb rb Lb → GenW N gc lc rc Lc →
    GenW N (E.foldrB K ga la gb lb gc lc) (E.foldrBLen K la lb lc) (E.foldrBReq K ra rb rc)
      (2 * bits K + 2 + La + Lb + Lc)
  op : ∀ (o : O.Op) (ga : Gen) (la ra La : Nat), GenW N ga la ra La →
    GenW N (E.op o ga la) (E.opLen o la) (E.opReq o ra) La

theorem compileExpr_genW {N w : Nat} (E : ExtCode O) (hN : 15 ≤ N) (hw : w ≤ N)
    (hE : ExtW N E) : ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      GenW N (compileExpr w E e) (exprLen E e) (exprReq E e) (exprLitW e) := by
  intro Γ t e; induction e with
  | var v =>
    exact genW_leaf (fun offs dst => copyFin (varSlot offs v) dst) 0
      (fun offs _ ho hd => ⟨rfl, (wideSum_of_smallP hN (sp_copyFin (by omega) (varSlot_le offs v ho))).le⟩)
  | unit | none =>
    exact genW_leaf (fun _ dst => constFin 0 dst) 0
      (fun _ _ _ hd => ⟨rfl, (wideSum_of_smallP hN (sp_constFin (by omega) (by omega))).le⟩)
  | bool b =>
    exact genW_leaf (fun _ dst => constFin (if b then 1 else 0) dst) 0
      (fun _ _ _ hd => ⟨rfl, (wideSum_of_smallP hN (sp_constFin (by omega) (by split <;> omega))).le⟩)
  | nat n =>
    exact genW_leaf (fun _ dst => constFin n dst) (2 * bits n + 2)
      (fun _ _ _ hd => ⟨rfl, wideSum_natLit hN (by omega)⟩)
  | nil =>
    exact genW_leaf (fun _ dst => nilCode dst) 0
      (fun _ _ _ hd => ⟨rfl, (wideSum_of_smallP hN (sp_nilCode (by omega) (by omega))).le⟩)
  | add _ _ ha hb => exact genW_bin ha hb (finW_add hN) (by simp only [exprLitW]; omega)
  | sub _ _ ha hb => exact genW_bin ha hb (finW_sub hN) (by simp only [exprLitW]; omega)
  | and _ _ ha hb => exact genW_bin ha hb (finW_and hN) (by simp only [exprLitW]; omega)
  | lt _ _ ha hb => exact genW_bin ha hb (finW_lt hN) (by simp only [exprLitW]; omega)
  | eqN _ _ ha hb => exact genW_bin ha hb (finW_eq hN) (by simp only [exprLitW]; omega)
  | pair _ _ ha hb => exact genW_bin ha hb (finW_pair hN) (by simp only [exprLitW]; omega)
  | cons _ _ ha hb => exact genW_bin ha hb (finW_cons hN) (by simp only [exprLitW]; omega)
  | tget _ _ ha hb => exact genW_bin ha hb (finW_tget hN hw) (by simp only [exprLitW]; omega)
  | appendL K _ _ ha hb => exact genW_bin ha hb (finW_appendL hN K) (by simp only [exprLitW]; omega)
  | not _ ha => exact genW_un ha (finW_not hN) (by simp only [exprLitW]; omega)
  | mulK k _ ha => exact genW_un ha (finW_mulK hN k) (by simp only [exprLitW]; omega)
  | divK k _ ha => exact genW_un ha (finW_divK hN k) (by simp only [exprLitW]; omega)
  | modK k _ ha => exact genW_un ha (finW_modK hN k) (by simp only [exprLitW]; omega)
  | fst _ ha | snd _ ha => exact genW_un ha (finW_proj hN (by omega)) (by simp only [exprLitW]; omega)
  | inl _ ha | inr _ ha => exact genW_un ha (finW_boxCS hN (by omega)) (by simp only [exprLitW]; omega)
  | some _ ha => exact genW_un ha (finW_some hN) (by simp only [exprLitW]; omega)
  | tconst _ ha => exact genW_un ha (finW_tconst hN) (by simp only [exprLitW]; omega)
  | ite _ _ _ hc ha hb => exact genW_ite hN hc ha hb
  | letE _ _ hx hb => exact genW_let hN hx hb
  | caseOpt _ _ _ he hn hs => exact genW_caseOpt hN he hn hs
  | caseSum _ _ _ he hl hr => exact genW_caseSum hN he hl hr
  | len _ hl => exact genW_len hN hl
  | take _ _ hn hl => exact genW_take hN hn hl
  | op o _ ha => exact hE.op o _ _ _ _ ha
  | findB K _ _ hl hq => exact hE.findB K _ _ _ _ _ _ _ _ hl hq
  | anyB K _ _ hl hq => exact hE.anyB K _ _ _ _ _ _ _ _ hl hq
  | mapB K _ _ hl hf => exact hE.mapB K _ _ _ _ _ _ _ _ hl hf
  | foldrB K _ _ _ hl hz hf => exact hE.foldrB K _ _ _ _ _ _ _ _ _ _ _ _ hl hz hf
  | tset _ _ _ hm hi ha => exact genW_tern hm hi ha (finW_tset hN hw) (by simp only [exprLitW]; omega)

structure ExtL (C : Nat) (E : ExtCode O) : Prop where
  findB : ∀ K la lb, E.findBLen K la lb ≤ la + lb + C
  anyB : ∀ K la lb, E.anyBLen K la lb ≤ la + lb + C
  mapB : ∀ K la lb, E.mapBLen K la lb ≤ la + lb + C
  foldrB : ∀ K la lb lc, E.foldrBLen K la lb lc ≤ la + lb + lc + C
  op : ∀ o la, E.opLen o la ≤ la + C

theorem exprLen_le_nodes {C : Nat} (E : ExtCode O) (hC : 52 ≤ C) (hL : ExtL C E) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), exprLen E e ≤ C * exprNodes e := by
  intro Γ t e; induction e with
  | findB K a b _ _ => have := hL.findB K (exprLen E a) (exprLen E b); simp only [exprLen, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | anyB K a b _ _ => have := hL.anyB K (exprLen E a) (exprLen E b); simp only [exprLen, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | mapB K a b _ _ => have := hL.mapB K (exprLen E a) (exprLen E b); simp only [exprLen, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | foldrB K a b c _ _ _ => have := hL.foldrB K (exprLen E a) (exprLen E b) (exprLen E c); simp only [exprLen, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | op o a _ => have := hL.op o (exprLen E a); simp only [exprLen, exprNodes, Nat.mul_add, Nat.mul_one]; omega
  | _ => simp only [exprLen, exprNodes, Nat.mul_add, Nat.mul_one]; omega

end GenWSec

end Computational.Proofs.WordRAM.Compile.CodeSizeCompile
