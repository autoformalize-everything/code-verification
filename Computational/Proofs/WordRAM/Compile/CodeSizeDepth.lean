/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSizeReq  -- proof-setup: allow-public-import
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # `compSize` vs `R.size`, `.op` literal charges, and `< 2 ^ 63` advice closure (untrusted) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CodeSizeDepth

open _root_.MainSecurity (RAMInstr RAMProgram OracleRAMTransducer ramProgramBits)
open _root_.ReductionDsl (Sig Ty Var Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction bits)
open Computational.Proofs.WordRAM.Compile.DescBits (one_le_bits bits_mono)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs varIdx exprSize compSize)
open Computational.Proofs.WordRAM.Compile.CodeSize (fmax wideBits wideSum wideSum_append
  wideSum_cons exprLitW compLitW compNodes exprLitW_le compLitW_le compNodes_le)
open Computational.Proofs.WordRAM.Compile.Templates.Scalar (copyFin constFin varSlot)
open Computational.Proofs.WordRAM.Compile.Templates.Lists (nilCode)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen ExtCode compileExpr exprLen exprReq)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compileComp compLen compReq)
open Computational.Proofs.WordRAM.Compile.CodeSizeCompile (GenW ExtL wideSum_of_smallP
  varSlot_le genW_leaf genW_bin genW_tern genW_un genW_ite genW_let genW_caseOpt genW_caseSum
  genW_len genW_take sp_copyFin sp_constFin sp_nilCode wideSum_natLit finW_add finW_sub
  finW_and finW_lt finW_eq finW_not finW_mulK finW_divK finW_modK finW_pair finW_proj finW_boxCS
  finW_some finW_cons finW_tconst finW_tget finW_appendL finW_tset)
open Computational.Proofs.WordRAM.Compile.CodeSizeComp (ExtWC ExtLC compLen_le_nodes)
open Computational.Proofs.WordRAM.Compile.CompileRed (PhaseCode RedCode compileRed compilePhase
  compilePhase_length phaseProg ramProgramBits_le_caps)
open Computational.Proofs.WordRAM.Compile.Transducer (mkTransducer)
open Computational.Proofs.WordRAM.Compile.CompileCodec (CodecCode codecRC compileCodec initPC
  handlePC finishPC)
open Computational.Proofs.WordRAM.Compile.CodeSizeAssemble (CodecSmall CodecLayoutOK initPC_caps
  handlePC_caps finishPC_caps)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow lt_two_pow_bits'
  bits_mul_le ramDescH)
open OracleSpec

/-! ## 1. Trusted `Expr.size` / `Comp.size` mirror and `compSize ≤ 2 · size` -/

section DslSize

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def dslExprSize : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Nat
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => 1
  | _, _, .nat n => bits n
  | _, _, .mulK k a | _, _, .divK k a | _, _, .modK k a => dslExprSize a + bits k
  | _, _, .not a | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .op _ a | _, _, .len a | _, _, .tconst a => dslExprSize a + 1
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b
  | _, _, .tget a b => dslExprSize a + dslExprSize b + 1
  | _, _, .appendL K a b | _, _, .findB K a b | _, _, .anyB K a b
  | _, _, .mapB K a b => dslExprSize a + dslExprSize b + bits K + 1
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c
  | _, _, .tset a b c => dslExprSize a + dslExprSize b + dslExprSize c + 1
  | _, _, .foldrB K a b c => dslExprSize a + dslExprSize b + dslExprSize c + bits K + 1

@[expose] def dslCompSize : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => dslExprSize e + 1
  | _, _, .bind c k => dslCompSize c + dslCompSize k + 1
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      dslExprSize b + dslCompSize c + dslCompSize d + 1
  | _, _, .iter n e b | _, _, .findM n e b | _, _, .anyM n e b | _, _, .mapM n e b =>
      dslExprSize e + dslCompSize b + bits n + 1
  | _, _, .consumeFirstM K l p mk => dslExprSize l + dslCompSize p + dslExprSize mk + bits K + 1
  | _, _, .foldM K l z f => dslExprSize l + dslExprSize z + dslCompSize f + bits K + 1

@[expose] def dslRedSize {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : CostedReduction O I G Cd rIn aIn aOut out) : Nat :=
  dslCompSize R.init + dslCompSize R.handle + dslCompSize R.finish

@[expose] def dslRed2Size {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) : Nat :=
  dslCompSize R.init + dslCompSize R.handlePre + dslCompSize R.chDone + dslCompSize R.resume +
    dslCompSize R.handlePost + dslCompSize R.finish

theorem dslExprSize_pos {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) : 1 ≤ dslExprSize e := by
  induction e with
  | nat n => simpa only [dslExprSize] using one_le_bits n
  | _ => simp only [dslExprSize]; omega

theorem dslCompSize_pos {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) : 1 ≤ dslCompSize cm := by
  cases cm <;> simp only [dslCompSize] <;> omega

private theorem dslExprSize_bounds {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    dslExprSize e ≤ exprSize e ∧ exprSize e ≤ 2 * dslExprSize e := by
  induction e with
  | nat n => have := one_le_bits n; simp only [dslExprSize, exprSize]; omega
  | mulK k _ _ | divK k _ _ | modK k _ _ =>
      have := one_le_bits k; simp only [dslExprSize, exprSize]; omega
  | _ => simp only [dslExprSize, exprSize]; omega

private theorem dslCompSize_bounds {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    dslCompSize cm ≤ compSize cm ∧ compSize cm ≤ 2 * dslCompSize cm := by
  induction cm with
  | bind _ _ _ _ => simp only [dslCompSize, compSize]; omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
      have := dslExprSize_bounds l; have := dslExprSize_bounds mk
      simp only [dslCompSize, compSize]; omega
  | ret e | sample _ e | query _ e | ite e _ _ _ _ | caseOpt e _ _ _ _ | caseSum e _ _ _ _
  | iter _ e _ _ | findM _ e _ _ | anyM _ e _ _ | mapM _ e _ _ =>
      have := dslExprSize_bounds e; simp only [dslCompSize, compSize]; omega

theorem dslCompSize_le_compSize {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    dslCompSize cm ≤ compSize cm := (dslCompSize_bounds cm).1

theorem compSize_le_two_dslCompSize {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    compSize cm ≤ 2 * dslCompSize cm := (dslCompSize_bounds cm).2

end DslSize

/-! ## 2. Tag-carried `.op` literal charges (`ExtWOp`, `exprOpW`, `compOpW`, `redOpW`) -/

section OpLit

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def exprOpW (opW : O.Op → Nat) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Nat
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .op o a => opW o + exprOpW opW a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprOpW opW a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprOpW opW a + exprOpW opW b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => exprOpW opW a + exprOpW opW b + exprOpW opW c

@[expose] def compOpW (opW : O.Op → Nat) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Nat
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprOpW opW e
  | _, _, .bind c k => compOpW opW c + compOpW opW k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprOpW opW b + compOpW opW c + compOpW opW d
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      exprOpW opW e + compOpW opW body
  | _, _, .consumeFirstM _ l p mk => exprOpW opW l + compOpW opW p + exprOpW opW mk
  | _, _, .foldM _ l z f => exprOpW opW l + exprOpW opW z + compOpW opW f

@[expose] def redOpW {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (opW : O.Op → Nat) (R : CostedReduction O I G Cd rIn aIn aOut out) : Nat :=
  compOpW opW R.init + compOpW opW R.handle + compOpW opW R.finish

@[expose] def ExprOps (P : O.Op → Prop) : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => True
  | _, _, .op o a => P o ∧ ExprOps P a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => ExprOps P a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => ExprOps P a ∧ ExprOps P b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => ExprOps P a ∧ ExprOps P b ∧ ExprOps P c

@[expose] def CompOps (P : O.Op → Prop) : {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Prop
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => ExprOps P e
  | _, _, .bind c k => CompOps P c ∧ CompOps P k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      ExprOps P b ∧ CompOps P c ∧ CompOps P d
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
      ExprOps P e ∧ CompOps P body
  | _, _, .consumeFirstM _ l p mk => ExprOps P l ∧ CompOps P p ∧ ExprOps P mk
  | _, _, .foldM _ l z f => ExprOps P l ∧ ExprOps P z ∧ CompOps P f

@[expose] def RedOps {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (P : O.Op → Prop) (R : CostedReduction O I G Cd rIn aIn aOut out) : Prop :=
  CompOps P R.init ∧ CompOps P R.handle ∧ CompOps P R.finish

theorem genW_mono_L {N : Nat} {g : Gen} {len req L L' : Nat}
    (h : GenW N g len req L) (hL : L ≤ L') : GenW N g len req L' :=
  fun offs dst o ho hd hl => let ⟨h1, h2⟩ := h offs dst o ho hd hl; ⟨h1, h2.trans hL⟩

structure ExtWOp (N : Nat) (opW : O.Op → Nat) (E : ExtCode O) : Prop where
  findB : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (E.findB K ga la gb lb) (E.findBLen K la lb) (E.findBReq K ra rb) (2 * bits K + 2 + La + Lb)
  anyB : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (E.anyB K ga la gb lb) (E.anyBLen K la lb) (E.anyBReq K ra rb) (2 * bits K + 2 + La + Lb)
  mapB : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat),
    GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (E.mapB K ga la gb lb) (E.mapBLen K la lb) (E.mapBReq K ra rb) (2 * bits K + 2 + La + Lb)
  foldrB : ∀ (K : Nat) (ga : Gen) (la ra La : Nat) (gb : Gen) (lb rb Lb : Nat) (gc : Gen)
    (lc rc Lc : Nat), GenW N ga la ra La → GenW N gb lb rb Lb → GenW N gc lc rc Lc →
    GenW N (E.foldrB K ga la gb lb gc lc) (E.foldrBLen K la lb lc) (E.foldrBReq K ra rb rc)
      (2 * bits K + 2 + La + Lb + Lc)
  op : ∀ (o : O.Op) (ga : Gen) (la ra La : Nat), GenW N ga la ra La →
    GenW N (E.op o ga la) (E.opLen o la) (E.opReq o ra) (opW o + La)

local macro "lit_w" : tactic => `(tactic| (simp only [exprLitW, exprOpW, compLitW, compOpW]; omega))

theorem compileExpr_genW_op {N w : Nat} {opW : O.Op → Nat} (E : ExtCode O) (hN : 15 ≤ N)
    (hw : w ≤ N) (hE : ExtWOp N opW E) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      GenW N (compileExpr w E e) (exprLen E e) (exprReq E e) (exprLitW e + exprOpW opW e) := by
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
      exact genW_leaf (fun _ dst => constFin n dst) (2 * bits n + 2 + 0)
        (fun _ _ _ hd => ⟨rfl, wideSum_natLit hN (by omega)⟩)
  | nil =>
      exact genW_leaf (fun _ dst => nilCode dst) 0
        (fun _ _ _ hd => ⟨rfl, (wideSum_of_smallP hN (sp_nilCode (by omega) (by omega))).le⟩)
  | add _ _ ha hb => exact genW_bin ha hb (finW_add hN) (by lit_w)
  | sub _ _ ha hb => exact genW_bin ha hb (finW_sub hN) (by lit_w)
  | and _ _ ha hb => exact genW_bin ha hb (finW_and hN) (by lit_w)
  | lt _ _ ha hb => exact genW_bin ha hb (finW_lt hN) (by lit_w)
  | eqN _ _ ha hb => exact genW_bin ha hb (finW_eq hN) (by lit_w)
  | pair _ _ ha hb => exact genW_bin ha hb (finW_pair hN) (by lit_w)
  | cons _ _ ha hb => exact genW_bin ha hb (finW_cons hN) (by lit_w)
  | tget _ _ ha hb => exact genW_bin ha hb (finW_tget hN hw) (by lit_w)
  | appendL K _ _ ha hb => exact genW_bin ha hb (finW_appendL hN K) (by lit_w)
  | not _ ha => exact genW_un ha (finW_not hN) (by lit_w)
  | mulK k _ ha => exact genW_un ha (finW_mulK hN k) (by lit_w)
  | divK k _ ha => exact genW_un ha (finW_divK hN k) (by lit_w)
  | modK k _ ha => exact genW_un ha (finW_modK hN k) (by lit_w)
  | fst _ ha | snd _ ha => exact genW_un ha (finW_proj hN (by omega)) (by lit_w)
  | inl _ ha | inr _ ha => exact genW_un ha (finW_boxCS hN (by omega)) (by lit_w)
  | some _ ha => exact genW_un ha (finW_some hN) (by lit_w)
  | tconst _ ha => exact genW_un ha (finW_tconst hN) (by lit_w)
  | ite _ _ _ hc ha hb => exact genW_mono_L (genW_ite hN hc ha hb) (by lit_w)
  | letE _ _ hx hb => exact genW_mono_L (genW_let hN hx hb) (by lit_w)
  | caseOpt _ _ _ he hn hs => exact genW_mono_L (genW_caseOpt hN he hn hs) (by lit_w)
  | caseSum _ _ _ he hl hr => exact genW_mono_L (genW_caseSum hN he hl hr) (by lit_w)
  | len _ hl => exact genW_len hN hl
  | take _ _ hn hl => exact genW_mono_L (genW_take hN hn hl) (by lit_w)
  | op o _ ha => exact genW_mono_L (hE.op o _ _ _ _ ha) (by lit_w)
  | findB K _ _ hl hq => exact genW_mono_L (hE.findB K _ _ _ _ _ _ _ _ hl hq) (by lit_w)
  | anyB K _ _ hl hq => exact genW_mono_L (hE.anyB K _ _ _ _ _ _ _ _ hl hq) (by lit_w)
  | mapB K _ _ hl hf => exact genW_mono_L (hE.mapB K _ _ _ _ _ _ _ _ hl hf) (by lit_w)
  | foldrB K _ _ _ hl hz hf =>
      exact genW_mono_L (hE.foldrB K _ _ _ _ _ _ _ _ _ _ _ _ hl hz hf) (by lit_w)
  | tset _ _ _ hm hi ha => exact genW_tern hm hi ha (finW_tset hN hw) (by lit_w)

theorem compileComp_genW_op {N w : Nat} {opW : O.Op → Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (hN : 15 ≤ N) (hw : w ≤ N) (hE : ExtWOp N opW E) (hC : ExtWC N EC) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      GenW N (compileComp w E EC cm) (compLen E EC cm) (compReq E EC cm)
        (compLitW cm + compOpW opW cm) := by
  have he := fun {Γ t} e => compileExpr_genW_op (Γ := Γ) (t := t) E hN hw hE e
  intro Γ t cm; induction cm with
  | ret e => exact he e
  | bind _ _ hc hk => exact genW_mono_L (genW_let hN hc hk) (by lit_w)
  | ite b _ _ hc hd => exact genW_mono_L (hC.ite _ _ _ _ _ _ _ _ _ _ _ _ (he b) hc hd) (by lit_w)
  | caseOpt e _ _ hn hs =>
      exact genW_mono_L (hC.caseOpt _ _ _ _ _ _ _ _ _ _ _ _ (he e) hn hs) (by lit_w)
  | caseSum e _ _ hl hr =>
      exact genW_mono_L (hC.caseSum _ _ _ _ _ _ _ _ _ _ _ _ (he e) hl hr) (by lit_w)
  | sample s e => exact hC.sample s _ _ _ _ (he e)
  | query g e => exact hC.query g _ _ _ _ (he e)
  | iter n e _ hb => exact genW_mono_L (hC.iter n _ _ _ _ _ _ _ _ (he e) hb) (by lit_w)
  | findM K l _ hp => exact genW_mono_L (hC.findM K _ _ _ _ _ _ _ _ (he l) hp) (by lit_w)
  | anyM K l _ hp => exact genW_mono_L (hC.anyM K _ _ _ _ _ _ _ _ (he l) hp) (by lit_w)
  | mapM K l _ hf => exact genW_mono_L (hC.mapM K _ _ _ _ _ _ _ _ (he l) hf) (by lit_w)
  | consumeFirstM K l _ mk hp =>
      exact genW_mono_L (hC.consumeFirstM K _ _ _ _ _ _ _ _ _ _ _ _ (he l) hp (he mk)) (by lit_w)
  | foldM K l z _ hf =>
      exact genW_mono_L (hC.foldM K _ _ _ _ _ _ _ _ _ _ _ _ (he l) (he z) hf) (by lit_w)

theorem compilePhase_caps_op {N w C : Nat} {opW : O.Op → Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (hN : 15 ≤ N) (hw : w ≤ N) (hC52 : 52 ≤ C) (hEW : ExtWOp N opW E) (hECW : ExtWC N EC)
    (hEL : ExtL C E) (hECL : ExtLC C EC) (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S}
    (cm : Comp O I Γ t) (ho : ∀ k ∈ pc.offs, k ≤ N) (hd : pc.dst + compReq E EC cm ≤ N)
    (hl : pc.pre.length + compLen E EC cm ≤ N) :
    (compilePhase w E EC pc cm).length ≤ pc.pre.length + pc.suf.length + C * compSize cm + 1 ∧
      wideSum N (compilePhase w E EC pc cm) ≤
        wideSum N pc.pre + wideSum N pc.suf + 2 * compSize cm + compOpW opW cm := by
  obtain ⟨h1, h2⟩ := compileComp_genW_op E EC hN hw hEW hECW cm pc.offs pc.dst pc.pre.length ho hd hl
  have := compLen_le_nodes E EC hC52 hEL hECL cm
  have hcn := compNodes_le cm
  have : C * compNodes cm ≤ C * compSize cm := by bound_solve
  have := compLitW_le cm
  have hh : wideBits N (RAMInstr.halt pc.ptr pc.len) = 0 := by
    have h1 : pc.ptr.val < 16 := pc.ptr.isLt; have h2 : pc.len.val < 16 := pc.len.isLt
    unfold wideBits; exact ite_eq_left (by simp only [fmax]; omega)
  have h0 : wideSum N ([] : List (RAMInstr numRegs)) = 0 := rfl
  refine ⟨by rw [compilePhase_length]; omega, ?_⟩
  simp only [compilePhase, phaseProg, wideSum_append, wideSum_cons, hh, h0]; omega

theorem compileCodec_descBits_le_op {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {N w C : Nat} {opW : O.Op → Nat} (E : ExtCode O) (EC : ExtCodeC O I)
    (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S) (FB HB dst xI xS xF : Nat)
    {cP K : Nat} (hN : 15 ≤ N) (hw : w ≤ N) (hC52 : 52 ≤ C) (hEW : ExtWOp N opW E)
    (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC) (hc : CodecSmall cc N)
    (hL : CodecLayoutOK E EC R cc N FB HB dst cP)
    (hK : compSize R.init ≤ K ∧ compSize R.handle ≤ K ∧ compSize R.finish ≤ K) :
    (compileCodec w E EC R cc FB HB dst xI xS xF).descBits ≤
      3 * (28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) + 5 * (2 * K)) +
        5 * redOpW opW R := by
  have cI := (initPC_caps hN hc hw hL.fb hL.hb hL.dstN hL.endI
    (room := compReq E EC R.init) (xMax := xI)).mono hL.cpI
  have cS := (handlePC_caps hN hc hw hL.fb hL.dstN hL.endS
    (room := compReq E EC R.handle) (xMax := xS)).mono hL.cpS
  have cF := (finishPC_caps hN hc hw hL.fb hL.dstN hL.endF
    (room := compReq E EC R.finish) (xMax := xF)).mono hL.cpF
  have hP : ∀ (pc : PhaseCode) {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t),
      (pc.pre.length + pc.suf.length ≤ cP ∧ wideSum N pc.pre + wideSum N pc.suf ≤ 0 ∧
        ∀ k ∈ pc.offs, k ≤ N) →
      pc.dst + compReq E EC cm ≤ N → pc.pre.length + compLen E EC cm ≤ N → compSize cm ≤ K →
      ramProgramBits (compilePhase w E EC pc cm) ≤
        28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + numRegs + N) +
          5 * (2 * K + compOpW opW cm) := fun pc _ _ cm hcP hd hl hcmK => by
    obtain ⟨h1, h2⟩ := compilePhase_caps_op E EC hN hw hC52 hEW hECW hEL hECL pc cm hcP.2.2 hd hl
    have : C * compSize cm ≤ C * K := by bound_solve
    exact ramProgramBits_le_caps (by omega) (by omega)
  have pI := hP _ R.init cI hL.reqI (by
    have := hL.endI; simp only [initPC, List.length_append, cc.des_length,
      Phase.stStoreCode, List.length_cons, List.length_nil]; omega) hK.1
  have pS := hP _ R.handle cS hL.reqS (by
    have := hL.endS; simp only [handlePC, List.length_append, cc.des_length,
      Phase.stStoreCode, List.length_cons, List.length_nil]; omega) hK.2.1
  have pF := hP _ R.finish cF hL.reqF (by
    have := hL.endF; simp only [finishPC, List.length_append, cc.des_length,
      Phase.stStoreCode, List.length_cons, List.length_nil]; omega) hK.2.2
  simp only [compileCodec, OracleRAMTransducer.descBits, compileRed, mkTransducer, redOpW, codecRC]
  omega

end OpLit

/-! ## 3. `descBits ≤ ramDescH s τ w` and numeric `< 2 ^ 63` / `< 2 ^ 64` closure -/

section Desc

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

theorem base_desc_add_le_ramDescH {N w C cP K s τ dBits : Nat}
    (hN : 15 ≤ N) (hNw : N < 2 ^ w) (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hcP : cP ≤ 20 * (τ + 1) ^ 2)
    (hKs : K ≤ 2 * s) (hτ : 1 ≤ τ)
    (hd : dBits ≤ 1580 * (s + 1) * (τ + 1) ^ 2 * (bits (s + τ + 1) + w)) :
    3 * (28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + 16 + N) + 5 * (2 * K)) + dBits ≤
      ramDescH s τ w := by
  set Q := (τ + 1) ^ 2 with hQ; set P := (s + 1) * Q with hP; set b := bits (s + τ + 1) with hb
  have hQ4 : 4 ≤ Q := by
    rw [hQ]; have h2 : 2 ≤ τ + 1 := by omega
    change 2 ^ 2 ≤ (τ + 1) ^ 2; bound_solve
  have hw4 : 4 ≤ w := by
    by_contra h; have : w < 4 := by omega
    have : 2 ^ w < 2 ^ 4 := Nat.pow_lt_pow_right (by omega) this; omega
  have hCK : C * K ≤ 26 * (s * Q) := by
    have : C * K ≤ 13 * Q * (2 * s) := by bound_solve
    have : 13 * Q * (2 * s) = 26 * (s * Q) := by nat_ring
    omega
  have hPQ : s * Q + Q = P := by rw [hP]; nat_ring
  have hA : cP + C * K + 1 + 2 ≤ 26 * P := by omega
  have hA' : cP + C * K + 1 + 17 ≤ 26 * P := by omega
  have hB1 : bits (cP + C * K + 1 + 16 + N) ≤ bits (cP + C * K + 1 + 17) + w := by
    have h1 := lt_two_pow_bits' (cP + C * K + 1 + 17)
    have hm1 := Nat.le_mul_of_pos_right (cP + C * K + 1 + 16) (Nat.two_pow_pos w)
    have hm2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos w)
    have : (cP + C * K + 1 + 16) * 2 ^ w + 2 ^ w = (cP + C * K + 1 + 17) * 2 ^ w := by nat_ring
    exact bits_le_of_lt_two_pow (by omega) (by rw [Nat.pow_add]; omega)
  have hB2 : bits (cP + C * K + 1 + 17) ≤ 5 + 3 * b := by
    have := bits_mono hA'; have := bits_mul_le 26 P
    have : bits P ≤ bits (s + 1) + bits Q := by rw [hP]; exact bits_mul_le _ _
    have : bits Q ≤ 2 * bits (τ + 1) := by have := bits_mul_le (τ + 1) (τ + 1); rw [hQ, sq]; omega
    have := bits_mono (show s + 1 ≤ s + τ + 1 by omega)
    have := bits_mono (show τ + 1 ≤ s + τ + 1 by omega)
    have : bits 26 = 5 := by decide
    omega
  have hM : 28 * (cP + C * K + 1 + 2) * bits (cP + C * K + 1 + 16 + N) ≤
      28 * (26 * P) * (3 * (b + w)) := by
    have hB3 : bits (cP + C * K + 1 + 16 + N) ≤ 3 * (b + w) := by omega
    apply Nat.mul_le_mul <;> bound_solve
  have hKP : K ≤ 2 * (P * (b + w)) := by
    have : s * 4 ≤ s * Q := by bound_solve
    have := Nat.le_mul_of_pos_right P (show 0 < b + w by omega); omega
  have : 28 * (26 * P) * (3 * (b + w)) = 2184 * (P * (b + w)) := by nat_ring
  have : 1580 * (s + 1) * Q * (b + w) = 1580 * (P * (b + w)) := by rw [hP]; nat_ring
  have e2 : ramDescH s τ w = 8192 * (P * (b + w)) := by simp only [ramDescH, hP, hQ, hb]; nat_ring
  rw [e2]; omega

theorem compileCodec_descBits_le_ramDesc_add_op {N w C : Nat} {opW : O.Op → Nat} (E : ExtCode O)
    (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out) (cc : CodecCode S)
    (FB HB dst xI xS xF : Nat) {cP s τ : Nat} (hN : 15 ≤ N) (hw : w ≤ N) (hNw : N < 2 ^ w)
    (hC52 : 52 ≤ C) (hCQ : C ≤ 13 * (τ + 1) ^ 2) (hEW : ExtWOp N opW E) (hECW : ExtWC N EC)
    (hEL : ExtL C E) (hECL : ExtLC C EC) (hc : CodecSmall cc N)
    (hL : CodecLayoutOK E EC R cc N FB HB dst cP) (hcP : cP ≤ 20 * (τ + 1) ^ 2)
    (hs : dslRedSize R ≤ s) (hτ : 1 ≤ τ) :
    (compileCodec w E EC R cc FB HB dst xI xS xF).descBits ≤ ramDescH s τ w + 5 * redOpW opW R := by
  have := compSize_le_two_dslCompSize R.init; have := compSize_le_two_dslCompSize R.handle
  have := compSize_le_two_dslCompSize R.finish; unfold dslRedSize at hs
  have hD := compileCodec_descBits_le_op E EC R cc FB HB dst xI xS xF hN hw hC52 hEW hECW hEL hECL
    hc hL (K := 2 * s) ⟨by omega, by omega, by omega⟩
  simp only [numRegs] at hD
  have hB := base_desc_add_le_ramDescH (C := C) (K := 2 * s) (s := s) (τ := τ) (dBits := 0)
    hN hNw hCQ hcP le_rfl hτ (Nat.zero_le _)
  omega

end Desc

theorem ramDescH_mono {s₁ s₂ τ₁ τ₂ w₁ w₂ : Nat} (hs : s₁ ≤ s₂) (hτ : τ₁ ≤ τ₂) (hw : w₁ ≤ w₂) :
    ramDescH s₁ τ₁ w₁ ≤ ramDescH s₂ τ₂ w₂ := by
  have hbm := bits_mono (show s₁ + τ₁ + 1 ≤ s₂ + τ₂ + 1 by omega)
  unfold ramDescH; apply Nat.mul_le_mul <;> bound_solve

theorem ramDescH_ledger_192 : ramDescH (2 ^ 24) 533 192 = 8504565167840329728 := by
  have hb : bits (2 ^ 24 + 533 + 1) = 25 := by
    unfold bits; rw [Nat.log_eq_of_pow_le_of_lt_pow (m := 24) (by norm_num) (by norm_num)]
  unfold ramDescH; rw [hb]; norm_num

private theorem ramDescH_add_lt {s τ w extra cap B : Nat} (hs : s ≤ 2 ^ 24) (hτ : τ ≤ 533)
    (hw : w ≤ 192) (hex : extra ≤ cap) (hB : 8504565167840329728 + cap < B) :
    ramDescH s τ w + extra < B := by
  have h1 := ramDescH_mono hs hτ hw; rw [ramDescH_ledger_192] at h1; omega

section EndToEnd

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} {κ : Type}
  {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}

private theorem compileCodec_descBits_op_lt {N w C cap B : Nat} {opW : O.Op → Nat}
    (E : ExtCode O) (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (cc : CodecCode S) (FB HB dst xI xS xF : Nat) {cP τ : Nat} (hN : 15 ≤ N) (hw : w ≤ N)
    (hNw : N < 2 ^ w) (hw192 : w ≤ 192) (hC52 : 52 ≤ C) (hCQ : C ≤ 13 * (τ + 1) ^ 2)
    (hEW : ExtWOp N opW E) (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC)
    (hc : CodecSmall cc N) (hL : CodecLayoutOK E EC R cc N FB HB dst cP)
    (hcP : cP ≤ 20 * (τ + 1) ^ 2) (hs : dslRedSize R ≤ 2 ^ 24) (hτ1 : 1 ≤ τ) (hτ : τ ≤ 533)
    (hLit : redOpW opW R ≤ cap) (hB : 8504565167840329728 + 5 * cap < B) :
    (compileCodec w E EC R cc FB HB dst xI xS xF).descBits < B := by
  have hD := compileCodec_descBits_le_ramDesc_add_op E EC R cc FB HB dst xI xS xF hN hw hNw hC52
    hCQ hEW hECW hEL hECL hc hL hcP le_rfl hτ1
  have h5 : 5 * redOpW opW R ≤ 5 * cap := by bound_solve
  exact (hD.trans (Nat.add_le_add_left h5 _)).trans_lt (ramDescH_add_lt hs hτ hw192 le_rfl hB)

theorem compileCodec_descBits_op_lt_two_pow_63_192 {N w C : Nat} {opW : O.Op → Nat}
    (E : ExtCode O) (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (cc : CodecCode S) (FB HB dst xI xS xF : Nat) {cP τ : Nat} (hN : 15 ≤ N) (hw : w ≤ N)
    (hNw : N < 2 ^ w) (hw192 : w ≤ 192) (hC52 : 52 ≤ C) (hCQ : C ≤ 13 * (τ + 1) ^ 2)
    (hEW : ExtWOp N opW E) (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC)
    (hc : CodecSmall cc N) (hL : CodecLayoutOK E EC R cc N FB HB dst cP)
    (hcP : cP ≤ 20 * (τ + 1) ^ 2) (hs : dslRedSize R ≤ 2 ^ 24) (hτ1 : 1 ≤ τ) (hτ : τ ≤ 533)
    (hLit : redOpW opW R ≤ 2 ^ 56) :
    (compileCodec w E EC R cc FB HB dst xI xS xF).descBits < 2 ^ 63 :=
  compileCodec_descBits_op_lt E EC R cc FB HB dst xI xS xF hN hw hNw hw192 hC52 hCQ hEW hECW hEL
    hECL hc hL hcP hs hτ1 hτ hLit (by norm_num)

theorem compileCodec_descBits_op_lt_two_pow_64_192 {N w C : Nat} {opW : O.Op → Nat}
    (E : ExtCode O) (EC : ExtCodeC O I) (R : CostedReduction O I G Cd rIn aIn aOut out)
    (cc : CodecCode S) (FB HB dst xI xS xF : Nat) {cP τ : Nat} (hN : 15 ≤ N) (hw : w ≤ N)
    (hNw : N < 2 ^ w) (hw192 : w ≤ 192) (hC52 : 52 ≤ C) (hCQ : C ≤ 13 * (τ + 1) ^ 2)
    (hEW : ExtWOp N opW E) (hECW : ExtWC N EC) (hEL : ExtL C E) (hECL : ExtLC C EC)
    (hc : CodecSmall cc N) (hL : CodecLayoutOK E EC R cc N FB HB dst cP)
    (hcP : cP ≤ 20 * (τ + 1) ^ 2) (hs : dslRedSize R ≤ 2 ^ 24) (hτ1 : 1 ≤ τ) (hτ : τ ≤ 533)
    (hLit : redOpW opW R ≤ 2 ^ 60) :
    (compileCodec w E EC R cc FB HB dst xI xS xF).descBits < 2 ^ 64 :=
  compileCodec_descBits_op_lt E EC R cc FB HB dst xI xS xF hN hw hNw hw192 hC52 hCQ hEW hECW hEL
    hECL hc hL hcP hs hτ1 hτ hLit (by norm_num)

end EndToEnd

end Computational.Proofs.WordRAM.Compile.CodeSizeDepth
