/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.DoCountCharsPure
import ProofLib.IPM
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Str.DoCountCharsBase
import VerifiedLibraries.RustStd.Proofs.Str.DoCountCharsV4

/-!
# `core::str::count::do_count_chars` Proof (`VerifiedLibraries.RustStd.Proofs.Str.DoCountChars`)

Verifies `rNvNtNtCs2kXltWtc1W_4core3str5count14do_count_charsAtom` (`379` insns, `0` relocs,
`stackNeed = 32`) against `Pure.countUtf8Chars` via ProofLib V4 (`DoCountCharsV4`) for arbitrary
byte slices `bs : List (BitVec 8)` with `bs.length < 2 ^ 63` (Rust's `isize::MAX` slice-length
invariant, required by Block 9's `and x11, x11, #0x7ffffffffffffff8`),
`ptr.toNat + bs.length ≤ 2 ^ 64`, and arbitrary `dq : Dfrac`.
Exports `doCountCharsCallSpec`, `doCountCharsSpec`, `do_count_chars_atom_ok`, and
`@[fn_spec "_RNvNtNtCs2kXltWtc1W_4core3str5count14do_count_chars"]`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink AtomSep.Pure
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.Pure
open VerifiedLibraries.RustStd.Str.DoCountCharsBase
open VerifiedLibraries.RustStd.StrV4

/-! ## 1. Public ABI Specification -/

/-- Calling-convention-abstract V2 contract for `core::str::count::do_count_chars(s: &str) -> usize`.
    Returns `BitVec.ofNat 64 (Pure.countUtf8Chars bs)` in `x0` while preserving `ptsTo ptr dq bs`. -/
@[expose] def doCountCharsCallSpec (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    CallSpec :=
  .fn2 (stackNeed := 32)
    (pre := fun a0 a1 =>
      ⌜a0 = ptr ∧ a1 = BitVec.ofNat 64 bs.length ∧
       bs.length < 2 ^ 63 ∧ ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
      ptsTo ptr dq bs)
    (post := fun _ _ ret =>
      ⌜ret = BitVec.ofNat 64 (Pure.countUtf8Chars bs)⌝ ∗
      ptsTo ptr dq bs)

/-- V1 `AbiSpec` projection of `doCountCharsCallSpec`. -/
@[expose] def doCountCharsSpec (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec :=
  (doCountCharsCallSpec ptr dq bs).toAbiSpec

/-! ## 2. Private V4 Stepping Macros & Raw-ID Certificates -/

private theorem sh_mod_64_3 : (3#64 : BitVec 64).toNat % 64 = 3 := rfl
private theorem sh_mod_64_5 : (5#64 : BitVec 64).toNat % 64 = 5 := rfl
private theorem sh_mod_64_6 : (6#64 : BitVec 64).toNat % 64 = 6 := rfl
private theorem sh_mod_64_7 : (7#64 : BitVec 64).toNat % 64 = 7 := rfl
private theorem sh_mod_64_8 : (8#64 : BitVec 64).toNat % 64 = 8 := rfl
private theorem sh_mod_64_48 : (48#64 : BitVec 64).toNat % 64 = 48 := rfl

private theorem wpBlockTerm_step_erased (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (bid : BlockId) (blk : V4Block) (args : List Val)
    (hBlk : fn.blocks[bid]? = some blk) (P : SepProp)
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env => wpTerm arm64V4Arch .erased envCtx bid
        (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env)) :
    P ⊢ wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args :=
  ProofLib.V4.Tactics.wpBlockTerm_enter_erased (A := arm64V4Arch) hBlk hCont

local macro "step_pures" : tactic =>
  `(tactic| simp only [ProofLib.V4.Tactics.stepPurePrefix, evalCorePureOp, envGetList, envGet,
    argAt, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Option.getD_some, Val.asInt, Val.as64, Val.asBool,
    Val.ty, beq_self_eq_true, ↓reduceIte, ↓reduceDIte,
    evalBinOp, evalUnOp, W.bits,
    sh_mod_64_3, sh_mod_64_5, sh_mod_64_6, sh_mod_64_7, sh_mod_64_8, sh_mod_64_48])

private theorem val_decodeLE_w8_readSlice {bs : List (BitVec 8)} {off : Nat} (h : off < bs.length) :
    Val.decodeLE .w8 (readSlice bs off 1) = .int .w8 (bs[off]'h) := by
  rw [readSlice_one_getElem h, v4_val_decodeLE_w8]

private theorem val_decodeLE_w64_readSlice {bs : List (BitVec 8)} {off : Nat}
    (h : off + 8 ≤ bs.length) :
    Val.decodeLE .w64 (readSlice bs off 8) = .int .w64 (word64OfBytesLE bs off) := by
  rw [v4_val_decodeLE_w64, word64OfBytesLE_readSlice (by omega) h, Nat.add_zero]

private theorem val_decodeLE_w128_readSlice {bs : List (BitVec 8)} {off : Nat}
    (h : off + 16 ≤ bs.length) :
    Val.decodeLE .w128 (readSlice bs off 16) = .v128 (word128OfBytesLE bs off) := by
  rw [v4_val_decodeLE_w128, word128OfBytesLE_readSlice (by omega) h, Nat.add_zero]

private theorem wpOps_load8_ro {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (hAddr : (envGet env addrVar).as64 = ptr + BitVec.ofNat 64 off)
    (hBnd : off < bs.length)
    (hRest : ptsTo ptr dq bs ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.int .w8 (bs[off]'hBnd) :: env) k) :
    ptsTo ptr dq bs ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w8 addrVar :: rest) env k := by
  refine Entails.trans (shallow_ptsTo_noWrap (addr := ptr) (dq := dq) (bs := bs))
    (pure_sepConj_elim_left fun hNoWrap => ?_)
  let st := memStateSingleImmut dq ptr bs
  rw [← memStateSingleImmut_interp_eq dq ptr bs, ← sepConj_emp (Shallow.interp (L := arm64V4Arch.logic) st)]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := off)
    rfl hNoWrap (memStateSingleImmut_wellSized dq ptr bs) hAddr (by simp [MemW.bytes]; omega) ?_
  rw [sepConj_emp, memStateSingleImmut_interp_eq]
  have hVal : st.loadVal .w8 ⟨0, off, MemW.w8.bytes⟩ = .int .w8 (bs[off]'hBnd) := by
    simp only [st, MemState.loadVal, MemState.readSlice, memStateSingleImmut, memStateOfEntries,
      MemW.bytes, List.getElem?_cons_zero]
    exact val_decodeLE_w8_readSlice hBnd
  rw [hVal]
  exact hRest

private theorem wpOps_load64_ro {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (hAddr : (envGet env addrVar).as64 = ptr + BitVec.ofNat 64 off)
    (hBnd : off + 8 ≤ bs.length)
    (hRest : ptsTo ptr dq bs ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.int .w64 (word64OfBytesLE bs off) :: env) k) :
    ptsTo ptr dq bs ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w64 addrVar :: rest) env k := by
  refine Entails.trans (shallow_ptsTo_noWrap (addr := ptr) (dq := dq) (bs := bs))
    (pure_sepConj_elim_left fun hNoWrap => ?_)
  let st := memStateSingleImmut dq ptr bs
  rw [← memStateSingleImmut_interp_eq dq ptr bs, ← sepConj_emp (Shallow.interp (L := arm64V4Arch.logic) st)]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := off)
    rfl hNoWrap (memStateSingleImmut_wellSized dq ptr bs) hAddr (by simp [MemW.bytes]; omega) ?_
  rw [sepConj_emp, memStateSingleImmut_interp_eq]
  have hVal : st.loadVal .w64 ⟨0, off, MemW.w64.bytes⟩ = .int .w64 (word64OfBytesLE bs off) := by
    simp only [st, MemState.loadVal, MemState.readSlice, memStateSingleImmut, memStateOfEntries,
      MemW.bytes, List.getElem?_cons_zero]
    exact val_decodeLE_w64_readSlice hBnd
  rw [hVal]
  exact hRest

private theorem wpOps_load128_ro {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (hAddr : (envGet env addrVar).as64 = ptr + BitVec.ofNat 64 off)
    (hBnd : off + 16 ≤ bs.length)
    (hRest : ptsTo ptr dq bs ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.v128 (word128OfBytesLE bs off) :: env) k) :
    ptsTo ptr dq bs ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w128 addrVar :: rest) env k := by
  refine Entails.trans (shallow_ptsTo_noWrap (addr := ptr) (dq := dq) (bs := bs))
    (pure_sepConj_elim_left fun hNoWrap => ?_)
  let st := memStateSingleImmut dq ptr bs
  rw [← memStateSingleImmut_interp_eq dq ptr bs, ← sepConj_emp (Shallow.interp (L := arm64V4Arch.logic) st)]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := off)
    rfl hNoWrap (memStateSingleImmut_wellSized dq ptr bs) hAddr (by simp [MemW.bytes]; omega) ?_
  rw [sepConj_emp, memStateSingleImmut_interp_eq]
  have hVal : st.loadVal .w128 ⟨0, off, MemW.w128.bytes⟩ = .v128 (word128OfBytesLE bs off) := by
    simp only [st, MemState.loadVal, MemState.readSlice, memStateSingleImmut, memStateOfEntries,
      MemW.bytes, List.getElem?_cons_zero]
    exact val_decodeLE_w128_readSlice hBnd
  rw [hVal]
  exact hRest

private theorem wpTerm_condBr_eval {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {fn : V4Fn} {bid : BlockId} {condVar : VarId} {t1 t2 : BlockId}
    {a1 a2 : List VarId} {env : List Val} {P : SepProp}
    {c : Bool} {args1 args2 : List Val}
    (hc : (envGet env condVar).asBool = c)
    (h1 : envGetList env a1 = args1)
    (h2 : envGetList env a2 = args2)
    (hRest : P ⊢ if c = true
      then wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit t1 args1
      else wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit t2 args2) :
    P ⊢ wpTerm arm64V4Arch .erased envCtx bid
          (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
          post tailPost (Term.condBr condVar t1 a1 t2 a2) env := by
  refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
  rwa [hc, h1, h2]

private theorem v4_ite_val_w64 (c : Bool) (a b : BitVec 64) :
    (if c = true then Val.int W.w64 a else Val.int W.w64 b) =
      Val.int W.w64 (if c then a else b) := by
  cases c <;> rfl

private theorem v4_ite_val_w32 (c : Bool) (a b : BitVec 32) :
    (if c = true then Val.int W.w32 a else Val.int W.w32 b) =
      Val.int W.w32 (if c then a else b) := by
  cases c <;> rfl

private theorem id_zip1_2d : (2107 : RawId) = (SimdRawKey.permute true 3#2 3#3).toRawId := by decide
private theorem id_zip2_2d : (2111 : RawId) = (SimdRawKey.permute true 3#2 7#3).toRawId := by decide
private theorem id_not_16b : (1413 : RawId) = (SimdRawKey.twoRegMisc true true 0#2 5#5).toRawId := by decide
private theorem id_ushr6_2d : (32576 : RawId) = (SimdRawKey.immShift true true 15#4 2#3 0#5).toRawId := by decide
private theorem id_ushr7_2d : (32544 : RawId) = (SimdRawKey.immShift true true 15#4 1#3 0#5).toRawId := by decide
private theorem id_orr_16b : (835 : RawId) = (SimdRawKey.threeSame true false 2#2 3#5).toRawId := by decide
private theorem id_and_16b : (771 : RawId) = (SimdRawKey.threeSame true false 0#2 3#5).toRawId := by decide
private theorem id_add_2d : (880 : RawId) = (SimdRawKey.threeSame true false 3#2 16#5).toRawId := by decide
private theorem id_cmgt_8b : (518 : RawId) = (SimdRawKey.threeSame false false 0#2 6#5).toRawId := by decide
private theorem id_ushll_8h : (20756 : RawId) = (SimdRawKey.immShift false true 1#4 0#3 20#5).toRawId := by decide
private theorem id_ushll2_4s : (29204 : RawId) = (SimdRawKey.immShift true true 2#4 0#3 20#5).toRawId := by decide
private theorem id_ushll_4s : (21012 : RawId) = (SimdRawKey.immShift false true 2#4 0#3 20#5).toRawId := by decide
private theorem id_ushll2_2d : (29716 : RawId) = (SimdRawKey.immShift true true 4#4 0#3 20#5).toRawId := by decide
private theorem id_ushll_2d : (21524 : RawId) = (SimdRawKey.immShift false true 4#4 0#3 20#5).toRawId := by decide

private theorem noRd_not_16b : simdTwoRegMiscReadsRd true 5#5 = false := by decide
private theorem noRd_ushr_2d : simdImmShiftReadsRd true true 0#5 = false := by decide
private theorem noRd_ushll_f : simdImmShiftReadsRd false true 20#5 = false := by decide
private theorem noRd_ushll_t : simdImmShiftReadsRd true true 20#5 = false := by decide
private theorem noRd_and_16b : simdThreeSameReadsRd false 0#2 3#5 = false := by decide
private theorem noRd_orr_16b : simdThreeSameReadsRd false 2#2 3#5 = false := by decide
private theorem noRd_add_2d : simdThreeSameReadsRd false 3#2 16#5 = false := by decide
private theorem noRd_cmgt_8b : simdThreeSameReadsRd false 0#2 6#5 = false := by decide
private theorem notBsl_3 : (3#5 == 0b00101#5) = false := by decide
private theorem notBsl_16 : (16#5 == 0b00101#5) = false := by decide
private theorem notBsl_6 : (6#5 == 0b00101#5) = false := by decide

local macro "step_zip1" : tactic =>
  `(tactic| refine wpOps_cons_permute2_erased (q := true) (size := 3#2) (opcode := 3#3)
    (eff := .pureDet) (timing := .ditSafe) id_zip1_2d rfl rfl ?_)
local macro "step_zip2" : tactic =>
  `(tactic| refine wpOps_cons_permute2_erased (q := true) (size := 3#2) (opcode := 7#3)
    (eff := .pureDet) (timing := .ditSafe) id_zip2_2d rfl rfl ?_)
local macro "step_not" : tactic =>
  `(tactic| refine wpOps_cons_twoRegMisc1_erased (q := true) (u := true) (size := 0#2) (opcode := 5#5)
    (eff := .pureDet) (timing := .ditSafe) id_not_16b rfl noRd_not_16b rfl (evalSimdTwoRegMiscVal_not_16b _) ?_)
local macro "step_ushr6" : tactic =>
  `(tactic| refine wpOps_cons_immShift1_erased (q := true) (op := true) (immh := 15#4) (immb := 2#3) (opc := 0#5)
    (eff := .pureDet) (timing := .ditSafe) id_ushr6_2d rfl noRd_ushr_2d rfl (evalSimdImmShiftVal_ushr6_2d _) ?_)
local macro "step_ushr7" : tactic =>
  `(tactic| refine wpOps_cons_immShift1_erased (q := true) (op := true) (immh := 15#4) (immb := 1#3) (opc := 0#5)
    (eff := .pureDet) (timing := .ditSafe) id_ushr7_2d rfl noRd_ushr_2d rfl (evalSimdImmShiftVal_ushr7_2d _) ?_)
local macro "step_orr" : tactic =>
  `(tactic| refine wpOps_cons_threeSame2_erased (q := true) (u := false) (size := 2#2) (opcode := 3#5)
    (eff := .pureDet) (timing := .ditSafe) id_orr_16b rfl noRd_orr_16b notBsl_3 rfl (evalSimdThreeSameVal_orr_16b _ _) ?_)
local macro "step_and" : tactic =>
  `(tactic| refine wpOps_cons_threeSame2_erased (q := true) (u := false) (size := 0#2) (opcode := 3#5)
    (eff := .pureDet) (timing := .ditSafe) id_and_16b rfl noRd_and_16b notBsl_3 rfl (evalSimdThreeSameVal_and_16b _ _) ?_)
local macro "step_add2d" : tactic =>
  `(tactic| refine wpOps_cons_threeSame2_erased (q := true) (u := false) (size := 3#2) (opcode := 16#5)
    (eff := .pureDet) (timing := .ditSafe) id_add_2d rfl noRd_add_2d notBsl_16 rfl (evalSimdThreeSameVal_add_2d _ _) ?_)

private theorem wpOps_cons_ins_d0_zero_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {v1 v2 : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp}
    (hIns : envGetList env [v1, v2] = [.v128 0#128, .int .w64 0#64])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 0#128 :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 5251 [v1, v2] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) rfl ?_
  intro outs hRel _
  have h5251_id : (5251 : RawId) = (SimdRawKey.insDup true false 8#5 3#4).toRawId := by decide
  rw [h5251_id, arm64RawRel_insDup] at hRel
  simp only [hIns, show simdInsDupEsize 8#5 = 64 by rfl, show simdInsDupDstIdx 8#5 = 0 by rfl,
    show simdInsDupKind? true false 8#5 3#4 = some .insGpr by rfl] at hRel
  rcases hRel with ⟨vd, xn, hEq, rfl⟩
  cases hEq
  have hzero : ((0#128 &&& ~~~(((1#128 <<< 64) - 1#128) <<< (0 * 64))) |||
      (((BitVec.zeroExtend 128 0#64) &&& ((1#128 <<< 64) - 1#128)) <<< (0 * 64))) = 0#128 := by decide
  rw [hzero]
  exact hRest

private theorem swarLeadingVec128_fold (v : BitVec 128) :
    ((simdUshr64 (~~~v) 7 ||| simdUshr64 v 6) &&& swarConst128) = swarLeadingVec128 v := rfl

private theorem swarLeadingWord_not_fold (w : BitVec 64) :
    (((~~~w) >>> 7) ||| (w >>> 6)) &&& 0x0101010101010101#64 = swarLeadingWord w := rfl

private theorem evalCmpPred_eq_nat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    evalCmpPred .eq .w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a = b) := by
  simp only [evalCmpPred]
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at hnat
    omega

private theorem evalCmpPred_ne_nat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    evalCmpPred .ne .w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a ≠ b) := by
  simp only [evalCmpPred]
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_true h, bne_iff_ne]
    intro heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ofNat] at hnat
    omega

private theorem evalCmpPred_uge_nat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    evalCmpPred .uge .w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (b ≤ a) := by
  simp only [evalCmpPred, BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem evalCmpPred_ult_nat_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    evalCmpPred .ult .w64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [evalCmpPred, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-! ## 3. Block WP Helpers -/

private theorem wp_blk17 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {x8 : BitVec 64} (hx8 : x8 = BitVec.ofNat 64 (countUtf8Chars bs))
    (hret : ptsTo ptr dq bs ⊢ post [.int .w64 (BitVec.ofNat 64 (countUtf8Chars bs))]) :
    ptsTo ptr dq bs ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 17
        [.int .w64 x8] := by
  refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 17 _ _ rfl _ ?_
  refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
  step_pures
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := arm64V4Arch) ?_
  step_pures
  rw [BitVec.zero_or, hx8]
  exact hret

/-- Scalar tail loop (Blocks 43 → 44 → 17), consuming `rem ≥ 1` bytes starting at `cur`. -/
private theorem wp_blk43_loop {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlen63 : bs.length < 2 ^ 63)
    (hret : ptsTo ptr dq bs ⊢ post [.int .w64 (BitVec.ofNat 64 (countUtf8Chars bs))]) :
    ∀ (rem cur acc : Nat), 1 ≤ rem → cur + rem = bs.length →
      acc + countUtf8Chars (bs.drop cur) = countUtf8Chars bs →
      ptsTo ptr dq bs ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 43
          [.int .w64 (BitVec.ofNat 64 acc),
           .int .w64 (ptr + BitVec.ofNat 64 cur),
           .int .w64 (BitVec.ofNat 64 rem)] := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro cur acc _ hsum hacc
    refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 43 _ _ rfl _ ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine wpOps_load8_ro (off := cur) rfl (by omega) ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    step_pures
    have hcond := v4_cmn65_not_gt_iff (bs[cur]'(by omega))
    dsimp only [] at hcond
    rw [hcond, v4_ite_val_w64]
    dsimp only []
    simp only [↓reduceIte, v4_select_acc_cmn65]
    have hacc_step :
        BitVec.ofNat 64 acc +
          BitVec.ofNat 64 (if isUtf8LeadingByte (bs[cur]'(by omega)) then 1 else 0) =
        BitVec.ofNat 64 (acc + if isUtf8LeadingByte (bs[cur]'(by omega)) then 1 else 0) := by
      simp [BitVec.ofNat_add]
    rw [hacc_step]
    have hdrop_step :
        countUtf8Chars (bs.drop cur) =
          (if isUtf8LeadingByte (bs[cur]'(by omega)) then 1 else 0) +
          countUtf8Chars (bs.drop (cur + 1)) := by
      have h1 : bs.drop cur = bs[cur]'(by omega) :: bs.drop (cur + 1) :=
        List.drop_eq_getElem_cons (by omega)
      rw [h1, countUtf8Chars_cons]
    have hcur1 : ptr + BitVec.ofNat 64 cur + 1#64 = ptr + BitVec.ofNat 64 (cur + 1) := by
      simp
    rw [hcur1, evalCmpPred_ne_nat_iff (a := r + 1) (b := 1) (by omega) (by omega)]
    cases r with
    | zero =>
      rw [show decide (0 + 1 ≠ 1) = false by decide]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 44 _ _ rfl _ ?_
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
      step_pures
      have hdrop_nil : bs.drop (cur + 1) = [] := List.drop_eq_nil_of_le (by omega)
      rw [hdrop_nil, countUtf8Chars_nil, Nat.add_zero] at hdrop_step
      exact wp_blk17 (by congr 1; omega) hret
    | succ r' =>
      rw [show decide (r' + 1 + 1 ≠ 1) = true by simp]
      simp only [↓reduceIte]
      have hrem_sub : BitVec.ofNat 64 (r' + 1 + 1) - 1#64 = BitVec.ofNat 64 (r' + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      rw [hrem_sub]
      exact ih (cur + 1) (acc + if isUtf8LeadingByte (bs[cur]'(by omega)) then 1 else 0)
        (by omega) (by omega) (by omega)

/-- Block 42 → Block 43 scalar tail entry. -/
private theorem wp_blk42_to_ret {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlen63 : bs.length < 2 ^ 63)
    {off acc : Nat} (hlt : off < bs.length)
    (hacc : acc + countUtf8Chars (bs.drop off) = countUtf8Chars bs)
    (hret : ptsTo ptr dq bs ⊢ post [.int .w64 (BitVec.ofNat 64 (countUtf8Chars bs))]) :
    ptsTo ptr dq bs ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 42
        [.int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 (BitVec.ofNat 64 acc),
         .int .w64 (BitVec.ofNat 64 off)] := by
  refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 42 _ _ rfl _ ?_
  refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
  step_pures
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
  step_pures
  have hsub : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 off =
      BitVec.ofNat 64 (bs.length - off) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  rw [hsub]
  exact wp_blk43_loop hlen63 hret (bs.length - off) off acc (by omega) (by omega) hacc

/-- Small-slice fallback (Blocks 1 → {16 | 2 → {36 → 37 → 39 → 40 → 41 | 3 → 42}})
    used whenever `bs.length ≤ 14` (`m = 0` or `bs.length < p ≤ 7`). -/
private theorem wp_blk1_to_ret {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlen14 : bs.length ≤ 14)
    (hret : ptsTo ptr dq bs ⊢ post [.int .w64 (BitVec.ofNat 64 (countUtf8Chars bs))]) :
    ptsTo ptr dq bs ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 1
        [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] := by
  refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 1 _ _ rfl _ ?_
  refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
  step_pures
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
  step_pures
  rw [evalCmpPred_eq_nat_iff (a := bs.length) (b := 0) (by omega) (by omega)]
  by_cases h0 : bs.length = 0
  · -- `bs.length = 0` → blk 16 → blk 17
    simp only [h0, decide_true, ↓reduceIte]
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 16 _ _ rfl _ ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
    step_pures
    exact wp_blk17 rfl hret
  · -- `1 ≤ bs.length ≤ 14` → blk 2
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 2 _ _ rfl _ ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    step_pures
    rw [evalCmpPred_uge_nat_iff (a := bs.length) (b := 8) (by omega) (by omega)]
    by_cases h8 : 8 ≤ bs.length
    · -- `8 ≤ bs.length ≤ 14` → blk 36 → blk 37 → blk 39 → blk 40 (1 iter) → blk 41
      simp only [h8, decide_true, ↓reduceIte]
      refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 36 _ _ rfl _ ?_
      refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
      step_pures
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
      step_pures
      rw [evalCmpPred_uge_nat_iff (a := bs.length) (b := 32) (by omega) (by omega)]
      have hlt32 : ¬(32 ≤ bs.length) := by omega
      simp only [hlt32, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- blk 37 → blk 39
      refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 37 _ _ rfl _ ?_
      refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
      step_pures
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
      step_pures
      -- blk 39 → blk 40
      refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 39 _ _ rfl _ ?_
      refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
      step_pures
      -- raw 5251 (`mov v0.d[0], 0#64`)
      refine wpOps_cons_ins_d0_zero_erased rfl ?_
      refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
      step_pures
      -- raw 5249 (`dup v5.2d, 1#64`)
      refine wpOps_cons_dup1_2d_erased rfl ?_
      refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
      step_pures
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
      step_pures
      have hand8 : BitVec.ofNat 64 bs.length &&& 0xfffffffffffffff8#64 = 8#64 := by
        have hcases : bs.length = 8 ∨ bs.length = 9 ∨ bs.length = 10 ∨ bs.length = 11 ∨
            bs.length = 12 ∨ bs.length = 13 ∨ bs.length = 14 := by omega
        rcases hcases with h | h | h | h | h | h | h <;> (rw [h]; decide)
      simp only [BitVec.or_zero, BitVec.add_zero, hand8]
      -- blk 40 (exact 1 iteration since `0#64 - 8#64 + 8#64 = 0#64`)
      refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 40 _ _ rfl _ ?_
      refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
      step_pures
      refine wpOps_load64_ro (off := 0) (by simp) (by omega) ?_
      let w : BitVec 64 := word64OfBytesLE bs 0
      refine wpOps_cons_scalarToV128_erased (w := .w64) rfl ?_
      refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
      step_pures
      let v5 : BitVec 128 := 0x00000000000000010000000000000001#128
      let t17 := cmgt8bLead w
      let t18 := ushllVal false 1#4 t17
      let t19 := ushllVal true 2#4 t18
      let t20 := ushllVal false 2#4 t18
      let t21 := ushllVal true 4#4 t19
      let t22 := ushllVal false 4#4 t20
      let t23 := ushllVal true 4#4 t20
      let t24 := ushllVal false 4#4 t19
      refine wpOps_cons_threeSame2_erased (q := false) (u := false) (size := 0#2) (opcode := 6#5)
        (eff := .pureDet) (timing := .ditSafe) id_cmgt_8b rfl noRd_cmgt_8b notBsl_6 rfl
        (evalSimdThreeSameVal_cmgt8b_bf w) ?_
      refine wpOps_cons_immShift1_erased (q := false) (op := true) (immh := 1#4) (immb := 0#3) (opc := 20#5)
        (eff := .pureDet) (timing := .ditSafe) id_ushll_8h rfl noRd_ushll_f rfl
        (evalSimdImmShiftVal_ushll_some false 1#4 t17 (Or.inl rfl)) ?_
      refine wpOps_cons_immShift1_erased (q := true) (op := true) (immh := 2#4) (immb := 0#3) (opc := 20#5)
        (eff := .pureDet) (timing := .ditSafe) id_ushll2_4s rfl noRd_ushll_t rfl
        (evalSimdImmShiftVal_ushll_some true 2#4 t18 (Or.inr (Or.inl rfl))) ?_
      refine wpOps_cons_immShift1_erased (q := false) (op := true) (immh := 2#4) (immb := 0#3) (opc := 20#5)
        (eff := .pureDet) (timing := .ditSafe) id_ushll_4s rfl noRd_ushll_f rfl
        (evalSimdImmShiftVal_ushll_some false 2#4 t18 (Or.inr (Or.inl rfl))) ?_
      refine wpOps_cons_immShift1_erased (q := true) (op := true) (immh := 4#4) (immb := 0#3) (opc := 20#5)
        (eff := .pureDet) (timing := .ditSafe) id_ushll2_2d rfl noRd_ushll_t rfl
        (evalSimdImmShiftVal_ushll_some true 4#4 t19 (Or.inr (Or.inr rfl))) ?_
      refine wpOps_cons_immShift1_erased (q := false) (op := true) (immh := 4#4) (immb := 0#3) (opc := 20#5)
        (eff := .pureDet) (timing := .ditSafe) id_ushll_2d rfl noRd_ushll_f rfl
        (evalSimdImmShiftVal_ushll_some false 4#4 t20 (Or.inr (Or.inr rfl))) ?_
      refine wpOps_cons_immShift1_erased (q := true) (op := true) (immh := 4#4) (immb := 0#3) (opc := 20#5)
        (eff := .pureDet) (timing := .ditSafe) id_ushll2_2d rfl noRd_ushll_t rfl
        (evalSimdImmShiftVal_ushll_some true 4#4 t20 (Or.inr (Or.inr rfl))) ?_
      refine wpOps_cons_immShift1_erased (q := false) (op := true) (immh := 4#4) (immb := 0#3) (opc := 20#5)
        (eff := .pureDet) (timing := .ditSafe) id_ushll_2d rfl noRd_ushll_f rfl
        (evalSimdImmShiftVal_ushll_some false 4#4 t19 (Or.inr (Or.inr rfl))) ?_
      step_and; step_and; step_and; step_and
      step_add2d; step_add2d; step_add2d; step_add2d
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
      step_pures
      rw [show evalCmpPred .eq .w64 (0#64 - 8#64 + 8#64) 0#64 = true by decide]
      simp only [↓reduceIte]
      -- blk 41 → {blk 17 | blk 42}
      refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 41 _ _ rfl _ ?_
      step_add2d; step_add2d
      refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
      step_pures
      step_add2d
      refine wpOps_cons_addpScalar_erased rfl ?_
      refine wpOps_cons_fmovXFromD_erased rfl ?_
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
      step_pures
      rw [fmov64FromD_simdAddpScalar]
      have hsum8 : sum2d (simdAdd64
          (simdAdd64 (simdAdd64 0#128 (t22 &&& v5)) (simdAdd64 0#128 (t24 &&& v5)))
          (simdAdd64 (simdAdd64 0#128 (t23 &&& v5)) (simdAdd64 0#128 (t21 &&& v5)))) =
          BitVec.ofNat 64 (countUtf8Chars (readSlice bs 0 8)) := by
        simp only [sum2d_simdAdd64, sum2d_zero, BitVec.zero_add]
        have hcmgt := cmgt8b_ushll_sum2d_v4 (bs := bs) (off := 0) (by omega)
        change sum2d (t21 &&& v5) + sum2d (t22 &&& v5) + sum2d (t23 &&& v5) + sum2d (t24 &&& v5) = _ at hcmgt
        rw [← hcmgt]
        generalize sum2d (t21 &&& v5) = a1
        generalize sum2d (t22 &&& v5) = a2
        generalize sum2d (t23 &&& v5) = a3
        generalize sum2d (t24 &&& v5) = a4
        ac_rfl
      rw [hsum8, evalCmpPred_eq_nat_iff (a := bs.length) (b := 8) (by omega) (by omega)]
      by_cases hlen8 : bs.length = 8
      · simp only [hlen8, decide_true, ↓reduceIte]
        have hfull : readSlice bs 0 8 = bs := by
          unfold readSlice; rw [List.drop_zero, List.take_of_length_le (by omega)]
        exact wp_blk17 (by rw [hfull]) hret
      · simp only [hlen8, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hsplit8 : countUtf8Chars (readSlice bs 0 8) + countUtf8Chars (bs.drop 8) =
            countUtf8Chars bs := by
          have h1 : readSlice bs 0 8 ++ bs.drop 8 = bs := by
            unfold readSlice; rw [List.drop_zero, List.take_append_drop]
          rw [← countUtf8Chars_append, h1]
        exact wp_blk42_to_ret (by omega) (by omega) hsplit8 hret
    · -- `1 ≤ bs.length < 8` → blk 3 → blk 42 → blk 43
      simp only [h8, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 3 _ _ rfl _ ?_
      refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
      step_pures
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
      step_pures
      exact wp_blk42_to_ret (by omega) (by omega) (by simp) hret

/-- Prefix unaligned-head loop (Block 7 → Block 8), consuming `rem` bytes from `done` up to `p`. -/
private theorem wp_blk7_loop {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {p : Nat} (hp7 : p ≤ 7) (hp_le : p ≤ bs.length)
    (x_m x_s x_remAfterP : BitVec 64)
    (hblk8 : ptsTo ptr dq bs ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 8
        [.int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 (countUtf8Chars (bs.take p))),
         .int .w64 x_m, .int .w64 x_s, .int .w64 x_remAfterP,
         .int .w64 (BitVec.ofNat 64 p)]) :
    ∀ (rem done : Nat), 1 ≤ rem → done + rem = p →
      ptsTo ptr dq bs ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 7
          [.int .w64 ptr,
           .int .w64 (BitVec.ofNat 64 (countUtf8Chars (bs.take done))),
           .int .w64 x_m, .int .w64 x_s, .int .w64 x_remAfterP,
           .int .w64 (BitVec.ofNat 64 p),
           .int .w64 (0#64 - BitVec.ofNat 64 rem),
           .int .w64 (ptr + BitVec.ofNat 64 done)] := by
  intro rem
  induction rem with
  | zero => intro _ h; omega
  | succ r ih =>
    intro done _ hsum
    refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 7 _ _ rfl _ ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine wpOps_load8_ro (off := done) rfl (by omega) ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    step_pures
    have hcond := v4_cmn65_not_gt_iff (bs[done]'(by omega))
    dsimp only [] at hcond
    rw [hcond, v4_ite_val_w64]
    dsimp only []
    simp only [↓reduceIte, v4_select_acc_cmn65]
    have htake_step :
        BitVec.ofNat 64 (countUtf8Chars (bs.take done)) +
          BitVec.ofNat 64 (if isUtf8LeadingByte (bs[done]'(by omega)) then 1 else 0) =
        BitVec.ofNat 64 (countUtf8Chars (bs.take (done + 1))) := by
      have h1 := countUtf8Chars_readSlice_succ (bs := bs) (off := 0) (n := done) (by omega)
      simp only [readSlice, List.drop_zero, Nat.zero_add] at h1
      rw [h1, BitVec.ofNat_add]
    rw [htake_step, v4_addU_neg_rem (by omega) (by omega)]
    cases r with
    | zero =>
      simp only [decide_true, ↓reduceIte, show done + 1 = p by omega]
      exact hblk8
    | succ r' =>
      have hne1 : ¬(r' + 1 + 1 = 1) := by omega
      simp only [hne1, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hneg_next : (0#64 - BitVec.ofNat 64 (r' + 1 + 1)) + 1#64 =
          0#64 - BitVec.ofNat 64 (r' + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      have hptr_next : ptr + BitVec.ofNat 64 done + 1#64 = ptr + BitVec.ofNat 64 (done + 1) := by
        simp
      rw [hneg_next, hptr_next]
      exact ih (done + 1) (by omega) (by omega)

/-- Final scalar SWAR remainder of 1–3 u64 words (Blocks 32 → 33 → 34 → 35 → ret). -/
private theorem wp_blk32_to_ret {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {cur acc c : Nat} (hc192 : c ≤ 192) (hr1 : 1 ≤ c % 4)
    (hbnd : cur + 8 * c ≤ bs.length)
    (htot : acc + countUtf8Chars (readSlice bs (cur + 32 * (c / 4)) (8 * (c % 4))) =
      countUtf8Chars bs)
    (hret : ptsTo ptr dq bs ⊢ post [.int .w64 (BitVec.ofNat 64 (countUtf8Chars bs))]) :
    ptsTo ptr dq bs ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 32
        [.int .w64 (BitVec.ofNat 64 acc),
         .int .w64 (ptr + BitVec.ofNat 64 cur),
         .int .w64 (BitVec.ofNat 64 c),
         .int .w64 (BitVec.ofNat 64 (c % 4))] := by
  let q := c / 4
  let r := c % 4
  let baseOff := cur + 32 * q
  have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have hblk35 : ∀ (sw : BitVec 64),
      sw = swarSumWords bs baseOff r →
      ptsTo ptr dq bs ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 35
          [.int .w64 (BitVec.ofNat 64 acc), .int .w64 sw] := by
    intro sw hsw
    refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 35 _ _ rfl _ ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := arm64V4Arch) ?_
    step_pures
    have hhoriz :
        ((((sw >>> 8) &&& 0x00ff00ff00ff00ff#64) + (sw &&& 0x00ff00ff00ff00ff#64)) *
          0x0001000100010001#64) >>> 48 =
        BitVec.ofNat 64 (countUtf8Chars (readSlice bs baseOff (8 * r))) := by
      rw [hsw]
      exact swarHorizSum_swarSumWords (bs := bs) (off := baseOff) (n := r) (by omega) (by omega)
    rw [hhoriz, ← BitVec.ofNat_add, htot]
    exact hret
  -- Block 32: word 0 at `baseOff`
  refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 32 _ _ rfl _ ?_
  refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
  step_pures
  have hbase_addr :
      (ptr + BitVec.ofNat 64 cur) + ((BitVec.ofNat 64 c &&& 0xfc#64) <<< 3) =
        ptr + BitVec.ofNat 64 baseOff := by
    rw [bv64_and_fc_of_le_192 hc192]
    have hsh : BitVec.ofNat 64 (4 * q) <<< 3 = BitVec.ofNat 64 (32 * q) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
    rw [hsh, bv64_add_ofNat]
  rw [hbase_addr]
  refine wpOps_load64_ro (off := baseOff) rfl (by omega) ?_
  refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
  step_pures
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
  step_pures
  rw [swarLeadingWord_not_fold, evalCmpPred_eq_nat_iff (a := r) (b := 1) (by omega) (by omega)]
  by_cases hr1_eq : r = 1
  · simp only [hr1_eq, decide_true, ↓reduceIte]
    exact hblk35 _ (by rw [hr1_eq]; simp [swarSumWords])
  · simp only [hr1_eq, decide_false, Bool.false_eq_true, ↓reduceIte]
    -- Block 33: word 1 at `baseOff + 8`
    refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 33 _ _ rfl _ ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    rw [show ptr + BitVec.ofNat 64 baseOff + 8#64 = ptr + BitVec.ofNat 64 (baseOff + 8) by
          simp]
    refine wpOps_load64_ro (off := baseOff + 8) rfl (by omega) ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    step_pures
    rw [swarLeadingWord_not_fold, evalCmpPred_eq_nat_iff (a := r) (b := 2) (by omega) (by omega)]
    by_cases hr2_eq : r = 2
    · simp only [hr2_eq, decide_true, ↓reduceIte]
      exact hblk35 _ (by rw [hr2_eq]; simp [swarSumWords, BitVec.add_comm])
    · have hr3_eq : r = 3 := by omega
      simp only [hr2_eq, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Block 34: word 2 at `baseOff + 16` → Block 35
      refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 34 _ _ rfl _ ?_
      refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
      step_pures
      rw [show ptr + BitVec.ofNat 64 baseOff + 16#64 = ptr + BitVec.ofNat 64 (baseOff + 16) by
            simp]
      refine wpOps_load64_ro (off := baseOff + 16) rfl (by omega) ?_
      refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
      step_pures
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
      step_pures
      rw [swarLeadingWord_not_fold]
      exact hblk35 _ (by rw [hr3_eq]; simp only [swarSumWords, BitVec.zero_add]; ac_rfl)

/-- 32-byte (`LDP Q`) NEON SWAR loop (Blocks 30 → 31 → 21), consuming `k` 32-byte steps
    from `done` up to `q`. -/
private theorem wp_blk30_loop {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {chunkOff q : Nat} (hq48 : q ≤ 48) (hbnd : chunkOff + 32 * q ≤ bs.length)
    (vAcc vRem vC192 vMul vChunkPtr vC vBytes8c : BitVec 64)
    (hblk21 : ptsTo ptr dq bs ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 21
        [.int .w64 vAcc, .int .w64 vRem, .int .w64 vC192, .int .w64 vMul,
         .int .w64 vChunkPtr, .int .w64 vC, .int .w64 vBytes8c,
         .int .w64 (swarSumWords bs chunkOff (4 * q)), .v128 swarConst128]) :
    ∀ (k done : Nat), 1 ≤ k → done + k = q →
      ptsTo ptr dq bs ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 30
          [.int .w64 vAcc, .int .w64 vRem, .int .w64 vC192, .int .w64 vMul,
           .int .w64 vChunkPtr, .int .w64 vC, .int .w64 vBytes8c,
           .int .w64 (ptr + BitVec.ofNat 64 (chunkOff + 32 * done)),
           .int .w64 (ptr + BitVec.ofNat 64 (chunkOff + 32 * q)),
           .int .w64 (swarSumWords bs chunkOff (4 * done)),
           .v128 swarConst128] := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k' ih =>
    intro done _ hsum
    have h32_le : chunkOff + 32 * done + 32 ≤ bs.length := by omega
    refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 30 _ _ rfl _ ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine wpOps_load128_ro (off := chunkOff + 32 * done) rfl (by omega) ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    rw [show ptr + BitVec.ofNat 64 (chunkOff + 32 * done) + 16#64 =
          ptr + BitVec.ofNat 64 (chunkOff + 32 * done + 16) by simp]
    refine wpOps_load128_ro (off := chunkOff + 32 * done + 16) rfl (by omega) ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    step_not; step_not
    step_ushr6; step_ushr6
    step_ushr7; step_ushr7
    step_orr; step_orr
    step_and; step_and
    step_add2d
    refine wpOps_cons_addpScalar_erased rfl ?_
    refine wpOps_cons_fmovXFromD_erased rfl ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    step_pures
    rw [swarLeadingVec128_fold, swarLeadingVec128_fold, fmov64FromD_simdAddpScalar, sum2d_simdAdd64]
    have hswar_step :
        (sum2d (swarLeadingVec128 (word128OfBytesLE bs (chunkOff + 32 * done))) +
         sum2d (swarLeadingVec128 (word128OfBytesLE bs (chunkOff + 32 * done + 16)))) +
        swarSumWords bs chunkOff (4 * done) =
        swarSumWords bs chunkOff (4 * (done + 1)) := by
      rw [show 4 * (done + 1) = 4 * done + 4 by omega, swarSumWords_add,
          show 8 * (4 * done) = 32 * done by omega, swarSumWords_4_eq_sum2d, BitVec.add_comm]
    rw [hswar_step]
    have hptr_next :
        ptr + BitVec.ofNat 64 (chunkOff + 32 * done) + 32#64 =
        ptr + BitVec.ofNat 64 (chunkOff + 32 * (done + 1)) := by
      have h2 : chunkOff + 32 * done + 32 = chunkOff + 32 * (done + 1) := by omega
      simp [h2]
    rw [hptr_next]
    cases k' with
    | zero =>
      have hdone1 : done + 1 = q := by omega
      rw [hdone1]
      have hbr : evalCmpPred .eq .w64 (ptr + BitVec.ofNat 64 (chunkOff + 32 * q))
          (ptr + BitVec.ofNat 64 (chunkOff + 32 * q)) = true := by
        simp [evalCmpPred]
      rw [hbr]
      simp only [↓reduceIte]
      refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 31 _ _ rfl _ ?_
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
      step_pures
      exact hblk21
    | succ k'' =>
      have hbr : evalCmpPred .eq .w64 (ptr + BitVec.ofNat 64 (chunkOff + 32 * (done + 1)))
          (ptr + BitVec.ofNat 64 (chunkOff + 32 * q)) = false := by
        simp only [evalCmpPred, beq_eq_false_iff_ne]
        intro heq
        have hdiff : BitVec.ofNat 64 (chunkOff + 32 * (done + 1)) =
            BitVec.ofNat 64 (chunkOff + 32 * q) := by
          have := congrArg (fun z => z - ptr) heq
          simpa [BitVec.add_comm, BitVec.add_sub_cancel] using this
        have hnat := congrArg BitVec.toNat hdiff
        simp only [BitVec.toNat_ofNat] at hnat
        have h1 : chunkOff + 32 * (done + 1) < 2 ^ 64 := by
          have := ptr.isLt; omega
        have h2 : chunkOff + 32 * q < 2 ^ 64 := by
          have := ptr.isLt; omega
        omega
      rw [hbr]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (done + 1) (by omega) (by omega)

/-- 128-byte (`2 × LD4.2D`) NEON SWAR loop (Block 27 → Block 28), consuming `k` 128-byte
    iterations (`4 * k` 32-byte blocks) from `done` up to `q4 / 4`. -/
private theorem wp_blk27_loop {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {chunkOff q4 : Nat} (hq4_48 : q4 ≤ 48) (hq4_div : q4 % 4 = 0)
    (hbnd : chunkOff + 32 * q4 ≤ bs.length)
    (vAcc vRem vC192 vMul vChunkPtr vC vBytes8c vEndPtrQ4 vBytes32q vQ vQ4 : BitVec 64)
    (hblk28 : ∀ (v1 v2 : BitVec 128),
      sum2d v1 + sum2d v2 = swarSumWords bs chunkOff (4 * q4) →
      ptsTo ptr dq bs ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 28
          [.int .w64 vAcc, .int .w64 vRem, .int .w64 vC192, .int .w64 vMul,
           .int .w64 vChunkPtr, .int .w64 vC, .int .w64 vBytes8c,
           .int .w64 vEndPtrQ4, .int .w64 vBytes32q, .int .w64 vQ, .int .w64 vQ4,
           .v128 swarConst128, .v128 v1, .v128 v2]) :
    ∀ (k done : Nat) (v1 v2 : BitVec 128),
      1 ≤ k → 4 * (done + k) = q4 →
      sum2d v1 + sum2d v2 = swarSumWords bs chunkOff (16 * done) →
      ptsTo ptr dq bs ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 27
          [.int .w64 (ptr + BitVec.ofNat 64 (chunkOff + 128 * done + 64)),
           .int .w64 (BitVec.ofNat 64 (4 * k)),
           .int .w64 vAcc, .int .w64 vRem, .int .w64 vC192, .int .w64 vMul,
           .int .w64 vChunkPtr, .int .w64 vC, .int .w64 vBytes8c,
           .int .w64 vEndPtrQ4, .int .w64 vBytes32q, .int .w64 vQ, .int .w64 vQ4,
           .v128 swarConst128, .v128 v1, .v128 v2] := by
  intro k
  induction k with
  | zero => intro _ _ _ h; omega
  | succ k' ih =>
    intro done v1 v2 _ hsum hinv
    let base := chunkOff + 128 * done
    have h128_le : base + 128 ≤ bs.length := by omega
    refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 27 _ _ rfl _ ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    have hsub64 : ptr + BitVec.ofNat 64 (base + 64) - 64#64 = ptr + BitVec.ofNat 64 base := by
      rw [← bv64_add_ofNat ptr base 64, BitVec.add_sub_cancel]
    -- High 64 bytes: `base + {64, 80, 96, 112}`
    refine wpOps_load128_ro (off := base + 64) rfl (by omega) ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine wpOps_load128_ro (off := base + 80)
      (by show ptr + BitVec.ofNat 64 (base + 64) + 16#64 = ptr + BitVec.ofNat 64 (base + 80)
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat])
      (by omega) ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine wpOps_load128_ro (off := base + 96)
      (by show ptr + BitVec.ofNat 64 (base + 64) + 32#64 = ptr + BitVec.ofNat 64 (base + 96)
          rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, bv64_add_ofNat])
      (by omega) ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine wpOps_load128_ro (off := base + 112)
      (by show ptr + BitVec.ofNat 64 (base + 64) + 48#64 = ptr + BitVec.ofNat 64 (base + 112)
          rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, bv64_add_ofNat])
      (by omega) ?_
    step_zip1; step_zip2; step_zip1; step_zip2
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    -- Low 64 bytes: `base + {0, 16, 32, 48}`
    refine wpOps_load128_ro (off := base) hsub64 (by omega) ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine wpOps_load128_ro (off := base + 16)
      (by rw [hsub64]; simp) (by omega) ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine wpOps_load128_ro (off := base + 32)
      (by rw [hsub64]; simp) (by omega) ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine wpOps_load128_ro (off := base + 48)
      (by rw [hsub64]; simp) (by omega) ?_
    step_zip1; step_zip2; step_zip1; step_zip2
    -- 48 NEON SWAR ops
    step_not; step_not; step_not; step_not; step_not; step_not
    step_ushr6; step_ushr6; step_ushr6; step_ushr6; step_ushr6; step_ushr6
    step_ushr7; step_ushr7; step_ushr7; step_ushr7; step_ushr7; step_ushr7
    step_not; step_ushr6; step_not
    step_orr; step_orr; step_orr; step_orr; step_orr; step_orr
    step_ushr6; step_ushr7; step_ushr7
    step_and; step_and; step_and; step_and; step_and; step_and
    step_orr; step_orr
    step_add2d; step_add2d; step_add2d; step_add2d
    step_and; step_and
    step_add2d; step_add2d; step_add2d; step_add2d
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    let c0 := word128OfBytesLE bs base
    let c1 := word128OfBytesLE bs (base + 16)
    let c2 := word128OfBytesLE bs (base + 32)
    let c3 := word128OfBytesLE bs (base + 48)
    let c4 := word128OfBytesLE bs (base + 64)
    let c5 := word128OfBytesLE bs (base + 80)
    let c6 := word128OfBytesLE bs (base + 96)
    let c7 := word128OfBytesLE bs (base + 112)
    let l0 := AtomSep.evalSimdPermuteVal true 3#2 3#3 c0 c2
    let l1 := AtomSep.evalSimdPermuteVal true 3#2 7#3 c0 c2
    let l2 := AtomSep.evalSimdPermuteVal true 3#2 3#3 c1 c3
    let l3 := AtomSep.evalSimdPermuteVal true 3#2 7#3 c1 c3
    let h0 := AtomSep.evalSimdPermuteVal true 3#2 3#3 c4 c6
    let h1 := AtomSep.evalSimdPermuteVal true 3#2 7#3 c4 c6
    let h2 := AtomSep.evalSimdPermuteVal true 3#2 3#3 c5 c7
    let h3 := AtomSep.evalSimdPermuteVal true 3#2 7#3 c5 c7
    let v1' := simdAdd64 (swarLeadingVec128 l3)
      (simdAdd64 (simdAdd64 (swarLeadingVec128 l2) (swarLeadingVec128 l1))
        (simdAdd64 (swarLeadingVec128 l0) v1))
    let v2' := simdAdd64 (swarLeadingVec128 h3)
      (simdAdd64 (simdAdd64 (swarLeadingVec128 h2) (swarLeadingVec128 h1))
        (simdAdd64 (swarLeadingVec128 h0) v2))
    refine wpTerm_condBr_eval
      (c := evalCmpPred .eq .w64 (BitVec.ofNat 64 (4 * (k' + 1))) 4#64)
      (args1 := [.int .w64 vAcc, .int .w64 vRem, .int .w64 vC192, .int .w64 vMul,
                 .int .w64 vChunkPtr, .int .w64 vC, .int .w64 vBytes8c,
                 .int .w64 vEndPtrQ4, .int .w64 vBytes32q, .int .w64 vQ, .int .w64 vQ4,
                 .v128 swarConst128, .v128 v1', .v128 v2'])
      (args2 := [.int .w64 (ptr + BitVec.ofNat 64 (base + 64) + 128#64),
                 .int .w64 (BitVec.ofNat 64 (4 * (k' + 1)) - 4#64),
                 .int .w64 vAcc, .int .w64 vRem, .int .w64 vC192, .int .w64 vMul,
                 .int .w64 vChunkPtr, .int .w64 vC, .int .w64 vBytes8c,
                 .int .w64 vEndPtrQ4, .int .w64 vBytes32q, .int .w64 vQ, .int .w64 vQ4,
                 .v128 swarConst128, .v128 v1', .v128 v2'])
      rfl rfl rfl ?_
    have hinv_next :
        sum2d v1' + sum2d v2' = swarSumWords bs chunkOff (16 * (done + 1)) := by
      simp only [v1', v2', sum2d_simdAdd64]
      have hlo := sum2d_zip_2d_swar c0 c1 c2 c3
      have hhi := sum2d_zip_2d_swar c4 c5 c6 c7
      have hsw16 : swarSumWords bs chunkOff (16 * (done + 1)) =
          swarSumWords bs chunkOff (16 * done) +
          swarSumWords bs base 8 + swarSumWords bs (base + 64) 8 := by
        rw [show 16 * (done + 1) = (16 * done + 8) + 8 by omega,
            swarSumWords_add, swarSumWords_add,
            show chunkOff + 8 * (16 * done) = base by omega,
            show chunkOff + 8 * (16 * done + 8) = base + 64 by omega]
      rw [hsw16, ← hinv, swarSumWords_8_eq_sum2d bs base, swarSumWords_8_eq_sum2d bs (base + 64),
          show base + 64 + 16 = base + 80 by omega,
          show base + 64 + 32 = base + 96 by omega,
          show base + 64 + 48 = base + 112 by omega]
      have hlo' : sum2d (swarLeadingVec128 c0) + sum2d (swarLeadingVec128 c1) +
          sum2d (swarLeadingVec128 c2) + sum2d (swarLeadingVec128 c3) =
          sum2d (swarLeadingVec128 l0) + sum2d (swarLeadingVec128 l1) +
          sum2d (swarLeadingVec128 l2) + sum2d (swarLeadingVec128 l3) := hlo.symm
      have hhi' : sum2d (swarLeadingVec128 c4) + sum2d (swarLeadingVec128 c5) +
          sum2d (swarLeadingVec128 c6) + sum2d (swarLeadingVec128 c7) =
          sum2d (swarLeadingVec128 h0) + sum2d (swarLeadingVec128 h1) +
          sum2d (swarLeadingVec128 h2) + sum2d (swarLeadingVec128 h3) := hhi.symm
      rw [show sum2d (swarLeadingVec128 (word128OfBytesLE bs base)) +
            sum2d (swarLeadingVec128 (word128OfBytesLE bs (base + 16))) +
            sum2d (swarLeadingVec128 (word128OfBytesLE bs (base + 32))) +
            sum2d (swarLeadingVec128 (word128OfBytesLE bs (base + 48))) =
            sum2d (swarLeadingVec128 l0) + sum2d (swarLeadingVec128 l1) +
            sum2d (swarLeadingVec128 l2) + sum2d (swarLeadingVec128 l3) from hlo',
          show sum2d (swarLeadingVec128 (word128OfBytesLE bs (base + 64))) +
            sum2d (swarLeadingVec128 (word128OfBytesLE bs (base + 80))) +
            sum2d (swarLeadingVec128 (word128OfBytesLE bs (base + 96))) +
            sum2d (swarLeadingVec128 (word128OfBytesLE bs (base + 112))) =
            sum2d (swarLeadingVec128 h0) + sum2d (swarLeadingVec128 h1) +
            sum2d (swarLeadingVec128 h2) + sum2d (swarLeadingVec128 h3) from hhi']
      generalize sum2d (swarLeadingVec128 l0) = a0
      generalize sum2d (swarLeadingVec128 l1) = a1
      generalize sum2d (swarLeadingVec128 l2) = a2
      generalize sum2d (swarLeadingVec128 l3) = a3
      generalize sum2d (swarLeadingVec128 h0) = b0
      generalize sum2d (swarLeadingVec128 h1) = b1
      generalize sum2d (swarLeadingVec128 h2) = b2
      generalize sum2d (swarLeadingVec128 h3) = b3
      generalize sum2d v1 = u1
      generalize sum2d v2 = u2
      ac_rfl
    rw [evalCmpPred_eq_nat_iff (a := 4 * (k' + 1)) (b := 4) (by omega) (by omega)]
    cases k' with
    | zero =>
      simp only [Nat.zero_add, Nat.mul_one, decide_true, ↓reduceIte]
      have hq4_eq : 16 * (done + 1) = 4 * q4 := by omega
      exact hblk28 _ _ (by rw [← hq4_eq]; exact hinv_next)
    | succ k'' =>
      have hne4 : ¬(4 * (k'' + 1 + 1) = 4) := by omega
      simp only [hne4, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hptr_next :
          ptr + BitVec.ofNat 64 (base + 64) + 128#64 =
          ptr + BitVec.ofNat 64 (chunkOff + 128 * (done + 1) + 64) := by
        have h2 : base + 64 + 128 = chunkOff + 128 * (done + 1) + 64 := by omega
        simp [h2]
      have hcnt_next :
          BitVec.ofNat 64 (4 * (k'' + 1 + 1)) - 4#64 =
          BitVec.ofNat 64 (4 * (k'' + 1)) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
      rw [hptr_next, hcnt_next]
      exact ih (done + 1) _ _ (by omega) (by omega) hinv_next

/-- Outer 192-word (`1536`-byte) chunk loop (Blocks 22 → 23 → {20 | 24 → {26 → 27 → 28 | 25 → 29 → 30}} → 21 → {32 | 22}). -/
private theorem wp_blk22_loop {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlen63 : bs.length < 2 ^ 63)
    (hret : ptsTo ptr dq bs ⊢ post [.int .w64 (BitVec.ofNat 64 (countUtf8Chars bs))]) :
    ∀ (rem : Nat), ∀ (cur acc : Nat),
      cur + 8 * rem ≤ bs.length →
      acc + countUtf8Chars (readSlice bs cur (8 * rem)) = countUtf8Chars bs →
      ptsTo ptr dq bs ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 22
          [.int .w64 (BitVec.ofNat 64 acc),
           .int .w64 (BitVec.ofNat 64 rem),
           .int .w64 0xc0#64,
           .int .w64 0x0001000100010001#64,
           .int .w64 (ptr + BitVec.ofNat 64 cur),
           .v128 swarConst128] := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro cur acc hbnd hacc
    refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 22 _ _ rfl _ ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    step_pures
    rw [evalCmpPred_eq_nat_iff (a := rem) (b := 0) (by omega) (by omega)]
    by_cases hrem0 : rem = 0
    · subst hrem0
      simp only [decide_true, ↓reduceIte]
      simp only [Nat.mul_zero, countUtf8Chars_readSlice_zero, Nat.add_zero] at hacc
      exact wp_blk17 (by rw [hacc]) hret
    · simp only [hrem0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hrem_pos : 1 ≤ rem := by omega
      let c := min rem 192
      have hc_lo : 1 ≤ c := by omega
      have hc_hi : c ≤ 192 := by omega
      let q := c / 4
      let r := c % 4
      -- Shared Block 21 continuation once `swarAcc = swarSumWords bs cur (4 * q)`
      have hblk21 :
          ptsTo ptr dq bs ⊢
            wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 21
              [.int .w64 (BitVec.ofNat 64 acc),
               .int .w64 (BitVec.ofNat 64 rem),
               .int .w64 0xc0#64,
               .int .w64 0x0001000100010001#64,
               .int .w64 (ptr + BitVec.ofNat 64 cur),
               .int .w64 (BitVec.ofNat 64 c),
               .int .w64 (BitVec.ofNat 64 (8 * c)),
               .int .w64 (swarSumWords bs cur (4 * q)),
               .v128 swarConst128] := by
        refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 21 _ _ rfl _ ?_
        refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
        step_pures
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
        step_pures
        have hsw :
            ((((swarSumWords bs cur (4 * q) >>> 8) &&& 0x00ff00ff00ff00ff#64) +
              (swarSumWords bs cur (4 * q) &&& 0x00ff00ff00ff00ff#64)) *
              0x0001000100010001#64) >>> 48 =
            BitVec.ofNat 64 (countUtf8Chars (readSlice bs cur (32 * q))) := by
          have := swarHorizSum_swarSumWords (bs := bs) (off := cur) (n := 4 * q)
            (by omega) (by omega)
          simpa [swarHorizSum, show 8 * (4 * q) = 32 * q by omega] using this
        have hacc_next :
            BitVec.ofNat 64 acc + BitVec.ofNat 64 (countUtf8Chars (readSlice bs cur (32 * q))) =
            BitVec.ofNat 64 (acc + countUtf8Chars (readSlice bs cur (32 * q))) := by
          simp [BitVec.ofNat_add]
        have hr_mask : BitVec.ofNat 64 c &&& 3#64 = BitVec.ofNat 64 r :=
          bv64_and_3_of_le_192 hc_hi
        rw [hsw, hacc_next, hr_mask, evalCmpPred_ne_nat_iff (a := r) (b := 0) (by omega) (by omega)]
        by_cases hr0 : r = 0
        · simp only [hr0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hrem_next : BitVec.ofNat 64 rem - BitVec.ofNat 64 c =
              BitVec.ofNat 64 (rem - c) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
          have hsplit : countUtf8Chars (readSlice bs cur (8 * rem)) =
              countUtf8Chars (readSlice bs cur (32 * q)) +
              countUtf8Chars (readSlice bs (cur + 8 * c) (8 * (rem - c))) := by
            rw [show 8 * rem = 8 * c + 8 * (rem - c) by omega, countUtf8Chars_readSlice_add,
                show 32 * q = 8 * c by omega]
          rw [hrem_next, bv64_add_ofNat ptr cur (8 * c)]
          exact ih (rem - c) (by omega) (cur + 8 * c)
            (acc + countUtf8Chars (readSlice bs cur (32 * q))) (by omega) (by omega)
        · simp only [hr0, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
          have hr_pos : 1 ≤ r := by omega
          have hrem_eq_c : rem = c := by
            by_cases hlt : rem < 192
            · simp [c, Nat.min_eq_left (by omega : rem ≤ 192)]
            · have hc192 : c = 192 := by simp [c, Nat.min_eq_right (by omega : 192 ≤ rem)]
              have : r = 0 := by dsimp only [r]; rw [hc192]
              omega
          have hsplit : countUtf8Chars (readSlice bs cur (8 * rem)) =
              countUtf8Chars (readSlice bs cur (32 * q)) +
              countUtf8Chars (readSlice bs (cur + 32 * q) (8 * r)) := by
            rw [hrem_eq_c, show 8 * c = 32 * q + 8 * r by omega, countUtf8Chars_readSlice_add]
          exact wp_blk32_to_ret hc_hi hr_pos (by omega) (by dsimp only [q, r] at hsplit ⊢; omega) hret
      -- Block 23: compute `c = min rem 192`, `8 * c`, `32 * q`
      refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 23 _ _ rfl _ ?_
      refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
      step_pures
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
      step_pures
      rw [BitVec.zero_or, evalCmpPred_ult_nat_iff (a := rem) (b := 192) (by omega) (by omega),
          v4_ite_val_w64]
      dsimp only []
      simp only [↓reduceIte]
      have hc_eq : (if decide (rem < 192) = true then BitVec.ofNat 64 rem else 192#64) =
          BitVec.ofNat 64 c := by
        by_cases hlt : rem < 192
        · simp [hlt, c, Nat.min_eq_left (by omega : rem ≤ 192)]
        · simp [hlt, c, Nat.min_eq_right (by omega : 192 ≤ rem)]
      have h8c : BitVec.ofNat 64 c <<< 3 = BitVec.ofNat 64 (8 * c) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
      have h32q : BitVec.ofNat 64 (8 * c) &&& 0x7e0#64 = BitVec.ofNat 64 (32 * q) :=
        bv64_and_7e0_8mul_of_le_192 hc_hi
      rw [hc_eq]
      simp only [dite_true]
      rw [h8c, h32q, evalCmpPred_eq_nat_iff (a := 32 * q) (b := 0) (by omega) (by omega)]
      by_cases hq0 : q = 0
      · -- `q = 0` → Block 20 → Block 21
        have h32q0 : 32 * q = 0 := by omega
        simp only [h32q0, decide_true, ↓reduceIte]
        refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 20 _ _ rfl _ ?_
        refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
        step_pures
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
        step_pures
        rw [show (0#64 : BitVec 64) = swarSumWords bs cur (4 * q) by rw [hq0]; rfl]
        exact hblk21
      · -- `1 ≤ q ≤ 48` → Block 24
        have h32q_nz : ¬(32 * q = 0) := by omega
        have hq_pos : 1 ≤ q := by omega
        simp only [h32q_nz, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 24 _ _ rfl _ ?_
        refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
        step_pures
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
        step_pures
        have hsub20 : BitVec.ofNat 64 (8 * c) - 32#64 = BitVec.ofNat 64 (8 * c - 32) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        rw [hsub20, evalCmpPred_uge_nat_iff (a := 8 * c - 32) (b := 96) (by omega) (by omega)]
        by_cases hq4 : 4 ≤ q
        · -- `4 ≤ q ≤ 48` → Block 26 → Block 27 → Block 28
          have hge96 : 96 ≤ 8 * c - 32 := by omega
          simp only [hge96, decide_true, ↓reduceIte]
          refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 26 _ _ rfl _ ?_
          refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
          step_pures
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
          refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
          step_pures
          have hlsr5 : BitVec.ofNat 64 (8 * c - 32) >>> 5 + 1#64 = BitVec.ofNat 64 q := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
              BitVec.toNat_ofNat]; omega
          let q4 := 4 * (q / 4)
          have hq4_and : BitVec.ofNat 64 q &&& 0x0ffffffffffffffc#64 = BitVec.ofNat 64 q4 :=
            bv64_and_not3_of_le_48 (by omega)
          have hq4_shl5 : BitVec.ofNat 64 q4 <<< 5 = BitVec.ofNat 64 (32 * q4) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]; omega
          rw [hlsr5, hq4_and, hq4_shl5, bv64_add_ofNat ptr cur 64, bv64_add_ofNat ptr cur (32 * q4),
              show cur + 64 = cur + 128 * 0 + 64 by omega]
          have h28_cont : ∀ (v1 v2 : BitVec 128),
              sum2d v1 + sum2d v2 = swarSumWords bs cur (4 * q4) →
              ptsTo ptr dq bs ⊢
                wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 28
                  [.int .w64 (BitVec.ofNat 64 acc),
                   .int .w64 (BitVec.ofNat 64 rem),
                   .int .w64 0xc0#64,
                   .int .w64 0x0001000100010001#64,
                   .int .w64 (ptr + BitVec.ofNat 64 cur),
                   .int .w64 (BitVec.ofNat 64 c),
                   .int .w64 (BitVec.ofNat 64 (8 * c)),
                   .int .w64 (ptr + BitVec.ofNat 64 (cur + 32 * q4)),
                   .int .w64 (BitVec.ofNat 64 (32 * q)),
                   .int .w64 (BitVec.ofNat 64 q),
                   .int .w64 (BitVec.ofNat 64 q4),
                   .v128 swarConst128,
                   .v128 v1, .v128 v2] := by
            intro v1 v2 hsum28
            refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 28 _ _ rfl _ ?_
            step_add2d
            refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
            step_pures
            refine wpOps_cons_addpScalar_erased rfl ?_
            refine wpOps_cons_fmovXFromD_erased rfl ?_
            refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
            refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
            step_pures
            rw [fmov64FromD_simdAddpScalar, sum2d_simdAdd64, BitVec.add_comm (sum2d v2), hsum28,
                evalCmpPred_eq_nat_iff (a := q) (b := q4) (by omega) (by omega)]
            by_cases hq_eq : q = q4
            · simp only [hq_eq, decide_true, ↓reduceIte]
              rw [← hq_eq]; exact hblk21
            · simp only [hq_eq, decide_false, Bool.false_eq_true, ↓reduceIte]
              refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 29 _ _ rfl _ ?_
              refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
              step_pures
              refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
              refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
              step_pures
              rw [bv64_add_ofNat ptr cur (32 * q)]
              exact wp_blk30_loop (bs := bs) (chunkOff := cur) (q := q) (by omega) (by omega)
                (BitVec.ofNat 64 acc) (BitVec.ofNat 64 rem) 0xc0#64 0x0001000100010001#64
                (ptr + BitVec.ofNat 64 cur) (BitVec.ofNat 64 c) (BitVec.ofNat 64 (8 * c))
                hblk21 (q - q4) q4 (by omega) (by omega)
          exact wp_blk27_loop (bs := bs) (chunkOff := cur) (q4 := q4) (by omega) (by omega) (by omega)
            (BitVec.ofNat 64 acc) (BitVec.ofNat 64 rem) 0xc0#64 0x0001000100010001#64
            (ptr + BitVec.ofNat 64 cur) (BitVec.ofNat 64 c) (BitVec.ofNat 64 (8 * c))
            (ptr + BitVec.ofNat 64 (cur + 32 * q4)) (BitVec.ofNat 64 (32 * q))
            (BitVec.ofNat 64 q) (BitVec.ofNat 64 q4) h28_cont
            (q / 4) 0 0#128 0#128 (by omega) (by omega) (by simp)
        · -- `1 ≤ q ≤ 3` → Block 25 → Block 29 → Block 30 → Block 21
          have hlt96 : ¬(96 ≤ 8 * c - 32) := by omega
          simp only [hlt96, decide_false, Bool.false_eq_true, ↓reduceIte]
          refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 25 _ _ rfl _ ?_
          refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
          step_pures
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
          refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
          step_pures
          refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 29 _ _ rfl _ ?_
          refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
          step_pures
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
          refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
          step_pures
          rw [BitVec.zero_or, bv64_add_ofNat ptr cur (32 * q),
              show ptr + BitVec.ofNat 64 cur = ptr + BitVec.ofNat 64 (cur + 32 * 0) by simp,
              show (0#64 : BitVec 64) = swarSumWords bs cur (4 * 0) by rfl]
          exact wp_blk30_loop (bs := bs) (chunkOff := cur) (q := q) (by omega) (by omega)
            (BitVec.ofNat 64 acc) (BitVec.ofNat 64 rem) 0xc0#64 0x0001000100010001#64
            (ptr + BitVec.ofNat 64 cur) (BitVec.ofNat 64 c) (BitVec.ofNat 64 (8 * c))
            hblk21 q 0 hq_pos (by omega)

/-- Suffix unrolled 0–7 bytes (Blocks 8–15, 18, 19) → outer chunk loop (Block 22). -/
private theorem wp_blk8_to_ret {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlen63 : bs.length < 2 ^ 63)
    {p m s : Nat} (hs7 : s < 8) (hm1 : 1 ≤ m) (htot : p + 8 * m + s = bs.length)
    (hret : ptsTo ptr dq bs ⊢ post [.int .w64 (BitVec.ofNat 64 (countUtf8Chars bs))]) :
    ptsTo ptr dq bs ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 8
        [.int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 (countUtf8Chars (bs.take p))),
         .int .w64 (BitVec.ofNat 64 m),
         .int .w64 (BitVec.ofNat 64 s),
         .int .w64 (BitVec.ofNat 64 (8 * m + s)),
         .int .w64 (BitVec.ofNat 64 p)] := by
  have hblk19 :
      ptsTo ptr dq bs ⊢
        wpBlockTerm arm64V4Arch .erased envCtx cfg doCountChars_l2 ab post tailPost onExit 19
          [.int .w64 (BitVec.ofNat 64 (countUtf8Chars (bs.take p))),
           .int .w64 (BitVec.ofNat 64 m),
           .int .w64 (BitVec.ofNat 64 (countUtf8Chars (bs.drop (p + 8 * m)))),
           .int .w64 (ptr + BitVec.ofNat 64 p)] := by
    refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 19 _ _ rfl _ ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
    step_pures
    have hacc_add :
        BitVec.ofNat 64 (countUtf8Chars (bs.drop (p + 8 * m))) +
          BitVec.ofNat 64 (countUtf8Chars (bs.take p)) =
        BitVec.ofNat 64 (countUtf8Chars (bs.drop (p + 8 * m)) + countUtf8Chars (bs.take p)) := by
      simp [BitVec.ofNat_add]
    rw [hacc_add]
    have hsplit3 := countUtf8Chars_split3 (bs := bs) (p := p) (q := p + 8 * m) (by omega)
    rw [show p + 8 * m - p = 8 * m by omega] at hsplit3
    exact wp_blk22_loop hlen63 hret m p
      (countUtf8Chars (bs.drop (p + 8 * m)) + countUtf8Chars (bs.take p)) (by omega) (by omega)
  have hdrop_eq : countUtf8Chars (bs.drop (p + 8 * m)) =
      countUtf8Chars (readSlice bs (p + 8 * m) s) := by
    rw [countUtf8Chars_drop_eq_readSlice, show bs.length - (p + 8 * m) = s by omega]
  -- Block 8
  refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 8 _ _ rfl _ ?_
  refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
  step_pures
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
  step_pures
  rw [evalCmpPred_eq_nat_iff (a := s) (b := 0) (by omega) (by omega)]
  by_cases hs0 : s = 0
  · -- `s = 0` → Block 18 → Block 19
    simp only [hs0, decide_true, ↓reduceIte]
    refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 18 _ _ rfl _ ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
    step_pures
    have hd0 : countUtf8Chars (bs.drop (p + 8 * m)) = 0 := by
      rw [hdrop_eq, hs0, countUtf8Chars_readSlice_zero]
    rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 (countUtf8Chars (bs.drop (p + 8 * m))) by rw [hd0]]
    exact hblk19
  · -- `1 ≤ s ≤ 7` → Block 9
    simp only [hs0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hmask : BitVec.ofNat 64 (8 * m + s) &&& 0x7ffffffffffffff8#64 =
        BitVec.ofNat 64 (8 * m) := by
      apply BitVec.eq_of_toNat_eq
      have hlt : (BitVec.ofNat 64 (8 * m + s)).toNat < 2 ^ 63 := by
        simp only [BitVec.toNat_ofNat]; omega
      rw [and_7ffffffffffffff8_of_lt_2p63 hlt]; simp only [BitVec.toNat_ofNat]; omega
    -- Byte 0 (Block 9)
    refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 9 _ _ rfl _ ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    rw [hmask, bv64_add_ofNat ptr p (8 * m)]
    refine wpOps_load8_ro (off := p + 8 * m) rfl (by omega) ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    step_pures
    have hcond0 := v4_cmn65_not_gt_iff (bs[p + 8 * m]'(by omega))
    dsimp only [] at hcond0
    rw [hcond0, v4_ite_val_w32]
    dsimp only []
    simp only [↓reduceIte, ↓reduceDIte]
    rw [show BitVec.zeroExtend W.w64.bits (if (!isUtf8LeadingByte (bs[p + 8 * m]'(by omega))) = true then 0#32 else 1#32) =
          BitVec.ofNat 64 (countUtf8Chars (readSlice bs (p + 8 * m) 1)) by
          rw [countUtf8Chars_readSlice_one (by omega)]
          cases isUtf8LeadingByte (bs[p + 8 * m]'(by omega)) <;> decide,
        evalCmpPred_eq_nat_iff (a := s) (b := 1) (by omega) (by omega)]
    by_cases hs1 : s = 1
    · simp only [hs1, decide_true, ↓reduceIte]; rw [← hs1, ← hdrop_eq]; exact hblk19
    · simp only [hs1, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- Byte 1 (Block 10)
      refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 10 _ _ rfl _ ?_
      refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
      step_pures
      refine wpOps_load8_ro (off := p + 8 * m + 1)
        (by simp) (by omega) ?_
      refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
      step_pures
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
      step_pures
      have hcond1 := v4_cmn65_not_gt_iff (bs[p + 8 * m + 1]'(by omega))
      dsimp only [] at hcond1
      rw [hcond1, v4_ite_val_w64]; dsimp only []
      simp only [↓reduceIte, v4_select_acc_cmn65]
      rw [countUtf8Chars_readSlice_succ_bv (by omega), show (1 + 1 : Nat) = 2 from rfl,
          evalCmpPred_eq_nat_iff (a := s) (b := 2) (by omega) (by omega)]
      by_cases hs2 : s = 2
      · simp only [hs2, decide_true, ↓reduceIte]; rw [← hs2, ← hdrop_eq]; exact hblk19
      · simp only [hs2, decide_false, Bool.false_eq_true, ↓reduceIte]
        -- Byte 2 (Block 11)
        refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 11 _ _ rfl _ ?_
        refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
        step_pures
        refine wpOps_load8_ro (off := p + 8 * m + 2)
          (by simp) (by omega) ?_
        refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
        step_pures
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
        step_pures
        have hcond2 := v4_cmn65_not_gt_iff (bs[p + 8 * m + 2]'(by omega))
        dsimp only [] at hcond2
        rw [hcond2, v4_ite_val_w64]; dsimp only []
        simp only [↓reduceIte, v4_select_acc_cmn65]
        rw [countUtf8Chars_readSlice_succ_bv (by omega), show (2 + 1 : Nat) = 3 from rfl,
            evalCmpPred_eq_nat_iff (a := s) (b := 3) (by omega) (by omega)]
        by_cases hs3 : s = 3
        · simp only [hs3, decide_true, ↓reduceIte]; rw [← hs3, ← hdrop_eq]; exact hblk19
        · simp only [hs3, decide_false, Bool.false_eq_true, ↓reduceIte]
          -- Byte 3 (Block 12)
          refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 12 _ _ rfl _ ?_
          refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
          step_pures
          refine wpOps_load8_ro (off := p + 8 * m + 3)
            (by simp) (by omega) ?_
          refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
          step_pures
          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
          refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
          step_pures
          have hcond3 := v4_cmn65_not_gt_iff (bs[p + 8 * m + 3]'(by omega))
          dsimp only [] at hcond3
          rw [hcond3, v4_ite_val_w64]; dsimp only []
          simp only [↓reduceIte, v4_select_acc_cmn65]
          rw [countUtf8Chars_readSlice_succ_bv (by omega), show (3 + 1 : Nat) = 4 from rfl,
              evalCmpPred_eq_nat_iff (a := s) (b := 4) (by omega) (by omega)]
          by_cases hs4 : s = 4
          · simp only [hs4, decide_true, ↓reduceIte]; rw [← hs4, ← hdrop_eq]; exact hblk19
          · simp only [hs4, decide_false, Bool.false_eq_true, ↓reduceIte]
            -- Byte 4 (Block 13)
            refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 13 _ _ rfl _ ?_
            refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
            step_pures
            refine wpOps_load8_ro (off := p + 8 * m + 4)
              (by simp) (by omega) ?_
            refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
            step_pures
            refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
            refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
            step_pures
            have hcond4 := v4_cmn65_not_gt_iff (bs[p + 8 * m + 4]'(by omega))
            dsimp only [] at hcond4
            rw [hcond4, v4_ite_val_w64]; dsimp only []
            simp only [↓reduceIte, v4_select_acc_cmn65]
            rw [countUtf8Chars_readSlice_succ_bv (by omega), show (4 + 1 : Nat) = 5 from rfl,
                evalCmpPred_eq_nat_iff (a := s) (b := 5) (by omega) (by omega)]
            by_cases hs5 : s = 5
            · simp only [hs5, decide_true, ↓reduceIte]; rw [← hs5, ← hdrop_eq]; exact hblk19
            · simp only [hs5, decide_false, Bool.false_eq_true, ↓reduceIte]
              -- Byte 5 (Block 14)
              refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 14 _ _ rfl _ ?_
              refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
              step_pures
              refine wpOps_load8_ro (off := p + 8 * m + 5)
                (by simp) (by omega) ?_
              refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
              step_pures
              refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
              refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
              step_pures
              have hcond5 := v4_cmn65_not_gt_iff (bs[p + 8 * m + 5]'(by omega))
              dsimp only [] at hcond5
              rw [hcond5, v4_ite_val_w64]; dsimp only []
              simp only [↓reduceIte, v4_select_acc_cmn65]
              rw [countUtf8Chars_readSlice_succ_bv (by omega), show (5 + 1 : Nat) = 6 from rfl,
                  evalCmpPred_eq_nat_iff (a := s) (b := 6) (by omega) (by omega)]
              by_cases hs6 : s = 6
              · simp only [hs6, decide_true, ↓reduceIte]; rw [← hs6, ← hdrop_eq]; exact hblk19
              · have hs7_eq : s = 7 := by omega
                simp only [hs6, decide_false, Bool.false_eq_true, ↓reduceIte]
                -- Byte 6 (Block 15, `s = 7`) → Block 19
                refine wpBlockTerm_step_erased envCtx cfg doCountChars_l2 ab post tailPost onExit 15 _ _ rfl _ ?_
                refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
                step_pures
                refine wpOps_load8_ro (off := p + 8 * m + 6)
                  (by simp) (by omega) ?_
                refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
                step_pures
                refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
                refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
                step_pures
                have hcond6 := v4_cmn65_not_gt_iff (bs[p + 8 * m + 6]'(by omega))
                dsimp only [] at hcond6
                rw [hcond6, v4_ite_val_w64]; dsimp only []
                simp only [↓reduceIte, v4_select_acc_cmn65]
                rw [countUtf8Chars_readSlice_succ_bv (by omega), show (6 + 1 : Nat) = 7 from rfl,
                    ← hs7_eq, ← hdrop_eq]
                exact hblk19

/-! ## 4. Main Atom Correctness Theorem & `@[fn_spec]` Registration -/

/-- Full functional correctness of `core::str::count::do_count_chars` for arbitrary byte slices
    `bs` (`bs.length < 2 ^ 63`, `ptr.toNat + bs.length ≤ 2 ^ 64`, arbitrary `dq : Dfrac`). -/
theorem do_count_chars_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str5count14do_count_charsAtom.id)
      (CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core3str5count14do_count_charsAtom pl)
      (doCountCharsSpec ptr dq bs) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        ⌜args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          bs.length < 2 ^ 63 ∧ ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗
        ptsTo ptr dq bs
      post := fun _ rets =>
        ⌜rets = [.int .w64 (BitVec.ofNat 64 (Pure.countUtf8Chars bs))]⌝ ∗
        ptsTo ptr dq bs }
  refine abiCallOk_of_v4_noTpidr
    (cc := cc2_1) (stackNeed := 32) (flavor := .sysv) (v4Spec := v4Spec)
    (Nat.le_refl 32)
    (fun rb => by
      change ⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
          bs.length < 2 ^ 63 ∧ ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo ptr dq bs ⊢
        ⌜[Val.int W.w64 rb.x0, Val.int W.w64 rb.x1] =
            [Val.int W.w64 ptr, Val.int W.w64 (BitVec.ofNat 64 bs.length)] ∧
          bs.length < 2 ^ 63 ∧ ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo ptr dq bs
      ipm enter as [pure hpre, hpts]
      rcases hpre with ⟨hx0, hx1, hlen, hbound⟩
      ipm goal split left []
      · ipm goal pure; exact ⟨by simp [hx0, hx1], hlen, hbound⟩
      · ipm goal exact hpts)
    (fun _ rb' => by
      change ⌜[Val.int W.w64 rb'.x0] =
            [Val.int W.w64 (BitVec.ofNat 64 (Pure.countUtf8Chars bs))]⌝ ∗ ptsTo ptr dq bs ⊢
        ⌜rb'.x0 = BitVec.ofNat 64 (Pure.countUtf8Chars bs)⌝ ∗ ptsTo ptr dq bs
      ipm enter as [pure hret, hpts]
      ipm goal split left []
      · ipm goal pure; simpa using hret
      · ipm goal exact hpts)
    (doCountChars_lower_l2 onExit pl
      (CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core3str5count14do_count_charsAtom pl)
      envCtx (Entails.refl _)) ?_
  intro args ab
  have hAlloc : allocaRes doCountChars_l2.allocas ab = emp := rfl
  rw [hAlloc, sepConj_emp]
  dsimp only [v4Spec, wpFnTerm]
  have hEnt : doCountChars_l2.entry = 0 := rfl
  rw [hEnt]
  apply pure_sepConj_elim_left
  rintro ⟨rfl, hlen63, hptr_bnd⟩
  have hret : ptsTo ptr dq bs ⊢
      |==> (emp ∗ ⌜[Val.int W.w64 (BitVec.ofNat 64 (Pure.countUtf8Chars bs))] =
        [Val.int W.w64 (BitVec.ofNat 64 (Pure.countUtf8Chars bs))]⌝ ∗ ptsTo ptr dq bs) := by
    refine Entails.trans ?_ (bupd_intro _)
    rw [emp_sepConj]
    ipm enter as hpts
    ipm goal split left []
    · ipm goal pure; rfl
    · ipm goal exact hpts
  -- Block 0: compute `p = (8 - ptr % 8) % 8`
  refine wpBlockTerm_step_erased envCtx _ doCountChars_l2 ab _ _ _ 0 _ _ rfl _ ?_
  refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
  step_pures
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
  step_pures
  let p := (8 - ptr.toNat % 8) % 8
  have hp7 : p ≤ 7 := by omega
  have hal_eq : (ptr + 7#64) &&& 0xfffffffffffffff8#64 = ptr + BitVec.ofNat 64 p :=
    alignUp8_eq_add ptr
  have hsub_p : (ptr + BitVec.ofNat 64 p) - ptr = BitVec.ofNat 64 p := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rw [hal_eq, hsub_p, evalCmpPred_uge_nat_iff (a := bs.length) (b := p) (by omega) (by omega)]
  by_cases hp_le : p ≤ bs.length
  · -- `p ≤ bs.length` → Block 4
    simp only [hp_le, decide_true, ↓reduceIte]
    have hrem_p : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 p =
        BitVec.ofNat 64 (bs.length - p) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    let m := (bs.length - p) / 8
    let s := (bs.length - p) % 8
    have hlsr3 : BitVec.ofNat 64 (bs.length - p) >>> 3 = BitVec.ofNat 64 m := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
    refine wpBlockTerm_step_erased envCtx _ doCountChars_l2 ab _ _ _ 4 _ _ rfl _ ?_
    refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
    step_pures
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    step_pures
    rw [hrem_p, hlsr3, evalCmpPred_eq_nat_iff (a := m) (b := 0) (by omega) (by omega)]
    by_cases hm0 : m = 0
    · -- `m = 0` (`bs.length < p + 8 ≤ 14`) → Block 1
      simp only [hm0, decide_true, ↓reduceIte]
      exact wp_blk1_to_ret (by omega) hret
    · -- `m ≥ 1` → Block 5
      simp only [hm0, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hm_pos : 1 ≤ m := by omega
      have hand7 : BitVec.ofNat 64 (bs.length - p) &&& 7#64 = BitVec.ofNat 64 s := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and]
        have h7 : (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 := by decide
        rw [h7, Nat.and_two_pow_sub_one_eq_mod]
        simp only [BitVec.toNat_ofNat]; omega
      have htot : p + 8 * m + s = bs.length := by omega
      have hrem_eq : bs.length - p = 8 * m + s := by omega
      refine wpBlockTerm_step_erased envCtx _ doCountChars_l2 ab _ _ _ 5 _ _ rfl _ ?_
      refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
      step_pures
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
      step_pures
      rw [hand7, hrem_eq]
      have hpeq_iff : evalCmpPred .eq .w64 (ptr + BitVec.ofNat 64 p) ptr = decide (p = 0) := by
        simp only [evalCmpPred]
        by_cases hpz : p = 0
        · simp [hpz]
        · simp only [hpz, decide_false, beq_eq_false_iff_ne]
          intro heq
          have hzero : BitVec.ofNat 64 p = 0#64 := by
            have := congrArg (fun z => z - ptr) heq
            rw [hsub_p, BitVec.sub_self] at this
            exact this
          have hnat := congrArg BitVec.toNat hzero
          simp only [BitVec.toNat_ofNat] at hnat; omega
      rw [hpeq_iff]
      by_cases hpz : p = 0
      · -- `p = 0` → Block 8
        simp only [hpz, decide_true, ↓reduceIte]
        have h := wp_blk8_to_ret (envCtx := envCtx) (ab := ab)
          (post := fun rets => |==> (emp ∗ v4Spec.post [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] rets))
          (tailPost := fun rets => |==> (emp ∗ v4Spec.post [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] rets))
          (cfg := { tlsBase := 0#64 }) (onExit := fun out _ => onExit out)
          hlen63 (p := p) (m := m) (s := s) (by omega) hm_pos htot hret
        rw [hpz, List.take_zero, countUtf8Chars_nil] at h
        exact h
      · -- `1 ≤ p ≤ 7` → Block 6 → Block 7 → Block 8
        simp only [hpz, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine wpBlockTerm_step_erased envCtx _ doCountChars_l2 ab _ _ _ 6 _ _ rfl _ ?_
        refine ProofLib.V4.Tactics.wpOps_skipPure_erased (A := arm64V4Arch) ?_
        step_pures
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
        step_pures
        have hneg_p : ptr - (ptr + BitVec.ofNat 64 p) = 0#64 - BitVec.ofNat 64 p := by
          rw [← BitVec.sub_sub, BitVec.sub_self]
        rw [hneg_p, BitVec.zero_or]
        have h := wp_blk7_loop hp7 hp_le
          (BitVec.ofNat 64 m) (BitVec.ofNat 64 s) (BitVec.ofNat 64 (8 * m + s))
          (wp_blk8_to_ret (envCtx := envCtx) (ab := ab)
            (post := fun rets => |==> (emp ∗ v4Spec.post [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] rets))
            (tailPost := fun rets => |==> (emp ∗ v4Spec.post [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] rets))
            (cfg := { tlsBase := 0#64 }) (onExit := fun out _ => onExit out)
            hlen63 (p := p) (m := m) (s := s) (by omega) hm_pos htot hret)
          p 0 (by omega) (by omega)
        rw [List.take_zero, countUtf8Chars_nil, show (BitVec.ofNat 64 0 : BitVec 64) = 0#64 from rfl,
            BitVec.add_zero] at h
        exact h
  · -- `bs.length < p ≤ 7 ≤ 14` → Block 1
    simp only [hp_le, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact wp_blk1_to_ret (by omega) hret

#derive_fn_specs sym "_RNvNtNtCs2kXltWtc1W_4core3str5count14do_count_chars"
  from do_count_chars_atom_ok as do_count_chars_sym_ok

end VerifiedLibraries.RustStd

end
