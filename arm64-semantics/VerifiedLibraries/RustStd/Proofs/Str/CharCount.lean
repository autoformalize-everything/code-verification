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
public import VerifiedLibraries.RustStd.Proofs.Pure.StrSearchPure

import ProofLib.IPM
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.BV.SimdEval
import ProofLib.Solvers
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Str.CharCountV4

/-!
# `core::str` UTF-8 Character Counting (`VerifiedLibraries.RustStd.Proofs.Str.CharCount`)

Verified V4-backed `CallSpec` / `FnSpecAt` contracts for Rust's UTF-8 character counting routines
on slices of length `< 32`:
1. `coreCharCountGeneralSpec`, `coreCharCountGeneral_atom_ok`, and `@[fn_spec]`
   `coreCharCountGeneral_sym_ok` for `core::str::count::char_count_general_case`.
2. `strCharsCountTemplateBytes`, `strCharsCountSpec`, and `strCharsCount_template_atom_ok` for
   the canonical 20-byte `<core::str::iter::Chars as core::iter::Iterator>::count` dispatch stub
   emitted in downstream crates (`sub x1, x1, x0; cmp x1, #0x20; b.hs +8; b char_count_general_case;
   b do_count_chars`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open AtomSep.Pure
open ProofLib.V4
open ProofLib.V4.Shallow
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open ProofLib.V4.Tactics
open VerifiedLibraries.RustStd.StrV4

/-! ## 1. Specifications & Canonical Template Bytes -/

/-- Mangled symbol name for `core::str::count::char_count_general_case`. -/
abbrev charCountGeneralSym : String :=
  "_RNvNtNtCs2kXltWtc1W_4core3str5count23char_count_general_case"

/-- V2 `CallSpec` for `core::str::count::char_count_general_case(ptr, len)` on slices of length `< 32`. -/
@[expose] def coreCharCountGeneralSpec (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : CallSpec :=
  .fn2 (stackNeed := 32)
    (pre := fun p l =>
      ⌜p = ptr ∧ l = BitVec.ofNat 64 bs.length ∧
        ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 32⌝ ∗
      ptsTo ptr dq bs)
    (post := fun _ _ ret =>
      ⌜ret = BitVec.ofNat 64 (Pure.countUtf8Chars bs)⌝ ∗
      ptsTo ptr dq bs)

/-- Canonical 20-byte AArch64 body emitted for `<core::str::iter::Chars as core::iter::Iterator>::count`:
    `sub x1, x1, x0; cmp x1, #0x20; b.hs +8; b char_count_general_case; b do_count_chars`. -/
@[expose] def strCharsCountTemplateBytes : List (BitVec 8) :=
  [0x21#8, 0x00#8, 0x00#8, 0xcb#8,
   0x3f#8, 0x80#8, 0x00#8, 0xf1#8,
   0x42#8, 0x00#8, 0x00#8, 0x54#8,
   0x00#8, 0x00#8, 0x00#8, 0x14#8,
   0x00#8, 0x00#8, 0x00#8, 0x14#8]

/-- V2 `CallSpec` for `<core::str::iter::Chars as core::iter::Iterator>::count(startPtr, endPtr)`
    on slices of length `< 32`. -/
@[expose] def strCharsCountSpec (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : CallSpec :=
  .fn2 (stackNeed := 32)
    (pre := fun pStart pEnd =>
      ⌜pStart = ptr ∧ pEnd = ptr + BitVec.ofNat 64 bs.length ∧
        ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 32⌝ ∗
      ptsTo ptr dq bs)
    (post := fun _ _ ret =>
      ⌜ret = BitVec.ofNat 64 (Pure.countUtf8Chars bs)⌝ ∗
      ptsTo ptr dq bs)

/-! ## 2. Private V4 SIMD, Stepping, & Loop Helpers for `char_count_general_case` -/

private theorem forall_byte8 {p : BitVec 8 → Prop} [DecidablePred p]
    (h : (List.range 16).all (fun hi =>
      (List.range 16).all (fun lo => decide (p (BitVec.ofNat 8 (16 * hi + lo))))) = true) :
    ∀ b : BitVec 8, p b := by
  intro b
  have hhi : b.toNat / 16 ∈ List.range 16 := List.mem_range.mpr (by have := b.isLt; omega)
  have hlo : b.toNat % 16 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp h (b.toNat / 16) hhi
  have h2 := List.all_eq_true.mp h1 (b.toNat % 16) hlo
  have hp : p (BitVec.ofNat 8 (16 * (b.toNat / 16) + b.toNat % 16)) := of_decide_eq_true h2
  have heq : BitVec.ofNat 8 (16 * (b.toNat / 16) + b.toNat % 16) = b := by
    apply BitVec.eq_of_toNat_eq
    have := b.isLt
    rw [BitVec.toNat_ofNat]
    omega
  rwa [heq] at hp

private theorem wpOps_cons_simd_eval_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {outs : List Val}
    (hGe : 0x100 ≤ id)
    (hTab : arm64RawTable id = some (eff, timing, retTys))
    (hEval : arm64RawSimdEval id (envGetList env argVars) = some outs)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (outs.reverse ++ env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw id argVars :: rest) env k := by
  refine wpOps_cons_isaRaw_erased hTab ?_
  intro outs' hRel _
  have hEq := arm64RawRel_simd_eq_of_eval cfg hGe hRel hEval
  subst hEq
  exact hRest

private theorem wpOps_cons_addpScalar_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {v : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {vn : BitVec 128}
    (hIns : envGetList env [v] = [.v128 vn])
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
      (.v128 ((vn.extractLsb' 0 64 + vn.extractLsb' 64 64).zeroExtend 128) :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw 2144 [v] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) rfl ?_
  intro outs hRel _
  have hId : (2144 : RawId) = SimdRawKey.addpScalar.toRawId := by decide
  rw [hId, arm64RawRel_addpScalar] at hRel
  rcases hRel with ⟨vn', hEq, rfl⟩
  rw [hIns] at hEq
  cases hEq
  exact hRest

private theorem wpOps_cons_threeSame2_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {id : RawId} {eff : RawEffect} {timing : RawTiming}
    {q u : Bool} {size : BitVec 2} {opcode : BitVec 5}
    {v1 v2 : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {vn vm res : BitVec 128}
    (hId : id = (SimdRawKey.threeSame q u size opcode).toRawId)
    (hTab : arm64RawTable id = some (eff, timing, [.v128]))
    (hNoRd : simdThreeSameReadsRd u size opcode = false)
    (hNotBsl : (opcode == 0b00101#5) = false)
    (hIns : envGetList env [v1, v2] = [.v128 vn, .v128 vm])
    (hEval : evalSimdThreeSameVal q u size opcode 0#128 vn vm = some res)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 res :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw id [v1, v2] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased hTab ?_
  intro outs hRel _
  rw [hId, arm64RawRel_threeSame] at hRel
  rcases hRel with ⟨_, hBody⟩
  simp only [hNoRd, hNotBsl, Bool.false_eq_true, ↓reduceIte] at hBody
  rcases hBody with ⟨vn', vm', res', hEq, hEv, rfl⟩
  rw [hIns] at hEq
  cases hEq
  rw [hEval] at hEv
  cases Option.some.inj hEv
  exact hRest

private theorem wpOps_cons_immShift1_erased {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {id : RawId} {eff : RawEffect} {timing : RawTiming}
    {q op : Bool} {immh : BitVec 4} {immb : BitVec 3} {opc : BitVec 5}
    {v1 : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {vn res : BitVec 128}
    (hId : id = (SimdRawKey.immShift q op immh immb opc).toRawId)
    (hTab : arm64RawTable id = some (eff, timing, [.v128]))
    (hNoRd : simdImmShiftReadsRd q op opc = false)
    (hIns : envGetList env [v1] = [.v128 vn])
    (hEval : evalSimdImmShiftVal q op immh immb opc 0#128 vn = some res)
    (hRest : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 res :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.isaRaw id [v1] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased hTab ?_
  intro outs hRel _
  rw [hId, arm64RawRel_immShift] at hRel
  rcases hRel with ⟨_, hBody⟩
  simp only [hNoRd, Bool.false_eq_true, ↓reduceIte] at hBody
  rcases hBody with ⟨vn', res', hEq, hEv, rfl⟩
  rw [hIns] at hEq
  cases hEq
  rw [hEval] at hEv
  cases Option.some.inj hEv
  exact hRest

/-- Sum of the two 64-bit lanes of a 128-bit NEON vector. -/
private def sum2d (v : BitVec 128) : BitVec 64 :=
  lane64 v 0 + lane64 v 1

private theorem evalSimdThreeSameVal_add_2d_eq (a b : BitVec 128) :
    evalSimdThreeSameVal true false 3#2 16#5 0#128 a b = some (simdAdd64 a b) := by
  have h1 : evalSimdThreeSameVal true false 3#2 16#5 0#128 a b =
      some (zipSimdLanes true 64 a b (fun x y => x + y)) := by
    simp [evalSimdThreeSameVal]
  rw [h1]
  congr 1
  rw [AtomSep.zipSimdLanes_true_64]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons,
    List.foldl_nil, Nat.zero_mul, Nat.one_mul, BitVec.zero_or, BitVec.ushiftRight_zero,
    BitVec.shiftLeft_zero]
  unfold simdAdd64 simdMap2_64 ofFn64 lane64
  bv_solve

private theorem evalSimdThreeSameVal_and_16b_eq (a b : BitVec 128) :
    evalSimdThreeSameVal true false 0#2 3#5 0#128 a b = some (a &&& b) := by
  simp [evalSimdThreeSameVal]

private theorem sum2d_simdAdd64_local (a b : BitVec 128) :
    sum2d (simdAdd64 a b) = sum2d a + sum2d b := by
  unfold sum2d
  rw [AtomSep.Pure.lane64_simdAdd64 a b (by omega), AtomSep.Pure.lane64_simdAdd64 a b (by omega)]
  ac_rfl

private theorem extractLsb_add_eq_sum2d (v : BitVec 128) :
    ((v.extractLsb' 0 64 + v.extractLsb' 64 64).zeroExtend 128).truncate 64 = sum2d v := by
  unfold sum2d lane64
  bv_solve

/-- Extract bit `0` of each 64-bit lane after `cmgt.8b #0xbf`, 3x `ushll`/`ushll2`, and `and #1`. -/
private def cmgt8bLead (w : BitVec 64) : BitVec 128 :=
  Arm64.zipSimdLanes false 8 (w.zeroExtend 128) 0xbfbfbfbfbfbfbfbf#128
    (fun a b =>
      if BitVec.ult (b ^^^ (1#128 <<< 7)) (a ^^^ (1#128 <<< 7))
      then ((1#128 <<< 8) - 1#128) else 0#128)

private theorem evalSimdThreeSameVal_cmgt8b_bf (w : BitVec 64) :
    evalSimdThreeSameVal false false 0#2 6#5 0#128 (w.zeroExtend 128) 0xbfbfbfbfbfbfbfbf#128 =
      some (cmgt8bLead w) := by
  simp [evalSimdThreeSameVal, cmgt8bLead]

private def ushllVal (q : Bool) (immh : BitVec 4) (vn : BitVec 128) : BitVec 128 :=
  (evalSimdImmShiftVal q true immh 0#3 20#5 0#128 vn).getD 0#128

private theorem evalSimdImmShiftVal_ushll_some (q : Bool) (immh : BitVec 4) (vn : BitVec 128)
    (h : immh = 1#4 ∨ immh = 2#4 ∨ immh = 4#4) :
    evalSimdImmShiftVal q true immh 0#3 20#5 0#128 vn = some (ushllVal q immh vn) := by
  rcases h with rfl | rfl | rfl <;> simp [ushllVal, evalSimdImmShiftVal]

private theorem lane8_cmgt8bLead (w : BitVec 64) (i : Nat) (hi : i < 8) :
    lane8 (cmgt8bLead w) i =
      if Pure.isUtf8LeadByte (w.extractLsb' (8 * i) 8) then 0xff#8 else 0x00#8 := by
  have hbyte : ∀ (x : BitVec 8),
      (if BitVec.ult (((0xbf#8 : BitVec 8).zeroExtend 128) ^^^ (1#128 <<< 7))
           ((x.zeroExtend 128) ^^^ (1#128 <<< 7))
       then (1#128 <<< 8) - 1#128 else 0#128).truncate 8 =
      if Pure.isUtf8LeadByte x then 0xff#8 else 0x00#8 :=
    forall_byte8 (by decide)
  have hstep : ∀ (f : BitVec 128 → BitVec 128 → BitVec 128) (vn vm : BitVec 128) (j : Nat),
      j < 8 →
      lane8 (Arm64.zipSimdLanes false 8 vn vm f) j =
        (f ((lane8 vn j).zeroExtend 128) ((lane8 vm j).zeroExtend 128)).truncate 8 := by
    intro f vn vm j hj
    rw [AtomSep.zipSimdLanes_false_8]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons,
      List.foldl_nil]
    apply BitVec.eq_of_getLsbD_eq
    intro b hb
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    have hmask : ∀ (v : BitVec 128) (k : Nat),
        (v >>> (k * 8)) &&& 0xff#128 = (lane8 v k).zeroExtend 128 := by
      intro v k
      apply BitVec.eq_of_getLsbD_eq
      intro m hm
      have hff : (0xff#128 : BitVec 128).getLsbD m = decide (m < 8) := by
        have h : ∀ idx : Fin 128, (0xff#128 : BitVec 128).getLsbD idx.val = decide (idx.val < 8) := by
          decide +kernel
        exact h ⟨m, hm⟩
      simp only [lane8, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
        BitVec.zeroExtend_eq_setWidth, hff]
      by_cases hm8 : m < 8 <;> simp [hm8, hm]
    have hbit8 : ∀ (x : BitVec 128) (k : Nat),
        (((x &&& 0xff#128) <<< (k * 8)).getLsbD (j * 8 + b)) =
          (decide (j = k) && x.getLsbD b) := by
      intro x k
      have hlt : j * 8 + b < 128 := by omega
      simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, hlt, decide_true, Bool.true_and]
      by_cases hge : k * 8 ≤ j * 8 + b
      · have hff : (0xff#128 : BitVec 128).getLsbD (j * 8 + b - k * 8) =
            decide (j * 8 + b - k * 8 < 8) := by
          have h : ∀ idx : Fin 128, (0xff#128 : BitVec 128).getLsbD idx.val = decide (idx.val < 8) := by
            decide +kernel
          exact h ⟨j * 8 + b - k * 8, by omega⟩
        rw [hff]
        by_cases hjk : j = k
        · subst hjk; have hsub : j * 8 + b - j * 8 = b := by omega
          simp [hge, hsub, hb]
        · have hnot8 : ¬(j * 8 + b - k * 8 < 8) := by omega
          simp [hjk, hnot8]
      · have hne : j ≠ k := by omega
        simp [hge, hne]
    simp only [lane8, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
      BitVec.zero_or, BitVec.truncate_eq_setWidth, hb, decide_true, Bool.true_and, hbit8, hmask]
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [cmgt8bLead, hstep _ _ _ i hi]
  have hbf : lane8 (0xbfbfbfbfbfbfbfbf#128 : BitVec 128) i = 0xbf#8 := by
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hw : lane8 (w.zeroExtend 128) i = w.extractLsb' (8 * i) 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hmul : i * 8 = 8 * i := Nat.mul_comm _ _
    simp [lane8, hk, hmul, show 8 * i + k < 128 by omega]
  rw [hbf, hw, hbyte]

private theorem lane64_and_ones_local (v : BitVec 128) (i : Nat) (hi : i < 2) :
    lane64 (v &&& 0x00000000000000010000000000000001#128) i = lane64 v i &&& 1#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  match i, hi with
  | 0, _ =>
    have hbit : (0x00000000000000010000000000000001#128 : BitVec 128).getLsbD k = (1#64 : BitVec 64).getLsbD k := by
      have h : ∀ j : Fin 64,
          (0x00000000000000010000000000000001#128 : BitVec 128).getLsbD j.val =
          (1#64 : BitVec 64).getLsbD j.val := by decide +kernel
      exact h ⟨k, hk⟩
    simp only [lane64, Nat.zero_mul, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      Nat.zero_add, BitVec.getLsbD_and, hk, decide_true, Bool.true_and, hbit]
  | 1, _ =>
    have hbit : (0x00000000000000010000000000000001#128 : BitVec 128).getLsbD (64 + k) = (1#64 : BitVec 64).getLsbD k := by
      have h : ∀ j : Fin 64,
          (0x00000000000000010000000000000001#128 : BitVec 128).getLsbD (64 + j.val) =
          (1#64 : BitVec 64).getLsbD j.val := by decide +kernel
      exact h ⟨k, hk⟩
    simp only [lane64, Nat.one_mul, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_and, hk, decide_true, Bool.true_and, hbit]

private theorem lane64_ushll_2d_0 (q : Bool) (vn : BitVec 128) (i : Nat) (hi : i < 2) :
    lane64 (ushllVal q 4#4 vn) i = (lane32 vn (i + if q then 2 else 0)).zeroExtend 64 := by
  have hdef : ushllVal q 4#4 vn =
      let half := if q then vn.extractLsb' 64 64 else vn.setWidth 64
      (List.range' 0 2).foldl
        (fun acc j => acc ||| ((half.setWidth 128 >>> (j * 32) &&& 0xffffffff#128) <<< (j * 64)))
        0#128 := by
    cases q <;> simp [ushllVal, evalSimdImmShiftVal]
  rw [hdef]
  cases q <;> (match i, hi with
  | 0, _ | 1, _ =>
    dsimp only [lane64, lane32, List.range', List.foldl_cons, List.foldl_nil]
    bv_solve)

private theorem lane32_ushll_4s_0 (q : Bool) (vn : BitVec 128) (i : Nat) (hi : i < 4) :
    lane32 (ushllVal q 2#4 vn) i = (lane16 vn (i + if q then 4 else 0)).zeroExtend 32 := by
  have hdef : ushllVal q 2#4 vn =
      let half := if q then vn.extractLsb' 64 64 else vn.setWidth 64
      (List.range' 0 4).foldl
        (fun acc j => acc ||| ((half.setWidth 128 >>> (j * 16) &&& 0xffff#128) <<< (j * 32)))
        0#128 := by
    cases q <;> simp [ushllVal, evalSimdImmShiftVal]
  rw [hdef]
  dsimp only [List.range', List.foldl_cons, List.foldl_nil]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hff : ∀ m < 128, (0xffff#128 : BitVec 128).getLsbD m = decide (m < 16) := by
    intro m hm
    have h : ∀ idx : Fin 128, (0xffff#128 : BitVec 128).getLsbD idx.val = decide (idx.val < 16) := by
      decide +kernel
    exact h ⟨m, hm⟩
  have hbit : ∀ (j : Nat), j < 4 →
      ((( (if q then vn.extractLsb' 64 64 else vn.setWidth 64).setWidth 128 >>> (j * 16) &&& 0xffff#128)
          <<< (j * 32)).getLsbD (i * 32 + k)) =
        (decide (i = j) && decide (k < 16) && vn.getLsbD ((i + if q then 4 else 0) * 16 + k)) := by
    intro j hj
    have hlt : i * 32 + k < 128 := by omega
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      hlt, decide_true, Bool.true_and]
    by_cases hge : j * 32 ≤ i * 32 + k
    · rw [hff (i * 32 + k - j * 32) (by omega)]
      by_cases hij : i = j
      · subst hij
        have hsub : i * 32 + k - i * 32 = k := by omega
        by_cases hk16 : k < 16
        · cases q <;>
          · simp only [hsub, hk16, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
              BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
            have h1 : i * 16 + k < 64 := by omega
            have h2 : i * 16 + k < 128 := by omega
            have h3 : 64 + (i * 16 + k) = (i + 4) * 16 + k := by omega
            simp [h1, h2, h3]
        · simp [hsub, hk16]
      · have hnot16 : ¬(i * 32 + k - j * 32 < 16) := by omega
        simp [hij, hnot16]
    · have hne : i ≠ j := by omega
      simp [hge, hne]
  simp only [lane32, lane16, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.zero_or, BitVec.zeroExtend_eq_setWidth, hk, decide_true,
    Bool.true_and, hbit 0 (by omega), hbit 1 (by omega), hbit 2 (by omega), hbit 3 (by omega)]
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;>
    (by_cases hk16 : k < 16 <;> simp [hk16])

private theorem lane16_ushll_8h_0 (vn : BitVec 128) (i : Nat) (hi : i < 8) :
    lane16 (ushllVal false 1#4 vn) i = (lane8 vn i).zeroExtend 16 := by
  have hdef : ushllVal false 1#4 vn =
      (List.range' 0 8).foldl
        (fun acc j => acc ||| (((vn.setWidth 64).setWidth 128 >>> (j * 8) &&& 0xff#128) <<< (j * 16)))
        0#128 := by
    simp [ushllVal, evalSimdImmShiftVal]
  rw [hdef]
  dsimp only [List.range', List.foldl_cons, List.foldl_nil]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hff : ∀ m < 128, (0xff#128 : BitVec 128).getLsbD m = decide (m < 8) := by
    intro m hm
    have h : ∀ idx : Fin 128, (0xff#128 : BitVec 128).getLsbD idx.val = decide (idx.val < 8) := by
      decide +kernel
    exact h ⟨m, hm⟩
  have hbit : ∀ (j : Nat), j < 8 →
      ((((vn.setWidth 64).setWidth 128 >>> (j * 8) &&& 0xff#128) <<< (j * 16)).getLsbD (i * 16 + k)) =
        (decide (i = j) && decide (k < 8) && vn.getLsbD (i * 8 + k)) := by
    intro j hj
    have hlt : i * 16 + k < 128 := by omega
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      hlt, decide_true, Bool.true_and]
    by_cases hge : j * 16 ≤ i * 16 + k
    · rw [hff (i * 16 + k - j * 16) (by omega)]
      by_cases hij : i = j
      · subst hij
        have hsub : i * 16 + k - i * 16 = k := by omega
        by_cases hk8 : k < 8
        · simp only [hsub, hk8, decide_true, Bool.true_and, BitVec.getLsbD_setWidth]
          have h1 : i * 8 + k < 64 := by omega
          have h2 : i * 8 + k < 128 := by omega
          simp [h1, h2]
        · simp [hsub, hk8]
      · have hnot8 : ¬(i * 16 + k - j * 16 < 8) := by omega
        simp [hij, hnot8]
    · have hne : i ≠ j := by omega
      simp [hge, hne]
  simp only [lane16, lane8, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_or, BitVec.zero_or, BitVec.zeroExtend_eq_setWidth, hk, decide_true,
    Bool.true_and, hbit 0 (by omega), hbit 1 (by omega), hbit 2 (by omega), hbit 3 (by omega),
    hbit 4 (by omega), hbit 5 (by omega), hbit 6 (by omega), hbit 7 (by omega)]
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (by_cases hk8 : k < 8 <;> simp [hk8])

private theorem simd8_lead_step_sum_v4 (w : BitVec 64) :
    let v5 : BitVec 128 := 0x00000000000000010000000000000001#128
    let t17 := cmgt8bLead w
    let t18 := ushllVal false 1#4 t17
    let t19 := ushllVal true 2#4 t18
    let t20 := ushllVal false 2#4 t18
    let t21 := ushllVal true 4#4 t19
    let t22 := ushllVal false 4#4 t20
    let t23 := ushllVal true 4#4 t20
    let t24 := ushllVal false 4#4 t19
    sum2d (t21 &&& v5) + sum2d (t22 &&& v5) + sum2d (t23 &&& v5) + sum2d (t24 &&& v5) =
      BitVec.ofNat 64 (Pure.countUtf8Chars (leBytes64 w)) := by
  have hofNat_ite : ∀ b : Bool, BitVec.ofNat 64 (if b then 1 else 0) = if b then 1#64 else 0#64 := by
    intro b; cases b <;> rfl
  have hcnt : BitVec.ofNat 64 (Pure.countUtf8Chars (leBytes64 w)) =
      (if Pure.isUtf8LeadByte (w.extractLsb' 0 8) then 1#64 else 0#64) +
      (if Pure.isUtf8LeadByte (w.extractLsb' 8 8) then 1#64 else 0#64) +
      (if Pure.isUtf8LeadByte (w.extractLsb' 16 8) then 1#64 else 0#64) +
      (if Pure.isUtf8LeadByte (w.extractLsb' 24 8) then 1#64 else 0#64) +
      (if Pure.isUtf8LeadByte (w.extractLsb' 32 8) then 1#64 else 0#64) +
      (if Pure.isUtf8LeadByte (w.extractLsb' 40 8) then 1#64 else 0#64) +
      (if Pure.isUtf8LeadByte (w.extractLsb' 48 8) then 1#64 else 0#64) +
      (if Pure.isUtf8LeadByte (w.extractLsb' 56 8) then 1#64 else 0#64) := by
    simp only [leBytes64, Pure.countUtf8Chars_cons, Pure.countUtf8Chars_nil, Nat.add_zero,
      BitVec.ofNat_add, hofNat_ite, BitVec.add_assoc]
  rw [hcnt]
  dsimp only [sum2d]
  simp only [lane64_and_ones_local _ 0 (by omega), lane64_and_ones_local _ 1 (by omega)]
  rw [lane64_ushll_2d_0 true _ 0 (by omega), lane64_ushll_2d_0 true _ 1 (by omega),
      lane64_ushll_2d_0 false _ 0 (by omega), lane64_ushll_2d_0 false _ 1 (by omega),
      lane64_ushll_2d_0 true _ 0 (by omega), lane64_ushll_2d_0 true _ 1 (by omega),
      lane64_ushll_2d_0 false _ 0 (by omega), lane64_ushll_2d_0 false _ 1 (by omega)]
  simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.reduceAdd]
  rw [lane32_ushll_4s_0 true _ 2 (by omega), lane32_ushll_4s_0 true _ 3 (by omega),
      lane32_ushll_4s_0 false _ 0 (by omega), lane32_ushll_4s_0 false _ 1 (by omega),
      lane32_ushll_4s_0 false _ 2 (by omega), lane32_ushll_4s_0 false _ 3 (by omega),
      lane32_ushll_4s_0 true _ 0 (by omega), lane32_ushll_4s_0 true _ 1 (by omega)]
  simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero, Nat.reduceAdd]
  rw [lane16_ushll_8h_0 _ 6 (by omega), lane16_ushll_8h_0 _ 7 (by omega),
      lane16_ushll_8h_0 _ 0 (by omega), lane16_ushll_8h_0 _ 1 (by omega),
      lane16_ushll_8h_0 _ 2 (by omega), lane16_ushll_8h_0 _ 3 (by omega),
      lane16_ushll_8h_0 _ 4 (by omega), lane16_ushll_8h_0 _ 5 (by omega)]
  rw [lane8_cmgt8bLead w 6 (by omega), lane8_cmgt8bLead w 7 (by omega),
      lane8_cmgt8bLead w 0 (by omega), lane8_cmgt8bLead w 1 (by omega),
      lane8_cmgt8bLead w 2 (by omega), lane8_cmgt8bLead w 3 (by omega),
      lane8_cmgt8bLead w 4 (by omega), lane8_cmgt8bLead w 5 (by omega)]
  have h1 : ∀ b : BitVec 8,
      ((if Pure.isUtf8LeadByte b then 0xff#8 else 0x00#8).zeroExtend 16 |>.zeroExtend 32 |>.zeroExtend 64) &&& 1#64 =
        if Pure.isUtf8LeadByte b then 1#64 else 0#64 := by
    intro b; cases Pure.isUtf8LeadByte b <;> rfl
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul, h1]
  ac_rfl

private theorem v4_cmn65_not_gt_iff (b : BitVec 8) :
    let x := b.signExtend W.w32.bits
    let s := x + 0x41#32
    let n := evalCmpPred .slt .w32 s 0#32
    let v := evalOvfPred .addS .w32 x 0x41#32
    let nz := evalCmpPred .ne .w32 s 0#32
    (!(nz && !(n != v))) = !Pure.isUtf8LeadByte b := by
  revert b
  exact forall_byte8 (by decide)

local macro "step_pures" : tactic =>
  `(tactic| simp only [evalPureOps_step, evalPureOps_nil, evalCorePureOp, envGetList, envGet,
    argAt, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, Option.getD_some, Val.asInt, Val.as64, Val.asBool,
    Val.ty, beq_self_eq_true, ↓reduceIte, ↓reduceDIte, evalBinOp])

local macro "step_env" : tactic =>
  `(tactic| simp only [envGetList, envGet, List.map_cons, List.map_nil,
    List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, Val.asBool])

/-- Scalar tail loop (`blk 11 → blk 12 → ret`) of `charCountGeneral_l2`. -/
private theorem coreCharCountGeneral_scalar_loop_v4
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (dq : Dfrac) :
    ∀ (remBs : List (BitVec 8)) (curPtr acc : BitVec 64),
      0 < remBs.length →
      curPtr.toNat + remBs.length ≤ 2 ^ 64 →
      remBs.length < 32 →
      (ptsTo curPtr dq remBs ∗
        (ptsTo curPtr dq remBs -∗
          post [.int .w64 (acc + BitVec.ofNat 64 (Pure.countUtf8Chars remBs))])) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg charCountGeneral_l2 ab post tailPost onExit 11
        [.int .w64 acc, .int .w64 curPtr, .int .w64 (BitVec.ofNat 64 remBs.length)] := by
  intro remBs
  induction remBs with
  | nil => intro _ _ hpos; simp at hpos
  | cons b tl ih =>
    intro curPtr acc _ hbound hlen
    have hsplit : ptsTo curPtr dq (b :: tl) =
        ptsTo curPtr dq [b] ∗ ptsTo (curPtr + 1#64) dq tl := by
      have h1 := AtomSep.ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [b]) (bs2 := tl)
        (by simp only [List.length_cons, List.length_nil] at hbound ⊢; omega)
      simpa using h1
    wp_erased_enter
    wp_erased_pure
    rw [hsplit]
    let stB := memStateSingleImmut dq curPtr [b]
    refine Entails.trans (by rw [memStateSingleImmut_interp_eq]; sep_perm :
        (ptsTo curPtr dq [b] ∗ ptsTo (curPtr + 1#64) dq tl) ∗ _ ⊢
        Shallow.interp (L := arm64V4Arch.logic) stB ∗ (ptsTo (curPtr + 1#64) dq tl ∗ _)) ?_
    refine wpOps_cons_load_shallow_off_erased (st := stB) (oid := 0) (off := 0)
      rfl (by simp only [Extent.NoWrap, List.length_cons, List.length_nil] at hbound ⊢; omega)
      (memStateSingleImmut_wellSized dq curPtr [b]) (by simp [envGet]) (by simp [MemW.bytes]) ?_
    rw [loadVal_w8_eq (b := b) (by simp [stB, MemState.readSlice, memStateSingleImmut, memStateOfEntries, MemW.bytes])]
    rw [memStateSingleImmut_interp_eq]
    wp_erased_steps
    have hcond : (!(evalCmpPred .ne .w32 (b.signExtend W.w32.bits + 0x41#32) 0#32 &&
        !(evalCmpPred .slt .w32 (b.signExtend W.w32.bits + 0x41#32) 0#32 !=
          evalOvfPred .addS .w32 (b.signExtend W.w32.bits) 0x41#32))) = !Pure.isUtf8LeadByte b :=
      v4_cmn65_not_gt_iff b
    simp only [evalCmpPred] at hcond
    rw [hcond]
    have hsel_val :
        (if (!Pure.isUtf8LeadByte b) then acc else acc + 1#64) =
          acc + BitVec.ofNat 64 (if Pure.isUtf8LeadByte b then 1 else 0) := by
      cases Pure.isUtf8LeadByte b <;> simp
    simp only [hsel_val]
    have hcnt_step :
        acc + BitVec.ofNat 64 (if Pure.isUtf8LeadByte b then 1 else 0) +
          BitVec.ofNat 64 (Pure.countUtf8Chars tl) =
        acc + BitVec.ofNat 64 (Pure.countUtf8Chars (b :: tl)) := by
      rw [Pure.countUtf8Chars_cons, BitVec.ofNat_add, BitVec.add_assoc]
    by_cases htl : tl.length = 0
    · -- Exit to blk 12: tl = []
      have htl_nil : tl = [] := List.eq_nil_of_length_eq_zero htl
      subst htl_nil
      simp only [List.length_cons, List.length_nil, Nat.zero_add]
      have hbr_false : (BitVec.ofNat 64 1 != 1#64) = false := by decide
      rw [hbr_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_erased_steps
      rw [BitVec.zero_or]
      have hcnt1 : acc + BitVec.ofNat 64 (if Pure.isUtf8LeadByte b then 1 else 0) =
          acc + BitVec.ofNat 64 (Pure.countUtf8Chars [b]) := by
        rw [Pure.countUtf8Chars_cons, Pure.countUtf8Chars_nil, Nat.add_zero]
      rw [hcnt1]
      ipm enter as [hb, [htl0, hK]]
      ipm goal apply hyp hK
      rw [hsplit]
      ipm frame!
    · -- Continue loop: tl.length > 0
      have htl_pos : 0 < tl.length := by omega
      have hbr_true : (BitVec.ofNat 64 (b :: tl).length != 1#64) = true := by
        simp only [List.length_cons, bne_iff_ne]
        intro heq
        have hnat := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at hnat
        simp only [List.length_cons] at hlen
        omega
      rw [hbr_true]
      simp only [↓reduceIte]
      have hrem_eq : BitVec.ofNat 64 (b :: tl).length - 1#64 = BitVec.ofNat 64 tl.length := by
        simp only [List.length_cons]; bv_solve
      rw [hrem_eq]
      refine Entails.trans ?_
        (ih (curPtr + 1#64) (acc + BitVec.ofNat 64 (if Pure.isUtf8LeadByte b then 1 else 0))
          htl_pos (by simp only [List.length_cons] at hbound; bv_solve)
          (by simp only [List.length_cons] at hlen; omega))
      ipm enter as [hb, [htlPts, hK]]
      ipm frame!
      ipm intro htl'
      rw [hcnt_step]
      ipm goal apply hyp hK
      ipm frame!

/-- 8-byte NEON loop (`blk 8 → blk 9 → blk 10/12`) of `charCountGeneral_l2`. -/
private theorem coreCharCountGeneral_simd8_loop_v4
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hbound : ptr.toNat + bs.length ≤ 2 ^ 64)
    (hlen32 : bs.length < 32) :
    ∀ (k : Nat) (done : Nat) (curPtr remNeg : BitVec 64) (v0 v1 v3 v4 : BitVec 128),
      0 < k →
      done + 8 * k = (bs.length / 8) * 8 →
      curPtr = ptr + BitVec.ofNat 64 done →
      remNeg = 0#64 - BitVec.ofNat 64 (8 * k) →
      sum2d v0 + sum2d v1 + sum2d v3 + sum2d v4 =
        BitVec.ofNat 64 (Pure.countUtf8Chars (bs.take done)) →
      (ptsTo ptr dq bs ∗
        (ptsTo ptr dq bs -∗ post [.int .w64 (BitVec.ofNat 64 (Pure.countUtf8Chars bs))])) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx cfg charCountGeneral_l2 ab post tailPost onExit 8
        [.int .w64 ptr,
         .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 remNeg,
         .int .w64 (BitVec.ofNat 64 ((bs.length / 8) * 8)),
         .int .w64 curPtr,
         .v128 v0, .v128 v1,
         .v128 0xbfbfbfbfbfbfbfbf#128,
         .v128 v3, .v128 v4,
         .v128 0x00000000000000010000000000000001#128] := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _ _ hpos; omega
  | succ k' ih =>
    intro done curPtr remNeg v0 v1 v3 v4 _ hsum hcur hrem hinv
    subst hcur hrem
    have hdone_le : done + 8 ≤ bs.length := by omega
    wp_erased_enter
    wp_erased_pure
    -- Load 8 bytes at `ptr + done` via Shallow `MemState`
    let stBs := memStateSingleImmut dq ptr bs
    have hStBs : (ptsTo ptr dq bs ∗
        (ptsTo ptr dq bs -∗ post [.int .w64 (BitVec.ofNat 64 (Pure.countUtf8Chars bs))])) =
        Shallow.interp (L := arm64V4Arch.logic) stBs ∗
          (ptsTo ptr dq bs -∗ post [.int .w64 (BitVec.ofNat 64 (Pure.countUtf8Chars bs))]) := by
      rw [memStateSingleImmut_interp_eq]
    rw [hStBs]
    refine wpOps_cons_load_shallow_off_erased (st := stBs) (oid := 0) (off := done)
      rfl hbound (memStateSingleImmut_wellSized dq ptr bs) (by simp) (by simp [MemW.bytes]; omega) ?_
    let w := word64OfBytesLE (AtomSep.Pure.readSlice bs done 8) 0
    have hchunk_len0 : (AtomSep.Pure.readSlice bs done 8).length = 8 := by
      simp only [AtomSep.Pure.readSlice, List.length_take, List.length_drop]; omega
    have hw_bytes0 : leBytes64 w = AtomSep.Pure.readSlice bs done 8 := by
      simpa [List.take_of_length_le (Nat.le_of_eq hchunk_len0)] using
        leBytes64_word64OfBytesLE (by omega : 0 + 8 ≤ (AtomSep.Pure.readSlice bs done 8).length)
    rw [loadVal_w64_eq (v := w) (by
      rw [hw_bytes0]
      simp only [stBs, MemState.readSlice, memStateSingleImmut, memStateOfEntries, MemW.bytes,
        List.getElem?_cons_zero, AtomSep.Pure.readSlice])]
    rw [memStateSingleImmut_interp_eq]
    -- `scalarToV128 .w64` (raw 259)
    refine wpOps_cons_scalarToV128_erased (w := .w64) rfl ?_
    -- 7 pure ops (`remNeg + 8`, flags)
    wp_erased_pure
    -- 16 SIMD raw ops
    let v5 : BitVec 128 := 0x00000000000000010000000000000001#128
    let t17 := cmgt8bLead w
    let t18 := ushllVal false 1#4 t17
    let t19 := ushllVal true 2#4 t18
    let t20 := ushllVal false 2#4 t18
    let t21 := ushllVal true 4#4 t19
    let t22 := ushllVal false 4#4 t20
    let t23 := ushllVal true 4#4 t20
    let t24 := ushllVal false 4#4 t19
    let d4 := t21 &&& v5
    let d0 := t22 &&& v5
    let d3 := t23 &&& v5
    let d1 := t24 &&& v5
    let v4' := simdAdd64 v4 d4
    let v3' := simdAdd64 v3 d3
    let v0' := simdAdd64 v0 d0
    let v1' := simdAdd64 v1 d1
    -- op 11: cmgt.8b (518)
    refine wpOps_cons_threeSame2_erased (q := false) (u := false) (size := 0#2) (opcode := 6#5)
      (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) (by decide) rfl
      (evalSimdThreeSameVal_cmgt8b_bf w) ?_
    -- op 12: ushll.8h (20756)
    refine wpOps_cons_immShift1_erased (q := false) (op := true) (immh := 1#4) (immb := 0#3) (opc := 20#5)
      (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) rfl
      (evalSimdImmShiftVal_ushll_some false 1#4 t17 (Or.inl rfl)) ?_
    -- op 13: ushll2.4s (29204)
    refine wpOps_cons_immShift1_erased (q := true) (op := true) (immh := 2#4) (immb := 0#3) (opc := 20#5)
      (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) rfl
      (evalSimdImmShiftVal_ushll_some true 2#4 t18 (Or.inr (Or.inl rfl))) ?_
    -- op 14: ushll.4s (21012)
    refine wpOps_cons_immShift1_erased (q := false) (op := true) (immh := 2#4) (immb := 0#3) (opc := 20#5)
      (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) rfl
      (evalSimdImmShiftVal_ushll_some false 2#4 t18 (Or.inr (Or.inl rfl))) ?_
    -- op 15: ushll2.2d (29716) on t19
    refine wpOps_cons_immShift1_erased (q := true) (op := true) (immh := 4#4) (immb := 0#3) (opc := 20#5)
      (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) rfl
      (evalSimdImmShiftVal_ushll_some true 4#4 t19 (Or.inr (Or.inr rfl))) ?_
    -- op 16: ushll.2d (21524) on t20
    refine wpOps_cons_immShift1_erased (q := false) (op := true) (immh := 4#4) (immb := 0#3) (opc := 20#5)
      (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) rfl
      (evalSimdImmShiftVal_ushll_some false 4#4 t20 (Or.inr (Or.inr rfl))) ?_
    -- op 17: ushll2.2d (29716) on t20
    refine wpOps_cons_immShift1_erased (q := true) (op := true) (immh := 4#4) (immb := 0#3) (opc := 20#5)
      (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) rfl
      (evalSimdImmShiftVal_ushll_some true 4#4 t20 (Or.inr (Or.inr rfl))) ?_
    -- op 18: ushll.2d (21524) on t19
    refine wpOps_cons_immShift1_erased (q := false) (op := true) (immh := 4#4) (immb := 0#3) (opc := 20#5)
      (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) rfl
      (evalSimdImmShiftVal_ushll_some false 4#4 t19 (Or.inr (Or.inr rfl))) ?_
    -- op 19..22: four `and.16b` (771) with `v5`
    refine wpOps_cons_threeSame2_erased (q := true) (u := false) (size := 0#2) (opcode := 3#5)
      (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) (by decide) rfl
      (evalSimdThreeSameVal_and_16b_eq t21 v5) ?_
    refine wpOps_cons_threeSame2_erased (q := true) (u := false) (size := 0#2) (opcode := 3#5)
      (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) (by decide) rfl
      (evalSimdThreeSameVal_and_16b_eq t22 v5) ?_
    refine wpOps_cons_threeSame2_erased (q := true) (u := false) (size := 0#2) (opcode := 3#5)
      (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) (by decide) rfl
      (evalSimdThreeSameVal_and_16b_eq t23 v5) ?_
    refine wpOps_cons_threeSame2_erased (q := true) (u := false) (size := 0#2) (opcode := 3#5)
      (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) (by decide) rfl
      (evalSimdThreeSameVal_and_16b_eq t24 v5) ?_
    -- op 23..26: four `add.2d` (880): v4+d4, v3+d3, v0+d0, v1+d1
    refine wpOps_cons_threeSame2_erased (q := true) (u := false) (size := 3#2) (opcode := 16#5)
      (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) (by decide) rfl
      (evalSimdThreeSameVal_add_2d_eq v4 d4) ?_
    refine wpOps_cons_threeSame2_erased (q := true) (u := false) (size := 3#2) (opcode := 16#5)
      (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) (by decide) rfl
      (evalSimdThreeSameVal_add_2d_eq v3 d3) ?_
    refine wpOps_cons_threeSame2_erased (q := true) (u := false) (size := 3#2) (opcode := 16#5)
      (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) (by decide) rfl
      (evalSimdThreeSameVal_add_2d_eq v0 d0) ?_
    refine wpOps_cons_threeSame2_erased (q := true) (u := false) (size := 3#2) (opcode := 16#5)
      (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) (by decide) rfl
      (evalSimdThreeSameVal_add_2d_eq v1 d1) ?_
    refine wpOps_nil_erased (A := arm64V4Arch) ?_
    refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
    step_env
    -- Compute the updated sum invariant
    have hchunk_len : (AtomSep.Pure.readSlice bs done 8).length = 8 := by
      simp only [AtomSep.Pure.readSlice, List.length_take, List.length_drop]; omega
    have hw_bytes : leBytes64 w = AtomSep.Pure.readSlice bs done 8 := by
      simpa [List.take_of_length_le (Nat.le_of_eq hchunk_len)] using
        leBytes64_word64OfBytesLE (by omega : 0 + 8 ≤ (AtomSep.Pure.readSlice bs done 8).length)
    have htake_step : bs.take (done + 8) = bs.take done ++ AtomSep.Pure.readSlice bs done 8 := by
      rw [← List.take_append_drop done (bs.take (done + 8))]
      congr 1
      · rw [List.take_take, Nat.min_eq_left (by omega)]
      · rw [List.drop_take]
        have : done + 8 - done = 8 := by omega
        simp [AtomSep.Pure.readSlice, this]
    have hstep_sum := simd8_lead_step_sum_v4 w
    rw [hw_bytes] at hstep_sum
    have hnew_sum :
        sum2d v0' + sum2d v1' + sum2d v3' + sum2d v4' =
          BitVec.ofNat 64 (Pure.countUtf8Chars (bs.take (done + 8))) := by
      dsimp only [v0', v1', v3', v4']
      rw [sum2d_simdAdd64_local, sum2d_simdAdd64_local, sum2d_simdAdd64_local, sum2d_simdAdd64_local]
      rw [htake_step, Pure.countUtf8Chars_append, BitVec.ofNat_add, ← hinv, ← hstep_sum]
      dsimp only [d0, d1, d3, d4, t24, t23, t22, t21, t20, t19, t18, t17, v5]
      ac_rfl
    by_cases hk0 : k' = 0
    · -- Exit loop to blk 9 (`remNeg + 8 == 0` is true)
      subst hk0
      have hdone8 : done + 8 = (bs.length / 8) * 8 := by omega
      have hbr_true : (0#64 - BitVec.ofNat 64 (8 * (0 + 1)) + 8#64 == 0#64) = true := by
        decide
      rw [hbr_true]
      simp only [↓reduceIte]
      wp_erased_enter
      -- op 0..1: add.2d (v0' + v1'), add.2d (v3' + v4')
      refine wpOps_cons_threeSame2_erased (q := true) (u := false) (size := 3#2) (opcode := 16#5)
        (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) (by decide) rfl
        (evalSimdThreeSameVal_add_2d_eq v0' v1') ?_
      refine wpOps_cons_threeSame2_erased (q := true) (u := false) (size := 3#2) (opcode := 16#5)
        (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) (by decide) rfl
        (evalSimdThreeSameVal_add_2d_eq v3' v4') ?_
      -- op 2..7: pure ops (`cmp len == alignedLen`)
      wp_erased_pure
      -- op 8: add.2d ((v0'+v1') + (v3'+v4'))
      refine wpOps_cons_threeSame2_erased (q := true) (u := false) (size := 3#2) (opcode := 16#5)
        (eff := .pureDet) (timing := .ditSafe) (by decide) rfl (by decide) (by decide) rfl
        (evalSimdThreeSameVal_add_2d_eq (simdAdd64 v0' v1') (simdAdd64 v3' v4')) ?_
      -- op 9: addpScalar (2144)
      refine wpOps_cons_addpScalar_erased rfl ?_
      -- op 10: fmovXFromD (273)
      refine wpOps_cons_fmovXFromD_erased rfl ?_
      refine wpOps_nil_erased (A := arm64V4Arch) ?_
      refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
      step_env
      have htot :
          let vsum := simdAdd64 (simdAdd64 v0' v1') (simdAdd64 v3' v4')
          ((vsum.extractLsb' 0 64 + vsum.extractLsb' 64 64).zeroExtend 128).truncate 64 =
            BitVec.ofNat 64 (Pure.countUtf8Chars (bs.take ((bs.length / 8) * 8))) := by
        dsimp only []
        rw [extractLsb_add_eq_sum2d, sum2d_simdAdd64_local, sum2d_simdAdd64_local v0' v1',
            sum2d_simdAdd64_local v3' v4', ← hdone8, ← hnew_sum]
        ac_rfl
      rw [htot]
      by_cases hlen_eq : bs.length = (bs.length / 8) * 8
      · -- Taken → blk 12 → ret
        have heq_true : (BitVec.ofNat 64 bs.length == BitVec.ofNat 64 ((bs.length / 8) * 8)) = true := by
          rw [← hlen_eq, beq_self_eq_true]
        rw [heq_true]
        simp only [↓reduceIte]
        wp_erased_steps
        rw [BitVec.zero_or]
        rw [← hlen_eq, List.take_length]
        ipm enter as [hpts, hK]
        ipm goal apply hyp hK
        ipm goal exact hpts
      · -- Fallthrough → blk 10 → blk 11 (scalar tail)
        have heq_false : (BitVec.ofNat 64 bs.length == BitVec.ofNat 64 ((bs.length / 8) * 8)) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h
          have hnat := congrArg BitVec.toNat h
          simp only [BitVec.toNat_ofNat] at hnat
          omega
        rw [heq_false]
        simp only [Bool.false_eq_true, ↓reduceIte]
        wp_erased_steps
        have htail_pos : 0 < (bs.drop ((bs.length / 8) * 8)).length := by
          simp only [List.length_drop]; omega
        have hrem_bv : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 ((bs.length / 8) * 8) =
            BitVec.ofNat 64 (bs.drop ((bs.length / 8) * 8)).length := by
          simp only [List.length_drop]; bv_solve
        rw [hrem_bv]
        refine Entails.trans ?_
          (coreCharCountGeneral_scalar_loop_v4 dq (bs.drop ((bs.length / 8) * 8))
            (ptr + BitVec.ofNat 64 ((bs.length / 8) * 8))
            (BitVec.ofNat 64 (Pure.countUtf8Chars (bs.take ((bs.length / 8) * 8))))
            htail_pos (by simp only [List.length_drop]; bv_solve)
            (by simp only [List.length_drop]; omega))
        ipm enter as [hpts, hK]
        ipm have [htail, hptsBack] consuming hpts by
          IPM.ptsTo_slice_ro ((bs.length / 8) * 8) (bs.length - (bs.length / 8) * 8)
        have htail_eq : List.take (bs.length - (bs.length / 8) * 8) (List.drop ((bs.length / 8) * 8) bs) =
            bs.drop ((bs.length / 8) * 8) := by
          rw [List.take_of_length_le (by simp)]
        rw [htail_eq]
        ipm frame!
        ipm intro htail'
        have hsum_all :
            BitVec.ofNat 64 (Pure.countUtf8Chars (bs.take ((bs.length / 8) * 8))) +
              BitVec.ofNat 64 (Pure.countUtf8Chars (bs.drop ((bs.length / 8) * 8))) =
            BitVec.ofNat 64 (Pure.countUtf8Chars bs) := by
          rw [← BitVec.ofNat_add, ← Pure.countUtf8Chars_append, List.take_append_drop]
        rw [hsum_all]
        ipm goal apply hyp hK
        rw [← htail_eq]
        ipm have hpts2 from hyp hptsBack with [hyp htail']
        ipm goal exact hpts2
    · -- Continue loop (`k' > 0`, `remNeg + 8 == 0` is false)
      have hk'_pos : 0 < k' := by omega
      have hbr_false : (0#64 - BitVec.ofNat 64 (8 * (k' + 1)) + 8#64 == 0#64) = false := by
        have hk'_lt : k' < 4 := by omega
        have hcases : k' = 1 ∨ k' = 2 ∨ k' = 3 := by omega
        rcases hcases with rfl | rfl | rfl <;> decide
      rw [hbr_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hcur_next : ptr + BitVec.ofNat 64 done + 8#64 = ptr + BitVec.ofNat 64 (done + 8) := by
        bv_solve
      have hrem_next : 0#64 - BitVec.ofNat 64 (8 * (k' + 1)) + 8#64 = 0#64 - BitVec.ofNat 64 (8 * k') := by
        bv_solve
      rw [hcur_next, hrem_next]
      exact ih (done + 8) (ptr + BitVec.ofNat 64 (done + 8))
        (0#64 - BitVec.ofNat 64 (8 * k')) v0' v1' v3' v4'
        hk'_pos (by omega) rfl rfl hnew_sum

/-! ## 3. Exported `char_count_general_case` Atom & `@[fn_spec]` Contracts -/

/-- Atom-level V2 contract for `core::str::count::char_count_general_case` on slices of length `< 32`. -/
theorem coreCharCountGeneral_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core3str5count23char_count_general_caseAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str5count23char_count_general_caseAtom.id)
      (coreCharCountGeneralSpec ptr dq bs) := by
  apply fnSpecAt_of_abiCallOk
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        ⌜args = [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length)] ∧
          ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 32⌝ ∗
        ptsTo ptr dq bs
      post := fun _ rets =>
        ⌜rets = [.int .w64 (BitVec.ofNat 64 (Pure.countUtf8Chars bs))]⌝ ∗
        ptsTo ptr dq bs }
  refine abiCallOk_of_v4_noTpidr (v4Spec := v4Spec) (Nat.le_refl 32)
    (fun rb => by
      have hpre : (coreCharCountGeneralSpec ptr dq bs).toAbiSpec.pre rb =
          (⌜rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
            ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 32⌝ ∗
           ptsTo ptr dq bs) := rfl
      have hargs : readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
      rw [hpre, hargs]
      dsimp only [v4Spec]
      ipm enter as [[pure hp, [pure hl, [pure hb, pure h32]]], hpts]
      ipm goal split left []
      · ipm goal pure; exact ⟨by rw [hp, hl], hb, h32⟩
      · ipm goal exact hpts)
    (fun rb rb' => by
      have hpost : (coreCharCountGeneralSpec ptr dq bs).toAbiSpec.post rb rb' =
          (⌜rb'.x0 = BitVec.ofNat 64 (Pure.countUtf8Chars bs)⌝ ∗
           ptsTo ptr dq bs) := rfl
      have hrets : readCallConvRets cc2_1 rb' = [.int .w64 rb'.x0] := rfl
      rw [hpost, hrets]
      dsimp only [v4Spec]
      ipm enter as [pure hret, hpts]
      have hx0 : rb'.x0 = BitVec.ofNat 64 (Pure.countUtf8Chars bs) := by
        simpa using hret
      ipm goal split left []
      · ipm goal pure; exact hx0
      · ipm goal exact hpts)
    (charCountGeneral_lower_l2 onExit pl ctx envCtx hcode) ?_
  intro args ab
  have hAlloc : allocaRes charCountGeneral_l2.allocas ab = emp := rfl
  rw [hAlloc, sepConj_emp]
  dsimp only [v4Spec]
  apply pure_sepConj_elim_left
  rintro ⟨rfl, hbound, hlen32⟩
  -- `wpFnTerm` starts at `blk 0` with `args = [ptr, len]`
  dsimp only [wpFnTerm]
  have hEnt : charCountGeneral_l2.entry = 0 := rfl
  rw [hEnt]
  wp_erased_steps
  by_cases hlen0 : bs.length = 0
  · -- len = 0 → blk 3 → ret 0
    have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hbs0
    simp only [List.length_nil]
    have hbr : (BitVec.ofNat 64 0 == 0#64) = true := by decide
    rw [hbr]
    simp only [↓reduceIte]
    wp_erased_steps
    refine Entails.trans ?_ (bupd_intro _)
    rw [emp_sepConj]
    ipm enter as hpts
    ipm goal split left []
    · ipm goal pure; rfl
    · ipm goal exact hpts
  · -- len > 0 → blk 1
    have hpos : 0 < bs.length := by omega
    have hbr0 : (BitVec.ofNat 64 bs.length == 0#64) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h; have hnat := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at hnat; omega
    rw [hbr0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_erased_steps
    by_cases hge8 : 8 ≤ bs.length
    · -- 8 ≤ len < 32 → blk 4 → blk 5 → blk 7 → blk 8
      have hbr8 : (8#64).ule (BitVec.ofNat 64 bs.length) = true := by
        have hall : ∀ n : Fin 32, (8#64).ule (BitVec.ofNat 64 n.val) = decide (8 ≤ n.val) := by
          decide +kernel
        rw [hall ⟨bs.length, hlen32⟩]; exact decide_eq_true hge8
      rw [hbr8]
      simp only [↓reduceIte]
      wp_erased_steps
      have hbr32 : (32#64).ule (BitVec.ofNat 64 bs.length) = false := by
        have hall : ∀ n : Fin 32, (32#64).ule (BitVec.ofNat 64 n.val) = false := by
          decide +kernel
        exact hall ⟨bs.length, hlen32⟩
      rw [hbr32]
      simp only [Bool.false_eq_true, ↓reduceIte]
      -- blk 5 → blk 7
      wp_erased_steps
      wp_erased_steps
      -- raw 5251 (`mov v0.d[0], x8` with 0#128 and 0#64)
      refine wpOps_cons_simd_eval_erased (id := 5251) (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128])
        (outs := [.v128 0#128]) (by decide) rfl rfl ?_
      wp_erased_pure
      -- raw 5249 (`dup v5.2d, 1#64`)
      refine wpOps_cons_isaRaw_erased (eff := .pureDet) (timing := .ditSafe) (retTys := [.v128]) rfl ?_
      intro outs hRel _
      have h5249_id : (5249 : RawId) = (SimdRawKey.insDup true false 8#5 1#4).toRawId := by decide
      rw [h5249_id, arm64RawRel_insDup] at hRel
      simp only [envGetList, List.map_cons, List.map_nil, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, Option.getD_some,
        show simdInsDupEsize 8#5 = 64 by rfl,
        show simdInsDupKind? true false 8#5 1#4 = some .dupGpr by rfl,
        AtomSep.mapSimdLanes_true_64] at hRel
      rcases hRel with ⟨xn, hEq, rfl⟩
      cases hEq
      have hdup1 : ((List.range 2).foldl (fun acc j => acc ||| ((((BitVec.zeroExtend 128 1#64 &&& ((1#128 <<< 64) - 1#128)) &&& 0xffffffffffffffff#128) <<< (j * 64)))) 0#128) =
          0x00000000000000010000000000000001#128 := by decide
      rw [hdup1]
      wp_erased_steps
      simp only [BitVec.or_zero, BitVec.add_zero]
      have hand8 : BitVec.ofNat 64 bs.length &&& 0x7ffffffffffffff8#64 =
          BitVec.ofNat 64 ((bs.length / 8) * 8) := by
        have hall : ∀ n : Fin 32, BitVec.ofNat 64 n.val &&& 0x7ffffffffffffff8#64 =
            BitVec.ofNat 64 ((n.val / 8) * 8) := by decide +kernel
        exact hall ⟨bs.length, hlen32⟩
      rw [hand8]
      have hk_pos : 0 < bs.length / 8 := by omega
      have hmul8 : (bs.length / 8) * 8 = 8 * (bs.length / 8) := Nat.mul_comm _ _
      refine Entails.trans ?_
        (coreCharCountGeneral_simd8_loop_v4 ptr dq bs hbound hlen32 (bs.length / 8) 0
          ptr (0#64 - BitVec.ofNat 64 ((bs.length / 8) * 8)) 0#128 0#128 0#128 0#128
          hk_pos (by omega) (by bv_solve) (by rw [hmul8]) (by simp [sum2d, Pure.countUtf8Chars]))
      ipm enter as hpts
      ipm frame!
      ipm intro hpts'
      ipm update intro
      rw [emp_sepConj]
      ipm goal split left []
      · ipm goal pure; rfl
      · ipm goal exact hpts'
    · -- 1 ≤ len < 8 → blk 2 → blk 10 → blk 11
      have hbr8 : (8#64).ule (BitVec.ofNat 64 bs.length) = false := by
        have hall : ∀ n : Fin 32, (8#64).ule (BitVec.ofNat 64 n.val) = decide (8 ≤ n.val) := by
          decide +kernel
        rw [hall ⟨bs.length, hlen32⟩]; exact decide_eq_false hge8
      rw [hbr8]
      simp only [Bool.false_eq_true, ↓reduceIte]
      wp_erased_steps
      wp_erased_steps
      simp only [BitVec.sub_zero]
      refine Entails.trans ?_
        (coreCharCountGeneral_scalar_loop_v4 dq bs ptr 0#64 hpos hbound hlen32)
      ipm enter as hpts
      ipm frame!
      ipm intro hpts'
      rw [BitVec.zero_add]
      ipm update intro
      rw [emp_sepConj]
      ipm goal split left []
      · ipm goal pure; rfl
      · ipm goal exact hpts'

/-- Symbol-level `@[fn_spec]` contract for `core::str::count::char_count_general_case`. -/
@[fn_spec "_RNvNtNtCs2kXltWtc1W_4core3str5count23char_count_general_case"]
theorem coreCharCountGeneral_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core3str5count23char_count_general_case" =
      pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str5count23char_count_general_caseAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core3str5count23char_count_general_caseAtom pl) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core3str5count23char_count_general_case")
      (coreCharCountGeneralSpec ptr dq bs) := by
  rw [hsym]
  exact coreCharCountGeneral_atom_ok ptr dq bs hcode

/-! ## 4. Canonical 20-Byte `<Chars as Iterator>::count` Template Proof -/

private theorem decode_strCharsCount_0 :
    Arm64.decode (word32OfBytesLE strCharsCountTemplateBytes 0) =
      some (.addSubShift .W64 .SUB (.gpr 1#5) (.gpr 1#5) (.gpr 0#5) .LSL 0) := by
  decide

private theorem decode_strCharsCount_4 :
    Arm64.decode (word32OfBytesLE strCharsCountTemplateBytes 4) =
      some (.addSubImm .W64 .SUBS .xzr (.gpr 1#5) 32#12 false) := by
  decide

private theorem decode_strCharsCount_8 :
    Arm64.decode (word32OfBytesLE strCharsCountTemplateBytes 8) =
      some (.bCond .CS 8#64) := by
  decide

/-- Generic V2 verification of any canonical 20-byte `<core::str::iter::Chars as Iterator>::count`
    atom (`atom.bytes = strCharsCountTemplateBytes`, `.jump26` to `char_count_general_case` at
    `+0xc` and `.jump26` at `+0x10`) for slices of length `< 32`. -/
theorem strCharsCount_template_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {doCountTarget : TargetRef} {doCountAddend : Int}
    (hbytes : atom.bytes = strCharsCountTemplateBytes := by decide)
    (hrelocs : atom.relocs =
      [{ offset := 0xc, kind := .jump26,
         target := .sym charCountGeneralSym false,
         addend := 0 },
       { offset := 0x10, kind := .jump26,
         target := doCountTarget,
         addend := doCountAddend }] := by rfl)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hven : pl.veneerAt atom.id 0xc = none)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hGeneral : ctx ⊢ FnSpecAt onExit (pl.symAddr charCountGeneralSym)
      (coreCharCountGeneralSpec ptr dq bs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id)
      (strCharsCountSpec ptr dq bs) := by
  have hgenAbi : AbiCallOk onExit (pl.symAddr charCountGeneralSym) ctx
      (coreCharCountGeneralSpec ptr dq bs).toAbiSpec (coreCharCountGeneralSpec ptr dq bs).sig.flavor :=
    abiCallOk_of_fnSpecAt hGeneral
  apply fnSpecAt_of_abiCallOk
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hpre_eq :
      (strCharsCountSpec ptr dq bs).toAbiSpec.pre rb =
      (⌜rb.x0 = ptr ∧ rb.x1 = ptr + BitVec.ofNat 64 bs.length ∧
        ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 32⌝ ∗
       ptsTo ptr dq bs) := rfl
  rw [hpre_eq]
  apply Reaches.assert_pure
    (φ := rb.x0 = ptr ∧ rb.x1 = ptr + BitVec.ofNat 64 bs.length ∧
      ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 32)
    (by sep_frame)
  intro ⟨hx0, hx1, hbound, hlen32⟩
  have hlen_sub : rb.x1 - rb.x0 = BitVec.ofNat 64 bs.length := by
    rw [hx0, hx1]; bv_solve
  have hcond_false : ConditionHolds .CS (subPState (rb.x1 - rb.x0) 32#64) = false := by
    rw [hlen_sub, AtomSep.conditionHolds_CS_subPState]
    simp only [BitVec.le_def, decide_eq_false_iff_not]
    bv_solve
  let rb1 : MachineRegs := { rb with x1 := rb.x1 - rb.x0 }
  let rb2 : MachineRegs := { rb1 with pstate := subPState rb1.x1 32#64 }
  have hpc0 : pl.atomAddr atom.id = pl.atomAddr atom.id + BitVec.ofNat 64 0 := by
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero]
  have hpc04 : pl.atomAddr atom.id + BitVec.ofNat 64 0 + 4#64 = pl.atomAddr atom.id + BitVec.ofNat 64 4 := by
    bv_solve
  have hpc48 : pl.atomAddr atom.id + BitVec.ofNat 64 4 + 4#64 = pl.atomAddr atom.id + BitVec.ofNat 64 8 := by
    bv_solve
  have hpc8c : pl.atomAddr atom.id + BitVec.ofNat 64 8 + 4#64 = pl.atomAddr atom.id + BitVec.ofNat 64 12 := by
    bv_solve
  rw [hpc0]
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ (StackBelow rb.sp 32 ∗ ptsTo ptr dq bs))
    (by sep_frame) ?_
  -- Step +0x00: `sub x1, x1, x0`
  refine step_atom_pure_noReloc (off := 0) hcode (by decide) (by rw [hbytes]; decide)
    (by rw [hrelocs]; rfl) halign (by rw [hbytes]; exact decode_strCharsCount_0)
    (rb' := rb1) (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 4)
    (by
      rw [evalPureInstr?_addSubShift]
      dsimp only [evalAddSubShiftPure, rb1, MachineRegs.readReg, MachineRegs.readReg64,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readGpr, MachineRegs.writeGpr,
        shiftVal, evalAddSubNoCarry, applyOptPState]
      rw [hpc04]
      simp) ?_
  -- Step +0x04: `cmp x1, #0x20`
  refine step_atom_pure_noReloc (off := 4) hcode (by decide) (by rw [hbytes]; decide)
    (by rw [hrelocs]; rfl) halign (by rw [hbytes]; exact decode_strCharsCount_4)
    (rb' := rb2) (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 8)
    (by
      rw [evalPureInstr?_addSubImm]
      dsimp only [evalAddSubImmPure, rb2, MachineRegs.readReg, MachineRegs.readReg64,
        MachineRegs.writeReg, MachineRegs.writeReg64, MachineRegs.readGpr, MachineRegs.writeGpr,
        MachineRegs.setPState, evalAddSubNoCarry, applyOptPState, subPState]
      rw [hpc48]
      rfl) ?_
  -- Step +0x08: `b.hs +8` (fallthrough since `bs.length < 32`)
  refine step_atom_pure_noReloc (off := 8) hcode (by decide) (by rw [hbytes]; decide)
    (by rw [hrelocs]; rfl) halign (by rw [hbytes]; exact decode_strCharsCount_8)
    (rb' := rb2) (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 12)
    (by
      rw [stepper_evalPureInstr?_bCond, hpc8c]
      dsimp only [rb2, rb1]
      rw [hcond_false]
      rfl) ?_
  -- Step +0x0c: tail-call `b char_count_general_case`
  have hgen_pre :
      (coreCharCountGeneralSpec ptr dq bs).toAbiSpec.pre rb2 =
      (⌜rb2.x0 = ptr ∧ rb2.x1 = BitVec.ofNat 64 bs.length ∧
        ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 32⌝ ∗
       ptsTo ptr dq bs) := rfl
  have hgen_ok' :
      AbiCallOk onExit
        (pl.callTarget atom.id 12 (.sym charCountGeneralSym false))
        ctx (coreCharCountGeneralSpec ptr dq bs).toAbiSpec
        (coreCharCountGeneralSpec ptr dq bs).sig.flavor := by
    have htgt : pl.callTarget atom.id 12 (.sym charCountGeneralSym false) =
        pl.symAddr charCountGeneralSym := by
      simp [LinkPlacement.callTarget, LinkPlacement.targetBase, hven]
    rw [htgt]
    exact hgenAbi
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb2 ∗ StackBelow rb2.sp 32 ∗
      (coreCharCountGeneralSpec ptr dq bs).toAbiSpec.pre rb2)
    (by
      rw [hgen_pre]
      have hrb2_sp : rb2.sp = rb.sp := rfl
      rw [hrb2_sp]
      have hpure : rb2.x0 = ptr ∧ rb2.x1 = BitVec.ofNat 64 bs.length ∧
          ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 32 :=
        ⟨hx0, hlen_sub, hbound, hlen32⟩
      sep_frame) ?_
  refine Reaches.mono_post ?_
    (step_atom_tail_jump26 (off := 12)
      (r := { offset := 0xc, kind := .jump26, target := .sym charCountGeneralSym false, addend := 0 })
      hcode (by rw [hrelocs]; rfl) (hkind := rfl) (hadd := rfl) (hndef := rfl)
      (by rw [hbytes]; decide) halign hsp (Nat.le_refl _) hgen_ok')
  intro pc'
  apply pure_sepConj_elim_left; intro hpc'
  apply sepExists_elim; intro rb'
  apply pure_sepConj_elim_left; intro hcs
  have hcs0 : CalleeSavedPreservedFor .sysv rb rb' := by
    exact ⟨hcs.x19_eq, hcs.x20_eq, hcs.x21_eq, hcs.x22_eq, hcs.x23_eq, hcs.x24_eq, hcs.x25_eq,
      hcs.x26_eq, hcs.x27_eq, hcs.x28_eq, hcs.x29_eq, hcs.sp_eq, hcs.d8_eq, hcs.d9_eq,
      hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
  refine pure_sepConj_intro_left hpc' ?_
  refine Entails.trans ?_ (sepExists_intro _ rb')
  exact pure_sepConj_intro_left hcs0 Entails.rfl

end VerifiedLibraries.RustStd

end
