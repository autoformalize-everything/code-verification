/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import ProofLib.Arm64.Testing.V4.Pilots.Utf8DecodeRaised
import ProofLib.Core.V4.Core.Eval
import ProofLib.Core.V4.WP.Algebra

/-!
# Structured `RegionView` / `RegionLift` Proof for Compiled `utf8DecodeStep`

Pure RFC 3629 UTF-8 step decoder (`decodeUtf8At`), `Origins`-backed memory layout (`Utf8Ctx`),
and modular `RegionView`/`RegionLift` proofs for all 36 blocks of `utf8DecodeStep_raised`
(kernel-certified `raiseFn .erased utf8DecodeStep_l1`, 129 AArch64 instructions, 0 `Op.undef`,
6 decode outcomes).
-/

set_option autoImplicit false

namespace ProofLib.Arm64.Testing.V4.Pilots.Utf8DecodeRegions

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4
open ProofLib.Arm64.Testing.V4.Pilots.Utf8Decode
open AtomSep

/-! ## 1. Pure Functional UTF-8 Step Model -/

/-- Outcome of one UTF-8 decode step (`0`=OK, `1`=NOT_ENOUGH_ROOM, `2`=INVALID_LEAD,
`3`=INCOMPLETE_SEQUENCE, `4`=OVERLONG_SEQUENCE, `5`=INVALID_CODE_POINT). -/
public structure Utf8Result where
  status : BitVec 64
  advance : Nat
  cp : Option (BitVec 32)
  deriving DecidableEq, Repr

@[expose] public def Utf8Result.outCp (r : Utf8Result) (oldCp : BitVec 32) : BitVec 32 := r.cp.getD oldCp
@[expose] public def isUtf8Trail (b : BitVec 8) : Bool := (b &&& 0xC0#8) == 0x80#8
@[expose] public def packUtf8_2 (b0 b1 : BitVec 8) : BitVec 32 :=
  (((b0.zeroExtend 32) &&& 0x1F#32) <<< 6) ||| ((b1.zeroExtend 32) &&& 0x3F#32)
@[expose] public def packUtf8_3 (b0 b1 b2 : BitVec 8) : BitVec 32 :=
  (((b0.zeroExtend 32) &&& 0x0F#32) <<< 12) ||| (((b1.zeroExtend 32) &&& 0x3F#32) <<< 6) ||| ((b2.zeroExtend 32) &&& 0x3F#32)
@[expose] public def packUtf8_4 (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  (((b0.zeroExtend 32) &&& 0x07#32) <<< 18) ||| (((b1.zeroExtend 32) &&& 0x3F#32) <<< 12) |||
    (((b2.zeroExtend 32) &&& 0x3F#32) <<< 6) ||| ((b3.zeroExtend 32) &&& 0x3F#32)

@[expose] public def decodeUtf8At (buf : List (BitVec 8)) (pos : Nat) : Utf8Result :=
  match buf[pos]? with
  | none => ⟨1#64, 0, none⟩
  | some b0 =>
    if b0.toNat < 0x80 then ⟨0#64, 1, some (b0.zeroExtend 32)⟩
    else if (b0 &&& 0xE0#8) == 0xC0#8 then
      match buf[pos + 1]? with
      | none => ⟨1#64, 0, some 0#32⟩
      | some b1 => if !isUtf8Trail b1 then ⟨3#64, 0, some 0#32⟩
        else if (b0 &&& 0xFE#8) == 0xC0#8 then ⟨4#64, 0, some 0#32⟩ else ⟨0#64, 2, some (packUtf8_2 b0 b1)⟩
    else if (b0 &&& 0xF0#8) == 0xE0#8 then
      match buf[pos + 1]? with
      | none => ⟨1#64, 0, some 0#32⟩
      | some b1 => if !isUtf8Trail b1 then ⟨3#64, 0, some 0#32⟩
        else match buf[pos + 2]? with
          | none => ⟨1#64, 0, some 0#32⟩
          | some b2 => if !isUtf8Trail b2 then ⟨3#64, 0, some 0#32⟩
            else if b0 == 0xE0#8 && b1.toNat < 0xA0 then ⟨4#64, 0, some 0#32⟩
            else if b0 == 0xED#8 && b1.toNat ≥ 0xA0 then ⟨5#64, 0, some 0#32⟩ else ⟨0#64, 3, some (packUtf8_3 b0 b1 b2)⟩
    else if (b0 &&& 0xF8#8) == 0xF0#8 then
      match buf[pos + 1]? with
      | none => ⟨1#64, 0, some 0#32⟩
      | some b1 => if !isUtf8Trail b1 then ⟨3#64, 0, some 0#32⟩
        else match buf[pos + 2]? with
          | none => ⟨1#64, 0, some 0#32⟩
          | some b2 => if !isUtf8Trail b2 then ⟨3#64, 0, some 0#32⟩
            else match buf[pos + 3]? with
              | none => ⟨1#64, 0, some 0#32⟩
              | some b3 => if !isUtf8Trail b3 then ⟨3#64, 0, some 0#32⟩
                else if b0 == 0xF0#8 && b1.toNat < 0x90 then ⟨4#64, 0, some 0#32⟩
                else if (b0 == 0xF4#8 && b1.toNat ≥ 0x90) || b0.toNat > 0xF4 then ⟨5#64, 0, some 0#32⟩ else ⟨0#64, 4, some (packUtf8_4 b0 b1 b2 b3)⟩
    else ⟨2#64, 0, some 0#32⟩

/-! ## 2. Kernel-Checked Bitvector Equivalence Lemmas -/

private def allNatAux (f : Nat → Bool) : Nat → Bool | 0 => true | n + 1 => f n && allNatAux f n
private theorem allNatAux_sound (f : Nat → Bool) : ∀ n, allNatAux f n = true → ∀ k < n, f k = true
  | 0, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, h, k, hk => by
    simp only [allNatAux, Bool.and_eq_true] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · exact allNatAux_sound f n h.2 k hlt
    · exact h.1
private theorem forall_bv8 (f : BitVec 8 → Bool) (h : allNatAux (fun n => f (BitVec.ofNat 8 n)) 256 = true)
    (b : BitVec 8) : f b = true := by
  rw [← (BitVec.eq_of_toNat_eq (by simp) : BitVec.ofNat 8 b.toNat = b)]
  exact allNatAux_sound _ 256 h b.toNat b.isLt
private theorem z64_32_eq (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x :=
  trunc_zext_of_le (src := .w32) (dst := .w64) (by decide) x
private theorem bv8_sext32_mask_ff (b : BitVec 8) : b.signExtend 32 &&& 255#32 = b.zeroExtend 32 :=
  beq_iff_eq.mp (forall_bv8 (fun x => (x.signExtend 32 &&& 255#32) == x.zeroExtend 32) (by decide +kernel) b)
private theorem bv8_sext32_msb (b : BitVec 8) :
    evalCmpPred .ne .w32 (b.signExtend 32 &&& 2147483648#32) 0#32 = decide (¬ b.toNat < 0x80) :=
  beq_iff_eq.mp (forall_bv8 (fun x => evalCmpPred .ne .w32 (x.signExtend 32 &&& 2147483648#32) 0#32 == decide (¬ x.toNat < 0x80)) (by decide +kernel) b)
private theorem bv8_trail_cmn65 (b : BitVec 8) :
    let sx := b.signExtend 32; let sum := sx + 65#32
    (evalCmpPred .ne .w32 sum 0#32 && !(evalCmpPred .slt .w32 sum 0#32 != evalOvfPred .addS .w32 sx 65#32)) = !isUtf8Trail b :=
  beq_iff_eq.mp (forall_bv8 (fun x => let sx := x.signExtend 32; let sum := sx + 65#32
    ((evalCmpPred .ne .w32 sum 0#32 && !(evalCmpPred .slt .w32 sum 0#32 != evalOvfPred .addS .w32 sx 65#32)) == !isUtf8Trail x)) (by decide +kernel) b)
private theorem bv8_mask_eq (b m k : BitVec 8) :
    evalCmpPred .ne .w32 (b.zeroExtend 32 &&& m.zeroExtend 32) (k.zeroExtend 32) = !((b &&& m) == k) := by
  have hbm : b.zeroExtend 32 &&& m.zeroExtend 32 = (b &&& m).zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_and, BitVec.toNat_setWidth]
  rw [hbm]; simp only [evalCmpPred]; cases h : ((b &&& m) == k)
  · simp only [Bool.not_false, bne_iff_ne, ne_eq]; intro heq
    have hto := congrArg BitVec.toNat heq; simp only [BitVec.toNat_setWidth] at hto
    rw [Nat.mod_eq_of_lt (Nat.lt_trans (b &&& m).isLt (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans k.isLt (by decide))] at hto
    exact absurd (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq hto)) (by simp [h])
  · rw [beq_iff_eq.mp h]; simp
private theorem bv8_eq_const (b k : BitVec 8) :
    evalCmpPred .ne .w32 (b.zeroExtend 32) (k.zeroExtend 32) = !(b == k) := by
  have h := bv8_mask_eq b 0xFF#8 k
  rw [beq_iff_eq.mp (forall_bv8 (fun x => (x.zeroExtend 32 &&& (0xFF#8).zeroExtend 32) == x.zeroExtend 32) (by decide +kernel) b),
      beq_iff_eq.mp (forall_bv8 (fun x => (x &&& 0xFF#8) == x) (by decide +kernel) b)] at h; exact h
private theorem bv8_ult_const (b k : BitVec 8) :
    evalCmpPred .ult .w32 (b.zeroExtend 32) (k.zeroExtend 32) = decide (b.toNat < k.toNat) := by
  simp only [evalCmpPred, BitVec.ult, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide)), Nat.mod_eq_of_lt (Nat.lt_trans k.isLt (by decide))]
private theorem bvInsertBits_disjoint_or {lo width : Nat} (hbw : lo + width ≤ 32) (dst src mask : BitVec 32)
    (hdst : ∀ i, lo ≤ i → i < lo + width → dst.getLsbD i = false) (hmask : ∀ j < 32, mask.getLsbD j = decide (j < width)) :
    bvInsertBits lo width dst src = dst ||| ((src &&& mask) <<< lo) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hiLt; rw [bvInsertBits_getLsbD lo width _ _ hiLt]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]
  by_cases hlo : i < lo
  · simp [show ¬(lo ≤ i ∧ i < lo + width) by omega, hlo]
  · by_cases hhi : i < lo + width
    · simp only [show lo ≤ i ∧ i < lo + width by omega, and_self, ↓reduceIte, hdst i (by omega) hhi, hmask (i - lo) (by omega),
        hlo, hiLt, show i - lo < width by omega, decide_true, decide_false, Bool.not_false, Bool.false_or, Bool.true_and, Bool.and_true]
    · simp only [show ¬(lo ≤ i ∧ i < lo + width) by omega, ↓reduceIte, hmask (i - lo) (by omega), hlo, hiLt,
        show ¬(i - lo < width) by omega, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_false, Bool.or_false]
private theorem bv8_pack2_eq (b0 b1 : BitVec 8) :
    bvInsertBits 6 5 (b1.zeroExtend 32 &&& 63#32) (b0.zeroExtend 32) = packUtf8_2 b0 b1 := by
  rw [bvInsertBits_disjoint_or (by omega) _ _ 0x1F#32
    (fun i h6 h11 => by
      have h := allNatAux_sound (fun j => !(63#32).getLsbD (j + 6)) 5 (by decide +kernel) (i - 6) (by omega)
      rw [show i - 6 + 6 = i by omega] at h; simp [BitVec.getLsbD_and, show (63#32).getLsbD i = false by simpa using h])
    (fun j hj => beq_iff_eq.mp (allNatAux_sound (fun k => (0x1F#32).getLsbD k == decide (k < 5)) 32 (by decide +kernel) j hj))]
  exact BitVec.or_comm _ _
private theorem bv8_pack3_eq (b0 b1 b2 : BitVec 8) :
    bvInsertBits 6 6 ((b0.zeroExtend 32 &&& 15#32) <<< ((12#32).toNat % 32)) (b1.zeroExtend 32) ||| (b2.zeroExtend 32 &&& 63#32) =
      packUtf8_3 b0 b1 b2 := by
  change bvInsertBits 6 6 ((b0.zeroExtend 32 &&& 15#32) <<< 12) (b1.zeroExtend 32) ||| (b2.zeroExtend 32 &&& 63#32) = _
  rw [bvInsertBits_disjoint_or (by omega) _ _ 0x3F#32 (fun i _ h12 => by simp [BitVec.getLsbD_shiftLeft, show i < 12 by omega])
    (fun j hj => beq_iff_eq.mp (allNatAux_sound (fun k => (0x3F#32).getLsbD k == decide (k < 6)) 32 (by decide +kernel) j hj))]; rfl
private theorem bv8_pack4_eq (b0 b1 b2 b3 : BitVec 8) :
    (((b2.zeroExtend 32 &&& 63#32) <<< ((6#32).toNat % 32)) |||
      bvInsertBits 12 6 ((b0.zeroExtend 32 &&& 7#32) <<< ((18#32).toNat % 32)) (b1.zeroExtend 32)) ||| (b3.zeroExtend 32 &&& 63#32) =
      packUtf8_4 b0 b1 b2 b3 := by
  change (((b2.zeroExtend 32 &&& 63#32) <<< 6) ||| bvInsertBits 12 6 ((b0.zeroExtend 32 &&& 7#32) <<< 18) (b1.zeroExtend 32)) ||| (b3.zeroExtend 32 &&& 63#32) = _
  rw [bvInsertBits_disjoint_or (by omega) _ _ 0x3F#32 (fun i _ h18 => by simp [BitVec.getLsbD_shiftLeft, show i < 18 by omega])
    (fun j hj => beq_iff_eq.mp (allNatAux_sound (fun k => (0x3F#32).getLsbD k == decide (k < 6)) 32 (by decide +kernel) j hj))]
  rw [BitVec.or_comm ((b2.zeroExtend 32 &&& 63#32) <<< 6)]; rfl
private theorem bv8_4b_f4_high (b0 b1 : BitVec 8) :
    (evalCmpPred .ugt .w32 (b1.zeroExtend 32) 0x8f#32 && evalCmpPred .eq .w32 (b0.zeroExtend 32) 0xf4#32) =
      (b0 == 0xF4#8 && decide (b1.toNat ≥ 0x90)) := by
  have hgt := beq_iff_eq.mp (forall_bv8 (fun x => (evalCmpPred .ugt .w32 (x.zeroExtend 32) 0x8f#32 == decide (x.toNat ≥ 0x90))) (by decide +kernel) b1)
  have heq := beq_iff_eq.mp (forall_bv8 (fun x => evalCmpPred .eq .w32 (x.zeroExtend 32) 0xf4#32 == (x == 0xF4#8)) (by decide +kernel) b0)
  rw [hgt, heq, Bool.and_comm]
private theorem bv8_4b_le_f4 (b0 : BitVec 8) :
    evalCmpPred .ule .w32 (b0.zeroExtend 32) 0xf4#32 = decide (¬ b0.toNat > 0xF4) :=
  beq_iff_eq.mp (forall_bv8 (fun x => (evalCmpPred .ule .w32 (x.zeroExtend 32) 0xf4#32 == decide (¬ x.toNat > 0xF4))) (by decide +kernel) b0)
private theorem bv64_add_ofNat (a : BitVec 64) (p k : Nat) :
    (a + BitVec.ofNat 64 p) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (p + k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_assoc]
private theorem curPtr_eq_end_iff {bufBase : BitVec 64} {len pos : Nat} (hnw : bufBase.toNat + len < 2 ^ 64) (hpos : pos ≤ len) :
    evalCmpPred .eq .w64 (bufBase + BitVec.ofNat 64 pos) (bufBase + BitVec.ofNat 64 len) = decide (pos = len) := by
  simp only [evalCmpPred]; by_cases h : pos = len
  · subst h; simp
  · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]; intro heq
    have h2 := congrArg BitVec.toNat heq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h2
    rw [Nat.mod_eq_of_lt (by omega : pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : bufBase.toNat + pos < 2 ^ 64), Nat.mod_eq_of_lt (by omega : bufBase.toNat + len < 2 ^ 64)] at h2; omega

/-! ## 3. `Origins`-Backed Memory Context & `.erased` Stepping Helpers -/

public structure Utf8Ctx where
  itAddr : BitVec 64
  bufBase : BitVec 64
  cpAddr : BitVec 64
  dq : AtomSep.Dfrac
  extraOs : Origins
  extraBytes : OriginId → Bytes
  buf : Bytes
@[expose] public def Utf8Ctx.endPtr (C : Utf8Ctx) : BitVec 64 := C.bufBase + BitVec.ofNat 64 C.buf.length
@[expose] public def Utf8Ctx.mem (C : Utf8Ctx) (curPtr : BitVec 64) (cp : BitVec 32) : MemState where
  origins := [some { kind := .mut, ext := { base := C.itAddr, len := 8 } },
    some { kind := .immut C.dq, ext := { base := C.bufBase, len := C.buf.length } },
    some { kind := .mut, ext := { base := C.cpAddr, len := 4 } }] ++ C.extraOs
  bytes := fun oid => match oid with
    | 0 => Val.encodeLE .w64 (.int .w64 curPtr) | 1 => C.buf | 2 => Val.encodeLE .w32 (.int .w32 cp) | k + 3 => C.extraBytes k
public structure Utf8Ctx.Valid (C : Utf8Ctx) : Prop where
  itNoWrap : C.itAddr.toNat + 8 ≤ 2 ^ 64
  bufNoWrap : C.bufBase.toNat + C.buf.length < 2 ^ 64
  cpNoWrap : C.cpAddr.toNat + 4 ≤ 2 ^ 64
  extraWellSized : ∀ k o, C.extraOs[k]? = some (some o) → (C.extraBytes k).length = o.ext.len

public theorem Utf8Ctx.mem_wellSized {C : Utf8Ctx} (hv : C.Valid) (cur : BitVec 64) (cp : BitVec 32) : (C.mem cur cp).WellSized := by
  intro oid o ho; match oid with
  | 0 => simp [Utf8Ctx.mem] at ho; subst ho; exact Val.encodeLE_length .w64 _
  | 1 => simp [Utf8Ctx.mem] at ho; subst ho; rfl
  | 2 => simp [Utf8Ctx.mem] at ho; subst ho; exact Val.encodeLE_length .w32 _
  | k + 3 => simp [Utf8Ctx.mem] at ho; exact hv.extraWellSized k o ho

public theorem Utf8Ctx.readOrigin_extra (C : Utf8Ctx) (cur : BitVec 64) (cp : BitVec 32) (k : Nat) :
    (C.mem cur cp).readOrigin (k + 3) = C.extraBytes k := rfl

private theorem Utf8Ctx.store_cur (C : Utf8Ctx) (cur cur' : BitVec 64) (cp : BitVec 32) :
    (C.mem cur cp).storeVal .w64 ⟨0, 0, 8⟩ (.int .w64 cur') = C.mem cur' cp := by
  simp only [MemState.storeVal, MemState.writeSlice, MemState.writeOrigin, Utf8Ctx.mem, MemState.mk.injEq, true_and]
  funext oid; match oid with
  | 0 => simp only [beq_self_eq_true, ↓reduceIte, spliceBytes, List.take_zero, List.nil_append]; rw [List.drop_eq_nil_of_le (by rw [Val.encodeLE_length]; exact Nat.le_refl _), List.append_nil]
  | 1 | 2 | _ + 3 => simp
private theorem Utf8Ctx.store_cp (C : Utf8Ctx) (cur : BitVec 64) (cp cp' : BitVec 32) :
    (C.mem cur cp).storeVal .w32 ⟨2, 0, 4⟩ (.int .w32 cp') = C.mem cur cp' := by
  simp only [MemState.storeVal, MemState.writeSlice, MemState.writeOrigin, Utf8Ctx.mem, MemState.mk.injEq, true_and]
  funext oid; match oid with
  | 0 | 1 | _ + 3 => simp
  | 2 => simp only [beq_self_eq_true, ↓reduceIte, spliceBytes, List.take_zero, List.nil_append]; rw [List.drop_eq_nil_of_le (by rw [Val.encodeLE_length]; exact Nat.le_refl _), List.append_nil]
private theorem Utf8Ctx.load_cur (C : Utf8Ctx) (cur : BitVec 64) (cp : BitVec 32) :
    (C.mem cur cp).loadVal .w64 ⟨0, 0, 8⟩ = .int .w64 cur := by
  simp only [MemState.loadVal, MemState.readSlice, Utf8Ctx.mem, List.drop_zero]
  rw [List.take_of_length_le (by rw [Val.encodeLE_length]; exact Nat.le_refl _)]; exact Val.decodeLE_encodeLE .w64 rfl
private theorem Utf8Ctx.load_byte (C : Utf8Ctx) (cur : BitVec 64) (cp : BitVec 32) {k : Nat} (hk : k < C.buf.length) :
    (C.mem cur cp).loadVal .w8 ⟨1, k, 1⟩ = .int .w8 C.buf[k] := by
  simp only [MemState.loadVal, MemState.readSlice, Utf8Ctx.mem]
  have hslice : (C.buf.drop k).take 1 = [C.buf[k]] := by
    cases h : C.buf.drop k with
    | nil => exact absurd (congrArg List.length h) (by simp; omega)
    | cons x xs => have hx : (C.buf.drop k)[0]'(by simp; omega) = C.buf[k] := by simp;
                   simp [h] at hx; simp [hx]
  rw [hslice]; rfl

@[expose] public def utf8DecodeStepSpec (C : Utf8Ctx) (pos : Nat) (cp0 : BitVec 32) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ⌜args = [.int .w64 C.itAddr, .int .w64 C.endPtr, .int .w64 C.cpAddr] ∧ pos ≤ C.buf.length ∧ C.Valid⌝ ∗
    interp (L := AtomSep.IPM.instIpmLogicAtomSep) (C.mem (C.bufBase + BitVec.ofNat 64 pos) cp0)
  post := fun _ rets =>
    let res := decodeUtf8At C.buf pos
    ⌜rets = [.int .w64 res.status]⌝ ∗
    interp (L := AtomSep.IPM.instIpmLogicAtomSep) (C.mem (C.bufBase + BitVec.ofNat 64 (pos + res.advance)) (res.outCp cp0))

section Stepping
variable {envCtx : arm64V4Arch.EnvCtx} {cfg : arm64V4Arch.CallCfg} {ab : AllocaId → BitVec 64}
  {tailPost : List Val → SepProp}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect arm64V4Arch.DivW) → Prop}

private abbrev uSpec : ShallowState Unit SepProp := ShallowState.unit (Prop_ := SepProp)
private abbrev WBlk (C : Utf8Ctx) (pos : Nat) (cp0 : BitVec 32) :=
  wpBlockFuel arm64V4Arch .erased envCtx cfg utf8DecodeStep_raised ab ((utf8DecodeStepSpec C pos cp0).post []) tailPost onExit
private abbrev RLift (C : Utf8Ctx) (pos : Nat) (cp0 : BitVec 32) :=
  RegionLift arm64V4Arch .erased envCtx cfg utf8DecodeStep_raised ab ((utf8DecodeStepSpec C pos cp0).post []) tailPost onExit uSpec

public theorem wpOp_load_origin {w : MemW} {addr : VarId} {env : List Val} {k : List Val → SepProp}
    {st : MemState} {s : Slice} {o : Origin} {F : SepProp}
    (ho : st.origins[s.origin]? = some (some o)) (hres : Resolves st.origins (envGet env addr).as64 w.bytes s) (hws : st.WellSized)
    (hK : (interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ∗ F) ⊢ k (st.loadVal w s :: env)) :
    (interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ∗ F) ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit (.load w addr) env k := by
  have hFoc := interp_focus_read (L := AtomSep.IPM.instIpmLogicAtomSep) ho hres hws
  have hLen : (st.readSlice s).length = w.bytes := by
    rcases hres with ⟨hlen, o', ho', _, hle, _⟩; rw [ho] at ho'; cases ho'; have h2 := hws s.origin o ho; simp only [MemState.readSlice, List.length_take, List.length_drop]; omega
  let W : SepProp := ptsTo (envGet env addr).as64 o.kind.dq (st.readSlice s) -∗ interp (L := AtomSep.IPM.instIpmLogicAtomSep) st
  have hIntro := wpOp_load_intro arm64V4Arch .erased envCtx cfg ab onExit w addr env k o.kind.dq (st.readSlice s) hLen (P := W ∗ F)
    (Entails.trans (by change ((W ∗ F) ∗ ptsTo (envGet env addr).as64 o.kind.dq (st.readSlice s)) ⊢ (interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ∗ F)
                       exact Entails.trans (by sep_perm) (sepConj_mono_left F (sepImp_mp (ptsTo (envGet env addr).as64 o.kind.dq (st.readSlice s)) (interp (L := AtomSep.IPM.instIpmLogicAtomSep) st)))) hK)
  refine Entails.trans (sepConj_mono_left F hFoc) (Entails.trans ?_ hIntro)
  change ((ptsTo (envGet env addr).as64 o.kind.dq (st.readSlice s) ∗ W) ∗ F) ⊢ (arm64V4Arch.emitLeak .erased (.memRead (envGet env addr).as64 w) ∗ (ptsTo (envGet env addr).as64 o.kind.dq (st.readSlice s) ∗ (W ∗ F)))
  rw [arm64V4Arch_emitLeak_erased]; sep_perm

public theorem wpOp_store_origin {w : MemW} {addr val : VarId} {env : List Val} {k : List Val → SepProp}
    {st : MemState} {s : Slice} {F : SepProp}
    (hw : Writable st.origins s) (hres : Resolves st.origins (envGet env addr).as64 w.bytes s) (hws : st.WellSized)
    (hK : (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (st.storeVal w s (envGet env val)) ∗ F) ⊢ k env) :
    (interp (L := AtomSep.IPM.instIpmLogicAtomSep) st ∗ F) ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit (.store w addr val) env k := by
  have hFoc := interp_focus_write (L := AtomSep.IPM.instIpmLogicAtomSep) hw hres hws
  have hLen : (st.readSlice s).length = w.bytes := by rcases hres with ⟨hlen, o, ho, _, hle, _⟩; have h2 := hws s.origin o ho; simp only [MemState.readSlice, List.length_take, List.length_drop]; omega
  let W : SepProp := ∀ₛ newBs : Bytes, ⌜newBs.length = w.bytes⌝ -∗ ptsTo (envGet env addr).as64 .full newBs -∗ interp (L := AtomSep.IPM.instIpmLogicAtomSep) (st.writeSlice s newBs)
  have hEL : (Val.encodeLE w (envGet env val)).length = w.bytes := Val.encodeLE_length w _
  have hRestore : (W ∗ ptsTo (envGet env addr).as64 .full (Val.encodeLE w (envGet env val))) ⊢ interp (L := AtomSep.IPM.instIpmLogicAtomSep) (st.storeVal w s (envGet env val)) :=
    Entails.trans (sepConj_mono_left _ (sepForall_elim _ (Val.encodeLE w (envGet env val)))) (Entails.trans (sepConj_mono_left _ (Entails.trans (Entails.trans (by sep_perm : _ ⊢ (_ ∗ emp)) (sepConj_mono_right _ (pure_intro (P := emp) hEL))) (sepImp_mp _ _))) (sepImp_mp _ _))
  have hIntro := wpOp_store_intro_full arm64V4Arch .erased envCtx cfg ab onExit w addr val env k (st.readSlice s) hLen (P := W ∗ F)
    (Entails.trans (by change ((W ∗ F) ∗ ptsTo (envGet env addr).as64 .full (Val.encodeLE w (envGet env val))) ⊢ (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (st.storeVal w s (envGet env val)) ∗ F)
                       exact Entails.trans (by sep_perm) (sepConj_mono_left F hRestore)) hK)
  refine Entails.trans (sepConj_mono_left F hFoc) (Entails.trans ?_ hIntro)
  change ((ptsTo (envGet env addr).as64 .full (st.readSlice s) ∗ W) ∗ F) ⊢ (arm64V4Arch.emitLeak .erased (.memWrite (envGet env addr).as64 w) ∗ (ptsTo (envGet env addr).as64 .full (st.readSlice s) ∗ (W ∗ F)))
  rw [arm64V4Arch_emitLeak_erased]; sep_perm

private theorem step_ret_ok {C : Utf8Ctx} {pos : Nat} {cp0 : BitVec 32} {cur : BitVec 64} {cp : BitVec 32} {F : SepProp} {r : BitVec 64}
    (hr : r = (decodeUtf8At C.buf pos).status) (hcur : cur = C.bufBase + BitVec.ofNat 64 (pos + (decodeUtf8At C.buf pos).advance))
    (hcp : cp = (decodeUtf8At C.buf pos).outCp cp0) :
    (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (C.mem cur cp) ∗ F) ⊢ (utf8DecodeStepSpec C pos cp0).post [] [.int .w64 r] := by
  subst hr hcur hcp; unfold utf8DecodeStepSpec; dsimp only
  exact Entails.trans (by sep_perm : (interp _ ∗ F) ⊢ (emp ∗ interp _ ∗ F))
    (Entails.trans (sepConj_mono_left _ (pure_intro (P := emp) rfl)) (sepConj_mono_right _ (sepConj_elim_left _ _)))
private theorem step_load_cur {C : Utf8Ctx} (hv : C.Valid) {addr : VarId} {env : List Val} {k : List Val → SepProp}
    {cur : BitVec 64} {cp : BitVec 32} {F : SepProp} (haddr : (envGet env addr).as64 = C.itAddr)
    (hK : (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (C.mem cur cp) ∗ F) ⊢ k (.int .w64 cur :: env)) :
    (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (C.mem cur cp) ∗ F) ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addr) env k := by
  refine wpOp_load_origin (s := ⟨0, 0, 8⟩) (o := { kind := .mut, ext := { base := C.itAddr, len := 8 } }) (by rfl)
    ⟨rfl, { kind := .mut, ext := { base := C.itAddr, len := 8 } }, rfl, hv.itNoWrap, by dsimp; omega, by rw [haddr]; simp⟩ (Utf8Ctx.mem_wellSized hv cur cp) ?_; simpa [C.load_cur] using hK
private theorem step_load_byte {C : Utf8Ctx} (hv : C.Valid) {addr : VarId} {env : List Val} {k : List Val → SepProp}
    {cur : BitVec 64} {cp : BitVec 32} {F : SepProp} {idx : Nat} (hidx : idx < C.buf.length) (haddr : (envGet env addr).as64 = C.bufBase + BitVec.ofNat 64 idx)
    (hK : (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (C.mem cur cp) ∗ F) ⊢ k (.int .w8 C.buf[idx] :: env)) :
    (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (C.mem cur cp) ∗ F) ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addr) env k := by
  refine wpOp_load_origin (s := ⟨1, idx, 1⟩) (o := { kind := .immut C.dq, ext := { base := C.bufBase, len := C.buf.length } }) (by rfl)
    ⟨rfl, { kind := .immut C.dq, ext := { base := C.bufBase, len := C.buf.length } }, rfl, Nat.le_of_lt hv.bufNoWrap, by dsimp; omega, by rw [haddr]⟩ (Utf8Ctx.mem_wellSized hv cur cp) ?_; simpa [C.load_byte cur cp hidx] using hK
private theorem step_store_cur {C : Utf8Ctx} (hv : C.Valid) {addr val : VarId} {env : List Val} {k : List Val → SepProp}
    {cur cur' : BitVec 64} {cp : BitVec 32} {F : SepProp} (haddr : (envGet env addr).as64 = C.itAddr) (hval : envGet env val = .int .w64 cur')
    (hK : (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (C.mem cur' cp) ∗ F) ⊢ k env) :
    (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (C.mem cur cp) ∗ F) ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addr val) env k := by
  refine wpOp_store_origin (s := ⟨0, 0, 8⟩) ⟨{ kind := .mut, ext := { base := C.itAddr, len := 8 } }, rfl, rfl, hv.itNoWrap, by dsimp; omega⟩
    ⟨rfl, { kind := .mut, ext := { base := C.itAddr, len := 8 } }, rfl, hv.itNoWrap, by dsimp; omega, by rw [haddr]; simp⟩ (Utf8Ctx.mem_wellSized hv cur cp) ?_; rw [hval, C.store_cur]; exact hK
private theorem step_store_cp {C : Utf8Ctx} (hv : C.Valid) {addr val : VarId} {env : List Val} {k : List Val → SepProp}
    {cur : BitVec 64} {cp cp' : BitVec 32} {F : SepProp} (haddr : (envGet env addr).as64 = C.cpAddr) (hval : envGet env val = .int .w32 cp')
    (hK : (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (C.mem cur cp') ∗ F) ⊢ k env) :
    (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (C.mem cur cp) ∗ F) ⊢ wpOp arm64V4Arch .erased envCtx cfg ab onExit (.store .w32 addr val) env k := by
  refine wpOp_store_origin (s := ⟨2, 0, 4⟩) ⟨{ kind := .mut, ext := { base := C.cpAddr, len := 4 } }, rfl, rfl, hv.cpNoWrap, by dsimp; omega⟩
    ⟨rfl, { kind := .mut, ext := { base := C.cpAddr, len := 4 } }, rfl, hv.cpNoWrap, by dsimp; omega, by rw [haddr]; simp⟩ (Utf8Ctx.mem_wellSized hv cur cp) ?_; rw [hval, C.store_cp]; exact hK
private theorem step_blk {C : Utf8Ctx} {pos : Nat} {cp0 : BitVec 32} {fuel : Nat} {b : BlockId} {blk : V4Block} {args : List Val} {P : SepProp}
    (hBlk : utf8DecodeStep_raised.blocks[b]? = some blk)
    (hStep : ∀ fuel' < fuel, P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
      wpTerm arm64V4Arch .erased envCtx b (WBlk (envCtx := envCtx) (cfg := cfg) (ab := ab) (tailPost := tailPost) (onExit := onExit) C pos cp0 fuel')
        ((utf8DecodeStepSpec C pos cp0).post []) tailPost blk.term env') :
    P ⊢ WBlk (envCtx := envCtx) (cfg := cfg) (ab := ab) (tailPost := tailPost) (onExit := onExit) C pos cp0 fuel b args := by
  cases fuel with
  | zero => exact Entails.trans (by sep_perm : P ⊢ (emp ∗ P)) (sepConj_elim_left emp P)
  | succ fuel' => unfold WBlk; rw [wpBlockFuel_succ_erased_some arm64V4Arch envCtx cfg utf8DecodeStep_raised ab _ tailPost onExit fuel' b blk args hBlk]; exact hStep fuel' (Nat.lt_succ_self _)
private theorem iw_drop {w : WorldState Unit} {F Q : SepProp} (h : (interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗ F) ⊢ Q) :
    (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) uSpec w ∗ F) ⊢ Q := by rw [interpWorld_unit_eq]; exact Entails.trans (by sep_perm) h
private theorem iw_lift {m : MemState} {F Q : SepProp} (h : (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) uSpec ⟨m, ()⟩ ∗ F) ⊢ Q) :
    (interp (L := AtomSep.IPM.instIpmLogicAtomSep) m ∗ F) ⊢ Q := by refine Entails.trans ?_ h; rw [interpWorld_unit_eq]; sep_perm
private theorem arm64_wpTerm_br_erased (blkId : BlockId) (jump : BlockId → List Val → SepProp) (post : List Val → SepProp) (tgt : BlockId) (args : List VarId) (env : List Val) :
    wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.br tgt args) env = jump tgt (envGetList env args) := rfl
private theorem arm64_wpTerm_ret_erased (blkId : BlockId) (jump : BlockId → List Val → SepProp) (post : List Val → SepProp) (args : List VarId) (env : List Val) :
    wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.ret args) env = post (envGetList env args) := rfl

local macro "step_pure" : tactic =>
  `(tactic| simp only [wpOps, wpOp_pure_erased_eq, arm64_wpTerm_br_erased, arm64_wpTerm_ret_erased, wpTerm_condBr_erased_eq,
      envGet, envGetList, argAt, List.map, List.getD, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      evalCorePureOp, evalBinOp, Val.as64, Val.asBool, Val.asInt, Val.ty, W.bits,
      z64_32_eq, bv8_sext32_mask_ff, beq_self_eq_true, ↓reduceIte, ↓reduceDIte])
local macro "do_load_cur" hv:term:max : tactic => `(tactic| (apply step_load_cur $hv; all_goals try rfl))
local macro "do_load_byte" hv:term:max hidx:term:max : tactic => `(tactic| (apply step_load_byte $hv $hidx; all_goals try rfl))
local macro "do_store_cur" hv:term:max : tactic => `(tactic| (apply step_store_cur $hv; all_goals try rfl))
local macro "do_store_cp" hv:term:max : tactic => `(tactic| (apply step_store_cp $hv; all_goals try rfl))
private theorem lt_len_of_some {α : Type} {xs : List α} {k : Nat} {x : α} (h : xs[k]? = some x) : k < xs.length :=
  Nat.lt_of_not_ge fun hge => by rw [List.getElem?_eq_none hge] at h; cases h

/-! ## 4. Modular 36-Block `RegionView` / `RegionLift` Proofs -/

private def exitSinkPre (C : Utf8Ctx) (pos : Nat) (cp0 : BitVec 32) (b : BlockId) (args : List Val) (w : WorldState Unit) : Prop :=
  let res := decodeUtf8At C.buf pos
  (b = 3 ∧ ∃ curAny lastPtr cpVal, args = [.int .w64 C.itAddr, .int .w64 lastPtr] ∧ w.mem = C.mem curAny cpVal ∧
    res.status = 0#64 ∧ lastPtr + 1#64 = C.bufBase + BitVec.ofNat 64 (pos + res.advance) ∧ cpVal = res.outCp cp0) ∨
  (b = 4 ∧ args = [] ∧ w.mem = C.mem (C.bufBase + BitVec.ofNat 64 pos) cp0 ∧ res = ⟨1#64, 0, none⟩) ∨
  (b = 35 ∧ args = [] ∧ w.mem = C.mem (C.bufBase + BitVec.ofNat 64 pos) 0#32 ∧ res = ⟨2#64, 0, some 0#32⟩) ∨
  (b = 34 ∧ ∃ curAny cpAny code, args = [.int .w64 C.itAddr, .int .w64 C.cpAddr, .int .w64 (C.bufBase + BitVec.ofNat 64 pos), .int .w64 code] ∧
    w.mem = C.mem curAny cpAny ∧ (code.truncate 32).zeroExtend 64 = code ∧ res = ⟨code, 0, some 0#32⟩) ∨
  ((b = 32 ∨ b = 33 ∨ b = 9 ∨ b = 19) ∧ ∃ curAny cpAny,
    args = [.int .w64 C.itAddr, .int .w64 C.cpAddr, .int .w64 (C.bufBase + BitVec.ofNat 64 pos)] ∧ w.mem = C.mem curAny cpAny ∧
    res = ⟨if b = 32 then 1#64 else if b = 33 then 3#64 else if b = 9 then 4#64 else 5#64, 0, some 0#32⟩) ∨
  (b = 31 ∧ ∃ curAny cpAny, args = [.int .w64 C.itAddr, .int .w64 C.cpAddr, .int .w64 (C.bufBase + BitVec.ofNat 64 pos), .int .w64 5#64] ∧
    w.mem = C.mem curAny cpAny ∧ res = ⟨5#64, 0, some 0#32⟩)

private theorem exOkEq {C : Utf8Ctx} {pos : Nat} {cp0 : BitVec 32} {curAny lastPtr : BitVec 64} {cpVal : BitVec 32} {adv : Nat}
    (hres : decodeUtf8At C.buf pos = ⟨0#64, adv, some cpVal⟩) (hptr : lastPtr + 1#64 = C.bufBase + BitVec.ofNat 64 (pos + adv)) :
    exitSinkPre C pos cp0 3 [.int .w64 C.itAddr, .int .w64 lastPtr] ⟨C.mem curAny cpVal, ()⟩ :=
  Or.inl ⟨rfl, curAny, lastPtr, cpVal, rfl, rfl, by rw [hres], by rw [hres]; exact hptr, by rw [hres]; rfl⟩
private theorem exErr {C : Utf8Ctx} {pos : Nat} {cp0 : BitVec 32} {b : BlockId} {curAny : BitVec 64} {cpAny : BitVec 32}
    (hb : b = 32 ∨ b = 33 ∨ b = 9 ∨ b = 19)
    (hres : decodeUtf8At C.buf pos = ⟨if b = 32 then 1#64 else if b = 33 then 3#64 else if b = 9 then 4#64 else 5#64, 0, some 0#32⟩) :
    exitSinkPre C pos cp0 b [.int .w64 C.itAddr, .int .w64 C.cpAddr, .int .w64 (C.bufBase + BitVec.ofNat 64 pos)] ⟨C.mem curAny cpAny, ()⟩ :=
  Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨hb, curAny, cpAny, rfl, rfl, hres⟩
private abbrev BranchPre (C : Utf8Ctx) (pos : Nat) (P : BitVec 8 → Prop) (args : List Val) (w : WorldState Unit) : Prop :=
  ∃ b0 : BitVec 8, C.buf[pos]? = some b0 ∧ P b0 ∧
    args = [.int .w64 C.itAddr, .int .w64 C.endPtr, .int .w64 C.cpAddr, .int .w64 (C.bufBase + BitVec.ofNat 64 pos), .int .w64 ((b0.zeroExtend 32).zeroExtend 64)] ∧
    w.mem = C.mem (C.bufBase + BitVec.ofNat 64 pos) 0#32

private theorem liftExitSink {C : Utf8Ctx} {pos : Nat} {cp0 : BitVec 32} (hv : C.Valid) (b : BlockId) :
    RLift (envCtx := envCtx) (cfg := cfg) (ab := ab) (tailPost := tailPost) (onExit := onExit) C pos cp0
      { entry := b, bodyBlocks := [], exits := [] } (exitSinkPre C pos cp0 b) (fun _ _ _ => False) := by
  intro fuel args w F hpre _; refine iw_drop ?_
  have do34 : ∀ {f curAny cpAny code}, (code.truncate 32).zeroExtend 64 = code → decodeUtf8At C.buf pos = ⟨code, 0, some 0#32⟩ →
      (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (C.mem curAny cpAny) ∗ F) ⊢
        WBlk (envCtx := envCtx) (cfg := cfg) (ab := ab) (tailPost := tailPost) (onExit := onExit) C pos cp0 f 34
          [.int .w64 C.itAddr, .int .w64 C.cpAddr, .int .w64 (C.bufBase + BitVec.ofNat 64 pos), .int .w64 code] := by
    intro f curAny cpAny code hc hres; refine step_blk (by rfl) fun _ _ => ?_
    step_pure; do_store_cur hv; step_pure; do_store_cp hv; step_pure
    exact step_ret_ok (by rw [hc, hres]) (by simp [hres]) (by simp [hres, Utf8Result.outCp])
  rcases hpre with ⟨rfl, curAny, lastPtr, cpVal, rfl, hmem, hst, hptr, hcp⟩ |
    ⟨rfl, rfl, hmem, hres⟩ | ⟨rfl, rfl, hmem, hres⟩ | ⟨rfl, curAny, cpAny, code, rfl, hmem, hc, hres⟩ |
    ⟨hb, curAny, cpAny, rfl, hmem, hres⟩ | ⟨rfl, curAny, cpAny, rfl, hmem, hres⟩
  · rw [hmem]; refine step_blk (by rfl) fun _ _ => ?_; step_pure; do_store_cur hv; exact step_ret_ok (by rw [hst]) hptr hcp
  · rw [hmem]; refine step_blk (by rfl) fun _ _ => ?_; step_pure; exact step_ret_ok (by simp [hres]) (by simp [hres]) (by simp [hres, Utf8Result.outCp])
  · rw [hmem]; refine step_blk (by rfl) fun _ _ => ?_; step_pure; exact step_ret_ok (by simp [hres]) (by simp [hres]) (by simp [hres, Utf8Result.outCp])
  · rw [hmem]; exact do34 hc hres
  · rw [hmem]; rcases hb with rfl | rfl | rfl | rfl <;> (refine step_blk (by rfl) fun _ _ => ?_; step_pure; exact do34 (by decide) (by simpa using hres))
  · rw [hmem]; refine step_blk (by rfl) fun _ _ => ?_; step_pure; exact do34 (by decide) hres

private theorem lift1B {C : Utf8Ctx} {pos : Nat} {cp0 : BitVec 32} (hv : C.Valid) :
    RLift (envCtx := envCtx) (cfg := cfg) (ab := ab) (tailPost := tailPost) (onExit := onExit) C pos cp0 { entry := 2, bodyBlocks := [2], exits := [3] }
      (fun args w => ∃ b0 : BitVec 8, C.buf[pos]? = some b0 ∧ b0.toNat < 0x80 ∧
        args = [.int .w64 C.itAddr, .int .w64 C.cpAddr, .int .w64 (C.bufBase + BitVec.ofNat 64 pos), .int .w64 ((b0.zeroExtend 32).zeroExtend 64)] ∧
        w.mem = C.mem (C.bufBase + BitVec.ofNat 64 pos) 0#32) (exitSinkPre C pos cp0) := by
  rintro fuel args w F ⟨b0, hb0, hlt, rfl, hmem⟩ hExit; refine iw_drop ?_; rw [hmem]
  refine step_blk (by rfl) fun f' hf' => ?_; step_pure; do_store_cp hv; step_pure
  exact iw_lift (hExit f' 3 _ ⟨_, ()⟩ (Nat.le_of_lt hf') (by simp) (exOkEq (adv := 1) (by simp [decodeUtf8At, hb0, hlt]) (by rw [BitVec.zero_or]; exact bv64_add_ofNat C.bufBase pos 1)))

local macro "step_eof_trail" C:ident pos:ident hv:ident hExit:ident k:term:max heq:ident hlt:ident hb:ident ht:ident fcur:ident fnext:ident hfnext:ident heof:term:max htr:term:max : tactic =>
  `(tactic| (
    rw [bv64_add_ofNat ($C).bufBase $pos $k, curPtr_eq_end_iff ($hv).bufNoWrap (by omega)]
    by_cases $heq : $pos + $k = ($C).buf.length
    · simp only [decide_eq_true $heq, ↓reduceIte]; exact iw_lift ($hExit $fcur 32 _ ⟨_, ()⟩ (by omega) (by simp) (exErr (Or.inl rfl) $heof))
    simp only [decide_eq_false $heq, Bool.false_eq_true, ↓reduceIte]
    have $hlt : $pos + $k < ($C).buf.length := by omega
    have $hb := List.getElem?_eq_getElem $hlt
    refine step_blk (by rfl) fun $fnext $hfnext => ?_; step_pure; do_load_byte $hv $hlt; step_pure; rw [bv8_trail_cmn65 ($C).buf[$pos + $k]]
    rcases (Bool.eq_false_or_eq_true (isUtf8Trail ($C).buf[$pos + $k])).symm with $ht | $ht
    · rw [$ht:term]; simp only [Bool.not_false, ↓reduceIte]; exact iw_lift ($hExit $fnext 33 _ ⟨_, ()⟩ (by omega) (by simp) (exErr (Or.inr (Or.inl rfl)) $htr))
    rw [$ht:term]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]))

private theorem lift2B {C : Utf8Ctx} {pos : Nat} {cp0 : BitVec 32} (hv : C.Valid) :
    RLift (envCtx := envCtx) (cfg := cfg) (ab := ab) (tailPost := tailPost) (onExit := onExit) C pos cp0 { entry := 6, bodyBlocks := [6, 7, 8], exits := [3, 9, 32, 33] }
      (BranchPre C pos fun b0 => ¬ b0.toNat < 0x80 ∧ (b0 &&& 0xE0#8) == 0xC0#8) (exitSinkPre C pos cp0) := by
  rintro fuel args w F ⟨b0, hb0, ⟨hge, hlead⟩, rfl, hmem⟩ hExit; have hlt0 := lt_len_of_some hb0
  refine iw_drop ?_; rw [hmem]; refine step_blk (by rfl) fun f1 hf1 => ?_
  step_pure; do_store_cp hv; step_pure; do_store_cur hv; step_pure; rw [Utf8Ctx.endPtr]
  step_eof_trail C pos hv hExit 1 h1eq hlt1 hb1 ht1 f1 f2 hf2 (by simp [decodeUtf8At, hb0, hge, hlead, List.getElem?_eq_none (show C.buf.length ≤ pos + 1 by omega)]) (by simp [decodeUtf8At, hb0, hge, hlead, hb1, ht1])
  refine step_blk (by rfl) fun f3 hf3 => ?_; step_pure; do_store_cp hv; step_pure
  rw [show evalCmpPred .ne .w32 (b0.zeroExtend 32 &&& 0xfe#32) 0xc0#32 = !((b0 &&& 0xFE#8) == 0xC0#8) from bv8_mask_eq b0 0xFE#8 0xC0#8]
  cases hov : ((b0 &&& 0xFE#8) == 0xC0#8)
  · simp only [Bool.not_false, ↓reduceIte]; exact iw_lift (hExit f3 3 _ ⟨_, ()⟩ (by omega) (by simp) (exOkEq (adv := 2) (by simp [decodeUtf8At, hb0, hge, hlead, hb1, ht1, hov, bv8_pack2_eq]) (bv64_add_ofNat C.bufBase (pos + 1) 1)))
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact iw_lift (hExit f3 9 _ ⟨_, ()⟩ (by omega) (by simp) (exErr (Or.inr (Or.inr (Or.inl rfl))) (by simp [decodeUtf8At, hb0, hge, hlead, hb1, ht1, hov])))

private theorem lift3B {C : Utf8Ctx} {pos : Nat} {cp0 : BitVec 32} (hv : C.Valid) :
    RLift (envCtx := envCtx) (cfg := cfg) (ab := ab) (tailPost := tailPost) (onExit := onExit) C pos cp0 { entry := 11, bodyBlocks := [11, 12, 13, 14, 15, 16, 17, 18], exits := [3, 9, 19, 32, 33] }
      (BranchPre C pos fun b0 => ¬ b0.toNat < 0x80 ∧ !((b0 &&& 0xE0#8) == 0xC0#8) ∧ (b0 &&& 0xF0#8) == 0xE0#8) (exitSinkPre C pos cp0) := by
  rintro fuel args w F ⟨b0, hb0, ⟨hge, hn2, hlead⟩, rfl, hmem⟩ hExit
  have hlt0 := lt_len_of_some hb0; have hn2' : ((b0 &&& 0xE0#8) == 0xC0#8) = false := by simpa using hn2
  refine iw_drop ?_; rw [hmem]; refine step_blk (by rfl) fun f1 hf1 => ?_
  step_pure; do_store_cp hv; step_pure; do_store_cur hv; step_pure; rw [Utf8Ctx.endPtr]
  step_eof_trail C pos hv hExit 1 h1eq hlt1 hb1 ht1 f1 f2 hf2 (by simp [decodeUtf8At, hb0, hge, hn2', hlead, List.getElem?_eq_none (show C.buf.length ≤ pos + 1 by omega)]) (by simp [decodeUtf8At, hb0, hge, hn2', hlead, hb1, ht1])
  refine step_blk (by rfl) fun f3 hf3 => ?_; step_pure; do_store_cur hv; step_pure; do_store_cp hv; step_pure
  step_eof_trail C pos hv hExit 2 h2eq hlt2 hb2 ht2 f3 f4 hf4 (by simp [decodeUtf8At, hb0, hge, hn2', hlead, hb1, ht1, List.getElem?_eq_none (show C.buf.length ≤ pos + 2 by omega)]) (by simp [decodeUtf8At, hb0, hge, hn2', hlead, hb1, ht1, hb2, ht2])
  refine step_blk (by rfl) fun f5 hf5 => ?_; step_pure; do_store_cp hv; step_pure; rw [bv8_pack3_eq]
  have h17 : ∀ {f}, f ≤ f5 → (b0 == 0xE0#8 && decide (C.buf[pos + 1].toNat < 0xA0)) = false →
      (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (C.mem (C.bufBase + BitVec.ofNat 64 (pos + 2)) (packUtf8_3 b0 C.buf[pos + 1] C.buf[pos + 2])) ∗ F) ⊢
        WBlk (envCtx := envCtx) (cfg := cfg) (ab := ab) (tailPost := tailPost) (onExit := onExit) C pos cp0 f 17
          [.int .w64 C.itAddr, .int .w64 C.cpAddr, .int .w64 (C.bufBase + BitVec.ofNat 64 pos), .int .w64 ((b0.zeroExtend 32).zeroExtend 64), .int .w64 (C.bufBase + BitVec.ofNat 64 (pos + 2)), .int .w64 ((C.buf[pos + 1].zeroExtend 32).zeroExtend 64)] := by
    intro f hf hnoov; refine step_blk (by rfl) fun f6 hf6 => ?_; step_pure
    rw [show evalCmpPred .ne .w32 (b0.zeroExtend 32) 0xed#32 = !(b0 == 0xED#8) from bv8_eq_const b0 0xED#8]
    cases hed : (b0 == 0xED#8)
    · simp only [Bool.not_false, ↓reduceIte]; exact iw_lift (hExit f6 3 _ ⟨_, ()⟩ (by omega) (by simp) (exOkEq (adv := 3) (by simp [decodeUtf8At, hb0, hge, hn2', hlead, hb1, ht1, hb2, ht2, hnoov, hed]) (bv64_add_ofNat C.bufBase (pos + 2) 1)))
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; refine step_blk (by rfl) fun f7 hf7 => ?_; step_pure
      rw [show evalCmpPred .ult .w32 (C.buf[pos + 1].zeroExtend 32) 160#32 = decide (C.buf[pos + 1].toNat < 0xA0) from bv8_ult_const C.buf[pos + 1] 0xA0#8]
      by_cases ha0 : C.buf[pos + 1].toNat < 0xA0
      · simp only [decide_eq_true ha0, ↓reduceIte]; exact iw_lift (hExit f7 3 _ ⟨_, ()⟩ (by omega) (by simp) (exOkEq (adv := 3) (by simp [decodeUtf8At, hb0, hge, hn2', hlead, hb1, ht1, hb2, ht2, hnoov, hed, show ¬C.buf[pos + 1].toNat ≥ 0xA0 by omega]) (bv64_add_ofNat C.bufBase (pos + 2) 1)))
      · simp only [decide_eq_false ha0, Bool.false_eq_true, ↓reduceIte]; exact iw_lift (hExit f7 19 _ ⟨_, ()⟩ (by omega) (by simp) (exErr (Or.inr (Or.inr (Or.inr rfl))) (by simp [decodeUtf8At, hb0, hge, hn2', hlead, hb1, ht1, hb2, ht2, hnoov, hed, show C.buf[pos + 1].toNat ≥ 0xA0 by omega])))
  rw [show evalCmpPred .ne .w32 (b0.zeroExtend 32) 0xe0#32 = !(b0 == 0xE0#8) from bv8_eq_const b0 0xE0#8]
  cases he0 : (b0 == 0xE0#8)
  · simp only [Bool.not_false, ↓reduceIte]; exact h17 (Nat.le_refl _) (by simp [he0])
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; refine step_blk (by rfl) fun f6 hf6 => ?_; step_pure
    rw [show evalCmpPred .ult .w32 (C.buf[pos + 1].zeroExtend 32) 160#32 = decide (C.buf[pos + 1].toNat < 0xA0) from bv8_ult_const C.buf[pos + 1] 0xA0#8]
    by_cases ha0 : C.buf[pos + 1].toNat < 0xA0
    · simp only [decide_eq_true ha0, ↓reduceIte]; exact iw_lift (hExit f6 9 _ ⟨_, ()⟩ (by omega) (by simp) (exErr (Or.inr (Or.inr (Or.inl rfl))) (by simp [decodeUtf8At, hb0, hge, hn2', hlead, hb1, ht1, hb2, ht2, he0, ha0])))
    · simp only [decide_eq_false ha0, Bool.false_eq_true, ↓reduceIte]; exact h17 (Nat.le_of_lt hf6) (by simp [he0, ha0])

private theorem lift4B {C : Utf8Ctx} {pos : Nat} {cp0 : BitVec 32} (hv : C.Valid) :
    RLift (envCtx := envCtx) (cfg := cfg) (ab := ab) (tailPost := tailPost) (onExit := onExit) C pos cp0 { entry := 21, bodyBlocks := [21, 22, 23, 24, 25, 26, 27, 28, 29, 30], exits := [3, 9, 31, 32, 33, 34] }
      (BranchPre C pos fun b0 => ¬ b0.toNat < 0x80 ∧ !((b0 &&& 0xE0#8) == 0xC0#8) ∧ !((b0 &&& 0xF0#8) == 0xE0#8) ∧ (b0 &&& 0xF8#8) == 0xF0#8) (exitSinkPre C pos cp0) := by
  rintro fuel args w F ⟨b0, hb0, ⟨hge, hn2, hn3, hlead⟩, rfl, hmem⟩ hExit
  have hlt0 := lt_len_of_some hb0
  have hn2' : ((b0 &&& 0xE0#8) == 0xC0#8) = false := by simpa using hn2
  have hn3' : ((b0 &&& 0xF0#8) == 0xE0#8) = false := by simpa using hn3
  refine iw_drop ?_; rw [hmem]; refine step_blk (by rfl) fun f1 hf1 => ?_
  step_pure; do_store_cp hv; step_pure; do_store_cur hv; step_pure; rw [Utf8Ctx.endPtr]
  step_eof_trail C pos hv hExit 1 h1eq hlt1 hb1 ht1 f1 f2 hf2 (by simp [decodeUtf8At, hb0, hge, hn2', hn3', hlead, List.getElem?_eq_none (show C.buf.length ≤ pos + 1 by omega)]) (by simp [decodeUtf8At, hb0, hge, hn2', hn3', hlead, hb1, ht1])
  refine step_blk (by rfl) fun f3 hf3 => ?_; step_pure; do_store_cur hv; step_pure; do_store_cp hv; step_pure
  step_eof_trail C pos hv hExit 2 h2eq hlt2 hb2 ht2 f3 f4 hf4 (by simp [decodeUtf8At, hb0, hge, hn2', hn3', hlead, hb1, ht1, List.getElem?_eq_none (show C.buf.length ≤ pos + 2 by omega)]) (by simp [decodeUtf8At, hb0, hge, hn2', hn3', hlead, hb1, ht1, hb2, ht2])
  refine step_blk (by rfl) fun f5 hf5 => ?_; step_pure; do_store_cur hv; step_pure; do_store_cp hv; step_pure
  step_eof_trail C pos hv hExit 3 h3eq hlt3 hb3 ht3 f5 f6 hf6 (by simp [decodeUtf8At, hb0, hge, hn2', hn3', hlead, hb1, ht1, hb2, ht2, List.getElem?_eq_none (show C.buf.length ≤ pos + 3 by omega)]) (by simp [decodeUtf8At, hb0, hge, hn2', hn3', hlead, hb1, ht1, hb2, ht2, hb3, ht3])
  refine step_blk (by rfl) fun f7 hf7 => ?_; step_pure; do_store_cp hv; step_pure; rw [bv8_pack4_eq]
  have h29 : ∀ {f}, f ≤ f7 → (b0 == 0xF0#8 && decide (C.buf[pos + 1].toNat < 0x90)) = false →
      (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (C.mem (C.bufBase + BitVec.ofNat 64 (pos + 3)) (packUtf8_4 b0 C.buf[pos + 1] C.buf[pos + 2] C.buf[pos + 3])) ∗ F) ⊢
        WBlk (envCtx := envCtx) (cfg := cfg) (ab := ab) (tailPost := tailPost) (onExit := onExit) C pos cp0 f 29
          [.int .w64 C.itAddr, .int .w64 C.cpAddr, .int .w64 (C.bufBase + BitVec.ofNat 64 pos), .int .w64 ((b0.zeroExtend 32).zeroExtend 64), .int .w64 (C.bufBase + BitVec.ofNat 64 (pos + 3)), .int .w64 ((C.buf[pos + 1].zeroExtend 32).zeroExtend 64)] := by
    intro f hf hnoov; refine step_blk (by rfl) fun f8 hf8 => ?_; step_pure
    have h30 : ∀ (hf4 : (b0 == 0xF4#8 && decide (C.buf[pos + 1].toNat ≥ 0x90)) = false),
        (interp (L := AtomSep.IPM.instIpmLogicAtomSep) (C.mem (C.bufBase + BitVec.ofNat 64 (pos + 3)) (packUtf8_4 b0 C.buf[pos + 1] C.buf[pos + 2] C.buf[pos + 3])) ∗ F) ⊢
          WBlk (envCtx := envCtx) (cfg := cfg) (ab := ab) (tailPost := tailPost) (onExit := onExit) C pos cp0 f8 30
            [.int .w64 C.itAddr, .int .w64 C.cpAddr, .int .w64 (C.bufBase + BitVec.ofNat 64 pos), .int .w64 ((b0.zeroExtend 32).zeroExtend 64), .int .w64 (C.bufBase + BitVec.ofNat 64 (pos + 3)), .int .w64 5#64] := by
      intro hf4; refine step_blk (by rfl) fun f9 hf9 => ?_; step_pure; rw [bv8_4b_le_f4 b0]
      by_cases hgtf4 : b0.toNat > 0xF4
      · simp only [decide_eq_false (not_not_intro hgtf4), Bool.false_eq_true, ↓reduceIte]; exact iw_lift (hExit f9 31 _ ⟨_, ()⟩ (by omega) (by simp) (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, _, _, rfl, rfl, by simp [decodeUtf8At, hb0, hge, hn2', hn3', hlead, hb1, ht1, hb2, ht2, hb3, ht3, hnoov, hf4, hgtf4]⟩))
      · simp only [decide_eq_true hgtf4, ↓reduceIte]; exact iw_lift (hExit f9 3 _ ⟨_, ()⟩ (by omega) (by simp) (exOkEq (adv := 4) (by simp [decodeUtf8At, hb0, hge, hn2', hn3', hlead, hb1, ht1, hb2, ht2, hb3, ht3, hnoov, hf4, hgtf4]) (bv64_add_ofNat C.bufBase (pos + 3) 1)))
    have hf4_eq := bv8_4b_f4_high b0 C.buf[pos + 1]
    cases hc : evalCmpPred .ugt .w32 (C.buf[pos + 1].zeroExtend 32) 0x8f#32
    · rw [hc] at hf4_eq; simp only [Bool.false_and] at hf4_eq; simp only [Bool.false_eq_true, ↓reduceIte]; exact h30 hf4_eq.symm
    rw [hc] at hf4_eq; simp only [Bool.true_and] at hf4_eq; simp only [↓reduceIte]; rw [hf4_eq]
    cases hf4 : (b0 == 0xF4#8 && decide (C.buf[pos + 1].toNat ≥ 0x90))
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact h30 hf4
    · simp only [↓reduceIte]; exact iw_lift (hExit f8 34 _ ⟨_, ()⟩ (by omega) (by simp) (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, _, _, 5#64, rfl, rfl, by decide, by simp [decodeUtf8At, hb0, hge, hn2', hn3', hlead, hb1, ht1, hb2, ht2, hb3, ht3, hnoov, hf4]⟩))
  rw [show evalCmpPred .ne .w32 (b0.zeroExtend 32) 0xf0#32 = !(b0 == 0xF0#8) from bv8_eq_const b0 0xF0#8]
  cases hf0 : (b0 == 0xF0#8)
  · simp only [Bool.not_false, ↓reduceIte]; exact h29 (Nat.le_refl _) (by simp [hf0])
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; refine step_blk (by rfl) fun f8 hf8 => ?_; step_pure
    rw [show evalCmpPred .ult .w32 (C.buf[pos + 1].zeroExtend 32) 144#32 = decide (C.buf[pos + 1].toNat < 0x90) from bv8_ult_const C.buf[pos + 1] 0x90#8]
    by_cases h90 : C.buf[pos + 1].toNat < 0x90
    · simp only [decide_eq_true h90, ↓reduceIte]; exact iw_lift (hExit f8 9 _ ⟨_, ()⟩ (by omega) (by simp) (exErr (Or.inr (Or.inr (Or.inl rfl))) (by simp [decodeUtf8At, hb0, hge, hn2', hn3', hlead, hb1, ht1, hb2, ht2, hb3, ht3, hf0, h90])))
    · simp only [decide_eq_false h90, Bool.false_eq_true, ↓reduceIte]; exact h29 (Nat.le_of_lt hf8) (by simp [hf0, h90])

/-- End-to-end `RegionLift` for all 36 blocks of `utf8DecodeStep_raised` (`entry := 0`, `exits := []`),
composing dispatch (`0 -> 1 -> 5 -> 10 -> 20`), branch sub-regions (`lift1B..lift4B`), and
shared exit sinks (`liftExitSink`) via `regionLift_seq`. -/
public theorem utf8DecodeStep_regionLift {C : Utf8Ctx} {pos : Nat} {cp0 : BitVec 32} (hpos : pos ≤ C.buf.length) (hv : C.Valid) :
    RegionLift arm64V4Arch .erased envCtx cfg utf8DecodeStep_raised ab ((utf8DecodeStepSpec C pos cp0).post []) tailPost onExit
      (ShallowState.unit (Prop_ := SepProp)) { entry := 0, bodyBlocks := [], exits := [] }
      (fun args w => args = [.int .w64 C.itAddr, .int .w64 C.endPtr, .int .w64 C.cpAddr] ∧
        w.mem = C.mem (C.bufBase + BitVec.ofNat 64 pos) cp0) (fun _ _ _ => False) := by
  let dispatchPost : RegionPost Unit := fun b args w =>
    (b = 4 ∧ exitSinkPre C pos cp0 4 args w) ∨ (b = 35 ∧ exitSinkPre C pos cp0 35 args w) ∨
    (b = 2 ∧ ∃ b0, C.buf[pos]? = some b0 ∧ b0.toNat < 0x80 ∧
      args = [.int .w64 C.itAddr, .int .w64 C.cpAddr, .int .w64 (C.bufBase + BitVec.ofNat 64 pos), .int .w64 ((b0.zeroExtend 32).zeroExtend 64)] ∧
      w.mem = C.mem (C.bufBase + BitVec.ofNat 64 pos) 0#32) ∨
    (b = 6 ∧ BranchPre C pos (fun b0 => ¬ b0.toNat < 0x80 ∧ (b0 &&& 0xE0#8) == 0xC0#8) args w) ∨
    (b = 11 ∧ BranchPre C pos (fun b0 => ¬ b0.toNat < 0x80 ∧ !((b0 &&& 0xE0#8) == 0xC0#8) ∧ (b0 &&& 0xF0#8) == 0xE0#8) args w) ∨
    (b = 21 ∧ BranchPre C pos (fun b0 => ¬ b0.toNat < 0x80 ∧ !((b0 &&& 0xE0#8) == 0xC0#8) ∧ !((b0 &&& 0xF0#8) == 0xE0#8) ∧ (b0 &&& 0xF8#8) == 0xF0#8) args w)
  have hDispatch : RLift (envCtx := envCtx) (cfg := cfg) (ab := ab) (tailPost := tailPost) (onExit := onExit) C pos cp0
      { entry := 0, bodyBlocks := [0, 1, 5, 10, 20], exits := [4, 2, 6, 11, 21, 35] }
      (fun args w => args = [.int .w64 C.itAddr, .int .w64 C.endPtr, .int .w64 C.cpAddr] ∧ w.mem = C.mem (C.bufBase + BitVec.ofNat 64 pos) cp0) dispatchPost := by
    rintro fuel args w F ⟨rfl, hmem⟩ hExit; refine iw_drop ?_; rw [hmem]
    refine step_blk (by rfl) fun f1 hf1 => ?_; step_pure; do_load_cur hv; step_pure; rw [Utf8Ctx.endPtr, curPtr_eq_end_iff hv.bufNoWrap hpos]
    by_cases heof : pos = C.buf.length
    · simp only [decide_eq_true heof, ↓reduceIte]; exact iw_lift (hExit f1 4 [] ⟨_, ()⟩ (Nat.le_of_lt hf1) (by simp) (Or.inl ⟨rfl, Or.inr (Or.inl ⟨rfl, rfl, rfl, by simp [decodeUtf8At, List.getElem?_eq_none (show C.buf.length ≤ pos by omega)]⟩)⟩))
    simp only [decide_eq_false heof, Bool.false_eq_true, ↓reduceIte]
    have hlt0 : pos < C.buf.length := by omega
    have hb0 := List.getElem?_eq_getElem hlt0
    refine step_blk (by rfl) fun f2 hf2 => ?_; step_pure; do_store_cp hv; do_load_byte hv hlt0; step_pure; rw [bv8_sext32_msb C.buf[pos]]
    by_cases hascii : C.buf[pos].toNat < 0x80
    · simp only [decide_eq_false (not_not_intro hascii), Bool.false_eq_true, ↓reduceIte]; exact iw_lift (hExit f2 2 _ ⟨_, ()⟩ (by omega) (by simp) (Or.inr <| Or.inr <| Or.inl ⟨rfl, C.buf[pos], hb0, hascii, rfl, rfl⟩))
    simp only [decide_eq_true hascii, ↓reduceIte]
    refine step_blk (by rfl) fun f3 hf3 => ?_; step_pure
    rw [show evalCmpPred .ne .w32 (C.buf[pos].zeroExtend 32 &&& 0xe0#32) 0xc0#32 = !((C.buf[pos] &&& 0xE0#8) == 0xC0#8) from bv8_mask_eq C.buf[pos] 0xE0#8 0xC0#8]
    cases h2b : ((C.buf[pos] &&& 0xE0#8) == 0xC0#8)
    · simp only [Bool.not_false, ↓reduceIte]; refine step_blk (by rfl) fun f4 hf4 => ?_; step_pure
      rw [show evalCmpPred .ne .w32 (C.buf[pos].zeroExtend 32 &&& 0xf0#32) 0xe0#32 = !((C.buf[pos] &&& 0xF0#8) == 0xE0#8) from bv8_mask_eq C.buf[pos] 0xF0#8 0xE0#8]
      cases h3b : ((C.buf[pos] &&& 0xF0#8) == 0xE0#8)
      · simp only [Bool.not_false, ↓reduceIte]; refine step_blk (by rfl) fun f5 hf5 => ?_; step_pure
        rw [show evalCmpPred .ne .w32 (C.buf[pos].zeroExtend 32 &&& 0xf8#32) 0xf0#32 = !((C.buf[pos] &&& 0xF8#8) == 0xF0#8) from bv8_mask_eq C.buf[pos] 0xF8#8 0xF0#8]
        cases h4b : ((C.buf[pos] &&& 0xF8#8) == 0xF0#8)
        · simp only [Bool.not_false, ↓reduceIte]; exact iw_lift (hExit f5 35 _ ⟨_, ()⟩ (by omega) (by simp) (Or.inr <| Or.inl ⟨rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by simp [decodeUtf8At, hb0, hascii, h2b, h3b, h4b]⟩))⟩))
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact iw_lift (hExit f5 21 _ ⟨_, ()⟩ (by omega) (by simp) (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨rfl, C.buf[pos], hb0, ⟨hascii, by simp [h2b], by simp [h3b], h4b⟩, rfl, rfl⟩))
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact iw_lift (hExit f4 11 _ ⟨_, ()⟩ (by omega) (by simp) (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, C.buf[pos], hb0, ⟨hascii, by simp [h2b], h3b⟩, rfl, rfl⟩))
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact iw_lift (hExit f3 6 _ ⟨_, ()⟩ (by omega) (by simp) (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨rfl, C.buf[pos], hb0, ⟨hascii, h2b⟩, rfl, rfl⟩))
  change RLift (envCtx := envCtx) (cfg := cfg) (ab := ab) (tailPost := tailPost) (onExit := onExit) C pos cp0 _ _ _
  refine regionLift_seq (rv₁ := { entry := 0, bodyBlocks := [0, 1, 5, 10, 20], exits := [4, 2, 6, 11, 21, 35] }) rfl hDispatch fun b hb => ?_
  have closeExits : ∀ {rv : RegionView} {preB},
      RLift (envCtx := envCtx) (cfg := cfg) (ab := ab) (tailPost := tailPost) (onExit := onExit) C pos cp0 rv preB (exitSinkPre C pos cp0) →
      RLift (envCtx := envCtx) (cfg := cfg) (ab := ab) (tailPost := tailPost) (onExit := onExit) C pos cp0 { entry := rv.entry, bodyBlocks := [], exits := [] } preB (fun _ _ _ => False) :=
    fun {rv} _ hR => regionLift_seq (rv₁ := rv) rfl hR fun b' _ => liftExitSink hv b'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact regionLift_weaken (liftExitSink hv 4) (fun _ _ h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | cases h) (fun _ _ _ h => by cases h)
  · exact regionLift_weaken (closeExits (lift1B hv)) (fun _ _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | cases h) (fun _ _ _ h => by cases h)
  · exact regionLift_weaken (closeExits (lift2B hv)) (fun _ _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | cases h) (fun _ _ _ h => by cases h)
  · exact regionLift_weaken (closeExits (lift3B hv)) (fun _ _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> first | exact h | cases h) (fun _ _ _ h => by cases h)
  · exact regionLift_weaken (closeExits (lift4B hv)) (fun _ _ h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;> first | exact h | cases h) (fun _ _ _ h => by cases h)
  · exact regionLift_weaken (liftExitSink hv 35) (fun _ _ h => by rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | cases h) (fun _ _ _ h => by cases h)

end Stepping

end ProofLib.Arm64.Testing.V4.Pilots.Utf8DecodeRegions
