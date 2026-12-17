/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad -- proof-setup: allow-public-import
import ProofLib.IPM

/-!
# Reflective Straight-Line Block Simulator for NEON Keccak (`KeccakNeonBlockSim`)

Computational-reflection symbolic executor for straight-line `LowIR` blocks across
`keccak2<136, 0x06>`, `keccak2<136, 0x1f>`, and `keccak2<72, 0x06>` (lane loads/stores,
final-block padding + rate XOR, `ld2` deinterleaving, and output squeezing), discharging
50–180 op blocks via `decide +kernel` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonBlockSim

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Entails emp ptsTo ptsToUninit ptsTo_append ptsToUninit_add subPState
  sepConj_assoc sepConj_comm sepConj_emp
)
open VDec.IR (AllocaId BasicBlock Op PureOp Val envGet envGetList evalPureOp)
open VDec.V2 (
  CallCfg wpBlock wpBlock_step wpOps wpOps_pure wpOps_load wpOps_loadD
  wpOps_loadQ wpOps_loadPairQ wpOps_loadVecN wpOps_store_full wpOps_storeQ_full
  wpOps_storeQ_uninit wpOps_storePairQ_full wpOps_storePairQ_split_uninit wpTerm
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakZeroState keccakExtractRate unpackLane64
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccakXorBlock dualLane dualLane_zero packDualState
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermuteBase (
  keccakLastBlock keccakLastBlock_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonPermute (
  KParamDesc KExitDesc evalLoopParams evalLoopExitArgs
  scratchSlot128 ptsTo_to_scratchSlot128 scratchSlot128_bupd_uninit loopSlotsProp
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (
  padPreLast padPreLast_length padPreLast_or_eq_keccakLastBlock word128OfBytesLE_padPreLast_take
  ptsTo_split_drop dualLane_keccakXorBlock_ge xor_zip1_dualLane_comm xor_zip2_dualLane
  xor_ld1_dualLane_comm ld2_2d_s0_eq_zip1 ld2_2d_s1_eq_zip2 zip_dualLanes_eq uninit16_elim_scratch
)

/-! ## 1. Generic `ptsToUninit` Chunks, `wpOps_append`, & Rate-Parametric Tail Merge -/

theorem ipm_cut (P : SepProp) {Q : SepProp} : (P ∗ (P -∗ Q)) ⊢ Q := by
  iStart as [hp hq]; iApply hq; iExact hp

theorem wpOps_append {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} (ops1 ops2 : List Op) (env : List Val)
    (K : List Val → SepProp) :
    wpOps onExit cfg ab ops1 env (fun env' => wpOps onExit cfg ab ops2 env' K) ⊢
    wpOps onExit cfg ab (ops1 ++ ops2) env K := by
  induction ops1 generalizing env with
  | nil =>
    cases ops2 <;> exact VDec.V2.wpModalG_idem (L := VDec.V2.arm64V2Arch.logic) _
  | cons _ _ ih =>
    simp only [List.cons_append]; exact VDec.V2.wpOp_mono (fun env' => ih env')

/-- Contiguous list of `ptsToUninit` chunks starting at `base + off`. -/
@[expose] def uninitChunks (base : BitVec 64) (off : Nat) : List Nat → SepProp
  | [] => emp
  | [n] => ptsToUninit (base + BitVec.ofNat 64 off) n
  | n :: m :: rest =>
    ptsToUninit (base + BitVec.ofNat 64 off) n ∗ uninitChunks base (off + n) (m :: rest)

theorem ptsToUninit_eq_chunks (base : BitVec 64) (off : Nat) :
    ∀ (sizes : List Nat), sizes ≠ [] → sizes.sum ≤ 2 ^ 64 →
      ptsToUninit (base + BitVec.ofNat 64 off) sizes.sum = uninitChunks base off sizes
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by simp [uninitChunks]
  | n :: m :: rest, _, hsum => by
    have h1 : n + (m :: rest).sum ≤ 2 ^ 64 := by simpa [List.sum_cons] using hsum
    rw [show (n :: m :: rest).sum = n + (m :: rest).sum from rfl,
      ptsToUninit_add h1, AtomSep.atomAddr_add_off_add,
      ptsToUninit_eq_chunks base (off + n) (m :: rest) (List.cons_ne_nil _ _) (by omega)]
    rfl

private theorem pad1Pre_length_eq {rateLanes : Nat} (hr : 1 ≤ rateLanes) (ds : BitVec 8)
    (msg : List (BitVec 8)) :
    let rateBytes := 8 * rateLanes
    (padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))).length = rateBytes := by
  dsimp only
  have hdiv : (msg.length / (8 * rateLanes)) * (8 * rateLanes) + msg.length % (8 * rateLanes) = msg.length := by
    have := Nat.div_add_mod msg.length (8 * rateLanes); rw [Nat.mul_comm] at this; exact this
  exact padPreLast_length ds _ (by
    rw [show (msg.drop _).length = msg.length % (8 * rateLanes) by simp; omega]
    exact Nat.mod_lt _ (by omega))

private theorem pad_merge_tail8_rate {rateLanes : Nat} (hr1 : 1 ≤ rateLanes)
    (hr2 : rateLanes ≤ 25) (pad : BitVec 64) {ds : BitVec 8}
    (hds : ds &&& 0x80#8 = 0#8) (msg : List (BitVec 8)) :
    let rateBytes := 8 * rateLanes
    let lastOff := 8 * (rateLanes - 1)
    let rem := msg.drop ((msg.length / rateBytes) * rateBytes)
    let pre := padPreLast rateBytes ds rem
    (ptsTo pad .full ((pre.take (rateBytes - 1)).drop lastOff) ∗
     ptsTo (pad + 7#64) .full [pre.getD (rateBytes - 1) 0#8 ||| 0x80#8]) =
    ptsTo pad .full (leBytes64 (word64OfBytesLE (keccakLastBlock rateBytes ds msg) lastOff)) := by
  dsimp only
  set rateBytes := 8 * rateLanes
  set lastOff := 8 * (rateLanes - 1)
  set pre := padPreLast rateBytes ds (msg.drop ((msg.length / rateBytes) * rateBytes))
  have hpre_len : pre.length = rateBytes := pad1Pre_length_eq hr1 ds msg
  have h7 : ((pre.take (rateBytes - 1)).drop lastOff).length = 7 := by simp [hpre_len]; omega
  rw [show pad + 7#64 = pad + BitVec.ofNat 64 ((pre.take (rateBytes - 1)).drop lastOff).length by
      rw [h7], ← ptsTo_append (by simp [h7])]
  congr 1
  have hblk_len := keccakLastBlock_length rateBytes ds msg
  conv =>
    rhs
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.take_of_length_le (by rw [List.length_drop, hblk_len]; omega),
      ← padPreLast_or_eq_keccakLastBlock (rateBytes := rateBytes) (by omega) hds msg]
  exact (List.drop_append_of_le_length (by rw [List.length_take, hpre_len]; omega)).symm

/-! ## 2. Symbolic Value, Memory-Slot, & Block-Step Model -/

/-- Named base pointer for symbolic memory addresses. -/
inductive BBase where
  | ab0
  | pass (idx : Nat)

@[expose] def BBase.beq : BBase → BBase → Bool
  | .ab0, .ab0 => true
  | .pass i, .pass j => i == j
  | _, _ => false

instance : BEq BBase := ⟨BBase.beq⟩

instance : LawfulBEq BBase where
  eq_of_beq {a b} h := by cases a <;> cases b <;> simp [BEq.beq, BBase.beq] at h ⊢; exact h
  rfl {a} := by cases a <;> simp [BEq.beq, BBase.beq]

/-- Symbolic 128-bit NEON vector expression in non-permute Keccak blocks. -/
inductive B128 where
  | lane (i : Nat)
  | xored (i : Nat)
  | blk (is1 : Bool) (off : Nat)
  | zip (isHi : Bool) (off : Nat)
  | blk0Tail
  | ld1Tail
  | sqz (is1 : Bool) (pair : Nat)

@[expose] def B128.beq : B128 → B128 → Bool
  | .lane i, .lane j | .xored i, .xored j => i == j
  | .blk b1 o1, .blk b2 o2 | .zip b1 o1, .zip b2 o2 | .sqz b1 o1, .sqz b2 o2 =>
    b1 == b2 && o1 == o2
  | .blk0Tail, .blk0Tail | .ld1Tail, .ld1Tail => true
  | _, _ => false

instance : BEq B128 := ⟨B128.beq⟩

instance : LawfulBEq B128 where
  eq_of_beq {a b} h := by cases a <;> cases b <;> simp [BEq.beq, B128.beq] at h ⊢ <;> exact h
  rfl {a} := by cases a <;> simp [BEq.beq, B128.beq]

/-- Symbolic `LowIR` SSA value. -/
inductive BVal where
  | ptr (base : BBase) (off : BitVec 64)
  | const64 (v : BitVec 64)
  | const32 (v : BitVec 32)
  | pass (idx : Nat)
  | passAdd (idx : Nat) (c : BitVec 64)
  | passSub (idx : Nat) (c : BitVec 64) (qIdx : Nat)
  | flagsSub (idx : Nat) (c : BitVec 64) (qIdx : Nat)
  | pad1Byte
  | pad1ByteOr80
  | blk1Tail64
  | v128 (e : B128)

@[expose] def BVal.beq : BVal → BVal → Bool
  | .ptr b1 o1, .ptr b2 o2 => b1 == b2 && o1 == o2
  | .const64 v1, .const64 v2 => v1 == v2
  | .const32 v1, .const32 v2 => v1 == v2
  | .pass i1, .pass i2 => i1 == i2
  | .passAdd i1 c1, .passAdd i2 c2 => i1 == i2 && c1 == c2
  | .passSub i1 c1 q1, .passSub i2 c2 q2
  | .flagsSub i1 c1 q1, .flagsSub i2 c2 q2 => i1 == i2 && c1 == c2 && q1 == q2
  | .pad1Byte, .pad1Byte | .pad1ByteOr80, .pad1ByteOr80 | .blk1Tail64, .blk1Tail64 => true
  | .v128 e1, .v128 e2 => e1 == e2
  | _, _ => false

instance : BEq BVal := ⟨BVal.beq⟩

instance : LawfulBEq BVal where
  eq_of_beq {a b} h := by
    change BVal.beq a b = true at h
    cases a <;> cases b <;> simp only [BVal.beq, Bool.and_eq_true, beq_iff_eq] at h <;>
      first | exact False.elim (Bool.noConfusion h) | simp [h]
  rfl {a} := by
    change BVal.beq a a = true
    cases a <;> simp only [BVal.beq, beq_self_eq_true, Bool.and_self]

/-- Symbolic memory slot contents at `(base, off)`. -/
inductive BSlot where
  | q128 (e : B128)
  | scr
  | u16
  | d64 (is1 : Bool)
  | pad1PreTail

@[expose] def BSlot.beq : BSlot → BSlot → Bool
  | .q128 e1, .q128 e2 => e1 == e2
  | .scr, .scr | .u16, .u16 | .pad1PreTail, .pad1PreTail => true
  | .d64 b1, .d64 b2 => b1 == b2
  | _, _ => false

instance : BEq BSlot := ⟨BSlot.beq⟩

instance : LawfulBEq BSlot where
  eq_of_beq {a b} h := by
    change BSlot.beq a b = true at h
    cases a <;> cases b <;> simp only [BSlot.beq, beq_iff_eq] at h <;>
      first | exact False.elim (Bool.noConfusion h) | simp [h]
  rfl {a} := by
    change BSlot.beq a a = true
    cases a <;> simp only [BSlot.beq, beq_self_eq_true]

/-- Concrete semantic parameters shared across a simulated block. -/
structure BSemCtx where
  rateLanes : Nat
  ds : BitVec 8
  ab0 : BitVec 64
  s0 : KeccakState
  s1 : KeccakState
  msg0 : List (BitVec 8)
  msg1 : List (BitVec 8)
  pass64 : List (BitVec 64)

@[expose] def BSemCtx.rateBytes (c : BSemCtx) : Nat := 8 * c.rateLanes
@[expose] def BSemCtx.lastOff (c : BSemCtx) : Nat := 8 * (c.rateLanes - 1)
@[expose] def BSemCtx.blk0 (c : BSemCtx) : List (BitVec 8) :=
  keccakLastBlock c.rateBytes c.ds c.msg0
@[expose] def BSemCtx.blk1 (c : BSemCtx) : List (BitVec 8) :=
  keccakLastBlock c.rateBytes c.ds c.msg1
@[expose] def BSemCtx.pad1Pre (c : BSemCtx) : List (BitVec 8) :=
  padPreLast c.rateBytes c.ds (c.msg1.drop ((c.msg1.length / c.rateBytes) * c.rateBytes))
@[expose] def BSemCtx.s0' (c : BSemCtx) : KeccakState := keccakXorBlock c.rateLanes c.s0 c.blk0
@[expose] def BSemCtx.s1' (c : BSemCtx) : KeccakState := keccakXorBlock c.rateLanes c.s1 c.blk1

@[expose] def BBase.denote (c : BSemCtx) : BBase → BitVec 64
  | .ab0 => c.ab0
  | .pass i => c.pass64.getD i 0#64

@[expose] def B128.denote (c : BSemCtx) : B128 → BitVec 128
  | .lane i => dualLane c.s0 c.s1 i
  | .xored i => dualLane c.s0' c.s1' i
  | .blk false off => word128OfBytesLE c.blk0 off
  | .blk true off => word128OfBytesLE c.blk1 off
  | .zip isHi off =>
    VDec.IR.evalSimdPermuteVal true 3#2 (if isHi then 7#3 else 3#3)
      (word128OfBytesLE c.blk0 off) (word128OfBytesLE c.blk1 off)
  | .blk0Tail => (word64OfBytesLE c.blk0 c.lastOff).zeroExtend 128
  | .ld1Tail =>
    Arm64.setSimdLane ((word64OfBytesLE c.blk0 c.lastOff).zeroExtend 128) 64 1
      ((word64OfBytesLE c.blk1 c.lastOff).zeroExtend 128)
  | .sqz is1 p =>
    VDec.IR.evalSimdPermuteVal true 3#2 (if is1 then 7#3 else 3#3)
      (dualLane c.s0 c.s1 (2 * p)) (dualLane c.s0 c.s1 (2 * p + 1))

@[expose] def BVal.denote (c : BSemCtx) : BVal → Val
  | .ptr b off => .i64 (b.denote c + off)
  | .const64 v => .i64 v
  | .const32 v => .i32 v
  | .pass i => .i64 (c.pass64.getD i 0#64)
  | .passAdd i k => .i64 (c.pass64.getD i 0#64 + k)
  | .passSub i k q => .i64 ((c.pass64.getD i 0#64 + k) - c.pass64.getD q 0#64)
  | .flagsSub i k q => .flags (subPState (c.pass64.getD i 0#64 + k) (c.pass64.getD q 0#64))
  | .pad1Byte => .i32 ((c.pad1Pre.getD (c.rateBytes - 1) 0#8).zeroExtend 32)
  | .pad1ByteOr80 => .i32 (((c.pad1Pre.getD (c.rateBytes - 1) 0#8).zeroExtend 32) ||| 0x80#32)
  | .blk1Tail64 => .i64 (word64OfBytesLE c.blk1 c.lastOff)
  | .v128 e => .v128 (e.denote c)

@[expose] def BSlot.denote (c : BSemCtx) (addr : BitVec 64) : BSlot → SepProp
  | .q128 e => ptsTo addr .full (leBytes128 (e.denote c))
  | .scr => scratchSlot128 addr
  | .u16 => ptsToUninit addr 16
  | .d64 false => ptsTo addr .full (leBytes64 (word64OfBytesLE c.blk0 c.lastOff))
  | .d64 true => ptsTo addr .full (leBytes64 (word64OfBytesLE c.blk1 c.lastOff))
  | .pad1PreTail =>
    ptsTo addr .full ((c.pad1Pre.take (c.rateBytes - 1)).drop c.lastOff) ∗
    ptsTo (addr + 7#64) .full [c.pad1Pre.getD (c.rateBytes - 1) 0#8]

@[expose] def bSlotsProp (c : BSemCtx) : List (BBase × BitVec 64 × BSlot) → SepProp
  | [] => emp
  | (b, off, s) :: rest => s.denote c (b.denote c + off) ∗ bSlotsProp c rest

theorem bSlotsProp_append (c : BSemCtx) (xs ys : List (BBase × BitVec 64 × BSlot)) :
    bSlotsProp c (xs ++ ys) = (bSlotsProp c xs ∗ bSlotsProp c ys) := by
  induction xs with
  | nil => rw [List.nil_append, bSlotsProp, sepConj_comm, sepConj_emp]
  | cons hd tl ih => rcases hd with ⟨b, off, s⟩; simp only [List.cons_append, bSlotsProp, ih, sepConj_assoc]

@[expose] def bEnvGet : List BVal → Nat → BVal
  | [], _ => .const64 0#64
  | v :: _, 0 => v
  | _ :: rest, i + 1 => bEnvGet rest i

private theorem denote_bEnvGet (c : BSemCtx) (env : List BVal) (i : Nat) :
    envGet (env.map (BVal.denote c)) i = (bEnvGet env i).denote c := by
  induction env generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih j

private theorem map_bEnvGet_eq (c : BSemCtx) (env : List BVal) (idxs : List Nat) :
    (idxs.map (bEnvGet env)).map (BVal.denote c) = envGetList (env.map (BVal.denote c)) idxs := by
  induction idxs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, envGetList, ih, denote_bEnvGet]

@[expose] def combineXorLane (rateLanes : Nat) (isZero : Bool) (i : Nat) : B128 → Option B128
  | .zip isHi off =>
    if isZero then
      let k := 2 * (off / 16) + if isHi then 1 else 0
      if k < rateLanes && 16 * (off / 16) == off then some (.xored k) else none
    else if i < rateLanes && 16 * (i / 2) == off && (i % 2 == 1) == isHi then some (.xored i) else none
  | .ld1Tail =>
    if isZero then if 1 ≤ rateLanes then some (.xored (rateLanes - 1)) else none
    else if i + 1 == rateLanes then some (.xored i) else none
  | _ => none

@[expose] def combineXor (rateLanes : Nat) (isZero : Bool := false) : B128 → B128 → Option B128
  | .lane i, b => combineXorLane rateLanes isZero i b
  | a, .lane i => combineXorLane rateLanes isZero i a
  | _, _ => none

@[expose] def isZero64 : BVal → Bool | .const64 v => v == 0#64 | _ => false

@[expose] def isI64Val : BVal → Bool
  | .ptr _ _ | .const64 _ | .pass _ | .passAdd _ _ | .passSub _ _ _ | .blk1Tail64 => true
  | _ => false

@[expose] def simBlockPure (rateLanes : Nat) (isZero : Bool) (op : PureOp) (args : List BVal) :
    Option BVal :=
  match op with
  | .allocaAddr slot n =>
    if slot == 0 && args.isEmpty then some (.ptr .ab0 (BitVec.ofInt 64 n)) else none
  | .const64 v => if args.isEmpty then some (.const64 v) else none
  | .const32 v => if args.isEmpty then some (.const32 v) else none
  | .add64 =>
    match args with
    | [.ptr b off, .const64 k] => some (.ptr b (off + k))
    | [.pass i, .const64 k] => some (if k == 0#64 then .pass i else .passAdd i k)
    | _ => none
  | .or64 =>
    match args with
    | [a, b] =>
      if isZero64 a && isI64Val b then some b
      else if isZero64 b && isI64Val a then some a else none
    | _ => none
  | .sub64 => match args with | [.passAdd i k, .pass q] => some (.passSub i k q) | _ => none
  | .subFlags64 => match args with | [.passAdd i k, .pass q] => some (.flagsSub i k q) | _ => none
  | .or32 =>
    match args with
    | [.pad1Byte, .const32 k] | [.const32 k, .pad1Byte] =>
      if k == 0x80#32 then some .pad1ByteOr80 else none
    | _ => none
  | .simdPermute q size opc =>
    if q && size == 3#2 && (opc == 3#3 || opc == 7#3) then
      let isHi := opc == 7#3
      match args with
      | [.v128 (.blk false off1), .v128 (.blk true off2)] =>
        if off1 == off2 then some (.v128 (.zip isHi off1)) else none
      | [.v128 (.lane i), .v128 (.lane j)] =>
        if i % 2 == 0 && j == i + 1 then some (.v128 (.sqz isHi (i / 2))) else none
      | _ => none
    else none
  | .simdDeinterleave q size selem sIdx =>
    if q && size == 3#2 && selem == 2 && (sIdx == 0 || sIdx == 1) then
      match args with
      | [.v128 (.lane i), .v128 (.lane j)] =>
        if i % 2 == 0 && j == i + 1 then some (.v128 (.sqz (sIdx == 1) (i / 2))) else none
      | _ => none
    else none
  | .simdSetLane elemBytes idx =>
    if elemBytes == 8 && idx == 1 then
      match args with | [.v128 .blk0Tail, .blk1Tail64] => some (.v128 .ld1Tail) | _ => none
    else none
  | .simdThreeSame q u size opc =>
    if q && u && size == 0#2 && opc == 3#5 then
      match args with | [.v128 a, .v128 b] => (combineXor rateLanes isZero a b).map .v128 | _ => none
    else none
  | _ => none

private theorem isZero64_eq (c : BSemCtx) {v : BVal} (hv : isZero64 v = true) :
    v.denote c = .i64 0#64 := by
  cases v with | const64 _ => simp only [isZero64, beq_iff_eq] at hv; subst hv; rfl | _ => cases hv

private theorem isI64Val_eq (c : BSemCtx) {v : BVal} (hv : isI64Val v = true) :
    ∃ x : BitVec 64, v.denote c = .i64 x := by
  cases v with
  | ptr _ _ | const64 _ | pass _ | passAdd _ _ | passSub _ _ _ | blk1Tail64 => exact ⟨_, rfl⟩
  | _ => cases hv

private theorem dualLane_eq_of_isZero (c : BSemCtx) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    (i j : Nat) (h : (i == j || isZero) = true) :
    dualLane c.s0 c.s1 i = dualLane c.s0 c.s1 j := by
  rcases Bool.or_eq_true_iff.mp h with hij | hiz
  · rw [eq_of_beq hij]
  · rcases hz hiz with ⟨hs0, hs1⟩; simp [hs0, hs1]

private theorem combineXorLane_sound (c : BSemCtx) (hr : c.rateLanes ≤ 25) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    (i : Nat) {b res : B128} (h : combineXorLane c.rateLanes isZero i b = some res) :
    VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 ((B128.lane i).denote c) (b.denote c) 0#128 =
      res.denote c := by
  cases b with
  | zip isHi off =>
    dsimp only [combineXorLane] at h
    cases isZero <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
    · split at h; swap; · cases h
      rename_i hc; cases h
      dsimp only [B128.denote, BSemCtx.s0', BSemCtx.s1']; cases isHi
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, beq_eq_false_iff_ne] at hc
        exact xor_zip1_dualLane_comm hr c.s0 c.s1 c.blk0 c.blk1 off i (by omega) hc.1.1
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        exact xor_zip2_dualLane hr c.s0 c.s1 c.blk0 c.blk1 off i (by omega) hc.1.1
    · cases isHi <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;>
        (split at h; swap; · cases h)
      · rename_i hc; cases h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        dsimp only [B128.denote, BSemCtx.s0', BSemCtx.s1']
        rw [dualLane_eq_of_isZero c hz i (2 * (off / 16) + 0) (by simp)]
        exact xor_zip1_dualLane_comm hr c.s0 c.s1 c.blk0 c.blk1 off _ (by omega) hc.1
      · rename_i hc; cases h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        dsimp only [B128.denote, BSemCtx.s0', BSemCtx.s1']
        rw [dualLane_eq_of_isZero c hz i (2 * (off / 16) + 1) (by simp)]
        exact xor_zip2_dualLane hr c.s0 c.s1 c.blk0 c.blk1 off _ (by omega) hc.1
  | ld1Tail =>
    dsimp only [combineXorLane] at h
    cases isZero <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> (split at h; swap; · cases h)
    · rename_i hc; simp only [beq_iff_eq] at hc; cases h
      exact xor_ld1_dualLane_comm hr c.s0 c.s1 c.blk0 c.blk1 c.lastOff i
        (by simp [BSemCtx.lastOff]; omega) (by omega)
    · rename_i hc; cases h
      dsimp only [B128.denote, BSemCtx.s0', BSemCtx.s1']
      rw [dualLane_eq_of_isZero c hz i (c.rateLanes - 1) (by simp)]
      exact xor_ld1_dualLane_comm hr c.s0 c.s1 c.blk0 c.blk1 c.lastOff (c.rateLanes - 1)
        (by simp [BSemCtx.lastOff]) (by omega)
  | _ => cases h

private theorem combineXor_sound (c : BSemCtx) (hr : c.rateLanes ≤ 25) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {a b res : B128} (h : combineXor c.rateLanes isZero a b = some res) :
    VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 (a.denote c) (b.denote c) 0#128 = res.denote c := by
  have hcomm : ∀ x y : BitVec 128,
      VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 x y 0#128 =
      VDec.IR.evalSimdThreeSameVal true true 0#2 3#5 y x 0#128 := fun _ _ => BitVec.xor_comm _ _
  cases a with
  | lane i => exact combineXorLane_sound c hr hz i h
  | _ => cases b with | lane i => rw [hcomm]; exact combineXorLane_sound c hr hz i h | _ => cases h

private theorem simBlockPure_sound (c : BSemCtx) (hr : c.rateLanes ≤ 25) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    (symAddr : Nat → BitVec 64) (ab : AllocaId → BitVec 64) (hab0 : ab 0 = c.ab0)
    (op : PureOp) (args : List BVal) (res : BVal)
    (hsim : simBlockPure c.rateLanes isZero op args = some res) :
    evalPureOp symAddr ab op (args.map (BVal.denote c)) = res.denote c := by
  cases op with
  | allocaAddr slot n =>
    dsimp only [simBlockPure] at hsim; split at hsim; swap; · cases hsim
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
    rcases hc with ⟨rfl, rfl⟩; cases hsim
    simp [evalPureOp, BVal.denote, BBase.denote, hab0]
  | const64 v | const32 v =>
    dsimp only [simBlockPure] at hsim; split at hsim; swap; · cases hsim
    rename_i hc; simp only [List.isEmpty_iff] at hc; subst hc; cases hsim; rfl
  | add64 =>
    dsimp only [simBlockPure] at hsim
    match args, hsim with
    | [.ptr b off, .const64 k], h' =>
      cases h'; simp [evalPureOp, BVal.denote, BitVec.add_assoc]
    | [.pass i, .const64 k], h' =>
      cases h'; split
      · rename_i hk; rw [eq_of_beq hk]; simp [evalPureOp, BVal.denote]
      · rfl
  | or64 =>
    dsimp only [simBlockPure] at hsim
    match args, hsim with
    | [a, b], h' =>
      dsimp only at h'; split at h'
      · rename_i h1; simp only [Bool.and_eq_true] at h1; cases h'
        rcases isI64Val_eq c h1.2 with ⟨x, hx⟩
        simp only [List.map, evalPureOp, isZero64_eq c h1.1, hx, Val.as64, BitVec.zero_or]
      · split at h'; swap; · cases h'
        rename_i h2; simp only [Bool.and_eq_true] at h2; cases h'
        rcases isI64Val_eq c h2.2 with ⟨x, hx⟩
        simp only [List.map, evalPureOp, isZero64_eq c h2.1, hx, Val.as64, BitVec.or_zero]
  | sub64 | subFlags64 =>
    dsimp only [simBlockPure] at hsim
    match args, hsim with | [.passAdd _ _, .pass _], h' => cases h'; rfl
  | or32 =>
    dsimp only [simBlockPure] at hsim
    match args, hsim with
    | [.pad1Byte, .const32 k], h' | [.const32 k, .pad1Byte], h' =>
      dsimp only at h'; split at h'; swap; · cases h'
      rename_i hk; rw [eq_of_beq hk]; cases h'
      first | rfl | (simp only [List.map, evalPureOp, BVal.denote, Val.as32, Val.i32.injEq]; exact BitVec.or_comm _ _)
  | simdPermute q size opc =>
    dsimp only [simBlockPure] at hsim; split at hsim; swap; · cases hsim
    rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨⟨rfl, rfl⟩, hopc⟩
    match args, hsim with
    | [.v128 (.blk false off1), .v128 (.blk true off2)], h' =>
      dsimp only at h'; split at h'; swap; · cases h'
      rename_i hoff; have hoff' := eq_of_beq hoff; subst hoff'; cases h'
      rcases hopc with rfl | rfl <;> simp [evalPureOp, BVal.denote, B128.denote]
    | [.v128 (.lane i), .v128 (.lane j)], h' =>
      dsimp only at h'; split at h'; swap; · cases h'
      rename_i hp; simp only [Bool.and_eq_true, beq_iff_eq] at hp; cases h'
      have h2 : 2 * (i / 2) = i := by omega
      rcases hopc with rfl | rfl <;> simp [evalPureOp, BVal.denote, B128.denote, h2, hp.2]
  | simdDeinterleave q size selem sIdx =>
    dsimp only [simBlockPure] at hsim; split at hsim; swap; · cases hsim
    rename_i hc; simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hsIdx⟩
    match args, hsim with
    | [.v128 (.lane i), .v128 (.lane j)], h' =>
      dsimp only at h'; split at h'; swap; · cases h'
      rename_i hp; simp only [Bool.and_eq_true, beq_iff_eq] at hp; cases h'
      have h2 : 2 * (i / 2) = i := by omega
      rcases hsIdx with rfl | rfl
      · simp only [List.map, evalPureOp, BVal.denote, B128.denote, Val.as128, h2, hp.2,
          show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        exact congrArg Val.v128 (ld2_2d_s0_eq_zip1 _ _)
      · simp only [List.map, evalPureOp, BVal.denote, B128.denote, Val.as128, h2, hp.2,
          beq_self_eq_true, ↓reduceIte]
        exact congrArg Val.v128 (ld2_2d_s1_eq_zip2 _ _)
  | simdSetLane elemBytes idx =>
    dsimp only [simBlockPure] at hsim; split at hsim; swap; · cases hsim
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩
    match args, hsim with | [.v128 .blk0Tail, .blk1Tail64], h' => cases h'; rfl
  | simdThreeSame q u size opc =>
    dsimp only [simBlockPure] at hsim; split at hsim; swap; · cases hsim
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
    match args, hsim with
    | [.v128 a, .v128 b], h' =>
      cases hcx : combineXor c.rateLanes isZero a b with
      | none => simp [hcx] at h'
      | some eRes =>
        simp only [hcx, Option.map_some, Option.some.injEq] at h'; subst h'
        exact congrArg Val.v128 (combineXor_sound c hr hz hcx)
  | _ => cases hsim

/-- Pull a matching `(base, off)` slot out of `slots`. -/
@[expose] def bSlotPull (base : BBase) (off : BitVec 64) :
    List (BBase × BitVec 64 × BSlot) → Option (BSlot × List (BBase × BitVec 64 × BSlot))
  | [] => none
  | (b, k, s) :: tl =>
    if b == base && k == off then some (s, tl)
    else (bSlotPull base off tl).map fun (s', rem) => (s', (b, k, s) :: rem)

private theorem bSlotsProp_pull (c : BSemCtx) {base : BBase} {off : BitVec 64}
    {slots rem : List (BBase × BitVec 64 × BSlot)} {s : BSlot}
    (hpull : bSlotPull base off slots = some (s, rem)) :
    bSlotsProp c slots = (s.denote c (base.denote c + off) ∗ bSlotsProp c rem) := by
  induction slots generalizing rem with
  | nil => cases hpull
  | cons hd tl ih =>
    rcases hd with ⟨b, k, s0⟩; unfold bSlotPull at hpull; split at hpull
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, rfl⟩
      injection hpull with hp
      have hs : s0 = s := congrArg Prod.fst hp; have hr : tl = rem := congrArg Prod.snd hp
      subst hs; subst hr; rfl
    · cases htl : bSlotPull base off tl with
      | none => simp [htl] at hpull
      | some p =>
        rcases p with ⟨s', rem'⟩
        simp only [htl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hpull
        rcases hpull with ⟨rfl, rfl⟩; simp only [bSlotsProp, ih htl]
        rw [← sepConj_assoc, sepConj_comm (s0.denote c (b.denote c + k)), sepConj_assoc]

@[expose] def BSlot.isInit16 : BSlot → Bool | .q128 _ | .scr => true | _ => false
@[expose] def BSlot.isWritable16 : BSlot → Bool | .q128 _ | .scr | .u16 => true | _ => false

private theorem bSlot_init16_to_scr (c : BSemCtx) (addr : BitVec 64) {s : BSlot}
    (h : s.isInit16 = true) : s.denote c addr ⊢ scratchSlot128 addr := by
  cases s with | q128 _ => exact ptsTo_to_scratchSlot128 addr _ | scr => exact Entails.rfl | _ => cases h

private theorem wpOps_storeQ_bslot {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} (c : BSemCtx) {aIdx vIdx : Nat} {ops : List Op} {env : List Val}
    {K : List Val → SepProp} {s : BSlot} (hs : s.isWritable16 = true) :
    (s.denote c (envGet env aIdx).as64 ∗
      (ptsTo (envGet env aIdx).as64 .full (leBytes128 (envGet env vIdx).as128) -∗
        wpOps onExit cfg ab ops env K)) ⊢
    wpOps onExit cfg ab (.storeQ aIdx vIdx :: ops) env K := by
  cases s with
  | q128 e => exact wpOps_storeQ_full (AtomSep.Pure.leBytes128_length (e.denote c))
  | scr =>
    dsimp only [BSlot.denote]; unfold scratchSlot128
    iStart as [hscr hk]; iDestruct hscr as ⟨v, hp⟩
    iApply (wpOps_storeQ_full (AtomSep.Pure.leBytes128_length v)); iSplitL [hp]; · iExact hp
    iExact hk
  | u16 => exact wpOps_storeQ_uninit
  | _ => cases hs

private theorem wpOps_storePairQ_bslot {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} (c : BSemCtx) {aIdx v1Idx v2Idx : Nat} {ops : List Op}
    {env : List Val} {K : List Val → SepProp} {s1 s2 : BSlot}
    (hs : ((s1.isInit16 && s2.isInit16) || (s1 == .u16 && s2 == .u16)) = true) :
    (s1.denote c (envGet env aIdx).as64 ∗
     s2.denote c ((envGet env aIdx).as64 + 16#64) ∗
      (ptsTo (envGet env aIdx).as64 .full (leBytes128 (envGet env v1Idx).as128) ∗
       ptsTo ((envGet env aIdx).as64 + 16#64) .full (leBytes128 (envGet env v2Idx).as128) -∗
        wpOps onExit cfg ab ops env K)) ⊢
    wpOps onExit cfg ab (.storePairQ aIdx v1Idx v2Idx :: ops) env K := by
  rcases Bool.or_eq_true_iff.mp hs with hinit | hu
  · simp only [Bool.and_eq_true] at hinit
    iStart as [h1 h2 hk]
    iDestruct (bSlot_init16_to_scr c _ hinit.1) with [h1] as h1
    iDestruct (bSlot_init16_to_scr c _ hinit.2) with [h2] as h2
    unfold scratchSlot128
    iDestruct h1 as ⟨v1, h1⟩; iDestruct h2 as ⟨v2, h2⟩
    iApply (wpOps_storePairQ_full (AtomSep.Pure.leBytes128_length v1) (AtomSep.Pure.leBytes128_length v2))
    iSplitL [h1]; · iExact h1
    iSplitL [h2]; · iExact h2
    iExact hk
  · simp only [Bool.and_eq_true, beq_iff_eq] at hu
    rcases hu with ⟨rfl, rfl⟩; exact wpOps_storePairQ_split_uninit

private theorem decodeVecN_true2_leBytes128 (v1 v2 : BitVec 128) :
    (VDec.IR.decodeVecN true 2 (leBytes128 v1 ++ leBytes128 v2)).reverse = [.v128 v2, .v128 v1] := by
  simp [VDec.IR.decodeVecN, VDec.IR.decodeVecNAux]

/-- Pull a pair of adjacent `.q128` slots at `(b, off)` and `(b, off + 16)`. -/
@[expose] def pullQ128Pair (b : BBase) (off : BitVec 64)
    (slots : List (BBase × BitVec 64 × BSlot)) : Option (B128 × B128) :=
  match bSlotPull b off slots with
  | some (.q128 e1, rem1) =>
    match bSlotPull b (off + 16#64) rem1 with
    | some (.q128 e2, _) => some (e1, e2)
    | _ => none
  | _ => none

private theorem pullQ128Pair_spec (c : BSemCtx) {b : BBase} {off : BitVec 64}
    {slots : List (BBase × BitVec 64 × BSlot)} {e1 e2 : B128}
    (hp : pullQ128Pair b off slots = some (e1, e2)) :
    ∃ rem2, bSlotsProp c slots =
      ((ptsTo (b.denote c + off) .full (leBytes128 (e1.denote c)) ∗
        ptsTo ((b.denote c + off) + 16#64) .full (leBytes128 (e2.denote c))) ∗
       bSlotsProp c rem2) := by
  unfold pullQ128Pair at hp
  split at hp; swap; · cases hp
  rename_i e1' rem1 hp1; split at hp; swap; · cases hp
  rename_i e2' rem2 hp2; cases hp
  exact ⟨rem2, by rw [bSlotsProp_pull c hp1, bSlotsProp_pull c hp2, BitVec.add_assoc, ← sepConj_assoc]; rfl⟩

/-- Symbolic stepper for a straight-line list of `LowIR` ops in NEON Keccak blocks. -/
@[expose] def simBlockOps (rateLanes : Nat) (isZero : Bool) :
    List Op → List BVal → List (BBase × BitVec 64 × BSlot) →
      Option (List BVal × List (BBase × BitVec 64 × BSlot))
  | [], env, slots => some (env, slots)
  | op :: rest, env, slots =>
    match op with
    | .pure pOp argIdxs =>
      match simBlockPure rateLanes isZero pOp (argIdxs.map (bEnvGet env)) with
      | some v => simBlockOps rateLanes isZero rest (v :: env) slots
      | none => none
    | .loadQ addrIdx =>
      match bEnvGet env addrIdx with
      | .ptr b off =>
        match bSlotPull b off slots with
        | some (.q128 e, _) => simBlockOps rateLanes isZero rest (.v128 e :: env) slots
        | _ => none
      | _ => none
    | .loadPairQ addrIdx | .loadVecN true 2 addrIdx =>
      match bEnvGet env addrIdx with
      | .ptr b off =>
        match pullQ128Pair b off slots with
        | some (e1, e2) => simBlockOps rateLanes isZero rest (.v128 e2 :: .v128 e1 :: env) slots
        | none => none
      | _ => none
    | .storeQ addrIdx valIdx =>
      match bEnvGet env addrIdx, bEnvGet env valIdx with
      | .ptr b off, .v128 eNew =>
        match bSlotPull b off slots with
        | some (s, rem) =>
          if s.isWritable16 then simBlockOps rateLanes isZero rest env ((b, off, .q128 eNew) :: rem) else none
        | none => none
      | _, _ => none
    | .storePairQ addrIdx v1Idx v2Idx =>
      match bEnvGet env addrIdx, bEnvGet env v1Idx, bEnvGet env v2Idx with
      | .ptr b off, .v128 e1, .v128 e2 =>
        match bSlotPull b off slots with
        | some (s1, rem1) =>
          match bSlotPull b (off + 16#64) rem1 with
          | some (s2, rem2) =>
            if (s1.isInit16 && s2.isInit16) || (s1 == .u16 && s2 == .u16) then
              simBlockOps rateLanes isZero rest env ((b, off, .q128 e1) :: (b, off + 16#64, .q128 e2) :: rem2)
            else none
          | none => none
        | none => none
      | _, _, _ => none
    | .loadD addrIdx =>
      match bEnvGet env addrIdx with
      | .ptr b off =>
        match bSlotPull b off slots with
        | some (.d64 false, _) => simBlockOps rateLanes isZero rest (.v128 .blk0Tail :: env) slots
        | _ => none
      | _ => none
    | .load .X64 false true addrIdx =>
      match bEnvGet env addrIdx with
      | .ptr b off =>
        match bSlotPull b off slots with
        | some (.d64 true, _) => simBlockOps rateLanes isZero rest (.blk1Tail64 :: env) slots
        | _ => none
      | _ => none
    | .load .B8 false false addrIdx =>
      match bEnvGet env addrIdx with
      | .ptr b off =>
        match bSlotPull b (off - 7#64) slots with
        | some (.pad1PreTail, _) => simBlockOps rateLanes isZero rest (.pad1Byte :: env) slots
        | _ => none
      | _ => none
    | .store .B8 addrIdx valIdx =>
      match bEnvGet env addrIdx, bEnvGet env valIdx with
      | .ptr b off, .pad1ByteOr80 =>
        match bSlotPull b (off - 7#64) slots with
        | some (.pad1PreTail, rem) =>
          simBlockOps rateLanes isZero rest env ((b, off - 7#64, .d64 true) :: rem)
        | _ => none
      | _, _ => none
    | _ => none

private theorem wpOps_slot_step {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {op : Op} {rest : List Op} {env env1 : List Val}
    {K : List Val → SepProp} {S S' A A' R Post : SepProp}
    (hsp : S = (A ∗ R)) (hsp' : S' = (A' ∗ R))
    (hop : (A ∗ (A' -∗ wpOps onExit cfg ab rest env1 K)) ⊢ wpOps onExit cfg ab (op :: rest) env K)
    (hih : (S' ∗ Post) ⊢ wpOps onExit cfg ab rest env1 K) :
    (S ∗ Post) ⊢ wpOps onExit cfg ab (op :: rest) env K := by
  iStart as [hsl hk]; iDestruct (Entails.of_eq hsp) with [hsl] as [ha hr]
  iApply (hop); iSplitL [ha]; · iExact ha
  iIntros ha'; iDestruct (Entails.of_eq hsp'.symm) with [ha' hr] as hsl'
  iApply (hih); iFrame

/-- Master soundness theorem for `simBlockOps`. -/
theorem wpOps_of_simBlockOps {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} (c : BSemCtx) (hab0 : ab 0 = c.ab0)
    (hr1 : 1 ≤ c.rateLanes) (hr2 : c.rateLanes ≤ 25) (hds : c.ds &&& 0x80#8 = 0#8)
    {isZero : Bool} (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {ops : List Op} {env env' : List BVal}
    {slots slots' : List (BBase × BitVec 64 × BSlot)} {K : List Val → SepProp}
    (hsim : simBlockOps c.rateLanes isZero ops env slots = some (env', slots')) :
    (bSlotsProp c slots ∗
     (bSlotsProp c slots' -∗ K (env'.map (BVal.denote c)))) ⊢
    wpOps onExit cfg ab ops (env.map (BVal.denote c)) K := by
  induction ops generalizing env slots with
  | nil =>
    simp only [simBlockOps, Option.some.injEq, Prod.mk.injEq] at hsim; rcases hsim with ⟨rfl, rfl⟩
    iStart as [hsl hk]; iApply (VDec.V2.wpOps_nil); iApply hk; iExact hsl
  | cons op rest ih =>
    match op, hsim with
    | .pure pOp argIdxs, hsim =>
      dsimp only [simBlockOps] at hsim
      cases hp : simBlockPure c.rateLanes isZero pOp (argIdxs.map (bEnvGet env)) with
      | none => simp [hp] at hsim
      | some v =>
        simp only [hp] at hsim
        have heval := simBlockPure_sound c hr2 hz (VDec.V2.arm64V2Arch.symAddr cfg) ab hab0 pOp _ v hp
        rw [map_bEnvGet_eq] at heval
        iStart as [hsl hk]; iApply (wpOps_pure); rw [heval]; iApply (ih hsim); iFrame
    | .loadQ addrIdx, hsim =>
      dsimp only [simBlockOps] at hsim
      cases ha : bEnvGet env addrIdx with
      | ptr b off =>
        simp only [ha] at hsim
        cases hpull : bSlotPull b off slots with
        | none => simp [hpull] at hsim
        | some p =>
          rcases p with ⟨s, rem⟩; cases s with
          | q128 e =>
            simp only [hpull] at hsim
            have hsp := bSlotsProp_pull c hpull
            refine wpOps_slot_step hsp hsp ?_ (ih hsim)
            have h := wpOps_loadQ (onExit := onExit) (cfg := cfg) (allocaBase := ab) (dq := .full)
              (addrIdx := addrIdx) (rest := rest) (env := env.map (BVal.denote c)) (K := K)
              (AtomSep.Pure.leBytes128_length (e.denote c))
            simpa [BSlot.denote, denote_bEnvGet, ha, BVal.denote, Val.as64,
              AtomSep.Pure.word128OfBytesLE_leBytes128] using h
          | _ => simp [hpull] at hsim
      | _ => simp [ha] at hsim
    | .loadPairQ addrIdx, hsim =>
      dsimp only [simBlockOps] at hsim
      cases ha : bEnvGet env addrIdx with
      | ptr b off =>
        simp only [ha] at hsim
        cases hp : pullQ128Pair b off slots with
        | none => simp [hp] at hsim
        | some p =>
          rcases p with ⟨e1, e2⟩; simp only [hp] at hsim
          rcases pullQ128Pair_spec c hp with ⟨rem2, hsp⟩
          refine wpOps_slot_step hsp hsp ?_ (ih hsim)
          have h := wpOps_loadPairQ (onExit := onExit) (cfg := cfg) (allocaBase := ab) (dq := .full)
            (addrIdx := addrIdx) (rest := rest) (env := env.map (BVal.denote c)) (K := K)
            (bs1 := leBytes128 (e1.denote c)) (bs2 := leBytes128 (e2.denote c))
            (AtomSep.Pure.leBytes128_length _) (AtomSep.Pure.leBytes128_length _)
          rw [sepConj_assoc]
          simpa [denote_bEnvGet, ha, BVal.denote, Val.as64,
            AtomSep.Pure.word128OfBytesLE_leBytes128] using h
      | _ => simp [ha] at hsim
    | .loadVecN true 2 addrIdx, hsim =>
      dsimp only [simBlockOps] at hsim
      cases ha : bEnvGet env addrIdx with
      | ptr b off =>
        simp only [ha] at hsim
        cases hp : pullQ128Pair b off slots with
        | none => simp [hp] at hsim
        | some p =>
          rcases p with ⟨e1, e2⟩; simp only [hp] at hsim
          rcases pullQ128Pair_spec c hp with ⟨rem2, hsp0⟩
          have hsp : bSlotsProp c slots =
              (ptsTo (b.denote c + off) .full (leBytes128 (e1.denote c) ++ leBytes128 (e2.denote c)) ∗
               bSlotsProp c rem2) := by
            rw [hsp0, show (b.denote c + off) + 16#64 =
                (b.denote c + off) + BitVec.ofNat 64 (leBytes128 (e1.denote c)).length by
                rw [AtomSep.Pure.leBytes128_length],
              ← ptsTo_append (by simp [AtomSep.Pure.leBytes128_length])]
          refine wpOps_slot_step hsp hsp ?_ (ih hsim)
          have h := wpOps_loadVecN (onExit := onExit) (cfg := cfg) (allocaBase := ab) (dq := .full)
            (q := true) (n := 2) (addrIdx := addrIdx) (rest := rest)
            (env := env.map (BVal.denote c)) (K := K)
            (bs := leBytes128 (e1.denote c) ++ leBytes128 (e2.denote c))
            (by simp [AtomSep.Pure.leBytes128_length])
          simpa [denote_bEnvGet, ha, BVal.denote, Val.as64, decodeVecN_true2_leBytes128] using h
      | _ => simp [ha] at hsim
    | .storeQ addrIdx valIdx, hsim =>
      dsimp only [simBlockOps] at hsim
      cases ha : bEnvGet env addrIdx with
      | ptr b off =>
        cases hv : bEnvGet env valIdx with
        | v128 eNew =>
          simp only [ha, hv] at hsim
          cases hpull : bSlotPull b off slots with
          | none => simp [hpull] at hsim
          | some p =>
            rcases p with ⟨s, rem⟩; simp only [hpull] at hsim
            cases hw : s.isWritable16 with
            | false => simp [hw] at hsim
            | true =>
              simp only [hw, ↓reduceIte] at hsim
              refine wpOps_slot_step (bSlotsProp_pull c hpull) rfl ?_ (ih hsim)
              have h := wpOps_storeQ_bslot (onExit := onExit) (cfg := cfg) (ab := ab) c
                (aIdx := addrIdx) (vIdx := valIdx) (ops := rest)
                (env := env.map (BVal.denote c)) (K := K) hw
              simpa [BSlot.denote, denote_bEnvGet, ha, hv, BVal.denote, Val.as64, Val.as128] using h
        | _ => simp [ha, hv] at hsim
      | _ => simp [ha] at hsim
    | .storePairQ addrIdx v1Idx v2Idx, hsim =>
      dsimp only [simBlockOps] at hsim
      cases ha : bEnvGet env addrIdx with
      | ptr b off =>
        cases hv1 : bEnvGet env v1Idx with
        | v128 e1 =>
          cases hv2 : bEnvGet env v2Idx with
          | v128 e2 =>
            simp only [ha, hv1, hv2] at hsim
            cases hp1 : bSlotPull b off slots with
            | none => simp [hp1] at hsim
            | some p1 =>
              rcases p1 with ⟨s1, rem1⟩; simp only [hp1] at hsim
              cases hp2 : bSlotPull b (off + 16#64) rem1 with
              | none => simp [hp2] at hsim
              | some p2 =>
                rcases p2 with ⟨s2, rem2⟩; simp only [hp2] at hsim
                cases hw : ((s1.isInit16 && s2.isInit16) || (s1 == .u16 && s2 == .u16)) with
                | false => simp [hw] at hsim
                | true =>
                  simp only [hw, ↓reduceIte] at hsim
                  have hsp : bSlotsProp c slots =
                      ((s1.denote c (b.denote c + off) ∗
                        s2.denote c (b.denote c + (off + 16#64))) ∗ bSlotsProp c rem2) := by
                    rw [bSlotsProp_pull c hp1, bSlotsProp_pull c hp2, ← sepConj_assoc]
                  have hsp' : bSlotsProp c
                        ((b, off, .q128 e1) :: (b, off + 16#64, .q128 e2) :: rem2) =
                      ((ptsTo (b.denote c + off) .full (leBytes128 (e1.denote c)) ∗
                        ptsTo (b.denote c + (off + 16#64)) .full (leBytes128 (e2.denote c))) ∗
                       bSlotsProp c rem2) := by
                    dsimp only [bSlotsProp, BSlot.denote]; rw [← sepConj_assoc]
                  refine wpOps_slot_step hsp hsp' ?_ (ih hsim)
                  have h := wpOps_storePairQ_bslot (onExit := onExit) (cfg := cfg) (ab := ab) c
                    (aIdx := addrIdx) (v1Idx := v1Idx) (v2Idx := v2Idx) (ops := rest)
                    (env := env.map (BVal.denote c)) (K := K) hw
                  rw [sepConj_assoc]
                  simpa [denote_bEnvGet, ha, hv1, hv2, BVal.denote, Val.as64, Val.as128,
                    BitVec.add_assoc] using h
          | _ => simp [ha, hv1, hv2] at hsim
        | _ => simp [ha, hv1] at hsim
      | _ => simp [ha] at hsim
    | .loadD addrIdx, hsim =>
      dsimp only [simBlockOps] at hsim
      cases ha : bEnvGet env addrIdx with
      | ptr b off =>
        simp only [ha] at hsim
        cases hpull : bSlotPull b off slots with
        | none => simp [hpull] at hsim
        | some p =>
          rcases p with ⟨s, rem⟩; cases s with
          | d64 is1 =>
            cases is1 with
            | true => simp [hpull] at hsim
            | false =>
              simp only [hpull] at hsim
              have hsp := bSlotsProp_pull c hpull
              refine wpOps_slot_step hsp hsp ?_ (ih hsim)
              have h := wpOps_loadD (onExit := onExit) (cfg := cfg) (allocaBase := ab) (dq := .full)
                (addrIdx := addrIdx) (rest := rest) (env := env.map (BVal.denote c)) (K := K)
                (bs := leBytes64 (word64OfBytesLE c.blk0 c.lastOff)) (AtomSep.Pure.leBytes64_length _)
              simpa [BSlot.denote, denote_bEnvGet, ha, BVal.denote, B128.denote, Val.as64,
                AtomSep.Pure.word64OfBytesLE_leBytes64] using h
          | _ => simp [hpull] at hsim
      | _ => simp [ha] at hsim
    | .load .X64 false true addrIdx, hsim =>
      dsimp only [simBlockOps] at hsim
      cases ha : bEnvGet env addrIdx with
      | ptr b off =>
        simp only [ha] at hsim
        cases hpull : bSlotPull b off slots with
        | none => simp [hpull] at hsim
        | some p =>
          rcases p with ⟨s, rem⟩; cases s with
          | d64 is1 =>
            cases is1 with
            | false => simp [hpull] at hsim
            | true =>
              simp only [hpull] at hsim
              have hsp := bSlotsProp_pull c hpull
              refine wpOps_slot_step hsp hsp ?_ (ih hsim)
              have h := wpOps_load (onExit := onExit) (cfg := cfg) (allocaBase := ab) (dq := .full)
                (w := .X64) (signed := false) (out64 := true) (addrIdx := addrIdx)
                (rest := rest) (env := env.map (BVal.denote c)) (K := K)
                (bs := leBytes64 (word64OfBytesLE c.blk1 c.lastOff)) (AtomSep.Pure.leBytes64_length _)
              simpa [BSlot.denote, denote_bEnvGet, ha, BVal.denote, Val.as64,
                VDec.IR.decodeLoadVal, AtomSep.Pure.word64OfBytesLE_leBytes64] using h
          | _ => simp [hpull] at hsim
      | _ => simp [ha] at hsim
    | .load .B8 false false addrIdx, hsim =>
      dsimp only [simBlockOps] at hsim
      cases ha : bEnvGet env addrIdx with
      | ptr b off =>
        simp only [ha] at hsim
        cases hpull : bSlotPull b (off - 7#64) slots with
        | none => simp [hpull] at hsim
        | some p =>
          rcases p with ⟨s, rem⟩; cases s with
          | pad1PreTail =>
            simp only [hpull] at hsim
            have hoff : b.denote c + (off - 7#64) + 7#64 = b.denote c + off := by
              rw [BitVec.add_assoc, BitVec.sub_add_cancel]
            have hsp : bSlotsProp c slots =
                (ptsTo (b.denote c + off) .full [c.pad1Pre.getD (c.rateBytes - 1) 0#8] ∗
                 (ptsTo (b.denote c + (off - 7#64)) .full ((c.pad1Pre.take (c.rateBytes - 1)).drop c.lastOff) ∗
                  bSlotsProp c rem)) := by
              rw [bSlotsProp_pull c hpull]; dsimp only [BSlot.denote]; rw [hoff, sepConj_assoc]
              rw [← sepConj_assoc, sepConj_comm (ptsTo (b.denote c + (off - 7#64)) _ _), sepConj_assoc]
            refine wpOps_slot_step hsp hsp ?_ (ih hsim)
            have h := wpOps_load (onExit := onExit) (cfg := cfg) (allocaBase := ab) (dq := .full)
              (w := .B8) (signed := false) (out64 := false) (addrIdx := addrIdx)
              (rest := rest) (env := env.map (BVal.denote c)) (K := K)
              (bs := [c.pad1Pre.getD (c.rateBytes - 1) 0#8]) rfl
            simpa [denote_bEnvGet, ha, BVal.denote, Val.as64, VDec.IR.decodeLoadVal] using h
          | _ => simp [hpull] at hsim
      | _ => simp [ha] at hsim
    | .store .B8 addrIdx valIdx, hsim =>
      dsimp only [simBlockOps] at hsim
      cases ha : bEnvGet env addrIdx with
      | ptr b off =>
        cases hv : bEnvGet env valIdx with
        | pad1ByteOr80 =>
          simp only [ha, hv] at hsim
          cases hpull : bSlotPull b (off - 7#64) slots with
          | none => simp [hpull] at hsim
          | some p =>
            rcases p with ⟨s, rem⟩; cases s with
            | pad1PreTail =>
              simp only [hpull] at hsim
              have hoff : b.denote c + (off - 7#64) + 7#64 = b.denote c + off := by
                rw [BitVec.add_assoc, BitVec.sub_add_cancel]
              have hsp := bSlotsProp_pull c hpull; dsimp only [BSlot.denote] at hsp; rw [hoff] at hsp
              have hmerge :
                  (ptsTo (b.denote c + (off - 7#64)) .full ((c.pad1Pre.take (c.rateBytes - 1)).drop c.lastOff) ∗
                   ptsTo (b.denote c + off) .full (VDec.IR.encodeStoreVal .B8 (BVal.pad1ByteOr80.denote c))) =
                  ptsTo (b.denote c + (off - 7#64)) .full (leBytes64 (word64OfBytesLE c.blk1 c.lastOff)) := by
                rw [show VDec.IR.encodeStoreVal .B8 (BVal.pad1ByteOr80.denote c) =
                    [c.pad1Pre.getD (c.rateBytes - 1) 0#8 ||| 0x80#8] by
                  simp [VDec.IR.encodeStoreVal, BVal.denote], ← hoff]
                exact pad_merge_tail8_rate hr1 hr2 (b.denote c + (off - 7#64)) hds c.msg1
              iStart as [hsl hk]; iDestruct (Entails.of_eq hsp) with [hsl] as [[h7 h1] hrem]
              iApply (wpOps_store_full (oldBs := [c.pad1Pre.getD (c.rateBytes - 1) 0#8]) rfl)
              rw [denote_bEnvGet, ha]; dsimp only [BVal.denote, Val.as64]
              iSplitL [h1]; · iExact h1
              iIntros h1; rw [denote_bEnvGet, hv]
              iDestruct (Entails.of_eq hmerge) with [h7 h1] as hd64
              iApply (ih hsim); dsimp only [bSlotsProp, BSlot.denote]; iFrame
            | _ => simp [hpull] at hsim
        | _ => simp [ha, hv] at hsim
      | _ => simp [ha] at hsim

/-! ## 3. Permutation, Equivalence, & End-to-End Block Checkers -/

@[expose] def b128Equiv (rateLanes : Nat) (isZero : Bool) (a b : B128) : Bool :=
  a == b || match a, b with
  | .lane i, .lane j => i == j || isZero
  | .lane i, .xored j => (i == j || isZero) && rateLanes ≤ j && j < 25
  | .xored i, .lane j => (i == j || isZero) && rateLanes ≤ i && i < 25
  | _, _ => false

private theorem dualLane_eq_xored (c : BSemCtx) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {i j : Nat} (h : ((i == j || isZero) && c.rateLanes ≤ j && j < 25) = true) :
    (B128.lane i).denote c = (B128.xored j).denote c := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  dsimp only [B128.denote, BSemCtx.s0', BSemCtx.s1']
  rw [dualLane_eq_of_isZero c hz i j h.1.1]
  exact dualLane_keccakXorBlock_ge c.s0 c.s1 c.blk0 c.blk1 h.1.2 h.2

theorem b128Equiv_sound (c : BSemCtx) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {a b : B128} (h : b128Equiv c.rateLanes isZero a b = true) : a.denote c = b.denote c := by
  unfold b128Equiv at h
  rcases Bool.or_eq_true_iff.mp h with heq | hm
  · rw [eq_of_beq heq]
  · match a, b, hm with
    | .lane i, .lane j, hm' => exact dualLane_eq_of_isZero c hz i j hm'
    | .lane _, .xored _, hm' => exact dualLane_eq_xored c hz hm'
    | .xored i, .lane j, hm' =>
      have hm'' : ((j == i || isZero) && c.rateLanes ≤ i && i < 25) = true := by
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hm' ⊢
        exact ⟨⟨hm'.1.1.imp Eq.symm id, hm'.1.2⟩, hm'.2⟩
      exact (dualLane_eq_xored c hz hm'').symm

@[expose] def bValEquiv (rateLanes : Nat) (isZero : Bool) (a b : BVal) : Bool :=
  a == b || match a, b with | .v128 x, .v128 y => b128Equiv rateLanes isZero x y | _, _ => false

theorem bValEquiv_sound (c : BSemCtx) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {a b : BVal} (h : bValEquiv c.rateLanes isZero a b = true) : a.denote c = b.denote c := by
  unfold bValEquiv at h
  rcases Bool.or_eq_true_iff.mp h with heq | hm
  · rw [eq_of_beq heq]
  · match a, b, hm with | .v128 _, .v128 _, hm' => exact congrArg Val.v128 (b128Equiv_sound c hz hm')

@[expose] def bSlotMatches (rateLanes : Nat) (isZero : Bool) (actual expected : BSlot) : Bool :=
  match actual, expected with
  | .q128 _, .scr => true
  | .q128 a, .q128 b => b128Equiv rateLanes isZero a b
  | s1, s2 => s1 == s2

private theorem bSlotMatches_sound (c : BSemCtx) (addr : BitVec 64) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {actual expected : BSlot} (h : bSlotMatches c.rateLanes isZero actual expected = true) :
    actual.denote c addr ⊢ expected.denote c addr := by
  cases actual <;> cases expected <;> simp only [bSlotMatches] at h <;> try cases h
  · exact Entails.of_eq (by simp [BSlot.denote, b128Equiv_sound c hz h])
  · exact ptsTo_to_scratchSlot128 addr _
  · exact Entails.rfl
  · exact Entails.rfl
  · rw [eq_of_beq h]; exact Entails.rfl
  · exact Entails.rfl

@[expose] def checkSlotsMatch (rateLanes : Nat) (isZero : Bool)
    (actual : List (BBase × BitVec 64 × BSlot)) : List (BBase × BitVec 64 × BSlot) → Bool
  | [] => actual.isEmpty
  | (b, off, sp) :: rest =>
    match bSlotPull b off actual with
    | some (s, rem) => bSlotMatches rateLanes isZero s sp && checkSlotsMatch rateLanes isZero rem rest
    | none => false

theorem bSlotsProp_of_checkSlotsMatch (c : BSemCtx) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {actual expected : List (BBase × BitVec 64 × BSlot)}
    (h : checkSlotsMatch c.rateLanes isZero actual expected = true) :
    bSlotsProp c actual ⊢ bSlotsProp c expected := by
  induction expected generalizing actual with
  | nil => simp only [checkSlotsMatch, List.isEmpty_iff] at h; subst h; exact Entails.rfl
  | cons hd tl ih =>
    rcases hd with ⟨b, off, sp⟩; dsimp only [checkSlotsMatch] at h
    cases hp : bSlotPull b off actual with
    | none => simp [hp] at h
    | some p =>
      rcases p with ⟨s, rem⟩; simp only [hp, Bool.and_eq_true] at h
      rw [bSlotsProp_pull c hp]; dsimp only [bSlotsProp]
      exact AtomSep.sepConj_mono (bSlotMatches_sound c _ hz h.1) (ih h.2)

@[expose] def checkEnvArgs (rateLanes : Nat) (isZero : Bool) (env : List BVal)
    (idxs : List Nat) (expected : List BVal) : Bool :=
  idxs.length == expected.length &&
  (idxs.zip expected).all fun (i, e) => bValEquiv rateLanes isZero (bEnvGet env i) e

theorem checkEnvArgs_sound (c : BSemCtx) {isZero : Bool}
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState)
    {env : List BVal} {idxs : List Nat} {expected : List BVal}
    (h : checkEnvArgs c.rateLanes isZero env idxs expected = true) :
    envGetList (env.map (BVal.denote c)) idxs = expected.map (BVal.denote c) := by
  simp only [checkEnvArgs, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨hlen, hall⟩
  induction idxs generalizing expected with
  | nil => cases expected <;> [rfl; simp at hlen]
  | cons i irest ih =>
    cases expected with
    | nil => simp at hlen
    | cons e erest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hall
      simp only [envGetList, List.map_cons, denote_bEnvGet, bValEquiv_sound c hz hall.1, ih hlen hall.2]

@[expose] def checkKeccakBlockOps (rateLanes : Nat) (ops : List Op)
    (initEnv : List BVal) (initSlots finalSlots : List (BBase × BitVec 64 × BSlot))
    (argChecks : List (List Nat × List BVal)) (isZero : Bool := false) : Bool :=
  match simBlockOps rateLanes isZero ops initEnv initSlots with
  | none => false
  | some (env', slots') =>
    checkSlotsMatch rateLanes isZero slots' finalSlots &&
    argChecks.all fun (idxs, exp) => checkEnvArgs rateLanes isZero env' idxs exp

private theorem wpOps_of_check_gen {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {K : List Val → SepProp}
    (c : BSemCtx) (hab0 : ab 0 = c.ab0)
    (hr1 : 1 ≤ c.rateLanes) (hr2 : c.rateLanes ≤ 25) (hds : c.ds &&& 0x80#8 = 0#8)
    {ops : List Op} {initEnv : List BVal}
    {initSlots finalSlots : List (BBase × BitVec 64 × BSlot)}
    {argChecks : List (List Nat × List BVal)} {isZero : Bool}
    (hchk : checkKeccakBlockOps c.rateLanes ops initEnv initSlots finalSlots argChecks isZero = true)
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState) :
    (bSlotsProp c initSlots ∗
     (∀ₛ env' : List Val,
       ⌜∀ p ∈ argChecks, envGetList env' p.1 = p.2.map (BVal.denote c)⌝ ∗
       bSlotsProp c finalSlots -∗ K env')) ⊢
    wpOps onExit cfg ab ops (initEnv.map (BVal.denote c)) K := by
  unfold checkKeccakBlockOps at hchk
  cases hsim : simBlockOps c.rateLanes isZero ops initEnv initSlots with
  | none => simp [hsim] at hchk
  | some p =>
    rcases p with ⟨env', slots'⟩
    simp only [hsim, Bool.and_eq_true, List.all_eq_true] at hchk
    iStart as [hsl hcont]
    iApply (wpOps_of_simBlockOps c hab0 hr1 hr2 hds hz hsim); iSplitL [hsl]; · iExact hsl
    iIntros hsl'; iDestruct (bSlotsProp_of_checkSlotsMatch c hz hchk.1) with [hsl'] as hspec
    iApply hcont; iSplitL []
    · iPureIntro; intro q hq; exact checkEnvArgs_sound c hz (hchk.2 q hq)
    · iExact hspec

theorem wpOps_jump_of_check {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ir : VDec.IR.IRFn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (c : BSemCtx) (hab0 : ab 0 = c.ab0)
    (hr1 : 1 ≤ c.rateLanes) (hr2 : c.rateLanes ≤ 25) (hds : c.ds &&& 0x80#8 = 0#8)
    {ops : List Op} {tgt : Nat} {argIdxs : List Nat} {initEnv expArgs : List BVal}
    {initSlots finalSlots : List (BBase × BitVec 64 × BSlot)} {isZero : Bool}
    (hchk : checkKeccakBlockOps c.rateLanes ops initEnv initSlots finalSlots [(argIdxs, expArgs)] isZero = true)
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState := by intro h; cases h) :
    (bSlotsProp c initSlots ∗
     (bSlotsProp c finalSlots -∗
       wpBlock onExit cfg ir ab post tgt (expArgs.map (BVal.denote c)) tailPost)) ⊢
    wpOps onExit cfg ab ops (initEnv.map (BVal.denote c))
      (fun env => wpTerm onExit cfg (fun bid args => wpBlock onExit cfg ir ab post bid args tailPost)
        post (.jump tgt argIdxs) env ir.allocas ab tailPost) := by
  iStart as [hsl hcont]
  iApply (wpOps_of_check_gen c hab0 hr1 hr2 hds hchk hz); iSplitL [hsl]; · iExact hsl
  iIntros env' [%hall hspec]; wp_jump
  rw [hall (argIdxs, expArgs) (by simp)]; iApply hcont; iExact hspec

theorem wpBlock_ret_of_check {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ir : VDec.IR.IRFn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (c : BSemCtx) (hab0 : ab 0 = c.ab0)
    (hr1 : 1 ≤ c.rateLanes) (hr2 : c.rateLanes ≤ 25) (hds : c.ds &&& 0x80#8 = 0#8)
    {bid : Nat} {blk : BasicBlock} {argIdxs : List Nat}
    (hblk : ir.blocks[bid]? = some blk) (hterm : blk.term = .ret argIdxs)
    {initArgs expRets : List BVal} {initSlots finalSlots : List (BBase × BitVec 64 × BSlot)}
    {isZero : Bool}
    (hchk : checkKeccakBlockOps c.rateLanes blk.ops initArgs.reverse initSlots finalSlots [(argIdxs, expRets)] isZero = true)
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState := by intro h; cases h) :
    (bSlotsProp c initSlots ∗
     (bSlotsProp c finalSlots -∗ |==> post (expRets.map (BVal.denote c)))) ⊢
    wpBlock onExit cfg ir ab post bid (initArgs.map (BVal.denote c)) tailPost := by
  iStart as [hsl hcont]; iApply (wpBlock_step hblk); rw [← List.map_reverse]
  iApply (wpOps_of_check_gen c hab0 hr1 hr2 hds hchk hz); iSplitL [hsl]; · iExact hsl
  iIntros env' [%hall hspec]
  iApplyWand hcont hspec as hpost; iMod hpost as hpost'
  rw [hterm]; wp_ret_raw; rw [hall (argIdxs, expRets) (by simp)]; iExact hpost'

theorem wpBlock_condBrNE_of_check {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ir : VDec.IR.IRFn} {ab : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    (c : BSemCtx) (hab0 : ab 0 = c.ab0)
    (hr1 : 1 ≤ c.rateLanes) (hr2 : c.rateLanes ≤ 25) (hds : c.ds &&& 0x80#8 = 0#8)
    {bid tBid fBid condIdx : Nat} {blk : BasicBlock} {tIdxs fIdxs : List Nat}
    (hblk : ir.blocks[bid]? = some blk)
    (hterm : blk.term = .condBr (.flags .NE condIdx) tBid tIdxs fBid fIdxs)
    {initArgs expT expF : List BVal} {expCond : BVal}
    {initSlots finalSlots : List (BBase × BitVec 64 × BSlot)} {isZero : Bool}
    (hchk : checkKeccakBlockOps c.rateLanes blk.ops initArgs.reverse initSlots finalSlots
      [([condIdx], [expCond]), (tIdxs, expT), (fIdxs, expF)] isZero = true)
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState := by intro h; cases h) :
    (bSlotsProp c initSlots ∗
     (bSlotsProp c finalSlots -∗
       if Arm64.ConditionHolds .NE (expCond.denote c).asFlags then
         wpBlock onExit cfg ir ab post tBid (expT.map (BVal.denote c)) tailPost
       else
         wpBlock onExit cfg ir ab post fBid (expF.map (BVal.denote c)) tailPost)) ⊢
    wpBlock onExit cfg ir ab post bid (initArgs.map (BVal.denote c)) tailPost := by
  iStart as [hsl hcont]; iApply (wpBlock_step hblk); rw [← List.map_reverse]
  iApply (wpOps_of_check_gen c hab0 hr1 hr2 hds hchk hz); iSplitL [hsl]; · iExact hsl
  iIntros env' [%hall hspec]
  have hcond : envGet env' condIdx = expCond.denote c := by
    simpa [envGetList] using hall ([condIdx], [expCond]) (by simp)
  rw [hterm]; wp_branch hbr <;> rw [hcond] at hbr <;> simp only [hbr, Bool.false_eq_true, ↓reduceIte]
  · rw [hall (tIdxs, expT) (by simp)]; iApply hcont; iExact hspec
  · rw [hall (fIdxs, expF) (by simp)]; iApply hcont; iExact hspec

theorem wpOps_prefix_of_check {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {K : List Val → SepProp}
    (c : BSemCtx) (hab0 : ab 0 = c.ab0)
    (hr1 : 1 ≤ c.rateLanes) (hr2 : c.rateLanes ≤ 25) (hds : c.ds &&& 0x80#8 = 0#8)
    {ops : List Op} {argIdxs : List Nat} {initEnv expArgs : List BVal}
    {initSlots finalSlots : List (BBase × BitVec 64 × BSlot)} {isZero : Bool}
    (hchk : checkKeccakBlockOps c.rateLanes ops initEnv initSlots finalSlots [(argIdxs, expArgs)] isZero = true)
    (hz : isZero = true → c.s0 = keccakZeroState ∧ c.s1 = keccakZeroState := by intro h; cases h) :
    (bSlotsProp c initSlots ∗
     (∀ₛ env' : List Val,
       ⌜envGetList env' argIdxs = expArgs.map (BVal.denote c)⌝ ∗
       bSlotsProp c finalSlots -∗ K env')) ⊢
    wpOps onExit cfg ab ops (initEnv.map (BVal.denote c)) K := by
  iStart as [hsl hcont]
  iApply (wpOps_of_check_gen c hab0 hr1 hr2 hds hchk hz); iSplitL [hsl]; · iExact hsl
  iIntros env' [%hall hspec]; iApply hcont; iSplitL []
  · iPureIntro; exact hall (argIdxs, expArgs) (by simp)
  · iExact hspec

/-! ## 4. Slot-List Constructors, `scratchChain`, & Semantic Bridges -/

@[expose] def dualSlotsList (base : BBase) (off : Nat) (xored : Bool := false) :
    List (BBase × BitVec 64 × BSlot) :=
  (List.range 25).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), .q128 (if xored then .xored i else .lane i))

@[expose] def scratchSlotsList (base : BBase) (off n : Nat) : List (BBase × BitVec 64 × BSlot) :=
  (List.range n).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), .scr)

/-- Context-independent chain of `n` consecutive 16-byte scratch slots starting at `base + off`. -/
@[expose] def scratchChain (base : BitVec 64) (off : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 => scratchSlot128 (base + BitVec.ofNat 64 off) ∗ scratchChain base (off + 16) n

@[expose] def uninit16SlotsList (base : BBase) (off n : Nat) : List (BBase × BitVec 64 × BSlot) :=
  (List.range n).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), .u16)

@[expose] def loopSlotsList (slots : List (BitVec 64 × Option Nat)) (xored : Bool := false) :
    List (BBase × BitVec 64 × BSlot) :=
  slots.map fun (off, ol) => (.ab0, off, match ol with
    | some i => .q128 (if xored then .xored i else .lane i) | none => .scr)

@[expose] def blkSlotsList (base : BBase) (off nPairs : Nat) (is1 : Bool) :
    List (BBase × BitVec 64 × BSlot) :=
  ((List.range nPairs).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), .q128 (.blk is1 (16 * i)))) ++
  [(base, BitVec.ofNat 64 (off + 16 * nPairs), .d64 is1)]

@[expose] def pad1PreSlotsList (base : BBase) (off nPairs : Nat) : List (BBase × BitVec 64 × BSlot) :=
  ((List.range nPairs).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), .q128 (.blk true (16 * i)))) ++
  [(base, BitVec.ofNat 64 (off + 16 * nPairs), .pad1PreTail)]

@[expose] def sqzSlotsList (base : BBase) (off nPairs : Nat) (is1 : Bool) :
    List (BBase × BitVec 64 × BSlot) :=
  (List.range nPairs).map fun p => (base, BitVec.ofNat 64 (off + 16 * p), .q128 (.sqz is1 p))

private theorem range_slots_succ (base : BBase) (off : Nat) (f : Nat → BSlot) (n : Nat) :
    ((List.range (n + 1)).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), f i)) =
    (base, BitVec.ofNat 64 off, f 0) ::
      (List.range n).map fun i => (base, BitVec.ofNat 64 (off + 16 + 16 * i), f (i + 1)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]; simp only [Nat.mul_zero, Nat.add_zero]
  congr 1; apply List.map_congr_left; intro i _
  simp only [Function.comp_def, show off + 16 * (i + 1) = off + 16 + 16 * i by omega]

theorem bSlotsProp_scratch_eq (c : BSemCtx) (base : BBase) :
    ∀ (off n : Nat), bSlotsProp c (scratchSlotsList base off n) = scratchChain (base.denote c) off n
  | _, 0 => rfl
  | off, n + 1 => by
    rw [scratchSlotsList, range_slots_succ]
    exact congrArg _ (bSlotsProp_scratch_eq c base (off + 16) n)

theorem uninit16s_elim_scratchChain {Q : SepProp} [AtomSep.IPM.ElimUninit Q] (base : BitVec 64) :
    ∀ (off n : Nat), 16 * n ≤ 2 ^ 64 →
      (ptsToUninit (base + BitVec.ofNat 64 off) (16 * n) ∗ (scratchChain base off n -∗ Q)) ⊢ Q
  | _, 0, _ => by
    rw [Nat.mul_zero, AtomSep.ptsToUninit_zero]; dsimp only [scratchChain]
    iStart as [hu hk]; iApply hk; iExact hu
  | off, n + 1, hn => by
    have hsp : ptsToUninit (base + BitVec.ofNat 64 off) (16 * (n + 1)) =
        (ptsToUninit (base + BitVec.ofNat 64 off) 16 ∗
         ptsToUninit (base + BitVec.ofNat 64 (off + 16)) (16 * n)) := by
      rw [show 16 * (n + 1) = 16 + 16 * n by omega, ptsToUninit_add (by omega),
        AtomSep.atomAddr_add_off_add]
    iStart as [hu hk]; iDestruct (Entails.of_eq hsp) with [hu] as [hu1 huRest]
    iApply (uninit16_elim_scratch (Q := Q) (base + BitVec.ofNat 64 off))
    iSplitL [hu1]; · iExact hu1
    iIntros hs1; iApply (uninit16s_elim_scratchChain (Q := Q) base (off + 16) n (by omega))
    iSplitL [huRest]; · iExact huRest
    iIntros hsRest; iApply hk; dsimp only [scratchChain]; iFrame

theorem scratchChain_bupd_uninit16 (base : BitVec 64) :
    ∀ (off n : Nat), 16 * n ≤ 2 ^ 64 →
      scratchChain base off n ⊢ |==> ptsToUninit (base + BitVec.ofNat 64 off) (16 * n)
  | _, 0, _ => by
    rw [Nat.mul_zero, AtomSep.ptsToUninit_zero]; exact AtomSep.bupd_intro emp
  | off, n + 1, hn => by
    dsimp only [scratchChain]; iStart as [h1 hrest]
    iMod (scratchSlot128_bupd_uninit _) with [h1] as u1
    iMod (scratchChain_bupd_uninit16 base (off + 16) n (by omega)) with [hrest] as u2
    iModIntro
    rw [show 16 * (n + 1) = 16 + 16 * n by omega, ptsToUninit_add (by omega),
      AtomSep.atomAddr_add_off_add]; iFrame

private theorem ptsTo_range_b128 (c : BSemCtx) (base : BBase) :
    ∀ (n off : Nat) (g : Nat → B128), 16 * n ≤ 2 ^ 64 →
      ptsTo (base.denote c + BitVec.ofNat 64 off) .full
        (((List.range n).map fun i => leBytes128 ((g i).denote c)).flatten) =
      bSlotsProp c ((List.range n).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), .q128 (g i)))
  | 0, _, _, _ => by simp [bSlotsProp, AtomSep.ptsTo_nil]
  | n + 1, off, g, hn => by
    have hlen : (((List.range n).map fun i => leBytes128 ((g (i + 1)).denote c)).flatten).length = 16 * n := by
      simp [List.length_flatten, List.map_map, Function.comp_def, AtomSep.Pure.leBytes128_length]; omega
    conv_lhs =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
      simp only [Function.comp_def, Nat.succ_eq_add_one]
    rw [ptsTo_append (by rw [AtomSep.Pure.leBytes128_length, hlen]; omega),
      AtomSep.Pure.leBytes128_length, AtomSep.atomAddr_add_off_add, range_slots_succ]
    exact congrArg _ (ptsTo_range_b128 c base n (off + 16) (fun i => g (i + 1)) (by omega))

theorem ptsTo_packDualState_eq_bSlots (c : BSemCtx) (base : BBase) (off : Nat) (xored : Bool := false) :
    ptsTo (base.denote c + BitVec.ofNat 64 off) .full
      (packDualState (if xored then c.s0' else c.s0) (if xored then c.s1' else c.s1)) =
    bSlotsProp c (dualSlotsList base off xored) := by
  have h := ptsTo_range_b128 c base 25 off (fun i => if xored then .xored i else .lane i) (by decide)
  cases xored <;> simpa [packDualState, dualSlotsList, B128.denote] using h

private theorem bSlots_range_q128_to_scratch (c : BSemCtx) (base : BBase) :
    ∀ (n off : Nat) (g : Nat → B128),
      bSlotsProp c ((List.range n).map fun i => (base, BitVec.ofNat 64 (off + 16 * i), .q128 (g i))) ⊢
      scratchChain (base.denote c) off n
  | 0, _, _ => Entails.rfl
  | n + 1, off, g => by
    rw [range_slots_succ]
    exact AtomSep.sepConj_mono (ptsTo_to_scratchSlot128 _ _)
      (bSlots_range_q128_to_scratch c base n (off + 16) (fun i => g (i + 1)))

theorem packDualState_to_scratchChain (base : BitVec 64) (off : Nat) (s0 s1 : KeccakState) :
    ptsTo (base + BitVec.ofNat 64 off) .full (packDualState s0 s1) ⊢ scratchChain base off 25 := by
  let c : BSemCtx := ⟨17, 0x06#8, base, s0, s1, [], [], []⟩
  exact Entails.trans (Entails.of_eq (by simpa [dualSlotsList, BBase.denote, c] using
    (ptsTo_packDualState_eq_bSlots c .ab0 off false))) (bSlots_range_q128_to_scratch c .ab0 25 off .lane)

theorem loopSlotsProp_eq_bSlots (c : BSemCtx) (slots : List (BitVec 64 × Option Nat))
    (xored : Bool := false) :
    loopSlotsProp c.ab0 (if xored then c.s0' else c.s0) (if xored then c.s1' else c.s1) slots =
    bSlotsProp c (loopSlotsList slots xored) := by
  induction slots with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨off, ol⟩; cases ol <;> cases xored <;>
      (simp only [loopSlotsProp, loopSlotsList, List.map_cons, bSlotsProp,
        BSlot.denote, BBase.denote, B128.denote, ↓reduceIte, Bool.false_eq_true]
       exact congrArg _ (by simpa [loopSlotsList] using ih))

private theorem ptsTo_split_q128_prefix (c : BSemCtx) (base : BBase) (is1 : Bool)
    (bs : List (BitVec 8)) (hbnd : bs.length ≤ 2 ^ 64) :
    ∀ (n off byteOff : Nat),
      byteOff + 16 * n ≤ bs.length →
      (∀ i < n, word128OfBytesLE bs (byteOff + 16 * i) =
        word128OfBytesLE (if is1 then c.blk1 else c.blk0) (byteOff + 16 * i)) →
      ptsTo (base.denote c + BitVec.ofNat 64 off) .full (bs.drop byteOff) =
      (bSlotsProp c ((List.range n).map fun i =>
          (base, BitVec.ofNat 64 (off + 16 * i), .q128 (.blk is1 (byteOff + 16 * i)))) ∗
       ptsTo (base.denote c + BitVec.ofNat 64 (off + 16 * n)) .full (bs.drop (byteOff + 16 * n)))
  | 0, _, _, _, _ => by simp [bSlotsProp]
  | n + 1, off, byteOff, hle, hword => by
    have hw0 := hword 0 (by omega); simp only [Nat.mul_zero, Nat.add_zero] at hw0
    rw [ptsTo_split_drop _ .full (bs.drop byteOff) 16 (by simp; omega) (by simp; omega),
      List.drop_drop, AtomSep.atomAddr_add_off_add,
      ← AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), hw0, range_slots_succ]
    dsimp only [bSlotsProp, BSlot.denote]; simp only [Nat.mul_zero, Nat.add_zero, sepConj_assoc]
    rw [show word128OfBytesLE (if is1 then c.blk1 else c.blk0) byteOff =
        (B128.blk is1 byteOff).denote c by cases is1 <;> rfl]
    congr 1
    rw [ptsTo_split_q128_prefix c base is1 bs hbnd n (off + 16) (byteOff + 16) (by omega)
      (fun i hi => by
        simpa [show byteOff + 16 * (i + 1) = byteOff + 16 + 16 * i by omega] using hword (i + 1) (by omega)),
      show off + 16 + 16 * n = off + 16 * (n + 1) by omega,
      show byteOff + 16 + 16 * n = byteOff + 16 * (n + 1) by omega]
    congr 2; apply List.map_congr_left; intro i _
    rw [show byteOff + 16 * (i + 1) = byteOff + 16 + 16 * i by omega]

theorem ptsTo_blk_eq_bSlots (c : BSemCtx) (base : BBase) (off nPairs : Nat) (is1 : Bool)
    (hr : c.rateLanes = 2 * nPairs + 1) (hn : nPairs ≤ 12) :
    ptsTo (base.denote c + BitVec.ofNat 64 off) .full (if is1 then c.blk1 else c.blk0) =
    bSlotsProp c (blkSlotsList base off nPairs is1) := by
  have hlen : (if is1 then c.blk1 else c.blk0).length = c.rateBytes := by
    cases is1 <;> exact keccakLastBlock_length c.rateBytes c.ds _
  have hrb : c.rateBytes = 16 * nPairs + 8 := by simp [BSemCtx.rateBytes, hr]; omega
  have hlo : c.lastOff = 16 * nPairs := by simp [BSemCtx.lastOff, hr]; omega
  have hsp := ptsTo_split_q128_prefix c base is1 (if is1 then c.blk1 else c.blk0)
    (by omega) nPairs off 0 (by omega) (fun _ _ => rfl)
  simp only [List.drop_zero, Nat.zero_add] at hsp
  rw [hsp, blkSlotsList, bSlotsProp_append]
  dsimp only [bSlotsProp]; rw [sepConj_emp]; congr 1
  have ht : (if is1 then c.blk1 else c.blk0).drop (16 * nPairs) =
      leBytes64 (word64OfBytesLE (if is1 then c.blk1 else c.blk0) c.lastOff) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), hlo,
      List.take_of_length_le (by simp [hlen, hrb])]
  rw [ht]; cases is1 <;> rfl

theorem ptsTo_pad1Pre_eq_bSlots (c : BSemCtx) (base : BBase) (off nPairs : Nat)
    (hr : c.rateLanes = 2 * nPairs + 1) (hn : nPairs ≤ 12) (hds : c.ds &&& 0x80#8 = 0#8) :
    (ptsTo (base.denote c + BitVec.ofNat 64 off) .full (c.pad1Pre.take (c.rateBytes - 1)) ∗
     ptsTo (base.denote c + BitVec.ofNat 64 (off + (c.rateBytes - 1))) .full
       [c.pad1Pre.getD (c.rateBytes - 1) 0#8]) =
    bSlotsProp c (pad1PreSlotsList base off nPairs) := by
  have hrb : c.rateBytes = 16 * nPairs + 8 := by simp [BSemCtx.rateBytes, hr]; omega
  have hlo : c.lastOff = 16 * nPairs := by simp [BSemCtx.lastOff, hr]; omega
  have hpre_len : c.pad1Pre.length = c.rateBytes := pad1Pre_length_eq (by omega) c.ds c.msg1
  have ht_len : (c.pad1Pre.take (c.rateBytes - 1)).length = c.rateBytes - 1 := by simp [hpre_len]
  have hsp := ptsTo_split_q128_prefix c base true (c.pad1Pre.take (c.rateBytes - 1))
    (by omega) nPairs off 0 (by omega) (fun i hi => by
      simp only [Nat.zero_add, ↓reduceIte]
      exact word128OfBytesLE_padPreLast_take (by omega) hds c.msg1 (by omega))
  simp only [List.drop_zero, Nat.zero_add] at hsp
  rw [hsp, pad1PreSlotsList, bSlotsProp_append, sepConj_assoc]
  dsimp only [bSlotsProp, BSlot.denote]; rw [sepConj_emp]; congr 1
  rw [hlo, show base.denote c + BitVec.ofNat 64 (off + (c.rateBytes - 1)) =
      base.denote c + BitVec.ofNat 64 (off + 16 * nPairs) + 7#64 by
    rw [AtomSep.atomAddr_add_off_add, show off + 16 * nPairs + 7 = off + (c.rateBytes - 1) by omega]]

theorem ptsToUninit16s_eq_bSlots (c : BSemCtx) (base : BBase) :
    ∀ (off n : Nat), 16 * n ≤ 2 ^ 64 →
      ptsToUninit (base.denote c + BitVec.ofNat 64 off) (16 * n) =
      bSlotsProp c (uninit16SlotsList base off n)
  | _, 0, _ => by simp [uninit16SlotsList, bSlotsProp, AtomSep.ptsToUninit_zero]
  | off, n + 1, hn => by
    rw [show 16 * (n + 1) = 16 + 16 * n by omega, ptsToUninit_add (by omega),
      AtomSep.atomAddr_add_off_add, ptsToUninit16s_eq_bSlots c base (off + 16) n (by omega)]
    conv_rhs => rw [uninit16SlotsList, range_slots_succ (f := fun _ => .u16)]
    rfl

theorem bSlots_sqz_eq_extract (c : BSemCtx) (base : BBase) (off nPairs : Nat) (is1 : Bool)
    (hle : 2 * nPairs ≤ c.rateLanes) (hn : 16 * nPairs ≤ 2 ^ 64) :
    bSlotsProp c (sqzSlotsList base off nPairs is1) =
    ptsTo (base.denote c + BitVec.ofNat 64 off) .full
      ((keccakExtractRate c.rateLanes (if is1 then c.s1 else c.s0)).take (16 * nPairs)) := by
  rw [sqzSlotsList, ← ptsTo_range_b128 c base nPairs off (.sqz is1) hn]; congr 1
  have hpair : ∀ k : Nat,
      ((List.range k).map fun p => leBytes128 ((B128.sqz is1 p).denote c)).flatten =
      ((List.range (2 * k)).map fun idx =>
        unpackLane64 ((if is1 then c.s1 else c.s0).getD idx 0#64)).flatten := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, ih,
        show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
        List.range_succ, List.range_succ, List.append_assoc, List.map_append, List.flatten_append]
      congr 1; simp [B128.denote, zip_dualLanes_eq]
  rw [hpair nPairs]
  have hsplit : List.range c.rateLanes =
      List.range (2 * nPairs) ++ (List.range (c.rateLanes - 2 * nPairs)).map (2 * nPairs + ·) := by
    have := @List.range_add (2 * nPairs) (c.rateLanes - 2 * nPairs)
    rwa [Nat.add_sub_of_le hle] at this
  unfold keccakExtractRate; rw [hsplit, List.map_append, List.flatten_append]
  have hpfx : (((List.range (2 * nPairs)).map fun idx =>
      unpackLane64 ((if is1 then c.s1 else c.s0).getD idx 0#64)).flatten).length = 16 * nPairs := by
    simp [List.length_flatten, List.map_map, Function.comp_def,
      show ∀ w : BitVec 64, (unpackLane64 w).length = 8 from fun _ => rfl]; omega
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

@[expose] def loopParamsBVal (xored : Bool) (rcBaseBVal rcOffBVal : BVal) (passBVs : List BVal) :
    List KParamDesc → List BVal
  | [] => []
  | .lane k :: rest =>
    .v128 (if xored then .xored k else .lane k) :: loopParamsBVal xored rcBaseBVal rcOffBVal passBVs rest
  | .rcBase :: rest => rcBaseBVal :: loopParamsBVal xored rcBaseBVal rcOffBVal passBVs rest
  | .rcOff :: rest => rcOffBVal :: loopParamsBVal xored rcBaseBVal rcOffBVal passBVs rest
  | .pass i :: rest => passBVs.getD i (.const64 0#64) :: loopParamsBVal xored rcBaseBVal rcOffBVal passBVs rest

@[expose] def loopExitBVal (rcBaseBVal : BVal) (passBVs : List BVal) :
    List KExitDesc → List BVal
  | [] => []
  | .lane k :: rest => .v128 (.lane k) :: loopExitBVal rcBaseBVal passBVs rest
  | .rcBase :: rest => rcBaseBVal :: loopExitBVal rcBaseBVal passBVs rest
  | .pass i :: rest => passBVs.getD i (.const64 0#64) :: loopExitBVal rcBaseBVal passBVs rest

private theorem getD_map_bVal (c : BSemCtx) (l : List BVal) (i : Nat) :
    (l.getD i (.const64 0#64)).denote c = (l.map (BVal.denote c)).getD i (.i64 0#64) := by
  induction l generalizing i with
  | nil => rfl
  | cons _ _ ih => cases i with | zero => rfl | succ j => exact ih j

theorem map_loopParamsBVal (c : BSemCtx) (xored : Bool) (rcBaseBVal rcOffBVal : BVal)
    (rcBaseAddr rcOffVal : BitVec 64) (passBVs : List BVal) (params : List KParamDesc)
    (hrc : rcBaseBVal.denote c = .i64 rcBaseAddr) (hoff : rcOffBVal.denote c = .i64 rcOffVal) :
    (loopParamsBVal xored rcBaseBVal rcOffBVal passBVs params).map (BVal.denote c) =
      evalLoopParams (if xored then c.s0' else c.s0) (if xored then c.s1' else c.s1)
        rcBaseAddr rcOffVal (passBVs.map (BVal.denote c)) params := by
  induction params with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | lane k =>
      cases xored <;> simp [loopParamsBVal, evalLoopParams, BVal.denote, B128.denote, ih]
    | rcBase => simp [loopParamsBVal, evalLoopParams, hrc, ih]
    | rcOff => simp [loopParamsBVal, evalLoopParams, hoff, ih]
    | pass i => rw [loopParamsBVal, List.map_cons, evalLoopParams, getD_map_bVal, ih]

theorem map_loopExitBVal (c : BSemCtx) (rcBaseBVal : BVal) (rcBaseAddr : BitVec 64)
    (passBVs : List BVal) (exitArgs : List KExitDesc)
    (hrc : rcBaseBVal.denote c = .i64 rcBaseAddr) :
    (loopExitBVal rcBaseBVal passBVs exitArgs).map (BVal.denote c) =
      evalLoopExitArgs c.s0 c.s1 rcBaseAddr (passBVs.map (BVal.denote c)) exitArgs := by
  induction exitArgs with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | lane k => simp [loopExitBVal, evalLoopExitArgs, BVal.denote, B128.denote, ih]
    | rcBase => simp [loopExitBVal, evalLoopExitArgs, hrc, ih]
    | pass i => rw [loopExitBVal, List.map_cons, evalLoopExitArgs, getD_map_bVal, ih]

end LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonBlockSim
