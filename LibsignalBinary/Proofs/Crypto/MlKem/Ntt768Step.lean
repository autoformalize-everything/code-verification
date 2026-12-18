/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves -- proof-setup: allow-public-import

/-!
# Fast O(1) ML-KEM-768 AdvSIMD & Scalar/Memory Stepper (`LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step`)

Provides `ntt768_step` and `ntt768_chunk_steps` dispatching all 171 AdvSIMD/FP pure instruction
shapes across ML-KEM-768 Incremental (`from_seed`, `encapsulate1`, `decapsulate_compressed_key`) in
`O(1)` via direct `mkAppN` bridges to `HookDischarge.CryptoMlKem.Poly.*` vector operations, while
delegating scalar instructions, relocations, and stack/`.rodata` vector loads/stores to
`AtomSep.SymExecImpl.symStepCore` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-! ## 1. `O(1)` `Arm64.decode` Header-Bypass Lemmas & Balanced `∗`-Tree Memory Lenses -/

private theorem ntt_ite_true {α : Sort _} {c : Prop} [inst : Decidable c] (hc : c) (t e : α) :
    (if c then t else e) = t := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact absurd hc h

private theorem ntt_ite_false {α : Sort _} {c : Prop} [inst : Decidable c] (hc : ¬c) (t e : α) :
    (if c then t else e) = e := by
  cases inst with
  | isTrue h => exact absurd h hc
  | isFalse _ => rfl

private theorem ntt_and_submask {u M V M' V' : BitVec 32}
    (hu : u &&& M = V) (hsub : M &&& M' = M') (hval : V &&& M' = V') :
    u &&& M' = V' := by
  calc u &&& M' = u &&& (M &&& M') := by rw [hsub]
    _ = (u &&& M) &&& M' := (BitVec.and_assoc u M M').symm
    _ = V &&& M' := by rw [hu]
    _ = V' := hval

private theorem ntt_guard_false {u M V M' V' : BitVec 32}
    (hu : u &&& M = V) (hdisj : ((V &&& M') == (V' &&& M)) = false) :
    ¬(((u &&& M') == V') = true) := by
  intro heq
  have h1 : u &&& M' = V' := eq_of_beq heq
  have h2 : V &&& M' = V' &&& M := by
    calc V &&& M' = (u &&& M) &&& M' := by rw [hu]
      _ = u &&& (M &&& M') := BitVec.and_assoc u M M'
      _ = u &&& (M' &&& M) := by rw [BitVec.and_comm M M']
      _ = (u &&& M') &&& M := (BitVec.and_assoc u M' M).symm
      _ = V' &&& M := by rw [h1]
  rw [h2, beq_self_eq_true] at hdisj; cases hdisj

private theorem ntt_guard_eq_false {u M V C : BitVec 32}
    (hu : u &&& M = V) (hdisj : ((C &&& M) == V) = false) : ¬((u == C) = true) := by
  intro heq; have h1 : u = C := eq_of_beq heq
  rw [← h1, hu, beq_self_eq_true] at hdisj; cases hdisj

private theorem ntt_guard_and_false {u M V M' V' : BitVec 32} {b : Bool}
    (hu : u &&& M = V) (hdisj : ((V &&& M') == (V' &&& M)) = false) :
    ¬((((u &&& M') == V') && b) = true) := by
  intro heq; rw [Bool.and_eq_true] at heq; exact ntt_guard_false hu hdisj heq.1

private theorem ntt_guard_or_false {u M V M1 V1 M2 V2 : BitVec 32}
    (hu : u &&& M = V)
    (hd1 : ((V &&& M1) == (V1 &&& M)) = false)
    (hd2 : ((V &&& M2) == (V2 &&& M)) = false) :
    ¬((((u &&& M1) == V1) || ((u &&& M2) == V2)) = true) := by
  intro heq; rw [Bool.or_eq_true] at heq
  cases heq with
  | inl h1 => exact ntt_guard_false hu hd1 h1
  | inr h2 => exact ntt_guard_false hu hd2 h2

private theorem ntt_ite_guard_false {α : Sort _} {u M V M' V' : BitVec 32} {t e : α}
    (hu : u &&& M = V) (hdisj : ((V &&& M') == (V' &&& M)) = false := by rfl) :
    (if ((u &&& M') == V') = true then t else e) = e := ntt_ite_false (ntt_guard_false hu hdisj) t e

private theorem ntt_ite_guard_eq_false {α : Sort _} {u M V C : BitVec 32} {t e : α}
    (hu : u &&& M = V) (hdisj : ((C &&& M) == V) = false := by rfl) :
    (if (u == C) = true then t else e) = e := ntt_ite_false (ntt_guard_eq_false hu hdisj) t e

private theorem ntt_ite_guard_and_false {α : Sort _} {u M V M' V' : BitVec 32} {b : Bool} {t e : α}
    (hu : u &&& M = V) (hdisj : ((V &&& M') == (V' &&& M)) = false := by rfl) :
    (if (((u &&& M') == V') && b) = true then t else e) = e := ntt_ite_false (ntt_guard_and_false hu hdisj) t e

private theorem ntt_ite_guard_or_false {α : Sort _} {u M V M1 V1 M2 V2 : BitVec 32} {t e : α}
    (hu : u &&& M = V)
    (hd1 : ((V &&& M1) == (V1 &&& M)) = false := by rfl)
    (hd2 : ((V &&& M2) == (V2 &&& M)) = false := by rfl) :
    (if (((u &&& M1) == V1) || ((u &&& M2) == V2)) = true then t else e) = e :=
  ntt_ite_false (ntt_guard_or_false hu hd1 hd2) t e

private theorem ntt_ite_guard_true {α : Sort _} {u M V M' V' : BitVec 32} {t e : α}
    (hu : u &&& M = V)
    (hsub : (M &&& M' == M') = true := by rfl)
    (hval : (V &&& M' == V') = true := by rfl) :
    (if ((u &&& M') == V') = true then t else e) = t :=
  ntt_ite_true (by rw [ntt_and_submask hu (eq_of_beq hsub) (eq_of_beq hval), beq_self_eq_true]) t e

private theorem ntt_ite_guard_or_true_l {α : Sort _} {u M V M1 V1 : BitVec 32} {b2 : Bool} {t e : α}
    (hu : u &&& M = V)
    (hsub : (M &&& M1 == M1) = true := by rfl)
    (hval : (V &&& M1 == V1) = true := by rfl) :
    (if (((u &&& M1) == V1) || b2) = true then t else e) = t :=
  ntt_ite_true (by rw [ntt_and_submask hu (eq_of_beq hsub) (eq_of_beq hval), beq_self_eq_true, Bool.true_or]) t e

local macro "ntt_step_decode_false " hu:ident : tactic =>
  `(tactic| first | rw [ntt_ite_guard_false $hu] | rw [ntt_ite_guard_eq_false $hu]
                  | rw [ntt_ite_guard_and_false $hu] | rw [ntt_ite_guard_or_false $hu])

local macro "ntt_prove_decode" hu:ident hf:ident : tactic =>
  `(tactic| (refine Eq.trans ?_ $hf
             dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
             repeat ntt_step_decode_false $hu
             first | (rw [ntt_ite_guard_true $hu]; try rfl)
                   | (rw [ntt_ite_guard_or_true_l $hu]; try rfl)))

theorem decode_addSubImm_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x1f800000#32 = 0x11000000#32)
    (hf : (let op := Arm64.AddSubOp.ofBits (u.getLsbD 30) (u.getLsbD 29)
      let rdBits := u.extractLsb' 0 5
      some (.addSubImm (Arm64.RegWidth.ofBool (u.getLsbD 31)) op
        (if op.setsFlags then Arm64.Reg.fromZRBits rdBits else Arm64.Reg.fromSPBits rdBits)
        (Arm64.Reg.fromSPBits (u.extractLsb' 5 5)) (u.extractLsb' 10 12) (u.getLsbD 22))) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_moveWide_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x1f800000#32 = 0x12800000#32)
    (hf : (let sf := u.getLsbD 31; let width := Arm64.RegWidth.ofBool sf
      let opc := (u.extractLsb' 29 2).toNat; let hwBits := (u.extractLsb' 21 2).toNat
      let imm16 := u.extractLsb' 5 16; let rd := Arm64.Reg.fromZRBits (u.extractLsb' 0 5)
      if (!sf && decide (hwBits ≥ 2)) = true then none
      else match opc with
        | 0 => some (.moveWide width .MOVN rd imm16 (hwBits * 16))
        | 2 => some (.moveWide width .MOVZ rd imm16 (hwBits * 16))
        | 3 => some (.moveWide width .MOVK rd imm16 (hwBits * 16))
        | _ => none) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_logicalShift_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x1f000000#32 = 0x0a000000#32)
    (hf : (let sf := u.getLsbD 31; let imm6 := (u.extractLsb' 10 6).toNat
      if (!sf && decide (imm6 ≥ 32)) = true then none
      else some (.logicalShift (Arm64.RegWidth.ofBool sf)
        (Arm64.LogicalOp.ofBits (u.extractLsb' 29 2) (u.getLsbD 21))
        (Arm64.Reg.fromZRBits (u.extractLsb' 0 5)) (Arm64.Reg.fromZRBits (u.extractLsb' 5 5))
        (Arm64.Reg.fromZRBits (u.extractLsb' 16 5)) (Arm64.ShiftType.ofBits (u.extractLsb' 22 2)) imm6)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_addSubShift_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x1f200000#32 = 0x0b000000#32)
    (hf : (let sf := u.getLsbD 31; let shiftBits := u.extractLsb' 22 2; let imm6 := (u.extractLsb' 10 6).toNat
      if (shiftBits == 3#2) = true then none
      else if (!sf && decide (imm6 ≥ 32)) = true then none
      else some (.addSubShift (Arm64.RegWidth.ofBool sf) (Arm64.AddSubOp.ofBits (u.getLsbD 30) (u.getLsbD 29))
        (Arm64.Reg.fromZRBits (u.extractLsb' 0 5)) (Arm64.Reg.fromZRBits (u.extractLsb' 5 5))
        (Arm64.Reg.fromZRBits (u.extractLsb' 16 5)) (Arm64.ShiftType.ofBits shiftBits) imm6)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_ldstUnsignedGpr_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x3f000000#32 = 0x39000000#32)
    (hnoPrfm : ((u &&& 0xffc00000#32) == 0xf9800000#32) = false)
    (hf : (let sizeBits := (u.extractLsb' 30 2).toNat
      Arm64.mkLoadStoreInst sizeBits (u.extractLsb' 22 2).toNat (Arm64.Reg.fromZRBits (u.extractLsb' 0 5))
        (.Offset (Arm64.Reg.fromSPBits (u.extractLsb' 5 5)) (((u.extractLsb' 10 12).zeroExtend 64) <<< sizeBits))) = some inst) :
    Arm64.decode u = some inst := by
  refine Eq.trans ?_ hf
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat ntt_step_decode_false hu
  rw [ntt_ite_false (by rw [hnoPrfm]; decide)]
  repeat ntt_step_decode_false hu
  rw [ntt_ite_guard_true hu]

theorem decode_simdLdpStpPair_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x3e000000#32 = 0x2c000000#32)
    (hnoNp : ((u &&& 0x3f800000#32) == 0x2c000000#32) = false)
    (hf : (match (match (u.extractLsb' 30 2).toNat with
        | 0 => some (Arm64.SimdMemSize.S32, 2) | 1 => some (.D64, 3) | 2 => some (.Q128, 4) | _ => none) with
      | none => none
      | some (sz, scale) =>
        let offset : BitVec 64 := ((u.extractLsb' 15 7).signExtend 64) <<< scale
        let vt2 := u.extractLsb' 10 5; let rn := Arm64.Reg.fromSPBits (u.extractLsb' 5 5); let vt1 := u.extractLsb' 0 5
        match (match (u.extractLsb' 23 2).toNat with
          | 1 => some (Arm64.AddrMode.PostIndex rn offset) | 2 => some (.Offset rn offset)
          | 3 => some (.PreIndex rn offset) | _ => none) with
        | some addr => if u.getLsbD 22 then (if vt1 == vt2 then none else some (.ldpSimd sz vt1 vt2 addr))
                       else some (.stpSimd sz vt1 vt2 addr)
        | none => none) = some inst) :
    Arm64.decode u = some inst := by
  refine Eq.trans ?_ hf
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat ntt_step_decode_false hu
  rw [ntt_ite_false (by rw [hnoNp]; decide), ntt_ite_guard_true hu]; rfl

theorem decode_simdLdstUnsigned_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x3f000000#32 = 0x3d000000#32)
    (hf : (match Arm64.decodeSimdLoadStoreType (u.extractLsb' 30 2).toNat (u.extractLsb' 22 2).toNat with
      | some (isLoad, sz, scale) =>
        let addr := Arm64.AddrMode.Offset (Arm64.Reg.fromSPBits (u.extractLsb' 5 5))
          (((u.extractLsb' 10 12).zeroExtend 64) <<< scale)
        if isLoad then some (.ldrSimd sz (u.extractLsb' 0 5) addr) else some (.strSimd sz (u.extractLsb' 0 5) addr)
      | none => none) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdLd1r_noPost_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0xbfdfd000#32 = 0x0d40c000#32)
    (hf : (match u.getLsbD 13, u.getLsbD 21 with
      | false, false => some (.simdLd1r (u.getLsbD 30) (u.extractLsb' 10 2) (Arm64.Reg.fromSPBits (u.extractLsb' 5 5)) (u.getLsbD 23) (u.extractLsb' 16 5) (u.extractLsb' 0 5))
      | false, true  => some (.simdLd2r (u.getLsbD 30) (u.extractLsb' 10 2) (Arm64.Reg.fromSPBits (u.extractLsb' 5 5)) (u.getLsbD 23) (u.extractLsb' 16 5) (u.extractLsb' 0 5))
      | true,  false => some (.simdLd3r (u.getLsbD 30) (u.extractLsb' 10 2) (Arm64.Reg.fromSPBits (u.extractLsb' 5 5)) (u.getLsbD 23) (u.extractLsb' 16 5) (u.extractLsb' 0 5))
      | true,  true  => some (.simdLd4r (u.getLsbD 30) (u.extractLsb' 10 2) (Arm64.Reg.fromSPBits (u.extractLsb' 5 5)) (u.getLsbD 23) (u.extractLsb' 16 5) (u.extractLsb' 0 5))) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_fmovGprVec_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x7f20fc00#32 = 0x1e200000#32)
    (hf : some (.fmovGprVec (u.getLsbD 31) (u.extractLsb' 22 2) (u.extractLsb' 19 2) (u.extractLsb' 16 3) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdImmShift_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9f800400#32 = 0x0f000400#32)
    (hf : some (.simdImmShift (u.getLsbD 30) (u.getLsbD 29) (u.extractLsb' 19 4) (u.extractLsb' 16 3) (u.extractLsb' 11 5) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdTbl_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0xbfe08c00#32 = 0x0e000000#32)
    (hf : some (.simdTbl (u.getLsbD 30) (u.extractLsb' 16 5) (u.extractLsb' 13 2) (u.getLsbD 12) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdDupScalar_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0xffe0fc00#32 = 0x5e000400#32)
    (hf : (let imm5 := u.extractLsb' 16 5
      if (imm5.extractLsb' 0 4 != 0#4) = true then some (.simdDupScalar imm5 (u.extractLsb' 5 5) (u.extractLsb' 0 5)) else none) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdInsDup_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9fe08400#32 = 0x0e000400#32)
    (hf : some (.simdInsDup (u.getLsbD 30) (u.getLsbD 29) (u.extractLsb' 16 5) (u.extractLsb' 11 4) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdThreeSame_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9f200400#32 = 0x0e200400#32)
    (hf : some (.simdThreeSame (u.getLsbD 30) (u.getLsbD 29) (u.extractLsb' 22 2) (u.extractLsb' 16 5) (u.extractLsb' 11 5) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdTwoRegMisc_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9f3e0c00#32 = 0x0e200800#32)
    (hf : some (.simdTwoRegMisc (u.getLsbD 30) (u.getLsbD 29) (u.extractLsb' 22 2) (u.extractLsb' 12 5) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdAcrossLanes_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9f3e0c00#32 = 0x0e300800#32)
    (hf : some (.simdAcrossLanes (u.getLsbD 30) (u.getLsbD 29) (u.extractLsb' 22 2) (u.extractLsb' 12 5) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdPermute_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0xbf208c00#32 = 0x0e000800#32)
    (hf : some (.simdPermute (u.getLsbD 30) (u.extractLsb' 22 2) (u.extractLsb' 16 5) (u.extractLsb' 12 3) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdExt_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0xbfe08400#32 = 0x2e000000#32)
    (hf : some (.simdExt (u.getLsbD 30) (u.extractLsb' 16 5) (u.extractLsb' 11 4) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by ntt_prove_decode hu hf

theorem decode_simdThreeDiff_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9f200c00#32 = 0x0e200000#32)
    (hnoPmull : ((u &&& 0xbf20fc00#32) == 0x0e20e000#32) = false)
    (hf : (let size := u.extractLsb' 22 2; let opcode := u.extractLsb' 12 4
      if Arm64.validSimdThreeDiff size opcode = true then
        some (.simdThreeDiff (u.getLsbD 30) (u.getLsbD 29) size (u.extractLsb' 16 5) opcode (u.extractLsb' 5 5) (u.extractLsb' 0 5))
      else none) = some inst) :
    Arm64.decode u = some inst := by
  refine Eq.trans ?_ hf
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat ntt_step_decode_false hu
  rw [ntt_ite_false (by rw [hnoPmull]; decide), ntt_ite_guard_true hu]

/-! ### Generic Balanced Binary `∗`-Tree Memory Lens (`HasSep` / `SetSep` / `HasSep2` / `SetSep2`) -/

@[expose] def HasSep (leaf M : AtomSep.SepProp) : Prop := ∃ Rest, M = leaf ∗ Rest

theorem hasSep_here (leaf : AtomSep.SepProp) : HasSep leaf leaf :=
  ⟨AtomSep.emp, (AtomSep.sepConj_emp _).symm⟩

theorem hasSep_left {leaf L R : AtomSep.SepProp} (h : HasSep leaf L) : HasSep leaf (L ∗ R) := by
  rcases h with ⟨Rest, rfl⟩; exact ⟨Rest ∗ R, AtomSep.sepConj_assoc _ _ _⟩

theorem hasSep_right {leaf L R : AtomSep.SepProp} (h : HasSep leaf R) : HasSep leaf (L ∗ R) := by
  rcases h with ⟨Rest, rfl⟩; exact ⟨L ∗ Rest, (AtomSep.sepConj_left_comm _ _ _).symm⟩

@[expose] def SetSep (oldLeaf newLeaf M M' : AtomSep.SepProp) : Prop :=
  ∃ Rest, M = oldLeaf ∗ Rest ∧ M' = newLeaf ∗ Rest

theorem setSep_here (oldLeaf newLeaf : AtomSep.SepProp) : SetSep oldLeaf newLeaf oldLeaf newLeaf :=
  ⟨AtomSep.emp, (AtomSep.sepConj_emp _).symm, (AtomSep.sepConj_emp _).symm⟩

theorem setSep_left {oldLeaf newLeaf L L' R : AtomSep.SepProp} (h : SetSep oldLeaf newLeaf L L') :
    SetSep oldLeaf newLeaf (L ∗ R) (L' ∗ R) := by
  rcases h with ⟨Rest, rfl, rfl⟩
  exact ⟨Rest ∗ R, AtomSep.sepConj_assoc _ _ _, AtomSep.sepConj_assoc _ _ _⟩

theorem setSep_right {oldLeaf newLeaf L R R' : AtomSep.SepProp} (h : SetSep oldLeaf newLeaf R R') :
    SetSep oldLeaf newLeaf (L ∗ R) (L ∗ R') := by
  rcases h with ⟨Rest, rfl, rfl⟩
  exact ⟨L ∗ Rest, (AtomSep.sepConj_left_comm _ _ _).symm, (AtomSep.sepConj_left_comm _ _ _).symm⟩

@[expose] def HasSep2 (a b M : AtomSep.SepProp) : Prop := ∃ Rest, M = a ∗ b ∗ Rest

theorem hasSep2_left {a b L R : AtomSep.SepProp} (h : HasSep2 a b L) : HasSep2 a b (L ∗ R) := by
  rcases h with ⟨Rest, rfl⟩
  exact ⟨Rest ∗ R, by rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]⟩

theorem hasSep2_right {a b L R : AtomSep.SepProp} (h : HasSep2 a b R) : HasSep2 a b (L ∗ R) := by
  rcases h with ⟨Rest, rfl⟩
  exact ⟨L ∗ Rest, by
    rw [AtomSep.sepConj_left_comm L a (b ∗ Rest), AtomSep.sepConj_left_comm L b Rest]⟩

theorem hasSep2_split_lr {a b L R : AtomSep.SepProp} (h1 : HasSep a L) (h2 : HasSep b R) :
    HasSep2 a b (L ∗ R) := by
  rcases h1 with ⟨R1, rfl⟩; rcases h2 with ⟨R2, rfl⟩
  exact ⟨R1 ∗ R2, by
    rw [AtomSep.sepConj_assoc a R1 (b ∗ R2), AtomSep.sepConj_left_comm R1 b R2]⟩

theorem hasSep2_split_rl {a b L R : AtomSep.SepProp} (h1 : HasSep a R) (h2 : HasSep b L) :
    HasSep2 a b (L ∗ R) := by
  rcases h1 with ⟨R1, rfl⟩; rcases h2 with ⟨R2, rfl⟩
  exact ⟨R2 ∗ R1, by
    rw [AtomSep.sepConj_comm (b ∗ R2) (a ∗ R1), AtomSep.sepConj_assoc a R1 (b ∗ R2),
        AtomSep.sepConj_left_comm R1 b R2, AtomSep.sepConj_comm R1 R2]⟩

@[expose] def SetSep2 (o1 n1 o2 n2 M M' : AtomSep.SepProp) : Prop :=
  ∃ Rest, M = o1 ∗ o2 ∗ Rest ∧ M' = n1 ∗ n2 ∗ Rest

theorem setSep2_left {o1 n1 o2 n2 L L' R : AtomSep.SepProp} (h : SetSep2 o1 n1 o2 n2 L L') :
    SetSep2 o1 n1 o2 n2 (L ∗ R) (L' ∗ R) := by
  rcases h with ⟨Rest, rfl, rfl⟩
  exact ⟨Rest ∗ R, by rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc],
                   by rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]⟩

theorem setSep2_right {o1 n1 o2 n2 L R R' : AtomSep.SepProp} (h : SetSep2 o1 n1 o2 n2 R R') :
    SetSep2 o1 n1 o2 n2 (L ∗ R) (L ∗ R') := by
  rcases h with ⟨Rest, rfl, rfl⟩
  exact ⟨L ∗ Rest,
    by rw [AtomSep.sepConj_left_comm L o1 (o2 ∗ Rest), AtomSep.sepConj_left_comm L o2 Rest],
    by rw [AtomSep.sepConj_left_comm L n1 (n2 ∗ Rest), AtomSep.sepConj_left_comm L n2 Rest]⟩

theorem setSep2_split_lr {o1 n1 o2 n2 L L' R R' : AtomSep.SepProp}
    (h1 : SetSep o1 n1 L L') (h2 : SetSep o2 n2 R R') :
    SetSep2 o1 n1 o2 n2 (L ∗ R) (L' ∗ R') := by
  rcases h1 with ⟨R1, rfl, rfl⟩; rcases h2 with ⟨R2, rfl, rfl⟩
  exact ⟨R1 ∗ R2,
    by rw [AtomSep.sepConj_assoc o1 R1 (o2 ∗ R2), AtomSep.sepConj_left_comm R1 o2 R2],
    by rw [AtomSep.sepConj_assoc n1 R1 (n2 ∗ R2), AtomSep.sepConj_left_comm R1 n2 R2]⟩

theorem setSep2_split_rl {o1 n1 o2 n2 L L' R R' : AtomSep.SepProp}
    (h1 : SetSep o1 n1 R R') (h2 : SetSep o2 n2 L L') :
    SetSep2 o1 n1 o2 n2 (L ∗ R) (L' ∗ R') := by
  rcases h1 with ⟨R1, rfl, rfl⟩; rcases h2 with ⟨R2, rfl, rfl⟩
  exact ⟨R2 ∗ R1,
    by rw [AtomSep.sepConj_comm (o2 ∗ R2) (o1 ∗ R1), AtomSep.sepConj_assoc o1 R1 (o2 ∗ R2),
           AtomSep.sepConj_left_comm R1 o2 R2, AtomSep.sepConj_comm R1 R2],
    by rw [AtomSep.sepConj_comm (n2 ∗ R2) (n1 ∗ R1), AtomSep.sepConj_assoc n1 R1 (n2 ∗ R2),
           AtomSep.sepConj_left_comm R1 n2 R2, AtomSep.sepConj_comm R1 R2]⟩

theorem bal_to_right_node {L R acc mid out : AtomSep.SepProp}
    (hR : R ∗ acc = mid) (hL : L ∗ mid = out) : (L ∗ R) ∗ acc = out := by
  rw [AtomSep.sepConj_assoc, hR, hL]

theorem bal_to_right_top {L R mid out : AtomSep.SepProp}
    (hR : R = mid) (hL : L ∗ mid = out) : L ∗ R = out := by
  rw [hR, hL]

theorem reaches_eq_rest_after_ctx_regs {onExit : Arm64.Process.ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx regs R1 R2 : AtomSep.SepProp} {post : BitVec 64 → AtomSep.SepProp}
    (h : R1 = R2)
    (hcont : AtomSep.Reaches onExit pc (ctx ∗ regs ∗ R2) post) :
    AtomSep.Reaches onExit pc (ctx ∗ regs ∗ R1) post := by
  rw [h]; exact hcont

theorem step_bal_word_memRead {onExit : Arm64.Process.ProcessOutcome → Prop}
    {ctx M : AtomSep.SepProp} [AtomSep.SepPersistent ctx]
    {atomId : AtomSep.ObjLink.AtomId} {pl : AtomSep.ObjLink.LinkPlacement} {off : Nat} {w0 : BitVec 32}
    {inst : Arm64.Instr} {rb rb' : AtomSep.MachineRegs} {nextPc addr : BitVec 64}
    {dq : AtomSep.Dfrac} {bs : List (BitVec 8)} {width : Nat} {post : BitVec 64 → AtomSep.SepProp}
    (hctx : ctx ⊢ AtomSep.ObjLink.CodeWordAt atomId pl off w0)
    (hdec : Arm64.decode w0 = some inst)
    (hsp : AtomSep.checkMemSPAligned inst rb = true)
    (had : AtomSep.evalMemReadAddr? (pl.atomAddr atomId + BitVec.ofNat 64 off) inst rb = some (addr, width))
    (hlen : bs.length = width)
    (hfin : AtomSep.evalMemReadFinish? (pl.atomAddr atomId + BitVec.ofNat 64 off) inst rb bs = some (nextPc, rb'))
    (hhas : HasSep (AtomSep.ptsTo addr dq bs) M)
    (hcont : AtomSep.Reaches onExit nextPc (ctx ∗ AtomSep.regsOwn rb' ∗ M) post) :
    AtomSep.Reaches onExit (pl.atomAddr atomId + BitVec.ofNat 64 off)
      (ctx ∗ AtomSep.regsOwn rb ∗ M) post := by
  rcases hhas with ⟨Rest, hM⟩
  rw [hM]
  refine AtomSep.step_word_memRead hctx hdec hsp had hlen hfin ?_
  rw [← hM]; exact hcont

theorem step_bal_word_memWrite {onExit : Arm64.Process.ProcessOutcome → Prop}
    {ctx M M' : AtomSep.SepProp} [AtomSep.SepPersistent ctx]
    {atomId : AtomSep.ObjLink.AtomId} {pl : AtomSep.ObjLink.LinkPlacement} {off : Nat} {w0 : BitVec 32}
    {inst : Arm64.Instr} {rb rb' : AtomSep.MachineRegs} {nextPc addr : BitVec 64}
    {oldBs newBs : List (BitVec 8)} {post : BitVec 64 → AtomSep.SepProp}
    (hctx : ctx ⊢ AtomSep.ObjLink.CodeWordAt atomId pl off w0)
    (hdec : Arm64.decode w0 = some inst)
    (hsp : AtomSep.checkMemSPAligned inst rb = true)
    (heval : AtomSep.evalMemWrite? (pl.atomAddr atomId + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (hlen : oldBs.length = newBs.length)
    (hset : SetSep (AtomSep.ptsTo addr .full oldBs) (AtomSep.ptsTo addr .full newBs) M M')
    (hcont : AtomSep.Reaches onExit nextPc (ctx ∗ AtomSep.regsOwn rb' ∗ M') post) :
    AtomSep.Reaches onExit (pl.atomAddr atomId + BitVec.ofNat 64 off)
      (ctx ∗ AtomSep.regsOwn rb ∗ M) post := by
  rcases hset with ⟨Rest, hM, hM'⟩
  rw [hM]
  refine AtomSep.step_word_memWrite_ptsTo hctx hdec hsp heval hlen ?_
  rw [← hM']; exact hcont

theorem step_bal_atom_memRead_noReloc {onExit : Arm64.Process.ProcessOutcome → Prop}
    {ctx M : AtomSep.SepProp} [AtomSep.SepPersistent ctx]
    {atom : AtomSep.ObjLink.CodeAtom} {pl : AtomSep.ObjLink.LinkPlacement} {off : Nat}
    {inst : Arm64.Instr} {rb rb' : AtomSep.MachineRegs} {nextPc addr : BitVec 64}
    {dq : AtomSep.Dfrac} {bs : List (BitVec 8)} {width : Nat} {post : BitVec 64 → AtomSep.SepProp}
    (hctx : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide) (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) = some inst)
    (hsp : AtomSep.checkMemSPAligned inst rb = true)
    (had : AtomSep.evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some (addr, width))
    (hlen : bs.length = width)
    (hfin : AtomSep.evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb bs = some (nextPc, rb'))
    (hhas : HasSep (AtomSep.ptsTo addr dq bs) M)
    (hcont : AtomSep.Reaches onExit nextPc (ctx ∗ AtomSep.regsOwn rb' ∗ M) post) :
    AtomSep.Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ AtomSep.regsOwn rb ∗ M) post := by
  rcases hhas with ⟨Rest, hM⟩; rw [hM]
  refine AtomSep.step_atom_memRead_noReloc hctx hoff_align hoff_bound hnone halign_atom hdec hsp had hlen hfin ?_
  rw [← hM]; exact hcont

theorem step_bal_atom_memWrite_noReloc {onExit : Arm64.Process.ProcessOutcome → Prop}
    {ctx M M' : AtomSep.SepProp} [AtomSep.SepPersistent ctx]
    {atom : AtomSep.ObjLink.CodeAtom} {pl : AtomSep.ObjLink.LinkPlacement} {off : Nat}
    {inst : Arm64.Instr} {rb rb' : AtomSep.MachineRegs} {nextPc addr : BitVec 64}
    {oldBs newBs : List (BitVec 8)} {post : BitVec 64 → AtomSep.SepProp}
    (hctx : ctx ⊢ AtomSep.ObjLink.CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide) (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) = some inst)
    (hsp : AtomSep.checkMemSPAligned inst rb = true)
    (heval : AtomSep.evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (hlen : oldBs.length = newBs.length)
    (hset : SetSep (AtomSep.ptsTo addr .full oldBs) (AtomSep.ptsTo addr .full newBs) M M')
    (hcont : AtomSep.Reaches onExit nextPc (ctx ∗ AtomSep.regsOwn rb' ∗ M') post) :
    AtomSep.Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ AtomSep.regsOwn rb ∗ M) post := by
  rcases hset with ⟨Rest, hM, hM'⟩; rw [hM]
  refine AtomSep.step_atom_memWrite_ptsTo_noReloc hctx hoff_align hoff_bound hnone halign_atom hdec hsp heval hlen ?_
  rw [← hM']; exact hcont

theorem writeVReg128_orFpsr_eq (rb : AtomSep.MachineRegs) (rd : Arm64.VReg) (v : BitVec 128)
    (flg : BitVec 32) (sr' : AtomSep.SimdRegs) (hs : rb.simd.write rd v = sr') :
    (rb.writeVReg128 rd v).orFpsr flg = { rb with fpsr := rb.fpsr ||| flg, simd := sr' } := by
  subst hs; rfl

theorem writeVReg128_two_eq (rb : AtomSep.MachineRegs) (r1 r2 : Arm64.VReg) (v1 v2 : BitVec 128)
    (sr1 sr2 : AtomSep.SimdRegs) (h1 : rb.simd.write r1 v1 = sr1) (h2 : sr1.write r2 v2 = sr2) :
    (rb.writeVReg128 r1 v1).writeVReg128 r2 v2 = { rb with simd := sr2 } := by
  subst h1 h2; rfl



open Lean Meta Elab Tactic
open AtomSep (flattenSepConj)
open AtomSep.SymExecImpl (parseAtomPc? resolveCodeAtomAndCtx evalClosedBitVecNat? evalClosedNat?
  mkCheckedDecideProof? proveCheckMemSPAligned proveSpMod16Zero? tryCanonSignedAtomPc?
  preReduceConcreteRegs findRegsOwnInAtoms mkBv64OfNat rearrangeReachesGoal applyStepLemma
  finishStepCont symStepCore normGoalRegsInPlace bv64Type withStepperRecDepth withDeepSliceMode
  fmtHexOff)
open AtomSep.BlockChunkImpl (LatchMode isGoalAtAtomStopOff latchGoalRegsIfNeeded parseSymChunkKVs)

/-- `O(1)` header-bypass proof of `Arm64.decode wLit = some instExpr` (falls back to `decide`
    only for uncovered instruction classes or meta-only callers). -/
meta def mkFastDecodeProof (wU32 : UInt32) (wLit instExpr : Expr) : MetaM (Option Expr) := do
  let optInstr := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Arm64.Instr)
  let someInst := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr
  if (← getEnv).contains ``decode_simdThreeSame_eq then
    let bv32Ty := mkApp (mkConst ``BitVec) (mkNatLit 32)
    let hf := mkApp2 (mkConst ``Eq.refl [Level.one]) optInstr someInst
    let hF := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)
    let mk2 := fun (nm : Name) (val : UInt32) =>
      let vl := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit val.toNat)
      mkAppN (mkConst nm) #[wLit, instExpr, mkApp2 (mkConst ``Eq.refl [Level.one]) bv32Ty vl, hf]
    let mk3 := fun (nm : Name) (val : UInt32) =>
      let vl := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit val.toNat)
      mkAppN (mkConst nm) #[wLit, instExpr, mkApp2 (mkConst ``Eq.refl [Level.one]) bv32Ty vl, hF, hf]
    if (wU32 &&& 0x1f800000) == 0x11000000 then return some (mk2 ``decode_addSubImm_eq 0x11000000)
    if (wU32 &&& 0x1f800000) == 0x12800000 then return some (mk2 ``decode_moveWide_eq 0x12800000)
    if (wU32 &&& 0x1f000000) == 0x0a000000 then return some (mk2 ``decode_logicalShift_eq 0x0a000000)
    if (wU32 &&& 0x1f200000) == 0x0b000000 then return some (mk2 ``decode_addSubShift_eq 0x0b000000)
    if (wU32 &&& 0x3f000000) == 0x39000000 && (wU32 &&& 0xffc00000) != 0xf9800000 then
      return some (mk3 ``decode_ldstUnsignedGpr_eq 0x39000000)
    if (wU32 &&& 0x3e000000) == 0x2c000000 && (wU32 &&& 0x3f800000) != 0x2c000000 then
      return some (mk3 ``decode_simdLdpStpPair_eq 0x2c000000)
    if (wU32 &&& 0x3f000000) == 0x3d000000 then return some (mk2 ``decode_simdLdstUnsigned_eq 0x3d000000)
    if (wU32 &&& 0xbfdfd000) == 0x0d40c000 then return some (mk2 ``decode_simdLd1r_noPost_eq 0x0d40c000)
    if (wU32 &&& 0x7f20fc00) == 0x1e200000 then return some (mk2 ``decode_fmovGprVec_eq 0x1e200000)
    if (wU32 &&& 0x9f800400) == 0x0f000400 then return some (mk2 ``decode_simdImmShift_eq 0x0f000400)
    if (wU32 &&& 0xbfe08c00) == 0x0e000000 then return some (mk2 ``decode_simdTbl_eq 0x0e000000)
    if (wU32 &&& 0xffe0fc00) == 0x5e000400 then return some (mk2 ``decode_simdDupScalar_eq 0x5e000400)
    if (wU32 &&& 0x9fe08400) == 0x0e000400 then return some (mk2 ``decode_simdInsDup_eq 0x0e000400)
    if (wU32 &&& 0x9f200400) == 0x0e200400 then return some (mk2 ``decode_simdThreeSame_eq 0x0e200400)
    if (wU32 &&& 0x9f3e0c00) == 0x0e200800 then return some (mk2 ``decode_simdTwoRegMisc_eq 0x0e200800)
    if (wU32 &&& 0x9f3e0c00) == 0x0e300800 then return some (mk2 ``decode_simdAcrossLanes_eq 0x0e300800)
    if (wU32 &&& 0xbf208c00) == 0x0e000800 then return some (mk2 ``decode_simdPermute_eq 0x0e000800)
    if (wU32 &&& 0xbfe08400) == 0x2e000000 then return some (mk2 ``decode_simdExt_eq 0x2e000000)
    if (wU32 &&& 0x9f200c00) == 0x0e200000 && (wU32 &&& 0xbf20fc00) != 0x0e20e000 then
      return some (mk3 ``decode_simdThreeDiff_eq 0x0e200000)
  mkCheckedDecideProof? (← mkEq (mkApp (mkConst ``Arm64.decode) wLit) someInst)

/-- Build a balanced binary `∗` tree over `xs`. -/
meta partial def buildBalSepTree (xs : Array Expr) : Expr :=
  if xs.size == 0 then mkConst ``AtomSep.emp
  else if xs.size == 1 then xs[0]!
  else
    let mid := xs.size / 2
    mkApp2 (mkConst ``AtomSep.sepConj)
      (buildBalSepTree (xs.extract 0 mid)) (buildBalSepTree (xs.extract mid xs.size))

meta partial def hasLeftSepConj (t : Expr) : Bool :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``AtomSep.sepConj 2 then
    (tc.getArg! 0).cleanupAnnotations.isAppOfArity ``AtomSep.sepConj 2 || hasLeftSepConj (tc.getArg! 1)
  else false

private meta partial def collectRightLeaves (t : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``AtomSep.sepConj 2 then collectRightLeaves (tc.getArg! 1) (acc.push (tc.getArg! 0))
  else acc.push t

meta partial def proveBalToRightAcc (t acc : Expr) : Expr × Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``AtomSep.sepConj 2 then
    let (l, r) := (tc.getArg! 0, tc.getArg! 1)
    let (mid, hR) := proveBalToRightAcc r acc
    let (out, hL) := proveBalToRightAcc l mid
    (out, mkAppN (mkConst ``bal_to_right_node) #[l, r, acc, mid, out, hR, hL])
  else
    let out := mkApp2 (mkConst ``AtomSep.sepConj) t acc
    (out, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``AtomSep.SepProp) out)

meta partial def proveBalToRight (t : Expr) : Expr × Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``AtomSep.sepConj 2 then
    let (l, r) := (tc.getArg! 0, tc.getArg! 1)
    let (mid, hR) := proveBalToRight r
    let (out, hL) := proveBalToRightAcc l mid
    (out, mkAppN (mkConst ``bal_to_right_top) #[l, r, mid, out, hR, hL])
  else (t, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``AtomSep.SepProp) t)

meta def packBalGoalRest? (mvarId : MVarId) : MetaM (MVarId × Bool) :=
  mvarId.withContext do
    unless (← getEnv).contains ``reaches_eq_rest_after_ctx_regs do return (mvarId, false)
    let gTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``AtomSep.Reaches 4 do return (mvarId, false)
    let (onExit, pc, P, post) := (gTy.getArg! 0, gTy.getArg! 1, gTy.getArg! 2, gTy.getArg! 3)
    let pC := P.cleanupAnnotations
    unless pC.isAppOfArity ``AtomSep.sepConj 2 do return (mvarId, false)
    let (ctx, p1) := (pC.getArg! 0, (pC.getArg! 1).cleanupAnnotations)
    unless p1.isAppOfArity ``AtomSep.sepConj 2 &&
      (p1.getArg! 0).cleanupAnnotations.isAppOfArity ``AtomSep.regsOwn 1 do return (mvarId, false)
    let (regs, R) := (p1.getArg! 0, p1.getArg! 1)
    if hasLeftSepConj R then return (mvarId, true)
    let leaves := collectRightLeaves R
    if leaves.size < 5 then return (mvarId, false)
    let M := buildBalSepTree leaves
    let (rightOut, hBalToR) := proveBalToRight M
    if rightOut != R then return (mvarId, false)
    let hRToBal := mkAppN (mkConst ``Eq.symm [Level.one]) #[mkConst ``AtomSep.SepProp, M, R, hBalToR]
    let newP := mkApp2 (mkConst ``AtomSep.sepConj) ctx (mkApp2 (mkConst ``AtomSep.sepConj) regs M)
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc newP post)
    mvarId.assign (mkAppN (mkConst ``reaches_eq_rest_after_ctx_regs) #[onExit, pc, ctx, regs, R, M, post, hRToBal, mNext])
    return (mNext.mvarId!, true)

meta def unpackBalGoalRest? (mvarId : MVarId) : MetaM MVarId :=
  mvarId.withContext do
    unless (← getEnv).contains ``reaches_eq_rest_after_ctx_regs do return mvarId
    let gTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``AtomSep.Reaches 4 do return mvarId
    let (onExit, pc, P, post) := (gTy.getArg! 0, gTy.getArg! 1, gTy.getArg! 2, gTy.getArg! 3)
    let pC := P.cleanupAnnotations
    unless pC.isAppOfArity ``AtomSep.sepConj 2 do return mvarId
    let (ctx, p1) := (pC.getArg! 0, (pC.getArg! 1).cleanupAnnotations)
    unless p1.isAppOfArity ``AtomSep.sepConj 2 &&
      (p1.getArg! 0).cleanupAnnotations.isAppOfArity ``AtomSep.regsOwn 1 do return mvarId
    let (regs, M) := (p1.getArg! 0, p1.getArg! 1)
    unless hasLeftSepConj M do return mvarId
    let (rightOut, hBalToR) := proveBalToRight M
    let newP := mkApp2 (mkConst ``AtomSep.sepConj) ctx (mkApp2 (mkConst ``AtomSep.sepConj) regs rightOut)
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pc newP post)
    mvarId.assign (mkAppN (mkConst ``reaches_eq_rest_after_ctx_regs) #[onExit, pc, ctx, regs, M, rightOut, post, hBalToR, mNext])
    return mNext.mvarId!

meta partial def findHasSepInTree {α : Type} (M : Expr) (pred : Expr → MetaM (Option α)) :
    MetaM (Option (α × Expr × Expr)) := do
  let mc := M.cleanupAnnotations
  if mc.isAppOfArity ``AtomSep.sepConj 2 then
    let (l, r) := (mc.getArg! 0, mc.getArg! 1)
    if let some (a, leaf, h) ← findHasSepInTree l pred then
      return some (a, leaf, mkAppN (mkConst ``hasSep_left) #[leaf, l, r, h])
    if let some (a, leaf, h) ← findHasSepInTree r pred then
      return some (a, leaf, mkAppN (mkConst ``hasSep_right) #[leaf, l, r, h])
    return none
  else
    if let some a ← pred M then return some (a, M, mkApp (mkConst ``hasSep_here) M)
    return none

meta partial def findSetSepInTree {α : Type} (M : Expr) (pred : Expr → MetaM (Option (α × Expr))) :
    MetaM (Option (α × Expr × Expr × Expr × Expr)) := do
  let mc := M.cleanupAnnotations
  if mc.isAppOfArity ``AtomSep.sepConj 2 then
    let (l, r) := (mc.getArg! 0, mc.getArg! 1)
    if let some (a, oL, nL, l', h) ← findSetSepInTree l pred then
      return some (a, oL, nL, mkApp2 (mkConst ``AtomSep.sepConj) l' r,
        mkAppN (mkConst ``setSep_left) #[oL, nL, l, l', r, h])
    if let some (a, oL, nL, r', h) ← findSetSepInTree r pred then
      return some (a, oL, nL, mkApp2 (mkConst ``AtomSep.sepConj) l r',
        mkAppN (mkConst ``setSep_right) #[oL, nL, l, r, r', h])
    return none
  else
    if let some (a, nL) ← pred M then return some (a, M, nL, nL, mkApp2 (mkConst ``setSep_here) M nL)
    return none

meta inductive Has2Hit (α β : Type)
  | none
  | only1 (a : α) (leaf1 h1 : Expr)
  | only2 (b : β) (leaf2 h2 : Expr)
  | both (a : α) (b : β) (leaf1 leaf2 h12 : Expr)

meta partial def findHasSep2InTree {α β : Type} (M : Expr)
    (p1 : Expr → MetaM (Option α)) (p2 : Expr → MetaM (Option β)) : MetaM (Has2Hit α β) := do
  let mc := M.cleanupAnnotations
  if mc.isAppOfArity ``AtomSep.sepConj 2 then
    let (l, r) := (mc.getArg! 0, mc.getArg! 1)
    match ← findHasSep2InTree l p1 p2 with
    | .both a b l1 l2 h => return .both a b l1 l2 (mkAppN (mkConst ``hasSep2_left) #[l1, l2, l, r, h])
    | .only1 a l1 h1 =>
      match ← findHasSepInTree r p2 with
      | some (b, l2, h2) => return .both a b l1 l2 (mkAppN (mkConst ``hasSep2_split_lr) #[l1, l2, l, r, h1, h2])
      | none => return .only1 a l1 (mkAppN (mkConst ``hasSep_left) #[l1, l, r, h1])
    | .only2 b l2 h2 =>
      match ← findHasSepInTree r p1 with
      | some (a, l1, h1) => return .both a b l1 l2 (mkAppN (mkConst ``hasSep2_split_rl) #[l1, l2, l, r, h1, h2])
      | none => return .only2 b l2 (mkAppN (mkConst ``hasSep_left) #[l2, l, r, h2])
    | .none =>
      match ← findHasSep2InTree r p1 p2 with
      | .both a b l1 l2 h => return .both a b l1 l2 (mkAppN (mkConst ``hasSep2_right) #[l1, l2, l, r, h])
      | .only1 a l1 h1 => return .only1 a l1 (mkAppN (mkConst ``hasSep_right) #[l1, l, r, h1])
      | .only2 b l2 h2 => return .only2 b l2 (mkAppN (mkConst ``hasSep_right) #[l2, l, r, h2])
      | .none => return .none
  else
    if let some a ← p1 M then return .only1 a M (mkApp (mkConst ``hasSep_here) M)
    if let some b ← p2 M then return .only2 b M (mkApp (mkConst ``hasSep_here) M)
    return .none

meta inductive Set2Hit (α β : Type)
  | none
  | only1 (a : α) (o1 n1 t' h1 : Expr)
  | only2 (b : β) (o2 n2 t' h2 : Expr)
  | both (a : α) (b : β) (o1 n1 o2 n2 t' h12 : Expr)

meta partial def findSetSep2InTree {α β : Type} (M : Expr)
    (p1 : Expr → MetaM (Option (α × Expr))) (p2 : Expr → MetaM (Option (β × Expr))) : MetaM (Set2Hit α β) := do
  let mc := M.cleanupAnnotations
  if mc.isAppOfArity ``AtomSep.sepConj 2 then
    let (l, r) := (mc.getArg! 0, mc.getArg! 1)
    match ← findSetSep2InTree l p1 p2 with
    | .both a b o1 n1 o2 n2 l' h =>
      return .both a b o1 n1 o2 n2 (mkApp2 (mkConst ``AtomSep.sepConj) l' r)
        (mkAppN (mkConst ``setSep2_left) #[o1, n1, o2, n2, l, l', r, h])
    | .only1 a o1 n1 l' h1 =>
      match ← findSetSepInTree r p2 with
      | some (b, o2, n2, r', h2) =>
        return .both a b o1 n1 o2 n2 (mkApp2 (mkConst ``AtomSep.sepConj) l' r')
          (mkAppN (mkConst ``setSep2_split_lr) #[o1, n1, o2, n2, l, l', r, r', h1, h2])
      | none =>
        return .only1 a o1 n1 (mkApp2 (mkConst ``AtomSep.sepConj) l' r)
          (mkAppN (mkConst ``setSep_left) #[o1, n1, l, l', r, h1])
    | .only2 b o2 n2 l' h2 =>
      match ← findSetSepInTree r p1 with
      | some (a, o1, n1, r', h1) =>
        return .both a b o1 n1 o2 n2 (mkApp2 (mkConst ``AtomSep.sepConj) l' r')
          (mkAppN (mkConst ``setSep2_split_rl) #[o1, n1, o2, n2, l, l', r, r', h1, h2])
      | none =>
        return .only2 b o2 n2 (mkApp2 (mkConst ``AtomSep.sepConj) l' r)
          (mkAppN (mkConst ``setSep_left) #[o2, n2, l, l', r, h2])
    | .none =>
      match ← findSetSep2InTree r p1 p2 with
      | .both a b o1 n1 o2 n2 r' h =>
        return .both a b o1 n1 o2 n2 (mkApp2 (mkConst ``AtomSep.sepConj) l r')
          (mkAppN (mkConst ``setSep2_right) #[o1, n1, o2, n2, l, r, r', h])
      | .only1 a o1 n1 r' h1 =>
        return .only1 a o1 n1 (mkApp2 (mkConst ``AtomSep.sepConj) l r')
          (mkAppN (mkConst ``setSep_right) #[o1, n1, l, r, r', h1])
      | .only2 b o2 n2 r' h2 =>
        return .only2 b o2 n2 (mkApp2 (mkConst ``AtomSep.sepConj) l r')
          (mkAppN (mkConst ``setSep_right) #[o2, n2, l, r, r', h2])
      | .none => return .none
  else
    if let some (a, n1) ← p1 M then return .only1 a M n1 n1 (mkApp2 (mkConst ``setSep_here) M n1)
    if let some (b, n2) ← p2 M then return .only2 b M n2 n2 (mkApp2 (mkConst ``setSep_here) M n2)
    return .none

private meta def evalBoolArg? (e : Expr) : MetaM (Option Bool) := do
  let w ← whnf e
  if w.isConstOf ``Bool.true then return some true
  else if w.isConstOf ``Bool.false then return some false
  else return none

private meta def mkBoolReflTrue (lhs : Expr) : MetaM Expr :=
  mkExpectedTypeHint
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true))
    (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) lhs (mkConst ``Bool.true))

private meta def mkNatRefl (lhs : Expr) (n : Nat) : MetaM Expr :=
  mkExpectedTypeHint
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit n))
    (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) lhs (mkNatLit n))

private meta def bv128Type : Expr := mkApp (mkConst ``BitVec) (mkNatLit 128)

/-- Direct `O(1)` proof term builder for `AtomSep.evalPureInstr? targetPc instExpr rbExpr = some ...`
    covering all 171 pure AdvSIMD/FP instruction shapes in ML-KEM-768 Incremental. -/
meta def evalFastNtt768Simd? (targetPc instExpr rbExpr : Expr) : MetaM (Option Expr) := do
  let instC := instExpr.cleanupAnnotations
  -- 1. `.simdThreeSame q u size rm opcode rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdThreeSame 7 then
    let some q ← evalBoolArg? (instC.getArg! 0) | return none
    let some u ← evalBoolArg? (instC.getArg! 1) | return none
    let some sz ← evalClosedBitVecNat? 2 (instC.getArg! 2) | return none
    let rm := instC.getArg! 3
    let some opc ← evalClosedBitVecNat? 5 (instC.getArg! 4) | return none
    let rn := instC.getArg! 5
    let rd := instC.getArg! 6
    match q, u, sz.toNat, opc.toNat with
    | true,  false, 1, 16 => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdAdd8h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 2, 16 => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdAdd4s) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 3, 16 => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdAdd2d) #[targetPc, rm, rn, rd, rbExpr])
    | true,  true,  1, 16 => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdSub8h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 1, 19 => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdMul8h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 1, 18 => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdMla8h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  true,  1, 18 => return some (mkAppN (mkConst ``SimdEval.evalSimdThreeSamePure?_mls_8h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 1, 22 => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdSqdmulh8h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  true,  1, 22 => return some (mkAppN (mkConst ``AtomSep.evalSimdThreeSamePure?_sqrdmulh_8h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 2, 22 => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdSqdmulh4s) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 0, 3  => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdAnd16b) #[targetPc, rm, rn, rd, rbExpr])
    | false, false, 0, 3  => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdAnd8b) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 1, 3  => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdBic16b) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 2, 3  =>
      let some rmBv ← evalClosedBitVecNat? 5 rm | return none
      let some rnBv ← evalClosedBitVecNat? 5 rn | return none
      if rmBv == rnBv then
        return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdMov16b) #[targetPc, rn, rd, rbExpr])
      else
        return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdOrr16b) #[targetPc, rm, rn, rd, rbExpr])
    | true,  true,  0, 3  => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdEor16b) #[targetPc, rm, rn, rd, rbExpr])
    | true,  true,  1, 3  => return some (mkAppN (mkConst ``Ntt768SimdBase.evalPure_simdBsl16b) #[targetPc, rm, rn, rd, rbExpr])
    | true,  true,  2, 3  => return some (mkAppN (mkConst ``SimdEval.evalSimdThreeSamePure?_bit_16b) #[targetPc, rm, rn, rd, rbExpr])
    | true,  true,  1, 8  => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdUshl8h) #[targetPc, rm, rn, rd, rbExpr])
    | false, true,  1, 8  => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdUshl4h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  false, 1, 8  => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdSshl8h) #[targetPc, rm, rn, rd, rbExpr])
    | true,  true,  1, 7  => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdCmhs8h) #[targetPc, rm, rn, rd, rbExpr])
    | _, _, _, _ => return none

  -- 2. `.simdImmShift q u immh immb opcode rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdImmShift 7 then
    let (qExpr, uExpr, immh, immb, opcExpr, rn, rd) :=
      (instC.getArg! 0, instC.getArg! 1, instC.getArg! 2, instC.getArg! 3, instC.getArg! 4, instC.getArg! 5, instC.getArg! 6)
    let (some q, some u) := (← evalBoolArg? qExpr, ← evalBoolArg? uExpr) | return none
    let (some immhBv, some immbBv, some opcBv) :=
      (← evalClosedBitVecNat? 4 immh, ← evalClosedBitVecNat? 3 immb, ← evalClosedBitVecNat? 5 opcExpr) | return none
    let immhb := immhBv.toNat * 8 + immbBv.toNat
    if immhBv == 0#4 then
      if !q then return none
      let chkConst := mkApp2 (mkConst ``Ntt768SimdPerm.isModImmConstOpc) uExpr opcExpr
      if (← evalBoolArg? chkConst) == some true then
        let cRaw := mkApp4 (mkConst ``Ntt768SimdPerm.modImmConst128) uExpr immb opcExpr rn
        let some cVal ← evalClosedBitVecNat? 128 cRaw | return none
        let cLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 128) (mkNatLit cVal.toNat)
        let hC ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type cLit) (← mkEq cRaw cLit)
        return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdModImm_const)
          #[targetPc, uExpr, immb, opcExpr, rn, rd, rbExpr, cLit, ← mkBoolReflTrue chkConst, hC])
      if u then
        let chkBic := mkApp (mkConst ``Ntt768SimdPerm.isModImmBicOpc) opcExpr
        if (← evalBoolArg? chkBic) == some true then
          let mRaw := mkApp3 (mkConst ``Ntt768SimdPerm.modImmBicMask128) immb opcExpr rn
          let some mVal ← evalClosedBitVecNat? 128 mRaw | return none
          let mLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 128) (mkNatLit mVal.toNat)
          let hM ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type mLit) (← mkEq mRaw mLit)
          return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdModImm_bic128)
            #[targetPc, immb, opcExpr, rn, rd, rbExpr, mLit, ← mkBoolReflTrue chkBic, hM])
      return none
    let catToNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 7) (← mkAppM ``HAppend.hAppend #[immh, immb])
    let mkRangeBnd := fun (lo hi : Nat) => do
      let p ← mkAppM ``And #[← mkAppM ``LE.le #[mkNatLit lo, catToNat], ← mkAppM ``LT.lt #[catToNat, mkNatLit hi]]
      mkBoolReflTrue (← mkAppOptM ``decide #[some p, none])
    let mkGe64 := fun (_ : Unit) => do
      let p ← mkAppM ``LE.le #[mkNatLit 64, catToNat]
      mkBoolReflTrue (← mkAppOptM ``decide #[some p, none])
    if q && !u && 16 ≤ immhb && immhb < 32 && opcBv == 0#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdSshr8h) #[targetPc, immh, immb, rn, rd, rbExpr, mkNatLit (32 - immhb), ← mkRangeBnd 16 32, ← mkNatRefl (← mkAppM ``HSub.hSub #[mkNatLit 32, catToNat]) (32 - immhb)])
    if q && u && 16 ≤ immhb && immhb < 32 && opcBv == 0#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdUshr8h) #[targetPc, immh, immb, rn, rd, rbExpr, mkNatLit (32 - immhb), ← mkRangeBnd 16 32, ← mkNatRefl (← mkAppM ``HSub.hSub #[mkNatLit 32, catToNat]) (32 - immhb)])
    if q && u && 32 ≤ immhb && immhb < 64 && opcBv == 0#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdUshr4s) #[targetPc, immh, immb, rn, rd, rbExpr, mkNatLit (64 - immhb), ← mkRangeBnd 32 64, ← mkNatRefl (← mkAppM ``HSub.hSub #[mkNatLit 64, catToNat]) (64 - immhb)])
    if q && !u && 32 ≤ immhb && immhb < 64 && opcBv == 10#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdShl4s) #[targetPc, immh, immb, rn, rd, rbExpr, mkNatLit (immhb - 32), ← mkRangeBnd 32 64, ← mkNatRefl (← mkAppM ``HSub.hSub #[catToNat, mkNatLit 32]) (immhb - 32)])
    if q && !u && 64 ≤ immhb && opcBv == 10#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdShl2d) #[targetPc, immh, immb, rn, rd, rbExpr, mkNatLit (immhb - 64), ← mkGe64 (), ← mkNatRefl (← mkAppM ``HSub.hSub #[catToNat, mkNatLit 64]) (immhb - 64)])
    if q && u && 64 ≤ immhb && opcBv == 2#5 then
      let hhi ← mkBoolReflTrue (mkApp3 (mkConst ``BitVec.getLsbD) (mkNatLit 4) immh (mkNatLit 3))
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdUsra2d) #[targetPc, immh, immb, rn, rd, rbExpr, mkNatLit (128 - immhb), hhi, ← mkNatRefl (← mkAppM ``HSub.hSub #[mkNatLit 128, catToNat]) (128 - immhb)])
    if q && u && 32 ≤ immhb && immhb < 64 && opcBv == 10#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdSli4s) #[targetPc, immh, immb, rn, rd, rbExpr, mkNatLit (immhb - 32), ← mkRangeBnd 32 64, ← mkNatRefl (← mkAppM ``HSub.hSub #[catToNat, mkNatLit 32]) (immhb - 32)])
    if q && u && 64 ≤ immhb && opcBv == 10#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdSli2d) #[targetPc, immh, immb, rn, rd, rbExpr, mkNatLit (immhb - 64), ← mkGe64 (), ← mkNatRefl (← mkAppM ``HSub.hSub #[catToNat, mkNatLit 64]) (immhb - 64)])
    if !q && !u && immhBv == 2#4 && immbBv == 0#3 && opcBv == 16#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdShrn4h16) #[targetPc, rn, rd, rbExpr])
    if !q && u && immhBv == 1#4 && immbBv == 0#3 && opcBv == 20#5 then
      return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdUshll8h0) #[targetPc, rn, rd, rbExpr])
    return none

  -- 3. `.simdTwoRegMisc q u size opcode rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdTwoRegMisc 6 then
    let (some q, some u) := (← evalBoolArg? (instC.getArg! 0), ← evalBoolArg? (instC.getArg! 1)) | return none
    let (some sz, some opc) := (← evalClosedBitVecNat? 2 (instC.getArg! 2), ← evalClosedBitVecNat? 5 (instC.getArg! 3)) | return none
    let (rn, rd) := (instC.getArg! 4, instC.getArg! 5)
    match q, u, sz.toNat, opc.toNat with
    | true,  false, 1, 9  => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdCmeqZero8h) #[targetPc, rn, rd, rbExpr])
    | true,  false, 1, 10 => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdCmltZero8h) #[targetPc, rn, rd, rbExpr])
    | true,  false, 2, 0  => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdRev64_4s) #[targetPc, rn, rd, rbExpr])
    | true,  true,  3, 15 => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdFneg2d) #[targetPc, rn, rd, rbExpr])
    | false, false, 1, 18 => return some (mkAppN (mkConst ``Ntt768SimdShifts.evalPure_simdXtn4h) #[targetPc, rn, rd, rbExpr])
    | _, _, _, _ => return none

  -- 4. `.simdAcrossLanes q u size opcode rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdAcrossLanes 6 then
    let (some q, some u) := (← evalBoolArg? (instC.getArg! 0), ← evalBoolArg? (instC.getArg! 1)) | return none
    let (some sz, some opc) := (← evalClosedBitVecNat? 2 (instC.getArg! 2), ← evalClosedBitVecNat? 5 (instC.getArg! 3)) | return none
    let (rn, rd) := (instC.getArg! 4, instC.getArg! 5)
    match q, u, sz.toNat, opc.toNat with
    | false, false, 1, 27 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdAddv4h) #[targetPc, rn, rd, rbExpr])
    | true,  false, 1, 27 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdAddv8h) #[targetPc, rn, rd, rbExpr])
    | _, _, _, _ => return none

  -- 5. `.simdExt q rm imm4 rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdExt 5 then
    let some q ← evalBoolArg? (instC.getArg! 0) | return none
    let some imm4 ← evalClosedBitVecNat? 4 (instC.getArg! 2) | return none
    if q && imm4 == 8#4 then
      return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdExt16b_8) #[targetPc, instC.getArg! 1, instC.getArg! 3, instC.getArg! 4, rbExpr])
    return none

  -- 6. `.simdTbl q rm len isTbx rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdTbl 6 then
    let (some q, some isTbx) := (← evalBoolArg? (instC.getArg! 0), ← evalBoolArg? (instC.getArg! 3)) | return none
    let some len ← evalClosedBitVecNat? 2 (instC.getArg! 2) | return none
    if q && !isTbx && len == 0#2 then
      return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdTbl16b) #[targetPc, instC.getArg! 1, instC.getArg! 4, instC.getArg! 5, rbExpr])
    if q && !isTbx && len == 1#2 then
      return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdTbl2_16b) #[targetPc, instC.getArg! 1, instC.getArg! 4, instC.getArg! 5, rbExpr])
    return none

  -- 7. `.simdPermute q size rm opcode rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdPermute 6 then
    let some q ← evalBoolArg? (instC.getArg! 0) | return none
    let (some sz, some opc) := (← evalClosedBitVecNat? 2 (instC.getArg! 1), ← evalClosedBitVecNat? 3 (instC.getArg! 3)) | return none
    let (rm, rn, rd) := (instC.getArg! 2, instC.getArg! 4, instC.getArg! 5)
    if !q then return none
    match sz.toNat, opc.toNat with
    | 1, 2 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdTrn1_8h) #[targetPc, rm, rn, rd, rbExpr])
    | 1, 6 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdTrn2_8h) #[targetPc, rm, rn, rd, rbExpr])
    | 2, 2 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdTrn1_4s) #[targetPc, rm, rn, rd, rbExpr])
    | 2, 6 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdTrn2_4s) #[targetPc, rm, rn, rd, rbExpr])
    | 1, 1 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdUzp1_8h) #[targetPc, rm, rn, rd, rbExpr])
    | 1, 5 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdUzp2_8h) #[targetPc, rm, rn, rd, rbExpr])
    | 2, 1 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdUzp1_4s) #[targetPc, rm, rn, rd, rbExpr])
    | 1, 3 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdZip1_8h) #[targetPc, rm, rn, rd, rbExpr])
    | 1, 7 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdZip2_8h) #[targetPc, rm, rn, rd, rbExpr])
    | 3, 3 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdZip1_2d) #[targetPc, rm, rn, rd, rbExpr])
    | 3, 7 => return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdZip2_2d) #[targetPc, rm, rn, rd, rbExpr])
    | _, _ => return none

  -- 8. `.simdThreeDiff q u size rm opcode rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdThreeDiff 7 then
    let qExpr := instC.getArg! 0
    let (some q, some u) := (← evalBoolArg? qExpr, ← evalBoolArg? (instC.getArg! 1)) | return none
    let (some sz, some opc) := (← evalClosedBitVecNat? 2 (instC.getArg! 2), ← evalClosedBitVecNat? 4 (instC.getArg! 4)) | return none
    let (rm, rn, rd) := (instC.getArg! 3, instC.getArg! 5, instC.getArg! 6)
    if sz == 1#2 && !u && opc == 12#4 then return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdSmull4s) #[targetPc, qExpr, rm, rn, rd, rbExpr])
    if sz == 1#2 && !u && opc == 8#4  then return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdSmlal4s) #[targetPc, qExpr, rm, rn, rd, rbExpr])
    if !q && u && sz == 1#2 && opc == 8#4 then return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdUmlal4s) #[targetPc, rm, rn, rd, rbExpr])
    if !q && !u && sz == 1#2 && opc == 4#4 then return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdAddhn4h) #[targetPc, rm, rn, rd, rbExpr])
    if q && !u && sz == 1#2 && opc == 4#4 then return some (mkAppN (mkConst ``Ntt768SimdPerm.evalPure_simdAddhn2_8h) #[targetPc, rm, rn, rd, rbExpr])
    return none

  -- 9. `.simdInsDup q op imm5 imm4 rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdInsDup 6 then
    let (some q, some op) := (← evalBoolArg? (instC.getArg! 0), ← evalBoolArg? (instC.getArg! 1)) | return none
    let (some imm5, some imm4) := (← evalClosedBitVecNat? 5 (instC.getArg! 2), ← evalClosedBitVecNat? 4 (instC.getArg! 3)) | return none
    let (rn, rd) := (instC.getArg! 4, instC.getArg! 5)
    match q, op, imm5.toNat, imm4.toNat with
    | true,  false, 2,  1  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dup8h) #[targetPc, rn, rd, rbExpr])
    | false, false, 2,  1  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dup4h) #[targetPc, rn, rd, rbExpr])
    | true,  false, 4,  1  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dup4s) #[targetPc, rn, rd, rbExpr])
    | true,  false, 8,  0  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dup2d_0) #[targetPc, rn, rd, rbExpr])
    | true,  false, 24, 0  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dup2d_1) #[targetPc, rn, rd, rbExpr])
    | true,  false, 1,  3  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_b0) #[targetPc, rn, rd, rbExpr])
    | true,  false, 6,  3  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_h1) #[targetPc, rn, rd, rbExpr])
    | true,  false, 10, 3  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_h2) #[targetPc, rn, rd, rbExpr])
    | true,  false, 14, 3  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_h3) #[targetPc, rn, rd, rbExpr])
    | true,  true,  14, 6  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_v_h3_h3) #[targetPc, rn, rd, rbExpr])
    | true,  true,  12, 4  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_v_s1_s1) #[targetPc, rn, rd, rbExpr])
    | true,  true,  28, 12 => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_v_s3_s3) #[targetPc, rn, rd, rbExpr])
    | true,  true,  24, 0  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_d1_d0) #[targetPc, rn, rd, rbExpr])
    | true,  true,  24, 8  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_ins_d1_d1) #[targetPc, rn, rd, rbExpr])
    | true,  false, 24, 7  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_umov_x_d1) #[targetPc, rn, rd, rbExpr])
    | _, _, _, _ => return none

  -- 10. `.simdDupScalar imm5 rn rd`
  if instC.isAppOfArity ``Arm64.Instr.simdDupScalar 3 then
    let some imm5 ← evalClosedBitVecNat? 5 (instC.getArg! 0) | return none
    let (rn, rd) := (instC.getArg! 1, instC.getArg! 2)
    match imm5.toNat with
    | 9  => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dupScalar_b4) #[targetPc, rn, rd, rbExpr])
    | 25 => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dupScalar_b12) #[targetPc, rn, rd, rbExpr])
    | 10 => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dupScalar_h2) #[targetPc, rn, rd, rbExpr])
    | 24 => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_dupScalar_d1) #[targetPc, rn, rd, rbExpr])
    | _  => return none

  -- 11. `.fmovGprVec sf ftype rmode opcode rn rd`
  if instC.isAppOfArity ``Arm64.Instr.fmovGprVec 6 then
    let some sf ← evalBoolArg? (instC.getArg! 0) | return none
    let (some ftype, some rmode) := (← evalClosedBitVecNat? 2 (instC.getArg! 1), ← evalClosedBitVecNat? 2 (instC.getArg! 2)) | return none
    let some opc ← evalClosedBitVecNat? 3 (instC.getArg! 3) | return none
    let (rn, rd) := (instC.getArg! 4, instC.getArg! 5)
    match sf, ftype.toNat, rmode.toNat, opc.toNat with
    | false, 0, 0, 7 => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_fmov_s_w) #[targetPc, rn, rd, rbExpr])
    | false, 0, 0, 6 => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_fmov_w_s) #[targetPc, rn, rd, rbExpr])
    | true,  1, 0, 6 => return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_fmov_x_d) #[targetPc, rn, rd, rbExpr])
    | _, _, _, _ => return none

  -- 12. `.addSubShift .W64 .ADD rd rn rm .LSL 0` (`add xd, xn, xm`)
  if instC.isAppOfArity ``Arm64.Instr.addSubShift 7 then
    let (w, op, rd, rn, rm, sh, amt) := ((instC.getArg! 0).cleanupAnnotations, (instC.getArg! 1).cleanupAnnotations,
      (instC.getArg! 2).cleanupAnnotations, (instC.getArg! 3).cleanupAnnotations,
      (instC.getArg! 4).cleanupAnnotations, (instC.getArg! 5).cleanupAnnotations, instC.getArg! 6)
    let spC := mkConst ``Arm64.Reg.sp
    if w.isConstOf ``Arm64.RegWidth.W64 && op.isConstOf ``Arm64.AddSubOp.ADD &&
       sh.isConstOf ``Arm64.ShiftType.LSL && (← evalClosedNat? amt) == some 0 &&
       !rd.isConstOf ``Arm64.Reg.sp && !rn.isConstOf ``Arm64.Reg.sp && !rm.isConstOf ``Arm64.Reg.sp then
      let (some hrd, some hrn, some hrm) := (← mkCheckedDecideProof? (← mkAppM ``Ne #[rd, spC]),
        ← mkCheckedDecideProof? (← mkAppM ``Ne #[rn, spC]), ← mkCheckedDecideProof? (← mkAppM ``Ne #[rm, spC])) | return none
      return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_addReg64_lsl0) #[targetPc, rd, rn, rm, rbExpr, hrd, hrn, hrm])

  -- 13. `.addSubImm .W64 (.ADD | .SUBS) rd rn imm12 false` (`add xd, xn, #imm` / `cmp xn, #imm`)
  if instC.isAppOfArity ``Arm64.Instr.addSubImm 6 then
    let (w, op, rd, rn, imm12, sh12) := ((instC.getArg! 0).cleanupAnnotations, (instC.getArg! 1).cleanupAnnotations,
      (instC.getArg! 2).cleanupAnnotations, (instC.getArg! 3).cleanupAnnotations, instC.getArg! 4, instC.getArg! 5)
    if w.isConstOf ``Arm64.RegWidth.W64 && (← evalBoolArg? sh12) == some false then
      let some immBv ← evalClosedBitVecNat? 12 imm12 | return none
      let imm64 := mkBv64OfNat immBv.toNat
      let himm ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type imm64)
        (← mkEq (mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 12) (mkNatLit 64) imm12) imm64)
      if op.isConstOf ``Arm64.AddSubOp.ADD && !rd.isConstOf ``Arm64.Reg.sp then
        let some hrd ← mkCheckedDecideProof? (← mkAppM ``Ne #[rd, mkConst ``Arm64.Reg.sp]) | return none
        return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_addImm64_noshift) #[targetPc, rd, rn, imm12, imm64, rbExpr, hrd, himm])
      if op.isConstOf ``Arm64.AddSubOp.SUBS && rd.isConstOf ``Arm64.Reg.xzr then
        return some (mkAppN (mkConst ``Ntt768SimdMoves.evalPure_cmpImm64_noshift) #[targetPc, rn, imm12, imm64, rbExpr, himm])

  return none

private meta partial def buildWordTreeExpr (words : Array Expr) : Expr :=
  if _ : words.size ≤ 1 then
    let w := if h0 : 0 < words.size then words[0] else
      mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit 0)
    mkApp (mkConst ``Ntt768SimdMoves.WordTree.leaf) w
  else Id.run do
    let mut evens : Array Expr := #[]
    let mut odds : Array Expr := #[]
    for i in [0 : words.size] do
      if i % 2 == 0 then evens := evens.push words[i]!
      else odds := odds.push words[i]!
    return mkApp2 (mkConst ``Ntt768SimdMoves.WordTree.node)
      (buildWordTreeExpr evens) (buildWordTreeExpr odds)

/-- Cached per-atom length, alignment, and `O(log N)` `WordTree` table. -/
meta structure CachedAtomFacts where
  atomExpr : Expr
  bytesExpr : Expr
  atomLen : Nat
  hAtomLenSymm : Expr
  hAlignAtom : Expr
  wordTree? : Option (Expr × Expr × Array Expr)

private meta initialize nttAtomAuxCache :
    IO.Ref (ExprMap (Nat × Name × Name × Option (Name × Name × Array Expr))) ← IO.mkRef {}

meta def buildCachedAtomFacts? (mvarId : MVarId) : MetaM (Option CachedAtomFacts) :=
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let pcOrig := goalTy.getArg! 1
    let P := goalTy.getArg! 2
    let some (plExpr, atomIdExpr, _, _) ← parseAtomPc? pcOrig | return none
    let flat ← flattenSepConj P
    let some (atomExpr, _, _, _, _) ←
      (try some <$> resolveCodeAtomAndCtx flat.atoms plExpr atomIdExpr none
       catch _ => Pure.pure none) | return none
    let bytesExpr := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
    let closedAtom := !atomExpr.hasFVar && !atomExpr.hasMVar
    if closedAtom then
      if let some (nCached, lnNm, alNm, wt?) := (← nttAtomAuxCache.get).get? atomExpr then
        let env ← getEnv
        let okBase := env.containsOnBranch lnNm && env.containsOnBranch alNm
        let okWt := match wt? with
          | none => true
          | some (tNm, cNm, _) => env.containsOnBranch tNm && env.containsOnBranch cNm
        if okBase && okWt then
          return some (CachedAtomFacts.mk atomExpr bytesExpr nCached (mkConst lnNm) (mkConst alNm)
            (wt?.map fun (tNm, cNm, wls) => (mkConst tNm, mkConst cNm, wls)))
    let lenExpr := mkApp2 (mkConst ``List.length [Level.zero])
      (mkApp (mkConst ``BitVec) (mkNatLit 8)) bytesExpr
    let some n ← evalClosedNat? lenExpr | return none
    let hLen ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit n))
      (← mkEq lenExpr (mkNatLit n))
    let hLenSymmRaw ← mkEqSymm hLen
    let alignProp ← mkEq
      (← mkAppM ``HMod.hMod #[
        ← mkAppM ``Nat.max #[mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.align) atomExpr, mkNatLit 4],
        mkNatLit 4])
      (mkNatLit 0)
    let some hAlignRaw ← mkCheckedDecideProof? alignProp | return none
    let (hLenSymm, hAlign) ←
      if closedAtom then
        try
          Lean.withExporting (isExporting := false) do
            let lnNm ← mkAuxDeclName `_ntt_len
            let lenSymmTy ← mkEq (mkNatLit n) lenExpr
            addDecl (.thmDecl { name := lnNm, levelParams := [], type := lenSymmTy, value := hLenSymmRaw })
            let alNm ← mkAuxDeclName `_ntt_align
            addDecl (.thmDecl { name := alNm, levelParams := [], type := alignProp, value := hAlignRaw })
            Pure.pure (mkConst lnNm, mkConst alNm)
        catch _ => Pure.pure (hLenSymmRaw, hAlignRaw)
      else Pure.pure (hLenSymmRaw, hAlignRaw)
    let mut wordTree? : Option (Expr × Expr × Array Expr) := none
    if 4 ≤ n && n ≤ 8192 && n % 4 == 0 then
      let mut cur ← whnf bytesExpr
      let mut byteVals : Array Nat := Array.mkEmpty n
      let mut ok := true
      for _ in [0 : n] do
        unless cur.isAppOfArity ``List.cons 3 do
          cur ← whnf cur
        if cur.isAppOfArity ``List.cons 3 then
          if let some b ← evalClosedBitVecNat? 8 (cur.getArg! 1) then
            byteVals := byteVals.push b.toNat
            cur := cur.getArg! 2
          else ok := false; break
        else ok := false; break
      if ok && byteVals.size == n then
        let nWords := n / 4
        let mut wordLits : Array Expr := Array.mkEmpty nWords
        for k in [0 : nWords] do
          let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) |||
            (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
          wordLits := wordLits.push (mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wNat))
        let treeE := buildWordTreeExpr wordLits
        let chkProp ← mkEq
          (mkApp3 (mkConst ``Ntt768SimdMoves.checkWordTree) bytesExpr (mkNatLit 0) treeE)
          (mkConst ``Bool.true)
        if let some hChk ← mkCheckedDecideProof? chkProp then
          let (outTree, outChk) ←
            if closedAtom then
              try
                Lean.withExporting (isExporting := false) do
                  let tNm ← mkAuxDeclName `_ntt_wtree
                  addDecl (.defnDecl (Lean.mkDefinitionValEx tNm []
                    (mkConst ``Ntt768SimdMoves.WordTree) treeE (.regular 0) .safe [tNm]))
                  let tConst := mkConst tNm
                  let chkConstProp ← mkEq
                    (mkApp3 (mkConst ``Ntt768SimdMoves.checkWordTree) bytesExpr (mkNatLit 0) tConst)
                    (mkConst ``Bool.true)
                  let cNm ← mkAuxDeclName `_ntt_wtree_ok
                  let chkPrf := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
                  addDecl (.thmDecl { name := cNm, levelParams := [], type := chkConstProp, value := chkPrf })
                  Pure.pure (tConst, mkConst cNm)
              catch _ => Pure.pure (treeE, hChk)
            else Pure.pure (treeE, hChk)
          wordTree? := some (outTree, outChk, wordLits)
    if closedAtom then
      if let (some lnNm, some alNm) := (hLenSymm.constName?, hAlign.constName?) then
        let wtCache := match wordTree? with
          | some (tE, cE, wls) =>
            match tE.constName?, cE.constName? with
            | some tNm, some cNm => some (tNm, cNm, wls)
            | _, _ => none
          | none => none
        if wordTree?.isNone || wtCache.isSome then
          nttAtomAuxCache.modify fun m => m.insert atomExpr (n, lnNm, alNm, wtCache)
    return some (CachedAtomFacts.mk atomExpr bytesExpr n hLenSymm hAlign wordTree?)

private meta def gprRegNames : Array Name := #[
  ``Arm64.Reg.x0, ``Arm64.Reg.x1, ``Arm64.Reg.x2, ``Arm64.Reg.x3, ``Arm64.Reg.x4,
  ``Arm64.Reg.x5, ``Arm64.Reg.x6, ``Arm64.Reg.x7, ``Arm64.Reg.x8, ``Arm64.Reg.x9,
  ``Arm64.Reg.x10, ``Arm64.Reg.x11, ``Arm64.Reg.x12, ``Arm64.Reg.x13, ``Arm64.Reg.x14,
  ``Arm64.Reg.x15, ``Arm64.Reg.x16, ``Arm64.Reg.x17, ``Arm64.Reg.x18, ``Arm64.Reg.x19,
  ``Arm64.Reg.x20, ``Arm64.Reg.x21, ``Arm64.Reg.x22, ``Arm64.Reg.x23, ``Arm64.Reg.x24,
  ``Arm64.Reg.x25, ``Arm64.Reg.x26, ``Arm64.Reg.x27, ``Arm64.Reg.x28, ``Arm64.Reg.x29,
  ``Arm64.Reg.x30, ``Arm64.Reg.sp]

private meta def gprIndex? (r : Expr) : Option Nat :=
  r.cleanupAnnotations.constName?.bind gprRegNames.idxOf?

private meta def simdWriteNames : Array Name := #[
  ``AtomSep.simdWrite_0, ``AtomSep.simdWrite_1, ``AtomSep.simdWrite_2, ``AtomSep.simdWrite_3,
  ``AtomSep.simdWrite_4, ``AtomSep.simdWrite_5, ``AtomSep.simdWrite_6, ``AtomSep.simdWrite_7,
  ``AtomSep.simdWrite_8, ``AtomSep.simdWrite_9, ``AtomSep.simdWrite_10, ``AtomSep.simdWrite_11,
  ``AtomSep.simdWrite_12, ``AtomSep.simdWrite_13, ``AtomSep.simdWrite_14, ``AtomSep.simdWrite_15,
  ``AtomSep.simdWrite_16, ``AtomSep.simdWrite_17, ``AtomSep.simdWrite_18, ``AtomSep.simdWrite_19,
  ``AtomSep.simdWrite_20, ``AtomSep.simdWrite_21, ``AtomSep.simdWrite_22, ``AtomSep.simdWrite_23,
  ``AtomSep.simdWrite_24, ``AtomSep.simdWrite_25, ``AtomSep.simdWrite_26, ``AtomSep.simdWrite_27,
  ``AtomSep.simdWrite_28, ``AtomSep.simdWrite_29, ``AtomSep.simdWrite_30, ``AtomSep.simdWrite_31]

private meta def simdCongrNames : Array Name := #[
  ``AtomSep.SimdRegs.congr_v0, ``AtomSep.SimdRegs.congr_v1, ``AtomSep.SimdRegs.congr_v2, ``AtomSep.SimdRegs.congr_v3,
  ``AtomSep.SimdRegs.congr_v4, ``AtomSep.SimdRegs.congr_v5, ``AtomSep.SimdRegs.congr_v6, ``AtomSep.SimdRegs.congr_v7,
  ``AtomSep.SimdRegs.congr_v8, ``AtomSep.SimdRegs.congr_v9, ``AtomSep.SimdRegs.congr_v10, ``AtomSep.SimdRegs.congr_v11,
  ``AtomSep.SimdRegs.congr_v12, ``AtomSep.SimdRegs.congr_v13, ``AtomSep.SimdRegs.congr_v14, ``AtomSep.SimdRegs.congr_v15,
  ``AtomSep.SimdRegs.congr_v16, ``AtomSep.SimdRegs.congr_v17, ``AtomSep.SimdRegs.congr_v18, ``AtomSep.SimdRegs.congr_v19,
  ``AtomSep.SimdRegs.congr_v20, ``AtomSep.SimdRegs.congr_v21, ``AtomSep.SimdRegs.congr_v22, ``AtomSep.SimdRegs.congr_v23,
  ``AtomSep.SimdRegs.congr_v24, ``AtomSep.SimdRegs.congr_v25, ``AtomSep.SimdRegs.congr_v26, ``AtomSep.SimdRegs.congr_v27,
  ``AtomSep.SimdRegs.congr_v28, ``AtomSep.SimdRegs.congr_v29, ``AtomSep.SimdRegs.congr_v30, ``AtomSep.SimdRegs.congr_v31]

private meta def writeGprNames : Array Name := #[
  ``AtomSep.writeGpr_0, ``AtomSep.writeGpr_1, ``AtomSep.writeGpr_2, ``AtomSep.writeGpr_3,
  ``AtomSep.writeGpr_4, ``AtomSep.writeGpr_5, ``AtomSep.writeGpr_6, ``AtomSep.writeGpr_7,
  ``AtomSep.writeGpr_8, ``AtomSep.writeGpr_9, ``AtomSep.writeGpr_10, ``AtomSep.writeGpr_11,
  ``AtomSep.writeGpr_12, ``AtomSep.writeGpr_13, ``AtomSep.writeGpr_14, ``AtomSep.writeGpr_15,
  ``AtomSep.writeGpr_16, ``AtomSep.writeGpr_17, ``AtomSep.writeGpr_18, ``AtomSep.writeGpr_19,
  ``AtomSep.writeGpr_20, ``AtomSep.writeGpr_21, ``AtomSep.writeGpr_22, ``AtomSep.writeGpr_23,
  ``AtomSep.writeGpr_24, ``AtomSep.writeGpr_25, ``AtomSep.writeGpr_26, ``AtomSep.writeGpr_27,
  ``AtomSep.writeGpr_28, ``AtomSep.writeGpr_29, ``AtomSep.writeGpr_30]

/-- `O(1)` proof of `rbRaw = rbNorm` bypassing `SimdRegs.write` / `MachineRegs.writeGpr` match
    reduction (avoids 200× kernel `lazy_delta_reduction` height inversions on high-height SIMD terms). -/
meta def mkFastWriteRbEq? (rbRaw rbNorm : Expr) : MetaM (Option Expr) := do
  let rawC := rbRaw.cleanupAnnotations
  let normC := rbNorm.cleanupAnnotations
  let mrTy := mkConst ``AtomSep.MachineRegs
  let srTy := mkConst ``AtomSep.SimdRegs
  if rawC == normC then
    return some (mkApp2 (mkConst ``Eq.refl [Level.one]) mrTy rbNorm)
  unless normC.isAppOfArity ``AtomSep.MachineRegs.mk 35 do return none
  let srOut := (normC.getArg! 34).cleanupAnnotations
  unless srOut.isAppOfArity ``AtomSep.SimdRegs.mk 32 do return none
  -- Case 1: `rbIn.writeVReg128 rd valRaw`
  if rawC.isAppOfArity ``AtomSep.MachineRegs.writeVReg128 3 then
    let rbIn := (rawC.getArg! 0).cleanupAnnotations
    let rd := rawC.getArg! 1; let valRaw := rawC.getArg! 2
    -- Subcase 1a: nested `(rb0.writeVReg128 r1 v1).writeVReg128 r2 v2` (ldpSimd)
    if rbIn.isAppOfArity ``AtomSep.MachineRegs.writeVReg128 3 then
      if (← getEnv).contains ``writeVReg128_two_eq then
        let rb0 := (rbIn.getArg! 0).cleanupAnnotations
        let r1 := rbIn.getArg! 1; let v1 := rbIn.getArg! 2
        if rb0.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
          let sr0 := (rb0.getArg! 34).cleanupAnnotations
          if sr0.isAppOfArity ``AtomSep.SimdRegs.mk 32 then
            if let (some k1, some k2) := (← evalClosedBitVecNat? 5 r1, ← evalClosedBitVecNat? 5 rd) then
              if k1.toNat < 32 && k2.toNat < 32 then
                let srMid := mkAppN (mkConst ``AtomSep.SimdRegs.mk) (sr0.getAppArgs.set! k1.toNat v1)
                let h1 := mkApp2 (mkConst simdWriteNames[k1.toNat]!) sr0 v1
                let h2 := mkApp2 (mkConst simdWriteNames[k2.toNat]!) srMid valRaw
                let prf := mkAppN (mkConst ``writeVReg128_two_eq) #[rb0, r1, rd, v1, valRaw, srMid, srOut, h1, h2]
                return some (← mkExpectedTypeHint prf (← mkEq rbRaw rbNorm))
      return none
    if rbIn.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
      let srIn := (rbIn.getArg! 34).cleanupAnnotations
      if srIn.isAppOfArity ``AtomSep.SimdRegs.mk 32 then
        if let some kBv ← evalClosedBitVecNat? 5 rd then
          let k := kBv.toNat
          if k < 32 then
            let f34 := rbIn.getAppArgs.extract 0 34
            let mkHead := mkAppN (mkConst ``AtomSep.MachineRegs.mk) f34
            let hW := mkApp2 (mkConst simdWriteNames[k]!) srIn valRaw
            let valOut := srOut.getArg! k
            let hSimd ←
              if valRaw == valOut then Pure.pure hW
              else
                let hVal ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type valOut) (← mkEq valRaw valOut)
                let srMidArgs := srIn.getAppArgs.set! k valRaw
                let srMid := mkAppN (mkConst ``AtomSep.SimdRegs.mk) srMidArgs
                let hCg := mkAppN (mkConst simdCongrNames[k]!) ((srMidArgs.push valOut).push hVal)
                Pure.pure (mkAppN (mkConst ``Eq.trans [Level.one])
                  #[srTy, mkApp3 (mkConst ``AtomSep.SimdRegs.write) srIn rd valRaw, srMid, srOut, hW, hCg])
            let prf := mkAppN (mkConst ``congrArg [Level.one, Level.one])
              #[srTy, mrTy, mkApp3 (mkConst ``AtomSep.SimdRegs.write) srIn rd valRaw, srOut, mkHead, hSimd]
            return some (← mkExpectedTypeHint prf (← mkEq rbRaw rbNorm))
  -- Case 2: `(rbIn.writeVReg128 rd val).orFpsr flg` (sqdmulh)
  if rawC.isAppOfArity ``AtomSep.MachineRegs.orFpsr 2 then
    if (← getEnv).contains ``writeVReg128_orFpsr_eq then
      let inner := (rawC.getArg! 0).cleanupAnnotations
      let flg := rawC.getArg! 1
      if inner.isAppOfArity ``AtomSep.MachineRegs.writeVReg128 3 then
        let rbIn := (inner.getArg! 0).cleanupAnnotations
        let rd := inner.getArg! 1; let val := inner.getArg! 2
        if rbIn.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
          let srIn := (rbIn.getArg! 34).cleanupAnnotations
          if srIn.isAppOfArity ``AtomSep.SimdRegs.mk 32 then
            if let some kBv ← evalClosedBitVecNat? 5 rd then
              let k := kBv.toNat
              if k < 32 && val == srOut.getArg! k then
                let hW := mkApp2 (mkConst simdWriteNames[k]!) srIn val
                let prf := mkAppN (mkConst ``writeVReg128_orFpsr_eq) #[rbIn, rd, val, flg, srOut, hW]
                return some (← mkExpectedTypeHint prf (← mkEq rbRaw rbNorm))
  -- Case 3: `rbIn.writeReg64 (.gpr k#5) val`
  if rawC.isAppOfArity ``AtomSep.MachineRegs.writeReg64 3 then
    let rbIn := (rawC.getArg! 0).cleanupAnnotations
    let r := (rawC.getArg! 1).cleanupAnnotations
    let val := rawC.getArg! 2
    if rbIn.isAppOfArity ``AtomSep.MachineRegs.mk 35 && r.isAppOfArity ``Arm64.Reg.gpr 1 then
      if let some kBv ← evalClosedBitVecNat? 5 (r.getArg! 0) then
        let k := kBv.toNat
        if k < 31 && val == normC.getArg! k then
          let prf := mkApp2 (mkConst writeGprNames[k]!) rbIn val
          return some (← mkExpectedTypeHint prf (← mkEq rbRaw rbNorm))
  return none

private meta partial def cleanReadsFromRb (f34 sv32 : Array Expr) (rbPrevC : Expr)
    (depth : Nat) (e : Expr) : MetaM Expr := do
  if depth == 0 then return e
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``AtomSep.MachineRegs.readVReg128 2 && (c.getArg! 0).cleanupAnnotations == rbPrevC then
    if let some bv ← evalClosedBitVecNat? 5 (c.getArg! 1) then
      if bv.toNat < 32 then return sv32[bv.toNat]!
  if c.isAppOfArity ``AtomSep.MachineRegs.readReg64 2 && (c.getArg! 0).cleanupAnnotations == rbPrevC then
    let r := (c.getArg! 1).cleanupAnnotations
    if r.isConstOf ``Arm64.Reg.xzr then return mkBv64OfNat 0
    if let some idx := gprIndex? r then return f34[idx]!
  if c.isAppOfArity ``AtomSep.MachineRegs.readReg32 2 && (c.getArg! 0).cleanupAnnotations == rbPrevC then
    let r := (c.getArg! 1).cleanupAnnotations
    if r.isConstOf ``Arm64.Reg.xzr then return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit 0)
    if let some idx := gprIndex? r then
      if idx < 31 then return mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 32) f34[idx]!
  match e with
  | .app fn arg =>
    let fn' ← cleanReadsFromRb f34 sv32 rbPrevC (depth - 1) fn
    let arg' ← cleanReadsFromRb f34 sv32 rbPrevC (depth - 1) arg
    if fn' == fn && arg' == arg then return e else return mkApp fn' arg'
  | _ => return e

private meta def fastNormRb? (rbPrev rbRaw : Expr) : MetaM (Option (Expr × Expr)) := do
  let rbPrevC := rbPrev.cleanupAnnotations
  unless rbPrevC.isAppOfArity ``AtomSep.MachineRegs.mk 35 do return none
  let srPrevC := (rbPrevC.getArg! 34).cleanupAnnotations
  unless srPrevC.isAppOfArity ``AtomSep.SimdRegs.mk 32 do return none
  let f34 := rbPrevC.getAppArgs.extract 0 34
  let sv32 := srPrevC.getAppArgs
  let rbRawC := rbRaw.cleanupAnnotations
  let mkRb := fun (f : Array Expr) (s : Array Expr) =>
    mkAppN (mkConst ``AtomSep.MachineRegs.mk) (f.push (mkAppN (mkConst ``AtomSep.SimdRegs.mk) s))
  let mkRefl := fun (rbNorm : Expr) => do
    if let some hFast ← mkFastWriteRbEq? rbRaw rbNorm then
      return some (rbNorm, hFast)
    let h ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``AtomSep.MachineRegs) rbNorm)
      (← mkEq rbRaw rbNorm)
    return some (rbNorm, h)
  if rbRawC == rbPrevC then
    return some (rbPrev, mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``AtomSep.MachineRegs) rbPrev)
  if rbRawC.isAppOfArity ``AtomSep.MachineRegs.writeVReg128 3 && (rbRawC.getArg! 0).cleanupAnnotations == rbPrevC then
    if let some vtBv ← evalClosedBitVecNat? 5 (rbRawC.getArg! 1) then
      if vtBv.toNat < 32 then
        let valClean ← cleanReadsFromRb f34 sv32 rbPrevC 12 (rbRawC.getArg! 2)
        return (← mkRefl (mkRb f34 (sv32.set! vtBv.toNat valClean)))
  if rbRawC.isAppOfArity ``AtomSep.MachineRegs.writeReg64 3 && (rbRawC.getArg! 0).cleanupAnnotations == rbPrevC then
    if let some idx := gprIndex? (rbRawC.getArg! 1) then
      if idx < 31 then
        let valClean ← cleanReadsFromRb f34 sv32 rbPrevC 12 (rbRawC.getArg! 2)
        return (← mkRefl (mkRb (f34.set! idx valClean) sv32))
  if rbRawC.isAppOfArity ``AtomSep.MachineRegs.writeReg32 3 && (rbRawC.getArg! 0).cleanupAnnotations == rbPrevC then
    if let some idx := gprIndex? (rbRawC.getArg! 1) then
      if idx < 31 then
        let valClean ← cleanReadsFromRb f34 sv32 rbPrevC 12 (rbRawC.getArg! 2)
        let zext := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 32) (mkNatLit 64) valClean
        return (← mkRefl (mkRb (f34.set! idx zext) sv32))
  if rbRawC.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
    let psClean ← cleanReadsFromRb f34 sv32 rbPrevC 12 (rbRawC.getArg! 32)
    return (← mkRefl (mkRb (f34.set! 32 psClean) sv32))
  return none

private meta def fastFinishStepCont (contGoal : MVarId) (baseExpr : Expr) (curOff : Nat)
    (rbPrev : Expr) : MetaM MVarId :=
  contGoal.withContext do
    let goalTy := (← instantiateMVars (← contGoal.getType)).cleanupAnnotations
    if goalTy.isAppOfArity ``AtomSep.Reaches 4 then
      let onExit := goalTy.getArg! 0
      let pcRaw := goalTy.getArg! 1
      let preRaw := (goalTy.getArg! 2).cleanupAnnotations
      let post := goalTy.getArg! 3
      if preRaw.isAppOfArity ``AtomSep.sepConj 2 then
        let ctx := preRaw.getArg! 0
        let rest1 := (preRaw.getArg! 1).cleanupAnnotations
        if rest1.isAppOfArity ``AtomSep.sepConj 2 &&
           (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``AtomSep.regsOwn 1 then
          let rbRaw := (rest1.getArg! 0).cleanupAnnotations.getArg! 0
          let rTail := rest1.getArg! 1
          if let some (pcNorm, hPc) ← tryCanonSignedAtomPc? baseExpr curOff pcRaw then
            if let some (rbNorm, hRb) ← fastNormRb? rbPrev rbRaw then
              let newPre := mkApp2 (mkConst ``AtomSep.sepConj) ctx
                (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``AtomSep.regsOwn) rbNorm) rTail)
              let mNext ← mkFreshExprSyntheticOpaqueMVar
                (mkApp4 (mkConst ``AtomSep.Reaches) onExit pcNorm newPre post)
              contGoal.assign (mkAppN (mkConst ``AtomSep.Reaches.congr_pc_regs_ctx)
                #[onExit, pcRaw, pcNorm, ctx, rTail, rbRaw, rbNorm, post, hPc, hRb, mNext])
              return mNext.mvarId!
    finishStepCont contGoal baseExpr curOff (normPcAndRegs := true)

private meta def fastProveCheckMemSPAligned (instExpr baseReg rbExpr : Expr) : MetaM Expr := do
  if !baseReg.cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
    return ← mkBoolReflTrue (mkApp2 (mkConst ``AtomSep.checkMemSPAligned) instExpr rbExpr)
  let rbC := rbExpr.cleanupAnnotations
  if rbC.isAppOfArity ``AtomSep.MachineRegs.mk 35 then
    if let some hMod16 ← proveSpMod16Zero? (rbC.getArg! 31) then
      return ← mkExpectedTypeHint
        (mkApp2 (mkConst ``AtomSep.spAligned_of_mod16) rbExpr hMod16)
        (← mkEq (mkApp2 (mkConst ``AtomSep.checkMemSPAligned) instExpr rbExpr) (mkConst ``Bool.true))
  proveCheckMemSPAligned instExpr rbExpr

/-- Fast-path pure SIMD/FP/GPR/stack-Q/ld1r stepper running BEFORE `symStepCore` in `O(log N)`. -/
meta def tryStepNtt768Simd? (mvarId : MVarId)
    (cached? : Option CachedAtomFacts := none) : MetaM (Option MVarId) := do
  mvarId.withContext do
    let goalTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let (onExit, pcOrig, P, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let some (plExpr, atomIdExpr, curOff, hPcEq?) ← parseAtomPc? pcOrig | return none
    if curOff % 4 != 0 then return none
    let flat ← flattenSepConj P
    let some (atomExpr, ctx0, hCode0, _, ctxIdxs0) ←
      (try some <$> resolveCodeAtomAndCtx flat.atoms plExpr atomIdExpr none catch _ => Pure.pure none) | return none
    let (regsIdx, rbExpr) ← findRegsOwnInAtoms flat.atoms ctxIdxs0
    let kWord := curOff / 4
    let atomIdCanon := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.id) atomExpr
    let baseExpr := mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) plExpr atomIdCanon
    let targetPc ← mkAppM ``HAdd.hAdd #[baseExpr, mkBv64OfNat curOff]
    let relocW ← whnf (mkApp2 (mkConst ``AtomSep.ObjLink.relocSiteAt)
      (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.relocs) atomExpr) (mkNatLit curOff))
    unless relocW.isAppOfArity ``Option.none 1 do return none
    let w0 := mkApp2 (mkConst ``Arm64.word32OfBytesLE)
      (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr) (mkNatLit curOff)
    let (wU32, wLit) ← match cached?.bind fun c => c.wordTree?.bind fun (_, _, ws) =>
        if c.atomExpr == atomExpr && kWord < ws.size then some ws[kWord]! else none with
      | some wl =>
        let some wBv ← evalClosedBitVecNat? 32 wl | return none
        Pure.pure (wBv.toNat.toUInt32, wl)
      | none =>
        let some wBv ← evalClosedBitVecNat? 32 w0 | return none
        Pure.pure (wBv.toNat.toUInt32, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wBv.toNat))
    let decW ← whnf (mkApp (mkConst ``Arm64.decode) wLit)
    unless decW.isAppOfArity ``Option.some 2 do return none
    let instExpr ← preReduceConcreteRegs (decW.getArg! 1)
    let mkAtomSideArgs? : MetaM (Option (Array (Name × Expr))) := do
      if let some c := cached? then
        if c.atomExpr == atomExpr && curOff + 4 ≤ c.atomLen then
          let leLitProp ← mkAppM ``LE.le #[mkNatLit (curOff + 4), mkNatLit c.atomLen]
          if let some hLeLit ← mkCheckedDecideProof? leLitProp then
            let hBnd ← mkAppM ``Eq.mp #[← mkCongrArg (← mkAppM ``LE.le #[mkNatLit (curOff + 4)]) c.hAtomLenSymm, hLeLit]
            let hOffAlign ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
              (← mkEq (← mkAppM ``HMod.hMod #[mkNatLit curOff, mkNatLit 4]) (mkNatLit 0))
            if let some (treeE, hChk, wLits) := c.wordTree? then
              if kWord < wLits.size then
                let some hDecLit ← mkFastDecodeProof wU32 wLit instExpr | return none
                let hMul4 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit curOff))
                  (← mkEq (← mkAppM ``HMul.hMul #[mkNatLit 4, mkNatLit kWord]) (mkNatLit curOff))
                let hLookup ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 32)) wLit)
                  (← mkEq (mkApp2 (mkConst ``Ntt768SimdMoves.WordTree.lookup) treeE (mkNatLit kWord)) wLit)
                let hDec := mkAppN (mkConst ``Ntt768SimdMoves.decode_of_checkWordTree)
                  #[c.bytesExpr, treeE, mkNatLit kWord, mkNatLit curOff, wLit, instExpr, hChk, hMul4, hBnd, hLookup, hDecLit]
                return some #[(`hctx, hCode0), (`hoff_align, hOffAlign), (`hoff_bound, hBnd), (`halign_atom, c.hAlignAtom), (`hdec, hDec)]
            let some hDec ← mkCheckedDecideProof? (← mkEq (mkApp (mkConst ``Arm64.decode) w0)
              (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr)) | return none
            return some #[(`hctx, hCode0), (`hoff_align, hOffAlign), (`hoff_bound, hBnd), (`halign_atom, c.hAlignAtom), (`hdec, hDec)]
      let some hDec ← mkCheckedDecideProof? (← mkEq (mkApp (mkConst ``Arm64.decode) w0)
        (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr)) | return none
      return some #[(`hctx, hCode0), (`hdec, hDec)]
    -- Fast path A: pure AdvSIMD / FP / GPR instruction
    if let some hEval ← evalFastNtt768Simd? targetPc instExpr rbExpr then
      let some baseArgs ← mkAtomSideArgs? | return none
      let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
        #[ctx0, mkApp (mkConst ``AtomSep.regsOwn) rbExpr] flat.atoms (ctxIdxs0 ++ #[regsIdx])
      let contGoal ← applyStepLemma arrGoal ``AtomSep.ObjLink.step_atom_pure_noReloc (baseArgs.push (`heval, hEval))
      return some (← fastFinishStepCont contGoal baseExpr curOff rbExpr)
    -- Fast path B: `ldr q_t, [base, #imm]` / `str q_t, [base, #imm]` on `ptsTo addr dq (leBytes128 val)`
    let instC := instExpr.cleanupAnnotations
    let isLdrQ := instC.isAppOfArity ``Arm64.Instr.ldrSimd 3 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    let isStrQ := instC.isAppOfArity ``Arm64.Instr.strSimd 3 &&
      (instC.getArg! 0).cleanupAnnotations.isConstOf ``Arm64.SimdMemSize.Q128 &&
      (instC.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.AddrMode.Offset 2
    if isLdrQ || isStrQ then
      let vt := instC.getArg! 1; let am := (instC.getArg! 2).cleanupAnnotations
      let (baseReg, imm, rbC) := (am.getArg! 0, am.getArg! 1, rbExpr.cleanupAnnotations)
      let baseVal ←
        if rbC.isAppOfArity ``AtomSep.MachineRegs.mk 35 && baseReg.cleanupAnnotations.isConstOf ``Arm64.Reg.sp then
          Pure.pure (rbC.getArg! 31)
        else withReducible (whnf (mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr baseReg))
      let eaProbe ← mkAppM ``HAdd.hAdd #[baseVal, imm]
      let matchSlot128 (a : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
        let ac := a.cleanupAnnotations
        if ac.isAppOfArity ``AtomSep.ptsTo 3 then
          let (pAddr, pDq, pBs) := (ac.getArg! 0, ac.getArg! 1, (ac.getArg! 2).cleanupAnnotations)
          if pBs.isAppOfArity ``Arm64.leBytes128 1 &&
             (!isStrQ || pDq.cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full) &&
             (pAddr == eaProbe || (← withReducible (isDefEq pAddr eaProbe))) then
            return some (pAddr, pDq, pBs.getArg! 0)
        return none
      let some extraArgs ← mkAtomSideArgs? | return none
      let hSp ← fastProveCheckMemSPAligned instExpr baseReg rbExpr
      let rawEa ← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr baseReg, imm]
      let mut ptsHit? : Option (Nat × Expr × Expr × Expr) := none
      for i in [0 : flat.atoms.size] do
        if i != regsIdx && !ctxIdxs0.contains i then
          if let some (pAddr, pDq, oldVal) ← matchSlot128 flat.atoms[i]! then
            ptsHit? := some (i, pAddr, pDq, oldVal); break
      let some (ptsIdx, pAddr, _, oldVal) := ptsHit? | return none
      let hAddr ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type pAddr) (← mkEq rawEa pAddr)
      let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
        #[ctx0, mkApp (mkConst ``AtomSep.regsOwn) rbExpr, flat.atoms[ptsIdx]!] flat.atoms (ctxIdxs0 ++ #[regsIdx, ptsIdx])
      if isLdrQ then
        let hAd := mkAppN (mkConst ``Ntt768SimdMoves.evalMemReadAddr_ldrQ128_addr) #[targetPc, vt, baseReg, imm, pAddr, rbExpr, hAddr]
        let hFin := mkAppN (mkConst ``Ntt768SimdMoves.evalMemReadFinish_ldrQ128_leBytes128) #[targetPc, vt, baseReg, imm, rbExpr, oldVal]
        let contGoal ← applyStepLemma arrGoal ``AtomSep.step_atom_memRead_noReloc (extraArgs ++ #[(`hsp, hSp), (`had, hAd), (`hlen, mkApp (mkConst ``AtomSep.length_leBytes128) oldVal), (`hfin, hFin)])
        return some (← fastFinishStepCont contGoal baseExpr curOff rbExpr)
      else
        let some vtBv ← evalClosedBitVecNat? 5 vt | return none
        let rawVtVal := mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbExpr vt
        let vtVal ←
          if rbC.isAppOfArity ``AtomSep.MachineRegs.mk 35 &&
             (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``AtomSep.SimdRegs.mk 32 && vtBv.toNat < 32 then
            Pure.pure ((rbC.getArg! 34).cleanupAnnotations.getArg! vtBv.toNat)
          else withReducible (whnf rawVtVal)
        let hVal ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv128Type vtVal) (← mkEq rawVtVal vtVal)
        let hEval := mkAppN (mkConst ``Ntt768SimdMoves.evalMemWrite_strQ128_addr) #[targetPc, vt, baseReg, imm, pAddr, rbExpr, vtVal, hAddr, hVal]
        let contGoal ← applyStepLemma arrGoal ``AtomSep.step_atom_memWrite_ptsTo_noReloc (extraArgs ++ #[(`hsp, hSp), (`heval, hEval), (`hlen, mkApp2 (mkConst ``Ntt768SimdMoves.leBytes128_len_eq) oldVal vtVal)])
        return some (← fastFinishStepCont contGoal baseExpr curOff rbExpr)
    -- Fast path C: `ld1r { vt.2d }, [rn]` on `ptsTo addr dq (leBytes64 rc)`
    if instC.isAppOfArity ``Arm64.Instr.simdLd1r 6 then
      let (q, sz, rn, postIdx, rm, vt) := (instC.getArg! 0, instC.getArg! 1, instC.getArg! 2, instC.getArg! 3, instC.getArg! 4, instC.getArg! 5)
      if (← evalBoolArg? q) == some true && (← evalClosedBitVecNat? 2 sz) == some 3#2 &&
         (← evalBoolArg? postIdx) == some false && (← evalClosedBitVecNat? 5 rm) == some 31#5 then
        let rnVal ← withReducible (whnf (mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr rn))
        let matchSlot64 (a : Expr) : MetaM (Option (Expr × Expr)) := do
          let ac := a.cleanupAnnotations
          if ac.isAppOfArity ``AtomSep.ptsTo 3 then
            let (pAddr, pBs) := (ac.getArg! 0, (ac.getArg! 2).cleanupAnnotations)
            if pBs.isAppOfArity ``Arm64.leBytes64 1 && (pAddr == rnVal || (← withReducible (isDefEq pAddr rnVal))) then
              return some (pAddr, pBs.getArg! 0)
          return none
        let some extraArgs ← mkAtomSideArgs? | return none
        let hSp ← fastProveCheckMemSPAligned instExpr rn rbExpr
        let rawEa := mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbExpr rn
        let mut ptsHit64? : Option (Nat × Expr × Expr) := none
        for i in [0 : flat.atoms.size] do
          if i != regsIdx && !ctxIdxs0.contains i then
            if let some (pAddr, rcVal) ← matchSlot64 flat.atoms[i]! then ptsHit64? := some (i, pAddr, rcVal); break
        let some (ptsIdx, pAddr, rcVal) := ptsHit64? | return none
        let hAddr ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type pAddr) (← mkEq rawEa pAddr)
        let (arrGoal, _) ← rearrangeReachesGoal mvarId onExit pcOrig targetPc hPcEq? P post
          #[ctx0, mkApp (mkConst ``AtomSep.regsOwn) rbExpr, flat.atoms[ptsIdx]!] flat.atoms (ctxIdxs0 ++ #[regsIdx, ptsIdx])
        let hAd := mkAppN (mkConst ``Ntt768SimdMoves.evalMemReadAddr_ld1r2d_addr) #[targetPc, rn, vt, pAddr, rbExpr, hAddr]
        let hFin := mkAppN (mkConst ``Ntt768SimdMoves.evalMemReadFinish_ld1r2d_leBytes64) #[targetPc, rn, vt, rbExpr, rcVal]
        let contGoal ← applyStepLemma arrGoal ``AtomSep.step_atom_memRead_noReloc (extraArgs ++ #[(`hsp, hSp), (`had, hAd), (`hlen, mkApp (mkConst ``AtomSep.length_leBytes64) rcVal), (`hfin, hFin)])
        return some (← fastFinishStepCont contGoal baseExpr curOff rbExpr)
    return none

meta def stepSingleNtt768Instr (mvarId : MVarId)
    (cached? : Option CachedAtomFacts := none) : MetaM MVarId := do
  let saved ← saveState
  try
    if let some g' ← tryStepNtt768Simd? mvarId cached? then return g'
  catch _ => restoreState saved
  symStepCore mvarId (isAutoLoop := true)

meta def runNtt768ChunkCut (mvarId0 : MVarId) (initBaseExpr : Expr)
    (stopOff? : Option Nat) (maxSteps : Nat) (latchMode : LatchMode)
    (cached? : Option CachedAtomFacts := none) :
    MetaM (MVarId × Nat × Bool × Option Exception) := do
  let curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
  if let some stopOff := stopOff? then
    if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then return (curGoal, 0, true, none)
  curGoal.withContext do
    let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
    unless goalTy.isAppOfArity ``AtomSep.Reaches 4 do
      throwError "ntt768_chunk_steps: expected `Reaches` goal"
    let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
    let (mPcNext, mPNext) := (← mkFreshExprMVar bv64Type, ← mkFreshExprMVar (mkConst ``AtomSep.SepProp))
    let midPost := Expr.lam `pc' bv64Type (mkApp2 (mkConst ``AtomSep.sepConj)
      (mkApp (mkConst ``AtomSep.pure) (mkApp3 (mkConst ``Eq [Level.one]) bv64Type (.bvar 0) mPcNext)) mPNext) .default
    let rawChunkTy := mkApp4 (mkConst ``AtomSep.Reaches) onExit pc0 P0 midPost
    let savedBeforeChunk ← saveState
    let mChunk ← mkFreshExprSyntheticOpaqueMVar rawChunkTy
    let mut subGoal := mChunk.mvarId!
    let mut stepsDone := 0; let mut reachedStop := false; let mut lastErr? : Option Exception := none
    while stepsDone < maxSteps do
      if let some stopOff := stopOff? then
        if (← isGoalAtAtomStopOff subGoal initBaseExpr stopOff) then reachedStop := true; break
      let savedStep ← saveState
      try subGoal ← stepSingleNtt768Instr subGoal cached?; stepsDone := stepsDone + 1
      catch err => restoreState savedStep; lastErr? := some err; break
    if stepsDone == 0 then restoreState savedBeforeChunk; return (curGoal, 0, false, lastErr?)
    subGoal ← finishStepCont subGoal (mkBv64OfNat 0) 0 (normPcAndRegs := false) (reassocPre := true)
    subGoal ← normGoalRegsInPlace subGoal (etaBareFVar := false)
    if let some stopOff := stopOff? then
      if (← isGoalAtAtomStopOff subGoal initBaseExpr stopOff) then reachedStop := true
    let (pcEnd, PEnd) ← subGoal.withContext do
      let endTy := (← instantiateMVars (← subGoal.getType)).cleanupAnnotations
      let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
      unless (← isDefEq mPcNext pcE) && (← isDefEq mPNext pE) do
        throwError "ntt768_chunk_steps: internal error unifying chunk boundary state"
      subGoal.assign (mkApp3 (mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
      Pure.pure (← instantiateMVars pcE, ← instantiateMVars pE)
    let (chunkPrf, chunkTy) := (← instantiateMVars mChunk, ← instantiateMVars rawChunkTy)
    let mNext ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post)
    let cutBody := mkAppN (mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
    curGoal.assign (mkApp (Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
    return (← latchGoalRegsIfNeeded mNext.mvarId! latchMode, stepsDone, reachedStop, lastErr?)

meta def ntt768ChunkStepsCore (mvarId0 : MVarId) (chunkSize : Nat := 64) (maxChunks : Nat := 256)
    (stopOff? : Option Nat := none) (latchMode : LatchMode := .auto) : MetaM MVarId :=
  withStepperRecDepth <| withDeepSliceMode do
    let mut curGoal ← normGoalRegsInPlace mvarId0 (etaBareFVar := false)
    let cached? ← buildCachedAtomFacts? curGoal
    let initBaseExpr ← curGoal.withContext do
      let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
      let some (initPl, initAtomId, _, _) ← parseAtomPc? (goalTy.getArg! 1)
        | throwError "ntt768_chunk_steps: PC is not at `pl.atomAddr <id> [+ <off>]`"
      Pure.pure (mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) initPl initAtomId)
    let mut chunksDone := 0; let mut totalSteps := 0; let mut lastErr? : Option Exception := none
    while chunksDone < maxChunks do
      if let some stopOff := stopOff? then
        if (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) then break
      let stillOnAtom ← curGoal.withContext do
        let gTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
        if gTy.isAppOfArity ``AtomSep.Reaches 4 then Pure.pure (← parseAtomPc? (gTy.getArg! 1)).isSome
        else Pure.pure false
      if !stillOnAtom && totalSteps > 0 then break
      let (nextGoal, stepsInChunk, reachedStop, err?) ←
        runNtt768ChunkCut curGoal initBaseExpr stopOff? chunkSize latchMode cached?
      curGoal := nextGoal
      if err?.isSome then lastErr? := err?
      if stepsInChunk == 0 then
        if stopOff?.isNone && totalSteps == 0 then
          if let some err := lastErr? then throw err
        break
      totalSteps := totalSteps + stepsInChunk; chunksDone := chunksDone + 1
      if reachedStop || stepsInChunk < chunkSize then break
    if let some stopOff := stopOff? then
      unless (← isGoalAtAtomStopOff curGoal initBaseExpr stopOff) do
        curGoal.withContext do
          let endPc := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations.getArg! 1
          let atMsg ← if let some (_, _, curOff, _) ← parseAtomPc? endPc then Pure.pure m!"offset {fmtHexOff curOff}"
            else Pure.pure m!"PC `{endPc}`"
          match lastErr? with
          | some err => throwError "ntt768_chunk_steps: stopped early at {atMsg} before {fmtHexOff stopOff}: {err.toMessageData}"
          | none => throwError "ntt768_chunk_steps: reached chunk limit at {atMsg} before {fmtHexOff stopOff}"
    return curGoal

elab "ntt768_step" : tactic => withMainContext do
  let g ← getMainGoal
  let g' ← withStepperRecDepth (withDeepSliceMode (stepSingleNtt768Instr g))
  replaceMainGoal [g']

syntax (name := ntt768ChunkStepsTac)
  "ntt768_chunk_steps" (" (" symChunkKV,* ")")? (ppSpace colGt &"to" ppSpace colGt num)? : tactic

@[tactic ntt768ChunkStepsTac]
meta def evalNtt768ChunkSteps : Tactic := fun stx => withRef stx <| withMainContext do
  let (kvs, stopOff?) ← match stx with
    | `(tactic| ntt768_chunk_steps ( $[$ks:symChunkKV],* ) to $off:num) => Pure.pure (ks, some off.getNat)
    | `(tactic| ntt768_chunk_steps ( $[$ks:symChunkKV],* )) => Pure.pure (ks, none)
    | `(tactic| ntt768_chunk_steps to $off:num) => Pure.pure (#[], some off.getNat)
    | `(tactic| ntt768_chunk_steps) => Pure.pure (#[], none)
    | _ => throwUnsupportedSyntax
  let (chunkSize, maxChunks, latchMode) ← parseSymChunkKVs kvs
  replaceMainGoal [← ntt768ChunkStepsCore (← getMainGoal) chunkSize maxChunks stopOff? latchMode]


end LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
