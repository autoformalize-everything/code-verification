/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase -- proof-setup: allow-public-import
import ProofLib
import ProofLib.Process.FastElfCore
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
import LibsignalBinary.Proofs.Crypto.MlKem.AutoKyberKeccakEngine
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakDec
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoKyberKeccakEngine
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a

/-!
# Extra-Block Refill Iteration (`KyberKeyGenSampleKeccak3`)

Proves `kg_sample_keccak3_ok : KgSampleKeccak3Spec` (`+0x240c → +0x2458 → (+0x31d0 | +0x240c)`
of `kyberKeyGenNeonAtom`) (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak3

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac MachineRegs SimdRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (KeccakState keccakF1600Round keccakF1600 keccakAbsorb keccakPermuteN)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  clampSampled packHalfwordsLE RejSlotRawInv RejSlotClampedInv shake128BlockAt_length parseRej12Candidates_shake128FirstBlocks_succ
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane lane64_dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (subAtom shiftPl codeAtomLoaded_subslice_noRelocs lane64_simdZip1_2d lane64_simdZip2_2d)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx ctx_kyberKeyGenNeon ctx_keccakRc)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase (
  kgRefillHdrOff kgRefillK6Off kgPostRefillOff KgPostSqzRegs kgScratchUninit
  spDual spU16 kgExtraHdrVState kgExtraHdrSpills KgSampleRej2Spec KgSampleKeccak3Spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (shake128Seed shake128BlockAt_of_permute_succ)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakDec (decK6VState decK6Keep decK7VState decK7Keep)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (uninit16Range ptsToUninit_eq_uninit16Range rate21LanesAt fold_rate21LanesAt)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4 slots4 sqz4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 (RejWrapKeep)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp (ClampKeepGpr cnts4_sp_eq clamp2Simd)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  rej_extra1_clamped RowClampedInv bupd_uninit_at_tail enter_seg_block exit_seg_block step_keccak_block exit_keccak_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a (lane64_zext64_fin0)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a (enter_clamp2_block exit_clamp2_done_block exit_clamp2_more_block)

private theorem sqz_ite_true {α : Sort _} {c : Prop} [inst : Decidable c] (hc : c) (t e : α) : (if c then t else e) = t := by
  cases inst with | isTrue _ => rfl | isFalse h => exact absurd hc h
private theorem sqz_ite_false {α : Sort _} {c : Prop} [inst : Decidable c] (hc : ¬c) (t e : α) : (if c then t else e) = e := by
  cases inst with | isTrue h => exact absurd h hc | isFalse _ => rfl
private theorem sqz_guard_false {u M V M' V' : BitVec 32} (hu : u &&& M = V) (hd : ((V &&& M') == (V' &&& M)) = false) : ¬(((u &&& M') == V') = true) := by
  intro heq; have h1 := eq_of_beq heq
  have h2 : V &&& M' = V' &&& M := calc V &&& M' = (u &&& M) &&& M' := by rw [hu]
    _ = u &&& (M &&& M') := BitVec.and_assoc _ _ _
    _ = u &&& (M' &&& M) := by rw [BitVec.and_comm M M']
    _ = (u &&& M') &&& M := (BitVec.and_assoc _ _ _).symm
    _ = V' &&& M := by rw [h1]
  rw [h2, beq_self_eq_true] at hd; cases hd
private theorem sqz_ite_gf {α : Sort _} {u M V M' V' : BitVec 32} {t e : α} (hu : u &&& M = V) (hd : ((V &&& M') == (V' &&& M)) = false := by rfl) :
    (if ((u &&& M') == V') = true then t else e) = e := sqz_ite_false (sqz_guard_false hu hd) t e
private theorem sqz_ite_geqf {α : Sort _} {u M V C : BitVec 32} {t e : α} (hu : u &&& M = V) (hd : ((C &&& M) == V) = false := by rfl) :
    (if (u == C) = true then t else e) = e := sqz_ite_false (fun h => by rw [← eq_of_beq h, hu, beq_self_eq_true] at hd; cases hd) t e
private theorem sqz_ite_gaf {α : Sort _} {u M V M' V' : BitVec 32} {b : Bool} {t e : α} (hu : u &&& M = V) (hd : ((V &&& M') == (V' &&& M)) = false := by rfl) :
    (if (((u &&& M') == V') && b) = true then t else e) = e := sqz_ite_false (fun h => sqz_guard_false hu hd (Bool.and_eq_true _ _ |>.mp h).1) t e
private theorem sqz_ite_gof {α : Sort _} {u M V M1 V1 M2 V2 : BitVec 32} {t e : α} (hu : u &&& M = V)
    (hd1 : ((V &&& M1) == (V1 &&& M)) = false := by rfl) (hd2 : ((V &&& M2) == (V2 &&& M)) = false := by rfl) :
    (if (((u &&& M1) == V1) || ((u &&& M2) == V2)) = true then t else e) = e :=
  sqz_ite_false (fun h => (Bool.or_eq_true _ _ |>.mp h).elim (sqz_guard_false hu hd1) (sqz_guard_false hu hd2)) t e
private theorem sqz_ite_gt {α : Sort _} {u M V M' V' : BitVec 32} {t e : α} (hu : u &&& M = V)
    (hs : (M &&& M' == M') = true := by rfl) (hv : (V &&& M' == V') = true := by rfl) : (if ((u &&& M') == V') = true then t else e) = t :=
  sqz_ite_true (by
    have : u &&& M' = V' := calc u &&& M' = u &&& (M &&& M') := by rw [eq_of_beq hs]
      _ = (u &&& M) &&& M' := (BitVec.and_assoc _ _ _).symm
      _ = V &&& M' := by rw [hu]
      _ = V' := eq_of_beq hv
    rw [this, beq_self_eq_true]) t e
local macro "sqz_dec_false " hu:ident : tactic =>
  `(tactic| first | rw [sqz_ite_gf $hu] | rw [sqz_ite_geqf $hu] | rw [sqz_ite_gaf $hu] | rw [sqz_ite_gof $hu])
private theorem decode_simdPermute_eq {u : BitVec 32} {inst : Arm64.Instr} (hu : u &&& 0xbf208c00#32 = 0x0e000800#32)
    (hf : some (.simdPermute (u.getLsbD 30) (u.extractLsb' 22 2) (u.extractLsb' 16 5) (u.extractLsb' 12 3) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by
  refine Eq.trans ?_ hf; dsimp (config := { iota := false, proj := false }) only [Arm64.decode]; repeat sqz_dec_false hu
  rw [sqz_ite_gt hu]
private theorem evalSimdPermuteVal_zip1_eq (vn vm : BitVec 128) : AtomSep.evalSimdPermuteVal true 3#2 3#3 vn vm = Ntt1024Base.simdZip1_2d vn vm := by
  rw [AtomSep.evalSimdPermuteVal_zip1_2d]
  unfold AtomSep.Pure.simdZip1_64 AtomSep.Pure.ofFn64 AtomSep.Pure.lane64 Ntt1024Base.simdZip1_2d LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 lane64; bv_solve
private theorem evalSimdPermuteVal_zip2_eq (vn vm : BitVec 128) : AtomSep.evalSimdPermuteVal true 3#2 7#3 vn vm = Ntt1024Base.simdZip2_2d vn vm := by
  rw [AtomSep.evalSimdPermuteVal_zip2_2d]
  unfold AtomSep.Pure.simdZip2_64 AtomSep.Pure.ofFn64 AtomSep.Pure.lane64 Ntt1024Base.simdZip2_2d LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 lane64; bv_solve
private theorem evalPure_zip1_2d (pc : BitVec 64) (rm rn rd : Arm64.VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 3#2 rm 3#3 rn rd) rb = some (pc + 4#64, rb.writeVReg128 rd (Ntt1024Base.simdZip1_2d (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  change some (_, rb.writeVReg128 rd (AtomSep.evalSimdPermuteVal true 3#2 3#3 _ _)) = _; rw [evalSimdPermuteVal_zip1_eq]
private theorem evalPure_zip2_2d (pc : BitVec 64) (rm rn rd : Arm64.VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 3#2 rm 7#3 rn rd) rb = some (pc + 4#64, rb.writeVReg128 rd (Ntt1024Base.simdZip2_2d (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  change some (_, rb.writeVReg128 rd (AtomSep.evalSimdPermuteVal true 3#2 7#3 _ _)) = _; rw [evalSimdPermuteVal_zip2_eq]
private theorem evalPure_mov_v16b (pc : BitVec 64) (rn rd : Arm64.VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 2#2 rn 3#5 rn rd) rb = some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rn)) := by
  change some (_, rb.writeVReg128 rd (rb.readVReg128 rn ||| rb.readVReg128 rn)) = _; rw [BitVec.or_self]
private theorem evalSimdDupScalar_24_eq (vn : BitVec 128) : AsmCore.evalSimdDupScalar 24#5 vn = (lane64 vn ⟨1, by decide⟩).zeroExtend 128 := by
  unfold AsmCore.evalSimdDupScalar AsmCore.getSimdLane lane64; bv_solve
private theorem evalPure_dup_d1 (pc : BitVec 64) (rn rd : Arm64.VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdDupScalar 24#5 rn rd) rb = some (pc + 4#64, rb.writeVReg128 rd ((lane64 (rb.readVReg128 rn) ⟨1, by decide⟩).zeroExtend 128)) := by
  change some (_, rb.writeVReg128 rd (AsmCore.evalSimdDupScalar 24#5 _)) = _; rw [evalSimdDupScalar_24_eq]
private theorem evalPure_mov_xzr (pc : BitVec 64) (rd : Arm64.Reg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.logicalShift .W64 .ORR rd .xzr .xzr .LSL 0) rb = some (pc + 4#64, rb.writeReg64 rd 0#64) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.writeReg]; rfl
private theorem evalPure_mov_gpr (pc : BitVec 64) (rd rm : Arm64.Reg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) rb = some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rm)) := by
  have h : 0#64 ||| Arm64.shiftVal .W64 (rb.readReg64 rm) .LSL 0 = rb.readReg64 rm := by unfold Arm64.shiftVal Arm64.shift64; bv_solve
  change some (_, rb.writeReg64 rd (0#64 ||| Arm64.shiftVal .W64 (rb.readReg64 rm) .LSL 0)) = _; rw [h]
private theorem evalPure_umov_d0 (pc : BitVec 64) (rn rd : Arm64.VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 0x08#5 0x7#4 rn rd) rb =
      some (pc + 4#64, rb.writeReg .W64 (Arm64.Reg.fromZRBits rd) (lane64 (rb.readVReg128 rn) ⟨0, by decide⟩)) := by
  have h : (AsmCore.getSimdLane (rb.readVReg128 rn) 64 0).truncate 64 = lane64 (rb.readVReg128 rn) ⟨0, by decide⟩ := by unfold AsmCore.getSimdLane lane64; bv_solve
  change some (_, rb.writeReg .W64 (Arm64.Reg.fromZRBits rd) ((AsmCore.getSimdLane (rb.readVReg128 rn) 64 0).truncate 64)) = _; rw [h]
private theorem evalPure_umov_d1 (pc : BitVec 64) (rn rd : Arm64.VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdInsDup true false 0x18#5 0x7#4 rn rd) rb =
      some (pc + 4#64, rb.writeReg .W64 (Arm64.Reg.fromZRBits rd) (lane64 (rb.readVReg128 rn) ⟨1, by decide⟩)) := by
  have h : (AsmCore.getSimdLane (rb.readVReg128 rn) 64 1).truncate 64 = lane64 (rb.readVReg128 rn) ⟨1, by decide⟩ := by unfold AsmCore.getSimdLane lane64; bv_solve
  change some (_, rb.writeReg .W64 (Arm64.Reg.fromZRBits rd) ((AsmCore.getSimdLane (rb.readVReg128 rn) 64 1).truncate 64)) = _; rw [h]
private theorem evalPure_fmov_x_d (pc : BitVec 64) (rn rd : Arm64.VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.fmovGprVec true 1#2 0#2 6#3 rn rd) rb =
      some (pc + 4#64, rb.writeReg64 (Arm64.Reg.fromZRBits rd) (lane64 (rb.readVReg128 rn) ⟨0, by decide⟩)) := by
  have h : (rb.readVReg128 rn).truncate 64 = lane64 (rb.readVReg128 rn) ⟨0, by decide⟩ := by unfold lane64; bv_solve
  change some (_, rb.writeReg64 (Arm64.Reg.fromZRBits rd) ((rb.readVReg128 rn).truncate 64)) = _; rw [h]

attribute [local irreducible]
  keccakF1600 keccakF1600Round keccakAbsorb Arm64.leBytes64 Arm64.leBytes128
  Ntt1024Base.simdZip1_2d Ntt1024Base.simdZip2_2d
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.keccakExtractRate
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.shake128BlockAt

/-! ## 1. Tight Region Sub-Atoms (`+0x240c .. +0x31d0`) -/

private theorem kyberKeyGenNeonAtom_bytes_len : kyberKeyGenNeonAtom.bytes.length = 0x72d4 := by rw [← FastElfCore.fastLenBytes_eq_length]; rfl
private def kgRefillRegionAtom : CodeAtom := subAtom 1300 (kyber_slice_bytes% kyberKeyGenNeonAtom 0x240c 0xdc4)
private theorem kgRefillRegion_bytes_eq : kgRefillRegionAtom.bytes = (kyberKeyGenNeonAtom.bytes.drop 0x240c).take 0xdc4 := by
  rw [← FastElfCore.fastDropBytes_eq_drop, ← FastElfCore.fastTake_eq_take]; exact FastElfCore.fastBytesEq_sound (by exact_refl_true)
private theorem kgRefillRegion_norel :
    kyberKeyGenNeonAtom.relocs.all (fun r => decide (r.offset < 0x240c ∨ 0x240c + 0xdc4 ≤ r.offset)) = true := rfl

private theorem kgRefill_subslice_sub {pl : LinkPlacement} {idx rel len : Nat} {bs : List (BitVec 8)}
    (heq : FastElfCore.fastBytesEq bs (FastElfCore.fastTake len (FastElfCore.fastDropBytes rel kgRefillRegionAtom.bytes)) = true)
    (hrel4 : rel % 4 = 0 := by decide) (hlen4 : len % 4 = 0 := by decide) (hbnd : rel + len ≤ 0xdc4 := by decide) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (0x240c + rel))) := by
  have hbs : bs = (kgRefillRegionAtom.bytes.drop rel).take len := by
    rw [← FastElfCore.fastDropBytes_eq_drop, ← FastElfCore.fastTake_eq_take]; exact FastElfCore.fastBytesEq_sound heq
  have hbsFull : bs = (kyberKeyGenNeonAtom.bytes.drop (0x240c + rel)).take len := by
    rw [hbs, kgRefillRegion_bytes_eq, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  have hrelSub : kyberKeyGenNeonAtom.relocs.all
      (fun r => decide (r.offset < 0x240c + rel ∨ (0x240c + rel) + len ≤ r.offset)) = true := by
    rw [List.all_eq_true]; intro r hr
    have h0 := of_decide_eq_true (List.all_eq_true.mp kgRefillRegion_norel r hr)
    exact decide_eq_true (by omega)
  exact codeAtomLoaded_subslice_noRelocs (start := 0x240c + rel) (len := len)
    kyberKeyGenNeonAtom_bytes_len hbsFull hlen4 (by omega) rfl (by omega) hrelSub

local macro "def_kg3_sub " nm:ident nmLen:ident nmNorel:ident nmAlign:ident nmSub:ident
    idx:num rel:num len:num absOff:num : command => `(
  private def $nm : CodeAtom := subAtom $idx (kyber_slice_bytes% kgRefillRegionAtom $rel $len)
  private theorem $nmLen : ($nm).bytes.length = $len := by rw [← FastElfCore.fastLenBytes_eq_length]; rfl
  private theorem $nmNorel : ($nm).relocs = [] := rfl
  private theorem $nmAlign : Nat.max ($nm).align 4 % 4 = 0 := rfl
  private theorem $nmSub (pl : LinkPlacement) :
      CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
        CodeAtomLoaded $nm (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 $absOff)) :=
    kgRefill_subslice_sub (idx := $idx) (rel := $rel) (len := $len) (by exact_refl_true))

def_kg3_sub kgExtraPreK6Atom kgExtraPreK6Atom_len kgExtraPreK6Atom_norel kgExtraPreK6Atom_align kgExtraPreK6Atom_sub 1301 0x0 0x4c 0x240c
def_kg3_sub kgK6Atom kgK6Atom_len kgK6Atom_norel kgK6Atom_align kgK6Atom_sub 1302 0x4c 0x338 0x2458
def_kg3_sub kgExtraK6ToK7Atom kgExtraK6ToK7Atom_len kgExtraK6ToK7Atom_norel kgExtraK6ToK7Atom_align kgExtraK6ToK7Atom_sub 1303 0x384 0x14c 0x2790
def_kg3_sub kgK7Atom kgK7Atom_len kgK7Atom_norel kgK7Atom_align kgK7Atom_sub 1304 0x4d0 0x33c 0x28dc
def_kg3_sub kgExtraSqueeze1Atom kgExtraSqueeze1Atom_len kgExtraSqueeze1Atom_norel kgExtraSqueeze1Atom_align kgExtraSqueeze1Atom_sub 1305 0x80c 0x1ac 0x2c18
def_kg3_sub kgClamp2Atom kgClamp2Atom_len kgClamp2Atom_norel kgClamp2Atom_align kgClamp2Atom_sub 1306 0xce8 0xdc 0x30f4

/-! ## 2. 24-Round Inline NEON `Keccak-f[1600]` Loops `kgK6` & `kgK7` -/

private def kgK6Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsToUninit (sp + 0x7d0#64) 16 ∗ ptsToUninit (sp + 0x800#64) 16 ∗ ptsToUninit (sp + 0x830#64) 16 ∗
  ptsToUninit (sp + 0x840#64) 16 ∗ ptsToUninit (sp + 0x850#64) 16 ∗ ptsToUninit (sp + 0x860#64) 16 ∗
  ptsToUninit (sp + 0x8d0#64) 16 ∗ ptsToUninit (sp + 0x8f0#64) 16 ∗ ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x930#64) 16 ∗ ptsToUninit (sp + 0x940#64) 16

private def kgK6ExitMem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 15)) ∗ ptsTo (sp + 0x800#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ ptsTo (sp + 0x940#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x7d0#64) 16 ∗ ptsToUninit (sp + 0x830#64) 16 ∗ ptsToUninit (sp + 0x840#64) 16 ∗
  ptsToUninit (sp + 0x850#64) 16 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ ptsToUninit (sp + 0x8d0#64) 16 ∗
  ptsToUninit (sp + 0x8f0#64) 16 ∗ ptsToUninit (sp + 0x900#64) 16

set_option maxHeartbeats 400000 in
private theorem kgK6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x950 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x8 = 0#64) (hv : decK6VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK6Keep rb rb' → rb'.x8 = 0xc0#64 →
      decK6VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr kgK6Atom.id + 0x338#64)
        (CodeAtomLoaded kgK6Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK6ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK6Atom.id)
      (CodeAtomLoaded kgK6Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗ kgK6Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 kgK6Atom kgK6Atom_len kgK6Atom_norel kgK6Atom_align
    kgK6Mem kgK6ExitMem decK6VState hsp16 0x2ac 0x334 0x338 9 0 1

private def kgK7Mem (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 5)) ∗ ptsTo (sp + 0x910#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsToUninit (sp + 0x7d0#64) 16 ∗ ptsToUninit (sp + 0x890#64) 16 ∗ ptsToUninit (sp + 0x8a0#64) 16 ∗
  ptsToUninit (sp + 0x8b0#64) 16 ∗ ptsToUninit (sp + 0x8c0#64) 16 ∗ ptsToUninit (sp + 0x8e0#64) 16

private abbrev kgK7ExitMem := kgK7Mem

set_option maxHeartbeats 400000 in
private theorem kgK7_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x930 ≤ 2 ^ 64)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hrc : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hcnt : rb.x10 = 0#64) (hv : decK7VState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, decK7Keep rb rb' → rb'.x10 = 0xc0#64 →
      decK7VState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr kgK7Atom.id + 0x33c#64)
        (CodeAtomLoaded kgK7Atom pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          kgK7ExitMem sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr kgK7Atom.id)
      (CodeAtomLoaded kgK7Atom pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗ kgK7Mem sp s0 s1 ∗ R) post := by
  let _ := hspBnd
  prove_kyber_keccak24 kgK7Atom kgK7Atom_len kgK7Atom_norel kgK7Atom_align
    kgK7Mem kgK7Mem decK7VState hsp16 0x2e4 0x338 0x33c 11 0 1

/-! ## 3. Counter Clamping & Loop-Exit Stepper (`kgClamp2_ok`, `+0x30f4 → +0x31d0 | +0x240c`) -/

private def clamp2ReadKg (sp : BitVec 64)
    (w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 : BitVec 128) : SepProp :=
  ptsTo (sp + 0x420#64) .full (leBytes128 w5) ∗ ptsTo (sp + 0x430#64) .full (leBytes128 w1) ∗
  ptsTo (sp + 0x440#64) .full (leBytes128 w17) ∗ ptsTo (sp + 0x460#64) .full (leBytes128 w4) ∗
  ptsTo (sp + 0x470#64) .full (leBytes128 w25) ∗ ptsTo (sp + 0x480#64) .full (leBytes128 w9) ∗
  ptsTo (sp + 0x4a0#64) .full (leBytes128 w29) ∗ ptsTo (sp + 0x680#64) .full (leBytes128 w23) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 w16) ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 w26) ∗
  ptsTo (sp + 0x700#64) .full (leBytes128 w28) ∗ ptsTo (sp + 0x7c0#64) .full (leBytes128 w6) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 w8) ∗ ptsTo (sp + 0x840#64) .full (leBytes128 w22) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 w14) ∗ ptsTo (sp + 0x860#64) .full (leBytes128 w0) ∗
  ptsTo (sp + 0x8d0#64) .full (leBytes128 w7) ∗ ptsTo (sp + 0x900#64) .full (leBytes128 w13) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 w15) ∗ ptsTo (sp + 0x940#64) .full (leBytes128 w3)

private def clamp2WriteUninitKg (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x450#64) 16 ∗ ptsToUninit (sp + 0x6c0#64) 16 ∗
  ptsToUninit (sp + 0x740#64) 16 ∗ ptsToUninit (sp + 0x750#64) 16 ∗
  ptsToUninit (sp + 0x770#64) 16 ∗ ptsToUninit (sp + 0x790#64) 16 ∗
  ptsToUninit (sp + 0x7a0#64) 16 ∗ ptsToUninit (sp + 0x8e0#64) 16

private def clamp2WrittenKg (sp : BitVec 64) (sv : SimdRegs) : SepProp :=
  ptsTo (sp + 0x450#64) .full (leBytes128 sv.v21) ∗ ptsTo (sp + 0x6c0#64) .full (leBytes128 sv.v17) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 sv.v1) ∗ ptsTo (sp + 0x750#64) .full (leBytes128 sv.v26) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 sv.v4) ∗ ptsTo (sp + 0x790#64) .full (leBytes128 sv.v27) ∗
  ptsTo (sp + 0x7a0#64) .full (leBytes128 sv.v10) ∗ ptsTo (sp + 0x8e0#64) .full (leBytes128 sv.v31)

set_option maxHeartbeats 400000 in
private theorem kgClamp2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {c0 c1 c2 c3 : List Nat} {s0 s1 s2 s3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hi0 : RejSlotRawInv c0 s0 h0) (hi1 : RejSlotRawInv c1 s1 h1)
    (hi2 : RejSlotRawInv c2 s2 h2) (hi3 : RejSlotRawInv c3 s3 h3)
    {w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 : BitVec 128}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hx28 : rb.x28 = 256#64)
    (hcontDone : ∀ rb' : MachineRegs, ClampKeepGpr rb rb' →
      rb'.simd = clamp2Simd rb.simd w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 →
      RejSlotClampedInv c0 256 h0 → RejSlotClampedInv c1 256 h1 →
      RejSlotClampedInv c2 256 h2 → RejSlotClampedInv c3 256 h3 →
      Reaches onExit (pl.atomAddr kgClamp2Atom.id + 0xdc#64)
        (CodeAtomLoaded kgClamp2Atom pl ∗ regsOwn rb' ∗ cnts4 (sp + 0x61d0#64) 256 256 256 256 ∗
          clamp2WrittenKg sp rb.simd ∗
          clamp2ReadKg sp w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 ∗ R) post)
    (hcontMore : ∀ rb' : MachineRegs, ClampKeepGpr rb rb' →
      rb'.simd = clamp2Simd rb.simd w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 →
      (clampSampled s0 < 256 ∨ clampSampled s1 < 256 ∨ clampSampled s2 < 256 ∨ clampSampled s3 < 256) →
      RejSlotClampedInv c0 (clampSampled s0) h0 → RejSlotClampedInv c1 (clampSampled s1) h1 →
      RejSlotClampedInv c2 (clampSampled s2) h2 → RejSlotClampedInv c3 (clampSampled s3) h3 →
      Reaches onExit (pl.atomAddr kgClamp2Atom.id - 0xce8#64)
        (CodeAtomLoaded kgClamp2Atom pl ∗ regsOwn rb' ∗
          cnts4 (sp + 0x61d0#64) (clampSampled s0) (clampSampled s1) (clampSampled s2) (clampSampled s3) ∗
          clamp2WrittenKg sp rb.simd ∗
          clamp2ReadKg sp w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 ∗ R) post) :
    Reaches onExit (pl.atomAddr kgClamp2Atom.id)
      (CodeAtomLoaded kgClamp2Atom pl ∗ regsOwn rb ∗ cnts4 (sp + 0x61d0#64) s0 s1 s2 s3 ∗
        clamp2WriteUninitKg sp ∗
        clamp2ReadKg sp w0 w1 w3 w4 w5 w6 w7 w8 w9 w13 w14 w15 w16 w17 w22 w23 w25 w26 w28 w29 ∗ R) post := by
  prove_clamp2 kgClamp2Atom kgClamp2Atom_len kgClamp2Atom_norel kgClamp2Atom_align
    0x61d0 clamp2WriteUninitKg clamp2WrittenKg clamp2ReadKg pl sp hsp16 hi0 hi1 hi2 hi3 rb hrb_sp hx28
    hcontDone hcontMore

/-! ## 4. Framing Helpers & Part 1 (`kg_refill_preK6_ok`, `+0x240c → +0x2458`) -/

private theorem kgPostSqzRegs_of_wrapKeep {pl : LinkPlacement} {sp : BitVec 64} {c : Nat}
    {rb rb' : MachineRegs} (h : KgPostSqzRegs pl sp c rb) (hk : RejWrapKeep rb rb') : KgPostSqzRegs pl sp c rb' := by
  rcases h with ⟨⟨hsp, h29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩, h1⟩
  rcases hk with ⟨e1, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, _, esp, _, _⟩
  exact ⟨⟨esp.trans hsp, e29.trans h29, e19.trans h19, e20.trans h20, e21.trans h21, e22.trans h22,
          e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26, e27.trans h27, e28.trans h28⟩, e1.trans h1⟩

private theorem kgPostSqzRegs_of_clampKeep {pl : LinkPlacement} {sp : BitVec 64} {c : Nat}
    {rb rb' : MachineRegs} (h : KgPostSqzRegs pl sp c rb) (hk : ClampKeepGpr rb rb') : KgPostSqzRegs pl sp c rb' := by
  rcases h with ⟨⟨hsp, h29, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28⟩, h1⟩
  rcases hk with ⟨e1, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, _, esp, _⟩
  exact ⟨⟨esp.trans hsp, e29.trans h29, e19.trans h19, e20.trans h20, e21.trans h21, e22.trans h22,
          e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26, e27.trans h27, e28.trans h28⟩, e1.trans h1⟩

private theorem fold_sqz4_168_kg (sp : BitVec 64) (b0 b1 b2 b3 : List (BitVec 8)) :
    (ptsTo (sp + 0x5bd0#64) .full b0 ∗ (ptsTo (sp + 0x5c78#64) .full b1 ∗
      (ptsTo (sp + 0x5d20#64) .full b2 ∗ ptsTo (sp + 0x5dc8#64) .full b3))) =
      sqz4 (sp + 0x5bd0#64) 168 .full b0 b1 b2 b3 := by
  unfold sqz4
  rw [show (sp + 0x5bd0#64) + BitVec.ofNat 64 168 = sp + 0x5c78#64 by bv_omega,
      show (sp + 0x5bd0#64) + BitVec.ofNat 64 (2 * 168) = sp + 0x5d20#64 by bv_omega,
      show (sp + 0x5bd0#64) + BitVec.ofNat 64 (3 * 168) = sp + 0x5dc8#64 by bv_omega]

private theorem bupd_sqz4_168_to_uninit_kg {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64} {b0 b1 b2 b3 : List (BitVec 8)}
    {post : BitVec 64 → SepProp} (hb0 : b0.length = 168) (hb1 : b1.length = 168) (hb2 : b2.length = 168) (hb3 : b3.length = 168)
    (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ (ptsToUninit (sp + 0x5bd0#64) 672 ∗ rAfter))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (sqz4 (sp + 0x5bd0#64) 168 .full b0 b1 b2 b3 ∗ rAfter))) post := by
  unfold sqz4
  rw [show (sp + 0x5bd0#64) + BitVec.ofNat 64 168 = sp + 0x5c78#64 by bv_omega,
      show (sp + 0x5bd0#64) + BitVec.ofNat 64 (2 * 168) = sp + 0x5d20#64 by bv_omega,
      show (sp + 0x5bd0#64) + BitVec.ofNat 64 (3 * 168) = sp + 0x5dc8#64 by bv_omega]
  simp only [AtomSep.sepConj_assoc]
  refine bupd_uninit_at_tail hb0 rfl ?_; pull_sp sp [0x5c78]; refine bupd_uninit_at_tail hb1 rfl ?_
  pull_sp sp [0x5d20]; refine bupd_uninit_at_tail hb2 rfl ?_; pull_sp sp [0x5dc8]; refine bupd_uninit_at_tail hb3 rfl ?_
  pull_sp_group sp [0x5bd0, 0x5c78, 0x5d20, 0x5dc8]
  have hmerge : (ptsToUninit (sp + 0x5bd0#64) 168 ∗ (ptsToUninit (sp + 0x5c78#64) 168 ∗
      (ptsToUninit (sp + 0x5d20#64) 168 ∗ ptsToUninit (sp + 0x5dc8#64) 168))) = ptsToUninit (sp + 0x5bd0#64) 672 := by
    symm; rw [show (672 : Nat) = 168 + (168 + (168 + 168)) from rfl,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x5bd0 168,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x5c78 168,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x5d20 168]
  rw [hmerge]; exact hcont

private theorem bring4_to_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx regsAtom a b c d r : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (d ∗ (a ∗ (b ∗ (c ∗ r)))))) post) : Reaches onExit pc (ctx ∗ (regsAtom ∗ (a ∗ (b ∗ (c ∗ (d ∗ r)))))) post := AtomSep.Reaches.mono_pre (by sep_perm) h
private theorem perm_to_rej2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx regsAtom M sq sl cn r : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ regsAtom ∗ cn ∗ sq ∗ sl ∗ (M ∗ r)) post) : Reaches onExit pc (ctx ∗ (regsAtom ∗ ((M ∗ sq) ∗ (sl ∗ (cn ∗ r))))) post := AtomSep.Reaches.mono_pre (by sep_perm) h
private theorem perm_to_clamp2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx regsAtom cr M cw u672 cn sl r : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (cn ∗ (cw ∗ (cr ∗ (M ∗ (u672 ∗ (sl ∗ r)))))))) post) : Reaches onExit pc (ctx ∗ (regsAtom ∗ (cr ∗ (M ∗ (cw ∗ (u672 ∗ (cn ∗ (sl ∗ r)))))))) post := AtomSep.Reaches.mono_pre (by sep_perm) h

private def kgMidV (rb : MachineRegs) (p0 p1 _p2 _p3 : KeccakState) : Prop :=
  rb.x8 = 0#64 ∧ decK6VState rb p0 p1

private def kgMidRestSpills (sp : BitVec 64) (p2 p3 : KeccakState) : SepProp :=
  spDual sp 0x410 p2 p3 20 ∗ spDual sp 0x450 p2 p3 0 ∗ spDual sp 0x490 p2 p3 21 ∗ spDual sp 0x680 p2 p3 22 ∗ spDual sp 0x6a0 p2 p3 17 ∗ spDual sp 0x6b0 p2 p3 12 ∗ spDual sp 0x6c0 p2 p3 18 ∗ spDual sp 0x740 p2 p3 15 ∗ spDual sp 0x750 p2 p3 16 ∗
  spDual sp 0x760 p2 p3 7 ∗ spDual sp 0x770 p2 p3 8 ∗ spDual sp 0x790 p2 p3 11 ∗ spDual sp 0x7a0 p2 p3 23 ∗ spDual sp 0x7e0 p2 p3 2 ∗ spDual sp 0x810 p2 p3 10 ∗ spDual sp 0x820 p2 p3 1 ∗ spDual sp 0x870 p2 p3 3 ∗ spDual sp 0x880 p2 p3 5 ∗
  spDual sp 0x890 p2 p3 13 ∗ spDual sp 0x8a0 p2 p3 19 ∗ spDual sp 0x8b0 p2 p3 6 ∗ spDual sp 0x8c0 p2 p3 14 ∗ spDual sp 0x8e0 p2 p3 24 ∗ spDual sp 0x910 p2 p3 9 ∗ spDual sp 0x920 p2 p3 4 ∗
  spU16 sp 0x110 ∗ spU16 sp 0x120 ∗ spU16 sp 0x130 ∗ spU16 sp 0x140 ∗ spU16 sp 0x150 ∗ spU16 sp 0x160 ∗ spU16 sp 0x170 ∗ spU16 sp 0x180 ∗ spU16 sp 0x190 ∗ spU16 sp 0x1a0 ∗ spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗ spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗
  spU16 sp 0x1f0 ∗ spU16 sp 0x200 ∗ spU16 sp 0x210 ∗ spU16 sp 0x220 ∗ spU16 sp 0x230 ∗ spU16 sp 0x240 ∗ spU16 sp 0x250 ∗ spU16 sp 0x260 ∗ spU16 sp 0x270 ∗ spU16 sp 0x280 ∗ spU16 sp 0x290 ∗ spU16 sp 0x2a0 ∗ spU16 sp 0x2b0 ∗ spU16 sp 0x2c0 ∗
  spU16 sp 0x2d0 ∗ spU16 sp 0x2e0 ∗ spU16 sp 0x2f0 ∗ spU16 sp 0x300 ∗ spU16 sp 0x310 ∗ spU16 sp 0x320 ∗ spU16 sp 0x330 ∗ spU16 sp 0x340 ∗ spU16 sp 0x350 ∗ spU16 sp 0x360 ∗ spU16 sp 0x370 ∗ spU16 sp 0x380 ∗ spU16 sp 0x390 ∗ spU16 sp 0x3a0 ∗
  spU16 sp 0x3b0 ∗ spU16 sp 0x3c0 ∗ spU16 sp 0x3d0 ∗ spU16 sp 0x3e0 ∗ spU16 sp 0x3f0 ∗ spU16 sp 0x400 ∗ spU16 sp 0x420 ∗ spU16 sp 0x430 ∗ spU16 sp 0x440 ∗ spU16 sp 0x460 ∗ spU16 sp 0x470 ∗ spU16 sp 0x480 ∗ spU16 sp 0x4a0 ∗ spU16 sp 0x4b0 ∗
  spU16 sp 0x4c0 ∗ spU16 sp 0x4d0 ∗ spU16 sp 0x4e0 ∗ spU16 sp 0x4f0 ∗ spU16 sp 0x500 ∗ spU16 sp 0x510 ∗ spU16 sp 0x520 ∗ spU16 sp 0x530 ∗ spU16 sp 0x540 ∗ spU16 sp 0x550 ∗ spU16 sp 0x560 ∗ spU16 sp 0x570 ∗ spU16 sp 0x580 ∗ spU16 sp 0x590 ∗
  spU16 sp 0x5a0 ∗ spU16 sp 0x5b0 ∗ spU16 sp 0x5c0 ∗ spU16 sp 0x5d0 ∗ spU16 sp 0x5e0 ∗ spU16 sp 0x5f0 ∗ spU16 sp 0x600 ∗ spU16 sp 0x610 ∗ spU16 sp 0x620 ∗ spU16 sp 0x630 ∗ spU16 sp 0x640 ∗ spU16 sp 0x650 ∗ spU16 sp 0x660 ∗ spU16 sp 0x670 ∗
  spU16 sp 0x690 ∗ spU16 sp 0x6d0 ∗ spU16 sp 0x6e0 ∗ spU16 sp 0x6f0 ∗ spU16 sp 0x700 ∗ spU16 sp 0x710 ∗ spU16 sp 0x720 ∗ spU16 sp 0x730 ∗ spU16 sp 0x780 ∗ spU16 sp 0x7b0 ∗ spU16 sp 0x7c0

private def kgMidSpills (sp : BitVec 64) (p0 p1 p2 p3 : KeccakState) : SepProp :=
  kgK6Mem sp p0 p1 ∗ kgMidRestSpills sp p2 p3

/-! ## 4b. Balanced-Tree Stepper (`bal_spills_only`, `sqz_bal_mem`, `bal_split_offs`, `sym_sqz_fast`, `bupd_forget_sp16`) -/

private def HasTwoU128 (a1 : BitVec 64) (v1 : BitVec 128) (a2 : BitVec 64) (v2 : BitVec 128) (M : SepProp) : Prop := ∃ Rest, M = AtomSep.ptsToU128 a1 .full v1 ∗ (AtomSep.ptsToU128 a2 .full v2 ∗ Rest)
private theorem hasTwoU128_left {a1 a2 : BitVec 64} {v1 v2 : BitVec 128} {L R : SepProp} (h : HasTwoU128 a1 v1 a2 v2 L) : HasTwoU128 a1 v1 a2 v2 (L ∗ R) := by rcases h with ⟨Rest, rfl⟩; exact ⟨Rest ∗ R, by rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]⟩
private theorem hasTwoU128_right {a1 a2 : BitVec 64} {v1 v2 : BitVec 128} {L R : SepProp} (h : HasTwoU128 a1 v1 a2 v2 R) : HasTwoU128 a1 v1 a2 v2 (L ∗ R) := by rcases h with ⟨Rest, rfl⟩; exact ⟨L ∗ Rest, AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)⟩
private theorem hasTwoU128_lr {a1 a2 : BitVec 64} {v1 v2 : BitVec 128} {L R : SepProp} (h1 : Ntt1024InvV0.HasU128 a1 v1 L) (h2 : Ntt1024InvV0.HasU128 a2 v2 R) : HasTwoU128 a1 v1 a2 v2 (L ∗ R) := by rcases h1 with ⟨RL, rfl⟩; rcases h2 with ⟨RR, rfl⟩; exact ⟨RL ∗ RR, AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)⟩
private theorem hasTwoU128_rl {a1 a2 : BitVec 64} {v1 v2 : BitVec 128} {L R : SepProp} (h1 : Ntt1024InvV0.HasU128 a2 v2 L) (h2 : Ntt1024InvV0.HasU128 a1 v1 R) : HasTwoU128 a1 v1 a2 v2 (L ∗ R) := by rcases h1 with ⟨RL, rfl⟩; rcases h2 with ⟨RR, rfl⟩; exact ⟨RL ∗ RR, AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)⟩
private def SetUninit16 (a : BitVec 64) (v : BitVec 128) (M M' : SepProp) : Prop := ∃ Rest, M = ptsToUninit a 16 ∗ Rest ∧ M' = AtomSep.ptsToU128 a .full v ∗ Rest
private theorem setUninit16_here (a : BitVec 64) (v : BitVec 128) : SetUninit16 a v (ptsToUninit a 16) (AtomSep.ptsToU128 a .full v) := ⟨AtomSep.emp, (AtomSep.sepConj_emp _).symm, (AtomSep.sepConj_emp _).symm⟩
private theorem setUninit16_left {a : BitVec 64} {v : BitVec 128} {L L' R : SepProp} (h : SetUninit16 a v L L') : SetUninit16 a v (L ∗ R) (L' ∗ R) := by rcases h with ⟨Rest, rfl, rfl⟩; exact ⟨Rest ∗ R, AtomSep.sepConj_assoc _ _ _, AtomSep.sepConj_assoc _ _ _⟩
private theorem setUninit16_right {a : BitVec 64} {v : BitVec 128} {L R R' : SepProp} (h : SetUninit16 a v R R') : SetUninit16 a v (L ∗ R) (L ∗ R') := by rcases h with ⟨Rest, rfl, rfl⟩; exact ⟨L ∗ Rest, (AtomSep.sepConj_left_comm _ _ _).symm, (AtomSep.sepConj_left_comm _ _ _).symm⟩
private def SetTwoUninit16 (a1 : BitVec 64) (v1 : BitVec 128) (a2 : BitVec 64) (v2 : BitVec 128) (M M' : SepProp) : Prop := ∃ Rest, M = ptsToUninit a1 16 ∗ (ptsToUninit a2 16 ∗ Rest) ∧ M' = AtomSep.ptsToU128 a1 .full v1 ∗ (AtomSep.ptsToU128 a2 .full v2 ∗ Rest)
private theorem setTwoUninit16_left {a1 a2 : BitVec 64} {v1 v2 : BitVec 128} {L L' R : SepProp} (h : SetTwoUninit16 a1 v1 a2 v2 L L') : SetTwoUninit16 a1 v1 a2 v2 (L ∗ R) (L' ∗ R) := by rcases h with ⟨Rest, rfl, rfl⟩; exact ⟨Rest ∗ R, by rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc], by rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]⟩
private theorem setTwoUninit16_right {a1 a2 : BitVec 64} {v1 v2 : BitVec 128} {L R R' : SepProp} (h : SetTwoUninit16 a1 v1 a2 v2 R R') : SetTwoUninit16 a1 v1 a2 v2 (L ∗ R) (L ∗ R') := by rcases h with ⟨Rest, rfl, rfl⟩; refine ⟨L ∗ Rest, ?_, ?_⟩ <;> (apply AtomSep.Entails.antisymm <;> sep_perm)
private theorem setTwoUninit16_lr {a1 a2 : BitVec 64} {v1 v2 : BitVec 128} {L L' R R' : SepProp} (h1 : SetUninit16 a1 v1 L L') (h2 : SetUninit16 a2 v2 R R') : SetTwoUninit16 a1 v1 a2 v2 (L ∗ R) (L' ∗ R') := by rcases h1 with ⟨RL, rfl, rfl⟩; rcases h2 with ⟨RR, rfl, rfl⟩; refine ⟨RL ∗ RR, ?_, ?_⟩ <;> (apply AtomSep.Entails.antisymm <;> sep_perm)
private theorem setTwoUninit16_rl {a1 a2 : BitVec 64} {v1 v2 : BitVec 128} {L L' R R' : SepProp} (h1 : SetUninit16 a2 v2 L L') (h2 : SetUninit16 a1 v1 R R') : SetTwoUninit16 a1 v1 a2 v2 (L ∗ R) (L' ∗ R') := by rcases h1 with ⟨RL, rfl, rfl⟩; rcases h2 with ⟨RR, rfl, rfl⟩; refine ⟨RL ∗ RR, ?_, ?_⟩ <;> (apply AtomSep.Entails.antisymm <;> sep_perm)
private def HasU64 (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) (M : SepProp) : Prop := ∃ Rest, M = ptsTo a dq (Arm64.leBytes64 v) ∗ Rest
private theorem hasU64_here (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) : HasU64 a dq v (ptsTo a dq (Arm64.leBytes64 v)) := ⟨AtomSep.emp, (AtomSep.sepConj_emp _).symm⟩
private theorem hasU64_left {a : BitVec 64} {dq : Dfrac} {v : BitVec 64} {L R : SepProp} (h : HasU64 a dq v L) : HasU64 a dq v (L ∗ R) := by rcases h with ⟨Rest, rfl⟩; exact ⟨Rest ∗ R, AtomSep.sepConj_assoc _ _ _⟩
private theorem hasU64_right {a : BitVec 64} {dq : Dfrac} {v : BitVec 64} {L R : SepProp} (h : HasU64 a dq v R) : HasU64 a dq v (L ∗ R) := by rcases h with ⟨Rest, rfl⟩; exact ⟨L ∗ Rest, (AtomSep.sepConj_left_comm _ _ _).symm⟩
private def SetUninit8 (a : BitVec 64) (v : BitVec 64) (M M' : SepProp) : Prop := ∃ Rest, M = ptsToUninit a 8 ∗ Rest ∧ M' = ptsTo a .full (Arm64.leBytes64 v) ∗ Rest
private theorem setUninit8_here (a : BitVec 64) (v : BitVec 64) : SetUninit8 a v (ptsToUninit a 8) (ptsTo a .full (Arm64.leBytes64 v)) := ⟨AtomSep.emp, (AtomSep.sepConj_emp _).symm, (AtomSep.sepConj_emp _).symm⟩
private theorem setUninit8_left {a : BitVec 64} {v : BitVec 64} {L L' R : SepProp} (h : SetUninit8 a v L L') : SetUninit8 a v (L ∗ R) (L' ∗ R) := by rcases h with ⟨Rest, rfl, rfl⟩; exact ⟨Rest ∗ R, AtomSep.sepConj_assoc _ _ _, AtomSep.sepConj_assoc _ _ _⟩
private theorem setUninit8_right {a : BitVec 64} {v : BitVec 64} {L R R' : SepProp} (h : SetUninit8 a v R R') : SetUninit8 a v (L ∗ R) (L ∗ R') := by rcases h with ⟨Rest, rfl, rfl⟩; exact ⟨L ∗ Rest, (AtomSep.sepConj_left_comm _ _ _).symm, (AtomSep.sepConj_left_comm _ _ _).symm⟩
private theorem ptsToUninit16_eq_two8 (sp off0 off8 : BitVec 64) (h8 : off0 + 8#64 = off8) : ptsToUninit (sp + off0) 16 = (ptsToUninit (sp + off0) 8 ∗ ptsToUninit (sp + off8) 8) := by
  rw [show (16 : Nat) = 8 + 8 from rfl, AtomSep.ptsToUninit_add (by decide), BitVec.add_assoc, show BitVec.ofNat 64 8 = 8#64 from rfl, h8]
private theorem ptsToU128_eq_two64 (sp off0 off8 : BitVec 64) (v : BitVec 128) (h8 : off0 + 8#64 = off8) :
    AtomSep.ptsToU128 (sp + off0) .full v = (ptsTo (sp + off0) .full (Arm64.leBytes64 (lane64 v ⟨0, by decide⟩)) ∗ ptsTo (sp + off8) .full (Arm64.leBytes64 (lane64 v ⟨1, by decide⟩))) := by
  unfold AtomSep.ptsToU128; rw [KyberSampleStep0.leBytes128_eq_lanes64, AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes64, AtomSep.length_leBytes64]; decide), AtomSep.length_leBytes64, BitVec.add_assoc, show BitVec.ofNat 64 8 = 8#64 from rfl, h8]

private theorem step_sqz_ldp128_sp {onExit : ProcessOutcome → Prop} {M R : SepProp} {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32} {vt1 vt2 : Arm64.VReg} {sp imm imm16 : BitVec 64} {v1 v2 : BitVec 128} {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = []) (hal_atom : Nat.max atom.align 4 % 4 = 0) (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4) (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.ldpSimd .Q128 vt1 vt2 (.Offset .sp imm))) (hsp_eq : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0) (himm16 : imm + 16#64 = imm16) (hrb' : (rb.writeVReg128 vt1 v1).writeVReg128 vt2 v2 = rb') (hhas : HasTwoU128 (sp + imm) v1 (sp + imm16) v2 M)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4) (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ M ∗ R) post) : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M ∗ R) post := by
  subst hsp_eq; rcases hhas with ⟨Rest, hM⟩
  have hM' : M = ptsTo (rb.sp + imm) .full (Arm64.leBytes128 v1) ∗ (ptsTo (rb.sp + imm16) .full (Arm64.leBytes128 v2) ∗ Rest) := hM
  refine KyberSampleStep0.step_seg_ldp128_sp hlen hnorel hal_atom hoff_al hoff_bnd hoff4 hw hdec hsp16 himm16 hrb' (dq := .full) (RAfter := Rest ∗ R) (by rw [hM', AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]) ?_
  rw [← AtomSep.sepConj_assoc (ptsTo (rb.sp + imm16) _ _) Rest R, ← AtomSep.sepConj_assoc (ptsTo (rb.sp + imm) _ _) _ R, ← hM']; exact hcont
private theorem step_sqz_ldr64_sp {onExit : ProcessOutcome → Prop} {M R : SepProp} {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32} {rt : Arm64.Reg} {sp imm : BitVec 64} {dq : Dfrac} {val : BitVec 64} {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = []) (hal_atom : Nat.max atom.align 4 % 4 = 0) (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4) (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.ldr .W64 .X64 false rt (.Offset .sp imm))) (hsp_eq : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0) (hrb' : rb.writeReg .W64 rt val = rb') (hhas : HasU64 (sp + imm) dq val M)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4) (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ M ∗ R) post) : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M ∗ R) post := by
  subst hsp_eq; rcases hhas with ⟨Rest, hM⟩
  refine KyberSampleStep0.step_seg_ldrx_sp hlen hnorel hal_atom hoff_al hoff_bnd hoff4 hw hdec hsp16 hrb' (dq := dq) (RAfter := Rest ∗ R) (by rw [hM, AtomSep.sepConj_assoc]) ?_
  rw [← AtomSep.sepConj_assoc (ptsTo _ _ _) Rest R, ← hM]; exact hcont
private theorem step_sqz_str64_sp {onExit : ProcessOutcome → Prop} {M M' R : SepProp} {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32} {vt : Arm64.VReg} {sp imm : BitVec 64} {val : BitVec 128} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = []) (hal_atom : Nat.max atom.align 4 % 4 = 0) (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4) (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.strSimd .D64 vt (.Offset .sp imm))) (hsp_eq : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0) (hval : rb.readVReg128 vt = val) (hset : SetUninit8 (sp + imm) (lane64 val ⟨0, by decide⟩) M M')
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M' ∗ R) post) : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M ∗ R) post := by
  subst hsp_eq; rcases hset with ⟨Rest, hM, hM'⟩
  refine KyberSampleStep0.step_seg_strd_uninit8_sp hlen hnorel hal_atom hoff_al hoff_bnd hoff4 hw hdec hsp16 hval (RAfter := Rest ∗ R) (by rw [hM, AtomSep.sepConj_assoc]) ?_
  rw [← AtomSep.sepConj_assoc (ptsTo _ _ _) Rest R, ← hM']; exact hcont
private theorem step_sqz_strx_sp {onExit : ProcessOutcome → Prop} {M M' R : SepProp} {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32} {rt : Arm64.Reg} {sp imm val : BitVec 64} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = []) (hal_atom : Nat.max atom.align 4 % 4 = 0) (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4) (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.str .X64 rt (.Offset .sp imm))) (hsp_eq : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0) (hval : rb.readReg64 rt = val) (hset : SetUninit8 (sp + imm) val M M')
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M' ∗ R) post) : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M ∗ R) post := by
  subst hsp_eq; rcases hset with ⟨Rest, hM, hM'⟩
  refine KyberSampleStep0.step_seg_strx_uninit8_sp hlen hnorel hal_atom hoff_al hoff_bnd hoff4 hw hdec hsp16 hval (RAfter := Rest ∗ R) (by rw [hM, AtomSep.sepConj_assoc]) ?_
  rw [← AtomSep.sepConj_assoc (ptsTo _ _ _) Rest R, ← hM']; exact hcont
private theorem step_sqz_str128_addr {onExit : ProcessOutcome → Prop} {M M' R : SepProp} {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32} {vt : Arm64.VReg} {addr : Arm64.AddrMode} {sp off0 : BitVec 64} {val : BitVec 128} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = []) (hal_atom : Nat.max atom.align 4 % 4 = 0) (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4) (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.strSimd .Q128 vt addr)) (hsp_eq : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0) (hea : AtomSep.evalAddrModePure rb addr = (sp + off0, none)) (hval : rb.readVReg128 vt = val) (hset : SetUninit16 (sp + off0) val M M')
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M' ∗ R) post) : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M ∗ R) post := by
  subst hsp_eq; rcases hset with ⟨Rest, hM, hM'⟩
  refine KyberSampleStep0.step_seg_strq_uninit8_addr hlen hnorel hal_atom hoff_al hoff_bnd hoff4 hw hdec hsp16 hea (off8 := off0 + 8#64) rfl hval (RAfter := Rest ∗ R) (by rw [hM, ptsToUninit16_eq_two8 rb.sp off0 (off0 + 8#64) rfl]; apply AtomSep.Entails.antisymm <;> sep_perm) ?_
  have hEq : (ptsTo (rb.sp + off0) .full (Arm64.leBytes64 (lane64 val ⟨0, by decide⟩)) ∗ ptsTo (rb.sp + (off0 + 8#64)) .full (Arm64.leBytes64 (lane64 val ⟨1, by decide⟩)) ∗ (Rest ∗ R)) = (M' ∗ R) := by rw [hM', ptsToU128_eq_two64 rb.sp off0 (off0 + 8#64) val rfl]; apply AtomSep.Entails.antisymm <;> sep_perm
  rw [hEq]; exact hcont
private theorem step_sqz_stp128_addr {onExit : ProcessOutcome → Prop} {M M' R : SepProp} {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32} {vt1 vt2 : Arm64.VReg} {addr : Arm64.AddrMode} {sp off0 off16 : BitVec 64} {val1 val2 : BitVec 128} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = []) (hal_atom : Nat.max atom.align 4 % 4 = 0) (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4) (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.stpSimd .Q128 vt1 vt2 addr)) (hsp_eq : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0) (hea : AtomSep.evalAddrModePure rb addr = (sp + off0, none)) (hoff16 : off0 + 16#64 = off16) (hv1 : rb.readVReg128 vt1 = val1) (hv2 : rb.readVReg128 vt2 = val2) (hset : SetTwoUninit16 (sp + off0) val1 (sp + off16) val2 M M')
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M' ∗ R) post) : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M ∗ R) post := by
  subst hsp_eq; rcases hset with ⟨Rest, hM, hM'⟩; have h24 : off0 + 24#64 = off16 + 8#64 := by rw [← hoff16, BitVec.add_assoc]; rfl
  refine KyberSampleStep0.step_seg_stpq_uninit8_addr hlen hnorel hal_atom hoff_al hoff_bnd hoff4 hw hdec hsp16 hea (off8 := off0 + 8#64) rfl hoff16 (off24 := off16 + 8#64) h24 hv1 hv2 (RAfter := Rest ∗ R) (by rw [hM, ptsToUninit16_eq_two8 rb.sp off0 (off0 + 8#64) rfl, ptsToUninit16_eq_two8 rb.sp off16 (off16 + 8#64) rfl]; apply AtomSep.Entails.antisymm <;> sep_perm) ?_
  have hEq : (ptsTo (rb.sp + off0) .full (Arm64.leBytes64 (lane64 val1 ⟨0, by decide⟩)) ∗ ptsTo (rb.sp + (off0 + 8#64)) .full (Arm64.leBytes64 (lane64 val1 ⟨1, by decide⟩)) ∗ ptsTo (rb.sp + off16) .full (Arm64.leBytes64 (lane64 val2 ⟨0, by decide⟩)) ∗ ptsTo (rb.sp + (off16 + 8#64)) .full (Arm64.leBytes64 (lane64 val2 ⟨1, by decide⟩)) ∗ (Rest ∗ R)) = (M' ∗ R) := by rw [hM', ptsToU128_eq_two64 rb.sp off0 (off0 + 8#64) val1 rfl, ptsToU128_eq_two64 rb.sp off16 (off16 + 8#64) val2 rfl]; apply AtomSep.Entails.antisymm <;> sep_perm
  rw [hEq]; exact hcont
private theorem step_sqz_pure {onExit : ProcessOutcome → Prop} {M R : SepProp} {atom : CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32} {inst : Arm64.Instr} {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = []) (hal_atom : Nat.max atom.align 4 % 4 = 0) (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4) (hw : Arm64.word32OfBytesLE atom.bytes off = w) (hdec : Arm64.decode w = some inst)
    (hev : AtomSep.evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb'))
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4) (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ M ∗ R) post) : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M ∗ R) post := by
  have hrel_none : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  refine AtomSep.step_atom_pure_noReloc (AtomSep.Entails.refl _) hoff_al (by omega) hrel_none hal_atom (by rw [hw]; exact hdec) hev ?_; rw [AtomSep.atomAddr_add_off_add4, hoff4]; exact hcont
private theorem evalAddr_gpr_spOff {rb : MachineRegs} {rn : BitVec 5} {sp baseOff imm effOff : BitVec 64} (hrn : rb.readReg64 (.gpr rn) = sp + baseOff) (hadd : baseOff + imm = effOff) : AtomSep.evalAddrModePure rb (.Offset (.gpr rn) imm) = (sp + effOff, none) := by dsimp only [AtomSep.evalAddrModePure]; rw [hrn, BitVec.add_assoc, hadd]
private theorem evalAddr_gpr_spOff_unscaled {rb : MachineRegs} {rn : BitVec 5} {sp baseOff imm effOff : BitVec 64} (hrn : rb.readReg64 (.gpr rn) = sp + baseOff) (hadd : baseOff + imm = effOff) : AtomSep.evalAddrModePure rb (.UnscaledOffset (.gpr rn) imm) = (sp + effOff, none) := by dsimp only [AtomSep.evalAddrModePure]; rw [hrn, BitVec.add_assoc, hadd]
private theorem evalAddr_sp_imm {rb : MachineRegs} {sp imm : BitVec 64} (hsp : rb.sp = sp) : AtomSep.evalAddrModePure rb (.Offset .sp imm) = (sp + imm, none) := by subst hsp; rfl
private theorem enter_seg_block_bal {onExit : ProcessOutcome → Prop} {atom sub : CodeAtom} {pl : LinkPlacement} {ctx M R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (startOff : Nat) (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hsub : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded sub (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)))
    (hcont : Reaches onExit ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)).atomAddr sub.id + 0#64) (CodeAtomLoaded sub (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)) ∗ (regsOwn rb ∗ (M ∗ (R ∗ ctx)))) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 startOff) (ctx ∗ (regsOwn rb ∗ (M ∗ R))) post := by refine enter_seg_block startOff hcode hsub ?_; rw [AtomSep.sepConj_assoc M R ctx]; exact hcont
private theorem exit_seg_block_bal {onExit : ProcessOutcome → Prop} {atom sub : CodeAtom} {pl : LinkPlacement} {ctx M R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp} (startOff lenOff : Nat)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (startOff + lenOff)) (ctx ∗ (regsOwn rb ∗ (M ∗ R))) post) :
    Reaches onExit ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)).atomAddr sub.id + BitVec.ofNat 64 lenOff) (CodeAtomLoaded sub (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)) ∗ (regsOwn rb ∗ (M ∗ (R ∗ ctx)))) post := by rw [← AtomSep.sepConj_assoc M R ctx]; exact exit_seg_block startOff lenOff hcont
private theorem with_opaque_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {C R F : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ F0 : SepProp, F0 = F → Reaches onExit pc (C ∗ (R ∗ F0)) post) : Reaches onExit pc (C ∗ (R ∗ F)) post := h F rfl

private def block11Uninit (sp : BitVec 64) (off : Nat) : SepProp :=
  (((ptsToUninit (sp + BitVec.ofNat 64 off) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 16)) 16) ∗
    (ptsToUninit (sp + BitVec.ofNat 64 (off + 32)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 48)) 16)) ∗
   ((ptsToUninit (sp + BitVec.ofNat 64 (off + 64)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 80)) 16) ∗
    (ptsToUninit (sp + BitVec.ofNat 64 (off + 96)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 112)) 16))) ∗
  ((ptsToUninit (sp + BitVec.ofNat 64 (off + 128)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 144)) 16) ∗
   ptsToUninit (sp + BitVec.ofNat 64 (off + 160)) 8)
private theorem ptsToUninit_168_eq_block11Uninit (sp : BitVec 64) (off : Nat) : ptsToUninit (sp + BitVec.ofNat 64 off) 168 = block11Uninit sp off := by
  have h1 : ptsToUninit (sp + BitVec.ofNat 64 off) 168 = (ptsToUninit (sp + BitVec.ofNat 64 off) 160 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 160)) 8) := by
    rw [show (168 : Nat) = 160 + 8 from rfl, AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]
  rw [h1, KyberSampleStep0.ptsToUninit_eq_uninit16Range (sp := sp) off 10 (by decide)]
  dsimp only [KyberSampleStep0.uninit16Range, block11Uninit, Nat.reduceAdd]; simp only [Nat.add_assoc]; apply AtomSep.Entails.antisymm <;> sep_perm
private theorem ptsToUninit_672_eq_4blocks (sp : BitVec 64) (base : Nat) :
    ptsToUninit (sp + BitVec.ofNat 64 base) 672 =
      ((block11Uninit sp base ∗ block11Uninit sp (base + 168)) ∗ (block11Uninit sp (base + 336) ∗ block11Uninit sp (base + 504))) := by
  have hs : ∀ o, ptsToUninit (sp + BitVec.ofNat 64 o) 336 = (ptsToUninit (sp + BitVec.ofNat 64 o) 168 ∗ ptsToUninit (sp + BitVec.ofNat 64 (o + 168)) 168) := fun o => by
    rw [show (336 : Nat) = 168 + 168 from rfl, AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]
  rw [show (672 : Nat) = 336 + 336 from rfl, AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add, hs base, hs (base + 336),
      Nat.add_assoc, ptsToUninit_168_eq_block11Uninit, ptsToUninit_168_eq_block11Uninit, ptsToUninit_168_eq_block11Uninit, ptsToUninit_168_eq_block11Uninit]
private theorem fold_block11_rate21 (sp : BitVec 64) (off : Nat) (s : KeccakState) {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : BitVec 128} {d20 : BitVec 64}
    (h0 : lane64 v0 ⟨0, by decide⟩ = s.getD 0 0#64) (h1 : lane64 v0 ⟨1, by decide⟩ = s.getD 1 0#64) (h2 : lane64 v1 ⟨0, by decide⟩ = s.getD 2 0#64)
    (h3 : lane64 v1 ⟨1, by decide⟩ = s.getD 3 0#64) (h4 : lane64 v2 ⟨0, by decide⟩ = s.getD 4 0#64) (h5 : lane64 v2 ⟨1, by decide⟩ = s.getD 5 0#64)
    (h6 : lane64 v3 ⟨0, by decide⟩ = s.getD 6 0#64) (h7 : lane64 v3 ⟨1, by decide⟩ = s.getD 7 0#64) (h8 : lane64 v4 ⟨0, by decide⟩ = s.getD 8 0#64)
    (h9 : lane64 v4 ⟨1, by decide⟩ = s.getD 9 0#64) (h10 : lane64 v5 ⟨0, by decide⟩ = s.getD 10 0#64) (h11 : lane64 v5 ⟨1, by decide⟩ = s.getD 11 0#64)
    (h12 : lane64 v6 ⟨0, by decide⟩ = s.getD 12 0#64) (h13 : lane64 v6 ⟨1, by decide⟩ = s.getD 13 0#64) (h14 : lane64 v7 ⟨0, by decide⟩ = s.getD 14 0#64)
    (h15 : lane64 v7 ⟨1, by decide⟩ = s.getD 15 0#64) (h16 : lane64 v8 ⟨0, by decide⟩ = s.getD 16 0#64) (h17 : lane64 v8 ⟨1, by decide⟩ = s.getD 17 0#64)
    (h18 : lane64 v9 ⟨0, by decide⟩ = s.getD 18 0#64) (h19 : lane64 v9 ⟨1, by decide⟩ = s.getD 19 0#64) (h20 : d20 = s.getD 20 0#64) :
    ((((AtomSep.ptsToU128 (sp + BitVec.ofNat 64 off) .full v0 ∗ AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 16)) .full v1) ∗
       (AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 32)) .full v2 ∗ AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 48)) .full v3)) ∗
      ((AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 64)) .full v4 ∗ AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 80)) .full v5) ∗
       (AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 96)) .full v6 ∗ AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 112)) .full v7))) ∗
     ((AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 128)) .full v8 ∗ AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 144)) .full v9) ∗
      ptsTo (sp + BitVec.ofNat 64 (off + 160)) .full (Arm64.leBytes64 d20))) =
    ptsTo (sp + BitVec.ofNat 64 off) .full (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.keccakExtractRate 21 s) := by
  have hs : ∀ (k : Nat) (v : BitVec 128), AtomSep.ptsToU128 (sp + BitVec.ofNat 64 k) .full v =
      (ptsTo (sp + BitVec.ofNat 64 k) .full (Arm64.leBytes64 (lane64 v ⟨0, by decide⟩)) ∗ ptsTo (sp + BitVec.ofNat 64 (k + 8)) .full (Arm64.leBytes64 (lane64 v ⟨1, by decide⟩))) := fun k v =>
    ptsToU128_eq_two64 sp (BitVec.ofNat 64 k) (BitVec.ofNat 64 (k + 8)) v (by rw [BitVec.ofNat_add])
  rw [← fold_rate21LanesAt]; dsimp only [rate21LanesAt, KyberSampleStep0.rate21LanesFrom]
  rw [hs off v0, hs (off + 16) v1, hs (off + 32) v2, hs (off + 48) v3, hs (off + 64) v4, hs (off + 80) v5, hs (off + 96) v6, hs (off + 112) v7, hs (off + 128) v8, hs (off + 144) v9,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
  simp only [Nat.add_assoc]; apply AtomSep.Entails.antisymm <;> sep_perm
private def BupdTree (M M' : SepProp) : Prop := M ⊢ |==> M'
private theorem bupdTree_refl (M : SepProp) : BupdTree M M := AtomSep.bupd_intro M
private theorem bupdTree_u128_uninit (a : BitVec 64) (v : BitVec 128) : BupdTree (AtomSep.ptsToU128 a .full v) (ptsToUninit a 16) :=
  AtomSep.spatial_ptsTo_bupd_uninit_0 (AtomSep.Entails.refl _) (AtomSep.length_leBytes128 v) rfl
private theorem bupdTree_sep {L L' R R' : SepProp} (hL : BupdTree L L') (hR : BupdTree R R') : BupdTree (L ∗ R) (L' ∗ R') :=
  AtomSep.Entails.trans (AtomSep.sepConj_mono hL hR) (AtomSep.bupd_sepConj _ _)
private theorem reaches_bupd_mem {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx regsAtom M M' R : SepProp} {post : BitVec 64 → SepProp}
    (hb : BupdTree M M') (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ (M' ∗ R))) post) : Reaches onExit pc (ctx ∗ (regsAtom ∗ (M ∗ R))) post :=
  AtomSep.Reaches.bupd_left (bupdTree_sep (bupdTree_refl ctx) (bupdTree_sep (bupdTree_refl regsAtom) (bupdTree_sep hb (bupdTree_refl R)))) hcont
private theorem reaches_repack_mem {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx regsAtom M1 M2 R : SepProp} {post : BitVec 64 → SepProp}
    (h : M1 ⊢ M2) (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ (M2 ∗ R))) post) : Reaches onExit pc (ctx ∗ (regsAtom ∗ (M1 ∗ R))) post :=
  AtomSep.Reaches.mono_pre (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_left _ h))) hcont
private theorem reaches_split_mem {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx regsAtom M A B R : SepProp} {post : BitVec 64 → SepProp}
    (heq : M = A ∗ B) (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ (A ∗ (B ∗ R)))) post) : Reaches onExit pc (ctx ∗ (regsAtom ∗ (M ∗ R))) post := by
  rw [heq, AtomSep.sepConj_assoc A B R]; exact hcont
private theorem reaches_fold_sqz {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx regsAtom M S1 S2 R : SepProp} {post : BitVec 64 → SepProp}
    (heq : S1 = S2) (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ ((M ∗ S2) ∗ R))) post) : Reaches onExit pc (ctx ∗ (regsAtom ∗ ((M ∗ S1) ∗ R))) post := by rw [heq]; exact hcont

section SqzMeta
open Lean Meta Elab Tactic
private meta def evalNatLit? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if let some n := ec.rawNatLit? then some n else if ec.isAppOfArity ``OfNat.ofNat 3 then (ec.getArg! 1).rawNatLit? else none
private meta def evalBvLit? (e : Expr) : Option (Nat × Nat) :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    match evalNatLit? (ec.getArg! 0), evalNatLit? (ec.getArg! 1) with | some w, some v => some (w, v % (1 <<< w)) | _, _ => none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then
    let ty := (ec.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 then match evalNatLit? (ty.getArg! 0), evalNatLit? (ec.getArg! 1) with | some w, some v => some (w, v % (1 <<< w)) | _, _ => none else none
  else none
private meta def mkRawBv64 (n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit (n % (1 <<< 64)))
private meta def mkRawBv32 (n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 32) (mkRawNatLit (n % (1 <<< 32)))
private meta def extractSpAddOff? (spExpr addr : Expr) : Option Nat :=
  let ac := addr.cleanupAnnotations
  if ac == spExpr then some 0
  else if ac.isAppOfArity ``HAdd.hAdd 6 && ac.getArg! 4 == spExpr then match evalBvLit? (ac.getArg! 5) with | some (64, off) => some off | _ => none else none
private meta partial def buildBalSep (xs : Array Expr) (lo hi : Nat) : Expr :=
  if hi - lo ≤ 1 then xs[lo]! else let mid := (lo + hi) / 2; mkApp2 (mkConst ``AtomSep.sepConj) (buildBalSep xs lo mid) (buildBalSep xs mid hi)
private meta def mkRightSep (xs : Array Expr) : Expr := Id.run do
  let mut acc := xs[xs.size - 1]!
  for i in [1:xs.size] do acc := mkApp2 (mkConst ``AtomSep.sepConj) xs[xs.size - 1 - i]! acc
  return acc
private meta def mkWord32FromTreeProof (atomExpr treeConst treeOkConst : Expr) (nWords off : Nat) (wExpr : Expr) : MetaM Expr := do
  let offE := mkRawNatLit off; let someW := mkApp2 (mkConst ``Option.some [Level.zero]) (mkApp (mkConst ``BitVec) (mkRawNatLit 32)) wExpr
  let hoffAl ← mkExpectedTypeHint (← mkEqRefl (mkRawNatLit 0)) (← mkEq (← mkAppM ``HMod.hMod #[offE, mkRawNatLit 4]) (mkRawNatLit 0))
  let hLookup ← mkExpectedTypeHint (← mkEqRefl someW) (← mkEq (mkApp2 (mkConst ``AtomSep.ObjLink.CodeWordTree.lookupRaw) treeConst (← mkAppM ``HDiv.hDiv #[offE, mkRawNatLit 4])) someW)
  pure <| mkAppN (mkConst ``AtomSep.ObjLink.CodeWordTree.word32OfBytesLE_of_lookupRaw) #[atomExpr, treeConst, mkRawNatLit nWords, offE, wExpr, treeOkConst, hoffAl, hLookup]
private meta def mkFastDecodeProof (wU32 : UInt32) (wLit instExpr : Expr) : MetaM Expr := do
  let someInst := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr
  let tryMask (lemNm : Name) (mask val : UInt32) : MetaM (Option Expr) := do
    if (wU32 &&& mask) == val then
      let hu ← mkExpectedTypeHint (← mkEqRefl (mkRawBv32 val.toNat)) (← mkEq (← mkAppM ``HAnd.hAnd #[wLit, mkRawBv32 mask.toNat]) (mkRawBv32 val.toNat))
      let prf ← mkAppOptM lemNm #[some wLit, some instExpr, some hu]
      return some (mkApp prf (← mkExpectedTypeHint (← mkEqRefl someInst) (← inferType prf).bindingDomain!))
    return none
  if let some p ← tryMask ``Ntt1024InvV0.decode_simdLdstUnsigned_eq 0x3f000000 0x3d000000 then return p
  if let some p ← tryMask ``decode_simdPermute_eq 0xbf208c00 0x0e000800 then return p
  if let some p ← tryMask ``Ntt1024InvV0.decode_simdThreeSame_eq 0x9f200400 0x0e200400 then return p
  mkExpectedTypeHint (← mkEqRefl someInst) (← mkEq (mkApp (mkConst ``Arm64.decode) wLit) someInst)
private meta partial def findHasU128Clean? (spExpr targetAddr : Expr) (immNat : Nat) (M : Expr) : Option (Expr × Expr) := do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.ptsToU128 3 then
    if extractSpAddOff? spExpr (mC.getArg! 0) == some immNat && (mC.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full then
      return (mC.getArg! 2, mkApp2 (mkConst ``Ntt1024InvV0.hasU128_here) targetAddr (mC.getArg! 2))
    failure
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0; let r := mC.getArg! 1
    if let some (val, hL) := findHasU128Clean? spExpr targetAddr immNat l then return (val, mkApp5 (mkConst ``Ntt1024InvV0.hasU128_left) targetAddr val l r hL)
    if let some (val, hR) := findHasU128Clean? spExpr targetAddr immNat r then return (val, mkApp5 (mkConst ``Ntt1024InvV0.hasU128_right) targetAddr val l r hR)
  failure
private meta partial def findHasTwoU128? (spExpr a1 a2 : Expr) (o1 o2 : Nat) (M : Expr) : Option (Expr × Expr × Expr) := do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0; let r := mC.getArg! 1
    if let some (v1, v2, hL) := findHasTwoU128? spExpr a1 a2 o1 o2 l then return (v1, v2, mkAppN (mkConst ``hasTwoU128_left) #[a1, a2, v1, v2, l, r, hL])
    if let some (v1, v2, hR) := findHasTwoU128? spExpr a1 a2 o1 o2 r then return (v1, v2, mkAppN (mkConst ``hasTwoU128_right) #[a1, a2, v1, v2, l, r, hR])
    if let some (v1, h1) := findHasU128Clean? spExpr a1 o1 l then
      if let some (v2, h2) := findHasU128Clean? spExpr a2 o2 r then return (v1, v2, mkAppN (mkConst ``hasTwoU128_lr) #[a1, a2, v1, v2, l, r, h1, h2])
    if let some (v2, h1) := findHasU128Clean? spExpr a2 o2 l then
      if let some (v1, h2) := findHasU128Clean? spExpr a1 o1 r then return (v1, v2, mkAppN (mkConst ``hasTwoU128_rl) #[a1, a2, v1, v2, l, r, h1, h2])
  failure
private meta partial def findSetU128? (spExpr targetAddr newVal : Expr) (immNat : Nat) (M : Expr) : Option (Expr × Expr) := do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.ptsToU128 3 then
    if extractSpAddOff? spExpr (mC.getArg! 0) == some immNat && (mC.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full then
      return (mkApp3 (mkConst ``AtomSep.ptsToU128) targetAddr (mkConst ``AtomSep.Dfrac.full) newVal, mkApp3 (mkConst ``Ntt1024InvV0.setU128_here) targetAddr (mC.getArg! 2) newVal)
    failure
  if mC.isAppOfArity ``AtomSep.ptsToUninit 2 then
    if extractSpAddOff? spExpr (mC.getArg! 0) == some immNat && evalNatLit? (mC.getArg! 1) == some 16 then
      return (mkApp3 (mkConst ``AtomSep.ptsToU128) targetAddr (mkConst ``AtomSep.Dfrac.full) newVal, mkApp2 (mkConst ``Ntt1024InvV0.setU128_uninit) targetAddr newVal)
    failure
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0; let r := mC.getArg! 1
    if let some (l', hL) := findSetU128? spExpr targetAddr newVal immNat l then return (mkApp2 (mkConst ``AtomSep.sepConj) l' r, mkApp6 (mkConst ``Ntt1024InvV0.setU128_left) targetAddr newVal l l' r hL)
    if let some (r', hR) := findSetU128? spExpr targetAddr newVal immNat r then return (mkApp2 (mkConst ``AtomSep.sepConj) l r', mkApp6 (mkConst ``Ntt1024InvV0.setU128_right) targetAddr newVal l r r' hR)
  failure
private meta partial def findSetUninit16? (spExpr targetAddr newVal : Expr) (immNat : Nat) (M : Expr) : Option (Expr × Expr) := do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.ptsToUninit 2 then
    if extractSpAddOff? spExpr (mC.getArg! 0) == some immNat && evalNatLit? (mC.getArg! 1) == some 16 then
      return (mkApp3 (mkConst ``AtomSep.ptsToU128) targetAddr (mkConst ``AtomSep.Dfrac.full) newVal, mkApp2 (mkConst ``setUninit16_here) targetAddr newVal)
    failure
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0; let r := mC.getArg! 1
    if let some (l', hL) := findSetUninit16? spExpr targetAddr newVal immNat l then return (mkApp2 (mkConst ``AtomSep.sepConj) l' r, mkApp6 (mkConst ``setUninit16_left) targetAddr newVal l l' r hL)
    if let some (r', hR) := findSetUninit16? spExpr targetAddr newVal immNat r then return (mkApp2 (mkConst ``AtomSep.sepConj) l r', mkApp6 (mkConst ``setUninit16_right) targetAddr newVal l r r' hR)
  failure
private meta partial def findSetTwoUninit16? (spExpr a1 v1 a2 v2 : Expr) (o1 o2 : Nat) (M : Expr) : Option (Expr × Expr) := do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0; let r := mC.getArg! 1
    if let some (l', hL) := findSetTwoUninit16? spExpr a1 v1 a2 v2 o1 o2 l then return (mkApp2 (mkConst ``AtomSep.sepConj) l' r, mkAppN (mkConst ``setTwoUninit16_left) #[a1, a2, v1, v2, l, l', r, hL])
    if let some (r', hR) := findSetTwoUninit16? spExpr a1 v1 a2 v2 o1 o2 r then return (mkApp2 (mkConst ``AtomSep.sepConj) l r', mkAppN (mkConst ``setTwoUninit16_right) #[a1, a2, v1, v2, l, r, r', hR])
    if let some (l', h1) := findSetUninit16? spExpr a1 v1 o1 l then
      if let some (r', h2) := findSetUninit16? spExpr a2 v2 o2 r then return (mkApp2 (mkConst ``AtomSep.sepConj) l' r', mkAppN (mkConst ``setTwoUninit16_lr) #[a1, a2, v1, v2, l, l', r, r', h1, h2])
    if let some (l', h1) := findSetUninit16? spExpr a2 v2 o2 l then
      if let some (r', h2) := findSetUninit16? spExpr a1 v1 o1 r then return (mkApp2 (mkConst ``AtomSep.sepConj) l' r', mkAppN (mkConst ``setTwoUninit16_rl) #[a1, a2, v1, v2, l, l', r, r', h1, h2])
  failure
private meta partial def findHasU64? (spExpr targetAddr : Expr) (immNat : Nat) (M : Expr) : Option (Expr × Expr × Expr) := do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.ptsTo 3 then
    if extractSpAddOff? spExpr (mC.getArg! 0) == some immNat then
      let bsC := (mC.getArg! 2).cleanupAnnotations
      if bsC.isAppOfArity ``Arm64.leBytes64 1 then return (mC.getArg! 1, bsC.getArg! 0, mkApp3 (mkConst ``hasU64_here) targetAddr (mC.getArg! 1) (bsC.getArg! 0))
    failure
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0; let r := mC.getArg! 1
    if let some (dq, val, hL) := findHasU64? spExpr targetAddr immNat l then return (dq, val, mkApp6 (mkConst ``hasU64_left) targetAddr dq val l r hL)
    if let some (dq, val, hR) := findHasU64? spExpr targetAddr immNat r then return (dq, val, mkApp6 (mkConst ``hasU64_right) targetAddr dq val l r hR)
  failure
private meta partial def findSetUninit8? (spExpr targetAddr newVal : Expr) (immNat : Nat) (M : Expr) : Option (Expr × Expr) := do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.ptsToUninit 2 then
    if extractSpAddOff? spExpr (mC.getArg! 0) == some immNat && evalNatLit? (mC.getArg! 1) == some 8 then
      return (mkApp3 (mkConst ``AtomSep.ptsTo) targetAddr (mkConst ``AtomSep.Dfrac.full) (mkApp (mkConst ``Arm64.leBytes64) newVal), mkApp2 (mkConst ``setUninit8_here) targetAddr newVal)
    failure
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0; let r := mC.getArg! 1
    if let some (l', hL) := findSetUninit8? spExpr targetAddr newVal immNat l then return (mkApp2 (mkConst ``AtomSep.sepConj) l' r, mkApp6 (mkConst ``setUninit8_left) targetAddr newVal l l' r hL)
    if let some (r', hR) := findSetUninit8? spExpr targetAddr newVal immNat r then return (mkApp2 (mkConst ``AtomSep.sepConj) l r', mkApp6 (mkConst ``setUninit8_right) targetAddr newVal l r r' hR)
  failure
private meta def mkGprRegExpr (idx : Nat) : Expr := mkApp (mkConst ``Arm64.Reg.gpr) (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 5) (mkRawNatLit idx))
private meta def mkVRegExpr (idx : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 5) (mkRawNatLit idx)
private meta def mkRegsWithGpr (f34 sv32 : Array Expr) (rd : Nat) (val : Expr) : Array Expr × Expr :=
  let f34' := if rd < 31 then f34.set! rd val else f34
  (f34', mkAppN (mkConst ``AtomSep.MachineRegs.mk) (f34'.push (mkAppN (mkConst ``AtomSep.SimdRegs.mk) sv32)))
private meta def mkRegsWithVReg (f34 sv32 : Array Expr) (rd : Nat) (val : Expr) : Array Expr × Expr :=
  let sv32' := sv32.set! rd val
  (sv32', mkAppN (mkConst ``AtomSep.MachineRegs.mk) (f34.push (mkAppN (mkConst ``AtomSep.SimdRegs.mk) sv32')))
private meta def mkRegExpr : Arm64.Reg → Expr | .sp => mkConst ``Arm64.Reg.sp | .xzr => mkConst ``Arm64.Reg.xzr | .gpr r => mkGprRegExpr r.toNat
private meta def mkAddrOffsetExpr (base : Arm64.Reg) (imm : BitVec 64) : Expr := mkApp2 (mkConst ``Arm64.AddrMode.Offset) (mkRegExpr base) (mkRawBv64 imm.toNat)
private meta def mkAddrUnscaledExpr (base : Arm64.Reg) (imm : BitVec 64) : Expr := mkApp2 (mkConst ``Arm64.AddrMode.UnscaledOffset) (mkRegExpr base) (mkRawBv64 imm.toNat)
private meta def mkBvExpr (w v : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit (v % (1 <<< w)))
private meta def mkInstrExpr? : Arm64.Instr → Option Expr
  | .ldrSimd .Q128 vt (.Offset rn imm) => some <| mkApp3 (mkConst ``Arm64.Instr.ldrSimd) (mkConst ``Arm64.SimdMemSize.Q128) (mkVRegExpr vt.toNat) (mkAddrOffsetExpr rn imm)
  | .strSimd .Q128 vt (.Offset rn imm) => some <| mkApp3 (mkConst ``Arm64.Instr.strSimd) (mkConst ``Arm64.SimdMemSize.Q128) (mkVRegExpr vt.toNat) (mkAddrOffsetExpr rn imm)
  | .strSimd .Q128 vt (.UnscaledOffset rn imm) => some <| mkApp3 (mkConst ``Arm64.Instr.strSimd) (mkConst ``Arm64.SimdMemSize.Q128) (mkVRegExpr vt.toNat) (mkAddrUnscaledExpr rn imm)
  | .strSimd .D64 vt (.Offset rn imm) => some <| mkApp3 (mkConst ``Arm64.Instr.strSimd) (mkConst ``Arm64.SimdMemSize.D64) (mkVRegExpr vt.toNat) (mkAddrOffsetExpr rn imm)
  | .ldpSimd .Q128 vt1 vt2 (.Offset rn imm) => some <| mkApp4 (mkConst ``Arm64.Instr.ldpSimd) (mkConst ``Arm64.SimdMemSize.Q128) (mkVRegExpr vt1.toNat) (mkVRegExpr vt2.toNat) (mkAddrOffsetExpr rn imm)
  | .stpSimd .Q128 vt1 vt2 (.Offset rn imm) => some <| mkApp4 (mkConst ``Arm64.Instr.stpSimd) (mkConst ``Arm64.SimdMemSize.Q128) (mkVRegExpr vt1.toNat) (mkVRegExpr vt2.toNat) (mkAddrOffsetExpr rn imm)
  | .ldr .W64 .X64 false rt (.Offset rn imm) => some <| mkApp5 (mkConst ``Arm64.Instr.ldr) (mkConst ``AsmCore.RegWidth.W64) (mkConst ``AsmCore.MemWidth.X64) (mkConst ``Bool.false) (mkRegExpr rt) (mkAddrOffsetExpr rn imm)
  | .str .X64 rt (.Offset rn imm) => some <| mkApp3 (mkConst ``Arm64.Instr.str) (mkConst ``AsmCore.MemWidth.X64) (mkRegExpr rt) (mkAddrOffsetExpr rn imm)
  | .simdPermute q sz rm op rn rd => some <| mkApp6 (mkConst ``Arm64.Instr.simdPermute) (mkConst (if q then ``Bool.true else ``Bool.false)) (mkBvExpr 2 sz.toNat) (mkVRegExpr rm.toNat) (mkBvExpr 3 op.toNat) (mkVRegExpr rn.toNat) (mkVRegExpr rd.toNat)
  | .simdThreeSame q u sz rm op rn rd => some <| mkAppN (mkConst ``Arm64.Instr.simdThreeSame) #[mkConst (if q then ``Bool.true else ``Bool.false), mkConst (if u then ``Bool.true else ``Bool.false), mkBvExpr 2 sz.toNat, mkVRegExpr rm.toNat, mkBvExpr 5 op.toNat, mkVRegExpr rn.toNat, mkVRegExpr rd.toNat]
  | .simdDupScalar imm5 rn rd => some <| mkApp3 (mkConst ``Arm64.Instr.simdDupScalar) (mkBvExpr 5 imm5.toNat) (mkVRegExpr rn.toNat) (mkVRegExpr rd.toNat)
  | .simdInsDup q op imm5 imm4 rn rd => some <| mkApp6 (mkConst ``Arm64.Instr.simdInsDup) (mkConst (if q then ``Bool.true else ``Bool.false)) (mkConst (if op then ``Bool.true else ``Bool.false)) (mkBvExpr 5 imm5.toNat) (mkBvExpr 4 imm4.toNat) (mkVRegExpr rn.toNat) (mkVRegExpr rd.toNat)
  | .fmovGprVec sf ft rm op rn rd => some <| mkApp6 (mkConst ``Arm64.Instr.fmovGprVec) (mkConst (if sf then ``Bool.true else ``Bool.false)) (mkBvExpr 2 ft.toNat) (mkBvExpr 2 rm.toNat) (mkBvExpr 3 op.toNat) (mkVRegExpr rn.toNat) (mkVRegExpr rd.toNat)
  | .logicalShift .W64 .ORR rd rn rm .LSL 0 => some <| mkAppN (mkConst ``Arm64.Instr.logicalShift) #[mkConst ``AsmCore.RegWidth.W64, mkConst ``Arm64.LogicalOp.ORR, mkRegExpr rd, mkRegExpr rn, mkRegExpr rm, mkConst ``Arm64.ShiftType.LSL, mkRawNatLit 0]
  | .addSubImm .W64 .ADD rd rn imm12 sh => some <| mkApp (mkApp5 (mkConst ``Arm64.Instr.addSubImm) (mkConst ``AsmCore.RegWidth.W64) (mkConst ``Arm64.AddSubOp.ADD) (mkRegExpr rd) (mkRegExpr rn) (mkBvExpr 12 imm12.toNat)) (mkConst (if sh then ``Bool.true else ``Bool.false))
  | _ => none
private meta partial def buildBupdForget (spExpr : Expr) (offs : Std.HashSet Nat) (nat16 : Expr) (M : Expr) : Expr × Expr := Id.run do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.ptsToU128 3 then
    if (mC.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full then
      if let some off := extractSpAddOff? spExpr (mC.getArg! 0) then
        if offs.contains off then return (mkApp2 (mkConst ``AtomSep.ptsToUninit) (mC.getArg! 0) nat16, mkApp2 (mkConst ``bupdTree_u128_uninit) (mC.getArg! 0) (mC.getArg! 2))
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0; let r := mC.getArg! 1; let (l', hL) := buildBupdForget spExpr offs nat16 l; let (r', hR) := buildBupdForget spExpr offs nat16 r
    return (mkApp2 (mkConst ``AtomSep.sepConj) l' r', mkApp6 (mkConst ``bupdTree_sep) l l' r r' hL hR)
  return (M, mkApp (mkConst ``bupdTree_refl) M)
private meta def balMemRun (g0 : MVarId) (spExpr : Expr) (pullSqz : Bool) : MetaM MVarId := g0.withContext do
  let goalTy := (← instantiateMVars (← g0.getType)).cleanupAnnotations
  let onExit := goalTy.getArg! 0; let pc := goalTy.getArg! 1; let P := goalTy.getArg! 2; let post := goalTy.getArg! 3
  let cExpr := P.getArg! 0; let bExpr := P.getArg! 1; let regsAtom := bExpr.getArg! 0; let restExpr := bExpr.getArg! 1
  let bv64Ty := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
  let addInst ← synthInstance (mkApp3 (mkConst ``HAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty)
  let nat16 := mkNatLit 16; let flat ← AtomSep.flattenSepConj restExpr
  let mut origSpill : Array Expr := #[]; let mut canonSpill : Array Expr := #[]; let mut sqzAtom? : Option Expr := none; let mut frameAtoms : Array Expr := #[]
  for a in flat.atoms do
    let ac := a.cleanupAnnotations
    if ac.isAppOfArity ``AtomSep.ptsToU128 3 && (ac.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full then
      if let some off := extractSpAddOff? spExpr (ac.getArg! 0) then
        origSpill := origSpill.push a
        let addrC := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst spExpr (mkRawBv64 off)
        canonSpill := canonSpill.push (mkApp3 (mkConst ``AtomSep.ptsToU128) addrC (mkConst ``AtomSep.Dfrac.full) (ac.getArg! 2)); continue
    if ac.isAppOfArity ``AtomSep.ptsTo 3 && (ac.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full && (ac.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.leBytes128 1 then
      if let some off := extractSpAddOff? spExpr (ac.getArg! 0) then
        origSpill := origSpill.push a
        let addrC := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst spExpr (mkRawBv64 off)
        canonSpill := canonSpill.push (mkApp3 (mkConst ``AtomSep.ptsToU128) addrC (mkConst ``AtomSep.Dfrac.full) ((ac.getArg! 2).cleanupAnnotations.getArg! 0)); continue
    if ac.isAppOfArity ``AtomSep.ptsToUninit 2 && evalNatLit? (ac.getArg! 1) == some 16 then
      if let some off := extractSpAddOff? spExpr (ac.getArg! 0) then
        origSpill := origSpill.push a
        let addrC := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst spExpr (mkRawBv64 off)
        canonSpill := canonSpill.push (mkApp2 (mkConst ``AtomSep.ptsToUninit) addrC nat16); continue
    if pullSqz && ac.isAppOfArity ``AtomSep.ptsToUninit 2 && (evalNatLit? (ac.getArg! 1) == some 2016 || evalNatLit? (ac.getArg! 1) == some 672) then
      sqzAtom? := some a; continue
    if ac.isAppOfArity ``AtomSep.ptsTo 3 && (ac.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.leBytes64 1 then
      if let some off := extractSpAddOff? spExpr (ac.getArg! 0) then
        origSpill := origSpill.push a
        let addrC := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst spExpr (mkRawBv64 off)
        canonSpill := canonSpill.push (mkApp3 (mkConst ``AtomSep.ptsTo) addrC (ac.getArg! 1) (ac.getArg! 2)); continue
    frameAtoms := frameAtoms.push a
  let p (a b : Expr) := mkApp2 (mkConst ``AtomSep.sepConj) a b
  let rFrame := mkRightSep frameAtoms
  let (bOrig, bCanon) ← if pullSqz then
      let some sqzAtom := sqzAtom? | throwError "sqz_bal_mem: ptsToUninit 2016/672 not found"
      pure (p regsAtom (p (p (buildBalSep origSpill 0 origSpill.size) sqzAtom) rFrame), p regsAtom (p (p (buildBalSep canonSpill 0 canonSpill.size) sqzAtom) rFrame))
    else pure (p regsAtom (p (buildBalSep origSpill 0 origSpill.size) rFrame), p regsAtom (p (buildBalSep canonSpill 0 canonSpill.size) rFrame))
  let some hPerm ← AtomSep.SepTacImpl.proveSepPermEq bExpr bOrig | throwError "balMemRun: entry perm failed"
  let hEq ← mkEqTrans hPerm (← mkExpectedTypeHint (← mkEqRefl bCanon) (← mkEq bOrig bCanon))
  let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit pc (p cExpr bCanon) post) (← g0.getTag)
  g0.assign (mkAppN (mkConst ``Ntt1024InvV0.reaches_eq_body_after_code) #[onExit, pc, cExpr, bExpr, bCanon, post, hEq, nextMVar])
  return nextMVar.mvarId!
end SqzMeta

open Lean Meta Elab Tactic in
local elab "bal_spills_only " spStx:term:max : tactic => do
  let g0 ← getMainGoal; let spExpr ← g0.withContext do Lean.Elab.Term.elabTerm spStx none
  replaceMainGoal [← balMemRun g0 spExpr false]
open Lean Meta Elab Tactic in
local elab "sqz_bal_mem " spStx:term:max : tactic => do
  let g0 ← getMainGoal; let spExpr ← g0.withContext do Lean.Elab.Term.elabTerm spStx none
  replaceMainGoal [← balMemRun g0 spExpr true]
open Lean Meta Elab Tactic in
local elab "bal_split_offs " spStx:term:max ppSpace "[" offsStx:num,* "]" : tactic => do
  let g0 ← getMainGoal
  let gNext ← g0.withContext do
    let spExpr ← Lean.Elab.Term.elabTerm spStx none
    let wantArr : Array Nat := offsStx.getElems.map (·.getNat)
    let mut wantSet : Std.HashSet Nat := {}
    for o in wantArr do wantSet := wantSet.insert o
    let goalTy := (← instantiateMVars (← g0.getType)).cleanupAnnotations
    let onExit := goalTy.getArg! 0; let pc := goalTy.getArg! 1; let P := goalTy.getArg! 2; let post := goalTy.getArg! 3
    let cExpr := P.getArg! 0; let regsAtom := (P.getArg! 1).getArg! 0; let body := (P.getArg! 1).getArg! 1
    let mExpr := body.getArg! 0; let rExpr := body.getArg! 1
    let flat ← AtomSep.flattenSepConj mExpr
    let mut byOff : Std.HashMap Nat Expr := {}; let mut rest : Array Expr := #[]
    for a in flat.atoms do
      let ac := a.cleanupAnnotations
      let off? := if ac.isAppOfArity ``AtomSep.ptsToU128 3 || ac.isAppOfArity ``AtomSep.ptsToUninit 2 || ac.isAppOfArity ``AtomSep.ptsTo 3 then extractSpAddOff? spExpr (ac.getArg! 0) else none
      match off? with | some o => if wantSet.contains o then byOff := byOff.insert o a else rest := rest.push a | none => rest := rest.push a
    let mut picked : Array Expr := #[]
    for o in wantArr do
      let some a := byOff.get? o | throwError "bal_split_offs: missing sp+{o}"
      picked := picked.push a
    let pickedSep := mkRightSep picked; let restTree := buildBalSep rest 0 rest.size
    let p (a b : Expr) := mkApp2 (mkConst ``AtomSep.sepConj) a b
    let some hEq ← AtomSep.SepTacImpl.proveSepPermEq mExpr (p pickedSep restTree) | throwError "bal_split_offs: perm failed"
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit pc (p cExpr (p regsAtom (p pickedSep (p restTree rExpr)))) post) (← g0.getTag)
    g0.assign (mkAppN (mkConst ``reaches_split_mem) #[onExit, pc, cExpr, regsAtom, mExpr, pickedSep, restTree, rExpr, post, hEq, nextMVar])
    return nextMVar.mvarId!
  replaceMainGoal [gNext]

open Lean Meta Elab Tactic in
local elab "sym_sqz_fast" ppSpace atomId:ident ppSpace hlenId:ident ppSpace hnorelId:ident
    ppSpace halId:ident ppSpace hsp16Id:ident ppSpace "to" ppSpace stopStx:num : tactic => do
  let g0 ← getMainGoal
  let gFin ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
    let atomNm ← resolveGlobalConstNoOverload atomId; let atomConst := mkConst atomNm
    let hlenPrf := mkConst (← resolveGlobalConstNoOverload hlenId); let hnorelPrf := mkConst (← resolveGlobalConstNoOverload hnorelId)
    let halPrf := mkConst (← resolveGlobalConstNoOverload halId); let stopOff := stopStx.getNat
    let some segLen := evalNatLit? ((← inferType hlenPrf).cleanupAnnotations.getArg! 2) | throwError "sym_sqz_fast: len"
    let rawBytes ← AtomSep.ObjLink.SliceAtomBytesImpl.extractByteSlice (← AtomSep.ObjLink.SliceAtomBytesImpl.resolveSliceSourceBytes atomConst) 0 segLen
    let segLenExpr := mkRawNatLit segLen
    let (treeConst, treeOkConst, nWords) ← Lean.withExporting (isExporting := false) do
      let some (wtAtomNm, _, tExpr, nWords) ← AtomSep.SymExecImpl.getAtomWordTreeData? atomConst | throwError "sym_sqz_fast: tree"
      let (defNm, okNm) ← AtomSep.SymExecImpl.ensureAtomWordTreeDecl wtAtomNm atomConst tExpr nWords; pure (mkConst defNm, mkConst okNm, nWords)
    let decCacheRef ← IO.mkRef ({} : Std.HashMap UInt32 (Option (Expr × Expr)))
    let bv64Ty := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
    let addInst ← g0.withContext do synthInstance (mkApp3 (mkConst ``HAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty)
    let mut curGoal := g0
    while true do
      let (done, nextGoal) ← curGoal.withContext do
        let some hsp16Decl := (← getLCtx).findFromUserName? hsp16Id.getId | throwError "sym_sqz_fast: hsp16"
        let hsp16Prf := hsp16Decl.toExpr; let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let onExit := goalTy.getArg! 0; let pc := goalTy.getArg! 1; let P := goalTy.getArg! 2; let post := goalTy.getArg! 3; let pcC := pc.cleanupAnnotations
        let some (64, curOff) := evalBvLit? (pcC.getArg! 5) | throwError "sym_sqz_fast: PC"
        if curOff == stopOff then return (true, curGoal)
        if curOff > stopOff || curOff + 4 > segLen then throwError "sym_sqz_fast: +{curOff} past +{stopOff}"
        let baseExpr := pcC.getArg! 4; let cExpr := P.getArg! 0; let plExpr := cExpr.cleanupAnnotations.getArg! 1
        let regsAtom := (P.getArg! 1).getArg! 0; let body := (P.getArg! 1).getArg! 1; let mExpr := body.getArg! 0; let rExpr := body.getArg! 1
        let rbC := (regsAtom.getArg! 0).cleanupAnnotations; let f34 := rbC.getAppArgs.extract 0 34; let sv32 := (rbC.getArg! 34).cleanupAnnotations.getAppArgs; let spExpr := f34[31]!
        let wU32 : UInt32 := (rawBytes.get! curOff).toUInt32 ||| ((rawBytes.get! (curOff + 1)).toUInt32 <<< 8) ||| ((rawBytes.get! (curOff + 2)).toUInt32 <<< 16) ||| ((rawBytes.get! (curOff + 3)).toUInt32 <<< 24)
        let wLit := mkRawBv32 wU32.toNat
        let some inst := Arm64.decode (BitVec.ofNat 32 wU32.toNat) | throwError "sym_sqz_fast: decode +{curOff}"
        let (instExpr, hdec) ← do
          match (← decCacheRef.get).get? wU32 with
          | some (some pair) => pure pair
          | _ =>
            let some iE := mkInstrExpr? inst | throwError "sym_sqz_fast: unsupported `{repr inst}` at +{curOff}"
            let dP ← mkFastDecodeProof wU32 wLit iE; decCacheRef.modify fun m => m.insert wU32 (some (iE, dP)); pure (iE, dP)
        let offE := mkRawNatLit curOff; let off4 := curOff + 4; let off4E := mkRawNatLit off4
        let pcNext := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst baseExpr (mkRawBv64 off4)
        let hw ← mkWord32FromTreeProof atomConst treeConst treeOkConst nWords curOff wLit
        let hoffAl ← mkExpectedTypeHint (← mkEqRefl (mkRawNatLit 0)) (← mkEq (← mkAppM ``HMod.hMod #[offE, mkRawNatLit 4]) (mkRawNatLit 0))
        let hoffBnd ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offE, mkRawNatLit 4], segLenExpr])
        let hoff4 ← mkExpectedTypeHint (← mkEqRefl off4E) (← mkEq (← mkAppM ``HAdd.hAdd #[offE, mkRawNatLit 4]) off4E)
        let hspEq ← mkEqRefl spExpr; let mkSpAddr (off : Nat) : Expr := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst spExpr (mkRawBv64 off)
        let mkNext (rbNew mNew : Expr) : MetaM Expr := do
          mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit pcNext
            (mkApp2 (mkConst ``AtomSep.sepConj) cExpr (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``AtomSep.regsOwn) rbNew) (mkApp2 (mkConst ``AtomSep.sepConj) mNew rExpr))) post) (← curGoal.getTag)
        let emitPure (rbNew hev : Expr) : MetaM (Bool × MVarId) := do
          let nextMVar ← mkNext rbNew mExpr
          curGoal.assign (mkAppN (mkConst ``step_sqz_pure) #[onExit, mExpr, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, instExpr, rbC, rbNew, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hev, nextMVar])
          return (false, nextMVar.mvarId!)
        match inst with
        | .ldrSimd .Q128 vt (.Offset .sp imm) =>
          let o := imm.toNat
          let some (valE, hHas) := findHasU128Clean? spExpr (mkSpAddr o) o mExpr | throwError "HasU128 sp+{o}"
          let (_, rbNew) := mkRegsWithVReg f34 sv32 vt.toNat valE; let nextMVar ← mkNext rbNew mExpr
          let hrb' ← mkExpectedTypeHint (← mkEqRefl rbNew) (← mkEq (mkApp3 (mkConst ``AtomSep.MachineRegs.writeVReg128) rbC (mkVRegExpr vt.toNat) valE) rbNew)
          curGoal.assign (mkAppN (mkConst ``Ntt1024InvV0.step_inv_ldr128_sp) #[onExit, mExpr, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkVRegExpr vt.toNat, spExpr, mkRawBv64 o, valE, rbC, rbNew, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, hrb', hHas, nextMVar])
          return (false, nextMVar.mvarId!)
        | .strSimd .Q128 vt (.Offset .sp imm) =>
          let o := imm.toNat; let aE := mkSpAddr o; let v := sv32[vt.toNat]!
          let hval ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbC (mkVRegExpr vt.toNat)) v)
          if let some (mNew, hSet) := findSetU128? spExpr aE v o mExpr then
            let nextMVar ← mkNext rbC mNew
            curGoal.assign (mkAppN (mkConst ``Ntt1024InvV0.step_inv_str128_sp) #[onExit, mExpr, mNew, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkVRegExpr vt.toNat, spExpr, mkRawBv64 o, v, rbC, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, hval, hSet, nextMVar])
            return (false, nextMVar.mvarId!)
          else if let some (mNew, hSet) := findSetUninit16? spExpr aE v o mExpr then
            let nextMVar ← mkNext rbC mNew; let hea := mkAppN (mkConst ``evalAddr_sp_imm) #[rbC, spExpr, mkRawBv64 o, hspEq]
            curGoal.assign (mkAppN (mkConst ``step_sqz_str128_addr) #[onExit, mExpr, mNew, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkVRegExpr vt.toNat, mkAddrOffsetExpr .sp imm, spExpr, mkRawBv64 o, v, rbC, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, hea, hval, hSet, nextMVar])
            return (false, nextMVar.mvarId!)
          else throwError "SetU128/Uninit16 sp+{o}"
        | .strSimd .Q128 vt (.Offset (.gpr rn) imm) | .strSimd .Q128 vt (.UnscaledOffset (.gpr rn) imm) =>
          let isU := match inst with | .strSimd _ _ (.UnscaledOffset _ _) => true | _ => false
          let rnVal := f34[rn.toNat]!
          let some baseOff := extractSpAddOff? spExpr rnVal | throwError "base x{rn.toNat}"
          let effOff := (baseOff + imm.toNat) % (1 <<< 64); let v := sv32[vt.toNat]!
          let some (mNew, hSet) := findSetUninit16? spExpr (mkSpAddr effOff) v effOff mExpr | throwError "SetUninit16 sp+{effOff}"
          let nextMVar ← mkNext rbC mNew
          let hrn ← mkExpectedTypeHint (← mkEqRefl rnVal) (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbC (mkGprRegExpr rn.toNat)) rnVal)
          let hadd ← mkExpectedTypeHint (← mkEqRefl (mkRawBv64 effOff)) (← mkEq (← mkAppM ``HAdd.hAdd #[mkRawBv64 baseOff, mkRawBv64 imm.toNat]) (mkRawBv64 effOff))
          let hea := mkAppN (mkConst (if isU then ``evalAddr_gpr_spOff_unscaled else ``evalAddr_gpr_spOff)) #[rbC, mkVRegExpr rn.toNat, spExpr, mkRawBv64 baseOff, mkRawBv64 imm.toNat, mkRawBv64 effOff, hrn, hadd]
          let hval ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbC (mkVRegExpr vt.toNat)) v)
          curGoal.assign (mkAppN (mkConst ``step_sqz_str128_addr) #[onExit, mExpr, mNew, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkVRegExpr vt.toNat, if isU then mkAddrUnscaledExpr (.gpr rn) imm else mkAddrOffsetExpr (.gpr rn) imm, spExpr, mkRawBv64 effOff, v, rbC, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, hea, hval, hSet, nextMVar])
          return (false, nextMVar.mvarId!)
        | .stpSimd .Q128 vt1 vt2 (.Offset (.gpr rn) imm) =>
          let rnVal := f34[rn.toNat]!
          let some baseOff := extractSpAddOff? spExpr rnVal | throwError "stp base"
          let eff0 := (baseOff + imm.toNat) % (1 <<< 64); let eff16 := (eff0 + 16) % (1 <<< 64); let v1 := sv32[vt1.toNat]!; let v2 := sv32[vt2.toNat]!
          let some (mNew, hSet) := findSetTwoUninit16? spExpr (mkSpAddr eff0) v1 (mkSpAddr eff16) v2 eff0 eff16 mExpr | throwError "SetTwoUninit16"
          let nextMVar ← mkNext rbC mNew
          let hrn ← mkExpectedTypeHint (← mkEqRefl rnVal) (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbC (mkGprRegExpr rn.toNat)) rnVal)
          let hadd ← mkExpectedTypeHint (← mkEqRefl (mkRawBv64 eff0)) (← mkEq (← mkAppM ``HAdd.hAdd #[mkRawBv64 baseOff, mkRawBv64 imm.toNat]) (mkRawBv64 eff0))
          let hea := mkAppN (mkConst ``evalAddr_gpr_spOff) #[rbC, mkVRegExpr rn.toNat, spExpr, mkRawBv64 baseOff, mkRawBv64 imm.toNat, mkRawBv64 eff0, hrn, hadd]
          let hoff16 ← mkExpectedTypeHint (← mkEqRefl (mkRawBv64 eff16)) (← mkEq (← mkAppM ``HAdd.hAdd #[mkRawBv64 eff0, mkRawBv64 16]) (mkRawBv64 eff16))
          let hv1 ← mkExpectedTypeHint (← mkEqRefl v1) (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbC (mkVRegExpr vt1.toNat)) v1)
          let hv2 ← mkExpectedTypeHint (← mkEqRefl v2) (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbC (mkVRegExpr vt2.toNat)) v2)
          curGoal.assign (mkAppN (mkConst ``step_sqz_stp128_addr) #[onExit, mExpr, mNew, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkVRegExpr vt1.toNat, mkVRegExpr vt2.toNat, mkAddrOffsetExpr (.gpr rn) imm, spExpr, mkRawBv64 eff0, mkRawBv64 eff16, v1, v2, rbC, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, hea, hoff16, hv1, hv2, hSet, nextMVar])
          return (false, nextMVar.mvarId!)
        | .ldpSimd .Q128 vt1 vt2 (.Offset .sp imm) =>
          let o1 := imm.toNat; let o2 := (o1 + 16) % (1 <<< 64)
          let some (v1, v2, hHas) := findHasTwoU128? spExpr (mkSpAddr o1) (mkSpAddr o2) o1 o2 mExpr | throwError "HasTwoU128"
          let (sv1, _) := mkRegsWithVReg f34 sv32 vt1.toNat v1; let (_, rbNew) := mkRegsWithVReg f34 sv1 vt2.toNat v2; let nextMVar ← mkNext rbNew mExpr
          let himm16 ← mkExpectedTypeHint (← mkEqRefl (mkRawBv64 o2)) (← mkEq (← mkAppM ``HAdd.hAdd #[mkRawBv64 o1, mkRawBv64 16]) (mkRawBv64 o2))
          let hrb' ← mkExpectedTypeHint (← mkEqRefl rbNew) (← mkEq (mkApp3 (mkConst ``AtomSep.MachineRegs.writeVReg128) (mkApp3 (mkConst ``AtomSep.MachineRegs.writeVReg128) rbC (mkVRegExpr vt1.toNat) v1) (mkVRegExpr vt2.toNat) v2) rbNew)
          curGoal.assign (mkAppN (mkConst ``step_sqz_ldp128_sp) #[onExit, mExpr, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkVRegExpr vt1.toNat, mkVRegExpr vt2.toNat, spExpr, mkRawBv64 o1, mkRawBv64 o2, v1, v2, rbC, rbNew, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, himm16, hrb', hHas, nextMVar])
          return (false, nextMVar.mvarId!)
        | .strSimd .D64 vt (.Offset .sp imm) =>
          let o := imm.toNat; let v := sv32[vt.toNat]!
          let fin0 := mkApp3 (mkConst ``Fin.mk) (mkRawNatLit 2) (mkRawNatLit 0) (← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit 0, mkRawNatLit 2]))
          let l0 := mkApp2 (mkConst ``LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64) v fin0
          let some (mNew, hSet) := findSetUninit8? spExpr (mkSpAddr o) l0 o mExpr | throwError "SetUninit8 sp+{o}"
          let nextMVar ← mkNext rbC mNew; let hval ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbC (mkVRegExpr vt.toNat)) v)
          curGoal.assign (mkAppN (mkConst ``step_sqz_str64_sp) #[onExit, mExpr, mNew, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkVRegExpr vt.toNat, spExpr, mkRawBv64 o, v, rbC, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, hval, hSet, nextMVar])
          return (false, nextMVar.mvarId!)
        | .str .X64 (.gpr rt) (.Offset .sp imm) =>
          let o := imm.toNat; let v := f34[rt.toNat]!
          let some (mNew, hSet) := findSetUninit8? spExpr (mkSpAddr o) v o mExpr | throwError "SetUninit8 strx sp+{o}"
          let nextMVar ← mkNext rbC mNew; let hval ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbC (mkGprRegExpr rt.toNat)) v)
          curGoal.assign (mkAppN (mkConst ``step_sqz_strx_sp) #[onExit, mExpr, mNew, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkGprRegExpr rt.toNat, spExpr, mkRawBv64 o, v, rbC, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, hval, hSet, nextMVar])
          return (false, nextMVar.mvarId!)
        | .simdInsDup true false 0x08#5 0x7#4 rn rd =>
          let fin0 := mkApp3 (mkConst ``Fin.mk) (mkRawNatLit 2) (mkRawNatLit 0) (← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit 0, mkRawNatLit 2]))
          let valE := mkApp2 (mkConst ``LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64) sv32[rn.toNat]! fin0
          emitPure (mkRegsWithGpr f34 sv32 rd.toNat valE).2 (mkAppN (mkConst ``evalPure_umov_d0) #[pc, mkVRegExpr rn.toNat, mkVRegExpr rd.toNat, rbC])
        | .simdInsDup true false 0x18#5 0x7#4 rn rd =>
          let fin1 := mkApp3 (mkConst ``Fin.mk) (mkRawNatLit 2) (mkRawNatLit 1) (← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit 1, mkRawNatLit 2]))
          let valE := mkApp2 (mkConst ``LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64) sv32[rn.toNat]! fin1
          emitPure (mkRegsWithGpr f34 sv32 rd.toNat valE).2 (mkAppN (mkConst ``evalPure_umov_d1) #[pc, mkVRegExpr rn.toNat, mkVRegExpr rd.toNat, rbC])
        | .fmovGprVec true 1#2 0#2 6#3 rn rd =>
          let fin0 := mkApp3 (mkConst ``Fin.mk) (mkRawNatLit 2) (mkRawNatLit 0) (← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit 0, mkRawNatLit 2]))
          let valE := mkApp2 (mkConst ``LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64) sv32[rn.toNat]! fin0
          emitPure (mkRegsWithGpr f34 sv32 rd.toNat valE).2 (mkAppN (mkConst ``evalPure_fmov_x_d) #[pc, mkVRegExpr rn.toNat, mkVRegExpr rd.toNat, rbC])
        | .ldr .W64 .X64 false (.gpr rt) (.Offset .sp imm) =>
          let o := imm.toNat
          let some (dq, val, hHas) := findHasU64? spExpr (mkSpAddr o) o mExpr | throwError "HasU64 sp+{o}"
          let (_, rbNew) := mkRegsWithGpr f34 sv32 rt.toNat val; let nextMVar ← mkNext rbNew mExpr
          let hrb' ← mkExpectedTypeHint (← mkEqRefl rbNew) (← mkEq (mkApp4 (mkConst ``AtomSep.MachineRegs.writeReg) rbC (mkConst ``AsmCore.RegWidth.W64) (mkGprRegExpr rt.toNat) val) rbNew)
          curGoal.assign (mkAppN (mkConst ``step_sqz_ldr64_sp) #[onExit, mExpr, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkGprRegExpr rt.toNat, spExpr, mkRawBv64 o, dq, val, rbC, rbNew, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, hrb', hHas, nextMVar])
          return (false, nextMVar.mvarId!)
        | .simdPermute true 3#2 rm op rn rd =>
          let (opC, evC) := if op == 3#3 then (``Ntt1024Base.simdZip1_2d, ``evalPure_zip1_2d) else (``Ntt1024Base.simdZip2_2d, ``evalPure_zip2_2d)
          emitPure (mkRegsWithVReg f34 sv32 rd.toNat (mkApp2 (mkConst opC) sv32[rn.toNat]! sv32[rm.toNat]!)).2 (mkAppN (mkConst evC) #[pc, mkVRegExpr rm.toNat, mkVRegExpr rn.toNat, mkVRegExpr rd.toNat, rbC])
        | .simdThreeSame true false 2#2 rm 3#5 rn rd =>
          if rm != rn then throwError "sym_sqz_fast: simdThreeSame"
          emitPure (mkRegsWithVReg f34 sv32 rd.toNat sv32[rn.toNat]!).2 (mkAppN (mkConst ``evalPure_mov_v16b) #[pc, mkVRegExpr rn.toNat, mkVRegExpr rd.toNat, rbC])
        | .simdDupScalar 24#5 rn rd =>
          let fin1 := mkApp3 (mkConst ``Fin.mk) (mkRawNatLit 2) (mkRawNatLit 1) (← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit 1, mkRawNatLit 2]))
          let resV := mkApp3 (mkConst ``BitVec.zeroExtend) (mkRawNatLit 64) (mkRawNatLit 128) (mkApp2 (mkConst ``LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64) sv32[rn.toNat]! fin1)
          emitPure (mkRegsWithVReg f34 sv32 rd.toNat resV).2 (mkAppN (mkConst ``evalPure_dup_d1) #[pc, mkVRegExpr rn.toNat, mkVRegExpr rd.toNat, rbC])
        | .logicalShift .W64 .ORR (.gpr rd) .xzr .xzr .LSL 0 =>
          emitPure (mkRegsWithGpr f34 sv32 rd.toNat (mkRawBv64 0)).2 (mkAppN (mkConst ``evalPure_mov_xzr) #[pc, mkGprRegExpr rd.toNat, rbC])
        | .logicalShift .W64 .ORR (.gpr rd) .xzr (.gpr rm) .LSL 0 =>
          emitPure (mkRegsWithGpr f34 sv32 rd.toNat f34[rm.toNat]!).2 (mkAppN (mkConst ``evalPure_mov_gpr) #[pc, mkGprRegExpr rd.toNat, mkGprRegExpr rm.toNat, rbC])
        | .addSubImm .W64 .ADD (.gpr rd) rn imm12 sh =>
          let immVal := if sh then imm12.toNat <<< 12 else imm12.toNat
          let imm12E := mkBvExpr 12 imm12.toNat; let shE := mkConst (if sh then ``Bool.true else ``Bool.false)
          let rnE := mkRegExpr rn; let rnVal := match rn with | .sp => spExpr | .gpr r => f34[r.toNat]! | .xzr => mkRawBv64 0
          let zextImm := mkApp3 (mkConst ``BitVec.zeroExtend) (mkRawNatLit 12) (mkRawNatLit 64) imm12E
          let rhsImm ← if sh then mkAppM ``HShiftLeft.hShiftLeft #[zextImm, mkRawNatLit 12] else pure zextImm
          let (resE, hres) ← match extractSpAddOff? spExpr rnVal with
            | some 0 => let res := mkSpAddr immVal; pure (res, ← mkExpectedTypeHint (← mkEqRefl res) (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbC rnE, rhsImm]) res))
            | some baseOff =>
              let eff := (baseOff + immVal) % (1 <<< 64); let res := mkSpAddr eff
              let hadd ← mkExpectedTypeHint (← mkEqRefl (mkRawBv64 eff)) (← mkEq (← mkAppM ``HAdd.hAdd #[mkRawBv64 baseOff, mkRawBv64 immVal]) (mkRawBv64 eff))
              pure (res, mkAppN (mkConst ``Ntt1024InvV0.bv64_add_assoc_lit) #[spExpr, mkRawBv64 baseOff, mkRawBv64 immVal, mkRawBv64 eff, hadd])
            | none => let res := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst rnVal (mkRawBv64 immVal); pure (res, ← mkExpectedTypeHint (← mkEqRefl res) (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbC rnE, rhsImm]) res))
          emitPure (mkRegsWithGpr f34 sv32 rd.toNat resE).2 (mkAppN (mkConst ``Ntt1024InvV0.evalPure_add_imm64_lit) #[pc, mkGprRegExpr rd.toNat, rnE, imm12E, shE, rbC, resE, hres])
        | _ => throwError "sym_sqz_fast: unsupported `{repr inst}` at +{curOff}"
      if done then break
      curGoal := nextGoal
    return curGoal
  replaceMainGoal [gFin]

open Lean Meta Elab Tactic in
local elab "bupd_forget_sp16 " spStx:term:max ppSpace "[" offsStx:num,* "]" : tactic => do
  let g0 ← getMainGoal
  let gNext ← g0.withContext do
    let spExpr ← Lean.Elab.Term.elabTerm spStx none; let mut offs : Std.HashSet Nat := {}
    for o in offsStx.getElems do offs := offs.insert o.getNat
    let goalTy := (← instantiateMVars (← g0.getType)).cleanupAnnotations
    let onExit := goalTy.getArg! 0; let pc := goalTy.getArg! 1; let P := goalTy.getArg! 2; let post := goalTy.getArg! 3
    let cExpr := P.getArg! 0; let regsAtom := (P.getArg! 1).getArg! 0; let body := (P.getArg! 1).getArg! 1
    let mAll := body.getArg! 0; let rExpr := body.getArg! 1
    let (mAll', hBupd) := buildBupdForget spExpr offs (mkNatLit 16) mAll
    let p (a b : Expr) := mkApp2 (mkConst ``AtomSep.sepConj) a b
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit pc (p cExpr (p regsAtom (p mAll' rExpr))) post) (← g0.getTag)
    g0.assign (mkAppN (mkConst ``reaches_bupd_mem) #[onExit, pc, cExpr, regsAtom, mAll, mAll', rExpr, post, hBupd, nextMVar])
    return nextMVar.mvarId!
  replaceMainGoal [gNext]

private theorem lane64_zext64_mk0 (w : BitVec 64) (h : 0 < 2) : lane64 (BitVec.zeroExtend 128 w) ⟨0, h⟩ = w := lane64_zext64_fin0 w
local macro "sqz_lane" : tactic =>
  `(tactic| simp only [lane64_simdZip1_2d, lane64_simdZip2_2d, lane64_dualLane, lane64_zext64_fin0, lane64_zext64_mk0, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte])
local macro "fold_blk " sp:term:max ppSpace off:num ppSpace st:term : tactic =>
  `(tactic| rw [fold_block11_rate21 $sp $off $st (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane)])

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private theorem kg_refill_preK6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp : BitVec 64} {c : Nat} {p0 p1 p2 p3 : KeccakState} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hps : KgPostSqzRegs pl sp c rb) (hv : kgExtraHdrVState rb p0 p1 p2 p3)
    (hcont : ∀ rbM : MachineRegs, KgPostSqzRegs pl sp c rbM → kgMidV rbM p0 p1 p2 p3 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillK6Off)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rbM ∗ kgMidSpills sp p0 p1 p2 p3 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ kgExtraHdrSpills sp p0 p1 p2 p3 ∗ R) post := by
  rcases hps with ⟨⟨hsp, hx29, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩, hx1⟩
  rcases hv with ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w11, w13, w14, w15, w16, w17, w18, w20, w21, w22, w23, w25, w26, w28, w29, w30, w31⟩
  cases rb; rename_i sv; cases sv
  dsimp only at hsp hx29 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx1 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w11 w13 w14 w15 w16 w17 w18 w20 w21 w22 w23 w25 w26 w28 w29 w30 w31
  cases hsp.symm; subst w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w11 w13 w14 w15 w16 w17 w18 w20 w21 w22 w23 w25 w26 w28 w29 w30 w31
  unfold kgExtraHdrSpills spDual spU16; bal_spills_only sp
  refine enter_seg_block_bal 0x240c (ctx_kyberKeyGenNeon pl) (kgExtraPreK6Atom_sub pl) ?_
  sym_sqz_fast kgExtraPreK6Atom kgExtraPreK6Atom_len kgExtraPreK6Atom_norel kgExtraPreK6Atom_align hsp16 to 0x4c
  refine bind_regs_code fun rbM hrbM => exit_seg_block_bal 0x240c 0x4c ?_
  bupd_forget_sp16 sp [0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x420, 0x430, 0x440, 0x460, 0x470, 0x480, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x690, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x780, 0x7b0, 0x7c0, 0x7d0, 0x800, 0x830, 0x840, 0x850, 0x860, 0x8d0, 0x8f0, 0x900, 0x930, 0x940]
  refine reaches_repack_mem (M2 := kgMidSpills sp p0 p1 p2 p3) (by dsimp only [kgMidSpills, kgK6Mem, kgMidRestSpills, spDual, spU16, AtomSep.ptsToU128]; sep_perm) ?_
  exact hcont rbM (by rw [hrbM]; exact ⟨⟨rfl, hx29, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩, hx1⟩)
    (by rw [hrbM]; exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩)

/-! ## 5. Part 2 (`kg_refill_postK6_ok`, `+0x2458 → +0x31d0 | +0x240c`) & Public Theorem -/

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private theorem kg_refill_postK6_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (_hpl : KyberKeyGenPlacement pl) (hrej2 : KgSampleRej2Spec)
    {sp : BitVec 64} {rho : List (BitVec 8)} {c extra d0 d1 d2 d3 : Nat}
    {h0 h1 h2 h3 : List (BitVec 16)} {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    {rbM : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (_hc : c < 4) (_hrho : rho.length = 32) (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 0))
    (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 2))
    (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 3))
    (hps : KgPostSqzRegs pl sp c rbM)
    (hvM : kgMidV rbM (keccakPermuteN (extra + 2) s0_0) (keccakPermuteN (extra + 2) s1_0)
      (keccakPermuteN (extra + 2) s2_0) (keccakPermuteN (extra + 2) s3_0))
    (hinv : RowClampedInv rho c extra d0 d1 d2 d3 h0 h1 h2 h3)
    (hcontDone : ∀ (rb' : MachineRegs) (h0' h1' h2' h3' : List (BitVec 16)),
      KgPostSqzRegs pl sp c rb' → RowClampedInv rho c (extra + 1) 256 256 256 256 h0' h1' h2' h3' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgPostRefillOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗ kgScratchUninit sp ∗
         slots4 (sp + 0x0950#64) h0' h1' h2' h3' ∗ ptsToUninit (sp + 0x5bd0#64) 672 ∗
         cnts4 (sp + 0x61d0#64) 256 256 256 256 ∗ R) post)
    (hcontMore : ∀ (rb' : MachineRegs) (d0' d1' d2' d3' : Nat) (h0' h1' h2' h3' : List (BitVec 16)),
      let p0' := keccakPermuteN ((extra + 1) + 2) s0_0; let p1' := keccakPermuteN ((extra + 1) + 2) s1_0
      let p2' := keccakPermuteN ((extra + 1) + 2) s2_0; let p3' := keccakPermuteN ((extra + 1) + 2) s3_0
      KgPostSqzRegs pl sp c rb' → kgExtraHdrVState rb' p0' p1' p2' p3' →
      (d0' < 256 ∨ d1' < 256 ∨ d2' < 256 ∨ d3' < 256) →
      RowClampedInv rho c (extra + 1) d0' d1' d2' d3' h0' h1' h2' h3' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗ kgExtraHdrSpills sp p0' p1' p2' p3' ∗
         slots4 (sp + 0x0950#64) h0' h1' h2' h3' ∗ ptsToUninit (sp + 0x5bd0#64) 672 ∗
         cnts4 (sp + 0x61d0#64) d0' d1' d2' d3' ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillK6Off)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rbM ∗
       kgMidSpills sp (keccakPermuteN (extra + 2) s0_0) (keccakPermuteN (extra + 2) s1_0)
         (keccakPermuteN (extra + 2) s2_0) (keccakPermuteN (extra + 2) s3_0) ∗
       slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗ ptsToUninit (sp + 0x5bd0#64) 672 ∗
       cnts4 (sp + 0x61d0#64) d0 d1 d2 d3 ∗ R) post := by
  have hsp950 : sp.toNat + 0x950 ≤ 2 ^ 64 := by omega
  have hsp930 : sp.toNat + 0x930 ≤ 2 ^ 64 := by omega
  set p01_0 := keccakPermuteN (extra + 2) s0_0; set p01_1 := keccakPermuteN (extra + 2) s1_0
  set p23_0 := keccakPermuteN (extra + 2) s2_0; set p23_1 := keccakPermuteN (extra + 2) s3_0
  have hb0_succ := shake128BlockAt_of_permute_succ (n := extra + 2) (show p01_0 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 0)) by rw [← hs0])
  have hb1_succ := shake128BlockAt_of_permute_succ (n := extra + 2) (show p01_1 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 1)) by rw [← hs1])
  have hb2_succ := shake128BlockAt_of_permute_succ (n := extra + 2) (show p23_0 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 2)) by rw [← hs2])
  have hb3_succ := shake128BlockAt_of_permute_succ (n := extra + 2) (show p23_1 = keccakPermuteN (extra + 2) (keccakAbsorb 21 0x1f#8 (shake128Seed rho c 3)) by rw [← hs3])
  rcases hps with ⟨⟨hsp, hx29, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩, hx1⟩
  rcases hvM with ⟨hx8_0, hvK6⟩
  unfold kgMidSpills; simp only [AtomSep.sepConj_assoc]
  refine step_keccak_block 0x2458 (ctx_kyberKeyGenNeon pl) (ctx_keccakRc pl) (kgK6Atom_sub pl) rfl (by decide)
    fun plSub6 hplSub6 hrcSub6 => ?_
  refine kgK6_ok hsp16 hsp950 p01_0 p01_1 hsp (by rw [hrcSub6]; exact hx20) hx8_0 hvK6 fun rbA6 hk6 _ hvA6 => ?_
  refine exit_keccak_block 0x2458 0x338 hplSub6 ?_
  have hpsA6 : KgPostSqzRegs pl sp c rbA6 := by
    rcases hk6 with ⟨_, h1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, _, hsp', _⟩
    exact ⟨⟨hsp'.trans hsp, h29.trans hx29, h19.trans hx19, h20.trans hx20, h21.trans hx21, h22.trans hx22,
            h23.trans hx23, h24.trans hx24, h25.trans hx25, h26.trans hx26, h27.trans hx27, h28.trans hx28⟩, h1.trans hx1⟩
  rcases hpsA6 with ⟨⟨hspA6, hx29A6, hx19A6, hx20A6, hx21A6, hx22A6, hx23A6, hx24A6, hx25A6, hx26A6, hx27A6, hx28A6⟩, hx1A6⟩
  rcases hvA6 with ⟨u6_0, u6_1, u6_2, u6_3, u6_4, u6_5, u6_6, u6_7, u6_8, u6_9, u6_10, u6_11,
    u6_12, u6_13, u6_14, u6_15, u6_16, u6_17, u6_18, u6_19, u6_20, u6_21, u6_22, u6_23⟩
  rcases rbA6 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, asv⟩; cases asv
  dsimp only at hspA6 hx29A6 hx19A6 hx20A6 hx21A6 hx22A6 hx23A6 hx24A6 hx25A6 hx26A6 hx27A6 hx28A6 hx1A6
  dsimp only at u6_0 u6_1 u6_2 u6_3 u6_4 u6_5 u6_6 u6_7 u6_8 u6_9 u6_10 u6_11 u6_12 u6_13 u6_14 u6_15 u6_16 u6_17 u6_18 u6_19 u6_20 u6_21 u6_22 u6_23
  cases hspA6.symm
  subst u6_0 u6_1 u6_2 u6_3 u6_4 u6_5 u6_6 u6_7 u6_8 u6_9 u6_10 u6_11 u6_12 u6_13 u6_14 u6_15 u6_16 u6_17 u6_18 u6_19 u6_20 u6_21 u6_22 u6_23
  unfold kgK6ExitMem kgMidRestSpills spDual spU16; bal_spills_only sp
  refine enter_seg_block_bal 0x2790 (ctx_kyberKeyGenNeon pl) (kgExtraK6ToK7Atom_sub pl) ?_
  sym_sqz_fast kgExtraK6ToK7Atom kgExtraK6ToK7Atom_len kgExtraK6ToK7Atom_norel kgExtraK6ToK7Atom_align hsp16 to 0x14c
  refine bind_regs_code fun rbK7 hrbK7 => exit_seg_block_bal 0x2790 0x14c ?_
  bupd_forget_sp16 sp [0x7d0, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8e0]
  bal_split_offs sp [0x7e0, 0x810, 0x820, 0x870, 0x880, 0x910, 0x920, 0x7d0, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8e0]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbK7 ∗ (kgK7Mem sp p23_0 p23_1 ∗ _))) post
  refine step_keccak_block 0x28dc (ctx_kyberKeyGenNeon pl) (ctx_keccakRc pl) (kgK7Atom_sub pl) rfl (by decide) fun plSub7 hplSub7 hrcSub7 => ?_
  refine kgK7_ok hsp16 hsp930 p23_0 p23_1 (by rw [hrbK7]) (by rw [hrbK7, hrcSub7]; exact hx20A6) (by rw [hrbK7])
    (by rw [hrbK7]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) fun rbA7 hk7 _ hvA7 => ?_
  refine exit_keccak_block 0x28dc 0x33c hplSub7 ?_
  rcases hk7 with ⟨_, h1_7, _, _, _, _, _, _, h8_7, h9_7, _, _, _, _, _, _, _, h19_7, h20_7, h21_7, h22_7, h23_7, h24_7, h25_7, h26_7, h27_7, h28_7, h29_7, _, hsp_7, _⟩
  rw [hrbK7] at h1_7 h8_7 h9_7 h19_7 h20_7 h21_7 h22_7 h23_7 h24_7 h25_7 h26_7 h27_7 h28_7 h29_7 hsp_7
  have hpsA7 : KgPostSqzRegs pl sp c rbA7 :=
    ⟨⟨hsp_7, h29_7.trans hx29A6, h19_7.trans hx19A6, h20_7.trans hx20A6, h21_7.trans hx21A6, h22_7.trans hx22A6,
      h23_7.trans hx23A6, h24_7.trans hx24A6, h25_7.trans hx25A6, h26_7.trans hx26A6, h27_7.trans hx27A6, h28_7.trans hx28A6⟩, h1_7.trans hx1A6⟩
  rcases hpsA7 with ⟨⟨hspA7, hx29A7, hx19A7, hx20A7, hx21A7, hx22A7, hx23A7, hx24A7, hx25A7, hx26A7, hx27A7, hx28A7⟩, hx1A7⟩
  rcases hvA7 with ⟨u7_0, u7_1, u7_2, u7_3, u7_4, u7_5, u7_6, u7_7, u7_8, u7_9, u7_10, u7_11, u7_12, u7_13, u7_14, u7_15, u7_16, u7_17⟩
  rcases rbA7 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bsv⟩; cases bsv
  dsimp only at hspA7 hx29A7 hx19A7 hx20A7 hx21A7 hx22A7 hx23A7 hx24A7 hx25A7 hx26A7 hx27A7 hx28A7 hx1A7 h8_7 h9_7
  dsimp only at u7_0 u7_1 u7_2 u7_3 u7_4 u7_5 u7_6 u7_7 u7_8 u7_9 u7_10 u7_11 u7_12 u7_13 u7_14 u7_15 u7_16 u7_17
  cases hspA7.symm; subst h8_7 h9_7 hx25A7 hx27A7
  subst u7_0 u7_1 u7_2 u7_3 u7_4 u7_5 u7_6 u7_7 u7_8 u7_9 u7_10 u7_11 u7_12 u7_13 u7_14 u7_15 u7_16 u7_17
  unfold kgK7ExitMem kgK7Mem; sqz_bal_mem sp
  rw [ptsToUninit_672_eq_4blocks sp 0x5bd0]; dsimp only [block11Uninit, Nat.reduceAdd]
  refine enter_seg_block_bal 0x2c18 (ctx_kyberKeyGenNeon pl) (kgExtraSqueeze1Atom_sub pl) ?_
  sym_sqz_fast kgExtraSqueeze1Atom kgExtraSqueeze1Atom_len kgExtraSqueeze1Atom_norel kgExtraSqueeze1Atom_align hsp16 to 0x1a8
  refine with_opaque_frame fun F0 hF0 => ?_
  sym_step; subst hF0; refine bind_regs_code fun rbSqz hrbSqz => exit_seg_block_bal 0x2c18 0x1bc ?_
  refine reaches_fold_sqz (S2 := sqz4 (sp + 0x5bd0#64) 168 .full (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.shake128BlockAt (shake128Seed rho c 0) (extra + 2 + 1))
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.shake128BlockAt (shake128Seed rho c 1) (extra + 2 + 1))
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.shake128BlockAt (shake128Seed rho c 2) (extra + 2 + 1))
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.shake128BlockAt (shake128Seed rho c 3) (extra + 2 + 1))) ?_ ?_
  · fold_blk sp 0x5bd0 (keccakF1600 p01_0); fold_blk sp 0x5c78 (keccakF1600 p01_1)
    fold_blk sp 0x5d20 (keccakF1600 p23_0); fold_blk sp 0x5dc8 (keccakF1600 p23_1)
    rw [hb0_succ.2, hb1_succ.2, hb2_succ.2, hb3_succ.2, ← fold_sqz4_168_kg]
    apply AtomSep.Entails.antisymm <;> sep_perm
  have hpsSqz : KgPostSqzRegs pl sp c rbSqz := by
    rw [hrbSqz]; exact ⟨⟨rfl, hx29A7, hx19A7, hx20A7, hx21A7, hx22A7, hx23A7, hx24A7, rfl, hx26A7, rfl, hx28A7⟩, hx1A7⟩
  refine perm_to_rej2 (hrej2.run hsp16 hsp_bnd (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
      hinv.1.sampled_le_256 hinv.2.1.sampled_le_256 hinv.2.2.1.sampled_le_256 hinv.2.2.2.sampled_le_256
      hinv.1.1 hinv.2.1.1 hinv.2.2.1.1 hinv.2.2.2.1 (by rw [hrbSqz]) (by rw [hrbSqz]) (by rw [hrbSqz]; exact hx26A7)
      (by rw [hrbSqz]; exact hx19A7) (by rw [hrbSqz]; exact hx23A7) (by rw [hrbSqz]; exact hx24A7) fun rbW hkW hr0 hr1 hr2 hr3 => ?_)
  rw [AtomSep.sepConj_left_comm (cnts4 _ _ _ _ _)]
  refine bupd_sqz4_168_to_uninit_kg (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) ?_
  have hpsW := kgPostSqzRegs_of_wrapKeep hpsSqz hkW
  have hsimdW : rbW.simd = rbSqz.simd := hkW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine bring4_to_front ?_
  bupd_forget_sp16 sp [0x450, 0x6c0, 0x740, 0x750, 0x770, 0x790, 0x7a0, 0x8e0]
  bal_split_offs sp [0x450, 0x6c0, 0x740, 0x750, 0x770, 0x790, 0x7a0, 0x8e0]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbW ∗ (clamp2WriteUninitKg sp ∗ _))) post
  rw [AtomSep.sepConj_left_comm (clamp2WriteUninitKg sp)]
  bal_split_offs sp [0x420, 0x430, 0x440, 0x460, 0x470, 0x480, 0x4a0, 0x680, 0x6d0, 0x6f0, 0x700, 0x7c0, 0x800, 0x840, 0x850, 0x860, 0x8d0, 0x900, 0x930, 0x940]
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbW ∗ (clamp2ReadKg sp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∗ _))) post
  refine perm_to_clamp2 (enter_clamp2_block 0x30f4 (ctx_kyberKeyGenNeon pl) (kgClamp2Atom_sub pl) ?_)
  refine kgClamp2_ok hsp16 hr0 hr1 hr2 hr3 hpsW.1.1 hpsW.1.2.2.2.2.2.2.2.2.2.2.2 (fun rbD hkD _ hc0 hc1 hc2 hc3 => ?_) (fun rbM' hkM hsimdM hltM _ _ _ _ => ?_)
  · refine exit_clamp2_done_block 0x30f4 0xdc ?_
    rw [show extra + 2 + 1 = extra + 3 from rfl, ← parseRej12Candidates_shake128FirstBlocks_succ, show extra + 3 + 1 = (extra + 1) + 3 by omega] at hc0 hc1 hc2 hc3
    unfold clamp2WrittenKg clamp2ReadKg; bal_spills_only sp
    bupd_forget_sp16 sp [0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7d0, 0x7e0, 0x7f0, 0x800, 0x810, 0x820, 0x830, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x940]
    refine reaches_repack_mem (M2 := kgScratchUninit sp) (by
      rw [kgScratchUninit, show (0x0840 : Nat) = 16 * 132 from rfl, ptsToUninit_eq_uninit16Range (sp := sp) 0x110 132 (by decide)]
      simp only [uninit16Range, Nat.reduceAdd]; sep_perm) ?_
    exact AtomSep.Reaches.mono_pre (by sep_perm) (hcontDone rbD _ _ _ _ (kgPostSqzRegs_of_clampKeep hpsW hkD) ⟨hc0, hc1, hc2, hc3⟩)
  · refine exit_clamp2_more_block 0x30f4 0xce8 (by decide) ?_
    have hp0_eq : keccakF1600 p01_0 = keccakPermuteN ((extra + 1) + 2) s0_0 := by rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs0]; exact hb0_succ.1
    have hp1_eq : keccakF1600 p01_1 = keccakPermuteN ((extra + 1) + 2) s1_0 := by rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs1]; exact hb1_succ.1
    have hp2_eq : keccakF1600 p23_0 = keccakPermuteN ((extra + 1) + 2) s2_0 := by rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs2]; exact hb2_succ.1
    have hp3_eq : keccakF1600 p23_1 = keccakPermuteN ((extra + 1) + 2) s3_0 := by rw [show (extra + 1) + 2 = extra + 2 + 1 by omega, hs3]; exact hb3_succ.1
    have hvM' : kgExtraHdrVState rbM' (keccakPermuteN ((extra + 1) + 2) s0_0) (keccakPermuteN ((extra + 1) + 2) s1_0)
        (keccakPermuteN ((extra + 1) + 2) s2_0) (keccakPermuteN ((extra + 1) + 2) s3_0) := by
      rw [← hp0_eq, ← hp1_eq, ← hp2_eq, ← hp3_eq]; unfold kgExtraHdrVState
      rw [hsimdM, hsimdW, hrbSqz]; dsimp +zetaDelta only [clamp2Simd]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold clamp2WrittenKg clamp2ReadKg; rw [hsimdW, hrbSqz]; dsimp only
    rw [show extra + 2 + 1 = extra + 3 by omega] at hltM
    rw [hp0_eq, hp1_eq, hp2_eq, hp3_eq]; bal_spills_only sp
    bupd_forget_sp16 sp [0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x490, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x6b0, 0x720, 0x730, 0x780, 0x7b0, 0x7d0, 0x890, 0x8a0, 0x8b0, 0x8c0]
    refine reaches_repack_mem (M2 := kgExtraHdrSpills sp (keccakPermuteN ((extra + 1) + 2) s0_0) (keccakPermuteN ((extra + 1) + 2) s1_0)
        (keccakPermuteN ((extra + 1) + 2) s2_0) (keccakPermuteN ((extra + 1) + 2) s3_0))
      (by dsimp only [kgExtraHdrSpills, spDual, spU16, AtomSep.ptsToU128]; sep_perm) ?_
    exact AtomSep.Reaches.mono_pre (by sep_perm)
      (hcontMore rbM' _ _ _ _ _ _ _ _ (kgPostSqzRegs_of_clampKeep hpsW hkM) hvM' hltM
        ⟨rej_extra1_clamped c 0 extra hinv.1 rfl, rej_extra1_clamped c 1 extra hinv.2.1 rfl,
         rej_extra1_clamped c 2 extra hinv.2.2.1 rfl, rej_extra1_clamped c 3 extra hinv.2.2.2 rfl⟩)

/-- Discharges `KgSampleKeccak3Spec` (`+0x240c → +0x2458 → (+0x31d0 | +0x240c)`). -/
theorem kg_sample_keccak3_ok : KgSampleKeccak3Spec :=
  ⟨kgMidV, kgMidSpills, kg_refill_preK6_ok, kg_refill_postK6_ok⟩

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleKeccak3
