/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves

/-!
# `encapsulate1_serialized` Phase 4b Infrastructure & Pure `InvNTT` Bridges (`Encaps1InvNttBase`)

Provides sub-atom slices, `.rodata` extractors, and pure NEON vector-to-`PolyVec128` bridges for
all 7 `InvNTT` stages and the post-`InvNTT` `1441 + e1 + Barrett` normalization pass
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase

open Arm64 (Reg VReg leBytes32 leBytes64 leBytes128 word32OfBytesLE)
open Arm64.Obj (pageOf)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs SepProp Dfrac Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded relocSiteAt roDataAtomLoaded_extract_slice)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  libcrux_ml_kem_cst16_off1b0Atom libcrux_ml_kem_cst16_off1c0Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom zetaAtom Encaps1LoadedCtx ctx_ser ctx_invRo dup_ctx_roData roData_cst16_ptsTo polyBounded16_mono)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase (ser_bytes_len_ge ser_align4 getD_ofFn_256)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 mlkemQ zeroPoly polyAdd vecDotNtt polyInvNtt zetasTimesMontgomeryR
  neonBarrettReduce16 neonMontgomeryMul16 neonInvNttStage16 neonInvNttMontgomery16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane64 pack16x8 pack8x16 pack2x64 dup8x16 PolyVec128 ext_lane16 lane16_pack8x16 lane16_dup8x16 lane16_polyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h simdTbl16b simdTrn1_4s simdTrn2_4s
  lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdSqdmulh8h lane16_simdSshr8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetaTableAt zetaTableAt_eq_zetasTimesMontgomeryR zetasTimesMontgomeryR_getD)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv polyAdd16 polyAdd16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  foldl_range_stepK butterflyStage butterflyStage_size butterflyStage_getD
  simdMontMul8h lane16_simdMontMul8h neonBarrettReducePoly16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  simdBarrett8h lane16_simdBarrett8h invNttLayer2VecPair lane16_invNttLayer2VecPair
  invNttLayer4VecPair lane16_invNttLayer4VecPair vecDotNtt_canonical neonPolyInvNttFromMontInv16 neonPolyInvNttFromMontInv16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (simdZip1_2d simdZip2_2d simdIns64 lane64_simdZip1_2d lane64_simdZip2_2d)

/-! ## 1. Pure Stepper Lemmas (`reaches_of_entails`, `ldp q`/`stp q` Two-Slot, GPR Moves) -/

theorem reaches_of_entails {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hr : Reaches onExit pc P' post) (h : P ⊢ P') : Reaches onExit pc P post :=
  Reaches.mono_pre h hr

theorem bv64_add_add (b c1 c2 cSum : BitVec 64) (h : c1 + c2 = cSum) :
    (b + c1) + c2 = b + cSum := by
  subst h; exact BitVec.add_assoc b c1 c2

private theorem trunc32_zext64_16 (x : BitVec 16) :
    (x.zeroExtend 64).truncate 32 = x.zeroExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]

theorem evalPure_movz32_shift0 (pc : BitVec 64) (rd : Reg) (imm16 : BitVec 16)
    (rb : MachineRegs) (_hrd : rd ≠ .sp) :
    AtomSep.evalPureInstr? pc (.moveWide .W32 .MOVZ rd imm16 0) rb =
      some (pc + 4#64, rb.writeReg32 rd (imm16.zeroExtend 32)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
    AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg32]
  simp only [BitVec.shiftLeft_zero, trunc32_zext64_16]

theorem evalPure_movReg64 (pc : BitVec 64) (rd rm : Reg) (rb : MachineRegs)
    (_hrd : rd ≠ .sp) (_hrm : rm ≠ .sp) :
    AtomSep.evalPureInstr? pc (.logicalShift .W64 .ORR rd .xzr rm .LSL 0) rb =
      some (pc + 4#64, rb.writeReg64 rd (rb.readReg64 rm)) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure, AtomSep.evalLogicalPure,
    AtomSep.applyOptPState, Arm64.shiftVal, Arm64.shift64, AtomSep.MachineRegs.readReg,
    AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.writeReg]
  simp only [Nat.zero_mod, BitVec.shiftLeft_zero, BitVec.zero_or, Bool.false_eq_true, ↓reduceIte]

theorem evalMemReadAddr_ldpQ128_addr (pc : BitVec 64) (vt1 vt2 : VReg) (base : Reg)
    (imm addr : BitVec 64) (rb : MachineRegs) (haddr : rb.readReg64 base + imm = addr) :
    AtomSep.evalMemReadAddr? pc (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)) rb =
      some (addr, 32) := by
  subst haddr; rfl

theorem evalMemReadFinish_ldpQ128_pair (pc : BitVec 64) (vt1 vt2 : VReg) (base : Reg)
    (imm : BitVec 64) (rb : MachineRegs) (v1 v2 : BitVec 128) :
    AtomSep.evalMemReadFinish? pc (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)) rb
      (leBytes128 v1 ++ leBytes128 v2) =
      some (pc + 4#64, (rb.writeVReg128 vt1 v1).writeVReg128 vt2 v2) := by
  dsimp only [AtomSep.evalMemReadFinish?, AtomSep.decodeSimdSizedPure, Arm64.SimdMemSize.bytes,
    AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure]
  rw [AtomSep.word128OfBytesLE_append_leBytes128_zero,
      AtomSep.word128OfBytesLE_append_leBytes128_sixteen, AtomSep.word128OfBytesLE_leBytes128]

theorem evalMemWrite_stpQ128_addr (pc : BitVec 64) (vt1 vt2 : VReg) (base : Reg)
    (imm addr : BitVec 64) (rb : MachineRegs) (v1 v2 : BitVec 128)
    (haddr : rb.readReg64 base + imm = addr)
    (hv1 : rb.readVReg128 vt1 = v1) (hv2 : rb.readVReg128 vt2 = v2) :
    AtomSep.evalMemWrite? pc (.stpSimd .Q128 vt1 vt2 (.Offset base imm)) rb =
      some (addr, leBytes128 v1 ++ leBytes128 v2, pc + 4#64, rb) := by
  subst haddr hv1 hv2; rfl

theorem ptsTo_two16_eq (addr1 addr2 : BitVec 64) (dq : Dfrac) (v1 v2 : BitVec 128)
    (ha2 : addr1 + 16#64 = addr2) :
    (ptsTo addr1 dq (leBytes128 v1) ∗ ptsTo addr2 dq (leBytes128 v2)) =
      ptsTo addr1 dq (leBytes128 v1 ++ leBytes128 v2) := by
  subst ha2
  rw [AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes128, AtomSep.length_leBytes128]; decide),
      AtomSep.length_leBytes128]

theorem step_atom_ldpQ128_two16 {onExit : ProcessOutcome → Prop} {ctx R : SepProp} [AtomSep.SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {vt1 vt2 : VReg} {base : Reg} {imm addr1 addr2 : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {v1 v2 : BitVec 128} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ atom.bytes.length)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)))
    (hnorel : relocSiteAt atom.relocs off = none := by rfl)
    (hsp : AtomSep.checkMemSPAligned (.ldpSimd .Q128 vt1 vt2 (.Offset base imm)) rb = true)
    (ha1 : rb.readReg64 base + imm = addr1) (ha2 : addr1 + 16#64 = addr2)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn ((rb.writeVReg128 vt1 v1).writeVReg128 vt2 v2) ∗
        ptsTo addr1 dq (leBytes128 v1) ∗ ptsTo addr2 dq (leBytes128 v2) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsTo addr1 dq (leBytes128 v1) ∗ ptsTo addr2 dq (leBytes128 v2) ∗ R) post := by
  have hmerge : ∀ r : MachineRegs,
      (ctx ∗ regsOwn r ∗ ptsTo addr1 dq (leBytes128 v1) ∗ ptsTo addr2 dq (leBytes128 v2) ∗ R) =
      (ctx ∗ regsOwn r ∗ ptsTo addr1 dq (leBytes128 v1 ++ leBytes128 v2) ∗ R) := fun r => by
    rw [← AtomSep.sepConj_assoc (ptsTo addr1 _ _), ptsTo_two16_eq addr1 addr2 dq v1 v2 ha2]
  rw [hmerge rb]; rw [hmerge] at hcont
  exact AtomSep.step_atom_memRead_noReloc (hctx := hctx) (hoff_align := hoff_align) (hoff_bound := hoff_bound)
    (hnone := hnorel) (halign_atom := halign_atom) (hdec := hdec) (hsp := hsp)
    (had := evalMemReadAddr_ldpQ128_addr _ vt1 vt2 base imm addr1 rb ha1)
    (hlen := by rw [List.length_append, AtomSep.length_leBytes128, AtomSep.length_leBytes128])
    (hfin := evalMemReadFinish_ldpQ128_pair _ vt1 vt2 base imm rb v1 v2) hcont

theorem step_atom_stpQ128_two16 {onExit : ProcessOutcome → Prop} {ctx R : SepProp} [AtomSep.SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {vt1 vt2 : VReg} {base : Reg} {imm addr1 addr2 : BitVec 64}
    {rb : MachineRegs} {old1 old2 v1 v2 : BitVec 128} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hoff_align : off % 4 = 0) (hoff_bound : off + 4 ≤ atom.bytes.length)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.stpSimd .Q128 vt1 vt2 (.Offset base imm)))
    (hnorel : relocSiteAt atom.relocs off = none := by rfl)
    (hsp : AtomSep.checkMemSPAligned (.stpSimd .Q128 vt1 vt2 (.Offset base imm)) rb = true)
    (ha1 : rb.readReg64 base + imm = addr1) (ha2 : addr1 + 16#64 = addr2)
    (hv1 : rb.readVReg128 vt1 = v1) (hv2 : rb.readVReg128 vt2 = v2)
    (hcont : Reaches onExit ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64)
      (ctx ∗ regsOwn rb ∗ ptsTo addr1 .full (leBytes128 v1) ∗ ptsTo addr2 .full (leBytes128 v2) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsTo addr1 .full (leBytes128 old1) ∗ ptsTo addr2 .full (leBytes128 old2) ∗ R) post := by
  have hmerge : ∀ a b : BitVec 128,
      (ctx ∗ regsOwn rb ∗ ptsTo addr1 .full (leBytes128 a) ∗ ptsTo addr2 .full (leBytes128 b) ∗ R) =
      (ctx ∗ regsOwn rb ∗ ptsTo addr1 .full (leBytes128 a ++ leBytes128 b) ∗ R) := by
    intro a b
    rw [← AtomSep.sepConj_assoc (ptsTo addr1 _ _), ptsTo_two16_eq addr1 addr2 .full a b ha2]
  rw [hmerge old1 old2]; rw [hmerge v1 v2] at hcont
  exact AtomSep.step_atom_memWrite_ptsTo_noReloc (hctx := hctx) (hoff_align := hoff_align)
    (hoff_bound := hoff_bound) (hnone := hnorel) (halign_atom := halign_atom) (hdec := hdec)
    (hsp := hsp)
    (heval := evalMemWrite_stpQ128_addr _ vt1 vt2 base imm addr1 rb v1 v2 ha1 hv1 hv2)
    (hlen := by simp only [List.length_append, AtomSep.length_leBytes128]) hcont

/-! ## 2. Sub-Atom Slices, Relocated `.rodata` Loads (`+0x601c`, `+0x6090`), & `zetaAtom` Words -/

@[expose] def p4L1PreBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x6010 0x0c

@[expose] def p4L1BodyBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x6020 0x70

@[expose] def p4L2BodyBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x6094 0x54

@[expose] def p4Inv37Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x60e8 0x15c0

@[expose] def p4PostBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x76a8 0x9c

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private def p4Lo12WindowBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x601c 0x78

private theorem p4Lo12Window_eq :
    (encapsulate1SerializedAtom.bytes.drop 0x601c).take 0x78 = p4Lo12WindowBytes :=
  (fast_slice_eq (xs := encapsulate1SerializedAtom.bytes) (sub := p4Lo12WindowBytes)
    (start := 0x601c) (len := 0x78) rfl rfl).symm

private theorem lo12_word32_eq {sub : Nat} (hsub : sub + 4 ≤ 0x78 := by decide) :
    word32OfBytesLE encapsulate1SerializedAtom.bytes (0x601c + sub) =
      word32OfBytesLE p4Lo12WindowBytes sub := by
  have hget : ∀ k, k < 0x78 →
      encapsulate1SerializedAtom.bytes.getD (0x601c + k) 0#8 = p4Lo12WindowBytes.getD k 0#8 := by
    intro k hk; rw [← p4Lo12Window_eq]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk, List.getElem?_drop]
  dsimp only [word32OfBytesLE]
  rw [show 0x601c + sub + 3 = 0x601c + (sub + 3) by omega,
      show 0x601c + sub + 2 = 0x601c + (sub + 2) by omega,
      show 0x601c + sub + 1 = 0x601c + (sub + 1) by omega,
      hget (sub + 3) (by omega), hget (sub + 2) (by omega),
      hget (sub + 1) (by omega), hget sub (by omega)]

theorem ctx_p4L1Pre (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (Ntt768SimdBase.subAtom 10 p4L1PreBytes)
      (Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6010#64)) :=
  (ctx_ser pl).trans <| Ntt768SimdBase.codeAtomLoaded_subslice_noRelocs
    (atom := encapsulate1SerializedAtom) (idx := 10) (bs := p4L1PreBytes) (start := 0x6010) (len := 0x0c)
    (fast_slice_eq rfl rfl) (by decide) (by decide) ser_align4 (Nat.le_trans (by decide) ser_bytes_len_ge) (by decide)

theorem ctx_p4L1Body (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (Ntt768SimdBase.subAtom 11 p4L1BodyBytes)
      (Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64)) :=
  (ctx_ser pl).trans <| Ntt768SimdBase.codeAtomLoaded_subslice_noRelocs
    (atom := encapsulate1SerializedAtom) (idx := 11) (bs := p4L1BodyBytes) (start := 0x6020) (len := 0x70)
    (fast_slice_eq rfl rfl) (by decide) (by decide) ser_align4 (Nat.le_trans (by decide) ser_bytes_len_ge) (by decide)

theorem ctx_p4L2Body (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (Ntt768SimdBase.subAtom 12 p4L2BodyBytes)
      (Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x6094#64)) :=
  (ctx_ser pl).trans <| Ntt768SimdBase.codeAtomLoaded_subslice_noRelocs
    (atom := encapsulate1SerializedAtom) (idx := 12) (bs := p4L2BodyBytes) (start := 0x6094) (len := 0x54)
    (fast_slice_eq rfl rfl) (by decide) (by decide) ser_align4 (Nat.le_trans (by decide) ser_bytes_len_ge) (by decide)

theorem ctx_p4Inv37 (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (Ntt768SimdBase.subAtom 13 p4Inv37Bytes)
      (Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x60e8#64)) :=
  (ctx_ser pl).trans <| Ntt768SimdBase.codeAtomLoaded_subslice_noRelocs
    (atom := encapsulate1SerializedAtom) (idx := 13) (bs := p4Inv37Bytes) (start := 0x60e8) (len := 0x15c0)
    (fast_slice_eq rfl rfl) (by decide) (by decide) ser_align4 (Nat.le_trans (by decide) ser_bytes_len_ge) (by decide)

theorem ctx_p4Post (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢ CodeAtomLoaded (Ntt768SimdBase.subAtom 14 p4PostBytes)
      (Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x76a8#64)) :=
  (ctx_ser pl).trans <| Ntt768SimdBase.codeAtomLoaded_subslice_noRelocs
    (atom := encapsulate1SerializedAtom) (idx := 14) (bs := p4PostBytes) (start := 0x76a8) (len := 0x9c)
    (fast_slice_eq rfl rfl) (by decide) (by decide) ser_align4 (Nat.le_trans (by decide) ser_bytes_len_ge) (by decide)

@[expose] def cst1b0Val : BitVec 128 := 0x01000100050405040302030207060706#128
@[expose] def cst1c0Val : BitVec 128 := 0x01000100010001000302030203020302#128

private theorem pageOf_add_lo12 (a : BitVec 64) : pageOf a + (a &&& 0xfff#64) = a :=
  AtomSep.pageOf_add_lo12Mask a

theorem step_ldr_cst1b0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx0 : rb.x0 = pageOf (pl.atomAddr libcrux_ml_kem_cst16_off1b0Atom.id))
    (hcont : Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x6020#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (rb.writeVReg128 3#5 cst1b0Val) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x601c#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hro : Encaps1LoadedCtx pl ⊢
      ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off1b0Atom.id) .discarded (leBytes128 cst1b0Val) :=
    ((ctx_invRo pl).trans (by unfold Encaps1Defs.Encaps1InvRoCtx; sep_frame)).trans roData_cst16_ptsTo
  have hdup : Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R ⊢
      Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off1b0Atom.id) .discarded (leBytes128 cst1b0Val) ∗ R :=
    (AtomSep.sepConj_mono (dup_ctx_roData hro) (.refl _)).trans (by sep_perm)
  refine Reaches.mono_pre hdup ?_
  have hw : word32OfBytesLE encapsulate1SerializedAtom.bytes 0x601c = 0x3dc00003#32 := lo12_word32_eq (sub := 0)
  have hrel : relocSiteAt encapsulate1SerializedAtom.relocs 0x601c =
      some { offset := 0x601c, kind := .ldst128Lo12, target := .atom libcrux_ml_kem_cst16_off1b0Atom.id 0, addend := 0 } := by decide
  refine AtomSep.step_atom_ldstLo12_memRead (ctx_ser pl) hrel rfl ser_align4
    (inst := .ldrSimd .Q128 3#5 (.Offset .x0 (pl.resolveTarget (.atom libcrux_ml_kem_cst16_off1b0Atom.id 0) 0 &&& 0xfff#64)))
    (by rw [hw]; rfl) rfl
    (Ntt768SimdMoves.evalMemReadAddr_ldrQ128_addr _ 3#5 .x0 _ _ rb
      (by change rb.x0 + _ = _; dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hx0, pageOf_add_lo12]))
    (AtomSep.length_leBytes128 cst1b0Val)
    (Ntt768SimdMoves.evalMemReadFinish_ldrQ128_leBytes128 _ 3#5 .x0 _ rb cst1b0Val) ?_
  rw [BitVec.add_assoc]; dsimp only [BitVec.reduceAdd]
  exact Reaches.mono_pre (by sep_frame) hcont

theorem step_ldr_cst1c0 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hx2 : rb.x2 = pageOf (pl.atomAddr libcrux_ml_kem_cst16_off1c0Atom.id))
    (hcont : Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x6094#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (rb.writeVReg128 3#5 cst1c0Val) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x6090#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hro : Encaps1LoadedCtx pl ⊢
      ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off1c0Atom.id) .discarded (leBytes128 cst1c0Val) :=
    ((ctx_invRo pl).trans (by unfold Encaps1Defs.Encaps1InvRoCtx; sep_frame)).trans roData_cst16_ptsTo
  have hdup : Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R ⊢
      Encaps1LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (pl.atomAddr libcrux_ml_kem_cst16_off1c0Atom.id) .discarded (leBytes128 cst1c0Val) ∗ R :=
    (AtomSep.sepConj_mono (dup_ctx_roData hro) (.refl _)).trans (by sep_perm)
  refine Reaches.mono_pre hdup ?_
  have hw : word32OfBytesLE encapsulate1SerializedAtom.bytes 0x6090 = 0x3dc00043#32 := lo12_word32_eq (sub := 0x74)
  have hrel : relocSiteAt encapsulate1SerializedAtom.relocs 0x6090 =
      some { offset := 0x6090, kind := .ldst128Lo12, target := .atom libcrux_ml_kem_cst16_off1c0Atom.id 0, addend := 0 } := by decide
  refine AtomSep.step_atom_ldstLo12_memRead (ctx_ser pl) hrel rfl ser_align4
    (inst := .ldrSimd .Q128 3#5 (.Offset .x2 (pl.resolveTarget (.atom libcrux_ml_kem_cst16_off1c0Atom.id 0) 0 &&& 0xfff#64)))
    (by rw [hw]; rfl) rfl
    (Ntt768SimdMoves.evalMemReadAddr_ldrQ128_addr _ 3#5 .x2 _ _ rb
      (by change rb.x2 + _ = _; dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]; simp only [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hx2, pageOf_add_lo12]))
    (AtomSep.length_leBytes128 cst1c0Val)
    (Ntt768SimdMoves.evalMemReadFinish_ldrQ128_leBytes128 _ 3#5 .x2 _ rb cst1c0Val) ?_
  rw [BitVec.add_assoc]; dsimp only [BitVec.reduceAdd]
  exact Reaches.mono_pre (by sep_frame) hcont

@[expose] def zetaQuad64 (m : Nat) : BitVec 64 :=
  zetaTableAt (127 - 4 * m) ++ zetaTableAt (126 - 4 * m) ++
    zetaTableAt (125 - 4 * m) ++ zetaTableAt (124 - 4 * m)

@[expose] def zetaPair32 (m : Nat) : BitVec 32 :=
  zetaTableAt (63 - 2 * m) ++ zetaTableAt (62 - 2 * m)

private theorem zetaAtom_d64_bytes {m : Nat} (hm : m < 16) :
    (zetaAtom.bytes.drop (248 - 8 * m)).take 8 = leBytes64 (zetaQuad64 m) := by
  unfold zetaQuad64
  rw [zetaTableAt_eq_zetasTimesMontgomeryR (by omega), zetasTimesMontgomeryR_getD (by omega),
      zetaTableAt_eq_zetasTimesMontgomeryR (by omega), zetasTimesMontgomeryR_getD (by omega),
      zetaTableAt_eq_zetasTimesMontgomeryR (by omega), zetasTimesMontgomeryR_getD (by omega),
      zetaTableAt_eq_zetasTimesMontgomeryR (by omega), zetasTimesMontgomeryR_getD (by omega)]
  revert m hm; atom_decide

private theorem zetaAtom_s32_bytes {m : Nat} (hm : m < 16) :
    (zetaAtom.bytes.drop (124 - 4 * m)).take 4 = leBytes32 (zetaPair32 m) := by
  unfold zetaPair32
  rw [zetaTableAt_eq_zetasTimesMontgomeryR (by omega), zetasTimesMontgomeryR_getD (by omega),
      zetaTableAt_eq_zetasTimesMontgomeryR (by omega), zetasTimesMontgomeryR_getD (by omega)]
  revert m hm; atom_decide

theorem ctx_zeta_d64 (pl : LinkPlacement) {m : Nat} (hm : m < 16) :
    Encaps1LoadedCtx pl ⊢
      ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (248 - 8 * m)) .discarded
        (leBytes64 (zetaQuad64 m)) := by
  have hro : Encaps1LoadedCtx pl ⊢ RODataAtomLoaded zetaAtom pl :=
    (ctx_invRo pl).trans (by unfold Encaps1Defs.Encaps1InvRoCtx; sep_frame)
  have hextr := hro.trans (roDataAtomLoaded_extract_slice (atom := zetaAtom)
    (off := 248 - 8 * m) (len := 8) (by change 248 - 8 * m + 8 ≤ 256; omega) rfl (by atom_decide))
  rwa [zetaAtom_d64_bytes hm] at hextr

theorem ctx_zeta_s32 (pl : LinkPlacement) {m : Nat} (hm : m < 16) :
    Encaps1LoadedCtx pl ⊢
      ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (124 - 4 * m)) .discarded
        (leBytes32 (zetaPair32 m)) := by
  have hro : Encaps1LoadedCtx pl ⊢ RODataAtomLoaded zetaAtom pl :=
    (ctx_invRo pl).trans (by unfold Encaps1Defs.Encaps1InvRoCtx; sep_frame)
  have hextr := hro.trans (roDataAtomLoaded_extract_slice (atom := zetaAtom)
    (off := 124 - 4 * m) (len := 4) (by change 124 - 4 * m + 4 ≤ 256; omega) rfl (by atom_decide))
  rwa [zetaAtom_s32_bytes hm] at hextr

/-! ## 3. Pure Vector & Polynomial Algebra for `InvNTT` Layers 1..7 + Post-`InvNTT` Pass -/

theorem lit128_1024 : 0x04000400040004000400040004000400#128 = dup8x16 1024#16 := rfl
theorem lit128_f2ff : 0xf2fff2fff2fff2fff2fff2fff2fff2ff#128 = dup8x16 0xf2ff#16 := rfl
theorem lit128_ff33 : 0xff33ff33ff33ff33ff33ff33ff33ff33#128 = dup8x16 0xff33#16 := rfl
theorem lit128_ff7e : 0xff7eff7eff7eff7eff7eff7eff7eff7e#128 = dup8x16 0xff7e#16 := rfl
theorem lit128_00b6 : 0x00b600b600b600b600b600b600b600b6#128 = dup8x16 0x00b6#16 := rfl
theorem lit128_ff55 : 0xff55ff55ff55ff55ff55ff55ff55ff55#128 = dup8x16 0xff55#16 := rfl
theorem lit128_00ca : 0x00ca00ca00ca00ca00ca00ca00ca00ca#128 = dup8x16 0x00ca#16 := rfl

theorem trunc16_zext64_32 (x : BitVec 32) : (x.zeroExtend 64).truncate 16 = x.truncate 16 := by
  bv_omega

theorem simdAdd8h_comm (a b : BitVec 128) : simdAdd8h a b = simdAdd8h b a := by
  apply ext_lane16; intro i
  rw [lane16_simdAdd8h, lane16_simdAdd8h, BitVec.add_comm]

theorem simdTwistedMontVec_eq (v zVec : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h v (simdMul8h zVec (dup8x16 0xf301#16)))
        (dup8x16 0xd01#16)) 1) =
    simdMontMul8h v zVec := by
  apply ext_lane16; intro i
  simp only [lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h, lane16_simdMul8h,
    lane16_dup8x16, lane16_simdMontMul8h, ← BitVec.mul_assoc]
  rfl

theorem simdTwistedMontDup_eq (v : BitVec 128) {k : Nat} {zLit zTw : BitVec 16}
    (hz : zetaTableAt k = zLit) (htw : zLit * 0xf301#16 = zTw) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 zLit)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 zTw)) (dup8x16 0xd01#16)) 1) =
    simdMontMul8h v (dup8x16 (zetaTableAt k)) := by
  subst htw; rw [← hz]
  have hmul : dup8x16 (zetaTableAt k * 0xf301#16) = simdMul8h (dup8x16 (zetaTableAt k)) (dup8x16 0xf301#16) := by
    apply ext_lane16; intro i; simp only [lane16_simdMul8h, lane16_dup8x16]
  rw [hmul, simdTwistedMontVec_eq]

theorem simdTwistedMont_1441 (v : BitVec 128) :
    simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 0x5a1#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 0xd8a1#16)) (dup8x16 0xd01#16)) 1) =
    simdMontMul8h v (dup8x16 1441#16) := by
  have hmul : dup8x16 0xd8a1#16 = simdMul8h (dup8x16 0x5a1#16) (dup8x16 0xf301#16) := by
    apply ext_lane16; intro i; simp only [lane16_simdMul8h, lane16_dup8x16]; decide
  rw [hmul, simdTwistedMontVec_eq]

private theorem zetaTableAt_val (k : Nat) {v : BitVec 16} (hk : k < 128 := by decide)
    (hv : montZetaAt k = v := by decide) : zetaTableAt k = v := by
  rw [zetaTableAt_eq_zetasTimesMontgomeryR hk, zetasTimesMontgomeryR_getD hk, hv]

abbrev MontZEq (v : BitVec 128) (k : Nat) (zLit zTw : BitVec 16) : Prop :=
  simdSub8h (simdSshr8h (simdSqdmulh8h v (dup8x16 zLit)) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 zTw)) (dup8x16 0xd01#16)) 1) =
  simdMontMul8h v (dup8x16 (zetaTableAt k))

theorem montZ_1  (v : BitVec 128) : MontZEq v 1  0xfd0a#16 0x7b0a#16 := simdTwistedMontDup_eq v (zetaTableAt_val 1) rfl
theorem montZ_2  (v : BitVec 128) : MontZEq v 2  0xfe99#16 0x3999#16 := simdTwistedMontDup_eq v (zetaTableAt_val 2) rfl
theorem montZ_3  (v : BitVec 128) : MontZEq v 3  0xfa13#16 0x0313#16 := simdTwistedMontDup_eq v (zetaTableAt_val 3) rfl
theorem montZ_4  (v : BitVec 128) : MontZEq v 4  0x05d5#16 0x34d5#16 := simdTwistedMontDup_eq v (zetaTableAt_val 4) rfl
theorem montZ_5  (v : BitVec 128) : MontZEq v 5  0x058e#16 0xcf8e#16 := simdTwistedMontDup_eq v (zetaTableAt_val 5) rfl
theorem montZ_6  (v : BitVec 128) : MontZEq v 6  0x011f#16 0x6e1f#16 := simdTwistedMontDup_eq v (zetaTableAt_val 6) rfl
theorem montZ_7  (v : BitVec 128) : MontZEq v 7  0x00ca#16 0xbeca#16 := simdTwistedMontDup_eq v (zetaTableAt_val 7) rfl
theorem montZ_8  (v : BitVec 128) : MontZEq v 8  0xff55#16 0xae55#16 := simdTwistedMontDup_eq v (zetaTableAt_val 8) rfl
theorem montZ_9  (v : BitVec 128) : MontZEq v 9  0x026e#16 0x6c6e#16 := simdTwistedMontDup_eq v (zetaTableAt_val 9) rfl
theorem montZ_10 (v : BitVec 128) : MontZEq v 10 0x0629#16 0xf129#16 := simdTwistedMontDup_eq v (zetaTableAt_val 10) rfl
theorem montZ_11 (v : BitVec 128) : MontZEq v 11 0x00b6#16 0xc2b6#16 := simdTwistedMontDup_eq v (zetaTableAt_val 11) rfl
theorem montZ_12 (v : BitVec 128) : MontZEq v 12 0x03c2#16 0x29c2#16 := simdTwistedMontDup_eq v (zetaTableAt_val 12) rfl
theorem montZ_13 (v : BitVec 128) : MontZEq v 13 0xfb4e#16 0x054e#16 := simdTwistedMontDup_eq v (zetaTableAt_val 13) rfl
theorem montZ_14 (v : BitVec 128) : MontZEq v 14 0xfa3e#16 0xd43e#16 := simdTwistedMontDup_eq v (zetaTableAt_val 14) rfl
theorem montZ_15 (v : BitVec 128) : MontZEq v 15 0x05bc#16 0x79bc#16 := simdTwistedMontDup_eq v (zetaTableAt_val 15) rfl
theorem montZ_16 (v : BitVec 128) : MontZEq v 16 0x023d#16 0xe93d#16 := simdTwistedMontDup_eq v (zetaTableAt_val 16) rfl
theorem montZ_17 (v : BitVec 128) : MontZEq v 17 0xfad3#16 0x43d3#16 := simdTwistedMontDup_eq v (zetaTableAt_val 17) rfl
theorem montZ_18 (v : BitVec 128) : MontZEq v 18 0x0108#16 0x9908#16 := simdTwistedMontDup_eq v (zetaTableAt_val 18) rfl
theorem montZ_19 (v : BitVec 128) : MontZEq v 19 0x017f#16 0x8e7f#16 := simdTwistedMontDup_eq v (zetaTableAt_val 19) rfl
theorem montZ_20 (v : BitVec 128) : MontZEq v 20 0xfcc3#16 0x15c3#16 := simdTwistedMontDup_eq v (zetaTableAt_val 20) rfl
theorem montZ_21 (v : BitVec 128) : MontZEq v 21 0x05b2#16 0xfbb2#16 := simdTwistedMontDup_eq v (zetaTableAt_val 21) rfl
theorem montZ_22 (v : BitVec 128) : MontZEq v 22 0xf9be#16 0x53be#16 := simdTwistedMontDup_eq v (zetaTableAt_val 22) rfl
theorem montZ_23 (v : BitVec 128) : MontZEq v 23 0xff7e#16 0x997e#16 := simdTwistedMontDup_eq v (zetaTableAt_val 23) rfl
theorem montZ_24 (v : BitVec 128) : MontZEq v 24 0xfd57#16 0x9257#16 := simdTwistedMontDup_eq v (zetaTableAt_val 24) rfl
theorem montZ_25 (v : BitVec 128) : MontZEq v 25 0x03f9#16 0x5ef9#16 := simdTwistedMontDup_eq v (zetaTableAt_val 25) rfl
theorem montZ_26 (v : BitVec 128) : MontZEq v 26 0x02dc#16 0xd6dc#16 := simdTwistedMontDup_eq v (zetaTableAt_val 26) rfl
theorem montZ_27 (v : BitVec 128) : MontZEq v 27 0x0260#16 0x2260#16 := simdTwistedMontDup_eq v (zetaTableAt_val 27) rfl
theorem montZ_28 (v : BitVec 128) : MontZEq v 28 0xf9fa#16 0x47fa#16 := simdTwistedMontDup_eq v (zetaTableAt_val 28) rfl
theorem montZ_29 (v : BitVec 128) : MontZEq v 29 0x019b#16 0x229b#16 := simdTwistedMontDup_eq v (zetaTableAt_val 29) rfl
theorem montZ_30 (v : BitVec 128) : MontZEq v 30 0xff33#16 0x6833#16 := simdTwistedMontDup_eq v (zetaTableAt_val 30) rfl
theorem montZ_31 (v : BitVec 128) : MontZEq v 31 0xf9dd#16 0xc0dd#16 := simdTwistedMontDup_eq v (zetaTableAt_val 31) rfl

private theorem bv_append_assoc_8_8 {w : Nat} (a : BitVec w) (b c : BitVec 8) : a ++ b ++ c = a ++ (b ++ c) := by
  apply BitVec.eq_of_getLsbD_eq; intro i _
  by_cases h1 : i < 8
  · simp only [BitVec.getLsbD_append, h1, show i < 16 by omega, ↓reduceIte]
  · by_cases h2 : i < 16
    · simp only [BitVec.getLsbD_append, h1, h2, show i - 8 < 8 by omega, ↓reduceIte]
    · simp only [BitVec.getLsbD_append, h1, h2, show ¬ (i - 8 < 8) by omega, ↓reduceIte, Nat.sub_sub]

private theorem lane8_pair_eq_lane16 (vn : BitVec 128) (k : Fin 8) :
    lane8 vn ⟨2 * k.val + 1, by omega⟩ ++ lane8 vn ⟨2 * k.val, by omega⟩ = lane16 vn k := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  by_cases h : b < 8
  · simp only [lane8, lane16, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hb, h, decide_true, Bool.true_and, ↓reduceIte]; congr 1; omega
  · simp only [lane8, lane16, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hb, h, show b - 8 < 8 by omega, decide_true, Bool.true_and, ↓reduceIte]; congr 1; omega

private theorem lane8_pairs (vn : BitVec 128) :
    lane8 vn 1 ++ lane8 vn 0 = lane16 vn 0 ∧ lane8 vn 3 ++ lane8 vn 2 = lane16 vn 1 ∧
    lane8 vn 5 ++ lane8 vn 4 = lane16 vn 2 ∧ lane8 vn 7 ++ lane8 vn 6 = lane16 vn 3 :=
  ⟨lane8_pair_eq_lane16 vn 0, lane8_pair_eq_lane16 vn 1, lane8_pair_eq_lane16 vn 2, lane8_pair_eq_lane16 vn 3⟩

private theorem lane16_quad_zext (z3 z2 z1 z0 : BitVec 16) :
    let vn := (z3 ++ z2 ++ z1 ++ z0).zeroExtend 128
    lane16 vn 0 = z0 ∧ lane16 vn 1 = z1 ∧ lane16 vn 2 = z2 ∧ lane16 vn 3 = z3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [lane16, Fin.val_zero, Nat.mul_zero, Nat.zero_add, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hb, show b < 128 by omega, decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [lane16, Fin.val_one, Nat.mul_one, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hb, show 16 + b < 128 by omega, show ¬(16 + b < 16) by omega, show 16 + b - 16 < 16 by omega, decide_true, Bool.true_and, ↓reduceIte]; congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [lane16, show (2 : Fin 8).val = 2 from rfl, Nat.reduceMul, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hb, show 32 + b < 128 by omega, show ¬(32 + b < 16) by omega, show ¬(32 + b - 16 < 16) by omega, show 32 + b - 16 - 16 < 16 by omega, decide_true, Bool.true_and, ↓reduceIte]; congr 1; omega
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [lane16, show (3 : Fin 8).val = 3 from rfl, Nat.reduceMul, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hb, show 48 + b < 128 by omega, show ¬(48 + b < 16) by omega, show ¬(48 + b - 16 < 16) by omega, show ¬(48 + b - 16 - 16 < 16) by omega, decide_true, Bool.true_and, ↓reduceIte]; congr 1; omega

private theorem lane16_pair_zext (z1 z0 : BitVec 16) :
    let vn := (z1 ++ z0).zeroExtend 128
    lane16 vn 0 = z0 ∧ lane16 vn 1 = z1 := by
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [lane16, Fin.val_zero, Nat.mul_zero, Nat.zero_add, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hb, show b < 128 by omega, decide_true, Bool.true_and, ↓reduceIte]
  · apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [lane16, Fin.val_one, Nat.mul_one, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hb, show 16 + b < 128 by omega, show ¬(16 + b < 16) by omega, decide_true, Bool.true_and, ↓reduceIte]; congr 1; omega

private theorem simdTbl16b_cst1b0 (vn : BitVec 128) :
    simdTbl16b vn cst1b0Val =
      lane8 vn 1 ++ lane8 vn 0 ++ lane8 vn 1 ++ lane8 vn 0 ++ lane8 vn 5 ++ lane8 vn 4 ++ lane8 vn 5 ++ lane8 vn 4 ++
      lane8 vn 3 ++ lane8 vn 2 ++ lane8 vn 3 ++ lane8 vn 2 ++ lane8 vn 7 ++ lane8 vn 6 ++ lane8 vn 7 ++ lane8 vn 6 := rfl

private theorem simdTbl16b_cst1c0 (vn : BitVec 128) :
    simdTbl16b vn cst1c0Val =
      lane8 vn 1 ++ lane8 vn 0 ++ lane8 vn 1 ++ lane8 vn 0 ++ lane8 vn 1 ++ lane8 vn 0 ++ lane8 vn 1 ++ lane8 vn 0 ++
      lane8 vn 3 ++ lane8 vn 2 ++ lane8 vn 3 ++ lane8 vn 2 ++ lane8 vn 3 ++ lane8 vn 2 ++ lane8 vn 3 ++ lane8 vn 2 := rfl

theorem tbl_cst1b0_eq (z0 z1 z2 z3 : BitVec 16) :
    simdTbl16b ((z3 ++ z2 ++ z1 ++ z0).zeroExtend 128) cst1b0Val =
      pack8x16 (fun i => if i.val / 2 = 0 then z3 else if i.val / 2 = 1 then z1 else if i.val / 2 = 2 then z2 else z0) := by
  obtain ⟨p0, p1, p2, p3⟩ := lane8_pairs ((z3 ++ z2 ++ z1 ++ z0).zeroExtend 128)
  obtain ⟨h0, h1, h2, h3⟩ := lane16_quad_zext z3 z2 z1 z0
  rw [simdTbl16b_cst1b0,
      bv_append_assoc_8_8 (_ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _) _ _,
      bv_append_assoc_8_8 (_ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _) _ _,
      bv_append_assoc_8_8 (_ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _) _ _,
      bv_append_assoc_8_8 (_ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _) _ _,
      bv_append_assoc_8_8 (_ ++ _ ++ _ ++ _ ++ _ ++ _) _ _, bv_append_assoc_8_8 (_ ++ _ ++ _ ++ _) _ _,
      bv_append_assoc_8_8 (_ ++ _) _ _, p0, p1, p2, p3, h0, h1, h2, h3]; rfl

theorem tbl_cst1c0_eq (z0 z1 : BitVec 16) :
    simdTbl16b ((z1 ++ z0).zeroExtend 128) cst1c0Val =
      pack8x16 (fun i => if i.val < 4 then z1 else z0) := by
  obtain ⟨p0, p1, _, _⟩ := lane8_pairs ((z1 ++ z0).zeroExtend 128)
  obtain ⟨h0, h1⟩ := lane16_pair_zext z1 z0
  rw [simdTbl16b_cst1c0,
      bv_append_assoc_8_8 (_ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _) _ _,
      bv_append_assoc_8_8 (_ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _) _ _,
      bv_append_assoc_8_8 (_ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _) _ _,
      bv_append_assoc_8_8 (_ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _ ++ _) _ _,
      bv_append_assoc_8_8 (_ ++ _ ++ _ ++ _ ++ _ ++ _) _ _, bv_append_assoc_8_8 (_ ++ _ ++ _ ++ _) _ _,
      bv_append_assoc_8_8 (_ ++ _) _ _, p0, p1, h0, h1]; rfl

theorem zip1_2d_eq_pack (vLo vHi : BitVec 128) :
    simdZip1_2d vLo vHi = pack2x64 (fun c => if c.val = 0 then lane64 vLo 0 else lane64 vHi 0) :=
  rfl

theorem zip2_2d_eq_pack (vLo vHi : BitVec 128) :
    simdZip2_2d vLo vHi = pack2x64 (fun c => if c.val = 0 then lane64 vLo 1 else lane64 vHi 1) :=
  rfl

theorem ins64_1_0_eq_pack (a b : BitVec 128) :
    simdIns64 a 1 (lane64 b 0) =
      pack2x64 (fun c => if c.val = 0 then lane64 a 0 else lane64 b 0) := by
  dsimp only [simdIns64, pack2x64]; rfl

private theorem neonInvNttStage16_fold (len kInit : Nat) (bf : Bool) (p : Poly16) :
    neonInvNttStage16 len kInit bf p =
      (butterflyStage len (fun blk a b =>
        let sum := a + b
        (if bf then neonBarrettReduce16 sum else sum,
         neonMontgomeryMul16 (b - a) (zetasTimesMontgomeryR.getD (kInit - blk) 0#16))) 0#16 p,
       kInit - 256 / (2 * len)) := by
  unfold neonInvNttStage16 butterflyStage
  exact Prod.ext
    (congrArg Prod.fst (foldl_range_stepK (256 / (2 * len))
      (fun cur k blk => (List.range len).foldl (fun arr off =>
        let j := blk * 2 * len + off; let a := arr.getD j 0#16; let b := arr.getD (j + len) 0#16
        let sum := a + b
        (arr.set! j (if bf then neonBarrettReduce16 sum else sum)).set! (j + len)
          (neonMontgomeryMul16 (b - a) (zetasTimesMontgomeryR.getD k 0#16))) cur)
      (· - 1) (kInit - ·) kInit (Nat.sub_zero kInit) (fun b => Nat.sub_sub kInit b 1) p))
    (congrArg Prod.snd (foldl_range_stepK (256 / (2 * len))
      (fun cur k blk => (List.range len).foldl (fun arr off =>
        let j := blk * 2 * len + off; let a := arr.getD j 0#16; let b := arr.getD (j + len) 0#16
        let sum := a + b
        (arr.set! j (if bf then neonBarrettReduce16 sum else sum)).set! (j + len)
          (neonMontgomeryMul16 (b - a) (zetasTimesMontgomeryR.getD k 0#16))) cur)
      (· - 1) (kInit - ·) kInit (Nat.sub_zero kInit) (fun b => Nat.sub_sub kInit b 1) p))

theorem neonInvNttStage16_eq_butterfly (len kInit : Nat) (barrettFirst : Bool) (p : Poly16) :
    (neonInvNttStage16 len kInit barrettFirst p).1 =
      butterflyStage len (fun blk a b =>
        let sum := a + b
        (if barrettFirst then neonBarrettReduce16 sum else sum,
         neonMontgomeryMul16 (b - a) (zetasTimesMontgomeryR.getD (kInit - blk) 0#16))) 0#16 p :=
  congrArg Prod.fst (neonInvNttStage16_fold len kInit barrettFirst p)

theorem neonInvNttStage16_snd (len kInit : Nat) (barrettFirst : Bool) (p : Poly16) :
    (neonInvNttStage16 len kInit barrettFirst p).2 = kInit - 256 / (2 * len) :=
  congrArg Prod.snd (neonInvNttStage16_fold len kInit barrettFirst p)

theorem neonInvNttStage16_size (len kInit : Nat) (bf : Bool) {p : Poly16}
    (hp : p.size = 256) (hlen : 0 < len) (hdiv : 2 * len ∣ 256) :
    (neonInvNttStage16 len kInit bf p).1.size = 256 := by
  rw [neonInvNttStage16_eq_butterfly]; exact butterflyStage_size _ 0#16 hp hlen hdiv

theorem invNttLayer2VecPair_eq_polyVec128 {p : Poly16} (hp : p.size = 256) {m : Nat} (hm : m < 16) :
    invNttLayer2VecPair (PolyVec128 p ⟨2 * m, by omega⟩) (PolyVec128 p ⟨2 * m + 1, by omega⟩) (127 - 4 * m) =
    (PolyVec128 (neonInvNttStage16 2 127 true p).1 ⟨2 * m, by omega⟩,
     PolyVec128 (neonInvNttStage16 2 127 true p).1 ⟨2 * m + 1, by omega⟩) := by
  have hk3 : 3 ≤ 127 - 4 * m := by omega
  have hk128 : 127 - 4 * m < 128 := by omega
  apply Prod.ext <;> (apply ext_lane16; intro i; dsimp only)
  · rw [lane16_polyVec128, (lane16_invNttLayer2VecPair hk3 hk128 _ _ i).1, neonInvNttStage16_eq_butterfly,
        butterflyStage_getD (len := 2) _ 0#16 hp (by decide) ⟨64, rfl⟩ (by have := i.isLt; omega)]
    have hi := i.isLt
    dsimp only [Nat.reduceMul]
    rw [show (8 * (2 * m) + i.val) % 4 = i.val % 4 by omega,
        show 127 - (8 * (2 * m) + i.val) / 4 = 127 - 4 * m - i.val / 4 by omega]
    by_cases hlt : i.val % 4 < 2
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128]; congr 1
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128]
      congr 2; rw [show 8 * (2 * m) + i.val - 2 = 8 * (2 * m) + (i.val - 2) by omega]
  · rw [lane16_polyVec128, (lane16_invNttLayer2VecPair hk3 hk128 _ _ i).2, neonInvNttStage16_eq_butterfly,
        butterflyStage_getD (len := 2) _ 0#16 hp (by decide) ⟨64, rfl⟩ (by have := i.isLt; omega)]
    have hi := i.isLt
    dsimp only [Nat.reduceMul]
    rw [show (8 * (2 * m + 1) + i.val) % 4 = i.val % 4 by omega,
        show 127 - (8 * (2 * m + 1) + i.val) / 4 = 127 - 4 * m - (2 + i.val / 4) by omega]
    by_cases hlt : i.val % 4 < 2
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128]; congr 1
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128]
      congr 2; rw [show 8 * (2 * m + 1) + i.val - 2 = 8 * (2 * m + 1) + (i.val - 2) by omega]

theorem invNttLayer4VecPair_eq_polyVec128 {p : Poly16} (hp : p.size = 256) {m : Nat} (hm : m < 16) :
    invNttLayer4VecPair (PolyVec128 p ⟨2 * m, by omega⟩) (PolyVec128 p ⟨2 * m + 1, by omega⟩) (63 - 2 * m) =
    (PolyVec128 (neonInvNttStage16 4 63 false p).1 ⟨2 * m, by omega⟩,
     PolyVec128 (neonInvNttStage16 4 63 false p).1 ⟨2 * m + 1, by omega⟩) := by
  have hk1 : 1 ≤ 63 - 2 * m := by omega
  have hk128 : 63 - 2 * m < 128 := by omega
  apply Prod.ext <;> (apply ext_lane16; intro i; dsimp only)
  · rw [lane16_polyVec128, (lane16_invNttLayer4VecPair hk1 hk128 _ _ i).1, neonInvNttStage16_eq_butterfly,
        butterflyStage_getD (len := 4) _ 0#16 hp (by decide) ⟨32, rfl⟩ (by have := i.isLt; omega)]
    have hi := i.isLt
    dsimp only [Nat.reduceMul]
    rw [show (8 * (2 * m) + i.val) % 8 = i.val by omega, show 63 - (8 * (2 * m) + i.val) / 8 = 63 - 2 * m by omega]
    by_cases hlt : i.val < 4
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, lane16_polyVec128]; congr 1
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128]
      congr 2; rw [show 8 * (2 * m) + i.val - 4 = 8 * (2 * m) + (i.val - 4) by omega]
  · rw [lane16_polyVec128, (lane16_invNttLayer4VecPair hk1 hk128 _ _ i).2, neonInvNttStage16_eq_butterfly,
        butterflyStage_getD (len := 4) _ 0#16 hp (by decide) ⟨32, rfl⟩ (by have := i.isLt; omega)]
    have hi := i.isLt
    dsimp only [Nat.reduceMul]
    rw [show (8 * (2 * m + 1) + i.val) % 8 = i.val by omega, show 63 - (8 * (2 * m + 1) + i.val) / 8 = 63 - 2 * m - 1 by omega]
    by_cases hlt : i.val < 4
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, lane16_polyVec128]; congr 1
    · simp only [hlt, ↓reduceDIte, ↓reduceIte, lane16_polyVec128]
      congr 2; rw [show 8 * (2 * m + 1) + i.val - 4 = 8 * (2 * m + 1) + (i.val - 4) by omega]

/-- Whole-vector hardware stage (`vlen ∈ {1, 2, 4, 8, 16}`, `len = 8 * vlen`) matching the exact
compiler instruction operand order (`revAdd = false` at `vlen = 1`, `revAdd = true` at `2..16`). -/
@[expose] def hwStage8h (vlen kInit : Nat) (bf revAdd : Bool) (vecs : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun idx =>
    let k := kInit - idx.val / (2 * vlen)
    if idx.val % (2 * vlen) < vlen then
      let va := vecs idx; let vb := vecs ⟨(idx.val + vlen) % 32, Nat.mod_lt _ (by decide)⟩
      let s := if revAdd then simdAdd8h vb va else simdAdd8h va vb
      if bf then simdBarrett8h s else s
    else
      simdMontMul8h (simdSub8h (vecs idx) (vecs ⟨(idx.val - vlen) % 32, Nat.mod_lt _ (by decide)⟩)) (dup8x16 (zetaTableAt k))

@[expose] def vecBarrett (vecs : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 := fun idx => simdBarrett8h (vecs idx)

@[expose] def hwStages3_7 (vecs : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  vecBarrett (hwStage8h 16 1 true true (hwStage8h 8 3 true true (hwStage8h 4 7 true true
    (hwStage8h 2 15 true true (hwStage8h 1 31 false false vecs)))))

theorem hwStage8h_eq_polyVec128 {vlen kInit : Nat} {bf revAdd : Bool} {p : Poly16}
    (hp : p.size = 256) (hvlen : 0 < vlen) (hdiv : 2 * vlen ∣ 32) (hk : kInit < 128) :
    hwStage8h vlen kInit bf revAdd (PolyVec128 p) = PolyVec128 (neonInvNttStage16 (8 * vlen) kInit bf p).1 := by
  have hv : vlen = 1 ∨ vlen = 2 ∨ vlen = 4 ∨ vlen = 8 ∨ vlen = 16 := by
    have hle32 : 2 * vlen ≤ 32 := Nat.le_of_dvd (by decide) hdiv
    have hrem : 32 % (2 * vlen) = 0 := Nat.mod_eq_zero_of_dvd hdiv
    rcases (by omega : vlen = 1 ∨ vlen = 2 ∨ vlen = 3 ∨ vlen = 4 ∨ vlen = 5 ∨ vlen = 6 ∨ vlen = 7 ∨ vlen = 8 ∨
      vlen = 9 ∨ vlen = 10 ∨ vlen = 11 ∨ vlen = 12 ∨ vlen = 13 ∨ vlen = 14 ∨ vlen = 15 ∨ vlen = 16) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hdiv256 : 2 * (8 * vlen) ∣ 256 := by rcases hv with rfl | rfl | rfl | rfl | rfl <;> decide
  funext idx; apply ext_lane16; intro i
  have hi := i.isLt; have hidx := idx.isLt
  rw [lane16_polyVec128, neonInvNttStage16_eq_butterfly,
      butterflyStage_getD (len := 8 * vlen) _ 0#16 hp (by omega) hdiv256 (by omega)]
  dsimp only [hwStage8h]
  have hblk : (8 * idx.val + i.val) / (2 * (8 * vlen)) = idx.val / (2 * vlen) := by rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
  have hhalf_iff : ((8 * idx.val + i.val) % (2 * (8 * vlen)) < 8 * vlen) ↔ (idx.val % (2 * vlen) < vlen) := by
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
  rw [hblk]
  by_cases hhalf : idx.val % (2 * vlen) < vlen
  · have hh256 : (8 * idx.val + i.val) % (2 * (8 * vlen)) < 8 * vlen := hhalf_iff.mpr hhalf
    have hadd_lt : idx.val + vlen < 32 := by rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
    simp only [hhalf, hh256, ↓reduceIte, Nat.mod_eq_of_lt hadd_lt]
    have hsum_lane : ∀ s : BitVec 128,
        (s = if revAdd then simdAdd8h (PolyVec128 p ⟨idx.val + vlen, hadd_lt⟩) (PolyVec128 p idx)
             else simdAdd8h (PolyVec128 p idx) (PolyVec128 p ⟨idx.val + vlen, hadd_lt⟩)) →
        lane16 s i = p.getD (8 * idx.val + i.val) 0#16 + p.getD (8 * idx.val + i.val + 8 * vlen) 0#16 := by
      intro s hs; subst hs
      cases revAdd <;> simp only [↓reduceIte, Bool.false_eq_true, lane16_simdAdd8h, lane16_polyVec128]
      · rw [show 8 * (idx.val + vlen) + i.val = 8 * idx.val + i.val + 8 * vlen by omega]
      · rw [BitVec.add_comm, show 8 * (idx.val + vlen) + i.val = 8 * idx.val + i.val + 8 * vlen by omega]
    cases bf <;> simp only [↓reduceIte, Bool.false_eq_true, lane16_simdBarrett8h]
    · exact hsum_lane _ rfl
    · exact congrArg neonBarrettReduce16 (hsum_lane _ rfl)
  · have hh256 : ¬ ((8 * idx.val + i.val) % (2 * (8 * vlen)) < 8 * vlen) := fun h => hhalf (hhalf_iff.mp h)
    have hge : vlen ≤ idx.val := by have := Nat.div_add_mod idx.val (2 * vlen); omega
    simp only [hhalf, hh256, ↓reduceIte, Nat.mod_eq_of_lt (by omega : idx.val - vlen < 32), lane16_simdMontMul8h,
      lane16_simdSub8h, lane16_dup8x16, lane16_polyVec128, zetaTableAt_eq_zetasTimesMontgomeryR (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk)]
    congr 2; rw [show 8 * (idx.val - vlen) + i.val = 8 * idx.val + i.val - 8 * vlen by omega]

theorem vecBarrett_eq_polyVec128 {p : Poly16} (hp : p.size = 256) :
    vecBarrett (PolyVec128 p) = PolyVec128 (p.map neonBarrettReduce16) := by
  funext idx; apply ext_lane16; intro i
  rw [vecBarrett, lane16_simdBarrett8h, lane16_polyVec128, lane16_polyVec128]
  have hlt : 8 * idx.val + i.val < 256 := by have := idx.isLt; have := i.isLt; omega
  simp [Array.getD, hp, hlt]

theorem hwStages3_7_eq_polyVec128 {dot : Poly16} (hdot : dot.size = 256) :
    let p1 := (neonInvNttStage16 2 127 true dot).1
    let p2 := (neonInvNttStage16 4 63 false p1).1
    hwStages3_7 (PolyVec128 p2) = PolyVec128 (neonInvNttMontgomery16 dot) := by
  dsimp only [hwStages3_7]; unfold neonInvNttMontgomery16
  have hk1 := neonInvNttStage16_snd 2 127 true dot
  have hs1 := neonInvNttStage16_size 2 127 true hdot (by decide) ⟨64, rfl⟩
  rcases e1 : neonInvNttStage16 2 127 true dot with ⟨p1, k1⟩; rw [e1] at hk1 hs1; dsimp only at hk1 hs1 ⊢
  subst hk1; dsimp only [Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul]
  have hk2 := neonInvNttStage16_snd 4 63 false p1
  have hs2 := neonInvNttStage16_size 4 63 false hs1 (by decide) ⟨32, rfl⟩
  rcases e2 : neonInvNttStage16 4 63 false p1 with ⟨p2, k2⟩; rw [e2] at hk2 hs2; dsimp only at hk2 hs2 ⊢
  subst hk2; dsimp only [Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul]
  rw [hwStage8h_eq_polyVec128 hs2 (by decide) (by decide) (by decide)]
  have hk3 := neonInvNttStage16_snd 8 31 false p2
  have hs3 := neonInvNttStage16_size 8 31 false hs2 (by decide) ⟨16, rfl⟩
  rcases e3 : neonInvNttStage16 8 31 false p2 with ⟨p3, k3⟩; rw [e3] at hk3 hs3; dsimp only at hk3 hs3 ⊢
  subst hk3; dsimp only [Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul]
  rw [hwStage8h_eq_polyVec128 hs3 (by decide) (by decide) (by decide)]
  have hk4 := neonInvNttStage16_snd 16 15 true p3
  have hs4 := neonInvNttStage16_size 16 15 true hs3 (by decide) ⟨8, rfl⟩
  rcases e4 : neonInvNttStage16 16 15 true p3 with ⟨p4, k4⟩; rw [e4] at hk4 hs4; dsimp only at hk4 hs4 ⊢
  subst hk4; dsimp only [Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul]
  rw [hwStage8h_eq_polyVec128 hs4 (by decide) (by decide) (by decide)]
  have hk5 := neonInvNttStage16_snd 32 7 true p4
  have hs5 := neonInvNttStage16_size 32 7 true hs4 (by decide) ⟨4, rfl⟩
  rcases e5 : neonInvNttStage16 32 7 true p4 with ⟨p5, k5⟩; rw [e5] at hk5 hs5; dsimp only at hk5 hs5 ⊢
  subst hk5; dsimp only [Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul]
  rw [hwStage8h_eq_polyVec128 hs5 (by decide) (by decide) (by decide)]
  have hk6 := neonInvNttStage16_snd 64 3 true p5
  have hs6 := neonInvNttStage16_size 64 3 true hs5 (by decide) ⟨2, rfl⟩
  rcases e6 : neonInvNttStage16 64 3 true p5 with ⟨p6, k6⟩; rw [e6] at hk6 hs6; dsimp only at hk6 hs6 ⊢
  subst hk6; dsimp only [Nat.reduceSub, Nat.reduceDiv, Nat.reduceMul]
  rw [hwStage8h_eq_polyVec128 hs6 (by decide) (by decide) (by decide)]
  have hs7 := neonInvNttStage16_size 128 1 true hs6 (by decide) ⟨1, rfl⟩
  rcases e7 : neonInvNttStage16 128 1 true p6 with ⟨p7, k7⟩; rw [e7] at hs7; dsimp only at hs7 ⊢
  exact vecBarrett_eq_polyVec128 hs7

@[expose] def invNttNormOut16 (dot e : Poly16) : Poly16 :=
  (polyAdd16 (neonPolyInvNttFromMontInv16 dot) e).map neonBarrettReduce16

theorem postInvNtt_vec_eq {dot e : Poly16} (hdot : dot.size = 256) (k : Fin 32) :
    simdBarrett8h (simdAdd8h (PolyVec128 e k)
      (simdMontMul8h (PolyVec128 (neonInvNttMontgomery16 dot) k) (dup8x16 1441#16))) =
    PolyVec128 (invNttNormOut16 dot e) k := by
  have hinv_sz : (neonInvNttMontgomery16 dot).size = 256 := by
    unfold neonInvNttMontgomery16
    have s1 := neonInvNttStage16_size 2 127 true hdot (by decide) ⟨64, rfl⟩
    rcases e1 : neonInvNttStage16 2 127 true dot with ⟨p1, k1⟩; rw [e1] at s1; dsimp only at s1 ⊢
    have s2 := neonInvNttStage16_size 4 k1 false s1 (by decide) ⟨32, rfl⟩
    rcases e2 : neonInvNttStage16 4 k1 false p1 with ⟨p2, k2⟩; rw [e2] at s2; dsimp only at s2 ⊢
    have s3 := neonInvNttStage16_size 8 k2 false s2 (by decide) ⟨16, rfl⟩
    rcases e3 : neonInvNttStage16 8 k2 false p2 with ⟨p3, k3⟩; rw [e3] at s3; dsimp only at s3 ⊢
    have s4 := neonInvNttStage16_size 16 k3 true s3 (by decide) ⟨8, rfl⟩
    rcases e4 : neonInvNttStage16 16 k3 true p3 with ⟨p4, k4⟩; rw [e4] at s4; dsimp only at s4 ⊢
    have s5 := neonInvNttStage16_size 32 k4 true s4 (by decide) ⟨4, rfl⟩
    rcases e5 : neonInvNttStage16 32 k4 true p4 with ⟨p5, k5⟩; rw [e5] at s5; dsimp only at s5 ⊢
    have s6 := neonInvNttStage16_size 64 k5 true s5 (by decide) ⟨2, rfl⟩
    rcases e6 : neonInvNttStage16 64 k5 true p5 with ⟨p6, k6⟩; rw [e6] at s6; dsimp only at s6 ⊢
    have s7 := neonInvNttStage16_size 128 k6 true s6 (by decide) ⟨1, rfl⟩
    rcases e7 : neonInvNttStage16 128 k6 true p6 with ⟨p7, k7⟩; rw [e7] at s7; dsimp only; rw [Array.size_map]; exact s7
  apply ext_lane16; intro i
  have hlt : 8 * k.val + i.val < 256 := by have := k.isLt; have := i.isLt; omega
  rw [lane16_simdBarrett8h, lane16_simdAdd8h, lane16_simdMontMul8h, lane16_dup8x16,
      lane16_polyVec128, lane16_polyVec128, lane16_polyVec128]
  unfold invNttNormOut16 neonPolyInvNttFromMontInv16
  have hadd_sz : (polyAdd16 ((neonInvNttMontgomery16 dot).map
      (fun c => neonMontgomeryMul16 c 1441#16)) e).size = 256 := by simp [polyAdd16]
  have hmap1 : (((polyAdd16 ((neonInvNttMontgomery16 dot).map
      (fun c => neonMontgomeryMul16 c 1441#16)) e).map neonBarrettReduce16).getD (8 * k.val + i.val) 0#16) =
      neonBarrettReduce16 ((polyAdd16 ((neonInvNttMontgomery16 dot).map
        (fun c => neonMontgomeryMul16 c 1441#16)) e).getD (8 * k.val + i.val) 0#16) := by
    simp [Array.getD, hadd_sz, hlt]
  rw [hmap1, polyAdd16, getD_ofFn_256 _ _ _ hlt]
  dsimp only
  have hmap2 : ((neonInvNttMontgomery16 dot).map
      (fun c => neonMontgomeryMul16 c 1441#16)).getD (8 * k.val + i.val) 0#16 =
      neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD (8 * k.val + i.val) 0#16) 1441#16 := by
    simp [Array.getD, hinv_sz, hlt]
  rw [hmap2, BitVec.add_comm]

theorem invNttNormOut16_spec {dot e : Poly16} {aRow rHat : Array Poly} {fe : Poly}
    (hdot_b : PolyBounded16 6528 dot)
    (hdot_r : PolyRepresentsMontInv dot (vecDotNtt 3 aRow rHat))
    (he_b : PolyBounded16 2 e) (he_r : PolyRepresents e fe) :
    PolyBounded16 1664 (invNttNormOut16 dot e) ∧
    PolyRepresents (invNttNormOut16 dot e) (polyAdd (polyInvNtt (vecDotNtt 3 aRow rHat)) fe) := by
  obtain ⟨_, hinv_b, hinv_r⟩ := neonPolyInvNttFromMontInv16_spec
    (polyBounded16_mono (by decide) hdot_b) hdot_r (vecDotNtt_canonical 3 aRow rHat)
  obtain ⟨hadd_b, hadd_r⟩ := polyAdd16_spec hinv_b he_b (by decide) hinv_r he_r
  exact neonBarrettReducePoly16_spec hadd_r

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNttBase
