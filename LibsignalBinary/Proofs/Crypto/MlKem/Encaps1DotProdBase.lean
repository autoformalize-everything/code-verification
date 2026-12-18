/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# `encapsulate1_serialized` Phase 4a Base: Setup & NTT Dot-Product Algebra (`Encaps1DotProdBase`)

Proves the Phase 4 setup block (`+0x5c4c .. +0x5cb0`), paired `32`-byte vector slot decompositions,
`.rodata` `zetaAtom` halfword extraction, and pure NEON vector lane algebra for `ntt_multiply`
and `polyAdd16` in `encapsulate1_serialized` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase

open Arm64 (leBytes16 leBytes128 word32OfBytesLE)
open Arm64.Obj (pageOf)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac MachineRegs SepProp Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (
  LinkPlacement CodeAtomLoaded RODataAtomLoaded
  relocSiteAt relaxableAdrpAddAt relaxableGotPairAt isStandaloneRelocOffset
  roDataAtomLoaded_extract_slice step_atom_adrpAdd step_atom_single_adrp
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  libcrux_ml_kem_cst16_off1b0Atom libcrux_ml_kem_cst16_off1c0Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom zetaAtom Encaps1LoadedCtx
  ctx_ser ctx_invRo dup_ctx_roData
  vecs128Bytes vecs128Bytes_length vecSlotsFrom polySlots128 polySlots128_eq_ptsTo
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 zetasTimesMontgomeryR neonMontgomeryReduce16 neonMontgomeryMul16 neonPolyNttMul16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetasTimesMontgomeryR_getD
  zetaTableAt zetaTableAt_eq_zetasTimesMontgomeryR zetasTimesMontgomeryR_ne_0x8000
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane32 pack8x16 dup8x16 PolyVec128 fin8_cases
  ext_lane16 lane16_pack8x16 lane16_dup8x16 lane16_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h simdExt16b
  simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSmull4s simdSmlal4s
  lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdSqdmulh8h lane16_simdSshr8h
  lane16_simdTrn1_8h lane16_simdTrn2_8h lane32_simdTrn1_4s lane32_simdTrn2_4s
  lane32_simdSmull4s lane32_simdSmlal4s
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  extract16_lane32_lo extract16_lane32_hi lane16_of_lane32
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (polyAdd16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdIns16 simdRev64_4s simdUzp1_4s
  lane16_simdIns16 lane32_simdRev64_4s lane32_simdUzp1_4s
)

/-! ## 1. Sub-Atom Slices, Relocations & `step_p4_setup` (`+0x5c4c .. +0x5cb0`) -/

theorem bind_regs2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C : SepProp} {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = r → Reaches onExit pc (C ∗ regsOwn rb' ∗ Rest) post) :
    Reaches onExit pc (C ∗ regsOwn r ∗ Rest) post :=
  h r rfl

theorem ser_bytes_len_ge : 31732 ≤ encapsulate1SerializedAtom.bytes.length := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]
  have h : AtomSep.Process.fastLenBytes encapsulate1SerializedAtom.bytes = 31732 := rfl
  omega

theorem ser_align4 : Nat.max encapsulate1SerializedAtom.align 4 % 4 = 0 := by decide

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

private def p4aBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
    0x5c4c 0x3cc

private theorem p4aBytes_eq :
    p4aBytes = (encapsulate1SerializedAtom.bytes.drop 0x5c4c).take 0x3cc :=
  fast_slice_eq rfl rfl

private theorem p4a_subslice_eq {bs : List (BitVec 8)} {start sub len : Nat}
    (hstart : 0x5c4c + sub = start := by decide)
    (hbs : bs = (p4aBytes.drop sub).take len := by atom_decide)
    (hb : sub + len ≤ 0x3cc := by decide) :
    bs = (encapsulate1SerializedAtom.bytes.drop start).take len := by
  rw [← hstart, hbs, p4aBytes_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega)]

private theorem p4a_word32_eq {off sub : Nat} {w : BitVec 32}
    (hoff : 0x5c4c + sub = off := by decide)
    (hb : sub + 4 ≤ 0x3cc := by decide)
    (hw : word32OfBytesLE p4aBytes sub = w := by decide) :
    word32OfBytesLE encapsulate1SerializedAtom.bytes off = w := by
  have hget : ∀ k < 4,
      encapsulate1SerializedAtom.bytes.getD (off + k) 0#8 = p4aBytes.getD (sub + k) 0#8 := by
    intro k hk
    rw [← hoff, p4aBytes_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_assoc]
  unfold word32OfBytesLE at hw ⊢
  rw [hget 3 (by decide), hget 2 (by decide), hget 1 (by decide),
      show off = off + 0 by omega, hget 0 (by decide),
      show sub + 0 = sub by omega]
  exact hw

private def p4PreBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
    0x5c4c 0x34

private def p4Mid1Bytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
    0x5c88 0x0c

private def p4Mid2Bytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
    0x5c98 0x0c

/-- Relocation-free `880`-byte Phase 4 dot-product code slice (`+0x5ca8 .. +0x6018`). -/
@[expose] def p4DotBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
    0x5ca8 0x370

private theorem ctx_p4Pre (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢
      CodeAtomLoaded (Ntt768SimdBase.subAtom 0 p4PreBytes)
        (Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x5c4c#64)) := by
  have hbnd := ser_bytes_len_ge
  exact (ctx_ser pl).trans (Ntt768SimdBase.codeAtomLoaded_subslice_noRelocs
    (atom := encapsulate1SerializedAtom) (idx := 0) (bs := p4PreBytes) (start := 0x5c4c) (len := 0x34)
    (p4a_subslice_eq (sub := 0x00)) (by decide) (by decide) ser_align4 (by omega) (by decide))

private theorem ctx_p4Mid1 (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢
      CodeAtomLoaded (Ntt768SimdBase.subAtom 1 p4Mid1Bytes)
        (Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x5c88#64)) := by
  have hbnd := ser_bytes_len_ge
  exact (ctx_ser pl).trans (Ntt768SimdBase.codeAtomLoaded_subslice_noRelocs
    (atom := encapsulate1SerializedAtom) (idx := 1) (bs := p4Mid1Bytes) (start := 0x5c88) (len := 0x0c)
    (p4a_subslice_eq (sub := 0x3c)) (by decide) (by decide) ser_align4 (by omega) (by decide))

private theorem ctx_p4Mid2 (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢
      CodeAtomLoaded (Ntt768SimdBase.subAtom 2 p4Mid2Bytes)
        (Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x5c98#64)) := by
  have hbnd := ser_bytes_len_ge
  exact (ctx_ser pl).trans (Ntt768SimdBase.codeAtomLoaded_subslice_noRelocs
    (atom := encapsulate1SerializedAtom) (idx := 2) (bs := p4Mid2Bytes) (start := 0x5c98) (len := 0x0c)
    (p4a_subslice_eq (sub := 0x4c)) (by decide) (by decide) ser_align4 (by omega) (by decide))

theorem ctx_p4Dot (pl : LinkPlacement) :
    Encaps1LoadedCtx pl ⊢
      CodeAtomLoaded (Ntt768SimdBase.subAtom 3 p4DotBytes)
        (Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x5ca8#64)) := by
  have hbnd := ser_bytes_len_ge
  exact (ctx_ser pl).trans (Ntt768SimdBase.codeAtomLoaded_subslice_noRelocs
    (atom := encapsulate1SerializedAtom) (idx := 3) (bs := p4DotBytes) (start := 0x5ca8) (len := 0x370)
    (p4a_subslice_eq (sub := 0x5c)) (by decide) (by decide) ser_align4 (by omega) (by decide))

private theorem pair_5c80 :
    relaxableAdrpAddAt encapsulate1SerializedAtom 0x5c80 =
      some (24#32, { offset := 0x5c80, kind := .adrpHi21, target := .atom zetaAtom.id 0, addend := 134 }) := by
  have hw0 : word32OfBytesLE encapsulate1SerializedAtom.bytes 0x5c80 = 0x90000018#32 :=
    p4a_word32_eq (sub := 0x34)
  have hw1 : word32OfBytesLE encapsulate1SerializedAtom.bytes 0x5c84 = 0x91000318#32 :=
    p4a_word32_eq (sub := 0x38)
  have hr1 : relocSiteAt encapsulate1SerializedAtom.relocs 0x5c80 =
      some { offset := 0x5c80, kind := .adrpHi21, target := .atom zetaAtom.id 0, addend := 134 } := by decide
  have hr2 : relocSiteAt encapsulate1SerializedAtom.relocs 0x5c84 =
      some { offset := 0x5c84, kind := .addLo12, target := .atom zetaAtom.id 0, addend := 134 } := by decide
  unfold relaxableAdrpAddAt
  simp only [Nat.reduceAdd, hr1, hr2, hw0, hw1]; decide

private theorem standalone_5c94 :
    isStandaloneRelocOffset encapsulate1SerializedAtom 0x5c94 = true := by
  have h1 : relocSiteAt encapsulate1SerializedAtom.relocs 0x5c94 =
      some { offset := 0x5c94, kind := .adrpHi21, target := .atom libcrux_ml_kem_cst16_off1b0Atom.id 0, addend := 0 } := by decide
  have h2 : relocSiteAt encapsulate1SerializedAtom.relocs 0x5c98 = none := by decide
  have h3 : relocSiteAt encapsulate1SerializedAtom.relocs 0x5c90 = none := by decide
  unfold isStandaloneRelocOffset relaxableAdrpAddAt relaxableGotPairAt
  simp only [Nat.reduceAdd, Nat.reduceSub, h1, h2, h3]; decide

private theorem standalone_5ca4 :
    isStandaloneRelocOffset encapsulate1SerializedAtom 0x5ca4 = true := by
  have h1 : relocSiteAt encapsulate1SerializedAtom.relocs 0x5ca4 =
      some { offset := 0x5ca4, kind := .adrpHi21, target := .atom libcrux_ml_kem_cst16_off1c0Atom.id 0, addend := 0 } := by decide
  have h2 : relocSiteAt encapsulate1SerializedAtom.relocs 0x5ca8 = none := by decide
  have h3 : relocSiteAt encapsulate1SerializedAtom.relocs 0x5ca0 = none := by decide
  unfold isStandaloneRelocOffset relaxableAdrpAddAt relaxableGotPairAt
  simp only [Nat.reduceAdd, Nat.reduceSub, h1, h2, h3]; decide

theorem enter_subAtom {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {idx : Nat} {bs : List (BitVec 8)} {base : BitVec 64}
    {Rest : SepProp} {post : BitVec 64 → SepProp}
    (hsub : Encaps1LoadedCtx pl ⊢
      CodeAtomLoaded (Ntt768SimdBase.subAtom idx bs) (Ntt768SimdBase.shiftPl pl base))
    (hstep : Reaches onExit
      ((Ntt768SimdBase.shiftPl pl base).atomAddr (Ntt768SimdBase.subAtom idx bs).id + 0#64)
      (CodeAtomLoaded (Ntt768SimdBase.subAtom idx bs) (Ntt768SimdBase.shiftPl pl base) ∗
        Rest ∗ Encaps1LoadedCtx pl) post) :
    Reaches onExit base (Encaps1LoadedCtx pl ∗ Rest) post := by
  have hpc : base = (Ntt768SimdBase.shiftPl pl base).atomAddr
      (Ntt768SimdBase.subAtom idx bs).id + 0#64 := by simp [Ntt768SimdBase.shiftPl]
  rw [hpc]
  refine Reaches.mono_pre ?_ hstep
  exact (AtomSep.sepConj_mono (dup_ctx_roData hsub) (.refl Rest)).trans (by sep_frame)

theorem exit_subAtom {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {idx : Nat} {bs : List (BitVec 8)} {base : BitVec 64}
    (off : Nat) (nextPc : BitVec 64) {rb' : MachineRegs} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hpc : base + BitVec.ofNat 64 off = nextPc)
    (hcont : Reaches onExit nextPc (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit
      ((Ntt768SimdBase.shiftPl pl base).atomAddr (Ntt768SimdBase.subAtom idx bs).id + BitVec.ofNat 64 off)
      (CodeAtomLoaded (Ntt768SimdBase.subAtom idx bs) (Ntt768SimdBase.shiftPl pl base) ∗
        regsOwn rb' ∗ R ∗ Encaps1LoadedCtx pl) post := by
  have hpc' : (Ntt768SimdBase.shiftPl pl base).atomAddr (Ntt768SimdBase.subAtom idx bs).id +
      BitVec.ofNat 64 off = nextPc := by simp [Ntt768SimdBase.shiftPl, hpc]
  rw [hpc']; exact Reaches.mono_pre (by sep_frame) hcont

/-- Step the Phase 4 setup block `+0x5c4c .. +0x5cb0` (25 instructions). -/
theorem step_p4_setup {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp : BitVec 64} {rb : MachineRegs}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = sp) (hrb_x19 : rb.x19 = sp + 0x8b0#64)
    (hrb_x26 : rb.x26 = pl.atomAddr zetaAtom.id) (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x0 = pageOf (pl.atomAddr libcrux_ml_kem_cst16_off1b0Atom.id) →
      rb1.x1 = 0x4ebf#64 → rb1.x2 = pageOf (pl.atomAddr libcrux_ml_kem_cst16_off1c0Atom.id) →
      rb1.x4 = 0x5a1#64 → rb1.x5 = 0xd8a1#64 → rb1.x8 = 0#64 → rb1.x9 = sp + 0x8c0#64 →
      rb1.x11 = sp + 0x36d0#64 → rb1.x12 = 0x10#64 → rb1.x13 = 0#64 → rb1.x14 = sp + 0x30c0#64 →
      rb1.x16 = 0xf301#64 → rb1.x17 = 0xd01#64 → rb1.x18 = sp + 0x10d0#64 →
      rb1.x19 = sp + 0x8b0#64 → rb1.x21 = sp + 0x1ad0#64 →
      rb1.x24 = pl.atomAddr zetaAtom.id + 134#64 → rb1.x26 = pl.atomAddr zetaAtom.id →
      rb1.x29 = sp + 0x4240#64 → rb1.simd.v0 = 0#128 →
      rb1.simd.v11 = dup8x16 1024#16 → rb1.simd.v23 = dup8x16 0xf2ff#16 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5cb0#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5c4c#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hser := ctx_ser pl
  refine enter_subAtom (ctx_p4Pre pl) ?_
  ntt768_chunk_steps to 0x34
  apply exit_subAtom 0x34 (pl.atomAddr encapsulate1SerializedAtom.id + 0x5c80#64) (by bv_omega)
  refine step_atom_adrpAdd hser pair_5c80 ser_align4 (hcont := ?_)
  rw [BitVec.add_assoc]; dsimp only [BitVec.reduceAdd]
  refine enter_subAtom (ctx_p4Mid1 pl) ?_
  ntt768_chunk_steps to 0x0c
  apply exit_subAtom 0x0c (pl.atomAddr encapsulate1SerializedAtom.id + 0x5c94#64) (by bv_omega)
  have hw_5c94 : word32OfBytesLE encapsulate1SerializedAtom.bytes 0x5c94 = 0x90000000#32 :=
    p4a_word32_eq (sub := 0x48)
  refine step_atom_single_adrp hser (off := 0x5c94)
    (r := { offset := 0x5c94, kind := .adrpHi21, target := .atom libcrux_ml_kem_cst16_off1b0Atom.id 0, addend := 0 })
    (by decide) (by decide) standalone_5c94 (by rw [hw_5c94]; decide) ser_align4 (hcont := ?_)
  rw [hw_5c94, BitVec.add_assoc]; dsimp only [BitVec.reduceAdd]
  refine enter_subAtom (ctx_p4Mid2 pl) ?_
  ntt768_chunk_steps to 0x0c
  apply exit_subAtom 0x0c (pl.atomAddr encapsulate1SerializedAtom.id + 0x5ca4#64) (by bv_omega)
  have hw_5ca4 : word32OfBytesLE encapsulate1SerializedAtom.bytes 0x5ca4 = 0x90000002#32 :=
    p4a_word32_eq (sub := 0x58)
  refine step_atom_single_adrp hser (off := 0x5ca4)
    (r := { offset := 0x5ca4, kind := .adrpHi21, target := .atom libcrux_ml_kem_cst16_off1c0Atom.id 0, addend := 0 })
    (by decide) (by decide) standalone_5ca4 (by rw [hw_5ca4]; decide) ser_align4 (hcont := ?_)
  rw [hw_5ca4, BitVec.add_assoc]; dsimp only [BitVec.reduceAdd]
  refine enter_subAtom (ctx_p4Dot pl) ?_
  ntt768_chunk_steps to 0x08
  apply exit_subAtom 0x08 (pl.atomAddr encapsulate1SerializedAtom.id + 0x5cb0#64) (by bv_omega)
  apply bind_regs2; intro rb1 hrb1
  have hadd_eq : ∀ x y : BitVec 64, Add.add x y = x + y := fun _ _ => rfl
  refine Reaches.mono_pre (by sep_frame) (hcont rb1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  all_goals subst hrb1; simp [hadd_eq, BitVec.add_assoc, hrb_sp, hrb_x19, hrb_x26, hrb_x29,
    dup8x16, pack8x16, LinkPlacement.resolveTarget, LinkPlacement.targetBase]

/-! ## 2. Paired `32`-Byte Vector Slots, `sp`-Offset Slots & Zero Polynomial Bridges -/

/-- Recursive `32`-byte paired `leBytes128` slot chain starting at `base + startOff`. -/
@[expose] def pairSlotsFrom (base : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128)
    (startOff k : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | m + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) dq
      (leBytes128 (vecs ⟨(2 * k) % 32, Nat.mod_lt _ (by decide)⟩) ++
       leBytes128 (vecs ⟨(2 * k + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
    pairSlotsFrom base dq vecs (startOff + 32) (k + 1) m

/-- `16` consecutive `32`-byte `ldp q` / `stp q` pair cells representing `vecs` at `base`. -/
@[expose] def polyPairSlots128 (base : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128) : SepProp :=
  pairSlotsFrom base dq vecs 0 0 16

theorem vecSlotsFrom_eq_pairSlotsFrom (base : BitVec 64) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) (startOff k m : Nat) :
    vecSlotsFrom base dq vecs startOff (2 * k) (2 * m) =
      pairSlotsFrom base dq vecs startOff k m := by
  induction m generalizing startOff k with
  | zero => rfl
  | succ m' ih =>
    have hmul : 2 * (m' + 1) = 2 * m' + 2 := by omega
    rw [hmul, vecSlotsFrom, vecSlotsFrom, pairSlotsFrom]
    have happ : ptsTo (base + BitVec.ofNat 64 startOff) dq
        (leBytes128 (vecs ⟨(2 * k) % 32, Nat.mod_lt _ (by decide)⟩) ++
         leBytes128 (vecs ⟨(2 * k + 1) % 32, Nat.mod_lt _ (by decide)⟩)) =
        (ptsTo (base + BitVec.ofNat 64 startOff) dq
          (leBytes128 (vecs ⟨(2 * k) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (base + BitVec.ofNat 64 (startOff + 16)) dq
          (leBytes128 (vecs ⟨(2 * k + 1) % 32, Nat.mod_lt _ (by decide)⟩))) := by
      rw [AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes128, AtomSep.length_leBytes128]; decide),
          AtomSep.length_leBytes128, BitVec.add_assoc]
      congr 2; congr 1; bv_omega
    rw [happ, ← AtomSep.sepConj_assoc, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        show startOff + 16 + 16 = startOff + 32 by omega, ih (startOff + 32) (k + 1),
        AtomSep.sepConj_assoc]

theorem polySlots128_eq_pairSlots128 (base : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128) :
    polySlots128 base dq vecs = polyPairSlots128 base dq vecs :=
  vecSlotsFrom_eq_pairSlotsFrom base dq vecs 0 0 16

/-- `n` consecutive `16`-byte vector slots addressed as `sp + BitVec.ofNat 64 (off + 16 * j)`. -/
@[expose] def vecSlotsAtSp (sp : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128)
    (off k : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | m + 1 =>
    ptsTo (sp + BitVec.ofNat 64 off) dq (leBytes128 (vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩)) ∗
    vecSlotsAtSp sp dq vecs (off + 16) (k + 1) m

theorem vecSlotsFrom_eq_vecSlotsAtSp (sp : BitVec 64) (baseOff : Nat) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) (off k n : Nat) :
    vecSlotsFrom (sp + BitVec.ofNat 64 baseOff) dq vecs off k n =
      vecSlotsAtSp sp dq vecs (baseOff + off) k n := by
  induction n generalizing off k with
  | zero => rfl
  | succ m ih =>
    rw [vecSlotsFrom, vecSlotsAtSp, show (sp + BitVec.ofNat 64 baseOff) + BitVec.ofNat 64 off =
        sp + BitVec.ofNat 64 (baseOff + off) by bv_omega,
        ih (off + 16) (k + 1), show baseOff + (off + 16) = baseOff + off + 16 by omega]

theorem polySlots128_eq_vecSlotsAtSp (sp : BitVec 64) (baseOff : Nat) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) :
    polySlots128 (sp + BitVec.ofNat 64 baseOff) dq vecs =
      vecSlotsAtSp sp dq vecs baseOff 0 32 :=
  vecSlotsFrom_eq_vecSlotsAtSp sp baseOff dq vecs 0 0 32

theorem polySlots128_to_ptsToUninit (base : BitVec 64) (vecs : Fin 32 → BitVec 128) :
    polySlots128 base .full vecs ⊢ |==> ptsToUninit base 512 := by
  rw [polySlots128_eq_ptsTo]
  exact AtomSep.stackFrame_ptsTo_to_uninit_len (vecs128Bytes_length vecs)

/-- All-zero `256`-lane `Poly16`. -/
@[expose] def zeroPoly16 : Poly16 := Array.replicate 256 0#16

theorem polyVec128_zeroPoly16 : PolyVec128 zeroPoly16 = fun _ => 0#128 := by
  funext k; apply ext_lane16; intro i
  rw [PolyVec128, lane16_pack8x16]
  simp [zeroPoly16, Array.getD, lane16]

theorem polyAdd16_zero_left {p : Poly16} (hp : p.size = 256) :
    polyAdd16 zeroPoly16 p = p := by
  apply Array.ext
  · simp [polyAdd16, hp]
  · intro idx h1 h2; simp [polyAdd16, zeroPoly16, Array.getD, hp]

private theorem vecs128Bytes_zero :
    vecs128Bytes (PolyVec128 zeroPoly16) = List.replicate 512 0#8 := by
  rw [polyVec128_zeroPoly16]; atom_decide

theorem ptsTo_zero_1536_eq_polySlots128 (base : BitVec 64) :
    ptsTo base .full (List.replicate 1536 0#8) =
      (polySlots128 base .full (PolyVec128 zeroPoly16) ∗
       polySlots128 (base + 0x200#64) .full (PolyVec128 zeroPoly16) ∗
       polySlots128 (base + 0x400#64) .full (PolyVec128 zeroPoly16)) := by
  have hsplit1536 : List.replicate 1536 (0#8) =
      List.replicate 512 0#8 ++ (List.replicate 512 0#8 ++ List.replicate 512 0#8) := by
    rw [← List.replicate_add, ← List.replicate_add]
  have hlen1 : (List.replicate 512 (0#8)).length +
      (List.replicate 512 (0#8) ++ List.replicate 512 0#8).length ≤ 2 ^ 64 := by
    rw [List.length_append, List.length_replicate]; decide
  have hlen2 : (List.replicate 512 (0#8)).length +
      (List.replicate 512 (0#8)).length ≤ 2 ^ 64 := by
    rw [List.length_replicate]; decide
  rw [hsplit1536, AtomSep.ptsTo_append hlen1, AtomSep.ptsTo_append hlen2]
  simp only [List.length_replicate, BitVec.add_assoc]
  dsimp only [BitVec.ofNat, Nat.reduceMod, BitVec.reduceAdd]
  rw [polySlots128_eq_ptsTo, polySlots128_eq_ptsTo, polySlots128_eq_ptsTo, vecs128Bytes_zero]
  rfl

/-! ## 3. `.rodata` `zetaAtom` Halfword Extraction & Non-`0x8000` Guards -/

theorem zetaTableAt_ne_0x8000 {idx : Nat} (h : idx < 128) : zetaTableAt idx ≠ 0x8000#16 := by
  rw [zetaTableAt_eq_zetasTimesMontgomeryR h]
  exact zetasTimesMontgomeryR_ne_0x8000 h

private theorem zetaAtom_quad_bytes {m : Nat} (hm : m < 16) :
    (zetaAtom.bytes.drop (128 + 8 * m)).take 8 =
      leBytes16 (zetaTableAt (64 + 4 * m)) ++
        (leBytes16 (zetaTableAt (64 + 4 * m + 1)) ++
          (leBytes16 (zetaTableAt (64 + 4 * m + 2)) ++
            leBytes16 (zetaTableAt (64 + 4 * m + 3)))) := by
  rw [zetaTableAt_eq_zetasTimesMontgomeryR (by omega), zetasTimesMontgomeryR_getD (by omega),
      zetaTableAt_eq_zetasTimesMontgomeryR (by omega), zetasTimesMontgomeryR_getD (by omega),
      zetaTableAt_eq_zetasTimesMontgomeryR (by omega), zetasTimesMontgomeryR_getD (by omega),
      zetaTableAt_eq_zetasTimesMontgomeryR (by omega), zetasTimesMontgomeryR_getD (by omega)]
  revert m hm; atom_decide

theorem ctx_zeta_quad (pl : LinkPlacement) {m : Nat} (hm : m < 16) :
    Encaps1LoadedCtx pl ⊢
      ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (128 + 8 * m)) .discarded
        (leBytes16 (zetaTableAt (64 + 4 * m))) ∗
      ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (130 + 8 * m)) .discarded
        (leBytes16 (zetaTableAt (64 + 4 * m + 1))) ∗
      ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (132 + 8 * m)) .discarded
        (leBytes16 (zetaTableAt (64 + 4 * m + 2))) ∗
      ptsTo (pl.atomAddr zetaAtom.id + BitVec.ofNat 64 (134 + 8 * m)) .discarded
        (leBytes16 (zetaTableAt (64 + 4 * m + 3))) := by
  have hro : Encaps1LoadedCtx pl ⊢ RODataAtomLoaded zetaAtom pl :=
    (ctx_invRo pl).trans (by unfold Encaps1Defs.Encaps1InvRoCtx; sep_frame)
  have hextr := hro.trans (roDataAtomLoaded_extract_slice (atom := zetaAtom)
    (off := 128 + 8 * m) (len := 8) (by change 128 + 8 * m + 8 ≤ 256; omega)
    rfl (by atom_decide))
  rw [zetaAtom_quad_bytes hm,
      AtomSep.ptsTo_append (by simp [leBytes16]),
      AtomSep.ptsTo_append (by simp [leBytes16]),
      AtomSep.ptsTo_append (by simp [leBytes16])] at hextr
  have hl2 : ∀ v : BitVec 16, (leBytes16 v).length = 2 := fun _ => rfl
  simp only [hl2, BitVec.add_assoc] at hextr
  have ha1 : BitVec.ofNat 64 (128 + 8 * m) + 2#64 = BitVec.ofNat 64 (130 + 8 * m) := by bv_omega
  have ha2 : BitVec.ofNat 64 (128 + 8 * m) + (2#64 + 2#64) = BitVec.ofNat 64 (132 + 8 * m) := by bv_omega
  have ha3 : BitVec.ofNat 64 (128 + 8 * m) + (2#64 + (2#64 + 2#64)) = BitVec.ofNat 64 (134 + 8 * m) := by bv_omega
  rwa [ha1, ha2, ha3] at hextr

/-! ## 4. Pure Vector Algebra for `ntt_multiply` & `polyAdd16` -/

/-- First-half pure vectors (`oddLo, oddHi, evenLo, evenHi`) at `+0x5e2c` (`off = 0x184`). -/
@[expose] def nttMulPreVecs (va0 va1 vr0 vr1 : BitVec 128) (z0 z1 z2 z3 : BitVec 16) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let v18 := dup8x16 0xf301#16
  let v16 := dup8x16 0xd01#16
  let v6 := simdTrn2_8h vr0 vr1
  let v5 := simdTrn2_8h va0 va1
  let v1 := simdTrn1_8h vr0 vr1
  let v2 := simdTrn1_8h va0 va1
  let v19 := simdIns16 (simdIns16 (simdIns16 (z0.zeroExtend 128) 1 z2) 2 (-z0)) 3 (-z2)
  let v20 := simdIns16 (simdIns16 (simdIns16 (z1.zeroExtend 128) 1 z3) 2 (-z1)) 3 (-z3)
  let a1b1 := simdSub8h (simdSshr8h (simdSqdmulh8h v5 v6) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h (simdMul8h v5 v6) v18) v16) 1)
  (simdSmlal4s false (simdSmull4s false v1 v5) v6 v2,
   simdSmlal4s true (simdSmull4s true v1 v5) v6 v2,
   simdSmlal4s false (simdSmull4s false a1b1 v19) v1 v2,
   simdSmlal4s true (simdSmull4s false (simdExt16b a1b1 a1b1 8) v20) v1 v2)

/-- Second-half pure vectors (`out0, out1`) across `+0x5e2c .. +0x5e7c` (`0x184 .. 0x1d8`). -/
@[expose] def nttMulPostVecs (oddLo oddHi evenLo evenHi : BitVec 128) :
    BitVec 128 × BitVec 128 :=
  let v18 := dup8x16 0xf301#16
  let v16 := dup8x16 0xd01#16
  let oddRed := simdSub8h (simdTrn2_8h oddLo oddHi)
    (simdSshr8h (simdSqdmulh8h (simdMul8h (simdTrn1_8h oddLo oddHi) v18) v16) 1)
  let evenRed := simdSub8h (simdTrn2_8h evenLo evenHi)
    (simdSshr8h (simdSqdmulh8h (simdMul8h (simdTrn1_8h evenLo evenHi) v18) v16) 1)
  let t0 := simdTrn1_8h evenRed oddRed
  let t1 := simdTrn2_8h evenRed oddRed
  let u0 := simdTrn1_4s t0 t1
  let u1 := simdTrn2_4s t0 t1
  (simdUzp1_4s u0 (simdRev64_4s u0), simdUzp1_4s u1 (simdRev64_4s u1))

/-- Pure vector function computed by one `m < 16` iteration (`+0x5d8c .. +0x5e7c`) of `ntt_multiply`. -/
@[expose] def nttMulIterVecs (va0 va1 vr0 vr1 : BitVec 128) (z0 z1 z2 z3 : BitVec 16) :
    BitVec 128 × BitVec 128 :=
  let (oddLo, oddHi, evenLo, evenHi) := nttMulPreVecs va0 va1 vr0 vr1 z0 z1 z2 z3
  nttMulPostVecs oddLo oddHi evenLo evenHi

theorem getD_ofFn_256 {α : Type} (g : Fin 256 → α) (i : Nat) (d : α) (hi : i < 256) :
    (Array.ofFn g).getD i d = g ⟨i, hi⟩ := by
  simp [Array.getD, hi]

private theorem zext128_eq_zext32_128 (z : BitVec 16) :
    z.zeroExtend 128 = (z.zeroExtend 32).zeroExtend 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.zeroExtend, hk]

theorem nttMulIterVecs_eq_polyVec128 (lhs rhs : Poly16) {m : Nat} (hm : m < 16) :
    nttMulIterVecs
      (PolyVec128 lhs ⟨2 * m, by omega⟩)
      (PolyVec128 lhs ⟨2 * m + 1, by omega⟩)
      (PolyVec128 rhs ⟨2 * m, by omega⟩)
      (PolyVec128 rhs ⟨2 * m + 1, by omega⟩)
      (zetaTableAt (64 + 4 * m))
      (zetaTableAt (64 + 4 * m + 1))
      (zetaTableAt (64 + 4 * m + 2))
      (zetaTableAt (64 + 4 * m + 3)) =
    (PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * m, by omega⟩,
     PolyVec128 (neonPolyNttMul16 lhs rhs) ⟨2 * m + 1, by omega⟩) := by
  have hzLo : simdIns16 (simdIns16 (simdIns16 ((zetaTableAt (64 + 4 * m)).zeroExtend 128) 1
        (zetaTableAt (64 + 4 * m + 2))) 2 (-zetaTableAt (64 + 4 * m))) 3
        (-zetaTableAt (64 + 4 * m + 2)) = Ntt1024Dot0.nttMulZLo m := by
    rw [zext128_eq_zext32_128]; rfl
  have hzHi : simdIns16 (simdIns16 (simdIns16 ((zetaTableAt (64 + 4 * m + 1)).zeroExtend 128) 1
        (zetaTableAt (64 + 4 * m + 3))) 2 (-zetaTableAt (64 + 4 * m + 1))) 3
        (-zetaTableAt (64 + 4 * m + 3)) = Ntt1024Dot0.nttMulZHi m := by
    rw [zext128_eq_zext32_128]; rfl
  exact Ntt1024Dot0.nttMulNeonPair_swap_eq hm hzLo hzHi lhs rhs

theorem simdAdd8h_polyVec128 (a b : Poly16) (k : Fin 32) :
    simdAdd8h (PolyVec128 b k) (PolyVec128 a k) = PolyVec128 (polyAdd16 a b) k := by
  apply ext_lane16; intro i
  rw [lane16_simdAdd8h, lane16_polyVec128, lane16_polyVec128, lane16_polyVec128,
      polyAdd16, getD_ofFn_256 _ _ _ (by omega)]
  exact BitVec.add_comm _ _

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase
