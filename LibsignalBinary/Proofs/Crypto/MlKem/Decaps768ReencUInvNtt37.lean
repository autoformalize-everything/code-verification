/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# Unrolled Stages 3–7 NEON `InvNTT` for `ReencU` (`[0x9f28 .. 0xb4e4]`) (`Decaps768ReencUInvNtt37`)

Steps the `1,391`-instruction straight-line NEON `InvNTT` Stages 3–7 + final Barrett block
`[0x9f28 .. 0xb4e4]` across 8 relocation-free sub-atoms via `AutoFastNttStepper`, and proves the
post-`InvNTT` normalization lemmas (`invNttNormOut16`, `postInvNtt_vec_eq`, `invNttNormOut16_spec`)
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt37

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs Reaches SepProp emp ptsTo ptsToUninit regsOwn)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 polyAdd polyInvNtt vecDotNtt
  neonBarrettReduce16 neonMontgomeryMul16
  neonInvNttStage16 neonInvNttMontgomery16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  dup8x16 ext_lane16 lane16_dup8x16 PolyVec128 lane16_polyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h lane16_simdAdd8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  simdMontMul8h lane16_simdMontMul8h neonBarrettReducePoly16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv polyAdd16 polyAdd16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  simdBarrett8h lane16_simdBarrett8h
  vecDotNtt_canonical neonPolyInvNttFromMontInv16 neonPolyInvNttFromMontInv16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase (getD_ofFn_256)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len Decaps768LoadedCtx
  poly16ToBytes vec32ToBytes vec32SlotsFrom ptsTo_vec32ToBytes_eq_slots16)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (neonInvNttStage16_size)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (ctx_decapsNeon)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (
  st0 stOut polyVec128_eq_st0 stOut_eq_inv_polyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front pull_uninit4 bind_regs2)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (
  swap_raw_front sub_pc_adv_gen sub_pc_enter_gen)

/-! ## 1. 8-Slice Unrolled NEON `InvNTT` Stages 3–7 (`+0x9f28 .. +0xb4e4`) -/

private def natVecSlotsFrom (base : BitVec 64) (f : Nat → BitVec 128) : Nat → Nat → SepProp
  | _, 0 => emp
  | k, n + 1 =>
    ptsTo (base + BitVec.ofNat 64 (16 * k)) .full (leBytes128 (f k)) ∗
      natVecSlotsFrom base f (k + 1) n

section Inv37Irred
attribute [local irreducible] PolyVec128 neonInvNttMontgomery16 neonInvNttStage16

set_option maxRecDepth 262144 in
private theorem ptsTo_poly16_eq_st0_slots (base : BitVec 64) (p : Poly16) :
    ptsTo base .full (poly16ToBytes p) = natVecSlotsFrom base (st0 p) 0 32 := by
  change ptsTo base .full (vec32ToBytes (PolyVec128 p)) = _
  rw [ptsTo_vec32ToBytes_eq_slots16]
  have haux : ∀ k n, k + n ≤ 32 →
      vec32SlotsFrom base .full (PolyVec128 p) k n = natVecSlotsFrom base (st0 p) k n := by
    intro k n hkn
    induction n generalizing k with
    | zero => rfl
    | succ m ih =>
      dsimp only [vec32SlotsFrom, natVecSlotsFrom]; rw [ih (k + 1) (by omega)]
      have hk : k < 32 := by omega
      have hfin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, hk⟩ := by
        ext; exact Nat.mod_eq_of_lt hk
      rw [hfin, polyVec128_eq_st0 p k hk]
  exact haux 0 32 (by decide)

set_option maxRecDepth 262144 in
private theorem stOut_slots_eq_ptsTo_poly16 (base : BitVec 64) {dot p2 : Poly16}
    (hdot : dot.size = 256)
    (hp2 : p2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) :
    natVecSlotsFrom base (stOut p2) 0 32 =
      ptsTo base .full (poly16ToBytes (neonInvNttMontgomery16 dot)) := by
  subst hp2
  change _ = ptsTo base .full (vec32ToBytes (PolyVec128 (neonInvNttMontgomery16 dot)))
  rw [ptsTo_vec32ToBytes_eq_slots16]
  have haux : ∀ k n, k + n ≤ 32 →
      natVecSlotsFrom base (stOut (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) k n =
        vec32SlotsFrom base .full (PolyVec128 (neonInvNttMontgomery16 dot)) k n := by
    intro k n hkn
    induction n generalizing k with
    | zero => rfl
    | succ m ih =>
      dsimp only [natVecSlotsFrom, vec32SlotsFrom]; rw [ih (k + 1) (by omega)]
      have hk : k < 32 := by omega
      have hfin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, hk⟩ := by
        ext; exact Nat.mod_eq_of_lt hk
      rw [hfin, stOut_eq_inv_polyVec128 hdot k hk]
  exact haux 0 32 (by decide)

/-- Preserved GPRs across `+0x9f28 .. +0xb4e4` (every GPR except `x0`, `x9`, `x13`). -/
@[expose] def UInv37Preserved (rb rb' : MachineRegs) : Prop :=
  rb'.sp = rb.sp ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧ rb'.x10 = rb.x10 ∧
  rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧
  rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧
  rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧
  rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧
  rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.simd.v0 = rb.simd.v0

set_option maxRecDepth 8192 in
private def uInv37s0 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x9f28 0x2b8
set_option maxRecDepth 8192 in
private def uInv37s1 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xa1e0 0x2b8
set_option maxRecDepth 8192 in
private def uInv37s2 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xa498 0x2b8
set_option maxRecDepth 8192 in
private def uInv37s3 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xa750 0x2b8
set_option maxRecDepth 8192 in
private def uInv37s4 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xaa08 0x2b8
set_option maxRecDepth 8192 in
private def uInv37s5 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xacc0 0x2b8
set_option maxRecDepth 8192 in
private def uInv37s6 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xaf78 0x2b8
set_option maxRecDepth 8192 in
private def uInv37s7 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb230 0x2b4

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

set_option maxRecDepth 32768 in
private def winUInv37 : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x9f28 0x15bc

private theorem winUInv37_eq :
    winUInv37 = (decapsulateNeonAtom.bytes.drop 0x9f28).take 0x15bc :=
  fast_slice_eq rfl rfl

private theorem uInv37_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0x9f28 ≤ start := by decide)
    (hbnd : start - 0x9f28 + len ≤ 0x15bc := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0x9f28) winUInv37)).isSome = true := by rfl) :
    sub = (decapsulateNeonAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := winUInv37) (start := start - 0x9f28) (len := len) hlen hm
  rw [winUInv37_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0x9f28 + (start - 0x9f28) = start by omega] at hsub
  exact hsub

private theorem cal_uInv37s0 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 620 uInv37s0) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9f28#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 620) (start := 0x9f28) (len := 0x2b8) uInv37_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel))
private theorem cal_uInv37s1 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 621 uInv37s1) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xa1e0#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 621) (start := 0xa1e0) (len := 0x2b8) uInv37_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel))
private theorem cal_uInv37s2 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 622 uInv37s2) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xa498#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 622) (start := 0xa498) (len := 0x2b8) uInv37_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel))
private theorem cal_uInv37s3 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 623 uInv37s3) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xa750#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 623) (start := 0xa750) (len := 0x2b8) uInv37_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel))
private theorem cal_uInv37s4 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 624 uInv37s4) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xaa08#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 624) (start := 0xaa08) (len := 0x2b8) uInv37_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel))
private theorem cal_uInv37s5 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 625 uInv37s5) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xacc0#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 625) (start := 0xacc0) (len := 0x2b8) uInv37_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel))
private theorem cal_uInv37s6 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 626 uInv37s6) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xaf78#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 626) (start := 0xaf78) (len := 0x2b8) uInv37_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel))
private theorem cal_uInv37s7 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded (subAtom 627 uInv37s7) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xb230#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 627) (start := 0xb230) (len := 0x2b4) uInv37_slice_eq (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide +kernel))

attribute [local irreducible] Decaps768LoadedCtx zetaTableAt

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
/-- Steps the `1,391`-instruction NEON `InvNTT` Stages 3–7 + final Barrett block (`+0x9f28 -> +0xb4e4`). -/
theorem step_reencU_invntt_37 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp uAddr : BitVec 64} {rb : MachineRegs} {dot p2 : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0) (hx21 : rb.x21 = 31498#64) (hx26 : rb.x26 = uAddr)
    (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 0xd01#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hdot : dot.size = 256)
    (hp2 : p2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1)
    (hcont : ∀ rb' : MachineRegs, UInv37Preserved rb rb' →
      rb'.x0 = 16#64 → rb'.x9 = rb.x10 → rb'.x13 = rb.x12 →
      rb'.simd.v11 = dup8x16 1024#16 → rb'.simd.v16 = dup8x16 0xd01#16 →
      rb'.simd.v17 = dup8x16 20159#16 → rb'.simd.v23 = dup8x16 0xf2ff#16 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗
          ptsTo uAddr .full (poly16ToBytes (neonInvNttMontgomery16 dot)) ∗
          ptsToUninit (sp + 0x7c0#64) 0x190 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9f28#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo uAddr .full (poly16ToBytes p2) ∗
        ptsToUninit (sp + 0x7c0#64) 0x190 ∗ R) post := by
  rw [pull_uninit4,
      show sp + 0x7c0#64 = sp + BitVec.ofNat 64 (16 * 124) from rfl,
      show (0x190 : Nat) = 16 * 25 from rfl]
  refine Encaps1SampleBase.materialize_rawSlots16 sp 124 25 (by decide) fun fScratch => ?_
  rw [swap_raw_front, ptsTo_poly16_eq_st0_slots uAddr p2]
  dsimp only [Encaps1SampleBase.rawSlots16, natVecSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spR, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx21 hx26 hv11 hv16 hv17
  subst spR x21 x26 hv11 hv16 hv17
  apply with_sub_front (cal_uInv37s0 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 620 uInv37s0 0x9f28#64]
  fast_invntt_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 620 uInv37s0 0x9f28#64 0x2b8#64 0xa1e0#64 rfl]
  apply with_sub_front (cal_uInv37s1 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 621 uInv37s1 0xa1e0#64]
  fast_invntt_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 621 uInv37s1 0xa1e0#64 0x2b8#64 0xa498#64 rfl]
  apply with_sub_front (cal_uInv37s2 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 622 uInv37s2 0xa498#64]
  fast_invntt_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 622 uInv37s2 0xa498#64 0x2b8#64 0xa750#64 rfl]
  apply with_sub_front (cal_uInv37s3 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 623 uInv37s3 0xa750#64]
  fast_invntt_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 623 uInv37s3 0xa750#64 0x2b8#64 0xaa08#64 rfl]
  apply with_sub_front (cal_uInv37s4 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 624 uInv37s4 0xaa08#64]
  fast_invntt_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 624 uInv37s4 0xaa08#64 0x2b8#64 0xacc0#64 rfl]
  apply with_sub_front (cal_uInv37s5 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 625 uInv37s5 0xacc0#64]
  fast_invntt_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 625 uInv37s5 0xacc0#64 0x2b8#64 0xaf78#64 rfl]
  apply with_sub_front (cal_uInv37s6 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 626 uInv37s6 0xaf78#64]
  fast_invntt_steps to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 626 uInv37s6 0xaf78#64 0x2b8#64 0xb230#64 rfl]
  apply with_sub_front (cal_uInv37s7 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 627 uInv37s7 0xb230#64]
  fast_invntt_steps to 0x2b4
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen decapsulateNeonAtom pl 627 uInv37s7 0xb230#64 0x2b4#64 0xb4e4#64 rfl]
  sponge_free_range sp 0x7c0 0x950
  have hfold_u : natVecSlotsFrom uAddr (stOut p2) 0 32 =
      ptsTo uAddr .full (poly16ToBytes (neonInvNttMontgomery16 dot)) :=
    stOut_slots_eq_ptsTo_poly16 uAddr hdot hp2
  dsimp only [natVecSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at hfold_u
  simp only [AtomSep.sepConj_emp] at hfold_u
  have hswap_free : ∀ {f c r rest : SepProp}, (f ∗ c ∗ r ∗ rest) = (c ∗ r ∗ f ∗ rest) := fun {_ _ _ _} => swap_raw_front
  rw [hswap_free]
  apply bind_regs2; intro rb' hrb'
  refine Reaches.mono_pre ?_
    (hcont rb'
      (by subst hrb'; dsimp only [UInv37Preserved]; ((repeat refine ⟨rfl, ?_⟩); rfl))
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
  simp only [AtomSep.emp_sepConj]
  rw [← hfold_u]
  invntt_frame

end Inv37Irred

/-! ## 2. Post-`InvNTT` + `e1[i]` Pure Normalization Lemmas -/

@[expose] def invNttNormOut16 (dot e : Poly16) : Poly16 :=
  (polyAdd16 (neonPolyInvNttFromMontInv16 dot) e).map neonBarrettReduce16

theorem postInvNtt_vec_eq {dot e : Poly16} (hdot : dot.size = 256) (k : Fin 32) :
    simdBarrett8h (simdAdd8h (PolyVec128 e k)
      (simdMontMul8h (PolyVec128 (neonInvNttMontgomery16 dot) k) (dup8x16 1441#16))) =
    PolyVec128 (invNttNormOut16 dot e) k := by
  have hinv_sz : (neonInvNttMontgomery16 dot).size = 256 := by
    unfold neonInvNttMontgomery16
    have s1 := neonInvNttStage16_size (len := 2) (kInit := 127) (barrettFirst := true) hdot (by decide) ⟨64, rfl⟩
    rcases e1 : neonInvNttStage16 2 127 true dot with ⟨p1, k1⟩; rw [e1] at s1; dsimp only at s1 ⊢
    have s2 := neonInvNttStage16_size (len := 4) (kInit := k1) (barrettFirst := false) s1 (by decide) ⟨32, rfl⟩
    rcases e2 : neonInvNttStage16 4 k1 false p1 with ⟨p2, k2⟩; rw [e2] at s2; dsimp only at s2 ⊢
    have s3 := neonInvNttStage16_size (len := 8) (kInit := k2) (barrettFirst := false) s2 (by decide) ⟨16, rfl⟩
    rcases e3 : neonInvNttStage16 8 k2 false p2 with ⟨p3, k3⟩; rw [e3] at s3; dsimp only at s3 ⊢
    have s4 := neonInvNttStage16_size (len := 16) (kInit := k3) (barrettFirst := true) s3 (by decide) ⟨8, rfl⟩
    rcases e4 : neonInvNttStage16 16 k3 true p3 with ⟨p4, k4⟩; rw [e4] at s4; dsimp only at s4 ⊢
    have s5 := neonInvNttStage16_size (len := 32) (kInit := k4) (barrettFirst := true) s4 (by decide) ⟨4, rfl⟩
    rcases e5 : neonInvNttStage16 32 k4 true p4 with ⟨p5, k5⟩; rw [e5] at s5; dsimp only at s5 ⊢
    have s6 := neonInvNttStage16_size (len := 64) (kInit := k5) (barrettFirst := true) s5 (by decide) ⟨2, rfl⟩
    rcases e6 : neonInvNttStage16 64 k5 true p5 with ⟨p6, k6⟩; rw [e6] at s6; dsimp only at s6 ⊢
    have s7 := neonInvNttStage16_size (len := 128) (kInit := k6) (barrettFirst := true) s6 (by decide) ⟨1, rfl⟩
    rcases e7 : neonInvNttStage16 128 k6 true p6 with ⟨p7, k7⟩; rw [e7] at s7; dsimp only at s7 ⊢
    rw [Array.size_map]; exact s7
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
  rw [hmap1, polyAdd16, getD_ofFn_256 _ _ _ hlt]; dsimp only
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
  have hmono : PolyBounded16 8704 dot :=
    ⟨hdot_b.1, fun i hi => ⟨by have := (hdot_b.2 i hi).1; omega, by have := (hdot_b.2 i hi).2; omega⟩⟩
  obtain ⟨_, hinv_b, hinv_r⟩ := neonPolyInvNttFromMontInv16_spec hmono hdot_r (vecDotNtt_canonical 3 aRow rHat)
  obtain ⟨_, hadd_r⟩ := polyAdd16_spec hinv_b he_b (by decide) hinv_r he_r
  exact neonBarrettReducePoly16_spec hadd_r

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt37
