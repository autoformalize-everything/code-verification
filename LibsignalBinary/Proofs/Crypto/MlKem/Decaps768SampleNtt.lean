/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttInit
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttRefill
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttInit
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# `Decaps768` `SampleNTT` Top-Level Subsystem Proof (`+0x3fd0 -> +0x70ec`) (`Decaps768SampleNtt`)

Verifies the `3 × 3` non-transposed `A` matrix `SampleNTT` generation (`+0x3fd0 .. +0x70ec`) of
`decapsulateNeonAtom`, including `rho` / `.rodata` setup (`+0x3fd0 .. +0x4060`), per-row `512`-B
column extraction (`+0x4060 .. +0x42f4`), and the `tHat || A` `memcpy` + `memset` epilogue
(`+0x70b8 .. +0x70ec`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNtt

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepProp StackBelow emp regsOwn ptsTo ptsToUninit ptsTo_append ptsToUninit_add)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RelocSite)
open LibsignalBinary.Generated.Crypto (rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom libcrux_ml_kem_cst16_off430Atom libcrux_ml_kem_cst16_off440Atom libcrux_ml_kem_cst16_off450Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768DecodePure (SampleNttSubCtx decapsCtx_neonCode decapsCtx_sampleNttSubCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len zetasAtom Decaps768Placement Decaps768LoadedCtx
  reaches_with_subCtx reaches_forget_ptsTo poly16ToBytes poly16ToBytes_length poly16ToBytes_bytesToPoly16
  vec32SlotsFrom vec16PairsFrom ptsTo_vec32ToBytes_eq_slots16 ptsTo_vec32ToBytes_eq_pairs32 uninitSlots ptsToUninit_eq_uninitSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (step_decaps_memcpy_uninit step_decaps_memset_uninit)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttInit (add_eq_hadd)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttRefill (step_sample_row_to_4060)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNttSponge (rhoDupSlots decapsSampleConstKeep decapsSampleConstSlots decapsOuterRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc (subRelId subAtomRel shiftPlSub codeAtomLoaded_subslice)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue (seedDupVec)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase (uninit_split_at leBytes128_pair_32 sampleMatrixWith_getD_3_true sampleMatrixPoly3_of_clamped256)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopRejEncDec (orr_11_eq_add_11)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (RejSlotClampedInv packHalfwordsLE packHalfwordsLE_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (Poly16 bytesToPoly16 sampleNtt shake128FirstBlocks parseRej12Candidates Shake128MatrixTerminates)

/-! ## 1. Sub-Atom Slices, Pure `sampleNtt` Bridge, & Constant-Slot Reclamation -/

private theorem sp_off_bnd {sp : BitVec 64} (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (off len : Nat) (hle : off + len ≤ 0x6560 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [h264] at hsp_bnd ⊢; omega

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

private def winSetupCopy : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x3fd0 0x324

private theorem winSetupCopy_eq :
    winSetupCopy = (decapsulateNeonAtom.bytes.drop 0x3fd0).take 0x324 :=
  fast_slice_eq rfl rfl

private theorem setupCopy_slice_eq (sub : List (BitVec 8)) {off len : Nat}
    (hbound : off + len ≤ 0x324)
    (hsub : sub = (winSetupCopy.drop off).take len) :
    sub = (decapsulateNeonAtom.bytes.drop (0x3fd0 + off)).take len := by
  rw [hsub, winSetupCopy_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega)]

private def winEpi : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x70b8 0x34

private theorem winEpi_eq :
    winEpi = (decapsulateNeonAtom.bytes.drop 0x70b8).take 0x34 :=
  fast_slice_eq rfl rfl

private theorem epi_slice_eq (sub : List (BitVec 8)) {off len : Nat}
    (hbound : off + len ≤ 0x34)
    (hsub : sub = (winEpi.drop off).take len) :
    sub = (decapsulateNeonAtom.bytes.drop (0x70b8 + off)).take len := by
  rw [hsub, winEpi_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega)]

private theorem epi_word32_eq {off : Nat} {w : BitVec 32}
    (hbound : off + 4 ≤ 0x34)
    (hw : Arm64.word32OfBytesLE winEpi off = w) :
    Arm64.word32OfBytesLE decapsulateNeonAtom.bytes (0x70b8 + off) = w := by
  have htake : (decapsulateNeonAtom.bytes.drop (0x70b8 + off)).take 4 =
      (winEpi.drop off).take 4 := by
    rw [winEpi_eq, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  have hget : ∀ k, k < 4 →
      decapsulateNeonAtom.bytes.getD (0x70b8 + off + k) 0#8 = winEpi.getD (off + k) 0#8 := by
    intro k hk
    have h1 := congrArg (fun l => l.getD k 0#8) htake
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hk] using h1
  have h0 : decapsulateNeonAtom.bytes.getD (0x70b8 + off) 0#8 = winEpi.getD off 0#8 := by
    simpa only [Nat.add_zero] using hget 0 (by decide)
  rw [← hw]
  unfold Arm64.word32OfBytesLE
  simp only [h0, hget 1 (by decide), hget 2 (by decide), hget 3 (by decide)]

private theorem epi_memcpy_hw :
    Arm64.word32OfBytesLE decapsulateNeonAtom.bytes 0x70d4 &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [epi_word32_eq (off := 0x1c) (w := Arm64.word32OfBytesLE winEpi 0x1c) (by decide) rfl]
  decide

private theorem epi_memset_hw :
    Arm64.word32OfBytesLE decapsulateNeonAtom.bytes 0x70e8 &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [epi_word32_eq (off := 0x30) (w := Arm64.word32OfBytesLE winEpi 0x30) (by decide) rfl]
  decide

private def segSetupBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x3fd0 0x90
private def segSetupRelocs : List RelocSite :=
  slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x3fd0 0x90
private def segSetup : CodeAtom := subAtomRel 370 segSetupBytes segSetupRelocs
private def rowCopyBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x4060 0x294
private def epi0Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x70b8 0x1c
private def epi1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x70d8 0x10

private theorem cal_segSetup_ro (pl : LinkPlacement) :
    let plS := shiftPlSub pl (subRelId 370) decapsulateNeonAtom.id 0x3fd0
    Decaps768LoadedCtx pl ⊢
      CodeAtomLoaded segSetup plS ∗
      ptsTo (plS.atomAddr libcrux_ml_kem_cst16_off430Atom.id) .discarded libcrux_ml_kem_cst16_off430Atom.bytes ∗
      ptsTo (plS.atomAddr libcrux_ml_kem_cst16_off440Atom.id) .discarded libcrux_ml_kem_cst16_off440Atom.bytes ∗
      ptsTo (plS.atomAddr libcrux_ml_kem_cst16_off450Atom.id) .discarded libcrux_ml_kem_cst16_off450Atom.bytes := by
  intro plS
  have hSub : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded segSetup plS :=
    (decapsCtx_neonCode pl).trans
      (codeAtomLoaded_subslice (idx := 370) (start := 0x3fd0) (len := 0x90)
        (bs := segSetupBytes) (rels := segSetupRelocs)
        (setupCopy_slice_eq segSetupBytes (off := 0) (len := 0x90) (by decide) (fast_slice_eq rfl rfl)) rfl
        (hbnd := by rw [decapsulateNeonAtom_len]; decide))
  have hRo : Decaps768LoadedCtx pl ⊢
      ptsTo (plS.atomAddr libcrux_ml_kem_cst16_off430Atom.id) .discarded libcrux_ml_kem_cst16_off430Atom.bytes ∗
      ptsTo (plS.atomAddr libcrux_ml_kem_cst16_off440Atom.id) .discarded libcrux_ml_kem_cst16_off440Atom.bytes ∗
      ptsTo (plS.atomAddr libcrux_ml_kem_cst16_off450Atom.id) .discarded libcrux_ml_kem_cst16_off450Atom.bytes := by
    refine (decapsCtx_sampleNttSubCtx pl).trans ?_
    dsimp only [SampleNttSubCtx, plS, shiftPlSub]; sep_cancel
  rw [AtomSep.pers_dup (Decaps768LoadedCtx pl)]
  exact AtomSep.sepConj_mono hSub hRo

private theorem cal_row_copy (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 371 rowCopyBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4060#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 371) (start := 0x4060) (len := 0x294)
    (setupCopy_slice_eq rowCopyBytes (off := 0x90) (len := 0x294) (by decide) (fast_slice_eq rfl rfl))
    (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))

private theorem cal_epi0 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 372 epi0Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x70b8#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 372) (start := 0x70b8) (len := 0x1c)
    (epi_slice_eq epi0Bytes (off := 0) (len := 0x1c) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))

private theorem cal_epi1 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 373 epi1Bytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x70d8#64)) :=
  (decapsCtx_neonCode pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 373) (start := 0x70d8) (len := 0x10)
    (epi_slice_eq epi1Bytes (off := 0x20) (len := 0x10) (by decide) (by decide))
    (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) (by decide))

attribute [local irreducible] Decaps768LoadedCtx List.replicate

private theorem sampleNttPoly_of_clamped256 {rho : List (BitVec 8)} (hrho : rho.length = 32)
    {r c extra : Nat} (hr : r < 3) (hc : c < 3) {hws : List (BitVec 16)}
    (hinv : RejSlotClampedInv
      (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c]) (extra + 3))) 256 hws) :
    ∃ (a : Poly16) (tail : List (BitVec 8)),
      tail.length = 32 ∧ packHalfwordsLE hws = poly16ToBytes a ++ tail ∧
      PolyBounded16 3328 a ∧ PolyRepresents a (sampleNtt (rho ++ [BitVec.ofNat 8 r, BitVec.ofNat 8 c])) := by
  obtain ⟨_, hbnd, hrep⟩ := sampleMatrixPoly3_of_clamped256 hrho hc hr hinv
  rw [sampleMatrixWith_getD_3_true hrho hc hr] at hrep
  have hlen544 : (packHalfwordsLE hws).length = 544 := by rw [packHalfwordsLE_length, hinv.1.1]
  have htake512 : ((packHalfwordsLE hws).take 512).length = 512 := by rw [List.length_take, hlen544]; decide
  let a := bytesToPoly16 ((packHalfwordsLE hws).take 512)
  let tail := (packHalfwordsLE hws).drop 512
  refine ⟨a, tail, by dsimp [tail]; rw [List.length_drop, hlen544], ?_, hbnd, hrep⟩
  dsimp only [a, tail]; rw [poly16ToBytes_bytesToPoly16 htake512, List.take_append_drop]

private theorem reaches_forget_constSlots {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {rho : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit (sp + 0xb0#64) 0x190 ∗ R) post) :
    Reaches onExit pc (decapsSampleConstSlots sp rho ∗ R) post := by
  unfold decapsSampleConstSlots decapsSampleConstKeep rhoDupSlots
  refine reaches_forget_ptsTo (addr := sp + 0xb8#64) (bs := leBytes64 (sp + 0x5d18#64)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := sp + 0xc0#64) (bs := libcrux_ml_kem_cst16_off450Atom.bytes) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := sp + 0xd0#64) (bs := libcrux_ml_kem_cst16_off440Atom.bytes) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := sp + 0xe8#64) (bs := leBytes64 ((sp + 0x5800#64) + 11#64)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := sp + 0xf0#64) (bs := leBytes64 (sp + 0x34d0#64)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := sp + 0xf8#64) (bs := leBytes64 (sp + 0x5908#64)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x1f0#64) (bs := libcrux_ml_kem_cst16_off430Atom.bytes) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x200#64) (bs := leBytes128 (seedDupVec rho 3)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x210#64) (bs := leBytes128 (seedDupVec rho 2)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x220#64) (bs := leBytes128 (seedDupVec rho 1)) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x230#64) (bs := leBytes128 (seedDupVec rho 0)) (by sep_frame; exact Entails.rfl) ?_
  rw [show libcrux_ml_kem_cst16_off450Atom.bytes.length = 16 from rfl,
      show libcrux_ml_kem_cst16_off440Atom.bytes.length = 16 from rfl,
      show libcrux_ml_kem_cst16_off430Atom.bytes.length = 16 from rfl,
      AtomSep.length_leBytes64, AtomSep.length_leBytes128]
  have hcomb : ptsToUninit (sp + 0xb0#64) 0x190 =
      (ptsToUninit (sp + 0xb0#64) 8 ∗ ptsToUninit (sp + 0xb8#64) 8 ∗ ptsToUninit (sp + 0xc0#64) 16 ∗
       ptsToUninit (sp + 0xd0#64) 16 ∗ ptsToUninit (sp + 0xe0#64) 8 ∗ ptsToUninit (sp + 0xe8#64) 8 ∗
       ptsToUninit (sp + 0xf0#64) 8 ∗ ptsToUninit (sp + 0xf8#64) 8 ∗ ptsToUninit (sp + 0x100#64) 0xf0 ∗
       ptsToUninit (sp + 0x1f0#64) 16 ∗ ptsToUninit (sp + 0x200#64) 16 ∗ ptsToUninit (sp + 0x210#64) 16 ∗
       ptsToUninit (sp + 0x220#64) 16 ∗ ptsToUninit (sp + 0x230#64) 16) := by
    rw [uninit_split_at sp 0xb0 8 0x188 (by decide), uninit_split_at sp 0xb8 8 0x180 (by decide),
        uninit_split_at sp 0xc0 16 0x170 (by decide), uninit_split_at sp 0xd0 16 0x160 (by decide),
        uninit_split_at sp 0xe0 8 0x158 (by decide), uninit_split_at sp 0xe8 8 0x150 (by decide),
        uninit_split_at sp 0xf0 8 0x148 (by decide), uninit_split_at sp 0xf8 8 0x140 (by decide),
        uninit_split_at sp 0x100 0xf0 0x50 (by decide), uninit_split_at sp 0x1f0 16 0x40 (by decide),
        uninit_split_at sp 0x200 16 0x30 (by decide), uninit_split_at sp 0x210 16 0x20 (by decide),
        uninit_split_at sp 0x220 16 16 (by decide)]
  exact Reaches.mono_pre (by rw [hcomb]; sep_perm) hcont

/-! ## 2. Setup (`+0x3fd0 -> +0x42f4`) -/

private theorem lane64_w128_0 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE bs off) 0 = word64OfBytesLE bs off := by
  dsimp only [lane64, word128OfBytesLE]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', show 64 * (0 : Fin 2).val + k = k from Nat.zero_add k, BitVec.getLsbD_append]
  simp [hk]

private theorem lane64_w128_1 (bs : List (BitVec 8)) (off : Nat) :
    lane64 (word128OfBytesLE bs off) 1 = word64OfBytesLE bs (off + 8) := by
  dsimp only [lane64, word128OfBytesLE]; apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_extractLsb', show 64 * (1 : Fin 2).val + k = 64 + k from rfl, BitVec.getLsbD_append]
  simp [hk]

theorem step_sample_setup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) {rb : MachineRegs} {sp dkPtr : BitVec 64}
    {dqDk : Dfrac} {dkBs rho : List (BitVec 8)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hdk_len : dkBs.length = 2400) (hdk_bnd : dkPtr.toNat + 2400 ≤ 2 ^ 64)
    (hrho_eq : (dkBs.drop 2304).take 32 = rho)
    (hsp_align : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx22 : rb.x22 = pl.atomAddr zetasAtom.id)
    (hx24 : rb.x24 = sp + 0x16b0#64) (hx25 : rb.x25 = sp + 0x5268#64)
    (hx28 : rb.x28 = sp + 0x5160#64) (hx29 : rb.x29 = sp + 0x6500#64)
    (hcont : ∀ rbP : MachineRegs,
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)
        (Decaps768LoadedCtx pl ∗ regsOwn (decapsOuterRegs rbP pl sp 0#64) ∗
          ptsTo dkPtr dqDk dkBs ∗ decapsSampleConstSlots sp rho ∗
          ptsToUninit (sp + 0x260#64) 0x6f0 ∗ Q) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x3fd0#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo dkPtr dqDk dkBs ∗ ptsToUninit (sp + 0xb0#64) 0x40 ∗
        ptsTo (sp + 0xf0#64) .full (leBytes64 (sp + 0x34d0#64)) ∗
        ptsTo (sp + 0xf8#64) .full (leBytes64 (sp + 0x5908#64)) ∗
        ptsToUninit (sp + 0x100#64) 0x140 ∗ ptsToUninit (sp + 0x260#64) 0x5c0 ∗
        ptsTo (sp + 0x820#64) .full (leBytes64 dkPtr) ∗
        ptsToUninit (sp + 0x828#64) 0x128 ∗ Q) post := by
  have hrho : rho.length = 32 := by rw [← hrho_eq]; simp [List.length_take, List.length_drop, hdk_len]
  have hdk_split : ptsTo dkPtr dqDk dkBs =
      (ptsTo dkPtr dqDk (dkBs.take 2304) ∗
       ptsTo (dkPtr + 0x900#64) dqDk (leBytes128 (word128OfBytesLE rho 0)) ∗
       ptsTo (dkPtr + 0x910#64) dqDk (leBytes128 (word128OfBytesLE rho 16)) ∗
       ptsTo (dkPtr + 0x920#64) dqDk (dkBs.drop 2336)) := by
    have h1 := (List.take_append_drop 2304 dkBs).symm
    have h2 := (List.take_append_drop 32 (dkBs.drop 2304)).symm; rw [List.drop_drop] at h2
    have hpre : (dkBs.take 2304).length = 2304 := by simp [hdk_len]
    have hsuf : (dkBs.drop 2336).length = 64 := by simp [List.length_drop, hdk_len]
    have hdk_eq : dkBs = dkBs.take 2304 ++ (leBytes128 (word128OfBytesLE rho 0) ++
        (leBytes128 (word128OfBytesLE rho 16) ++ dkBs.drop 2336)) := by
      rw [← List.append_assoc (leBytes128 _) (leBytes128 _) _, leBytes128_pair_32 hrho, ← hrho_eq, ← h2, ← h1]
    have hl0 : (leBytes128 (word128OfBytesLE rho 0)).length = 16 := AtomSep.length_leBytes128 _
    have hl1 : (leBytes128 (word128OfBytesLE rho 16)).length = 16 := AtomSep.length_leBytes128 _
    conv_lhs => rw [hdk_eq]
    rw [ptsTo_append (by rw [hpre, List.length_append, List.length_append, hl0, hl1, hsuf]; decide),
        ptsTo_append (by rw [hl0, List.length_append, hl1, hsuf]; decide),
        ptsTo_append (by rw [hl1, hsuf]; decide), hpre, hl0, hl1]
    have ha1 : dkPtr + 2304#64 + 16#64 = dkPtr + 0x910#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have ha2 : dkPtr + 0x910#64 + 16#64 = dkPtr + 0x920#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha1, ha2]
  have hdk900_bnd : (dkPtr + 0x900#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change dkPtr.toNat + 2304 < 2 ^ 64; omega)]
    change dkPtr.toNat + 2304 + 16 ≤ 2 ^ 64; omega
  have hdk910_bnd : (dkPtr + 0x910#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change dkPtr.toNat + 2320 < 2 ^ 64; omega)]
    change dkPtr.toNat + 2320 + 16 ≤ 2 ^ 64; omega
  have hsp_b0 : ptsToUninit (sp + 0xb0#64) 0x40 =
      (ptsToUninit (sp + 0xb0#64) 8 ∗ ptsToUninit (sp + 0xb8#64) 8 ∗ ptsToUninit (sp + 0xc0#64) 16 ∗
       ptsToUninit (sp + 0xd0#64) 16 ∗ ptsToUninit (sp + 0xe0#64) 8 ∗ ptsToUninit (sp + 0xe8#64) 8) := by
    rw [uninit_split_at sp 0xb0 8 56 (by decide), uninit_split_at sp 0xb8 8 48 (by decide),
        uninit_split_at sp 0xc0 16 32 (by decide), uninit_split_at sp 0xd0 16 16 (by decide),
        uninit_split_at sp 0xe0 8 8 (by decide)]
  have hsp_100 : ptsToUninit (sp + 0x100#64) 0x140 =
      (ptsToUninit (sp + 0x100#64) 0xf0 ∗ ptsToUninit (sp + 0x1f0#64) 16 ∗
       ptsToUninit (sp + 0x200#64) 32 ∗ ptsToUninit (sp + 0x220#64) 32) := by
    rw [uninit_split_at sp 0x100 0xf0 80 (by decide), uninit_split_at sp 0x1f0 16 64 (by decide),
        uninit_split_at sp 0x200 32 32 (by decide)]
  rw [hdk_split, hsp_b0, hsp_100]
  let plS := shiftPlSub pl (subRelId 370) decapsulateNeonAtom.id 0x3fd0
  have ⟨h430_al, h430_bd⟩ : (plS.atomAddr libcrux_ml_kem_cst16_off430Atom.id).toNat % 16 = 0 ∧
      (plS.atomAddr libcrux_ml_kem_cst16_off430Atom.id).toNat + 16 ≤ 2 ^ 64 :=
    of_decide_eq_true (List.all_eq_true.mp hpl.rodata16_ok libcrux_ml_kem_cst16_off430Atom.id (by decide))
  have ⟨h440_al, h440_bd⟩ : (plS.atomAddr libcrux_ml_kem_cst16_off440Atom.id).toNat % 16 = 0 ∧
      (plS.atomAddr libcrux_ml_kem_cst16_off440Atom.id).toNat + 16 ≤ 2 ^ 64 :=
    of_decide_eq_true (List.all_eq_true.mp hpl.rodata16_ok libcrux_ml_kem_cst16_off440Atom.id (by decide))
  have ⟨h450_al, h450_bd⟩ : (plS.atomAddr libcrux_ml_kem_cst16_off450Atom.id).toNat % 16 = 0 ∧
      (plS.atomAddr libcrux_ml_kem_cst16_off450Atom.id).toNat + 16 ≤ 2 ^ 64 :=
    of_decide_eq_true (List.all_eq_true.mp hpl.rodata16_ok libcrux_ml_kem_cst16_off450Atom.id (by decide))
  refine reaches_with_subCtx (cal_segSetup_ro pl) ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x3fd0#64 = plS.atomAddr segSetup.id by
    simp [plS, segSetup, subAtomRel, shiftPlSub]]
  rw [show rb = { rb with
      sp := sp, x22 := pl.atomAddr zetasAtom.id, x24 := sp + 0x16b0#64,
      x25 := sp + 0x5268#64, x28 := sp + 0x5160#64, x29 := sp + 0x6500#64 } by
    cases rb; simp_all]
  ntt768_chunk_steps (latch := false) to 0x8c
  sym_step
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  have hpc_exit : plS.atomAddr segSetup.id + 0x324#64 = pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64 := by
    simp only [plS, segSetup, subAtomRel, shiftPlSub, beq_self_eq_true, ↓reduceIte]
    rw [BitVec.add_assoc]; rfl
  rw [hpc_exit]
  repeat rw [add_eq_hadd]
  repeat rw [BitVec.add_assoc]; dsimp only [BitVec.reduceAdd]
  have horr1 : (sp + 0x5800#64) ||| 11#64 = (sp + 0x5800#64) + 11#64 :=
    orr_11_eq_add_11 (by rw [BitVec.toNat_add, show (0x5800#64 : BitVec 64).toNat = 22528 from rfl]; omega)
  have horr2 : (sp + 0x5160#64) ||| 11#64 = (sp + 0x5160#64) + 11#64 :=
    orr_11_eq_add_11 (by rw [BitVec.toNat_add, show (0x5160#64 : BitVec 64).toNat = 20832 from rfl]; omega)
  simp only [horr1, horr2, lane64_w128_0, lane64_w128_1, Nat.zero_add, show 16 + 8 = 24 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 11#64) = 11#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 544#64) = 544#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 256#64) = 256#64 from rfl]
  rw [show leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off430Atom.bytes 0) = libcrux_ml_kem_cst16_off430Atom.bytes by decide,
      show leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off440Atom.bytes 0) = libcrux_ml_kem_cst16_off440Atom.bytes by decide,
      show leBytes128 (word128OfBytesLE libcrux_ml_kem_cst16_off450Atom.bytes 0) = libcrux_ml_kem_cst16_off450Atom.bytes by decide]
  have hs200 : ptsTo (sp + 0x200#64) .full (leBytes128 (seedDupVec rho 3) ++ leBytes128 (seedDupVec rho 2)) =
      (ptsTo (sp + 0x200#64) .full (leBytes128 (seedDupVec rho 3)) ∗ ptsTo (sp + 0x210#64) .full (leBytes128 (seedDupVec rho 2))) := by
    rw [ptsTo_append (by simp), AtomSep.length_leBytes128,
        show (sp + 0x200#64) + BitVec.ofNat 64 16 = sp + 0x210#64 by rw [BitVec.add_assoc]; rfl]
  have hs220 : ptsTo (sp + 0x220#64) .full (leBytes128 (seedDupVec rho 1) ++ leBytes128 (seedDupVec rho 0)) =
      (ptsTo (sp + 0x220#64) .full (leBytes128 (seedDupVec rho 1)) ∗ ptsTo (sp + 0x230#64) .full (leBytes128 (seedDupVec rho 0))) := by
    rw [ptsTo_append (by simp), AtomSep.length_leBytes128,
        show (sp + 0x220#64) + BitVec.ofNat 64 16 = sp + 0x230#64 by rw [BitVec.add_assoc]; rfl]
  dsimp only [seedDupVec] at hs200 hs220
  simp only [Nat.mul_zero, Nat.mul_one, show 8 * 2 = 16 from rfl, show 8 * 3 = 24 from rfl] at hs200 hs220
  sep_rw [hs200, hs220]
  refine reaches_forget_ptsTo (addr := sp + 0x820#64) (bs := leBytes64 dkPtr) (by sep_frame; exact Entails.rfl) ?_
  rw [AtomSep.length_leBytes64]
  have hm260 : (ptsToUninit (sp + 0x260#64) 0x5c0 ∗ ptsToUninit (sp + 0x820#64) 8 ∗ ptsToUninit (sp + 0x828#64) 0x128) =
      ptsToUninit (sp + 0x260#64) 0x6f0 := by
    rw [uninit_split_at sp 0x260 0x5c0 0x130 (by decide), uninit_split_at sp 0x820 8 0x128 (by decide)]
  grab_regs_own rbEnd
  have hrb_eq : rbEnd = decapsOuterRegs rbEnd pl sp 0#64 := by
    dsimp only [rbEnd, decapsOuterRegs]; repeat rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre ?_ (hcont rbEnd)
  rw [← hrb_eq, hdk_split, ← hm260]
  unfold decapsSampleConstSlots decapsSampleConstKeep rhoDupSlots seedDupVec
  simp only [Nat.mul_zero, Nat.mul_one, show 8 * 2 = 16 from rfl, show 8 * 3 = 24 from rfl]
  sep_cancel

/-! ## 3. Per-Row `512`-Byte Column Extraction (`+0x4060 -> +0x42f4 ∨ +0x70b8`) -/

private theorem regs_set_x9 (r : MachineRegs) (v : BitVec 64) (h : r.x9 = v) :
    r = { r with x9 := v } := by
  cases r; dsimp only at h; subst h; rfl

private theorem poly_row_ptsTo_split (rowBase : BitVec 64) (a0 a1 a2 : Poly16) :
    ptsTo rowBase .full (poly16ToBytes a0 ++ poly16ToBytes a1 ++ poly16ToBytes a2) =
      (ptsTo rowBase .full (poly16ToBytes a0) ∗ ptsTo (rowBase + 0x200#64) .full (poly16ToBytes a1) ∗
       ptsTo (rowBase + 0x400#64) .full (poly16ToBytes a2)) := by
  rw [List.append_assoc, ptsTo_append (by simp [poly16ToBytes_length]),
      ptsTo_append (by simp [poly16ToBytes_length]), poly16ToBytes_length, poly16ToBytes_length]
  have ha : rowBase + 512#64 + 512#64 = rowBase + 0x400#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha]

private theorem reaches_uninit_poly512_pairs {onExit : ProcessOutcome → Prop} {pc base : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ f : Fin 32 → BitVec 128, Reaches onExit pc (vec16PairsFrom base .full f 0 16 ∗ P) post) :
    Reaches onExit pc (ptsToUninit base 512 ∗ P) post :=
  AtomSep.Reaches.materialize_uninit base 512 fun bs hbs => by
    let p : Poly16 := bytesToPoly16 bs
    have hpb : poly16ToBytes p = bs := poly16ToBytes_bytesToPoly16 hbs
    rw [← hpb, show poly16ToBytes p = Decaps768Defs.vec32ToBytes (PolyVec128 p) from rfl,
        ptsTo_vec32ToBytes_eq_pairs32]
    exact h (PolyVec128 p)

private theorem reaches_uninit_poly512_slots {onExit : ProcessOutcome → Prop} {pc base : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ f : Fin 32 → BitVec 128, Reaches onExit pc (vec32SlotsFrom base .full f 0 32 ∗ P) post) :
    Reaches onExit pc (ptsToUninit base 512 ∗ P) post :=
  AtomSep.Reaches.materialize_uninit base 512 fun bs hbs => by
    let p : Poly16 := bytesToPoly16 bs
    have hpb : poly16ToBytes p = bs := poly16ToBytes_bytesToPoly16 hbs
    rw [← hpb, show poly16ToBytes p = Decaps768Defs.vec32ToBytes (PolyVec128 p) from rfl,
        ptsTo_vec32ToBytes_eq_slots16]
    exact h (PolyVec128 p)

set_option maxHeartbeats 800000 in
attribute [local irreducible] PolyVec128 rhoDupSlots in
theorem step_row_copy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rbDone : MachineRegs} {sp rowBase : BitVec 64} {r extra : Nat}
    {rho : List (BitVec 8)} {hws0 hws1 hws2 : List (BitVec 16)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hr : r < 3) (hrho : rho.length = 32)
    (hrow : rowBase = sp + BitVec.ofNat 64 (0x34d0 + 0x600 * r))
    (hsp : rbDone.sp = sp) (hx8 : rbDone.x8 = BitVec.ofNat 64 (r + 1))
    (hx19 : rbDone.x19 = 544#64) (hx20 : rbDone.x20 = BitVec.ofNat 64 r)
    (hx21 : rbDone.x21 = pl.atomAddr keccakRcAtom.id) (hx22 : rbDone.x22 = pl.atomAddr zetasAtom.id)
    (hx23 : rbDone.x23 = (sp + 0x5160#64) + 11#64) (hx24 : rbDone.x24 = sp + 0x16b0#64)
    (hx25 : rbDone.x25 = sp + 0x5268#64) (hx26 : rbDone.x26 = 256#64)
    (hx27 : rbDone.x27 = sp + 0x4b60#64) (hx28 : rbDone.x28 = sp + 0x5160#64)
    (hx29 : rbDone.x29 = sp + 0x6500#64)
    (hcl0 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 0#8]) (extra + 3))) 256 hws0)
    (hcl1 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 1#8]) (extra + 3))) 256 hws1)
    (hcl2 : RejSlotClampedInv (parseRej12Candidates (shake128FirstBlocks (rho ++ [BitVec.ofNat 8 r, 2#8]) (extra + 3))) 256 hws2)
    (hnextRow : r < 2 → ∀ (a0 a1 a2 : Poly16) (rbNext : MachineRegs),
      PolyBounded16 3328 a0 → PolyRepresents a0 (sampleNtt (rho ++ [BitVec.ofNat 8 r, 0#8])) →
      PolyBounded16 3328 a1 → PolyRepresents a1 (sampleNtt (rho ++ [BitVec.ofNat 8 r, 1#8])) →
      PolyBounded16 3328 a2 → PolyRepresents a2 (sampleNtt (rho ++ [BitVec.ofNat 8 r, 2#8])) →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64)
        (Decaps768LoadedCtx pl ∗ regsOwn (decapsOuterRegs rbNext pl sp (BitVec.ofNat 64 (r + 1))) ∗
          decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x260#64) 0x6f0 ∗
          ptsToUninit (sp + 0x16b0#64) 0x660 ∗ ptsToUninit (sp + 0x4b60#64) 0x18 ∗
          ptsTo rowBase .full (poly16ToBytes a0 ++ poly16ToBytes a1 ++ poly16ToBytes a2) ∗ Q) post)
    (hlastRow : r = 2 → ∀ (a0 a1 a2 : Poly16) (rbExit : MachineRegs),
      PolyBounded16 3328 a0 → PolyRepresents a0 (sampleNtt (rho ++ [2#8, 0#8])) →
      PolyBounded16 3328 a1 → PolyRepresents a1 (sampleNtt (rho ++ [2#8, 1#8])) →
      PolyBounded16 3328 a2 → PolyRepresents a2 (sampleNtt (rho ++ [2#8, 2#8])) →
      rbExit.sp = sp → rbExit.x22 = pl.atomAddr zetasAtom.id → rbExit.x29 = sp + 0x6500#64 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x70b8#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbExit ∗
          decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x260#64) 0x6f0 ∗
          ptsToUninit (sp + 0x16b0#64) 0x660 ∗ ptsToUninit (sp + 0x4b60#64) 0x18 ∗
          ptsTo rowBase .full (poly16ToBytes a0 ++ poly16ToBytes a1 ++ poly16ToBytes a2) ∗ Q) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x4060#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rbDone ∗ decapsSampleConstSlots sp rho ∗
        ptsToUninit (sp + 0x260#64) 0x6f0 ∗
        ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0) ∗ ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1) ∗
        ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2) ∗ ptsTo (sp + 0x4b60#64) .full (leBytes64 256#64) ∗
        ptsTo (sp + 0x4b68#64) .full (leBytes64 256#64) ∗ ptsTo (sp + 0x4b70#64) .full (leBytes64 256#64) ∗
        ptsToUninit rowBase 0x600 ∗ Q) post := by
  obtain ⟨a0, tl0, htl0, hp0, hb0, hr0⟩ := sampleNttPoly_of_clamped256 hrho hr (by decide : 0 < 3) hcl0
  obtain ⟨a1, tl1, htl1, hp1, hb1, hr1⟩ := sampleNttPoly_of_clamped256 hrho hr (by decide : 1 < 3) hcl1
  obtain ⟨a2, tl2, htl2, hp2, hb2, hr2⟩ := sampleNttPoly_of_clamped256 hrho hr (by decide : 2 < 3) hcl2
  have hrow_align : rowBase.toNat % 16 = 0 := by
    have h264 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    subst hrow; rw [h264] at hsp_bnd
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
      (rw [BitVec.toNat_add, BitVec.toNat_ofNat, h264]; omega)
  have hrow_bnd : rowBase.toNat + 0x600 ≤ 2 ^ 64 := by
    subst hrow
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
      exact sp_off_bnd hsp_bnd _ 0x600 (by decide)
  have hs0 : ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0) =
      (vec32SlotsFrom (sp + 0x16b0#64) .full (PolyVec128 a0) 0 32 ∗
       ptsTo (sp + 0x18b0#64) .full tl0) := by
    rw [hp0, ptsTo_append (by rw [poly16ToBytes_length, htl0]; decide), poly16ToBytes_length,
        show (sp + 0x16b0#64) + 512#64 = sp + 0x18b0#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
        ← ptsTo_vec32ToBytes_eq_slots16]; rfl
  have hs1 : ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1) =
      (vec32SlotsFrom (sp + 0x18d0#64) .full (PolyVec128 a1) 0 32 ∗
       ptsTo (sp + 0x1ad0#64) .full tl1) := by
    rw [hp1, ptsTo_append (by rw [poly16ToBytes_length, htl1]; decide), poly16ToBytes_length,
        show (sp + 0x18d0#64) + 512#64 = sp + 0x1ad0#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
        ← ptsTo_vec32ToBytes_eq_slots16]; rfl
  have hs2 : ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2) =
      (vec32SlotsFrom (sp + 0x1af0#64) .full (PolyVec128 a2) 0 32 ∗
       ptsTo (sp + 0x1cf0#64) .full tl2) := by
    rw [hp2, ptsTo_append (by rw [poly16ToBytes_length, htl2]; decide), poly16ToBytes_length,
        show (sp + 0x1af0#64) + 512#64 = sp + 0x1cf0#64 by rw [BitVec.add_assoc, ← BitVec.ofNat_add],
        ← ptsTo_vec32ToBytes_eq_slots16]; rfl
  have hdst_split3 : ptsToUninit rowBase 0x600 =
      (ptsToUninit rowBase 512 ∗ ptsToUninit (rowBase + 0x200#64) 512 ∗ ptsToUninit (rowBase + 0x400#64) 512) := by
    rw [show (0x600 : Nat) = 512 + 1024 from rfl, ptsToUninit_add (by decide),
        show (1024 : Nat) = 512 + 512 from rfl, ptsToUninit_add (by decide),
        show rowBase + 512#64 + 512#64 = rowBase + 0x400#64 by rw [BitVec.add_assoc]; rfl]
  rw [hdst_split3]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) (reaches_uninit_poly512_pairs (base := rowBase) fun d0 => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) (reaches_uninit_poly512_pairs (base := rowBase + 0x200#64) fun d1 => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) (reaches_uninit_poly512_slots (base := rowBase + 0x400#64) fun d2 => ?_)
  rw [hs0, hs1, hs2]
  dsimp only [vec32SlotsFrom, vec16PairsFrom]
  simp only [BitVec.add_assoc, BitVec.add_zero, ← BitVec.ofNat_add, Nat.reduceAdd, Nat.reduceMul, AtomSep.sepConj_emp]
  unfold decapsSampleConstSlots decapsSampleConstKeep
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) (reaches_with_subCtx (cal_row_copy pl) ?_)
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x4060#64 =
      (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4060#64)).atomAddr (subAtom 371 rowCopyBytes).id from rfl]
  rw [show rbDone = { rbDone with
      sp := sp, x8 := BitVec.ofNat 64 (r + 1), x19 := 544#64, x20 := BitVec.ofNat 64 r,
      x21 := pl.atomAddr keccakRcAtom.id, x22 := pl.atomAddr zetasAtom.id,
      x23 := (sp + 0x5160#64) + 11#64, x24 := sp + 0x16b0#64, x25 := sp + 0x5268#64,
      x26 := 256#64, x27 := sp + 0x4b60#64, x28 := sp + 0x5160#64, x29 := sp + 0x6500#64 } by
    cases rbDone; dsimp only at hsp hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29
    subst hsp hx8 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29; rfl]
  ntt768_chunk_steps (latch := false) to 0x18
  grab_regs_own rbMadd
  have hrb_madd : rbMadd = { rbMadd with x9 := rowBase } :=
    regs_set_x9 rbMadd rowBase (by
      dsimp only [rbMadd]; subst hrow
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> bv_omega)
  conv in regsOwn _ => change regsOwn rbMadd; rw [hrb_madd]
  dsimp only [rbMadd]
  ntt768_chunk_steps (latch := false) to 0x290
  have hout0 : ptsTo rowBase .full (poly16ToBytes a0) = vec16PairsFrom rowBase .full (PolyVec128 a0) 0 16 :=
    ptsTo_vec32ToBytes_eq_pairs32 rowBase .full (PolyVec128 a0)
  have hout1 : ptsTo (rowBase + 0x200#64) .full (poly16ToBytes a1) =
      vec16PairsFrom (rowBase + 0x200#64) .full (PolyVec128 a1) 0 16 :=
    ptsTo_vec32ToBytes_eq_pairs32 (rowBase + 0x200#64) .full (PolyVec128 a1)
  have hout2 : ptsTo (rowBase + 0x400#64) .full (poly16ToBytes a2) =
      vec32SlotsFrom (rowBase + 0x400#64) .full (PolyVec128 a2) 0 32 :=
    ptsTo_vec32ToBytes_eq_slots16 (rowBase + 0x400#64) .full (PolyVec128 a2)
  have hm16b0 : (ptsToUninit (sp + 0x16b0#64) 544 ∗ ptsToUninit (sp + 0x18d0#64) 544 ∗ ptsToUninit (sp + 0x1af0#64) 544) =
      ptsToUninit (sp + 0x16b0#64) 0x660 := by
    rw [uninit_split_at sp 0x16b0 544 1088 (by decide), uninit_split_at sp 0x18d0 544 544 (by decide)]
  have hm4b60 : (ptsToUninit (sp + 0x4b60#64) 8 ∗ ptsToUninit (sp + 0x4b68#64) 8 ∗ ptsToUninit (sp + 0x4b70#64) 8) =
      ptsToUninit (sp + 0x4b60#64) 0x18 := by
    rw [uninit_split_at sp 0x4b60 8 16 (by decide), uninit_split_at sp 0x4b68 8 8 (by decide)]
  grab_regs_own rbPreBr
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded (subAtom 371 rowCopyBytes) (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4060#64)) ∗
      regsOwn rbPreBr ∗
      ptsTo (sp + 0x16b0#64) .full (packHalfwordsLE hws0) ∗
      ptsTo (sp + 0x18d0#64) .full (packHalfwordsLE hws1) ∗
      ptsTo (sp + 0x1af0#64) .full (packHalfwordsLE hws2) ∗
      ptsTo (sp + 0x4b60#64) .full (leBytes64 256#64) ∗
      ptsTo (sp + 0x4b68#64) .full (leBytes64 256#64) ∗
      ptsTo (sp + 0x4b70#64) .full (leBytes64 256#64) ∗
      ptsTo rowBase .full (poly16ToBytes a0 ++ poly16ToBytes a1 ++ poly16ToBytes a2) ∗
      Decaps768LoadedCtx pl ∗ decapsSampleConstSlots sp rho ∗
      ptsToUninit (sp + 0x260#64) 0x6f0 ∗ Q)
    (by
      conv_rhs =>
        rw [hs0, hs1, hs2, poly_row_ptsTo_split, hout0, hout1, hout2]
        dsimp only [vec32SlotsFrom, vec16PairsFrom]
        simp only [BitVec.add_assoc, BitVec.add_zero, ← BitVec.ofNat_add, Nat.reduceAdd, Nat.reduceMul, AtomSep.sepConj_emp]
        unfold decapsSampleConstSlots decapsSampleConstKeep
      sep_cancel) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x16b0#64) (bs := packHalfwordsLE hws0) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x18d0#64) (bs := packHalfwordsLE hws1) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x1af0#64) (bs := packHalfwordsLE hws2) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x4b60#64) (bs := leBytes64 256#64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x4b68#64) (bs := leBytes64 256#64) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x4b70#64) (bs := leBytes64 256#64) (by sep_frame; exact Entails.rfl) ?_
  simp only [packHalfwordsLE_length, hcl0.1.1, hcl1.1.1, hcl2.1.1, AtomSep.length_leBytes64, Nat.reduceMul]
  dsimp only [rbPreBr]
  sym_branch hbr
  · change (BitVec.ofNat 64 (r + 1) == 3#64) = true at hbr
    have hr2_eq : r = 2 := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> first | rfl | exact absurd hbr (by decide)
    subst hr2_eq
    rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4060#64)).atomAddr (subAtom 371 rowCopyBytes).id + 0x3058#64 =
      pl.atomAddr decapsulateNeonAtom.id + 0x70b8#64 by
        change (pl.atomAddr decapsulateNeonAtom.id + 0x4060#64) + 0x3058#64 = _; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    grab_regs_own rbEx
    refine Reaches.mono_pre ?_ (hlastRow rfl a0 a1 a2 rbEx hb0 hr0 hb1 hr1 hb2 hr2 rfl rfl rfl)
    conv_rhs => rw [← hm16b0, ← hm4b60]
    sep_cancel
  · change (BitVec.ofNat 64 (r + 1) == 3#64) = false at hbr
    have hr_lt2 : r < 2 := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> first | decide | exact absurd hbr (by decide)
    rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x4060#64)).atomAddr (subAtom 371 rowCopyBytes).id + 0x294#64 =
      pl.atomAddr decapsulateNeonAtom.id + 0x42f4#64 by
        change (pl.atomAddr decapsulateNeonAtom.id + 0x4060#64) + 0x294#64 = _; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    grab_regs_own rbNx
    have hrb_nx : rbNx = decapsOuterRegs rbNx pl sp (BitVec.ofNat 64 (r + 1)) := by rfl
    refine Reaches.mono_pre ?_ (hnextRow hr_lt2 a0 a1 a2 rbNx hb0 hr0 hb1 hr1 hb2 hr2)
    rw [← hrb_nx]; conv_rhs => rw [← hm16b0, ← hm4b60]
    sep_cancel

/-! ## 4. Epilogue (`+0x70b8 .. +0x70ec`) & Top-Level `step_sampleNtt` (`+0x3fd0 -> +0x70ec`) -/

private theorem step_sample_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) {rb : MachineRegs} {sp : BitVec 64}
    {rho tHatBytes aMatBytes tail32 : List (BitVec 8)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (htHat_len : tHatBytes.length = 1536) (haMat_len : aMatBytes.length = 4608)
    (htail_len : tail32.length = 32)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx22 : rb.x22 = pl.atomAddr zetasAtom.id) (hx29 : rb.x29 = sp + 0x6500#64)
    (hcont : ∀ rbOut : MachineRegs,
      rbOut.sp = sp → rbOut.x19 = sp + 0x2ed0#64 →
      rbOut.x22 = pl.atomAddr zetasAtom.id → rbOut.x29 = sp + 0x6500#64 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x70ec#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbOut ∗ ptsToUninit (sp + 0xb0#64) 0x190 ∗
          ptsTo (sp + 0x16b0#64) .full tHatBytes ∗ ptsTo (sp + 0x1cb0#64) .full aMatBytes ∗
          ptsToUninit (sp + 0x2eb0#64) 0x1840 ∗ ptsTo (sp + 0x46f0#64) .full (List.replicate 0x440 0#8) ∗
          ptsToUninit (sp + 0x4b30#64) 0x30 ∗ Q) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x70b8#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗ decapsSampleConstSlots sp rho ∗
        ptsToUninit (sp + 0x16b0#64) 0x1820 ∗ ptsTo (sp + 0x2ed0#64) .full tHatBytes ∗
        ptsTo (sp + 0x34d0#64) .full aMatBytes ∗ ptsTo (sp + 0x46d0#64) .full tail32 ∗
        ptsToUninit (sp + 0x46f0#64) 0x470 ∗ Q) post := by
  refine reaches_with_subCtx (cal_epi0 pl) ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x70b8#64 =
      (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x70b8#64)).atomAddr (subAtom 372 epi0Bytes).id from rfl,
      show rb = { rb with sp := sp, x22 := pl.atomAddr zetasAtom.id, x29 := sp + 0x6500#64 } by
        cases rb; dsimp only at hsp hx22 hx29; subst hsp hx22 hx29; rfl]
  ntt768_chunk_steps (latch := false) to 0x1c
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x70b8#64)).atomAddr (subAtom 372 epi0Bytes).id + 0x1c#64 =
      pl.atomAddr decapsulateNeonAtom.id + 0x70d4#64 by
    change (pl.atomAddr decapsulateNeonAtom.id + 0x70b8#64) + 0x1c#64 = _; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  simp only [add_eq_hadd, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  let srcBs := tHatBytes ++ (aMatBytes ++ tail32)
  have hsrc_len : srcBs.length = 6176 := by simp [srcBs, htHat_len, haMat_len, htail_len]
  have hsrc_merge : (ptsTo (sp + 0x2ed0#64) .full tHatBytes ∗ ptsTo (sp + 0x34d0#64) .full aMatBytes ∗
      ptsTo (sp + 0x46d0#64) .full tail32) = ptsTo (sp + 0x2ed0#64) .full srcBs := by
    dsimp only [srcBs]; rw [ptsTo_append (by simp [htHat_len, haMat_len, htail_len]),
      ptsTo_append (by simp [haMat_len, htail_len]), htHat_len, haMat_len]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hdst_split : ptsTo (sp + 0x16b0#64) .full srcBs =
      (ptsTo (sp + 0x16b0#64) .full tHatBytes ∗ ptsTo (sp + 0x1cb0#64) .full aMatBytes ∗ ptsTo (sp + 0x2eb0#64) .full tail32) := by
    dsimp only [srcBs]; rw [ptsTo_append (by simp [htHat_len, haMat_len, htail_len]),
      ptsTo_append (by simp [haMat_len, htail_len]), htHat_len, haMat_len]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  grab_regs_own rbCall1
  have hc1_sp : rbCall1.sp = sp := rfl
  have hc1_x0 : rbCall1.x0 = sp + 0x16b0#64 := rfl
  have hc1_x1 : rbCall1.x1 = sp + 0x2ed0#64 := rfl
  have hc1_x2 : rbCall1.x2.toNat = 0x1820 := by dsimp only [rbCall1]; decide
  have hc1_x19 : rbCall1.x19 = sp + 0x2ed0#64 := rfl
  have hc1_x22 : rbCall1.x22 = pl.atomAddr zetasAtom.id := rfl
  have hc1_x29 : rbCall1.x29 = sp + 0x6500#64 := rfl
  refine Reaches.mono_pre
    (P' := Decaps768LoadedCtx pl ∗ regsOwn rbCall1 ∗ StackBelow rbCall1.sp 0 ∗
      ptsToUninit rbCall1.x0 rbCall1.x2.toNat ∗ ptsTo rbCall1.x1 .full srcBs ∗
      (decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x46f0#64) 0x470 ∗ Q))
    (by rw [AtomSep.stackBelow_zero, hc1_x0, hc1_x1, hc1_x2, ← hsrc_merge]; sep_cancel) ?_
  refine step_decaps_memcpy_uninit hpl .full srcBs (off := 0x70d4) (nextOff := 0x70d8) (cap := 0)
    (hrel := rfl) (hw := epi_memcpy_hw) (hsp := by rw [hc1_sp]; exact hsp_align)
    (hlen := by rw [hsrc_len, hc1_x2])
    (hdst_bnd := by rw [hc1_x0, hc1_x2]; exact sp_off_bnd hsp_bnd 0x16b0 0x1820)
    (hsrc_bnd := by rw [hc1_x1, hc1_x2]; exact sp_off_bnd hsp_bnd 0x2ed0 0x1820)
    (hcont := fun rb1 hcs1 _ => ?_)
  rw [AtomSep.stackBelow_zero, hc1_x0, hc1_x1, hdst_split]
  refine reaches_forget_ptsTo (addr := sp + 0x2eb0#64) (bs := tail32) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo (addr := sp + 0x2ed0#64) (bs := srcBs) (by sep_frame; exact Entails.rfl) ?_
  rw [htail_len, hsrc_len]
  have hm2eb0 := (uninit_split_at sp 0x2eb0 32 6176 (by decide)).symm
  have h1_sp : rb1.sp = sp := hcs1.sp_eq.trans hc1_sp
  have h1_x19 : rb1.x19 = sp + 0x2ed0#64 := hcs1.x19_eq.trans hc1_x19
  have h1_x22 : rb1.x22 = pl.atomAddr zetasAtom.id := hcs1.x22_eq.trans hc1_x22
  have h1_x29 : rb1.x29 = sp + 0x6500#64 := hcs1.x29_eq.trans hc1_x29
  refine Reaches.mono_pre (P' := Decaps768LoadedCtx pl ∗
    (regsOwn rb1 ∗ ptsToUninit (sp + 0x2eb0#64) 32 ∗ ptsToUninit (sp + 0x2ed0#64) 6176 ∗
      ptsTo (sp + 0x16b0#64) .full tHatBytes ∗ ptsTo (sp + 0x1cb0#64) .full aMatBytes ∗
      decapsSampleConstSlots sp rho ∗ ptsToUninit (sp + 0x46f0#64) 0x470 ∗ Q)) (by sep_perm) ?_
  refine reaches_with_subCtx (cal_epi1 pl) ?_
  rw [show pl.atomAddr decapsulateNeonAtom.id + 0x70d8#64 =
      (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x70d8#64)).atomAddr (subAtom 373 epi1Bytes).id from rfl,
      show rb1 = { rb1 with sp := sp, x19 := sp + 0x2ed0#64, x22 := pl.atomAddr zetasAtom.id, x29 := sp + 0x6500#64 } by
        cases rb1; dsimp only at h1_sp h1_x19 h1_x22 h1_x29; subst h1_sp h1_x19 h1_x22 h1_x29; rfl]
  ntt768_chunk_steps (latch := false) to 0x10
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) ?_
  rw [show (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x70d8#64)).atomAddr (subAtom 373 epi1Bytes).id + 0x10#64 =
      pl.atomAddr decapsulateNeonAtom.id + 0x70e8#64 by
    change (pl.atomAddr decapsulateNeonAtom.id + 0x70d8#64) + 0x10#64 = _; rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  simp only [add_eq_hadd, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  grab_regs_own rbCall2
  have hc2_sp : rbCall2.sp = sp := rfl
  have hc2_x0 : rbCall2.x0 = sp + 0x46f0#64 := rfl
  have hc2_x1 : rbCall2.x1.truncate 8 = 0#8 := rfl
  have hc2_x2 : rbCall2.x2.toNat = 0x440 := by dsimp only [rbCall2]; decide
  have hc2_x19 : rbCall2.x19 = sp + 0x2ed0#64 := rfl
  have hc2_x22 : rbCall2.x22 = pl.atomAddr zetasAtom.id := rfl
  have hc2_x29 : rbCall2.x29 = sp + 0x6500#64 := rfl
  refine Reaches.mono_pre
    (P' := Decaps768LoadedCtx pl ∗ regsOwn rbCall2 ∗ StackBelow rbCall2.sp 0 ∗
      ptsToUninit rbCall2.x0 rbCall2.x2.toNat ∗
      (decapsSampleConstSlots sp rho ∗ ptsTo (sp + 0x16b0#64) .full tHatBytes ∗
        ptsTo (sp + 0x1cb0#64) .full aMatBytes ∗ ptsToUninit (sp + 0x2eb0#64) 0x1840 ∗
        ptsToUninit (sp + 0x4b30#64) 0x30 ∗ Q))
    (by rw [AtomSep.stackBelow_zero, hc2_x0, hc2_x2, ← hm2eb0, uninit_split_at sp 0x46f0 0x440 0x30 (by decide)]; sep_cancel) ?_
  refine step_decaps_memset_uninit hpl (off := 0x70e8) (nextOff := 0x70ec) (cap := 0)
    (hrel := rfl) (hw := epi_memset_hw) (hsp := by rw [hc2_sp]; exact hsp_align)
    (hdst_bnd := by rw [hc2_x0, hc2_x2]; exact sp_off_bnd hsp_bnd 0x46f0 0x440)
    (hcont := fun rbOut hcs2 _ => ?_)
  rw [AtomSep.stackBelow_zero, hc2_x0, hc2_x1, hc2_x2]
  refine Reaches.mono_pre
    (P' := decapsSampleConstSlots sp rho ∗
      (Decaps768LoadedCtx pl ∗ regsOwn rbOut ∗ ptsTo (sp + 0x16b0#64) .full tHatBytes ∗
        ptsTo (sp + 0x1cb0#64) .full aMatBytes ∗ ptsToUninit (sp + 0x2eb0#64) 0x1840 ∗
        ptsTo (sp + 0x46f0#64) .full (List.replicate 0x440 0#8) ∗ ptsToUninit (sp + 0x4b30#64) 0x30 ∗ Q))
    (by sep_cancel)
    (reaches_forget_constSlots ?_)
  exact Reaches.mono_pre (by sep_perm)
    (hcont rbOut (hcs2.sp_eq.trans hc2_sp) (hcs2.x19_eq.trans hc2_x19) (hcs2.x22_eq.trans hc2_x22) (hcs2.x29_eq.trans hc2_x29))

/-- Top-level `SampleNTT` subsystem contract (`+0x3fd0 -> +0x70ec`) on `decapsulateNeonAtom`:
    reads `rho = (dkBs.drop 2304).take 32` from `dkPtr + 0x900`, samples the `3 × 3` matrix
    `a00..a22` via `SHAKE-128` + `rej_uniform`, copies `tHatBytes ++ aMatBytes` to `sp + 0x16b0`,
    and zeroes `0x440` B at `sp + 0x46f0`. -/
theorem step_sampleNtt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Decaps768Placement pl) {rb : MachineRegs} {sp dkPtr : BitVec 64}
    {dqDk : Dfrac} {dkBs tHatBytes tail32 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hdk_len : dkBs.length = 2400) (hdk_bnd : dkPtr.toNat + 2400 ≤ 2 ^ 64)
    (htHat_len : tHatBytes.length = 1536) (htail_len : tail32.length = 32)
    (hterm : Shake128MatrixTerminates ((dkBs.drop 2304).take 32) 3)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hsp : rb.sp = sp) (hx22 : rb.x22 = pl.atomAddr zetasAtom.id)
    (hx24 : rb.x24 = sp + 0x16b0#64) (hx25 : rb.x25 = sp + 0x5268#64)
    (hx28 : rb.x28 = sp + 0x5160#64) (hx29 : rb.x29 = sp + 0x6500#64)
    (hNext : ∀ (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Poly16) (rbOut : MachineRegs),
      let rho := (dkBs.drop 2304).take 32
      PolyBounded16 3328 a00 → PolyRepresents a00 (sampleNtt (rho ++ [BitVec.ofNat 8 0, BitVec.ofNat 8 0])) →
      PolyBounded16 3328 a01 → PolyRepresents a01 (sampleNtt (rho ++ [BitVec.ofNat 8 0, BitVec.ofNat 8 1])) →
      PolyBounded16 3328 a02 → PolyRepresents a02 (sampleNtt (rho ++ [BitVec.ofNat 8 0, BitVec.ofNat 8 2])) →
      PolyBounded16 3328 a10 → PolyRepresents a10 (sampleNtt (rho ++ [BitVec.ofNat 8 1, BitVec.ofNat 8 0])) →
      PolyBounded16 3328 a11 → PolyRepresents a11 (sampleNtt (rho ++ [BitVec.ofNat 8 1, BitVec.ofNat 8 1])) →
      PolyBounded16 3328 a12 → PolyRepresents a12 (sampleNtt (rho ++ [BitVec.ofNat 8 1, BitVec.ofNat 8 2])) →
      PolyBounded16 3328 a20 → PolyRepresents a20 (sampleNtt (rho ++ [BitVec.ofNat 8 2, BitVec.ofNat 8 0])) →
      PolyBounded16 3328 a21 → PolyRepresents a21 (sampleNtt (rho ++ [BitVec.ofNat 8 2, BitVec.ofNat 8 1])) →
      PolyBounded16 3328 a22 → PolyRepresents a22 (sampleNtt (rho ++ [BitVec.ofNat 8 2, BitVec.ofNat 8 2])) →
      rbOut.sp = sp → rbOut.x19 = sp + 0x2ed0#64 →
      rbOut.x22 = pl.atomAddr zetasAtom.id → rbOut.x29 = sp + 0x6500#64 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x70ec#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rbOut ∗
          ptsTo dkPtr dqDk dkBs ∗
          ptsToUninit (sp + 0xb0#64) 0x190 ∗
          ptsToUninit (sp + 0x260#64) 0x6f0 ∗
          ptsTo (sp + 0x16b0#64) .full tHatBytes ∗
          ptsTo (sp + 0x1cb0#64) .full
            (poly16ToBytes a00 ++ poly16ToBytes a01 ++ poly16ToBytes a02 ++
             poly16ToBytes a10 ++ poly16ToBytes a11 ++ poly16ToBytes a12 ++
             poly16ToBytes a20 ++ poly16ToBytes a21 ++ poly16ToBytes a22) ∗
          ptsToUninit (sp + 0x2eb0#64) 0x1840 ∗
          ptsTo (sp + 0x46f0#64) .full (List.replicate 0x440 0#8) ∗
          ptsToUninit (sp + 0x4b30#64) 0x12d0 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x3fd0#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo dkPtr dqDk dkBs ∗
        ptsToUninit (sp + 0xb0#64) 0x40 ∗
        ptsTo (sp + 0xf0#64) .full (leBytes64 (sp + 0x34d0#64)) ∗
        ptsTo (sp + 0xf8#64) .full (leBytes64 (sp + 0x5908#64)) ∗
        ptsToUninit (sp + 0x100#64) 0x140 ∗
        ptsToUninit (sp + 0x260#64) 0x5c0 ∗
        ptsTo (sp + 0x820#64) .full (leBytes64 dkPtr) ∗
        ptsToUninit (sp + 0x828#64) 0x128 ∗
        ptsToUninit (sp + 0x16b0#64) 0x1820 ∗
        ptsTo (sp + 0x2ed0#64) .full tHatBytes ∗
        ptsToUninit (sp + 0x34d0#64) 0x1200 ∗
        ptsTo (sp + 0x46d0#64) .full tail32 ∗
        ptsToUninit (sp + 0x46f0#64) 0x1710 ∗ R) post := by
  dsimp only at hNext
  generalize hrho_eq : (dkBs.drop 2304).take 32 = rho at hterm hNext
  have hrho : rho.length = 32 := by rw [← hrho_eq]; simp [List.length_take, List.length_drop, hdk_len]
  have hp16b0 : ptsToUninit (sp + 0x16b0#64) 0x1820 =
      (ptsToUninit (sp + 0x16b0#64) 0x660 ∗ ptsToUninit (sp + 0x1d10#64) 0x11c0) :=
    uninit_split_at sp 0x16b0 0x660 0x11c0 (by decide)
  have hp34d0 : ptsToUninit (sp + 0x34d0#64) 0x1200 =
      (ptsToUninit (sp + 0x34d0#64) 0x600 ∗ ptsToUninit (sp + 0x3ad0#64) 0x600 ∗ ptsToUninit (sp + 0x40d0#64) 0x600) := by
    rw [uninit_split_at sp 0x34d0 0x600 0xc00 (by decide), uninit_split_at sp 0x3ad0 0x600 0x600 (by decide)]
  have hp46f0 : ptsToUninit (sp + 0x46f0#64) 0x1710 =
      (ptsToUninit (sp + 0x46f0#64) 0x470 ∗ ptsToUninit (sp + 0x4b60#64) 0x18 ∗ ptsToUninit (sp + 0x4b78#64) 0x5e8 ∗
       ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5358#64) 0x4a8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗
       ptsToUninit (sp + 0x5de8#64) 0x18) := by
    rw [uninit_split_at sp 0x46f0 0x470 0x12a0 (by decide), uninit_split_at sp 0x4b60 0x18 0x1288 (by decide),
        uninit_split_at sp 0x4b78 0x5e8 0xca0 (by decide), uninit_split_at sp 0x5160 0x1f8 0xaa8 (by decide),
        uninit_split_at sp 0x5358 0x4a8 0x600 (by decide), uninit_split_at sp 0x5800 0x5e8 0x18 (by decide)]
  rw [hp16b0, hp34d0, hp46f0]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (step_sample_setup (dqDk := dqDk) (dkBs := dkBs) (rho := rho) hpl hdk_len hdk_bnd hrho_eq hsp_align hsp_bnd hsp hx22 hx24 hx25 hx28 hx29 fun rb0 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (step_sample_row_to_4060 (r := 0) hpl rb0 hsp_align hsp_bnd (by decide) hrho hterm
      fun rbD0 ex0 hws00 hws01 hws02 hsp0 hx8_0 hx19_0 hx20_0 hx21_0 hx22_0 hx23_0 hx24_0 hx25_0 hx26_0 hx27_0 hx28_0 hx29_0 hc00 hc01 hc02 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (step_row_copy (rowBase := sp + 0x34d0#64) (r := 0) (extra := ex0) hsp_align hsp_bnd (by decide) hrho rfl
      hsp0 hx8_0 hx19_0 hx20_0 hx21_0 hx22_0 hx23_0 hx24_0 hx25_0 hx26_0 hx27_0 hx28_0 hx29_0 hc00 hc01 hc02
      (fun _ a00 a01 a02 rb1 hb00 hr00 hb01 hr01 hb02 hr02 => ?_) (fun h => absurd h (by decide)))
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (step_sample_row_to_4060 (r := 1) hpl rb1 hsp_align hsp_bnd (by decide) hrho hterm
      fun rbD1 ex1 hws10 hws11 hws12 hsp1 hx8_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1 hx29_1 hc10 hc11 hc12 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (step_row_copy (rowBase := sp + 0x3ad0#64) (r := 1) (extra := ex1) hsp_align hsp_bnd (by decide) hrho rfl
      hsp1 hx8_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1 hx25_1 hx26_1 hx27_1 hx28_1 hx29_1 hc10 hc11 hc12
      (fun _ a10 a11 a12 rb2 hb10 hr10 hb11 hr11 hb12 hr12 => ?_) (fun h => absurd h (by decide)))
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (step_sample_row_to_4060 (r := 2) hpl rb2 hsp_align hsp_bnd (by decide) hrho hterm
      fun rbD2 ex2 hws20 hws21 hws22 hsp2 hx8_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2 hx27_2 hx28_2 hx29_2 hc20 hc21 hc22 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (step_row_copy (rowBase := sp + 0x40d0#64) (r := 2) (extra := ex2) hsp_align hsp_bnd (by decide) hrho rfl
      hsp2 hx8_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2 hx27_2 hx28_2 hx29_2 hc20 hc21 hc22
      (fun h => absurd h (by decide)) (fun _ a20 a21 a22 rbEx hb20 hr20 hb21 hr21 hb22 hr22 hex_sp hex_x22 hex_x29 => ?_))
  let aMatBytes := poly16ToBytes a00 ++ poly16ToBytes a01 ++ poly16ToBytes a02 ++
    poly16ToBytes a10 ++ poly16ToBytes a11 ++ poly16ToBytes a12 ++
    poly16ToBytes a20 ++ poly16ToBytes a21 ++ poly16ToBytes a22
  have haMat_len : aMatBytes.length = 4608 := by simp [aMatBytes, poly16ToBytes_length]
  have haMat_merge :
      (ptsTo (sp + 0x34d0#64) .full (poly16ToBytes a00 ++ poly16ToBytes a01 ++ poly16ToBytes a02) ∗
       ptsTo (sp + 0x3ad0#64) .full (poly16ToBytes a10 ++ poly16ToBytes a11 ++ poly16ToBytes a12) ∗
       ptsTo (sp + 0x40d0#64) .full (poly16ToBytes a20 ++ poly16ToBytes a21 ++ poly16ToBytes a22)) =
      ptsTo (sp + 0x34d0#64) .full aMatBytes := by
    have hr0_len : (poly16ToBytes a00 ++ poly16ToBytes a01 ++ poly16ToBytes a02).length = 1536 := by simp [poly16ToBytes_length]
    have hr1_len : (poly16ToBytes a10 ++ poly16ToBytes a11 ++ poly16ToBytes a12).length = 1536 := by simp [poly16ToBytes_length]
    have hr2_len : (poly16ToBytes a20 ++ poly16ToBytes a21 ++ poly16ToBytes a22).length = 1536 := by simp [poly16ToBytes_length]
    have ha_eq : aMatBytes = (poly16ToBytes a00 ++ poly16ToBytes a01 ++ poly16ToBytes a02) ++
        ((poly16ToBytes a10 ++ poly16ToBytes a11 ++ poly16ToBytes a12) ++
         (poly16ToBytes a20 ++ poly16ToBytes a21 ++ poly16ToBytes a22)) := by
      dsimp only [aMatBytes]; simp only [List.append_assoc]
    generalize poly16ToBytes a00 ++ poly16ToBytes a01 ++ poly16ToBytes a02 = r0 at hr0_len ha_eq ⊢
    generalize poly16ToBytes a10 ++ poly16ToBytes a11 ++ poly16ToBytes a12 = r1 at hr1_len ha_eq ⊢
    generalize poly16ToBytes a20 ++ poly16ToBytes a21 ++ poly16ToBytes a22 = r2 at hr2_len ha_eq ⊢
    symm
    rw [ha_eq, ptsTo_append (by rw [hr0_len, List.length_append, hr1_len, hr2_len]; decide),
        ptsTo_append (by rw [hr1_len, hr2_len]; decide), hr0_len, hr1_len]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine Reaches.mono_pre (by rw [hp16b0, ← haMat_merge]; sep_cancel; exact Entails.rfl)
    (step_sample_epilogue (rho := rho) (tHatBytes := tHatBytes) (aMatBytes := aMatBytes) (tail32 := tail32)
      hpl htHat_len haMat_len htail_len hsp_align hsp_bnd hex_sp hex_x22 hex_x29 fun rbOut ho_sp ho_x19 ho_x22 ho_x29 => ?_)
  have hm4b30 :
      (ptsToUninit (sp + 0x4b30#64) 0x30 ∗ ptsToUninit (sp + 0x4b60#64) 0x18 ∗ ptsToUninit (sp + 0x4b78#64) 0x5e8 ∗
       ptsToUninit (sp + 0x5160#64) 0x1f8 ∗ ptsToUninit (sp + 0x5358#64) 0x4a8 ∗ ptsToUninit (sp + 0x5800#64) 0x5e8 ∗
       ptsToUninit (sp + 0x5de8#64) 0x18) = ptsToUninit (sp + 0x4b30#64) 0x12d0 := by
    rw [uninit_split_at sp 0x4b30 0x30 0x12a0 (by decide), uninit_split_at sp 0x4b60 0x18 0x1288 (by decide),
        uninit_split_at sp 0x4b78 0x5e8 0xca0 (by decide), uninit_split_at sp 0x5160 0x1f8 0xaa8 (by decide),
        uninit_split_at sp 0x5358 0x4a8 0x600 (by decide), uninit_split_at sp 0x5800 0x5e8 0x18 (by decide)]
  exact Reaches.mono_pre (by rw [← hm4b30]; sep_perm)
    (hNext a00 a01 a02 a10 a11 a12 a20 a21 a22 rbOut
      hb00 hr00 hb01 hr01 hb02 hr02 hb10 hr10 hb11 hr11 hb12 hr12 hb20 hr20 hb21 hr21 hb22 hr22
      ho_sp ho_x19 ho_x22 ho_x29)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SampleNtt
