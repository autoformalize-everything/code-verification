/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSer
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeTrans
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodePk
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSerA
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common

/-!
# Track D `sHat` Serialization, `2400`-Byte Keypair Assembly, & `step_trackD` (`FromSeedEncodeDk`)

Proves `+0x73e8 .. +0x782c` of `generateKeypairAtom` (`3 × serialize_12` on `sHat[0..2]` writing
`dkPke` to `[outPtr .. outPtr + 0x480)`, `memcpy` of `pk2` to `[outPtr + 0x480 .. outPtr + 0x900)`,
`rho || hPk || z` tail stores to `[outPtr + 0x900 .. outPtr + 0x960)`, and full `0x7510`-byte stack
consolidation) and assembles `step_trackD : TrackDContract` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeDk

open Arm64 (leBytes64 leBytes128 USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp MachineRegs StackBelow Entails Reaches regsOwn ptsTo ptsTo_append
  ptsToUninit ptsToUninit_add Reaches_ptsToUninit_va_bound
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom FromSeedLoadedCtx
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase (sampleVecCbd2_polyNtt_lt)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs (
  kpHeaderSep polyVec3Sep polyVec3Sep_to_uninit TrackDContract
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSer (
  serB0SubAtom serB12SubAtom step_serB0_loop step_serB12_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall (
  bv64_add_eq sp_off_len_bound bytes32_exists_pair
  reaches_bupd_at reaches_forget_at reaches_drop_kp_code
  reaches_enter_kp_subAtom reaches_exit_kp_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeTrans (
  with_kp_regs step_kp_memcpy_uninit range3_map_flatten ptsToUninit_384_eq_slots24 slots24_zero_eq_ptsTo_384
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep (kpSubStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodePk (step_encode_pk)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSerA (step_encode_serA)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_256List sha3_512List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly zeroPoly polyAdd polyNtt byteEncode sampleNtt sampleMatrixWith sampleVecCbd2 vecDotNtt
  mlkem768KeyPairWith mlkem768Incremental
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_256List_length sha3_512List_length mlkem768Incremental_keyPair_toList
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncode_length)

@[expose] def serBZero0Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x73e8 0xa8
@[expose] def serBZero0SubAtom : CodeAtom := subAtom 4520 serBZero0Bytes

@[expose] def serBZero1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x755c 0x80
@[expose] def serBZero1SubAtom : CodeAtom := subAtom 4521 serBZero1Bytes

@[expose] def serBZero2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x76a8 0x80
@[expose] def serBZero2SubAtom : CodeAtom := subAtom 4522 serBZero2Bytes

@[expose] def dkTailBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x7800 0x2c
@[expose] def dkTailSubAtom : CodeAtom := subAtom 4523 dkTailBytes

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

private def dkWin : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x73e8 0x0444

private theorem dkWin_eq :
    dkWin = (generateKeypairAtom.bytes.drop 0x73e8).take 0x0444 :=
  fast_slice_eq rfl rfl

private theorem dkWin_len : dkWin.length = 0x0444 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem dk_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0x73e8 ≤ start := by decide)
    (hbnd : start - 0x73e8 + len ≤ 0x0444 := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0x73e8) dkWin)).isSome = true := by rfl) :
    sub = (generateKeypairAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := dkWin) (start := start - 0x73e8) (len := len) hlen hm
  rw [dkWin_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0x73e8 + (start - 0x73e8) = start by omega] at hsub
  exact hsub

private theorem dk_call26_word {off : Nat}
    (hge : 0x73e8 ≤ off := by decide)
    (hbnd : off - 0x73e8 + 4 ≤ 0x0444 := by decide)
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off - 0x73e8) dkWin) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    Arm64.word32OfBytesLE generateKeypairAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  have htake := dk_slice_eq (sub := (dkWin.drop (off - 0x73e8)).take 4) (start := off) (len := 4)
    hge hbnd
    (by rw [AtomSep.Process.fastLenBytes_eq_length, List.length_take, List.length_drop, dkWin_len]; omega)
    (by
      rw [AtomSep.Process.fastDropBytes_eq_drop]
      have hpre := AtomSep.Process.fastMatchBytes_of_prefix
        ((dkWin.drop (off - 0x73e8)).take 4) ((dkWin.drop (off - 0x73e8)).drop 4)
      rw [List.take_append_drop] at hpre
      rw [hpre]; rfl)
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      Arm64.word32OfBytesLE xs k = Arm64.word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [Arm64.word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw generateKeypairAtom.bytes off, ← htake, ← hw dkWin (off - 0x73e8),
      ← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private theorem out_off_len_bound {outPtr : BitVec 64} (hbnd : outPtr.toNat + 2400 ≤ 2 ^ 64)
    (off len : Nat) (h : off + len ≤ 2400 ∧ 0 < len := by decide) :
    (outPtr + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : outPtr.toNat + off < 2 ^ 64)]
  omega

private theorem reaches_pull_kp_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {rb : MachineRegs} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ Q) post)
    (hperm : P ⊢ CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ Q := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm h

attribute [local irreducible] byteEncode poly32Bytes PolyVec128 FromSeedLoadedCtx mlkem768Incremental sha3_256List sha3_512List List.replicate

set_option maxHeartbeats 800000 in
theorem step_trackD : TrackDContract := by
  intro onExit pl hpl hk dqSeed sp seedPtr outPtr remCap seed aMat16 sHat16 tHat16 rb3 R post
    hsp16 hsp_bnd hrem hrb_sp hrb_fp hsHat htHat hcont rho
  -- Extract `outPtr.toNat + 2400 ≤ 2 ^ 64` from `ptsToUninit outPtr 2400`:
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (Reaches_ptsToUninit_va_bound (ptr := outPtr) (len := 2400) (by decide) fun hout_va => ?_)
  have hout_bnd : outPtr.toNat + 2400 ≤ 2 ^ 64 := by
    have hva_lim : USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  -- Chain `step_encode_pk` (`+0x6a6c .. +0x6fa8`) -> `step_encode_serA` (`+0x6fa8 .. +0x73e8`):
  refine Reaches.mono_pre (by dsimp only [rho]; sep_perm)
    (step_encode_pk (pl := pl) (dqSeed := dqSeed) (sp := sp) (seedPtr := seedPtr) (outPtr := outPtr)
      (remCap := remCap) (aMat16 := aMat16) (sHat16 := sHat16) (rb3 := rb3) (R := R)
      hpl hk hsp16 hsp_bnd hrem hrb_sp hrb_fp htHat fun rbP hkP => ?_)
  let d := seed.toList.take 32
  let z := (seed.toList.drop 32).take 32
  let g := sha3_512List (d ++ [3#8])
  let sigma := (g.drop 32).take 32
  let aMat := sampleMatrixWith sampleNtt 3 rho true
  let sHat := (sampleVecCbd2 3 sigma 0).map polyNtt
  let eHat := (sampleVecCbd2 3 sigma 3).map polyNtt
  let tHat : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    polyAdd (vecDotNtt 3 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
  let pk2 := ((List.range 3).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten
  let pk := pk2 ++ rho
  let hPk := sha3_256List pk
  have hrho_len : rho.length = 32 := by simp [rho, sha3_512List_length]
  have hhPk_len : hPk.length = 32 := sha3_256List_length pk
  have hseed_len : seed.toList.length = 64 := seed.2
  have hz_len : z.length = 32 := by simp [z, hseed_len]
  have hpk2_len : pk2.length = 1152 := by
    dsimp only [pk2]
    rw [range3_map_flatten (fun i => byteEncode 12 (tHat.getD i zeroPoly))]
    simp only [List.length_append, byteEncode_length]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_encode_serA (pl := pl) (sp := sp) (seedPtr := seedPtr) (outPtr := outPtr) (cap := remCap)
      (rho := rho) (hPk := hPk) (z := z) (sHat16 := sHat16) (tHat16 := tHat16)
      (aMat := aMat) (sHat := sHat) (eHat := eHat) (rb := rbP)
      hpl hsp16 hsp_bnd hrho_len hhPk_len hz_len htHat hkP fun rbA hkA => ?_)
  -- Forget `tHat16` at `sp + 0x4410` (`0x600 = 0x180 + 0x480`) and split `outPtr` (`2400` B):
  refine reaches_bupd_at (polyVec3Sep_to_uninit (sp + 0x4410#64) tHat16) ?_
  have h4410_split : ptsToUninit (sp + 0x4410#64) 0x600 =
      (ptsToUninit (sp + 0x4410#64) 0x180 ∗ ptsToUninit (sp + 0x4590#64) 0x480) := by
    rw [show (0x600 : Nat) = 0x180 + 0x480 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hout_split : ptsToUninit outPtr 2400 =
      (ptsToUninit outPtr 0x180 ∗
       ptsToUninit (outPtr + 0x180#64) 0x180 ∗
       ptsToUninit (outPtr + 0x300#64) 0x180 ∗
       ptsToUninit (outPtr + 0x480#64) 0x480 ∗
       ptsToUninit (outPtr + 0x900#64) 16 ∗
       ptsToUninit (outPtr + 0x910#64) 16 ∗
       ptsToUninit (outPtr + 0x920#64) 16 ∗
       ptsToUninit (outPtr + 0x930#64) 16 ∗
       ptsToUninit (outPtr + 0x940#64) 16 ∗
       ptsToUninit (outPtr + 0x950#64) 16) := by
    rw [show (2400 : Nat) =
      0x180 + (0x180 + (0x180 + (0x480 + (16 + (16 + (16 + (16 + (16 + 16)))))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsHat_3df0 : polyVec3Sep (sp + 0x3df0#64) .full sHat16 =
      (ptsTo (sp + 0x3df0#64) .full (poly32Bytes (PolyVec128 (sHat16 0))) ∗
       ptsTo (sp + 0x3ff0#64) .full (poly32Bytes (PolyVec128 (sHat16 1))) ∗
       ptsTo (sp + 0x41f0#64) .full (poly32Bytes (PolyVec128 (sHat16 2)))) := by
    unfold polyVec3Sep; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h3db0_split : ptsToUninit (sp + 0x3db0#64) 0x40 =
      (ptsToUninit (sp + 0x3db0#64) 16 ∗ ptsToUninit (sp + 0x3dc0#64) 16 ∗
       ptsToUninit (sp + 0x3dd0#64) 16 ∗ ptsToUninit (sp + 0x3de0#64) 16) := by
    change ptsToUninit (sp + 0x3db0#64) (16 + (16 + (16 + 16))) = _
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rcases bytes32_exists_pair hrho_len with ⟨vr0, vr1, hrho_eq⟩
  rcases bytes32_exists_pair hhPk_len with ⟨vh0, vh1, hhPk_eq⟩
  rcases bytes32_exists_pair hz_len with ⟨vz0, vz1, hz_eq⟩
  have hrho_7190 : ptsTo (sp + 0x7190#64) .full rho =
      (ptsTo (sp + 0x7190#64) .full (leBytes128 vr0) ∗
       ptsTo (sp + 0x71a0#64) .full (leBytes128 vr1)) := by
    rw [hrho_eq, ptsTo_append (by simp), AtomSep.length_leBytes128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hhPk_71b0 : ptsTo (sp + 0x71b0#64) .full hPk =
      (ptsTo (sp + 0x71b0#64) .full (leBytes128 vh0) ∗
       ptsTo (sp + 0x71c0#64) .full (leBytes128 vh1)) := by
    rw [hhPk_eq, ptsTo_append (by simp), AtomSep.length_leBytes128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- 1. Preamble 0 (`+0x73e8 .. +0x7490`) + `step_serB0_loop` (`+0x7490 .. +0x7528`):
  rw [h4410_split, hout_split, hsHat_3df0, h3db0_split, hrho_7190, hhPk_71b0,
      ptsToUninit_384_eq_slots24 (sp + 0x4410#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_pull_kp_ctx (pl := pl) ?_
  refine reaches_enter_kp_subAtom (start := 0x73e8) (len := 0xa8) serBZero0SubAtom rfl dk_slice_eq fun plZ0 hlinkZ0 => ?_
  rcases hkA with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbA; rename_i simdA; cases simdA
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_sub_steps to 0xa8
  simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_exit_kp_subAtom serBZero0SubAtom rfl hlinkZ0 (endOff := 0x7490)
    (P' := ptsTo (sp + 0x3df0#64) .full (poly32Bytes (PolyVec128 (sHat16 0))) ∗
      ptsTo (sp + 0x4410#64) .full (List.replicate 384 0#8) ∗
      (FromSeedLoadedCtx pl ∗ StackBelow sp remCap ∗
       ptsTo (sp + 0x3db0#64) .full (leBytes128 vr0) ∗
       ptsTo (sp + 0x3dc0#64) .full (leBytes128 vr1) ∗
       ptsTo (sp + 0x3dd0#64) .full (leBytes128 vh0) ∗
       ptsTo (sp + 0x3de0#64) .full (leBytes128 vh1) ∗
       ptsTo (sp + 0x3ff0#64) .full (poly32Bytes (PolyVec128 (sHat16 1))) ∗
       ptsTo (sp + 0x41f0#64) .full (poly32Bytes (PolyVec128 (sHat16 2))) ∗
       ptsToUninit outPtr 0x180 ∗ ptsToUninit (outPtr + 0x180#64) 0x180 ∗
       ptsToUninit (outPtr + 0x300#64) 0x180 ∗ ptsToUninit (outPtr + 0x480#64) 0x480 ∗
       ptsToUninit (outPtr + 0x900#64) 16 ∗ ptsToUninit (outPtr + 0x910#64) 16 ∗
       ptsToUninit (outPtr + 0x920#64) 16 ∗ ptsToUninit (outPtr + 0x930#64) 16 ∗
       ptsToUninit (outPtr + 0x940#64) 16 ∗ ptsToUninit (outPtr + 0x950#64) 16 ∗
       ptsToUninit (sp + 0x6cf0#64) 0x180 ∗ ptsTo (sp + 0x6870#64) .full pk2 ∗
       ptsTo (sp + 0x2710#64) .full z ∗ ptsTo (sp + 0x7190#64) .full rho ∗
       ptsTo (sp + 0x71b0#64) .full hPk ∗
       (ptsTo seedPtr dqSeed seed.toList ∗ kpHeaderSep sp seedPtr outPtr rho ∗
        ptsToUninit (sp + 0x0040#64) 0x2090 ∗ ptsTo (sp + 0x20d0#64) .full rho ∗
        ptsToUninit (sp + 0x20f0#64) 0x20 ∗ polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
        ptsToUninit (sp + 0x2730#64) 0x180 ∗ ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
        ptsTo (sp + 0x43f0#64) .full z ∗ ptsToUninit (sp + 0x4590#64) 0x480 ∗
        ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗ ptsToUninit (sp + 0x6e70#64) 0x320 ∗
        ptsToUninit (sp + 0x71d0#64) 0x310 ∗ ptsTo (sp + 0x74e0#64) .full hPk ∗
        ptsToUninit (sp + 0x7500#64) 0x10 ∗ R))) rfl ?_ ?_
  swap
  · rw [hrho_7190, hhPk_71b0, ← slots24_zero_eq_ptsTo_384 (sp + 0x4410#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
  refine reaches_enter_kp_subAtom (start := 0x7490) (len := 0x98) serB0SubAtom rfl dk_slice_eq fun plB0 hlinkB0 => ?_
  refine with_kp_regs ?_; intro rbCur0
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_serB0_loop (pl' := plB0) (sp := sp) (x19v := sp + 0x3db0#64) (x20v := sp + 0x2730#64) (x21v := outPtr) (x22v := sp + 0x0ed0#64) (rb0 := rbCur0)
      (src := sp + 0x3df0#64) (dst := sp + 0x4410#64)
      (hsHat 0).1 (by decide) (hsHat 0).2 (sampleVecCbd2_polyNtt_lt sigma 0 0 (by decide))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (by dsimp only [rbCur0]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl) rfl rfl
      fun rbB0 hkB0 => ?_)
  refine reaches_exit_kp_subAtom serB0SubAtom rfl hlinkB0 (endOff := 0x7528)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo (sp + 0x4410#64) .full (byteEncode 12 (sHat.getD 0 zeroPoly)) ∗
      ptsToUninit (sp + 0x6cf0#64) 0x180 ∗ ptsToUninit outPtr 0x180 ∗
      ptsTo (sp + 0x3df0#64) .full (poly32Bytes (PolyVec128 (sHat16 0))) ∗
      ptsTo (sp + 0x3ff0#64) .full (poly32Bytes (PolyVec128 (sHat16 1))) ∗
      ptsTo (sp + 0x41f0#64) .full (poly32Bytes (PolyVec128 (sHat16 2))) ∗
      (ptsTo (sp + 0x3db0#64) .full (leBytes128 vr0) ∗
       ptsTo (sp + 0x3dc0#64) .full (leBytes128 vr1) ∗
       ptsTo (sp + 0x3dd0#64) .full (leBytes128 vh0) ∗
       ptsTo (sp + 0x3de0#64) .full (leBytes128 vh1) ∗
       ptsToUninit (outPtr + 0x180#64) 0x180 ∗ ptsToUninit (outPtr + 0x300#64) 0x180 ∗
       ptsToUninit (outPtr + 0x480#64) 0x480 ∗
       ptsToUninit (outPtr + 0x900#64) 16 ∗ ptsToUninit (outPtr + 0x910#64) 16 ∗
       ptsToUninit (outPtr + 0x920#64) 16 ∗ ptsToUninit (outPtr + 0x930#64) 16 ∗
       ptsToUninit (outPtr + 0x940#64) 16 ∗ ptsToUninit (outPtr + 0x950#64) 16 ∗
       ptsTo (sp + 0x6870#64) .full pk2 ∗ ptsTo (sp + 0x2710#64) .full z ∗
       ptsTo (sp + 0x7190#64) .full rho ∗ ptsTo (sp + 0x71b0#64) .full hPk ∗
       (ptsTo seedPtr dqSeed seed.toList ∗ kpHeaderSep sp seedPtr outPtr rho ∗
        ptsToUninit (sp + 0x0040#64) 0x2090 ∗ ptsTo (sp + 0x20d0#64) .full rho ∗
        ptsToUninit (sp + 0x20f0#64) 0x20 ∗ polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
        ptsToUninit (sp + 0x2730#64) 0x180 ∗ ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
        ptsTo (sp + 0x43f0#64) .full z ∗ ptsToUninit (sp + 0x4590#64) 0x480 ∗
        ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗ ptsToUninit (sp + 0x6e70#64) 0x320 ∗
        ptsToUninit (sp + 0x71d0#64) 0x310 ∗ ptsTo (sp + 0x74e0#64) .full hPk ∗
        ptsToUninit (sp + 0x7500#64) 0x10 ∗ R))) rfl ?_ (by sep_frame)
  -- Copies 0 (`+0x7528 .. +0x755c`):
  rcases hkB0 with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbB0; rename_i simdB0; cases simdB0
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_steps 7
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (sHat.getD 0 zeroPoly))
    (dst := sp + 0x6cf0#64) (src := sp + 0x4410#64) (len := 384)
    (x19v := sp + 0x3db0#64) (x20v := sp + 0x4410#64)
    (x21v := outPtr) (x22v := sp + 0x0ed0#64)
    hpl.ven_7544 hsp16 (byteEncode_length 12 _)
    (sp_off_len_bound hsp_bnd 0x6cf0 384) (sp_off_len_bound hsp_bnd 0x4410 384)
    (hw := dk_call26_word) (hcont := fun rbB0a hkB0a => ?_)
  rcases hkB0a with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbB0a; rename_i simdB0a; cases simdB0a
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_steps 4
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (sHat.getD 0 zeroPoly))
    (dst := outPtr) (src := sp + 0x6cf0#64) (len := 384)
    (x19v := sp + 0x3db0#64) (x20v := sp + 0x4410#64)
    (x21v := outPtr) (x22v := sp + 0x0ed0#64)
    hpl.ven_7558 hsp16 (byteEncode_length 12 _)
    (by omega) (sp_off_len_bound hsp_bnd 0x6cf0 384)
    (hw := dk_call26_word) (hcont := fun rbB0b hkB0b => ?_)
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x4410#64) ?_
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x6cf0#64) ?_
  -- 2. Preamble 1 (`+0x755c .. +0x75dc`) + `step_serB12_loop` #1 (`+0x75dc .. +0x7674`):
  rw [ptsToUninit_384_eq_slots24 (sp + 0x4410#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_pull_kp_ctx (pl := pl) ?_
  refine reaches_enter_kp_subAtom (start := 0x755c) (len := 0x80) serBZero1SubAtom rfl dk_slice_eq fun plZ1 hlinkZ1 => ?_
  rcases hkB0b with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbB0b; rename_i simdB0b; cases simdB0b
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_sub_steps to 0x80
  simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_exit_kp_subAtom serBZero1SubAtom rfl hlinkZ1 (endOff := 0x75dc)
    (P' := ptsTo (sp + 0x3ff0#64) .full (poly32Bytes (PolyVec128 (sHat16 1))) ∗
      ptsTo (sp + 0x4410#64) .full (List.replicate 384 0#8) ∗
      (FromSeedLoadedCtx pl ∗ StackBelow sp remCap ∗
       ptsTo outPtr .full (byteEncode 12 (sHat.getD 0 zeroPoly)) ∗
       ptsToUninit (outPtr + 0x180#64) 0x180 ∗ ptsToUninit (sp + 0x6cf0#64) 0x180 ∗
       ptsTo (sp + 0x3df0#64) .full (poly32Bytes (PolyVec128 (sHat16 0))) ∗
       ptsTo (sp + 0x41f0#64) .full (poly32Bytes (PolyVec128 (sHat16 2))) ∗
       (ptsTo (sp + 0x3db0#64) .full (leBytes128 vr0) ∗
        ptsTo (sp + 0x3dc0#64) .full (leBytes128 vr1) ∗
        ptsTo (sp + 0x3dd0#64) .full (leBytes128 vh0) ∗
        ptsTo (sp + 0x3de0#64) .full (leBytes128 vh1) ∗
        ptsToUninit (outPtr + 0x300#64) 0x180 ∗ ptsToUninit (outPtr + 0x480#64) 0x480 ∗
        ptsToUninit (outPtr + 0x900#64) 16 ∗ ptsToUninit (outPtr + 0x910#64) 16 ∗
        ptsToUninit (outPtr + 0x920#64) 16 ∗ ptsToUninit (outPtr + 0x930#64) 16 ∗
        ptsToUninit (outPtr + 0x940#64) 16 ∗ ptsToUninit (outPtr + 0x950#64) 16 ∗
        ptsTo (sp + 0x6870#64) .full pk2 ∗ ptsTo (sp + 0x2710#64) .full z ∗
        ptsTo (sp + 0x7190#64) .full rho ∗ ptsTo (sp + 0x71b0#64) .full hPk ∗
        (ptsTo seedPtr dqSeed seed.toList ∗ kpHeaderSep sp seedPtr outPtr rho ∗
         ptsToUninit (sp + 0x0040#64) 0x2090 ∗ ptsTo (sp + 0x20d0#64) .full rho ∗
         ptsToUninit (sp + 0x20f0#64) 0x20 ∗ polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
         ptsToUninit (sp + 0x2730#64) 0x180 ∗ ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
         ptsTo (sp + 0x43f0#64) .full z ∗ ptsToUninit (sp + 0x4590#64) 0x480 ∗
         ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗ ptsToUninit (sp + 0x6e70#64) 0x320 ∗
         ptsToUninit (sp + 0x71d0#64) 0x310 ∗ ptsTo (sp + 0x74e0#64) .full hPk ∗
         ptsToUninit (sp + 0x7500#64) 0x10 ∗ R)))) rfl ?_ ?_
  swap
  · rw [← slots24_zero_eq_ptsTo_384 (sp + 0x4410#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
  refine reaches_enter_kp_subAtom (start := 0x75dc) (len := 0x98) serB12SubAtom rfl dk_slice_eq fun plB1 hlinkB1 => ?_
  refine with_kp_regs ?_; intro rbCur1
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_serB12_loop (pl' := plB1) (sp := sp) (x19v := sp + 0x3db0#64) (x21v := outPtr) (x22v := sp + 0x0ed0#64) (rb0 := rbCur1)
      (src := sp + 0x3ff0#64) (dst := sp + 0x4410#64)
      (hsHat 1).1 (by decide) (hsHat 1).2 (sampleVecCbd2_polyNtt_lt sigma 0 1 (by decide))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by dsimp only [rbCur1]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl) rfl rfl
      fun rbB1 hkB1 => ?_)
  refine reaches_exit_kp_subAtom serB12SubAtom rfl hlinkB1 (endOff := 0x7674)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo (sp + 0x4410#64) .full (byteEncode 12 (sHat.getD 1 zeroPoly)) ∗
      ptsToUninit (sp + 0x6cf0#64) 0x180 ∗ ptsToUninit (outPtr + 0x180#64) 0x180 ∗
      ptsTo outPtr .full (byteEncode 12 (sHat.getD 0 zeroPoly)) ∗
      ptsTo (sp + 0x3df0#64) .full (poly32Bytes (PolyVec128 (sHat16 0))) ∗
      ptsTo (sp + 0x3ff0#64) .full (poly32Bytes (PolyVec128 (sHat16 1))) ∗
      ptsTo (sp + 0x41f0#64) .full (poly32Bytes (PolyVec128 (sHat16 2))) ∗
      (ptsTo (sp + 0x3db0#64) .full (leBytes128 vr0) ∗
       ptsTo (sp + 0x3dc0#64) .full (leBytes128 vr1) ∗
       ptsTo (sp + 0x3dd0#64) .full (leBytes128 vh0) ∗
       ptsTo (sp + 0x3de0#64) .full (leBytes128 vh1) ∗
       ptsToUninit (outPtr + 0x300#64) 0x180 ∗ ptsToUninit (outPtr + 0x480#64) 0x480 ∗
       ptsToUninit (outPtr + 0x900#64) 16 ∗ ptsToUninit (outPtr + 0x910#64) 16 ∗
       ptsToUninit (outPtr + 0x920#64) 16 ∗ ptsToUninit (outPtr + 0x930#64) 16 ∗
       ptsToUninit (outPtr + 0x940#64) 16 ∗ ptsToUninit (outPtr + 0x950#64) 16 ∗
       ptsTo (sp + 0x6870#64) .full pk2 ∗ ptsTo (sp + 0x2710#64) .full z ∗
       ptsTo (sp + 0x7190#64) .full rho ∗ ptsTo (sp + 0x71b0#64) .full hPk ∗
       (ptsTo seedPtr dqSeed seed.toList ∗ kpHeaderSep sp seedPtr outPtr rho ∗
        ptsToUninit (sp + 0x0040#64) 0x2090 ∗ ptsTo (sp + 0x20d0#64) .full rho ∗
        ptsToUninit (sp + 0x20f0#64) 0x20 ∗ polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
        ptsToUninit (sp + 0x2730#64) 0x180 ∗ ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
        ptsTo (sp + 0x43f0#64) .full z ∗ ptsToUninit (sp + 0x4590#64) 0x480 ∗
        ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗ ptsToUninit (sp + 0x6e70#64) 0x320 ∗
        ptsToUninit (sp + 0x71d0#64) 0x310 ∗ ptsTo (sp + 0x74e0#64) .full hPk ∗
        ptsToUninit (sp + 0x7500#64) 0x10 ∗ R))) rfl ?_ (by sep_frame)
  -- Copies 1 (`+0x7674 .. +0x76a8`):
  rcases hkB1 with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbB1; rename_i simdB1; cases simdB1
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_steps 7
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (sHat.getD 1 zeroPoly))
    (dst := sp + 0x6cf0#64) (src := sp + 0x4410#64) (len := 384)
    (x19v := sp + 0x3db0#64) (x20v := sp + 0x4410#64)
    (x21v := outPtr) (x22v := sp + 0x0ed0#64)
    hpl.ven_7690 hsp16 (byteEncode_length 12 _)
    (sp_off_len_bound hsp_bnd 0x6cf0 384) (sp_off_len_bound hsp_bnd 0x4410 384)
    (hw := dk_call26_word) (hcont := fun rbB1a hkB1a => ?_)
  rcases hkB1a with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbB1a; rename_i simdB1a; cases simdB1a
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_steps 4
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (sHat.getD 1 zeroPoly))
    (dst := outPtr + 0x180#64) (src := sp + 0x6cf0#64) (len := 384)
    (x19v := sp + 0x3db0#64) (x20v := sp + 0x4410#64)
    (x21v := outPtr) (x22v := sp + 0x0ed0#64)
    hpl.ven_76a4 hsp16 (byteEncode_length 12 _)
    (out_off_len_bound hout_bnd 0x180 384) (sp_off_len_bound hsp_bnd 0x6cf0 384)
    (hw := dk_call26_word) (hcont := fun rbB1b hkB1b => ?_)
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x4410#64) ?_
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x6cf0#64) ?_
  -- 3. Preamble 2 (`+0x76a8 .. +0x7728`) + `step_serB12_loop` #2 (`+0x7728 .. +0x77c0`):
  rw [ptsToUninit_384_eq_slots24 (sp + 0x4410#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_pull_kp_ctx (pl := pl) ?_
  refine reaches_enter_kp_subAtom (start := 0x76a8) (len := 0x80) serBZero2SubAtom rfl dk_slice_eq fun plZ2 hlinkZ2 => ?_
  rcases hkB1b with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbB1b; rename_i simdB1b; cases simdB1b
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_sub_steps to 0x80
  simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_exit_kp_subAtom serBZero2SubAtom rfl hlinkZ2 (endOff := 0x7728)
    (P' := ptsTo (sp + 0x41f0#64) .full (poly32Bytes (PolyVec128 (sHat16 2))) ∗
      ptsTo (sp + 0x4410#64) .full (List.replicate 384 0#8) ∗
      (FromSeedLoadedCtx pl ∗ StackBelow sp remCap ∗
       ptsTo outPtr .full (byteEncode 12 (sHat.getD 0 zeroPoly)) ∗
       ptsTo (outPtr + 0x180#64) .full (byteEncode 12 (sHat.getD 1 zeroPoly)) ∗
       ptsToUninit (outPtr + 0x300#64) 0x180 ∗ ptsToUninit (sp + 0x6cf0#64) 0x180 ∗
       ptsTo (sp + 0x3df0#64) .full (poly32Bytes (PolyVec128 (sHat16 0))) ∗
       ptsTo (sp + 0x3ff0#64) .full (poly32Bytes (PolyVec128 (sHat16 1))) ∗
       (ptsTo (sp + 0x3db0#64) .full (leBytes128 vr0) ∗
        ptsTo (sp + 0x3dc0#64) .full (leBytes128 vr1) ∗
        ptsTo (sp + 0x3dd0#64) .full (leBytes128 vh0) ∗
        ptsTo (sp + 0x3de0#64) .full (leBytes128 vh1) ∗
        ptsToUninit (outPtr + 0x480#64) 0x480 ∗
        ptsToUninit (outPtr + 0x900#64) 16 ∗ ptsToUninit (outPtr + 0x910#64) 16 ∗
        ptsToUninit (outPtr + 0x920#64) 16 ∗ ptsToUninit (outPtr + 0x930#64) 16 ∗
        ptsToUninit (outPtr + 0x940#64) 16 ∗ ptsToUninit (outPtr + 0x950#64) 16 ∗
        ptsTo (sp + 0x6870#64) .full pk2 ∗ ptsTo (sp + 0x2710#64) .full z ∗
        ptsTo (sp + 0x7190#64) .full rho ∗ ptsTo (sp + 0x71b0#64) .full hPk ∗
        (ptsTo seedPtr dqSeed seed.toList ∗ kpHeaderSep sp seedPtr outPtr rho ∗
         ptsToUninit (sp + 0x0040#64) 0x2090 ∗ ptsTo (sp + 0x20d0#64) .full rho ∗
         ptsToUninit (sp + 0x20f0#64) 0x20 ∗ polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
         ptsToUninit (sp + 0x2730#64) 0x180 ∗ ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
         ptsTo (sp + 0x43f0#64) .full z ∗ ptsToUninit (sp + 0x4590#64) 0x480 ∗
         ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗ ptsToUninit (sp + 0x6e70#64) 0x320 ∗
         ptsToUninit (sp + 0x71d0#64) 0x310 ∗ ptsTo (sp + 0x74e0#64) .full hPk ∗
         ptsToUninit (sp + 0x7500#64) 0x10 ∗ R)))) rfl ?_ ?_
  swap
  · rw [← slots24_zero_eq_ptsTo_384 (sp + 0x4410#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
  refine reaches_enter_kp_subAtom serB12SubAtom rfl
    (start := 0x7728) (len := 0x98) dk_slice_eq fun plB2 hlinkB2 => ?_
  refine with_kp_regs ?_; intro rbCur2
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_serB12_loop (pl' := plB2) (sp := sp) (x19v := sp + 0x3db0#64) (x21v := outPtr) (x22v := sp + 0x0ed0#64) (rb0 := rbCur2)
      (src := sp + 0x41f0#64) (dst := sp + 0x4410#64)
      (hsHat 2).1 (by decide) (hsHat 2).2 (sampleVecCbd2_polyNtt_lt sigma 0 2 (by decide))
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by dsimp only [rbCur2]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; rfl) rfl rfl
      fun rbB2 hkB2 => ?_)
  refine reaches_exit_kp_subAtom serB12SubAtom rfl hlinkB2 (endOff := 0x77c0)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo (sp + 0x4410#64) .full (byteEncode 12 (sHat.getD 2 zeroPoly)) ∗
      ptsToUninit (sp + 0x6cf0#64) 0x180 ∗ ptsToUninit (outPtr + 0x300#64) 0x180 ∗
      ptsToUninit (outPtr + 0x480#64) 0x480 ∗ ptsTo (sp + 0x6870#64) .full pk2 ∗
      ptsTo outPtr .full (byteEncode 12 (sHat.getD 0 zeroPoly)) ∗
      ptsTo (outPtr + 0x180#64) .full (byteEncode 12 (sHat.getD 1 zeroPoly)) ∗
      polyVec3Sep (sp + 0x3df0#64) .full sHat16 ∗
      (ptsTo (sp + 0x3db0#64) .full (leBytes128 vr0) ∗
       ptsTo (sp + 0x3dc0#64) .full (leBytes128 vr1) ∗
       ptsTo (sp + 0x3dd0#64) .full (leBytes128 vh0) ∗
       ptsTo (sp + 0x3de0#64) .full (leBytes128 vh1) ∗
       ptsToUninit (outPtr + 0x900#64) 16 ∗ ptsToUninit (outPtr + 0x910#64) 16 ∗
       ptsToUninit (outPtr + 0x920#64) 16 ∗ ptsToUninit (outPtr + 0x930#64) 16 ∗
       ptsToUninit (outPtr + 0x940#64) 16 ∗ ptsToUninit (outPtr + 0x950#64) 16 ∗
       ptsTo (sp + 0x2710#64) .full z ∗
       ptsTo (sp + 0x7190#64) .full rho ∗ ptsTo (sp + 0x71b0#64) .full hPk ∗
       (ptsTo seedPtr dqSeed seed.toList ∗ kpHeaderSep sp seedPtr outPtr rho ∗
        ptsToUninit (sp + 0x0040#64) 0x2090 ∗ ptsTo (sp + 0x20d0#64) .full rho ∗
        ptsToUninit (sp + 0x20f0#64) 0x20 ∗ polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
        ptsToUninit (sp + 0x2730#64) 0x180 ∗ ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
        ptsTo (sp + 0x43f0#64) .full z ∗ ptsToUninit (sp + 0x4590#64) 0x480 ∗
        ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗ ptsToUninit (sp + 0x6e70#64) 0x320 ∗
        ptsToUninit (sp + 0x71d0#64) 0x310 ∗ ptsTo (sp + 0x74e0#64) .full hPk ∗
        ptsToUninit (sp + 0x7500#64) 0x10 ∗ R))) rfl ?_ (by rw [hsHat_3df0]; sep_frame)
  -- Copies 2 (`+0x77c0 .. +0x77ec`) + `pk2` copy (`+0x77ec .. +0x7800`):
  rcases hkB2 with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbB2; rename_i simdB2; cases simdB2
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_steps 5
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (sHat.getD 2 zeroPoly))
    (dst := sp + 0x6cf0#64) (src := sp + 0x4410#64) (len := 384)
    (x19v := sp + 0x3db0#64) (x20v := sp + 0x4410#64)
    (x21v := outPtr) (x22v := sp + 0x0ed0#64)
    hpl.ven_77d4 hsp16 (byteEncode_length 12 _)
    (sp_off_len_bound hsp_bnd 0x6cf0 384) (sp_off_len_bound hsp_bnd 0x4410 384)
    (hw := dk_call26_word) (hcont := fun rbB2a hkB2a => ?_)
  rcases hkB2a with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbB2a; rename_i simdB2a; cases simdB2a
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_steps 4
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (sHat.getD 2 zeroPoly))
    (dst := outPtr + 0x300#64) (src := sp + 0x6cf0#64) (len := 384)
    (x19v := sp + 0x3db0#64) (x20v := sp + 0x4410#64)
    (x21v := outPtr) (x22v := sp + 0x0ed0#64)
    hpl.ven_77e8 hsp16 (byteEncode_length 12 _)
    (out_off_len_bound hout_bnd 0x300 384) (sp_off_len_bound hsp_bnd 0x6cf0 384)
    (hw := dk_call26_word) (hcont := fun rbB2b hkB2b => ?_)
  rcases hkB2b with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbB2b; rename_i simdB2b; cases simdB2b
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_steps 4
  refine step_kp_memcpy_uninit hpl .full pk2
    (dst := outPtr + 0x480#64) (src := sp + 0x6870#64) (len := 1152)
    (x19v := sp + 0x3db0#64) (x20v := sp + 0x4410#64)
    (x21v := outPtr) (x22v := sp + 0x0ed0#64)
    hpl.ven_77fc hsp16 hpk2_len
    (out_off_len_bound hout_bnd 0x480 1152) (sp_off_len_bound hsp_bnd 0x6870 1152)
    (hw := dk_call26_word) (hcont := fun rbPk hkPk => ?_)
  -- 4. Tail stores `rho || hPk || z` (`+0x7800 .. +0x782c`):
  have hz_2710 : ptsTo (sp + 0x2710#64) .full z =
      (ptsTo (sp + 0x2710#64) .full (leBytes128 vz0) ∗
       ptsTo (sp + 0x2720#64) .full (leBytes128 vz1)) := by
    rw [hz_eq, ptsTo_append (by simp), AtomSep.length_leBytes128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [hz_2710]
  refine reaches_enter_kp_subAtom (start := 0x7800) (len := 0x2c) dkTailSubAtom rfl dk_slice_eq fun plT hlinkT => ?_
  rcases hkPk with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbPk; rename_i simdPk; cases simdPk
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_sub_steps to 0x2c
  -- Merge `[outPtr .. outPtr + 2400)` into `(mlkem768Incremental.keyPair seed).toList`:
  have hm_out :
      (ptsTo outPtr .full (byteEncode 12 (sHat.getD 0 zeroPoly)) ∗
       ptsTo (outPtr + 0x180#64) .full (byteEncode 12 (sHat.getD 1 zeroPoly)) ∗
       ptsTo (outPtr + 0x300#64) .full (byteEncode 12 (sHat.getD 2 zeroPoly)) ∗
       ptsTo (outPtr + 0x480#64) .full pk2 ∗
       ptsTo (outPtr + 0x900#64) .full (leBytes128 vr0) ∗
       ptsTo (outPtr + 0x910#64) .full (leBytes128 vr1) ∗
       ptsTo (outPtr + 0x920#64) .full (leBytes128 vh0) ∗
       ptsTo (outPtr + 0x930#64) .full (leBytes128 vh1) ∗
       ptsTo (outPtr + 0x940#64) .full (leBytes128 vz0) ∗
       ptsTo (outPtr + 0x950#64) .full (leBytes128 vz1)) =
      ptsTo outPtr .full (mlkem768Incremental.keyPair seed).toList := by
    let dkPke := ((List.range 3).map fun i => byteEncode 12 (sHat.getD i zeroPoly)).flatten
    have hdk_eq : dkPke =
        byteEncode 12 (sHat.getD 0 zeroPoly) ++
        (byteEncode 12 (sHat.getD 1 zeroPoly) ++ byteEncode 12 (sHat.getD 2 zeroPoly)) :=
      range3_map_flatten (fun i => byteEncode 12 (sHat.getD i zeroPoly))
    have hkp_eq : (mlkem768Incremental.keyPair seed).toList =
        byteEncode 12 (sHat.getD 0 zeroPoly) ++
        (byteEncode 12 (sHat.getD 1 zeroPoly) ++
        (byteEncode 12 (sHat.getD 2 zeroPoly) ++
        (pk2 ++ (leBytes128 vr0 ++ (leBytes128 vr1 ++
        (leBytes128 vh0 ++ (leBytes128 vh1 ++ (leBytes128 vz0 ++ leBytes128 vz1)))))))) := by
      rw [mlkem768Incremental_keyPair_toList]
      change dkPke ++ (pk2 ++ rho) ++ hPk ++ z = _
      rw [hdk_eq, hrho_eq, hhPk_eq, hz_eq]
      simp [List.append_assoc]
    have hbe (i : Nat) : (byteEncode 12 (sHat.getD i zeroPoly)).length = 384 := byteEncode_length 12 _
    rw [hkp_eq,
        ptsTo_append (by simp [hpk2_len]),
        ptsTo_append (by simp [hpk2_len]),
        ptsTo_append (by simp [hpk2_len]),
        ptsTo_append (by simp [hpk2_len]),
        ptsTo_append (by simp), ptsTo_append (by simp),
        ptsTo_append (by simp), ptsTo_append (by simp),
        ptsTo_append (by simp)]
    simp only [hbe, hpk2_len, AtomSep.length_leBytes128, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_exit_kp_subAtom dkTailSubAtom rfl hlinkT (endOff := 0x782c)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp remCap ∗
      ptsTo seedPtr dqSeed seed.toList ∗
      ptsTo outPtr .full (mlkem768Incremental.keyPair seed).toList ∗
      kpHeaderSep sp seedPtr outPtr rho ∗ ptsToUninit (sp + 0x0040#64) 0x2090 ∗
      ptsTo (sp + 0x20d0#64) .full rho ∗ ptsToUninit (sp + 0x20f0#64) 0x20 ∗
      polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
      ptsTo (sp + 0x2710#64) .full z ∗
      ptsToUninit (sp + 0x2730#64) 0x180 ∗ ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
      ptsTo (sp + 0x3db0#64) .full (leBytes128 vr0) ∗
      ptsTo (sp + 0x3dc0#64) .full (leBytes128 vr1) ∗
      ptsTo (sp + 0x3dd0#64) .full (leBytes128 vh0) ∗
      ptsTo (sp + 0x3de0#64) .full (leBytes128 vh1) ∗
      polyVec3Sep (sp + 0x3df0#64) .full sHat16 ∗ ptsTo (sp + 0x43f0#64) .full z ∗
      ptsTo (sp + 0x4410#64) .full (byteEncode 12 (sHat.getD 2 zeroPoly)) ∗
      ptsToUninit (sp + 0x4590#64) 0x480 ∗ ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗
      ptsTo (sp + 0x6870#64) .full pk2 ∗
      ptsTo (sp + 0x6cf0#64) .full (byteEncode 12 (sHat.getD 2 zeroPoly)) ∗
      ptsToUninit (sp + 0x6e70#64) 0x320 ∗
      ptsTo (sp + 0x7190#64) .full rho ∗ ptsTo (sp + 0x71b0#64) .full hPk ∗
      ptsToUninit (sp + 0x71d0#64) 0x310 ∗ ptsTo (sp + 0x74e0#64) .full hPk ∗
      ptsToUninit (sp + 0x7500#64) 0x10 ∗ R) rfl ?_ ?_
  swap
  · rw [hz_2710, ← hm_out]; sep_frame
  -- 5. Forget all stack slots and merge `[sp .. sp + 0x7510)` into `ptsToUninit sp 0x7510`:
  unfold kpHeaderSep
  refine reaches_forget_at hrho_len (addr := sp) ?_
  refine reaches_forget_at (AtomSep.Pure.leBytes64_length seedPtr) (addr := sp + 0x0028#64) ?_
  refine reaches_forget_at (AtomSep.Pure.leBytes64_length outPtr) (addr := sp + 0x0030#64) ?_
  refine reaches_forget_at (AtomSep.Pure.leBytes64_length (sp + 0x0ed0#64)) (addr := sp + 0x0038#64) ?_
  refine reaches_forget_at hrho_len (addr := sp + 0x20d0#64) ?_
  refine reaches_bupd_at (polyVec3Sep_to_uninit (sp + 0x2110#64) sHat16) ?_
  refine reaches_forget_at hz_len (addr := sp + 0x2710#64) ?_
  refine reaches_forget_at (AtomSep.length_leBytes128 vr0) (addr := sp + 0x3db0#64) ?_
  refine reaches_forget_at (AtomSep.length_leBytes128 vr1) (addr := sp + 0x3dc0#64) ?_
  refine reaches_forget_at (AtomSep.length_leBytes128 vh0) (addr := sp + 0x3dd0#64) ?_
  refine reaches_forget_at (AtomSep.length_leBytes128 vh1) (addr := sp + 0x3de0#64) ?_
  refine reaches_bupd_at (polyVec3Sep_to_uninit (sp + 0x3df0#64) sHat16) ?_
  refine reaches_forget_at hz_len (addr := sp + 0x43f0#64) ?_
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x4410#64) ?_
  refine reaches_forget_at hpk2_len (addr := sp + 0x6870#64) ?_
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x6cf0#64) ?_
  refine reaches_forget_at hrho_len (addr := sp + 0x7190#64) ?_
  refine reaches_forget_at hhPk_len (addr := sp + 0x71b0#64) ?_
  refine reaches_forget_at hhPk_len (addr := sp + 0x74e0#64) ?_
  have hm_stack : ptsToUninit sp 0x7510 =
      (ptsToUninit sp 32 ∗ ptsToUninit (sp + 0x0020#64) 8 ∗
       ptsToUninit (sp + 0x0028#64) 8 ∗ ptsToUninit (sp + 0x0030#64) 8 ∗
       ptsToUninit (sp + 0x0038#64) 8 ∗ ptsToUninit (sp + 0x0040#64) 0x2090 ∗
       ptsToUninit (sp + 0x20d0#64) 32 ∗ ptsToUninit (sp + 0x20f0#64) 0x20 ∗
       ptsToUninit (sp + 0x2110#64) 0x0600 ∗ ptsToUninit (sp + 0x2710#64) 32 ∗
       ptsToUninit (sp + 0x2730#64) 0x180 ∗ ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
       ptsToUninit (sp + 0x3db0#64) 16 ∗ ptsToUninit (sp + 0x3dc0#64) 16 ∗
       ptsToUninit (sp + 0x3dd0#64) 16 ∗ ptsToUninit (sp + 0x3de0#64) 16 ∗
       ptsToUninit (sp + 0x3df0#64) 0x0600 ∗ ptsToUninit (sp + 0x43f0#64) 32 ∗
       ptsToUninit (sp + 0x4410#64) 384 ∗ ptsToUninit (sp + 0x4590#64) 0x480 ∗
       ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗ ptsToUninit (sp + 0x6870#64) 1152 ∗
       ptsToUninit (sp + 0x6cf0#64) 384 ∗ ptsToUninit (sp + 0x6e70#64) 0x320 ∗
       ptsToUninit (sp + 0x7190#64) 32 ∗ ptsToUninit (sp + 0x71b0#64) 32 ∗
       ptsToUninit (sp + 0x71d0#64) 0x310 ∗ ptsToUninit (sp + 0x74e0#64) 32 ∗
       ptsToUninit (sp + 0x7500#64) 0x10) := by
    rw [show (0x7510 : Nat) =
      32 + (8 + (8 + (8 + (8 + (0x2090 + (32 + (0x20 + (0x0600 + (32 + (0x180 + (0x1500 +
      (16 + (16 + (16 + (16 + (0x0600 + (32 + (384 + (0x480 + (0x1e60 + (1152 +
      (384 + (0x320 + (32 + (32 + (0x310 + (32 + 0x10))))))))))))))))))))))))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_pull_kp_ctx (pl := pl) ?_
  refine with_kp_regs ?_; intro rbEnd
  refine reaches_drop_kp_code (hcont rbEnd rfl) ?_
  rw [hm_stack]; sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeDk
