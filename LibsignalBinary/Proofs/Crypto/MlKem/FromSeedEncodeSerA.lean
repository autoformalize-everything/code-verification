/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSer -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeTrans -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodePk
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules

/-!
# Track D Second `tHat` Serialization Pass & `sHat ++ z` Staging (`FromSeedEncodeSerA`)

Proves `+0x6fa8 .. +0x73e8` of `generateKeypairAtom`:
1. Copies `rho ++ hPk` (`64` B) to `[sp + 0x7190 .. sp + 0x71d0)` and zeroes `[sp + 0x69f0 .. sp + 0x6cf0)` (`+0x6fa8 .. +0x6fdc`),
2. Runs `serA0` (`+0x7054 .. +0x70f0`) and `serA12` twice (`+0x71a8 .. +0x7240` and `+0x72f8 .. +0x7390`, loading `x21 = outPtr` at `+0x7130`), assembling `pk2` (`1,152` B) at `[sp + 0x6870 .. sp + 0x6cf0)`,
3. Copies `sHat ++ z` (`1,568` B) from `[sp + 0x2110 .. sp + 0x2730)` to `[sp + 0x3df0 .. sp + 0x4410)` (`+0x73e4`)
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSerA

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp MachineRegs StackBelow Entails Reaches regsOwn ptsTo ptsTo_append
  ptsToUninit ptsToUninit_add
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom FromSeedPlacement FromSeedLoadedCtx
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes poly32Bytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase (polyAdd_getD_lt_mlkemQ)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedTrackSpecs (
  kpHeaderSep polyVec3Sep Vec3Represents
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSer (
  CalleeKeep serA0SubAtom serA12SubAtom step_serA0_loop step_serA12_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall (
  bv64_add_eq sp_off_len_bound bytes32_exists_pair
  reaches_forget_at reaches_enter_kp_subAtom reaches_exit_kp_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeTrans (
  with_kp_regs step_kp_memcpy_uninit step_kp_memset_uninit
  range3_map_flatten ptsToUninit_384_eq_slots24 slots24_zero_eq_ptsTo_384
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep (kpSubStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodePk (polyVec3Sep_eq_ptsTo)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 zeroPoly polyAdd byteEncode vecDotNtt
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncode_length)

@[expose] def serAInitBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6fa8 0x30
@[expose] def serAInitSubAtom : CodeAtom := subAtom 4510 serAInitBytes

@[expose] def serAZero0Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6fdc 0x78
@[expose] def serAZero0SubAtom : CodeAtom := subAtom 4511 serAZero0Bytes

@[expose] def serAZero1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x7128 0x80
@[expose] def serAZero1SubAtom : CodeAtom := subAtom 4512 serAZero1Bytes

@[expose] def serAZero2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x727c 0x7c
@[expose] def serAZero2SubAtom : CodeAtom := subAtom 4513 serAZero2Bytes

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

private def serAWin : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6fa8 0x0440

private theorem serAWin_eq :
    serAWin = (generateKeypairAtom.bytes.drop 0x6fa8).take 0x0440 :=
  fast_slice_eq rfl rfl

private theorem serAWin_len : serAWin.length = 0x0440 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem serA_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0x6fa8 ≤ start := by decide)
    (hbnd : start - 0x6fa8 + len ≤ 0x0440 := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0x6fa8) serAWin)).isSome = true := by rfl) :
    sub = (generateKeypairAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := serAWin) (start := start - 0x6fa8) (len := len) hlen hm
  rw [serAWin_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0x6fa8 + (start - 0x6fa8) = start by omega] at hsub
  exact hsub

private theorem serA_call26_word {off : Nat}
    (hge : 0x6fa8 ≤ off := by decide)
    (hbnd : off - 0x6fa8 + 4 ≤ 0x0440 := by decide)
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off - 0x6fa8) serAWin) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    Arm64.word32OfBytesLE generateKeypairAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  have htake := serA_slice_eq (sub := (serAWin.drop (off - 0x6fa8)).take 4) (start := off) (len := 4)
    hge hbnd
    (by rw [AtomSep.Process.fastLenBytes_eq_length, List.length_take, List.length_drop, serAWin_len]; omega)
    (by
      rw [AtomSep.Process.fastDropBytes_eq_drop]
      have hpre := AtomSep.Process.fastMatchBytes_of_prefix
        ((serAWin.drop (off - 0x6fa8)).take 4) ((serAWin.drop (off - 0x6fa8)).drop 4)
      rw [List.take_append_drop] at hpre
      rw [hpre]; rfl)
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      Arm64.word32OfBytesLE xs k = Arm64.word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [Arm64.word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw generateKeypairAtom.bytes off, ← htake, ← hw serAWin (off - 0x6fa8),
      ← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private theorem reaches_pull_kp_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {pc : BitVec 64} {rb : MachineRegs} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ Q) post)
    (hperm : P ⊢ CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗ Q := by
      sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm h

attribute [local irreducible] byteEncode poly32Bytes PolyVec128 FromSeedLoadedCtx List.replicate

set_option maxHeartbeats 800000 in
theorem step_encode_serA {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl)
    {sp seedPtr outPtr : BitVec 64} {cap : Nat}
    {rho hPk z : List (BitVec 8)}
    {sHat16 tHat16 : Fin 3 → Poly16} {aMat : Array (Array Poly)} {sHat eHat : Array Poly}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hrho_len : rho.length = 32) (hhPk_len : hPk.length = 32) (hz_len : z.length = 32)
    (htHat : Vec3Represents 1664 tHat16
      (Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        polyAdd (vecDotNtt 3 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)))
    (hkeep : CalleeKeep sp (sp + 0x4410#64) (sp + 0x2730#64) (sp + 0x6cf0#64) (sp + 0x0ed0#64) rb)
    (hcont :
      let tHat : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        polyAdd (vecDotNtt 3 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
      let pk2 := ((List.range 3).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten
      ∀ rb' : MachineRegs,
        CalleeKeep sp (sp + 0x2730#64) (sp + 0x2730#64) outPtr (sp + 0x0ed0#64) rb' →
        Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x73e8#64)
          (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb' ∗ FromSeedLoadedCtx pl ∗
           StackBelow sp cap ∗
           kpHeaderSep sp seedPtr outPtr rho ∗
           ptsTo (sp + 0x20d0#64) .full rho ∗
           polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
           ptsTo (sp + 0x2710#64) .full z ∗
           ptsToUninit (sp + 0x2730#64) 0x180 ∗
           ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
           ptsToUninit (sp + 0x3db0#64) 0x40 ∗
           polyVec3Sep (sp + 0x3df0#64) .full sHat16 ∗
           ptsTo (sp + 0x43f0#64) .full z ∗
           polyVec3Sep (sp + 0x4410#64) .full tHat16 ∗
           ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗
           ptsTo (sp + 0x6870#64) .full pk2 ∗
           ptsToUninit (sp + 0x6cf0#64) 0x180 ∗
           ptsToUninit (sp + 0x6e70#64) 0x320 ∗
           ptsTo (sp + 0x7190#64) .full rho ∗
           ptsTo (sp + 0x71b0#64) .full hPk ∗
           ptsToUninit (sp + 0x71d0#64) 0x310 ∗
           ptsTo (sp + 0x74e0#64) .full hPk ∗ R) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x6fa8#64)
      (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rb ∗ FromSeedLoadedCtx pl ∗
       StackBelow sp cap ∗
       kpHeaderSep sp seedPtr outPtr rho ∗
       ptsTo (sp + 0x20d0#64) .full rho ∗
       polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
       ptsTo (sp + 0x2710#64) .full z ∗
       ptsToUninit (sp + 0x2730#64) 0x1ce0 ∗
       polyVec3Sep (sp + 0x4410#64) .full tHat16 ∗
       ptsToUninit (sp + 0x4a10#64) 0x2ad0 ∗
       ptsTo (sp + 0x74e0#64) .full hPk ∗ R) post := by
  let tHat : Array Poly := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    polyAdd (vecDotNtt 3 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly)
  have hcanon : ∀ (i : Fin 3) (idx : Nat), idx < 256 → (tHat.getD i.val zeroPoly).getD idx 0 < 3329 := by
    intro ⟨i, hi⟩ idx hidx
    have hget : tHat.getD i zeroPoly =
        polyAdd (vecDotNtt 3 (aMat.getD i #[]) sHat) (eHat.getD i zeroPoly) := by
      simp [tHat, Array.getD, hi]
    rw [hget]; exact polyAdd_getD_lt_mlkemQ _ _ hidx
  have hsp_2730 : ptsToUninit (sp + 0x2730#64) 0x1ce0 =
      (ptsToUninit (sp + 0x2730#64) 0x180 ∗
       ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
       ptsToUninit (sp + 0x3db0#64) 0x40 ∗
       ptsToUninit (sp + 0x3df0#64) 0x620) := by
    rw [show (0x1ce0 : Nat) = 0x180 + (0x1500 + (0x40 + 0x620)) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hsp_4a10 : ptsToUninit (sp + 0x4a10#64) 0x2ad0 =
      (ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗
       ptsToUninit (sp + 0x6870#64) 0x180 ∗
       ptsToUninit (sp + 0x69f0#64) 0x180 ∗
       ptsToUninit (sp + 0x6b70#64) 0x180 ∗
       ptsToUninit (sp + 0x6cf0#64) 0x180 ∗
       ptsToUninit (sp + 0x6e70#64) 0x320 ∗
       ptsToUninit (sp + 0x7190#64) 16 ∗
       ptsToUninit (sp + 0x71a0#64) 16 ∗
       ptsToUninit (sp + 0x71b0#64) 16 ∗
       ptsToUninit (sp + 0x71c0#64) 16 ∗
       ptsToUninit (sp + 0x71d0#64) 0x310) := by
    rw [show (0x2ad0 : Nat) =
      0x1e60 + (0x180 + (0x180 + (0x180 + (0x180 + (0x320 + (16 + (16 + (16 + (16 + 0x310)))))))))
      from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rcases bytes32_exists_pair hrho_len with ⟨vr0, vr1, hrho_eq⟩
  rcases bytes32_exists_pair hhPk_len with ⟨vh0, vh1, hhPk_eq⟩
  have hrho_20d0 : ptsTo (sp + 0x20d0#64) .full rho =
      (ptsTo (sp + 0x20d0#64) .full (leBytes128 vr0) ∗
       ptsTo (sp + 0x20e0#64) .full (leBytes128 vr1)) := by
    rw [hrho_eq, ptsTo_append (by simp), AtomSep.length_leBytes128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hhPk_74e0 : ptsTo (sp + 0x74e0#64) .full hPk =
      (ptsTo (sp + 0x74e0#64) .full (leBytes128 vh0) ∗
       ptsTo (sp + 0x74f0#64) .full (leBytes128 vh1)) := by
    rw [hhPk_eq, ptsTo_append (by simp), AtomSep.length_leBytes128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- 1. `+0x6fa8 .. +0x6fdc`: copy `rho ++ hPk` to `0x7190..0x71d0` + `memset(sp+0x69f0, 0, 0x300)`
  rw [hsp_2730, hsp_4a10, hrho_20d0, hhPk_74e0]
  refine reaches_enter_kp_subAtom (start := 0x6fa8) (len := 0x30) serAInitSubAtom rfl serA_slice_eq fun plI hlinkI => ?_
  rcases hkeep with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rb; rename_i simdI; cases simdI
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_sub_steps to 0x30
  have hrho_7190 :
      (ptsTo (sp + 0x7190#64) .full (leBytes128 vr0) ∗
       ptsTo (sp + 0x71a0#64) .full (leBytes128 vr1)) = ptsTo (sp + 0x7190#64) .full rho := by
    rw [hrho_eq, ptsTo_append (by simp), AtomSep.length_leBytes128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hhPk_71b0 :
      (ptsTo (sp + 0x71b0#64) .full (leBytes128 vh0) ∗
       ptsTo (sp + 0x71c0#64) .full (leBytes128 vh1)) = ptsTo (sp + 0x71b0#64) .full hPk := by
    rw [hhPk_eq, ptsTo_append (by simp), AtomSep.length_leBytes128]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hm_69f0 :
      (ptsToUninit (sp + 0x69f0#64) 0x180 ∗ ptsToUninit (sp + 0x6b70#64) 0x180) =
      ptsToUninit (sp + 0x69f0#64) 0x300 := by
    rw [show (0x300 : Nat) = 0x180 + 0x180 from rfl, ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_exit_kp_subAtom serAInitSubAtom rfl hlinkI (endOff := 0x6fd8)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp cap ∗ ptsToUninit (sp + 0x69f0#64) 0x300 ∗
      (kpHeaderSep sp seedPtr outPtr rho ∗ ptsTo (sp + 0x20d0#64) .full rho ∗
       polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗ ptsTo (sp + 0x2710#64) .full z ∗
       ptsToUninit (sp + 0x2730#64) 0x180 ∗ ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
       ptsToUninit (sp + 0x3db0#64) 0x40 ∗ ptsToUninit (sp + 0x3df0#64) 0x620 ∗
       polyVec3Sep (sp + 0x4410#64) .full tHat16 ∗ ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗
       ptsToUninit (sp + 0x6870#64) 0x180 ∗ ptsToUninit (sp + 0x6cf0#64) 0x180 ∗
       ptsToUninit (sp + 0x6e70#64) 0x320 ∗ ptsTo (sp + 0x7190#64) .full rho ∗
       ptsTo (sp + 0x71b0#64) .full hPk ∗ ptsToUninit (sp + 0x71d0#64) 0x310 ∗
       ptsTo (sp + 0x74e0#64) .full hPk ∗ R)) rfl ?_ ?_
  swap
  · rw [hrho_20d0, hhPk_74e0, ← hrho_7190, ← hhPk_71b0, ← hm_69f0]; sep_frame
  refine step_kp_memset_uninit hpl (dst := sp + 0x69f0#64) (len := 0x300)
    (x19v := sp + 0x4410#64) (x20v := sp + 0x2730#64)
    (x21v := sp + 0x6cf0#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_6fd8 hsp16 (sp_off_len_bound hsp_bnd 0x69f0 0x300)
    (hw := serA_call26_word) (hcont := fun rbM hkM => ?_)
  refine reaches_forget_at (bs := List.replicate 0x300 0#8) List.length_replicate
    (addr := sp + 0x69f0#64) ?_
  rw [← hm_69f0]
  -- Unfold `tHat16` at `sp + 0x4410` (`+0x4410, +0x4610, +0x4810`):
  have htHat_unfold : polyVec3Sep (sp + 0x4410#64) .full tHat16 =
      (ptsTo (sp + 0x4410#64) .full (poly32Bytes (PolyVec128 (tHat16 0))) ∗
       ptsTo (sp + 0x4610#64) .full (poly32Bytes (PolyVec128 (tHat16 1))) ∗
       ptsTo (sp + 0x4810#64) .full (poly32Bytes (PolyVec128 (tHat16 2)))) := by
    unfold polyVec3Sep; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- 2. Preamble 0 + `serA0` (`+0x6fdc .. +0x70f0`):
  rw [htHat_unfold, ptsToUninit_384_eq_slots24 (sp + 0x2730#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_pull_kp_ctx (pl := pl) ?_
  refine reaches_enter_kp_subAtom (start := 0x6fdc) (len := 0x78) serAZero0SubAtom rfl serA_slice_eq fun plZ0 hlinkZ0 => ?_
  rcases hkM with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbM; rename_i simdM; cases simdM
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_sub_steps to 0x78
  simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_exit_kp_subAtom serAZero0SubAtom rfl hlinkZ0 (endOff := 0x7054)
    (P' := ptsTo (sp + 0x4410#64) .full (poly32Bytes (PolyVec128 (tHat16 0))) ∗
      ptsTo (sp + 0x2730#64) .full (List.replicate 384 0#8) ∗
      (ptsTo (sp + 0x4610#64) .full (poly32Bytes (PolyVec128 (tHat16 1))) ∗
       ptsTo (sp + 0x4810#64) .full (poly32Bytes (PolyVec128 (tHat16 2))) ∗
       FromSeedLoadedCtx pl ∗ StackBelow sp cap ∗ ptsToUninit (sp + 0x6870#64) 0x180 ∗
       ptsToUninit (sp + 0x69f0#64) 0x180 ∗ ptsToUninit (sp + 0x6b70#64) 0x180 ∗
       ptsToUninit (sp + 0x6cf0#64) 0x180 ∗ kpHeaderSep sp seedPtr outPtr rho ∗
       (ptsTo (sp + 0x20d0#64) .full rho ∗ polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
        ptsTo (sp + 0x2710#64) .full z ∗ ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
        ptsToUninit (sp + 0x3db0#64) 0x40 ∗ ptsToUninit (sp + 0x3df0#64) 0x620 ∗
        ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗ ptsToUninit (sp + 0x6e70#64) 0x320 ∗
        ptsTo (sp + 0x7190#64) .full rho ∗ ptsTo (sp + 0x71b0#64) .full hPk ∗
        ptsToUninit (sp + 0x71d0#64) 0x310 ∗ ptsTo (sp + 0x74e0#64) .full hPk ∗ R))) rfl ?_ ?_
  swap
  · rw [← slots24_zero_eq_ptsTo_384 (sp + 0x2730#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
  refine reaches_enter_kp_subAtom (start := 0x7054) (len := 0x9c) serA0SubAtom rfl serA_slice_eq fun plL0 hlinkL0 => ?_
  refine with_kp_regs ?_; intro rbCur0
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_serA0_loop (pl' := plL0) (sp := sp) (x19v := sp + 0x4410#64) (x21v := sp + 0x6cf0#64) (x22v := sp + 0x0ed0#64) (rb0 := rbCur0)
      (src := sp + 0x4410#64) (dst := sp + 0x2730#64)
      (htHat 0).1 (by decide) (htHat 0).2 (hcanon 0)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by dsimp only [rbCur0]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) rfl rfl
      fun rbL0 hkL0 => ?_)
  refine reaches_exit_kp_subAtom serA0SubAtom rfl hlinkL0 (endOff := 0x70f0)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp cap ∗
      ptsTo (sp + 0x4410#64) .full (poly32Bytes (PolyVec128 (tHat16 0))) ∗
      ptsTo (sp + 0x4610#64) .full (poly32Bytes (PolyVec128 (tHat16 1))) ∗
      ptsTo (sp + 0x4810#64) .full (poly32Bytes (PolyVec128 (tHat16 2))) ∗
      ptsTo (sp + 0x2730#64) .full (byteEncode 12 (tHat.getD 0 zeroPoly)) ∗
      ptsToUninit (sp + 0x6870#64) 0x180 ∗ ptsToUninit (sp + 0x69f0#64) 0x180 ∗
      ptsToUninit (sp + 0x6b70#64) 0x180 ∗ ptsToUninit (sp + 0x6cf0#64) 0x180 ∗
      kpHeaderSep sp seedPtr outPtr rho ∗
      (ptsTo (sp + 0x20d0#64) .full rho ∗ polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
       ptsTo (sp + 0x2710#64) .full z ∗ ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
       ptsToUninit (sp + 0x3db0#64) 0x40 ∗ ptsToUninit (sp + 0x3df0#64) 0x620 ∗
       ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗ ptsToUninit (sp + 0x6e70#64) 0x320 ∗
       ptsTo (sp + 0x7190#64) .full rho ∗ ptsTo (sp + 0x71b0#64) .full hPk ∗
       ptsToUninit (sp + 0x71d0#64) 0x310 ∗ ptsTo (sp + 0x74e0#64) .full hPk ∗ R)) rfl ?_ (by sep_frame)
  -- Copies 0 (`+0x70f0 .. +0x7128`):
  rcases hkL0 with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbL0; rename_i simdL0; cases simdL0
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_steps 7
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (tHat.getD 0 zeroPoly))
    (dst := sp + 0x6cf0#64) (src := sp + 0x2730#64) (len := 384)
    (x19v := sp + 0x2730#64) (x20v := sp + 0x2730#64)
    (x21v := sp + 0x6cf0#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_710c hsp16 (byteEncode_length 12 _)
    (sp_off_len_bound hsp_bnd 0x6cf0 384) (sp_off_len_bound hsp_bnd 0x2730 384)
    (hw := serA_call26_word) (hcont := fun rbA0a hkA0a => ?_)
  rcases hkA0a with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbA0a; rename_i simdA0a; cases simdA0a
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_steps 5
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (tHat.getD 0 zeroPoly))
    (dst := sp + 0x6870#64) (src := sp + 0x6cf0#64) (len := 384)
    (x19v := sp + 0x2730#64) (x20v := sp + 0x2730#64)
    (x21v := sp + 0x6cf0#64) (x22v := sp + 0x0ed0#64)
    hpl.ven_7124 hsp16 (byteEncode_length 12 _)
    (sp_off_len_bound hsp_bnd 0x6870 384) (sp_off_len_bound hsp_bnd 0x6cf0 384)
    (hw := serA_call26_word) (hcont := fun rbA0b hkA0b => ?_)
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x2730#64) ?_
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x6cf0#64) ?_
  -- 3. Preamble 1 (`+0x7128 .. +0x71a8`, loads `x21 = outPtr` at `+0x7130`) + `serA12` #1:
  unfold kpHeaderSep
  rw [ptsToUninit_384_eq_slots24 (sp + 0x2730#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_pull_kp_ctx (pl := pl) ?_
  refine reaches_enter_kp_subAtom (start := 0x7128) (len := 0x80) serAZero1SubAtom rfl serA_slice_eq fun plZ1 hlinkZ1 => ?_
  rcases hkA0b with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbA0b; rename_i simdA0b; cases simdA0b
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; subst hfp h19 h20 h21 h22
  kp_sub_steps to 0x80
  simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_exit_kp_subAtom serAZero1SubAtom rfl hlinkZ1 (endOff := 0x71a8)
    (P' := ptsTo (sp + 0x4610#64) .full (poly32Bytes (PolyVec128 (tHat16 1))) ∗
      ptsTo (sp + 0x2730#64) .full (List.replicate 384 0#8) ∗
      (FromSeedLoadedCtx pl ∗ StackBelow sp cap ∗ kpHeaderSep sp seedPtr outPtr rho ∗
       ptsTo (sp + 0x4410#64) .full (poly32Bytes (PolyVec128 (tHat16 0))) ∗
       ptsTo (sp + 0x4810#64) .full (poly32Bytes (PolyVec128 (tHat16 2))) ∗
       ptsTo (sp + 0x6870#64) .full (byteEncode 12 (tHat.getD 0 zeroPoly)) ∗
       ptsToUninit (sp + 0x69f0#64) 0x180 ∗ ptsToUninit (sp + 0x6b70#64) 0x180 ∗
       ptsToUninit (sp + 0x6cf0#64) 0x180 ∗
       (ptsTo (sp + 0x20d0#64) .full rho ∗ polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
        ptsTo (sp + 0x2710#64) .full z ∗ ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
        ptsToUninit (sp + 0x3db0#64) 0x40 ∗ ptsToUninit (sp + 0x3df0#64) 0x620 ∗
        ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗ ptsToUninit (sp + 0x6e70#64) 0x320 ∗
        ptsTo (sp + 0x7190#64) .full rho ∗ ptsTo (sp + 0x71b0#64) .full hPk ∗
        ptsToUninit (sp + 0x71d0#64) 0x310 ∗ ptsTo (sp + 0x74e0#64) .full hPk ∗ R))) rfl ?_ ?_
  swap
  · unfold kpHeaderSep; rw [← slots24_zero_eq_ptsTo_384 (sp + 0x2730#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
  refine reaches_enter_kp_subAtom (start := 0x71a8) (len := 0x98) serA12SubAtom rfl serA_slice_eq fun plL1 hlinkL1 => ?_
  refine with_kp_regs ?_; intro rbCur1
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_serA12_loop (pl' := plL1) (sp := sp) (x20v := sp + 0x2730#64) (x21v := outPtr) (x22v := sp + 0x0ed0#64) (rb0 := rbCur1)
      (src := sp + 0x4610#64) (dst := sp + 0x2730#64)
      (htHat 1).1 (by decide) (htHat 1).2 (hcanon 1)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by dsimp only [rbCur1]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) rfl rfl
      fun rbL1 hkL1 => ?_)
  refine reaches_exit_kp_subAtom serA12SubAtom rfl hlinkL1 (endOff := 0x7240)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp cap ∗ kpHeaderSep sp seedPtr outPtr rho ∗
      ptsTo (sp + 0x4410#64) .full (poly32Bytes (PolyVec128 (tHat16 0))) ∗
      ptsTo (sp + 0x4610#64) .full (poly32Bytes (PolyVec128 (tHat16 1))) ∗
      ptsTo (sp + 0x4810#64) .full (poly32Bytes (PolyVec128 (tHat16 2))) ∗
      ptsTo (sp + 0x2730#64) .full (byteEncode 12 (tHat.getD 1 zeroPoly)) ∗
      ptsTo (sp + 0x6870#64) .full (byteEncode 12 (tHat.getD 0 zeroPoly)) ∗
      ptsToUninit (sp + 0x69f0#64) 0x180 ∗ ptsToUninit (sp + 0x6b70#64) 0x180 ∗
      ptsToUninit (sp + 0x6cf0#64) 0x180 ∗
      (ptsTo (sp + 0x20d0#64) .full rho ∗ polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
       ptsTo (sp + 0x2710#64) .full z ∗ ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
       ptsToUninit (sp + 0x3db0#64) 0x40 ∗ ptsToUninit (sp + 0x3df0#64) 0x620 ∗
       ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗ ptsToUninit (sp + 0x6e70#64) 0x320 ∗
       ptsTo (sp + 0x7190#64) .full rho ∗ ptsTo (sp + 0x71b0#64) .full hPk ∗
       ptsToUninit (sp + 0x71d0#64) 0x310 ∗ ptsTo (sp + 0x74e0#64) .full hPk ∗ R)) rfl ?_ (by sep_frame)
  -- Copies 1 (`+0x7240 .. +0x727c`):
  rcases hkL1 with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbL1; rename_i simdL1; cases simdL1
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_steps 7
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (tHat.getD 1 zeroPoly))
    (dst := sp + 0x6cf0#64) (src := sp + 0x2730#64) (len := 384)
    (x19v := sp + 0x2730#64) (x20v := sp + 0x2730#64)
    (x21v := outPtr) (x22v := sp + 0x0ed0#64)
    hpl.ven_725c hsp16 (byteEncode_length 12 _)
    (sp_off_len_bound hsp_bnd 0x6cf0 384) (sp_off_len_bound hsp_bnd 0x2730 384)
    (hw := serA_call26_word) (hcont := fun rbA1a hkA1a => ?_)
  rcases hkA1a with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbA1a; rename_i simdA1a; cases simdA1a
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_steps 6
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (tHat.getD 1 zeroPoly))
    (dst := sp + 0x69f0#64) (src := sp + 0x6cf0#64) (len := 384)
    (x19v := sp + 0x2730#64) (x20v := sp + 0x2730#64)
    (x21v := outPtr) (x22v := sp + 0x0ed0#64)
    hpl.ven_7278 hsp16 (byteEncode_length 12 _)
    (sp_off_len_bound hsp_bnd 0x69f0 384) (sp_off_len_bound hsp_bnd 0x6cf0 384)
    (hw := serA_call26_word) (hcont := fun rbA1b hkA1b => ?_)
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x2730#64) ?_
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x6cf0#64) ?_
  -- 4. Preamble 2 (`+0x727c .. +0x72f8`) + `serA12` #2 (`+0x72f8 .. +0x7390`):
  rw [ptsToUninit_384_eq_slots24 (sp + 0x2730#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_pull_kp_ctx (pl := pl) ?_
  refine reaches_enter_kp_subAtom (start := 0x727c) (len := 0x7c) serAZero2SubAtom rfl serA_slice_eq fun plZ2 hlinkZ2 => ?_
  rcases hkA1b with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbA1b; rename_i simdA1b; cases simdA1b
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_sub_steps to 0x7c
  simp only [bv64_add_eq, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_exit_kp_subAtom serAZero2SubAtom rfl hlinkZ2 (endOff := 0x72f8)
    (P' := ptsTo (sp + 0x4810#64) .full (poly32Bytes (PolyVec128 (tHat16 2))) ∗
      ptsTo (sp + 0x2730#64) .full (List.replicate 384 0#8) ∗
      (FromSeedLoadedCtx pl ∗ StackBelow sp cap ∗ kpHeaderSep sp seedPtr outPtr rho ∗
       ptsTo (sp + 0x4410#64) .full (poly32Bytes (PolyVec128 (tHat16 0))) ∗
       ptsTo (sp + 0x4610#64) .full (poly32Bytes (PolyVec128 (tHat16 1))) ∗
       ptsTo (sp + 0x6870#64) .full (byteEncode 12 (tHat.getD 0 zeroPoly)) ∗
       ptsTo (sp + 0x69f0#64) .full (byteEncode 12 (tHat.getD 1 zeroPoly)) ∗
       ptsToUninit (sp + 0x6b70#64) 0x180 ∗ ptsToUninit (sp + 0x6cf0#64) 0x180 ∗
       (ptsTo (sp + 0x20d0#64) .full rho ∗ polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗
        ptsTo (sp + 0x2710#64) .full z ∗ ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
        ptsToUninit (sp + 0x3db0#64) 0x40 ∗ ptsToUninit (sp + 0x3df0#64) 0x620 ∗
        ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗ ptsToUninit (sp + 0x6e70#64) 0x320 ∗
        ptsTo (sp + 0x7190#64) .full rho ∗ ptsTo (sp + 0x71b0#64) .full hPk ∗
        ptsToUninit (sp + 0x71d0#64) 0x310 ∗ ptsTo (sp + 0x74e0#64) .full hPk ∗ R))) rfl ?_ ?_
  swap
  · rw [← slots24_zero_eq_ptsTo_384 (sp + 0x2730#64)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_frame
  refine reaches_enter_kp_subAtom serA12SubAtom rfl
    (start := 0x72f8) (len := 0x98) serA_slice_eq fun plL2 hlinkL2 => ?_
  refine with_kp_regs ?_; intro rbCur2
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_serA12_loop (pl' := plL2) (sp := sp) (x20v := sp + 0x2730#64) (x21v := outPtr) (x22v := sp + 0x0ed0#64) (rb0 := rbCur2)
      (src := sp + 0x4810#64) (dst := sp + 0x2730#64)
      (htHat 2).1 (by decide) (htHat 2).2 (hcanon 2)
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by dsimp only [rbCur2]; simp only [BitVec.add_assoc, BitVec.reduceAdd]) rfl rfl
      fun rbL2 hkL2 => ?_)
  refine reaches_exit_kp_subAtom serA12SubAtom rfl hlinkL2 (endOff := 0x7390)
    (P' := FromSeedLoadedCtx pl ∗ StackBelow sp cap ∗ kpHeaderSep sp seedPtr outPtr rho ∗
      polyVec3Sep (sp + 0x4410#64) .full tHat16 ∗
      ptsTo (sp + 0x2730#64) .full (byteEncode 12 (tHat.getD 2 zeroPoly)) ∗
      ptsTo (sp + 0x6870#64) .full (byteEncode 12 (tHat.getD 0 zeroPoly)) ∗
      ptsTo (sp + 0x69f0#64) .full (byteEncode 12 (tHat.getD 1 zeroPoly)) ∗
      ptsToUninit (sp + 0x6b70#64) 0x180 ∗ ptsToUninit (sp + 0x6cf0#64) 0x180 ∗
      polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗ ptsTo (sp + 0x2710#64) .full z ∗
      ptsToUninit (sp + 0x3df0#64) 0x620 ∗
      (ptsTo (sp + 0x20d0#64) .full rho ∗ ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
       ptsToUninit (sp + 0x3db0#64) 0x40 ∗ ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗
       ptsToUninit (sp + 0x6e70#64) 0x320 ∗ ptsTo (sp + 0x7190#64) .full rho ∗
       ptsTo (sp + 0x71b0#64) .full hPk ∗ ptsToUninit (sp + 0x71d0#64) 0x310 ∗
       ptsTo (sp + 0x74e0#64) .full hPk ∗ R)) rfl ?_ (by rw [htHat_unfold]; sep_frame)
  -- Copies 2 (`+0x7390 .. +0x73cc`) + `memcpy(sp + 0x3df0, sp + 0x2110, 0x620)` (`+0x73e4`):
  rcases hkL2 with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbL2; rename_i simdL2; cases simdL2
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_steps 7
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (tHat.getD 2 zeroPoly))
    (dst := sp + 0x6cf0#64) (src := sp + 0x2730#64) (len := 384)
    (x19v := sp + 0x2730#64) (x20v := sp + 0x2730#64)
    (x21v := outPtr) (x22v := sp + 0x0ed0#64)
    hpl.ven_73ac hsp16 (byteEncode_length 12 _)
    (sp_off_len_bound hsp_bnd 0x6cf0 384) (sp_off_len_bound hsp_bnd 0x2730 384)
    (hw := serA_call26_word) (hcont := fun rbA2a hkA2a => ?_)
  rcases hkA2a with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbA2a; rename_i simdA2a; cases simdA2a
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_steps 6
  refine step_kp_memcpy_uninit hpl .full (byteEncode 12 (tHat.getD 2 zeroPoly))
    (dst := sp + 0x6b70#64) (src := sp + 0x6cf0#64) (len := 384)
    (x19v := sp + 0x2730#64) (x20v := sp + 0x2730#64)
    (x21v := outPtr) (x22v := sp + 0x0ed0#64)
    hpl.ven_73c8 hsp16 (byteEncode_length 12 _)
    (sp_off_len_bound hsp_bnd 0x6b70 384) (sp_off_len_bound hsp_bnd 0x6cf0 384)
    (hw := serA_call26_word) (hcont := fun rbA2b hkA2b => ?_)
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x2730#64) ?_
  refine reaches_forget_at (byteEncode_length 12 _) (addr := sp + 0x6cf0#64) ?_
  let sHatBs := poly32Bytes (PolyVec128 (sHat16 0)) ++
    (poly32Bytes (PolyVec128 (sHat16 1)) ++ poly32Bytes (PolyVec128 (sHat16 2)))
  have hsHatBs_len : sHatBs.length = 0x600 := by simp [sHatBs, poly32Bytes_length]
  have hm_sz : ∀ base : BitVec 64,
      (polyVec3Sep base .full sHat16 ∗ ptsTo (base + 0x600#64) .full z) =
      ptsTo base .full (sHatBs ++ z) := by
    intro base
    rw [polyVec3Sep_eq_ptsTo base]
    change (ptsTo base .full sHatBs ∗ ptsTo (base + 0x600#64) .full z) = ptsTo base .full (sHatBs ++ z)
    generalize hsB : sHatBs = sB at hsHatBs_len ⊢
    rw [ptsTo_append (by rw [hsHatBs_len, hz_len]; decide), hsHatBs_len]
  have hm_2110 :
      (polyVec3Sep (sp + 0x2110#64) .full sHat16 ∗ ptsTo (sp + 0x2710#64) .full z) =
      ptsTo (sp + 0x2110#64) .full (sHatBs ++ z) := by
    have h := hm_sz (sp + 0x2110#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
    exact h
  have hm_3df0 :
      (polyVec3Sep (sp + 0x3df0#64) .full sHat16 ∗ ptsTo (sp + 0x43f0#64) .full z) =
      ptsTo (sp + 0x3df0#64) .full (sHatBs ++ z) := by
    have h := hm_sz (sp + 0x3df0#64)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h
    exact h
  let pk2 := ((List.range 3).map fun i => byteEncode 12 (tHat.getD i zeroPoly)).flatten
  have hm_pk2 :
      (ptsTo (sp + 0x6870#64) .full (byteEncode 12 (tHat.getD 0 zeroPoly)) ∗
       ptsTo (sp + 0x69f0#64) .full (byteEncode 12 (tHat.getD 1 zeroPoly)) ∗
       ptsTo (sp + 0x6b70#64) .full (byteEncode 12 (tHat.getD 2 zeroPoly))) =
      ptsTo (sp + 0x6870#64) .full pk2 := by
    have hpk2_eq : pk2 =
        byteEncode 12 (tHat.getD 0 zeroPoly) ++
        (byteEncode 12 (tHat.getD 1 zeroPoly) ++ byteEncode 12 (tHat.getD 2 zeroPoly)) :=
      range3_map_flatten (fun i => byteEncode 12 (tHat.getD i zeroPoly))
    have hbe (i : Nat) : (byteEncode 12 (tHat.getD i zeroPoly)).length = 384 := byteEncode_length 12 _
    rw [hpk2_eq,
        ptsTo_append (by simp),
        ptsTo_append (by simp),
        hbe 0, hbe 1]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn rbA2b ∗ FromSeedLoadedCtx pl ∗
      StackBelow sp cap ∗ ptsToUninit (sp + 0x3df0#64) 0x620 ∗
      ptsTo (sp + 0x2110#64) .full (sHatBs ++ z) ∗
      (kpHeaderSep sp seedPtr outPtr rho ∗ ptsTo (sp + 0x20d0#64) .full rho ∗
       ptsToUninit (sp + 0x2730#64) 0x180 ∗ ptsToUninit (sp + 0x28b0#64) 0x1500 ∗
       ptsToUninit (sp + 0x3db0#64) 0x40 ∗ polyVec3Sep (sp + 0x4410#64) .full tHat16 ∗
       ptsToUninit (sp + 0x4a10#64) 0x1e60 ∗ ptsTo (sp + 0x6870#64) .full pk2 ∗
       ptsToUninit (sp + 0x6cf0#64) 0x180 ∗ ptsToUninit (sp + 0x6e70#64) 0x320 ∗
       ptsTo (sp + 0x7190#64) .full rho ∗ ptsTo (sp + 0x71b0#64) .full hPk ∗
       ptsToUninit (sp + 0x71d0#64) 0x310 ∗ ptsTo (sp + 0x74e0#64) .full hPk ∗ R))
    (by rw [← hm_2110, ← hm_pk2]; sep_frame) ?_
  rcases hkA2b with ⟨hsp, hfp, h19, h20, h21, h22⟩
  cases rbA2b; rename_i simdA2b; cases simdA2b
  dsimp only at hsp hfp h19 h20 h21 h22 ⊢; cases hsp.symm; cases h21.symm; subst hfp h19 h20 h22
  kp_steps 6
  refine step_kp_memcpy_uninit hpl .full (sHatBs ++ z)
    (dst := sp + 0x3df0#64) (src := sp + 0x2110#64) (len := 0x620)
    (x19v := sp + 0x2730#64) (x20v := sp + 0x2730#64)
    (x21v := outPtr) (x22v := sp + 0x0ed0#64)
    hpl.ven_73e4 hsp16 (by simp [hsHatBs_len, hz_len])
    (sp_off_len_bound hsp_bnd 0x3df0 0x620) (sp_off_len_bound hsp_bnd 0x2110 0x620)
    (hw := serA_call26_word) (hcont := fun rbEnd hkEnd => ?_)
  refine Reaches.mono_pre ?_ (hcont rbEnd hkEnd)
  rw [← hm_3df0, ← hm_2110]; sep_frame

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSerA
