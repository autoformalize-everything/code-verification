/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV1a
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base

/-!
# 4-Row `compress_11 + serialize_11` (`c1`) & `rHat` Copy (`+0x82f4 .. +0x8690`) (`KyberEncapsUV1`)

Verifies `kyberEncapsNeonAtom` `+0x82f4 .. +0x8690`:
1. `step_enc_ser11_init` (`+0x82f4 .. +0x839c`, from `KyberEncapsUV1a`).
2. `step_enc_ser11_row` (`+0x839c .. +0x8670` / `+0x839c`): per-row `memcpy` staging +
   `Ntt1024Ser11.enc_ser11_loop_8460` + `memcpy` to `spF + 0x5a70 + 352 * row`, unrolled 4x
   into `c1 = compressAndEncode 11 u0 ++ ... ++ compressAndEncode 11 u3` (`1408` B).
3. `+0x8670 .. +0x8690`: `memcpy` (`2048` B) copying `rHat` from `spF + 0x60c0` to `spF + 0x3250`
   and setting `x20 = spF + 0x3250#64` for the `v` inner-product stage
   (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV1

open Arm64 (leBytes64 leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepProp StackBelow
  pers_dup ptsTo ptsTo_append ptsTo_nil ptsToUninit regsOwn sepConj_emp subPState
)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement relocSiteAt step_atom_pure_noReloc)
open CryptoGames.MLKEM (Poly Poly16 bytesToPoly16 compressAndEncode)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (compressAndEncode_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len dup4x32
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  poly16Bytes poly16Bytes_length bytesToPoly16_poly16Bytes
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11 (ser11Clobbered enc_ser11_loop_8460)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (sp_uninit_split forget_ptsTo_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1 (
  ctx_encNeon spF_off_bnd bind_regs_at merge_uninit_sp enter_enc_subAtom exit_enc_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV1a (
  EncSer11RowRegs ser11ConstSpills ptsTo_quad512_eq step_memcpy_simd_call step_enc_ser11_init
)

/-! ## 1. Reusable Zero-Slot Folding & Stack Offset Helpers -/

/-- `n` contiguous 16-byte `leBytes128 0#128` stores starting at `spF + off`. -/
@[expose] def zeroSlots16 (spF : BitVec 64) (off : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 =>
    ptsTo (spF + BitVec.ofNat 64 off) .full (leBytes128 0#128) ∗ zeroSlots16 spF (off + 16) n

private theorem leBytes128_zero_eq : leBytes128 0#128 = List.replicate 16 0#8 := by decide

private theorem replicate_append_eq (m n : Nat) (x : BitVec 8) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih => rw [Nat.succ_add]; dsimp only [List.replicate]; rw [ih, List.cons_append]

/-- Collapses `zeroSlots16 spF off n` into `ptsTo (spF + off) .full (List.replicate (16 * n) 0#8)`. -/
theorem zeroSlots16_eq_ptsTo_replicate (spF : BitVec 64) (off n : Nat)
    (hbnd : 16 * n ≤ 4096 := by decide) :
    zeroSlots16 spF off n =
      ptsTo (spF + BitVec.ofNat 64 off) .full (List.replicate (16 * n) 0#8) := by
  induction n generalizing off with
  | zero => dsimp only [zeroSlots16, Nat.mul_zero, List.replicate]; rw [ptsTo_nil]
  | succ k ih =>
    dsimp only [zeroSlots16]
    rw [leBytes128_zero_eq, ih (off + 16) (by omega),
        show 16 * (k + 1) = 16 + 16 * k by omega, replicate_append_eq 16 (16 * k) 0#8,
        ptsTo_append (by simp; omega), List.length_replicate, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem sp_off_add (spF : BitVec 64) (a b c : Nat) (h : a + b = c := by rfl) :
    (spF + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = spF + BitVec.ofNat 64 c := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## 2. Sub-Slices & Leaf Steppers for One `ser11` Row (`+0x839c .. +0x8670`) -/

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

private def encUV1Win : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  0x839c 0x2f4

private theorem encUV1Win_eq :
    encUV1Win = (kyberEncapsNeonAtom.bytes.drop 0x839c).take 0x2f4 :=
  fast_slice_eq rfl rfl

private theorem encUV1Win_len : encUV1Win.length = 0x2f4 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem encUV1_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0x839c ≤ start := by decide)
    (hbnd : start - 0x839c + len ≤ 0x2f4 := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0x839c) encUV1Win)).isSome = true := by rfl) :
    sub = (kyberEncapsNeonAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := encUV1Win) (start := start - 0x839c) (len := len) hlen hm
  rw [encUV1Win_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0x839c + (start - 0x839c) = start by omega] at hsub
  exact hsub

private theorem encUV1_word_eq_head {off : Nat}
    (hge : 0x839c ≤ off := by decide)
    (hbnd : off - 0x839c + 4 ≤ 0x2f4 := by decide) :
    word32OfBytesLE kyberEncapsNeonAtom.bytes off =
      AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off - 0x839c) encUV1Win) := by
  have htake := encUV1_slice_eq (sub := (encUV1Win.drop (off - 0x839c)).take 4) (start := off) (len := 4)
    hge hbnd
    (by rw [AtomSep.Process.fastLenBytes_eq_length, List.length_take, List.length_drop, encUV1Win_len]; omega)
    (by
      rw [AtomSep.Process.fastDropBytes_eq_drop]
      have hpre := AtomSep.Process.fastMatchBytes_of_prefix
        ((encUV1Win.drop (off - 0x839c)).take 4) ((encUV1Win.drop (off - 0x839c)).drop 4)
      rw [List.take_append_drop] at hpre
      rw [hpre]; rfl)
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      word32OfBytesLE xs k = word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw kyberEncapsNeonAtom.bytes off, ← htake, ← hw encUV1Win (off - 0x839c),
      ← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]

private theorem encUV1_word_eq {off : Nat} {w : BitVec 32}
    (hge : 0x839c ≤ off := by decide)
    (hbnd : off - 0x839c + 4 ≤ 0x2f4 := by decide)
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off - 0x839c) encUV1Win) = w := by rfl) :
    word32OfBytesLE kyberEncapsNeonAtom.bytes off = w :=
  (encUV1_word_eq_head hge hbnd).trans h

private theorem encUV1_call26_word {off : Nat}
    (hge : 0x839c ≤ off := by decide)
    (hbnd : off - 0x839c + 4 ≤ 0x2f4 := by decide)
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off - 0x839c) encUV1Win) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    word32OfBytesLE kyberEncapsNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [encUV1_word_eq_head hge hbnd]; exact h

private def encSer11Pre0Bytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  0x839c 0x14

private theorem encSer11Pre0Bytes_eq :
    encSer11Pre0Bytes = (kyberEncapsNeonAtom.bytes.drop 0x839c).take 0x14 :=
  encUV1_slice_eq

private def encSer11Pre1Bytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  0x83b4 0x14

private theorem encSer11Pre1Bytes_eq :
    encSer11Pre1Bytes = (kyberEncapsNeonAtom.bytes.drop 0x83b4).take 0x14 :=
  encUV1_slice_eq

private def encSer11Pre2Bytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  0x83cc 0x10

private theorem encSer11Pre2Bytes_eq :
    encSer11Pre2Bytes = (kyberEncapsNeonAtom.bytes.drop 0x83cc).take 0x10 :=
  encUV1_slice_eq

private def encSer11MulCmpBytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  0x83e0 0x08

private theorem encSer11MulCmpBytes_eq :
    encSer11MulCmpBytes = (kyberEncapsNeonAtom.bytes.drop 0x83e0).take 0x08 :=
  encUV1_slice_eq

private def encSer11LoopPrepBytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  0x83ec 0x74

private theorem encSer11LoopPrepBytes_eq :
    encSer11LoopPrepBytes = (kyberEncapsNeonAtom.bytes.drop 0x83ec).take 0x74 :=
  encUV1_slice_eq

private def encSer11Post0Bytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  0x863c 0x14

private theorem encSer11Post0Bytes_eq :
    encSer11Post0Bytes = (kyberEncapsNeonAtom.bytes.drop 0x863c).take 0x14 :=
  encUV1_slice_eq

private def encSer11Post1Bytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  0x8654 0x10

private theorem encSer11Post1Bytes_eq :
    encSer11Post1Bytes = (kyberEncapsNeonAtom.bytes.drop 0x8654).take 0x10 :=
  encUV1_slice_eq

private def encSer11CmpBytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  0x8668 0x04

private theorem encSer11CmpBytes_eq :
    encSer11CmpBytes = (kyberEncapsNeonAtom.bytes.drop 0x8668).take 0x04 :=
  encUV1_slice_eq

private def encRCopyPrepBytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  0x8670 0x1c

private theorem encRCopyPrepBytes_eq :
    encRCopyPrepBytes = (kyberEncapsNeonAtom.bytes.drop 0x8670).take 0x1c :=
  encUV1_slice_eq

private theorem enc_w83e8 : word32OfBytesLE kyberEncapsNeonAtom.bytes 0x83e8 = 0x54014a00#32 :=
  encUV1_word_eq

private theorem enc_rel83e8 : relocSiteAt kyberEncapsNeonAtom.relocs 0x83e8 = none := by
  decide +kernel

private theorem enc_w866c : word32OfBytesLE kyberEncapsNeonAtom.bytes 0x866c = 0x54ffe981#32 :=
  encUV1_word_eq

private theorem enc_rel866c : relocSiteAt kyberEncapsNeonAtom.relocs 0x866c = none := by
  decide +kernel

private theorem enc_align : kyberEncapsNeonAtom.align.max 4 % 4 = 0 := rfl

section LeafSteps
attribute [local irreducible]
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  Kyber1024LoadedCtx

private theorem step_ser11_pre0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (row : Nat) (hrow : row < 4) {spF : BitVec 64} (rb : MachineRegs)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hx20 : rb.x20 = spF + 0x3260#64) (hx22 : rb.x22 = spF + 0x70e0#64)
    (hx23 : rb.x23 = BitVec.ofNat 64 row)
    (hcont : Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x83b0#64)
      (Kyber1024LoadedCtx pl ∗
       regsOwn { rb with
         x0 := spF + 0x70e8#64, x1 := spF + BitVec.ofNat 64 (0x3260 + 0x200 * row),
         x2 := 0x200#64, x23 := BitVec.ofNat 64 (row + 1), x28 := BitVec.ofNat 64 row } ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x839c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, x20, _, x22, x23, _, _, _, _, _, _, _, _, _, _, simd⟩
  cases simd; dsimp only at hx20 hx22 hx23 ⊢; subst x20 x22 x23
  rcases (show row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 by omega) with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hcont ⊢
    refine enter_enc_subAtom 5311 0x839c 0x14 encSer11Pre0Bytes (hbs := encSer11Pre0Bytes_eq) ?_
    ntt768_chunk_steps to 0x14
    refine exit_enc_subAtom 5311 0x839c 0x14 0x83b0 encSer11Pre0Bytes rfl ?_
    simp only [hadd_norm, BitVec.add_assoc]
    exact Reaches.mono_pre (by sep_perm) hcont

private theorem step_ser11_pre1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hrsp : rb.sp = spF)
    (hcont : Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x83c8#64)
      (Kyber1024LoadedCtx pl ∗
       regsOwn { rb with x0 := spF + 0x7ae0#64, x1 := spF + 0x70e0#64, x2 := 520#64 } ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x83b4#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsp, _, _, simd⟩
  cases simd; dsimp only at hrsp ⊢; subst rsp
  refine enter_enc_subAtom 5312 0x83b4 0x14 encSer11Pre1Bytes (hbs := encSer11Pre1Bytes_eq) ?_
  ntt768_chunk_steps to 0x14
  refine exit_enc_subAtom 5312 0x83b4 0x14 0x83c8 encSer11Pre1Bytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc]
  exact Reaches.mono_pre (by sep_perm) hcont

private theorem step_ser11_pre2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hrsp : rb.sp = spF) (hx24 : rb.x24 = spF + 0x7ae0#64)
    (hcont : Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x83dc#64)
      (Kyber1024LoadedCtx pl ∗
       regsOwn { rb with x0 := spF + 0x70e0#64, x1 := spF + 0x7ae8#64, x2 := 0x200#64 } ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x83cc#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, x24, _, _, _, _, _, _, rsp, _, _, simd⟩
  cases simd; dsimp only at hrsp hx24 ⊢; subst rsp x24
  refine enter_enc_subAtom 5313 0x83cc 0x10 encSer11Pre2Bytes (hbs := encSer11Pre2Bytes_eq) ?_
  ntt768_chunk_steps to 0x10
  refine exit_enc_subAtom 5313 0x83cc 0x10 0x83dc encSer11Pre2Bytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc]
  exact Reaches.mono_pre (by sep_perm) hcont

private theorem step_ser11_mul_beq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (row : Nat) (hrow : row < 4) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hx25 : rb.x25 = 0x160#64) (hx28 : rb.x28 = BitVec.ofNat 64 row)
    (hcont : Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x83ec#64)
      (Kyber1024LoadedCtx pl ∗
       regsOwn
         { rb with x21 := BitVec.ofNat 64 (352 * row), pstate := subPState (BitVec.ofNat 64 row) 4#64 } ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x83e0#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  cases rb; rename_i simd; cases simd; dsimp only at hx25 hx28 ⊢; cases hx25; cases hx28
  rcases (show row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 by omega) with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hcont ⊢
    refine enter_enc_subAtom 5314 0x83e0 0x08 encSer11MulCmpBytes (hbs := encSer11MulCmpBytes_eq) ?_; ntt768_chunk_steps to 0x08
    refine exit_enc_subAtom 5314 0x83e0 0x08 0x83e8 encSer11MulCmpBytes rfl ?_
    refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗ R) (by sep_cancel) ?_
    refine step_atom_pure_noReloc (atom := kyberEncapsNeonAtom) (off := 0x83e8)
      (inst := .bCond .EQ 0x2940#64) (ctx_encNeon pl) (by decide)
      (kyberEncapsNeonAtom_bytes_len ▸ by decide) enc_rel83e8 enc_align (by rw [enc_w83e8]; rfl) rfl ?_
    change Reaches onExit ((pl.atomAddr kyberEncapsNeonAtom.id + 0x83e8#64) + 4#64) _ _
    rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x83e8#64) + 4#64 =
        pl.atomAddr kyberEncapsNeonAtom.id + 0x83ec#64 by rw [BitVec.add_assoc]; rfl]
    exact hcont

private theorem step_ser11_loop_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb.sp = spF) (hx22 : rb.x22 = spF + 0x70e0#64)
    (hcont : ∀ rbOut : MachineRegs,
      rbOut = { rb with
        x8 := 0#64, x9 := (spF + 0x70e0#64) + 16#64,
        simd := { rb.simd with
          v0 := 0#128, v20 := dup8x16 3329#16, v21 := dup4x32 0x07fff800#32,
          v22 := dup4x32 1664#32, v23 := dup4x32 10321340#32 } } →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8460#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ ser11ConstSpills spF ∗
          ptsToUninit (spF + 0x7e50#64) 352 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x83ec#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ ser11ConstSpills spF ∗
        ptsToUninit (spF + 0x7e50#64) 352 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  rw [ptsToUninit_eq_uninitSlots spF 0x7e50 16 22 (by decide)]
  dsimp only [ser11ConstSpills, uninitSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  cases rb; rename_i simd; cases simd; dsimp only at hrsp hx22 ⊢; cases hrsp; cases hx22
  refine enter_enc_subAtom 5315 0x83ec 0x74 encSer11LoopPrepBytes (hbs := encSer11LoopPrepBytes_eq) ?_; ntt768_chunk_steps to 0x74
  refine exit_enc_subAtom 5315 0x83ec 0x74 0x8460 encSer11LoopPrepBytes rfl ?_
  simp only [hadd_norm]
  have hz22 := zeroSlots16_eq_ptsTo_replicate spF 0x7e50 22
  dsimp only [zeroSlots16, Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hz22
  simp only [sepConj_emp] at hz22
  refine bind_regs_at fun rbOut hrbOut => ?_
  refine Reaches.mono_pre
    (P' := ptsTo (spF + 0x7e50#64) .full (List.replicate 352 0#8) ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ ser11ConstSpills spF ∗ R))
    (by rw [← hz22]; dsimp only [ser11ConstSpills]; sep_perm) ?_
  refine forget_ptsTo_at (addr := spF + 0x7e50#64) (bs := List.replicate 352 0#8) ?_
  rw [List.length_replicate]
  exact Reaches.mono_pre (by sep_perm) (hcont rbOut (by rw [hrbOut]))

private theorem step_ser11_post0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hrsp : rb.sp = spF)
    (hcont : Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8650#64)
      (Kyber1024LoadedCtx pl ∗
       regsOwn { rb with x0 := spF + 0x7cf0#64, x1 := spF + 0x7e50#64, x2 := 352#64 } ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x863c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  cases rb; rename_i simd; cases simd; dsimp only at hrsp ⊢; cases hrsp
  refine enter_enc_subAtom 5316 0x863c 0x14 encSer11Post0Bytes (hbs := encSer11Post0Bytes_eq) ?_; ntt768_chunk_steps to 0x14
  refine exit_enc_subAtom 5316 0x863c 0x14 0x8650 encSer11Post0Bytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc]; exact Reaches.mono_pre (by sep_perm) hcont

private theorem step_ser11_post1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (row : Nat) (hrow : row < 4) {spF : BitVec 64} (rb : MachineRegs)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hrsp : rb.sp = spF) (hx21 : rb.x21 = BitVec.ofNat 64 (352 * row)) (hx27 : rb.x27 = spF + 0x5a70#64)
    (hcont : Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8664#64)
      (Kyber1024LoadedCtx pl ∗
       regsOwn
         { rb with x0 := spF + BitVec.ofNat 64 (0x5a70 + 352 * row), x1 := spF + 0x7cf0#64, x2 := 352#64 } ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8654#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  cases rb; rename_i simd; cases simd; dsimp only at hrsp hx21 hx27 ⊢; cases hrsp; cases hx21; cases hx27
  rcases (show row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 by omega) with rfl | rfl | rfl | rfl
  all_goals
    dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hcont ⊢
    refine enter_enc_subAtom 5317 0x8654 0x10 encSer11Post1Bytes (hbs := encSer11Post1Bytes_eq) ?_; ntt768_chunk_steps to 0x10
    refine exit_enc_subAtom 5317 0x8654 0x10 0x8664 encSer11Post1Bytes rfl ?_
    simp only [hadd_norm, BitVec.add_assoc]; exact Reaches.mono_pre (by sep_perm) hcont

private theorem step_ser11_cmp_bne {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (row : Nat) (hrow : row < 4) (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hx23 : rb.x23 = BitVec.ofNat 64 (row + 1))
    (hcont : Reaches onExit
      (if row < 3 then pl.atomAddr kyberEncapsNeonAtom.id + 0x839c#64
       else pl.atomAddr kyberEncapsNeonAtom.id + 0x8670#64)
      (Kyber1024LoadedCtx pl ∗
       regsOwn { rb with pstate := subPState (BitVec.ofNat 64 (row + 1)) 4#64 } ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8668#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  cases rb; rename_i simd; cases simd; dsimp only at hx23 ⊢; cases hx23
  refine enter_enc_subAtom 5318 0x8668 0x04 encSer11CmpBytes (hbs := encSer11CmpBytes_eq) ?_; ntt768_chunk_steps to 0x04
  refine exit_enc_subAtom 5318 0x8668 0x04 0x866c encSer11CmpBytes rfl ?_
  simp only [MachineRegs.readReg64, MachineRegs.readGpr, BitVec.toNat_ofNat]
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗ R) (by sep_cancel) ?_
  rcases (show row = 0 ∨ row = 1 ∨ row = 2 ∨ row = 3 by omega) with rfl | rfl | rfl | rfl
  · dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hcont ⊢
    refine step_atom_pure_noReloc (atom := kyberEncapsNeonAtom) (off := 0x866c)
      (inst := .bCond .NE (-0x2d0#64)) (ctx_encNeon pl) (by decide)
      (kyberEncapsNeonAtom_bytes_len ▸ by decide) enc_rel866c enc_align (by rw [enc_w866c]; rfl) rfl ?_
    change Reaches onExit ((pl.atomAddr kyberEncapsNeonAtom.id + 0x866c#64) + (-0x2d0#64)) _ _
    simp only [show (0 : Nat) < 3 by decide, ↓reduceIte] at hcont
    rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x866c#64) + (-0x2d0#64) =
        pl.atomAddr kyberEncapsNeonAtom.id + 0x839c#64 by rw [BitVec.add_assoc]; rfl]; exact hcont
  · dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hcont ⊢
    refine step_atom_pure_noReloc (atom := kyberEncapsNeonAtom) (off := 0x866c)
      (inst := .bCond .NE (-0x2d0#64)) (ctx_encNeon pl) (by decide)
      (kyberEncapsNeonAtom_bytes_len ▸ by decide) enc_rel866c enc_align (by rw [enc_w866c]; rfl) rfl ?_
    change Reaches onExit ((pl.atomAddr kyberEncapsNeonAtom.id + 0x866c#64) + (-0x2d0#64)) _ _
    simp only [show (1 : Nat) < 3 by decide, ↓reduceIte] at hcont
    rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x866c#64) + (-0x2d0#64) =
        pl.atomAddr kyberEncapsNeonAtom.id + 0x839c#64 by rw [BitVec.add_assoc]; rfl]; exact hcont
  · dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hcont ⊢
    refine step_atom_pure_noReloc (atom := kyberEncapsNeonAtom) (off := 0x866c)
      (inst := .bCond .NE (-0x2d0#64)) (ctx_encNeon pl) (by decide)
      (kyberEncapsNeonAtom_bytes_len ▸ by decide) enc_rel866c enc_align (by rw [enc_w866c]; rfl) rfl ?_
    change Reaches onExit ((pl.atomAddr kyberEncapsNeonAtom.id + 0x866c#64) + (-0x2d0#64)) _ _
    simp only [show (2 : Nat) < 3 by decide, ↓reduceIte] at hcont
    rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x866c#64) + (-0x2d0#64) =
        pl.atomAddr kyberEncapsNeonAtom.id + 0x839c#64 by rw [BitVec.add_assoc]; rfl]; exact hcont
  · dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hcont ⊢
    refine step_atom_pure_noReloc (atom := kyberEncapsNeonAtom) (off := 0x866c)
      (inst := .bCond .NE (-0x2d0#64)) (ctx_encNeon pl) (by decide)
      (kyberEncapsNeonAtom_bytes_len ▸ by decide) enc_rel866c enc_align (by rw [enc_w866c]; rfl) rfl ?_
    change Reaches onExit ((pl.atomAddr kyberEncapsNeonAtom.id + 0x866c#64) + 4#64) _ _
    simp only [show ¬(3 < 3) by decide, ↓reduceIte] at hcont
    rw [show (pl.atomAddr kyberEncapsNeonAtom.id + 0x866c#64) + 4#64 =
        pl.atomAddr kyberEncapsNeonAtom.id + 0x8670#64 by rw [BitVec.add_assoc]; rfl]; exact hcont

private theorem step_r_copy_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {spF : BitVec 64} (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hrsp : rb.sp = spF)
    (hcont : Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x868c#64)
      (Kyber1024LoadedCtx pl ∗
       regsOwn
         { rb with x0 := spF + 0x3250#64, x1 := spF + 0x60c0#64, x2 := 0x800#64, x20 := spF + 0x3250#64 } ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8670#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  cases rb; rename_i simd; cases simd; dsimp only at hrsp ⊢; cases hrsp
  refine enter_enc_subAtom 5319 0x8670 0x1c encRCopyPrepBytes (hbs := encRCopyPrepBytes_eq) ?_; ntt768_chunk_steps to 0x1c
  refine exit_enc_subAtom 5319 0x8670 0x1c 0x868c encRCopyPrepBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc]; exact Reaches.mono_pre (by sep_perm) hcont

end LeafSteps

/-! ## 3. Single-Row `ser11` Composition (`+0x839c .. +0x8670`) -/

private theorem ptsTo_hdr8_merge (spF : BitVec 64) (off off8 : Nat)
    {hdr polyBs : List (BitVec 8)}
    (hoff : off + 8 = off8 := by rfl)
    (hhdr : hdr.length = 8) (hpoly : polyBs.length = 512) :
    (ptsTo (spF + BitVec.ofNat 64 off) .full hdr ∗
     ptsTo (spF + BitVec.ofNat 64 off8) .full polyBs) =
      ptsTo (spF + BitVec.ofNat 64 off) .full (hdr ++ polyBs) := by
  subst hoff
  rw [ptsTo_append (by omega), hhdr, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem ptsTo_poly512_split8 (spF : BitVec 64) (off off8 : Nat)
    {polyBs : List (BitVec 8)}
    (hoff : off + 8 = off8 := by rfl) (hpoly : polyBs.length = 512) :
    ptsTo (spF + BitVec.ofNat 64 off) .full polyBs =
      (ptsTo (spF + BitVec.ofNat 64 off) .full (polyBs.take 8) ∗
       ptsTo (spF + BitVec.ofNat 64 off8) .full (polyBs.drop 8)) := by
  subst hoff
  have ht : (polyBs.take 8).length = 8 := by rw [List.length_take, hpoly]; rfl
  conv_lhs => rw [← List.take_append_drop 8 polyBs]
  rw [ptsTo_append (by rw [List.length_take, List.length_drop, hpoly]; decide),
      ht, BitVec.add_assoc, ← BitVec.ofNat_add]

section RowCompose
attribute [local irreducible]
  BitVec.add
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  Kyber1024LoadedCtx ser11ConstSpills poly16Bytes compressAndEncode

private theorem step_enc_ser11_row {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (row : Nat) (hrow : row < 4)
    {spF : BitVec 64} {u : Poly16} {uSpec : Poly} {hdrBs : List (BitVec 8)}
    (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 32992 ≤ 2 ^ 64)
    (hregs : EncSer11RowRegs spF row rb)
    (hhdr : hdrBs.length = 8)
    (hu_sz : uSpec.size = 256)
    (hu_b : PolyBounded16 1664 u)
    (hu_r : PolyRepresents u uSpec)
    (hcont : ∀ (rbOut : MachineRegs) (hdrOut : List (BitVec 8)),
      EncSer11RowRegs spF (row + 1) rbOut →
      hdrOut.length = 8 →
      Reaches onExit
        (if row < 3 then pl.atomAddr kyberEncapsNeonAtom.id + 0x839c#64
         else pl.atomAddr kyberEncapsNeonAtom.id + 0x8670#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ser11ConstSpills spF ∗
          ptsTo (spF + BitVec.ofNat 64 (0x3260 + 0x200 * row)) .full (poly16Bytes u) ∗
          ptsTo (spF + 0x70e0#64) .full hdrOut ∗
          ptsToUninit (spF + 0x70e8#64) 512 ∗
          ptsToUninit (spF + 0x7ae0#64) 520 ∗
          ptsToUninit (spF + 0x7cf0#64) 352 ∗
          ptsToUninit (spF + 0x7e50#64) 352 ∗
          ptsTo (spF + BitVec.ofNat 64 (0x5a70 + 352 * row)) .full (compressAndEncode 11 uSpec) ∗
          R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x839c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ser11ConstSpills spF ∗
        ptsTo (spF + BitVec.ofNat 64 (0x3260 + 0x200 * row)) .full (poly16Bytes u) ∗
        ptsTo (spF + 0x70e0#64) .full hdrBs ∗
        ptsToUninit (spF + 0x70e8#64) 512 ∗
        ptsToUninit (spF + 0x7ae0#64) 520 ∗
        ptsToUninit (spF + 0x7cf0#64) 352 ∗
        ptsToUninit (spF + 0x7e50#64) 352 ∗
        ptsToUninit (spF + BitVec.ofNat 64 (0x5a70 + 352 * row)) 352 ∗
        R) post := by
  rcases hregs with ⟨hrsp, hx19, hx20, hx22, hx23, hx24, hx25, hx26, hx27, hx29,
    hv8, hv9, hv10, hv11, hv12⟩
  have hu_len : (poly16Bytes u).length = 512 := poly16Bytes_length u
  have h520_len : (hdrBs ++ poly16Bytes u).length = 520 := by simp [hhdr, hu_len]
  have hc_len : (compressAndEncode 11 uSpec).length = 352 := compressAndEncode_length 11 uSpec
  have hu_src_va : (spF + BitVec.ofNat 64 (0x3260 + 0x200 * row)).toNat + 512 ≤ 2 ^ 64 :=
    spF_off_bnd hsp_va (0x3260 + 0x200 * row) 512 (by omega)
  have hdst_va : (spF + BitVec.ofNat 64 (0x5a70 + 352 * row)).toNat + 352 ≤ 2 ^ 64 :=
    spF_off_bnd hsp_va (0x5a70 + 352 * row) 352 (by omega)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_ser11_pre0 row hrow rb hx20 hx22 hx23 ?_)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x70e8#64) 512 ∗
        ptsTo (spF + BitVec.ofNat 64 (0x3260 + 0x200 * row)) .full (poly16Bytes u) ∗ _))
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_memcpy_simd_call hpl 0x83b0 0x83b4 512 _ hsp_al hrsp rfl rfl rfl
    (by decide) (by decide) hu_len (spF_off_bnd hsp_va 0x70e8 512) hu_src_va
    (hw0 := encUV1_call26_word) (hcont := fun rb1 hcs1 _ hsimd1 => ?_)
  have hm70e0 := ptsTo_hdr8_merge spF 0x70e0 0x70e8 rfl hhdr hu_len
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
      (ptsTo (spF + 0x70e0#64) .full hdrBs ∗ ptsTo (spF + 0x70e8#64) .full (poly16Bytes u)) ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  rw [hm70e0]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_ser11_pre1 rb1 (hcs1.sp_eq.trans hrsp) ?_)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x7ae0#64) 520 ∗
        ptsTo (spF + 0x70e0#64) .full (hdrBs ++ poly16Bytes u) ∗ _))
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_memcpy_simd_call hpl 0x83c8 0x83cc 520 _ hsp_al (hcs1.sp_eq.trans hrsp) rfl rfl rfl
    (by decide) (by decide) h520_len (spF_off_bnd hsp_va 0x7ae0 520) (spF_off_bnd hsp_va 0x70e0 520)
    (hw0 := encUV1_call26_word) (hcont := fun rb2 hcs2 _ hsimd2 => ?_)
  have hm7ae0 := (ptsTo_hdr8_merge spF 0x7ae0 0x7ae8 rfl hhdr hu_len).symm
  rw [hm7ae0]
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x70e0#64) .full (hdrBs ++ poly16Bytes u) ∗ _)
    (by sep_cancel; exact Entails.refl _)
    (forget_ptsTo_at (addr := spF + 0x70e0#64) (bs := hdrBs ++ poly16Bytes u) ?_)
  have hsp70e0 := sp_uninit_split spF 0x70e0 512 8 (by decide)
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hsp70e0
  rw [h520_len, hsp70e0]
  have hrsp2 : rb2.sp = spF := hcs2.sp_eq.trans (hcs1.sp_eq.trans hrsp)
  have hx24_2 : rb2.x24 = spF + 0x7ae0#64 := hcs2.x24_eq.trans (hcs1.x24_eq.trans hx24)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_ser11_pre2 rb2 hrsp2 hx24_2 ?_)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x70e0#64) 512 ∗
        ptsTo (spF + 0x7ae8#64) .full (poly16Bytes u) ∗ _))
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_memcpy_simd_call hpl 0x83dc 0x83e0 512 _ hsp_al hrsp2 rfl rfl rfl
    (by decide) (by decide) hu_len (spF_off_bnd hsp_va 0x70e0 512) (spF_off_bnd hsp_va 0x7ae8 512)
    (hw0 := encUV1_call26_word) (hcont := fun rb3 hcs3 _ hsimd3 => ?_)
  have hm7ae0_back := ptsTo_hdr8_merge spF 0x7ae0 0x7ae8 rfl hhdr hu_len
  refine Reaches.mono_pre
    (P' := (ptsTo (spF + 0x7ae0#64) .full hdrBs ∗ ptsTo (spF + 0x7ae8#64) .full (poly16Bytes u)) ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  rw [hm7ae0_back]
  refine forget_ptsTo_at (addr := spF + 0x7ae0#64) (bs := hdrBs ++ poly16Bytes u) ?_
  rw [h520_len]
  have hrsp3 : rb3.sp = spF := hcs3.sp_eq.trans hrsp2
  have hx22_3 : rb3.x22 = spF + 0x70e0#64 := hcs3.x22_eq.trans (hcs2.x22_eq.trans (hcs1.x22_eq.trans hx22))
  have hx25_3 : rb3.x25 = 0x160#64 := hcs3.x25_eq.trans (hcs2.x25_eq.trans (hcs1.x25_eq.trans hx25))
  have hx28_3 : rb3.x28 = BitVec.ofNat 64 row := hcs3.x28_eq.trans (hcs2.x28_eq.trans hcs1.x28_eq)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_ser11_mul_beq row hrow rb3 hx25_3 hx28_3 ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_ser11_loop_prep _ hsp_al (by exact hrsp3) (by exact hx22_3) fun rb4 hrb4 => ?_)
  have hsimd3_eq : rb3.simd = rb.simd := hsimd3.trans (hsimd2.trans hsimd1)
  have hx26_4 : rb4.x26 = spF + 0x7e50#64 := by
    rw [hrb4]; exact hcs3.x26_eq.trans (hcs2.x26_eq.trans (hcs1.x26_eq.trans hx26))
  have hu_poly : bytesToPoly16 (poly16Bytes u) = u := bytesToPoly16_poly16Bytes hu_b.1
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rb4 ∗ ptsTo (spF + 0x70e0#64) .full (poly16Bytes u) ∗
      ptsToUninit (spF + 0x7e50#64) 352 ∗ _))
    (by sep_cancel; exact Entails.refl _) ?_
  refine enc_ser11_loop_8460 (ctx_encNeon pl) hu_len hu_sz (B := 1664) (by decide)
    (by rw [hu_poly]; exact hu_b) (by rw [hu_poly]; exact hu_r)
    (by rw [hrb4]) (by rw [hrb4]) hx26_4
    (by rw [hrb4]; dsimp only; rw [hsimd3_eq, hv8]) (by rw [hrb4]; dsimp only; rw [hsimd3_eq, hv9])
    (by rw [hrb4]; dsimp only; rw [hsimd3_eq, hv10]) (by rw [hrb4]; dsimp only; rw [hsimd3_eq, hv11])
    (by rw [hrb4]; dsimp only; rw [hsimd3_eq, hv12])
    (by rw [hrb4]) (by rw [hrb4]) (by rw [hrb4]) (by rw [hrb4]) fun rb5 hclob => ?_
  rcases hclob with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrb5⟩
  have hrsp5 : rb5.sp = spF := by rw [hrb5, hrb4]; exact hrsp3
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _) (step_ser11_post0 rb5 hrsp5 ?_)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x7cf0#64) 352 ∗
        ptsTo (spF + 0x7e50#64) .full (compressAndEncode 11 uSpec) ∗ _))
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_memcpy_simd_call hpl 0x8650 0x8654 352 _ hsp_al hrsp5 rfl rfl rfl
    (by decide) (by decide) hc_len (spF_off_bnd hsp_va 0x7cf0 352) (spF_off_bnd hsp_va 0x7e50 352)
    (hw0 := encUV1_call26_word) (hcont := fun rb6 hcs6 _ hsimd6 => ?_)
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x7e50#64) .full (compressAndEncode 11 uSpec) ∗ _)
    (by sep_cancel; exact Entails.refl _)
    (forget_ptsTo_at (addr := spF + 0x7e50#64) (bs := compressAndEncode 11 uSpec) ?_)
  rw [hc_len]
  have hrsp6 : rb6.sp = spF := hcs6.sp_eq.trans hrsp5
  have hx21_6 : rb6.x21 = BitVec.ofNat 64 (352 * row) := by refine hcs6.x21_eq.trans ?_; rw [hrb5, hrb4]
  have hx27_6 : rb6.x27 = spF + 0x5a70#64 := by
    refine hcs6.x27_eq.trans ?_; rw [hrb5, hrb4]
    exact hcs3.x27_eq.trans (hcs2.x27_eq.trans (hcs1.x27_eq.trans hx27))
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_ser11_post1 row hrow rb6 hrsp6 hx21_6 hx27_6 ?_)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + BitVec.ofNat 64 (0x5a70 + 352 * row)) 352 ∗
        ptsTo (spF + 0x7cf0#64) .full (compressAndEncode 11 uSpec) ∗ _))
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_memcpy_simd_call hpl 0x8664 0x8668 352 _ hsp_al hrsp6 rfl rfl rfl
    (by decide) (by decide) hc_len hdst_va (spF_off_bnd hsp_va 0x7cf0 352)
    (hw0 := encUV1_call26_word) (hcont := fun rb7 hcs7 _ hsimd7 => ?_)
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x7cf0#64) .full (compressAndEncode 11 uSpec) ∗ _)
    (by sep_cancel; exact Entails.refl _)
    (forget_ptsTo_at (addr := spF + 0x7cf0#64) (bs := compressAndEncode 11 uSpec) ?_)
  rw [hc_len]
  have hsp70e0_out := ptsTo_poly512_split8 spF 0x70e0 0x70e8 rfl hu_len
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x70e0#64) .full (poly16Bytes u) ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  rw [hsp70e0_out]
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x70e8#64) .full ((poly16Bytes u).drop 8) ∗ _)
    (by sep_cancel; exact Entails.refl _)
    (forget_ptsTo_at (addr := spF + 0x70e8#64) (bs := (poly16Bytes u).drop 8) ?_)
  rw [show ((poly16Bytes u).drop 8).length = 504 by rw [List.length_drop, hu_len]]
  refine merge_uninit_sp spF 0x70e8 504 8 0x72e0 512 rfl rfl (by decide) ?_
  have hx23_7 : rb7.x23 = BitVec.ofNat 64 (row + 1) := by
    refine hcs7.x23_eq.trans (hcs6.x23_eq.trans ?_); rw [hrb5, hrb4]
    exact hcs3.x23_eq.trans (hcs2.x23_eq.trans hcs1.x23_eq)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_ser11_cmp_bne row hrow rb7 hx23_7 ?_)
  have hsimd7_8_12 :
      rb7.simd.v8 = 0x0000000000000000ffff000000000000#128 ∧
      rb7.simd.v9 = 0x00000000000000000000ffff0000ffff#128 ∧
      rb7.simd.v10 = 0x0000000000000000fffffff9fffffff6#128 ∧
      rb7.simd.v11 = 0x0000000000000000fffffffe00000000#128 ∧
      rb7.simd.v12 = 0x00000000000000000007040100060300#128 := by
    rw [hsimd7, hsimd6, hrb5, hrb4]; dsimp only
    rw [hsimd3_eq, hv8, hv9, hv10, hv11, hv12]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hregs_out : EncSer11RowRegs spF (row + 1)
      { rb7 with pstate := subPState (BitVec.ofNat 64 (row + 1)) 4#64 } := by
    refine ⟨hcs7.sp_eq.trans hrsp6,
      hcs7.x19_eq.trans (hcs6.x19_eq.trans (by rw [hrb5, hrb4]; exact hcs3.x19_eq.trans (hcs2.x19_eq.trans (hcs1.x19_eq.trans hx19)))),
      hcs7.x20_eq.trans (hcs6.x20_eq.trans (by rw [hrb5, hrb4]; exact hcs3.x20_eq.trans (hcs2.x20_eq.trans (hcs1.x20_eq.trans hx20)))),
      hcs7.x22_eq.trans (hcs6.x22_eq.trans (by rw [hrb5, hrb4]; exact hx22_3)),
      hx23_7,
      hcs7.x24_eq.trans (hcs6.x24_eq.trans (by rw [hrb5, hrb4]; exact hcs3.x24_eq.trans hx24_2)),
      hcs7.x25_eq.trans (hcs6.x25_eq.trans (by rw [hrb5, hrb4]; exact hx25_3)),
      hcs7.x26_eq.trans (hcs6.x26_eq.trans (by rw [hrb5])),
      hcs7.x27_eq.trans hx27_6,
      hcs7.x29_eq.trans (hcs6.x29_eq.trans (by rw [hrb5, hrb4]; exact hcs3.x29_eq.trans (hcs2.x29_eq.trans (hcs1.x29_eq.trans hx29)))),
      hsimd7_8_12.1, hsimd7_8_12.2.1, hsimd7_8_12.2.2.1, hsimd7_8_12.2.2.2.1, hsimd7_8_12.2.2.2.2⟩
  exact Reaches.mono_pre (by sep_perm)
    (hcont _ ((poly16Bytes u).take 8) hregs_out (by rw [List.length_take, hu_len]; rfl))

end RowCompose

/-! ## 4. Full 4-Row `ser11` + `rHat` Copy (`+0x82f4 .. +0x8690`) -/

private theorem ptsTo_quad352_eq (spF : BitVec 64) {c0 c1 c2 c3 : List (BitVec 8)}
    (h0 : c0.length = 352) (h1 : c1.length = 352) (h2 : c2.length = 352) (h3 : c3.length = 352) :
    (ptsTo (spF + 0x5a70#64) .full c0 ∗ ptsTo (spF + 0x5bd0#64) .full c1 ∗
     ptsTo (spF + 0x5d30#64) .full c2 ∗ ptsTo (spF + 0x5e90#64) .full c3) =
      ptsTo (spF + 0x5a70#64) .full ((c0 ++ c1 ++ c2) ++ c3) := by
  have hm01 := (ptsTo_append (addr := spF + 0x5a70#64) (dq := .full) (bs1 := c0) (bs2 := c1) (by omega)).symm
  rw [h0, sp_off_add spF 0x5a70 352 0x5bd0] at hm01
  have hm012 := (ptsTo_append (addr := spF + 0x5a70#64) (dq := .full)
    (bs1 := c0 ++ c1) (bs2 := c2) (by rw [List.length_append]; omega)).symm
  rw [List.length_append, h0, h1, sp_off_add spF 0x5a70 704 0x5d30] at hm012
  have hm0123 := (ptsTo_append (addr := spF + 0x5a70#64) (dq := .full)
    (bs1 := (c0 ++ c1) ++ c2) (bs2 := c3)
    (by rw [List.length_append, List.length_append]; omega)).symm
  rw [List.length_append, List.length_append, h0, h1, h2, sp_off_add spF 0x5a70 1056 0x5e90] at hm0123
  rw [← AtomSep.sepConj_assoc, ← AtomSep.sepConj_assoc, hm01, hm012, hm0123]

section AllRowsCompose
attribute [local irreducible]
  BitVec.add
  Kyber1024LoadedCtx poly16Bytes compressAndEncode leBytes64 leBytes128

/-- Steps `kyberEncapsNeonAtom` `+0x82f4 .. +0x8690`: serializes `u0..u3` into `1408`-byte `c1`
    at `spF + 0x5a70` and copies `rHat` (`2048` B) from `spF + 0x60c0` to `spF + 0x3250`. -/
theorem step_enc_ser11_and_copy_r {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) {spF : BitVec 64} {dR : Dfrac}
    {r0Bs r1Bs r2Bs r3Bs : List (BitVec 8)}
    {u0 u1 u2 u3 : Poly16} {uSpec0 uSpec1 uSpec2 uSpec3 : Poly}
    (rb : MachineRegs) {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 32992 ≤ 2 ^ 64)
    (hrsp : rb.sp = spF) (hx19 : rb.x19 = spF + 0x2a30#64) (hx29 : rb.x29 = spF + 0x8120#64)
    (hr_len : r0Bs.length = 512 ∧ r1Bs.length = 512 ∧ r2Bs.length = 512 ∧ r3Bs.length = 512)
    (hu_sz : uSpec0.size = 256 ∧ uSpec1.size = 256 ∧ uSpec2.size = 256 ∧ uSpec3.size = 256)
    (hu_b : PolyBounded16 1664 u0 ∧ PolyBounded16 1664 u1 ∧
            PolyBounded16 1664 u2 ∧ PolyBounded16 1664 u3)
    (hu_r : PolyRepresents u0 uSpec0 ∧ PolyRepresents u1 uSpec1 ∧
            PolyRepresents u2 uSpec2 ∧ PolyRepresents u3 uSpec3)
    (hcont : ∀ rbOut : MachineRegs,
      rbOut.sp = spF → rbOut.x19 = spF + 0x2a30#64 →
      rbOut.x20 = spF + 0x3250#64 → rbOut.x29 = spF + 0x8120#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x8690#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsTo (spF + 0x60c0#64) dR r0Bs ∗ ptsTo (spF + 0x62c0#64) dR r1Bs ∗
          ptsTo (spF + 0x64c0#64) dR r2Bs ∗ ptsTo (spF + 0x66c0#64) dR r3Bs ∗
          ptsTo (spF + 0x3250#64) .full r0Bs ∗ ptsTo (spF + 0x3450#64) .full r1Bs ∗
          ptsTo (spF + 0x3650#64) .full r2Bs ∗ ptsTo (spF + 0x3850#64) .full r3Bs ∗
          ptsToUninit (spF + 0x3a50#64) 24 ∗
          ptsTo (spF + 0x5a70#64) .full
            (compressAndEncode 11 uSpec0 ++ compressAndEncode 11 uSpec1 ++
              compressAndEncode 11 uSpec2 ++ compressAndEncode 11 uSpec3) ∗
          ptsToUninit (spF + 0x970#64) 64 ∗
          ptsToUninit (spF + 0x70e0#64) 0x1000 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x82f4#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0x60c0#64) dR r0Bs ∗ ptsTo (spF + 0x62c0#64) dR r1Bs ∗
        ptsTo (spF + 0x64c0#64) dR r2Bs ∗ ptsTo (spF + 0x66c0#64) dR r3Bs ∗
        ptsToUninit (spF + 0x970#64) 64 ∗
        ptsToUninit (spF + 0x3250#64) 0x818 ∗
        ptsToUninit (spF + 0x5a70#64) 1408 ∗
        ptsTo (spF + 0x70e0#64) .full (poly16Bytes u0) ∗
        ptsTo (spF + 0x72e0#64) .full (poly16Bytes u1) ∗
        ptsTo (spF + 0x74e0#64) .full (poly16Bytes u2) ∗
        ptsTo (spF + 0x76e0#64) .full (poly16Bytes u3) ∗
        ptsToUninit (spF + 0x78e0#64) 0x800 ∗ R) post := by
  have hsp3250 := sp_uninit_split spF 0x3250 8 0x810 (by decide)
  have hsp5a70_0 := sp_uninit_split spF 0x5a70 352 1056 (by decide)
  have hsp5bd0_1 := sp_uninit_split spF 0x5bd0 352 704 (by decide)
  have hsp5d30_2 := sp_uninit_split spF 0x5d30 352 352 (by decide)
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hsp3250 hsp5a70_0 hsp5bd0_1 hsp5d30_2
  rw [hsp3250, hsp5a70_0, hsp5bd0_1, hsp5d30_2]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_ser11_init hpl rb hsp_al hsp_va hrsp hx19 hx29 fun rb0 hdr0 hregs0 hhdr0 => ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_ser11_row hpl 0 (by decide) rb0 hsp_al hsp_va hregs0 hhdr0 hu_sz.1 hu_b.1 hu_r.1
      fun rb1 hdr1 hregs1 hhdr1 => ?_)
  simp only [show (0 : Nat) < 3 by decide, ↓reduceIte] at *
  dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hregs1 ⊢
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_ser11_row hpl 1 (by decide) rb1 hsp_al hsp_va hregs1 hhdr1 hu_sz.2.1 hu_b.2.1 hu_r.2.1
      fun rb2 hdr2 hregs2 hhdr2 => ?_)
  simp only [show (1 : Nat) < 3 by decide, ↓reduceIte] at *
  dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hregs2 ⊢
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_ser11_row hpl 2 (by decide) rb2 hsp_al hsp_va hregs2 hhdr2 hu_sz.2.2.1 hu_b.2.2.1 hu_r.2.2.1
      fun rb3 hdr3 hregs3 hhdr3 => ?_)
  simp only [show (2 : Nat) < 3 by decide, ↓reduceIte] at *
  dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hregs3 ⊢
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_ser11_row hpl 3 (by decide) rb3 hsp_al hsp_va hregs3 hhdr3 hu_sz.2.2.2 hu_b.2.2.2 hu_r.2.2.2
      fun rb4 hdr4 hregs4 hhdr4 => ?_)
  simp only [show ¬(3 < 3) by decide, ↓reduceIte] at *
  dsimp only [Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hregs4 ⊢
  have hc1_merge := ptsTo_quad352_eq spF
    (compressAndEncode_length 11 uSpec0) (compressAndEncode_length 11 uSpec1)
    (compressAndEncode_length 11 uSpec2) (compressAndEncode_length 11 uSpec3)
  -- Demote `ser11ConstSpills` (`0x970..0x9b0`), `u0..u3` copy (`0x3258..0x3a68`), and `hdr4` (`0x70e0..0x70e8`)
  dsimp only [ser11ConstSpills]
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x970#64) .full _ ∗ _) (by sep_cancel; exact Entails.refl _)
    (forget_ptsTo_at (addr := spF + 0x970#64) (bs := leBytes128 (dup4x32 10321340#32)) ?_)
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x980#64) .full _ ∗ _) (by sep_cancel; exact Entails.refl _)
    (forget_ptsTo_at (addr := spF + 0x980#64) (bs := leBytes128 (dup4x32 1664#32)) ?_)
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x990#64) .full _ ∗ _) (by sep_cancel; exact Entails.refl _)
    (forget_ptsTo_at (addr := spF + 0x990#64) (bs := leBytes128 (dup4x32 0x07fff800#32)) ?_)
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x9a0#64) .full _ ∗ _) (by sep_cancel; exact Entails.refl _)
    (forget_ptsTo_at (addr := spF + 0x9a0#64) (bs := leBytes128 (dup8x16 3329#16)) ?_)
  have h16 : ∀ v : BitVec 128, (leBytes128 v).length = 16 := fun _ => by simp [leBytes128]
  have h8 : ∀ w : BitVec 64, (leBytes64 w).length = 8 := fun _ => by simp [leBytes64]
  rw [h16, h16, h16, h16]
  refine merge_uninit_sp spF 0x970 16 16 0x980 32 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x970 32 16 0x990 48 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x970 48 16 0x9a0 64 rfl rfl (by decide) ?_
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x3258#64) .full _ ∗ _) (by sep_cancel; exact Entails.refl _)
    (forget_ptsTo_at (addr := spF + 0x3258#64) (bs := leBytes64 4#64) ?_)
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x3260#64) .full _ ∗ _) (by sep_cancel; exact Entails.refl _)
    (forget_ptsTo_at (addr := spF + 0x3260#64) (bs := poly16Bytes u0) ?_)
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x3460#64) .full _ ∗ _) (by sep_cancel; exact Entails.refl _)
    (forget_ptsTo_at (addr := spF + 0x3460#64) (bs := poly16Bytes u1) ?_)
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x3660#64) .full _ ∗ _) (by sep_cancel; exact Entails.refl _)
    (forget_ptsTo_at (addr := spF + 0x3660#64) (bs := poly16Bytes u2) ?_)
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x3860#64) .full _ ∗ _) (by sep_cancel; exact Entails.refl _)
    (forget_ptsTo_at (addr := spF + 0x3860#64) (bs := poly16Bytes u3) ?_)
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x3a60#64) .full _ ∗ _) (by sep_cancel; exact Entails.refl _)
    (forget_ptsTo_at (addr := spF + 0x3a60#64) (bs := leBytes64 0#64) ?_)
  refine Reaches.mono_pre (P' := ptsTo (spF + 0x70e0#64) .full _ ∗ _) (by sep_cancel; exact Entails.refl _)
    (forget_ptsTo_at (addr := spF + 0x70e0#64) (bs := hdr4) ?_)
  rw [h8, poly16Bytes_length, poly16Bytes_length, poly16Bytes_length, poly16Bytes_length, h8, hhdr4]
  refine merge_uninit_sp spF 0x3250 8 8 0x3258 16 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x3250 16 512 0x3260 528 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x3250 528 512 0x3460 1040 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x3250 1040 512 0x3660 1552 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x3250 1552 512 0x3860 2064 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x3250 2064 8 0x3a60 2072 rfl rfl (by decide) ?_
  have hsp3250_out := sp_uninit_split spF 0x3250 2048 24 (by decide)
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hsp3250_out
  rw [hsp3250_out]
  refine merge_uninit_sp spF 0x70e0 8 512 0x70e8 520 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x70e0 520 0x7f8 0x72e8 0xa00 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x70e0 0xa00 520 0x7ae0 0xc08 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x70e0 0xc08 8 0x7ce8 0xc10 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x70e0 0xc10 352 0x7cf0 0xd70 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x70e0 0xd70 352 0x7e50 0xed0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x70e0 0xed0 0x130 0x7fb0 0x1000 rfl rfl (by decide) ?_
  -- Merge the four `compressAndEncode 11` chunks into `c1` and copy `rHat` (`2048` B)
  refine Reaches.mono_pre
    (P' := (ptsTo (spF + 0x5a70#64) .full (compressAndEncode 11 uSpec0) ∗
            ptsTo (spF + 0x5bd0#64) .full (compressAndEncode 11 uSpec1) ∗
            ptsTo (spF + 0x5d30#64) .full (compressAndEncode 11 uSpec2) ∗
            ptsTo (spF + 0x5e90#64) .full (compressAndEncode 11 uSpec3)) ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  rw [hc1_merge]
  rcases hregs4 with ⟨hrsp4, hx19_4, _, _, _, _, _, _, _, hx29_4, _⟩
  let rAll := r0Bs ++ (r1Bs ++ (r2Bs ++ r3Bs))
  have hrAll_len : rAll.length = 2048 := by simp [rAll, hr_len.1, hr_len.2.1, hr_len.2.2.1, hr_len.2.2.2]
  have hr_src := (ptsTo_quad512_eq spF 0x60c0 dR hr_len.1 hr_len.2.1 hr_len.2.2.1 hr_len.2.2.2).symm
  have hr_dst := ptsTo_quad512_eq spF 0x3250 .full hr_len.1 hr_len.2.1 hr_len.2.2.1 hr_len.2.2.2
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hr_src hr_dst
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_r_copy_prep rb4 hrsp4 ?_)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn _ ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x3250#64) 2048 ∗
        ptsTo (spF + 0x60c0#64) dR rAll ∗ _))
    (by rw [← hr_src]; sep_cancel; exact Entails.refl _) ?_
  refine step_memcpy_simd_call hpl 0x868c 0x8690 2048 _ hsp_al hrsp4 rfl rfl rfl
    (by decide) (by decide) hrAll_len (spF_off_bnd hsp_va 0x3250 2048) (spF_off_bnd hsp_va 0x60c0 2048)
    (hw0 := encUV1_call26_word) (hcont := fun rbOut hcsO _ _ => ?_)
  rw [hr_dst, hr_src.symm]
  exact Reaches.mono_pre (by sep_perm)
    (hcont rbOut (hcsO.sp_eq.trans hrsp4) (hcsO.x19_eq.trans hx19_4)
      hcsO.x20_eq (hcsO.x29_eq.trans hx29_4))

end AllRowsCompose

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsUV1
