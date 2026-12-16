/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.Aes.Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.KeygenCryptoDefs -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512
import LibsignalBinary.Specifications.LibsignalE2E.PqxdhModelLink
import LibsignalBinary.Proofs.Crypto.Sha2.Compress512
import LibsignalBinary.Proofs.Crypto.Curve25519.Top
import LibsignalBinary.Proofs.Protocol.CoreVerify1
import LibsignalBinary.Proofs.Protocol.CoreVerify2a
import LibsignalBinary.Proofs.Protocol.CoreVerify2b
import LibsignalBinary.Proofs.Protocol.CryptoHmacInit
import LibsignalBinary.Proofs.Cli.Coins

/-!
# Verification of `Scalar::from_hash::<sha2::Sha512>` (`KeygenScalarFromHash`)

Establishes `AbiCallOk` for `scalarFromHashSha512Atom` (`97` instructions: `BlockBuffer`
0x80-padding + 1-or-2-block `compress512` finalization, `rev64` big-endian digest serialization,
and `Scalar::from_bytes_mod_order_wide`).

Allocates the 208-byte stack frame, writes `0x80` at `hasherPtr + pos`, zero-pads the remainder
via `memset`, branches on `pos < 112` vs `pos ≥ 112` (running an extra `compress512` and zeroing
`[hasherPtr..hasherPtr+112)` when `pos ≥ 112`), then joins at the shared `+0x98` continuation
that encodes the 128-bit big-endian bit-length (`8 * (128 * blockLen + pos)` for
`blockLen < 2^118`), runs the final `compress512`, byte-reverses the 64-byte digest via `rev64`,
and invokes `Scalar::from_bytes_mod_order_wide`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.KeygenScalarFromHash

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CalleeSavedPreserved Dfrac Entails MachineRegs Reaches SepProp SepPersistent
  StackBelow bupd_mono emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn
  ptsToUninit_add ptsTo_uninit_of_full sepConj_assoc sepConj_mono
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Common (edOrderL leBytesToNat natToLeBytes)
open VerifiedLibraries.MuslRust (
  memsetAtom memsetUninitSpec memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  memset_uninit_sym_ok
)
open CryptoGames.HMAC (toBEBytes)
open CryptoGames.SHA512 (sha512CompressState)
open LibsignalBinary.Proofs.Crypto.Aes.Base (getauxvalHwcapSym)
open LibsignalBinary.Proofs.Crypto.Aes.CpuFeatures (hwcapCalleeSpec)
open LibsignalBinary.Proofs.Crypto.Sha2.Compress512 (
  compress512Sym Compress512Ctx Sha512HwStorageInv sha512StateAt sha512StateBytes
  compress512Spec compress512Spec_frameX16 compress512Spec_frameX30 compress512_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Top (
  Curve25519LoadedCtx curve25519_holds scalarWideVecCallSpec
)
open LibsignalBinary.Proofs.Protocol.CoreVerify1 (ptsTo_merge_at readSlice_pair32)
open LibsignalBinary.Proofs.Protocol.CoreVerify2a (
  sha512BitLen128BE sha512BitLen128BE_length sha512FinalizeState sha512StateBytes_length
  eor127_of_lt128 bitlen512_orr_eq
)
open LibsignalBinary.Proofs.Protocol.CoreVerify2b (
  simdRev64Word simdRev64_128 simdRev64Word_fold simdRev64Word_eq_rev64 simdRev64_pair_eq
  mask64_ff_eq sha512StateBytes_rev64_quad_eq reaches_eq_frame merge_4x32 cat4_32_eq
)
open LibsignalBinary.Proofs.Protocol.CryptoHmacInit (
  Simd8Eq simd_ch toBEBytes_8_length leBytes64_rev64_eq_toBEBytes_8 reaches_bupd_frame
  ptsTo_demote_eq
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsCodeCtx)
open LibsignalBinary.Proofs.Cli.KeygenCryptoDefs (
  scalarFromHashSha512Sym scalarFromHashSha512Atom
  KeygenCryptoPlacement KeygenCryptoLoadedCtx KeygenCryptoPrimaryCtx
  Sha512HasherAt scalarFromSha512State scalarFromHashSha512Spec
)

private #derive_abi_frames scalarWideVecCallSpec

private theorem compress512_sha512StateBytes_length (st : List.Vector (BitVec 64) 8) :
    (sha512StateBytes st).length = 64 :=
  sha512StateBytes_length st

private theorem compress512_sha512StateBytes_rev64_quad_eq (st : List.Vector (BitVec 64) 8) :
    (leBytes128 (simdRev64_128 (word128OfBytesLE (AtomSep.Pure.readSlice (sha512StateBytes st) 0 32) 0)) ++
     leBytes128 (simdRev64_128 (word128OfBytesLE (AtomSep.Pure.readSlice (sha512StateBytes st) 0 32) 16))) ++
    (leBytes128 (simdRev64_128 (word128OfBytesLE (AtomSep.Pure.readSlice (sha512StateBytes st) 32 32) 0)) ++
     leBytes128 (simdRev64_128 (word128OfBytesLE (AtomSep.Pure.readSlice (sha512StateBytes st) 32 32) 16))) =
    st.toList.flatMap (toBEBytes 8) :=
  sha512StateBytes_rev64_quad_eq st

attribute [local simp]
  sha512BitLen128BE_length compress512_sha512StateBytes_length toBEBytes_8_length
  AtomSep.Pure.leBytes128_length
  memsetUninitSpec_frameX16 memsetUninitSpec_frameX30
  compress512Spec_frameX16 compress512Spec_frameX30
  scalarWideVecCallSpec_frameX16 scalarWideVecCallSpec_frameX30

private theorem chunks128_e2e_one {bs : List (BitVec 8)} (h : bs.length = 128) :
    CryptoVerification.E2E.chunks128 bs = [bs] := by
  unfold CryptoVerification.E2E.chunks128
  rw [h]
  simp only [Nat.reduceDiv, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Nat.mul_zero,
    List.drop_zero, List.take_of_length_le (Nat.le_of_eq h)]

private theorem bitlen512_orr_118 {blockLen pos : Nat} (hpos : pos < 128) :
    (BitVec.ofNat 64 blockLen <<< 10) |||
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 8 pos))) <<< 3) =
      BitVec.ofNat 64 (8 * (blockLen * 128 + pos)) := by
  rw [Nat.mul_comm blockLen 128]
  exact bitlen512_orr_eq hpos

private theorem bitlen512_extr_118 {blockLen pos d : Nat}
    (hd : d = 2 ^ 64) (_hblk : blockLen < 2 ^ 118) (hpos : pos < 128) :
    BitVec.truncate 64
      ((BitVec.ofNat 64 (blockLen / d) ++ BitVec.ofNat 64 blockLen) >>> 54) =
      BitVec.ofNat 64 ((8 * (blockLen * 128 + pos)) / 2 ^ 64) := by
  subst hd
  have hdiv : (8 * (blockLen * 128 + pos)) / 2 ^ 64 = blockLen / 2 ^ 54 := by
    rw [show 8 * (blockLen * 128 + pos) = 8 * pos + blockLen * 2 ^ 10 by omega,
        show (2 ^ 64 : Nat) = 2 ^ 10 * 2 ^ 54 by decide,
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 10),
        Nat.div_eq_of_lt (by omega : 8 * pos < 2 ^ 10), Nat.zero_add]
  rw [hdiv]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  simp only [hi, decide_true, Bool.true_and, BitVec.getLsbD_ofNat]
  have h54 : (blockLen / 2 ^ 54).testBit i = blockLen.testBit (54 + i) := by
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  rw [h54]
  by_cases h10 : 54 + i < 64
  · simp [h10]
  · simp only [h10, ↓reduceIte,
      show 54 + i - 64 < 64 by omega, decide_true, Bool.true_and]
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
        show 64 + (54 + i - 64) = 54 + i by omega]

private theorem uninit_split_at (p : BitVec 64) (off a b : Nat) (h : a + b ≤ 2 ^ 64) :
    ptsToUninit (p + BitVec.ofNat 64 off) (a + b) =
      (ptsToUninit (p + BitVec.ofNat 64 off) a ∗
       ptsToUninit (p + BitVec.ofNat 64 (off + a)) b) := by
  rw [ptsToUninit_add (addr := p + BitVec.ofNat 64 off) (m := a) (n := b) h,
      BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem uninit_split_0 (p : BitVec 64) (a b : Nat) (h : a + b ≤ 2 ^ 64) :
    ptsToUninit p (a + b) =
      (ptsToUninit p a ∗ ptsToUninit (p + BitVec.ofNat 64 a) b) :=
  ptsToUninit_add (addr := p) (m := a) (n := b) h

private theorem cat3_32_16_eq {pref112 : List (BitVec 8)} (_h : pref112.length = 112)
    (tail16 : List (BitVec 8)) :
    (pref112.take 96).take 32 ++ ((pref112.take 96).drop 32).take 32 ++
      ((pref112.take 96).drop 64).take 32 ++ (pref112.drop 96 ++ tail16) =
    pref112 ++ tail16 := by
  have h1 : (pref112.take 96).take 32 = pref112.take 32 := List.take_take
  have h2 : ((pref112.take 96).drop 32).take 32 = (pref112.drop 32).take 32 := by
    rw [List.drop_take]; simp [List.take_take]
  have h3 : ((pref112.take 96).drop 64).take 32 = (pref112.drop 64).take 32 := by
    rw [List.drop_take]; simp [List.take_take]
  have hc1 : pref112.take 32 ++ (pref112.drop 32).take 32 = pref112.take 64 := by
    have htd := List.take_append_drop 32 (pref112.take 64); rw [List.take_take, List.drop_take] at htd; exact htd
  have hc2 : pref112.take 64 ++ (pref112.drop 64).take 32 = pref112.take 96 := by
    have htd := List.take_append_drop 64 (pref112.take 96); rw [List.take_take, List.drop_take] at htd; exact htd
  rw [h1, h2, h3, hc1, hc2, ← List.append_assoc, List.take_append_drop]

private def FromHashSavedRegs (sp : BitVec 64) (rbOrig : MachineRegs) : SepProp :=
  ptsTo (sp + 128#64) .full (leBytes64 rbOrig.x29 ++ leBytes64 rbOrig.x30) ∗
  ptsTo (sp + 144#64) .full (leBytes64 rbOrig.x25) ∗
  ptsToUninit (sp + 152#64) 8 ∗
  ptsTo (sp + 160#64) .full (leBytes64 rbOrig.x24 ++ leBytes64 rbOrig.x23) ∗
  ptsTo (sp + 176#64) .full (leBytes64 rbOrig.x22 ++ leBytes64 rbOrig.x21) ∗
  ptsTo (sp + 192#64) .full (leBytes64 rbOrig.x20 ++ leBytes64 rbOrig.x19)

local macro "norm_rev64_local" : tactic =>
  `(tactic| simp only [Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size,
      Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, List.range',
      List.forIn_cons, List.forIn_nil, List.forIn'_cons, List.forIn'_nil,
      Id.run, Pure.pure, Bind.bind, pure, bind, mask64_ff_eq,
      simdRev64Word_fold, simdRev64Word_eq_rev64, simdRev64_pair_eq])

set_option maxHeartbeats 400000 in
/-- Post-`compress512` continuation at `+0xe4 .. +0x180` of `scalarFromHashSha512Atom` with an
opaque `stFin : List.Vector (BitVec 64) 8` parameter so kernel `isDefEq` never unfolds
`sha512CompressState` during digest byte-reversal or `Scalar::from_bytes_mod_order_wide`. -/
private theorem scalar_from_hash_from_e4_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : KeygenCryptoPlacement pl)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (rbOrig rb : MachineRegs) (outPtr hasherPtr : BitVec 64)
    (stFin : List.Vector (BitVec 64) 8)
    (h208 : 208 ≤ rbOrig.sp.toNat) (hsp16 : rbOrig.sp.toNat % 16 = 0)
    (hout_bnd : outPtr.toNat + 32 ≤ 2 ^ 64)
    (hhash_bnd : hasherPtr.toNat + 208 ≤ 2 ^ 64)
    (hsp_rb : rb.sp = rbOrig.sp - 208#64)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = hasherPtr)
    (hx26 : rb.x26 = rbOrig.x26) (hx27 : rb.x27 = rbOrig.x27) (hx28 : rb.x28 = rbOrig.x28)
    (hsimd1 : Simd8Eq rb rbOrig) :
    let sp := rbOrig.sp - 208#64
    let digest64 := stFin.toList.flatMap (toBEBytes 8)
    Reaches onExit (pl.atomAddr scalarFromHashSha512Atom.id + 0xe4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp 4400 ∗
       ptsToUninit sp 128 ∗ FromHashSavedRegs sp rbOrig ∗
       ptsToUninit outPtr 32 ∗
       ptsToUninit hasherPtr 128 ∗
       ptsTo (hasherPtr + 128#64) .full (sha512StateBytes stFin) ∗
       ptsToUninit (hasherPtr + 192#64) 16 ∗
       Sha512HwStorageInv pl)
      (fun pc' => ⌜pc' = rbOrig.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗ regsOwn rb' ∗ StackBelow rbOrig.sp 4608 ∗
        ptsTo outPtr .full (natToLeBytes 32 (leBytesToNat digest64 % edOrderL)) ∗
        ptsToUninit hasherPtr 208 ∗
        Sha512HwStorageInv pl) := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded scalarFromHashSha512Atom pl :=
    Entails.trans hctx (by unfold KeygenCryptoLoadedCtx KeygenCryptoPrimaryCtx; sep_cancel)
  have hctx_c25519 : ctx ⊢ Curve25519LoadedCtx pl :=
    Entails.trans hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)
  have hven_164 : pl.veneerAt scalarFromHashSha512Atom.id 0x0164 = none :=
    hpl.ven_from_hash_none (off := 0x0164) (by decide)
  have hc25519 := curve25519_holds hpl.curve25519
  have hsp_lt := rbOrig.sp.isLt
  set sp := rbOrig.sp - 208#64
  have hsp_208 : sp.toNat + 208 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hrb : { rb with
      sp := sp, x19 := outPtr, x20 := hasherPtr,
      x26 := rbOrig.x26, x27 := rbOrig.x27, x28 := rbOrig.x28 } = rb := by
    dsimp only [sp]
    cases rb; subst hsp_rb hx19 hx20 hx26 hx27 hx28; rfl
  rw [← hrb]
  have hu_sp0 := uninit_split_0 sp 32 96 (by decide)
  have hu_sp32 := uninit_split_at sp 32 32 64 (by decide)
  have hu_sp64 := uninit_split_at sp 64 32 32 (by decide)
  have hu_h0 := uninit_split_0 hasherPtr 16 112 (by decide)
  have hu_h16 := uninit_split_at hasherPtr 16 16 96 (by decide)
  have hu_h32 := uninit_split_at hasherPtr 32 16 80 (by decide)
  have hu_h48 := uninit_split_at hasherPtr 48 16 64 (by decide)
  have hu_h64 := uninit_split_at hasherPtr 64 16 48 (by decide)
  have hu_h80 := uninit_split_at hasherPtr 80 16 32 (by decide)
  have hu_h96 := uninit_split_at hasherPtr 96 16 16 (by decide)
  have hu_h112' := uninit_split_at hasherPtr 112 15 1 (by decide)
  sep_rw [Entails.of_eq hu_h0, Entails.of_eq hu_h16, Entails.of_eq hu_h32, Entails.of_eq hu_h48,
    Entails.of_eq hu_h64, Entails.of_eq hu_h80, Entails.of_eq hu_h96, Entails.of_eq hu_h112',
    Entails.of_eq hu_sp0, Entails.of_eq hu_sp32, Entails.of_eq hu_sp64]
  sym_block to 0x104
  refine reaches_bupd_frame (ptsTo_demote_eq (hasherPtr + 127#64) [BitVec.truncate 8 0#64] (n := 1) rfl) (by sep_perm) ?_
  refine reaches_eq_frame hu_h112'.symm (by sep_perm) ?_
  sym_block to 0x144
  refine reaches_bupd_frame (ptsTo_demote_eq sp (leBytes128 0#128 ++ leBytes128 0#128) (n := 32) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 32#64) (leBytes128 0#128 ++ leBytes128 0#128) (n := 32) rfl) (by sep_perm) ?_
  sym_block to 0x164
  norm_rev64_local
  set digBs := stFin.toList.flatMap (toBEBytes 8)
  have hdig64 : digBs.length = 64 := by
    dsimp only [digBs]; rw [← compress512_sha512StateBytes_rev64_quad_eq]; simp
  have hm_dig64 :
      (ptsTo sp .full
         (leBytes128 (simdRev64_128 (word128OfBytesLE (AtomSep.Pure.readSlice (sha512StateBytes stFin) 0 32) 0)) ++
          leBytes128 (simdRev64_128 (word128OfBytesLE (AtomSep.Pure.readSlice (sha512StateBytes stFin) 0 32) 16))) ∗
       ptsTo (sp + 32#64) .full
         (leBytes128 (simdRev64_128 (word128OfBytesLE (AtomSep.Pure.readSlice (sha512StateBytes stFin) 32 32) 0)) ++
          leBytes128 (simdRev64_128 (word128OfBytesLE (AtomSep.Pure.readSlice (sha512StateBytes stFin) 32 32) 16)))) =
      ptsTo sp .full digBs := by
    rw [ptsTo_merge_at sp .full _ _ 32 (by simp) (by simp; omega),
        compress512_sha512StateBytes_rev64_quad_eq]
  refine reaches_eq_frame hm_dig64 (by sep_perm) ?_
  let digVec : List.Vector (BitVec 8) 64 := ⟨digBs, hdig64⟩
  have hsp_64 : sp.toNat + 64 ≤ 2 ^ 64 := by omega
  have hsw := hc25519.scalar_wide_ok (onExit := onExit) (stackNeed := 448) (by decide)
    sp outPtr .full digVec hctx_c25519
  rw [show digBs = digVec.toList from rfl]
  sym_call hsw
  have hsimd2 : Simd8Eq rb_ret rbOrig := simd_ch hcs hsimd1
  rw [show digVec.toList = digBs from rfl]
  -- Demote all 208 bytes of hasherPtr back to ptsToUninit hasherPtr 208
  refine reaches_bupd_frame (ptsTo_demote_eq hasherPtr (leBytes128 0#128) (n := 16) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (hasherPtr + 16#64) (leBytes128 0#128) (n := 16) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (hasherPtr + 32#64) (leBytes128 0#128) (n := 16) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (hasherPtr + 48#64) (leBytes128 0#128) (n := 16) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (hasherPtr + 64#64) (leBytes128 0#128) (n := 16) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (hasherPtr + 80#64) (leBytes128 0#128) (n := 16) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (hasherPtr + 96#64) (leBytes128 0#128) (n := 16) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (hasherPtr + 112#64) (leBytes128 0#128) (n := 16) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (hasherPtr + 128#64) _ (compress512_sha512StateBytes_length stFin)) (by sep_perm) ?_
  have hu_h128_64 := uninit_split_0 hasherPtr 128 64 (by decide)
  have hu_h192_16 := uninit_split_0 hasherPtr 192 16 (by decide)
  refine reaches_eq_frame hu_h96.symm (by sep_perm) ?_
  refine reaches_eq_frame hu_h80.symm (by sep_perm) ?_
  refine reaches_eq_frame hu_h64.symm (by sep_perm) ?_
  refine reaches_eq_frame hu_h48.symm (by sep_perm) ?_
  refine reaches_eq_frame hu_h32.symm (by sep_perm) ?_
  refine reaches_eq_frame hu_h16.symm (by sep_perm) ?_
  refine reaches_eq_frame hu_h0.symm (by sep_perm) ?_
  refine reaches_eq_frame hu_h128_64.symm (by sep_perm) ?_
  refine reaches_eq_frame hu_h192_16.symm (by sep_perm) ?_
  -- Demote sp scratch back to ptsToUninit sp 128
  refine reaches_bupd_frame (ptsTo_demote_eq sp digBs hdig64) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 64#64) (leBytes128 0#128 ++ leBytes128 0#128) (n := 32) rfl) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (sp + 96#64) (leBytes128 0#128 ++ leBytes128 0#128) (n := 32) rfl) (by sep_perm) ?_
  have hu_sp64_64 := uninit_split_0 sp 64 64 (by decide)
  refine reaches_eq_frame hu_sp64.symm (by sep_perm) ?_
  refine reaches_eq_frame hu_sp64_64.symm (by sep_perm) ?_
  unfold FromHashSavedRegs
  sym_block
  rcases hsimd2 with ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  stack_frame join sp
  sym_stack_free
  have hsp_back : sp + 208#64 = rbOrig.sp := by dsimp only [sp]; bv_omega
  rw [hsp_back]
  sym_ret

set_option maxHeartbeats 400000 in
/-- Shared continuation at `+0x98 .. +0x180` of `scalarFromHashSha512Atom`: writes the BE 128-bit
bit-length into `[hasherPtr + 0x70 .. +0x80)`, copies the 128-byte final block to `[sp .. +0x80)`,
runs `compress512`, clears `[hasherPtr .. +0x80)`, serializes the 64-byte digest via `rev64`,
and invokes `Scalar::from_bytes_mod_order_wide` into `outPtr`. -/
private theorem scalar_from_hash_from_98_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : KeygenCryptoPlacement pl)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hcompAll : ∀ statePtr blocksPtr dqBlk initState blocksBytes nBlocks,
      AbiCallOk onExit (pl.symAddr compress512Sym) ctx
        (compress512Spec pl statePtr blocksPtr dqBlk initState blocksBytes nBlocks))
    (rbOrig rb : MachineRegs) (outPtr hasherPtr : BitVec 64)
    (stPre : List.Vector (BitVec 64) 8) (pref112 : List (BitVec 8))
    (blockLen pos : Nat)
    (h208 : 208 ≤ rbOrig.sp.toNat) (hsp16 : rbOrig.sp.toNat % 16 = 0)
    (hout_bnd : outPtr.toNat + 32 ≤ 2 ^ 64)
    (hhash_bnd : hasherPtr.toNat + 208 ≤ 2 ^ 64)
    (hpref112 : pref112.length = 112)
    (hpos128 : pos < 128) (hblk_lt : blockLen < 2 ^ 118)
    (hsp_rb : rb.sp = rbOrig.sp - 208#64)
    (hx19 : rb.x19 = outPtr) (hx20 : rb.x20 = hasherPtr)
    (hx23 : rb.x23 = (BitVec.ofNat 8 pos).zeroExtend 64)
    (hx24 : rb.x24 = BitVec.ofNat 64 (blockLen / 2 ^ 64))
    (hx25 : rb.x25 = BitVec.ofNat 64 blockLen)
    (hx26 : rb.x26 = rbOrig.x26) (hx27 : rb.x27 = rbOrig.x27) (hx28 : rb.x28 = rbOrig.x28)
    (hsimd : Simd8Eq rb rbOrig) :
    let sp := rbOrig.sp - 208#64
    let stFin := sha512CompressState stPre (pref112 ++ sha512BitLen128BE (blockLen * 128 + pos))
    let digest64 := stFin.toList.flatMap (toBEBytes 8)
    Reaches onExit (pl.atomAddr scalarFromHashSha512Atom.id + 0x98#64)
      (ctx ∗ regsOwn rb ∗ StackBelow sp 4400 ∗
       ptsToUninit sp 128 ∗ FromHashSavedRegs sp rbOrig ∗
       ptsToUninit outPtr 32 ∗
       ptsTo hasherPtr .full pref112 ∗
       ptsToUninit (hasherPtr + 112#64) 16 ∗
       ptsTo (hasherPtr + 128#64) .full (sha512StateBytes stPre) ∗
       ptsToUninit (hasherPtr + 192#64) 16 ∗
       Sha512HwStorageInv pl)
      (fun pc' => ⌜pc' = rbOrig.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rbOrig rb'⌝ ∗ regsOwn rb' ∗ StackBelow rbOrig.sp 4608 ∗
        ptsTo outPtr .full (natToLeBytes 32 (leBytesToNat digest64 % edOrderL)) ∗
        ptsToUninit hasherPtr 208 ∗
        Sha512HwStorageInv pl) := by
  dsimp only
  have hcode : ctx ⊢ CodeAtomLoaded scalarFromHashSha512Atom pl :=
    Entails.trans hctx (by unfold KeygenCryptoLoadedCtx KeygenCryptoPrimaryCtx; sep_cancel)
  have hven_e0 : pl.veneerAt scalarFromHashSha512Atom.id 0x00e0 = none :=
    hpl.ven_from_hash_none (off := 0x00e0) (by decide)
  have hsp_lt := rbOrig.sp.isLt
  set sp := rbOrig.sp - 208#64
  have hsp_208 : sp.toNat + 208 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  have hrb : { rb with
      sp := sp, x19 := outPtr, x20 := hasherPtr,
      x23 := (BitVec.ofNat 8 pos).zeroExtend 64,
      x24 := BitVec.ofNat 64 (blockLen / 2 ^ 64),
      x25 := BitVec.ofNat 64 blockLen,
      x26 := rbOrig.x26, x27 := rbOrig.x27, x28 := rbOrig.x28 } = rb := by
    dsimp only [sp]
    cases rb; subst hsp_rb hx19 hx20 hx23 hx24 hx25 hx26 hx27 hx28; rfl
  rw [← hrb]
  have hpref_split : ptsTo hasherPtr .full pref112 =
      (ptsTo hasherPtr .full (pref112.take 96) ∗
       ptsTo (hasherPtr + 96#64) .full (pref112.drop 96)) := by
    rw [ptsTo_merge_at hasherPtr .full (pref112.take 96) (pref112.drop 96) 96
      (by simp [hpref112]) (by simp [hpref112]; omega), List.take_append_drop]
  sep_rw [Entails.of_eq hpref_split]
  have hu_sp0 := uninit_split_0 sp 32 96 (by decide)
  have hu_sp32 := uninit_split_at sp 32 32 64 (by decide)
  have hu_sp64 := uninit_split_at sp 64 32 32 (by decide)
  sep_rw [Entails.of_eq hu_sp0, Entails.of_eq hu_sp32, Entails.of_eq hu_sp64]
  sym_block to 0xd0
  have hextr := bitlen512_extr_118 rfl hblk_lt hpos128
  conv at hextr => lhs; simp only [Nat.reducePow]
  simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or,
      hextr, bitlen512_orr_118 hpos128, leBytes64_rev64_eq_toBEBytes_8]
  have hm_tail32 :
      (ptsTo (hasherPtr + 96#64) .full (pref112.drop 96) ∗
       ptsTo (hasherPtr + 112#64) .full
         (toBEBytes 8 (BitVec.ofNat 64 ((8 * (blockLen * 128 + pos)) / 2 ^ 64)) ++
          toBEBytes 8 (BitVec.ofNat 64 (8 * (blockLen * 128 + pos))))) =
      ptsTo (hasherPtr + 96#64) .full (pref112.drop 96 ++ sha512BitLen128BE (blockLen * 128 + pos)) := by
    unfold sha512BitLen128BE
    have ha1 : hasherPtr + 112#64 = (hasherPtr + 96#64) + 16#64 := by bv_omega
    have h96_bnd : (hasherPtr + 96#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
    rw [ha1, ptsTo_merge_at (hasherPtr + 96#64) .full (pref112.drop 96) _ 16
          (by simp [hpref112]) (by simp [toBEBytes_8_length]; omega)]
  refine reaches_eq_frame hm_tail32 (by sep_perm) ?_
  sym_block to 0xe0
  set blkFin := pref112 ++ sha512BitLen128BE (blockLen * 128 + pos)
  have hblkFin_len : blkFin.length = 128 := by simp [blkFin, hpref112]
  have hpair32_tail :
      leBytes128 (word128OfBytesLE (pref112.drop 96 ++ sha512BitLen128BE (blockLen * 128 + pos)) 0) ++
        leBytes128 (word128OfBytesLE (pref112.drop 96 ++ sha512BitLen128BE (blockLen * 128 + pos)) 16) =
      pref112.drop 96 ++ sha512BitLen128BE (blockLen * 128 + pos) := by
    have hl : (pref112.drop 96 ++ sha512BitLen128BE (blockLen * 128 + pos)).length = 32 := by simp [hpref112]
    have hd : ((pref112.drop 96 ++ sha512BitLen128BE (blockLen * 128 + pos)).drop 16).length ≤ 16 := by simp [hl]
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
        List.drop_zero, List.take_of_length_le hd, List.take_append_drop]
  rw [readSlice_pair32 64 (by simp [hpref112]), readSlice_pair32 0 (by simp [hpref112]),
      readSlice_pair32 32 (by simp [hpref112]),
      AtomSep.Pure.readSlice_zero_exact (by simp [sha512BitLen128BE, toBEBytes_8_length] :
        (sha512BitLen128BE (blockLen * 128 + pos)).length = 16),
      hpair32_tail, List.drop_zero]
  refine reaches_eq_frame (merge_4x32 sp
    ((pref112.take 96).take 32) (((pref112.take 96).drop 32).take 32)
    (((pref112.take 96).drop 64).take 32) (pref112.drop 96 ++ sha512BitLen128BE (blockLen * 128 + pos))
    (by simp [hpref112]) (by simp [hpref112]) (by simp [hpref112])
    (by simp [hpref112]) (by omega)) (by sep_perm) ?_
  rw [cat3_32_16_eq hpref112]
  have hcomp := hcompAll (hasherPtr + 128#64) sp .full stPre blkFin 1
  change Reaches onExit _ _ _
  have hst_at : ptsTo (hasherPtr + 128#64) .full (sha512StateBytes stPre) =
      sha512StateAt (hasherPtr + 128#64) .full stPre := rfl
  rw [hst_at]
  sym_call hcomp
  have hsimd1 : Simd8Eq rb_ret rbOrig := simd_ch hcs hsimd
  dsimp only [sha512StateAt]
  rw [chunks128_e2e_one hblkFin_len, List.foldl_cons, List.foldl_nil]
  refine reaches_bupd_frame (ptsTo_demote_eq hasherPtr _ (by simp [hpref112] : (pref112.take 96).length = 96)) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq (hasherPtr + 96#64) _ (by simp [hpref112] :
    (pref112.drop 96 ++ sha512BitLen128BE (blockLen * 128 + pos)).length = 32)) (by sep_perm) ?_
  refine reaches_bupd_frame (ptsTo_demote_eq sp blkFin hblkFin_len) (by sep_perm) ?_
  have hu_h96_merge :
      (ptsToUninit hasherPtr 96 ∗ ptsToUninit (hasherPtr + 96#64) 32) =
      ptsToUninit hasherPtr 128 := (uninit_split_0 hasherPtr 96 32 (by decide)).symm
  refine reaches_eq_frame hu_h96_merge (by sep_perm) ?_
  sym_bind_regs rbCur
  exact Reaches.mono_pre (Entails.of_eq (by dsimp only [rbCur, sp]; sep_perm))
    (scalar_from_hash_from_e4_ok hpl hctx rbOrig rbCur outPtr hasherPtr
      (sha512CompressState stPre blkFin) h208 hsp16 hout_bnd hhash_bnd
      rfl rfl rfl rfl rfl rfl hsimd1)

set_option maxHeartbeats 400000 in
/-- `scalarFromHashSha512Atom` satisfies `scalarFromHashSha512Spec`. -/
theorem scalar_from_hash_sha512_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (_hpl : KeygenCryptoPlacement pl)
    (outPtr hasherPtr : BitVec 64) (rem : List (BitVec 8))
    (st : List.Vector (BitVec 64) 8) (blockLen : Nat)
    {stackNeed : Nat} (_hstack : 4608 ≤ stackNeed := by decide)
    (_hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (_hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64)
    (_hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp)) :
    AbiCallOk onExit (pl.atomAddr scalarFromHashSha512Atom.id) ctx
      (scalarFromHashSha512Spec pl outPtr hasherPtr rem st blockLen stackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded scalarFromHashSha512Atom pl :=
    Entails.trans _hctx (by unfold KeygenCryptoLoadedCtx KeygenCryptoPrimaryCtx; sep_cancel)
  have hctx_c512 : ctx ⊢ Compress512Ctx pl :=
    Entails.trans _hctx (by unfold KeygenCryptoLoadedCtx; sep_cancel)
  have hcompAll : ∀ statePtr blocksPtr dqBlk initState blocksBytes nBlocks,
      AbiCallOk onExit (pl.symAddr compress512Sym) ctx
        (compress512Spec pl statePtr blocksPtr dqBlk initState blocksBytes nBlocks) :=
    fun statePtr blocksPtr dqBlk initState blocksBytes nBlocks =>
      compress512_sym_ok (onExit := onExit) _hpl.compress512 hctx_c512 _hhw_bit _hhwcap
        statePtr blocksPtr dqBlk initState blocksBytes nBlocks
  have hctx_memset : ctx ⊢ CodeAtomLoaded memsetAtom pl :=
    Entails.trans _hctx (by unfold KeygenCryptoLoadedCtx CoinsCodeCtx; sep_cancel)
  have hmemset : AbiCallOk onExit (pl.symAddr "memset") ctx memsetUninitSpec :=
    AbiCallOk.mono_ctx hctx_memset (memset_uninit_sym_ok _hpl.coins.sym_memset)
  have hven_48 : pl.veneerAt scalarFromHashSha512Atom.id 0x0048 = none :=
    _hpl.ven_from_hash_none (off := 0x0048) (by decide)
  have hven_80 : pl.veneerAt scalarFromHashSha512Atom.id 0x0080 = none :=
    _hpl.ven_from_hash_none (off := 0x0080) (by decide)
  refine AbiCallOk.conseq
    (spec := scalarFromHashSha512Spec pl outPtr hasherPtr rem st blockLen 4608)
    _hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [scalarFromHashSha512Spec, Sha512HasherAt, scalarFromSha512State]
  sym_open_inv as ⟨hx0, hx1, hout_bnd, hhash_bnd, hpos128, hblk_lt⟩
  set pos := rem.length with hpos_def
  have hrb0 : rb = { rb with x0 := outPtr, x1 := hasherPtr } := by
    cases rb; dsimp only at hx0 hx1; subst hx0 hx1; rfl
  rw [congrArg regsOwn hrb0]
  sym_stack_alloc 208
  sym_step
  set sp := rb.sp - 208#64
  have hsp_lt := rb.sp.isLt
  have hsp_208 : sp.toNat + 208 ≤ 2 ^ 64 := by dsimp only [sp]; bv_omega
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp only [sp]; bv_omega
  stack_frame split sp [128, 16, 8, 8, 16, 16, 16]
  sym_block to 0x44
  -- Demote hasherPtr + 0x7f (pos byte) and merge with uninit tail; demote blockLen u64 pair
  have hdem_pos : ptsToU8 (hasherPtr + 0x7f#64) .full (BitVec.ofNat 8 pos) ⊢
      |==> ptsToUninit (hasherPtr + 127#64) 1 :=
    ptsTo_demote_eq (hasherPtr + 127#64) [BitVec.ofNat 8 pos] (n := 1) rfl
  have hdem_c0 : ptsToU64 (hasherPtr + 0xc0#64) .full (BitVec.ofNat 64 blockLen) ⊢
      |==> ptsToUninit (hasherPtr + 192#64) 8 :=
    ptsTo_demote_eq (hasherPtr + 192#64) (leBytes64 (BitVec.ofNat 64 blockLen)) (n := 8) rfl
  have hdem_c8 : ptsToU64 (hasherPtr + 0xc8#64) .full (BitVec.ofNat 64 (blockLen / 2 ^ 64)) ⊢
      |==> ptsToUninit (hasherPtr + 200#64) 8 :=
    ptsTo_demote_eq (hasherPtr + 200#64) (leBytes64 (BitVec.ofNat 64 (blockLen / 2 ^ 64))) (n := 8) rfl
  refine reaches_bupd_frame hdem_pos (by sep_perm) ?_
  refine reaches_bupd_frame hdem_c0 (by sep_perm) ?_
  refine reaches_bupd_frame hdem_c8 (by sep_perm) ?_
  have hu_192 : (ptsToUninit (hasherPtr + 192#64) 8 ∗ ptsToUninit (hasherPtr + 200#64) 8) =
      ptsToUninit (hasherPtr + 192#64) 16 :=
    (uninit_split_at hasherPtr 192 8 8 (by decide)).symm
  refine reaches_eq_frame hu_192 (by sep_perm) ?_
  have hu_tail_split :
      (ptsToUninit (hasherPtr + BitVec.ofNat 64 pos) (127 - pos) ∗
       ptsToUninit (hasherPtr + 127#64) 1) =
      (ptsToUninit (hasherPtr + BitVec.ofNat 64 pos) 1 ∗
       ptsToUninit (hasherPtr + BitVec.ofNat 64 (pos + 1)) (127 - pos)) := by
    have ha127 : hasherPtr + 127#64 = hasherPtr + BitVec.ofNat 64 (pos + (127 - pos)) := by
      rw [show pos + (127 - pos) = 127 by omega]
    have h1 := uninit_split_at hasherPtr pos (127 - pos) 1 (by omega)
    have h2 := uninit_split_at hasherPtr pos 1 (127 - pos) (by omega)
    rw [ha127, ← h1, show (127 - pos) + 1 = 1 + (127 - pos) by omega, h2]
  refine reaches_eq_frame hu_tail_split (by sep_perm) ?_
  have hzxPos : (BitVec.ofNat 8 pos).zeroExtend 64 = BitVec.ofNat 64 pos := by
    interval_cases pos <;> decide
  rw [eor127_of_lt128 hpos128, hzxPos]
  sym_step
  have htoNat127 : (BitVec.ofNat 64 (127 - pos)).toNat = 127 - pos := by
    simp [BitVec.toNat_ofNat]; omega
  have hpad_bnd : (hasherPtr + BitVec.ofNat 64 (pos + 1)).toNat + (127 - pos) ≤ 2 ^ 64 := by
    bv_omega
  sep_rw [Entails.of_eq (congrArg (ptsToUninit (hasherPtr + BitVec.ofNat 64 (pos + 1))) htoNat127.symm)]
  sym_call hmemset
  have hsimd1 : Simd8Eq rb_ret rb :=
    simd_ch hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sym_open_inv as ⟨_⟩
  simp only [htoNat127,
    show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 128#64)) = 0x80#8 from rfl]
  set blk1 := rem ++ [0x80#8] ++ List.replicate (127 - pos) 0#8
  have hblk1_len : blk1.length = 128 := by simp [blk1, ← hpos_def]; omega
  have hmerge_pad :
      (ptsTo hasherPtr .full rem ∗
       ptsTo (hasherPtr + BitVec.ofNat 64 pos) .full [0x80#8] ∗
       ptsTo (hasherPtr + BitVec.ofNat 64 (pos + 1)) .full (List.replicate (127 - pos) 0#8)) =
      ptsTo hasherPtr .full blk1 := by
    dsimp only [blk1]
    rw [← sepConj_assoc,
        ptsTo_merge_at hasherPtr .full rem [0x80#8] pos hpos_def.symm (by simp; omega),
        ptsTo_merge_at hasherPtr .full (rem ++ [0x80#8]) _ (pos + 1)
          (by simp [← hpos_def]) (by simp; omega)]
  refine reaches_eq_frame hmerge_pad (by sep_perm) ?_
  sym_step; sym_branch hbr
  · -- Fast path (`pos < 112`): single-block finalization, jumps directly to `+0x98`
    have h112 : pos < 112 := by revert hbr; interval_cases pos <;> decide
    set pref112 := rem ++ [0x80#8] ++ List.replicate (111 - pos) 0#8
    have hpref112_len : pref112.length = 112 := by simp [pref112, ← hpos_def]; omega
    have hblk1_split : blk1 = pref112 ++ List.replicate 16 0#8 := by
      simp only [blk1, pref112, show 127 - pos = (111 - pos) + 16 by omega,
        List.replicate_add, List.append_assoc]
    have hdem16 : ptsTo hasherPtr .full blk1 ⊢
        |==> (ptsTo hasherPtr .full pref112 ∗ ptsToUninit (hasherPtr + 112#64) 16) := by
      rw [hblk1_split, ← ptsTo_merge_at hasherPtr .full pref112 (List.replicate 16 0#8) 112
        hpref112_len (by simp; omega)]
      exact Entails.trans (sepConj_mono Entails.rfl
        (ptsTo_demote_eq (hasherPtr + 112#64) _ (n := 16) (by simp))) (AtomSep.bupd_frame_l _ _)
    refine reaches_bupd_frame hdem16 (by sep_perm) ?_
    have hst_eq : sha512FinalizeState st rem (blockLen * 128 + pos) =
        sha512CompressState st (pref112 ++ sha512BitLen128BE (blockLen * 128 + pos)) := by
      unfold sha512FinalizeState; simp only [← hpos_def, h112, ↓reduceIte, pref112]
    rw [hst_eq]
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_
      (scalar_from_hash_from_98_ok _hpl _hctx hcompAll rb rbCur outPtr hasherPtr
        st pref112 blockLen pos hsp_bound hsp hout_bnd hhash_bnd hpref112_len hpos128 hblk_lt
        rfl rfl rfl hzxPos.symm rfl rfl rfl rfl rfl hsimd1)
    exact Entails.of_eq (by dsimp only [rbCur, FromHashSavedRegs]; sep_perm)
  · -- Slow path (`pos ≥ 112`): compress full padded block, zero `[hasherPtr..hasherPtr+112)`, fall through to `+0x98`
    have h112 : ¬(pos < 112) := by revert hbr; interval_cases pos <;> decide
    have hu_sp0 := uninit_split_0 sp 32 96 (by decide)
    have hu_sp32 := uninit_split_at sp 32 32 64 (by decide)
    have hu_sp64 := uninit_split_at sp 64 32 32 (by decide)
    sep_rw [Entails.of_eq hu_sp0, Entails.of_eq hu_sp32, Entails.of_eq hu_sp64]
    sym_block to 0x80
    rw [readSlice_pair32 64 (by omega), readSlice_pair32 96 (by omega),
        readSlice_pair32 0 (by omega), readSlice_pair32 32 (by omega), List.drop_zero]
    refine reaches_eq_frame (merge_4x32 sp
      (blk1.take 32) ((blk1.drop 32).take 32) ((blk1.drop 64).take 32) ((blk1.drop 96).take 32)
      (by simp [hblk1_len]) (by simp [hblk1_len]) (by simp [hblk1_len]) (by simp [hblk1_len])
      (by omega)) (by sep_perm) ?_
    rw [cat4_32_eq hblk1_len]
    have hcomp1 := compress512_sym_ok (onExit := onExit) _hpl.compress512 hctx_c512 _hhw_bit _hhwcap
      (hasherPtr + 128#64) sp .full st blk1 1
    have hst_at : ptsTo (hasherPtr + 128#64) .full (sha512StateBytes st) =
        sha512StateAt (hasherPtr + 128#64) .full st := rfl
    rw [hst_at]
    sym_call hcomp1
    have hsimd2 : Simd8Eq rb_ret rb := simd_ch hcs hsimd1
    dsimp only [sha512StateAt]
    rw [chunks128_e2e_one hblk1_len, List.foldl_cons, List.foldl_nil]
    refine reaches_bupd_frame (ptsTo_demote_eq sp blk1 hblk1_len) (by sep_perm) ?_
    refine reaches_bupd_frame (ptsTo_demote_eq hasherPtr blk1 hblk1_len) (by sep_perm) ?_
    have hu_z0 := uninit_split_0 hasherPtr 16 112 (by decide)
    have hu_z16 := uninit_split_at hasherPtr 16 32 80 (by decide)
    have hu_z48 := uninit_split_at hasherPtr 48 32 48 (by decide)
    have hu_z80 := uninit_split_at hasherPtr 80 32 16 (by decide)
    sep_rw [Entails.of_eq hu_z0, Entails.of_eq hu_z16, Entails.of_eq hu_z48, Entails.of_eq hu_z80]
    sym_block to 0x98
    have hm_z112 :
        (ptsTo hasherPtr .full (leBytes128 0#128) ∗
         ptsTo (hasherPtr + 16#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
         ptsTo (hasherPtr + 48#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
         ptsTo (hasherPtr + 80#64) .full (leBytes128 0#128 ++ leBytes128 0#128)) =
        ptsTo hasherPtr .full (List.replicate 112 0#8) := by
      rw [← sepConj_assoc, ← sepConj_assoc,
          ptsTo_merge_at hasherPtr .full _ _ 16 rfl (by simp; omega),
          ptsTo_merge_at hasherPtr .full _ _ 48 rfl (by simp; omega),
          ptsTo_merge_at hasherPtr .full _ _ 80 rfl (by simp; omega)]
      rfl
    refine reaches_eq_frame hm_z112 (by sep_perm) ?_
    have hst_eq : sha512FinalizeState st rem (blockLen * 128 + pos) =
        sha512CompressState (sha512CompressState st blk1)
          (List.replicate 112 0#8 ++ sha512BitLen128BE (blockLen * 128 + pos)) := by
      unfold sha512FinalizeState; simp only [← hpos_def, h112, ↓reduceIte, blk1]
    rw [hst_eq]
    sym_bind_regs rbCur
    refine Reaches.mono_pre ?_
      (scalar_from_hash_from_98_ok _hpl _hctx hcompAll rb rbCur outPtr hasherPtr
        (sha512CompressState st blk1) (List.replicate 112 0#8) blockLen pos
        hsp_bound hsp hout_bnd hhash_bnd (List.length_replicate) hpos128 hblk_lt
        rfl rfl rfl hzxPos.symm rfl rfl rfl rfl rfl hsimd2)
    exact Entails.of_eq (by dsimp only [rbCur, FromHashSavedRegs]; sep_perm)

/-- Symbol-addressed `Scalar::from_hash::<sha2::Sha512>` contract (`0-sorry` wrapper). -/
theorem scalar_from_hash_sha512_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {hwcapVal : BitVec 64}
    (hpl : KeygenCryptoPlacement pl)
    (outPtr hasherPtr : BitVec 64) (rem : List (BitVec 8))
    (st : List.Vector (BitVec 64) 8) (blockLen : Nat)
    {stackNeed : Nat} (hstack : 4608 ≤ stackNeed := by decide)
    (hctx : ctx ⊢ KeygenCryptoLoadedCtx pl)
    (hhw_bit : (hwcapVal &&& 0x220000#64) ≠ 0#64)
    (hhwcap : AbiCallOk onExit (pl.symAddr getauxvalHwcapSym) ctx
      (hwcapCalleeSpec hwcapVal 32 emp emp)) :
    AbiCallOk onExit (pl.symAddr scalarFromHashSha512Sym) ctx
      (scalarFromHashSha512Spec pl outPtr hasherPtr rem st blockLen stackNeed) := by
  rw [hpl.sym_scalar_from_hash]
  exact scalar_from_hash_sha512_atom_ok hpl outPtr hasherPtr rem st blockLen hstack hctx hhw_bit hhwcap

end LibsignalBinary.Proofs.Cli.KeygenScalarFromHash
