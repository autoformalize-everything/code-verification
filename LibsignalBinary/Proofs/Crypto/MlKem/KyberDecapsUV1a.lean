/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0b
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base

/-!
# Re-Encrypt `v'` Preparation (`+0xbfd4 .. +0xc5a8`) (`KyberDecapsUV1a`)

Verifies `kyberDecapsNeonAtom` `+0xbfd4 .. +0xc5a8` (`step_decaps_v_prep`): `rHat'` `memcpy` to
`0x38e0`, `e2Poly` copy to `0x8170`, `ctPtr` reload to `x22`, `Decompress_1(m')` (`PolyBounded16
1665`) at `0x6750`, and `[0x930..0xa00)` + `HybridZeroRegs` init (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV1a

open Arm64 (leBytes32 leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac Entails MachineRegs Reaches SepProp StackBelow bupd_frame_r bupd_intro bupd_mono
  bupd_sepConj pers_dup ptsTo ptsTo_append ptsTo_nil ptsTo_uninit_of_full ptsToU128 ptsToUninit
  ptsToUninit_add ptsToUninit_zero regsOwn sepConj_assoc sepConj_elim_right sepConj_emp sepConj_mono)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open CryptoGames.MLKEM (Poly16 byteDecodeRaw decompressCoeff decodeAndDecompress)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX30)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom cst16_off2330Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128 ext_lane16 fin8_cases lane16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdSshl8h simdCmeqZero8h lane16_simdSshl8h simdSshlElem16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (decodeAndDecompress_poly16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Decode1 (byteDecodeRaw_lt_two_pow)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (vec32SlotsFrom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure (hwDecompress1ByteVec hwDecompress1ByteVec_eq_polyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberDecapsNeonAtom zetaAtom uninitSlots ptsToUninit_eq_uninitSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (KyberDecapsRodataCtx cst16_off2330_word128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (polyPairRange polyVecSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (HybridZeroRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (sp_uninit_split forget_ptsTo_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024Placement Kyber1024LoadedCtx kyberCtx_memcpy_uninit_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (step_call26_kyber)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (msgByteWord32)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  roDataAtomLoaded_shiftAtomPl_eq checkSubCodeAtom codeAtomLoaded_subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0 (fin32 kyberE2Spill30Slots kyberE2Spill30Slots_eq_vec32SlotsFrom kyberE2SpillRegion)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsDecrypt0a (decMsgSpillIdx decMsgSpillBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0b (ctx_decNeon spF_off_bnd bind_regs_head enter_dec_subAtom
  exit_dec_subAtom merge_uninit_sp ptsTo_merge4_512)

/-! ## 1. `decMsgSpillBytes` Cell Split, `Decompress_1(m')` Bound `1665`, & Slot Bridges -/

@[expose] def mWord (m' : List (BitVec 8)) (i : Nat) : BitVec 32 :=
  (m'.getD i 0#8).zeroExtend 32

private def spillChunksSep (sp : BitVec 64) : Nat → List (List (BitVec 8)) → SepProp
  | _, [] => AtomSep.emp
  | off, c :: cs =>
    ptsTo (sp + BitVec.ofNat 64 off) .full c ∗ spillChunksSep sp (off + c.length) cs

private theorem ptsTo_flatten_eq_spillChunksSep (sp : BitVec 64) :
    ∀ (off : Nat) (cs : List (List (BitVec 8))),
      cs.flatten.length ≤ 4096 →
      ptsTo (sp + BitVec.ofNat 64 off) .full cs.flatten = spillChunksSep sp off cs
  | off, [], _ => by simp [spillChunksSep, ptsTo_nil]
  | off, c :: cs, hb => by
    simp only [List.flatten_cons] at hb ⊢
    rw [List.length_append] at hb
    rw [ptsTo_append (by omega), BitVec.add_assoc, ← BitVec.ofNat_add,
        ptsTo_flatten_eq_spillChunksSep sp (off + c.length) cs (by omega)]
    rfl

private def mSpillChunksA (m' : List (BitVec 8)) : List (List (BitVec 8)) :=
  let w (i : Nat) := leBytes32 (mWord m' i)
  [w 1 ++ w 0, w 3 ++ w 2, w 4, w 5, w 7 ++ w 6,
   w 8 ++ w 9, w 11 ++ w 10, w 12 ++ w 13, w 14 ++ w 15, w 17 ++ w 16]

private def mSpillChunksB (m' : List (BitVec 8)) : List (List (BitVec 8)) :=
  let w (i : Nat) := leBytes32 (mWord m' i)
  [w 18 ++ w 19, w 21 ++ w 20, w 22 ++ w 23, w 25 ++ w 24,
   w 29, w 26 ++ w 27, w 31 ++ w 30, w 28]

private def mSpillSlotsA (sp : BitVec 64) (m' : List (BitVec 8)) : SepProp :=
  ptsTo sp .full (leBytes32 (mWord m' 1) ++ leBytes32 (mWord m' 0)) ∗
  ptsTo (sp + 0x08#64) .full (leBytes32 (mWord m' 3) ++ leBytes32 (mWord m' 2)) ∗
  ptsTo (sp + 0x10#64) .full (leBytes32 (mWord m' 4)) ∗ ptsTo (sp + 0x14#64) .full (leBytes32 (mWord m' 5)) ∗
  ptsTo (sp + 0x18#64) .full (leBytes32 (mWord m' 7) ++ leBytes32 (mWord m' 6)) ∗
  ptsTo (sp + 0x20#64) .full (leBytes32 (mWord m' 8) ++ leBytes32 (mWord m' 9)) ∗
  ptsTo (sp + 0x28#64) .full (leBytes32 (mWord m' 11) ++ leBytes32 (mWord m' 10)) ∗
  ptsTo (sp + 0x30#64) .full (leBytes32 (mWord m' 12) ++ leBytes32 (mWord m' 13)) ∗
  ptsTo (sp + 0x38#64) .full (leBytes32 (mWord m' 14) ++ leBytes32 (mWord m' 15)) ∗
  ptsTo (sp + 0x40#64) .full (leBytes32 (mWord m' 17) ++ leBytes32 (mWord m' 16))

private def mSpillSlotsB (sp : BitVec 64) (m' : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x48#64) .full (leBytes32 (mWord m' 18) ++ leBytes32 (mWord m' 19)) ∗
  ptsTo (sp + 0x50#64) .full (leBytes32 (mWord m' 21) ++ leBytes32 (mWord m' 20)) ∗
  ptsTo (sp + 0x58#64) .full (leBytes32 (mWord m' 22) ++ leBytes32 (mWord m' 23)) ∗
  ptsTo (sp + 0x60#64) .full (leBytes32 (mWord m' 25) ++ leBytes32 (mWord m' 24)) ∗
  ptsTo (sp + 0x68#64) .full (leBytes32 (mWord m' 29)) ∗
  ptsTo (sp + 0x6c#64) .full (leBytes32 (mWord m' 26) ++ leBytes32 (mWord m' 27)) ∗
  ptsTo (sp + 0x74#64) .full (leBytes32 (mWord m' 31) ++ leBytes32 (mWord m' 30)) ∗
  ptsTo (sp + 0x7c#64) .full (leBytes32 (mWord m' 28))

private theorem ptsTo_decMsgSpillBytes_split (sp : BitVec 64) (m' : List (BitVec 8)) :
    ptsTo sp .full (decMsgSpillBytes m') = (mSpillSlotsA sp m' ∗ mSpillSlotsB sp m') := by
  have hflat : (mSpillChunksA m' ++ mSpillChunksB m').flatten = decMsgSpillBytes m' := by
    simp [mSpillChunksA, mSpillChunksB, decMsgSpillBytes, decMsgSpillIdx, msgByteWord32, mWord, List.append_assoc]
  conv_lhs => rw [show sp = sp + BitVec.ofNat 64 0 from (BitVec.add_zero sp).symm, ← hflat]
  rw [ptsTo_flatten_eq_spillChunksSep sp 0 _ (by rw [hflat]; simp)]
  dsimp only [mSpillChunksA, mSpillChunksB, List.cons_append, List.nil_append, spillChunksSep]
  simp only [AtomSep.Pure.leBytes32_length, List.length_append, Nat.reduceAdd, BitVec.add_zero, sepConj_emp]
  dsimp only [mSpillSlotsA, mSpillSlotsB]; sep_perm

private theorem zext_mWord_trunc16 (m' : List (BitVec 8)) (i : Nat) :
    ((mWord m' i).zeroExtend 64).truncate 16 = (m'.getD i 0#8).zeroExtend 16 := by
  unfold mWord; apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, hk]

private theorem sshl_cst2330_eq (v : BitVec 128) :
    simdSshl8h v 0xfff9fffafffbfffcfffdfffe00ff0000#128 =
      simdSshl8h v 0xfff9fffafffbfffcfffdfffeffff0000#128 := by
  apply ext_lane16; intro j; rw [lane16_simdSshl8h, lane16_simdSshl8h]
  have hj : (lane16 0xfff9fffafffbfffcfffdfffe00ff0000#128 j).truncate 8 =
      (lane16 0xfff9fffafffbfffcfffdfffeffff0000#128 j).truncate 8 := by induction j using fin8_cases <;> decide
  unfold simdSshlElem16; rw [hj]

private theorem hd1_eq (b : BitVec 8) :
    dup8x16 0x0681#16 &&& ~~~simdCmeqZero8h (simdSshl8h (dup8x16 (b.zeroExtend 16))
      0xfff9fffafffbfffcfffdfffeffff0000#128 &&& 0x00010001000100010001000100010001#128) =
    hwDecompress1ByteVec b := by
  rw [show (0x00010001000100010001000100010001#128 : BitVec 128) = dup8x16 1#16 from rfl]; rfl

private theorem decodeAndDecompress1_poly16_spec (m' : List (BitVec 8)) :
    let out : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
    PolyBounded16 1665 out ∧ PolyRepresents out (decodeAndDecompress 1 m') := by
  dsimp only
  have hrep := (decodeAndDecompress_poly16_spec m' (Or.inl rfl)
    (fun i hi => byteDecodeRaw_lt_two_pow 1 (by decide) m' i hi)).2
  have hsize_dec : (decodeAndDecompress 1 m').size = 256 := by simp [decodeAndDecompress, byteDecodeRaw]
  refine ⟨⟨hrep.1, fun i hi => ?_⟩, hrep⟩
  have hy := byteDecodeRaw_lt_two_pow 1 (by decide) m' i hi
  have hc : (decodeAndDecompress 1 m').getD i 0 ≤ 1665 := by
    rw [show (decodeAndDecompress 1 m').getD i 0 = decompressCoeff 1 ((byteDecodeRaw 1 m').getD i 0) by
      simp [decodeAndDecompress, byteDecodeRaw, Array.getD, hi]]
    rcases (show (byteDecodeRaw 1 m').getD i 0 = 0 ∨ (byteDecodeRaw 1 m').getD i 0 = 1 by omega) with h | h <;> rw [h] <;> decide
  rw [show ((decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c).getD i 0#16 =
      BitVec.ofNat 16 ((decodeAndDecompress 1 m').getD i 0) by simp [Array.getD, hsize_dec, hi],
      BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem vec32SlotsFrom_add (base : BitVec 64) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) (s a b : Nat) :
    vec32SlotsFrom base dq vecs s (a + b) =
      (vec32SlotsFrom base dq vecs s a ∗ vec32SlotsFrom base dq vecs (s + a) b) := by
  induction a generalizing s with
  | zero => simp [vec32SlotsFrom]
  | succ k ih =>
    rw [show k + 1 + b = (k + b) + 1 by omega]
    dsimp only [vec32SlotsFrom]
    rw [show s + (k + 1) = (s + 1) + k by omega, ih (s + 1), sepConj_assoc]

private theorem vec32SlotsFrom_eq_polyVecSlots (base : BitVec 64) (dq : Dfrac) (p : Poly16) :
    vec32SlotsFrom base dq (PolyVec128 p) 0 32 = polyVecSlots base dq p := by
  dsimp only [vec32SlotsFrom, polyVecSlots, polyPairRange, ptsToU128,
    Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod]

private theorem kyberE2Spill30Slots_eq (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) :
    kyberE2Spill30Slots sp vecs = vec32SlotsFrom (sp + 0x640#64) .full vecs 0 30 :=
  kyberE2Spill30Slots_eq_vec32SlotsFrom sp vecs

private theorem vec32SlotsFrom_bupd_uninit (base : BitVec 64) (vecs : Fin 32 → BitVec 128) :
    ∀ (s k : Nat), 16 * k ≤ 4096 →
      vec32SlotsFrom base .full vecs s k ⊢
        |==> ptsToUninit (base + BitVec.ofNat 64 (16 * s)) (16 * k)
  | s, 0, _ => by
    dsimp only [vec32SlotsFrom, Nat.mul_zero]
    rw [ptsToUninit_zero]; exact bupd_intro _
  | s, k + 1, hb => by
    dsimp only [vec32SlotsFrom]
    have h1 : ptsTo (base + BitVec.ofNat 64 (16 * s)) .full
        (leBytes128 (vecs ⟨s % 32, Nat.mod_lt _ (by decide)⟩)) ⊢
        |==> ptsToUninit (base + BitVec.ofNat 64 (16 * s)) 16 := by
      have hl : (leBytes128 (vecs ⟨s % 32, Nat.mod_lt _ (by decide)⟩)).length = 16 := by simp
      rw [← hl]; exact ptsTo_uninit_of_full _ _
    have h2 := vec32SlotsFrom_bupd_uninit base vecs (s + 1) k (by omega)
    refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
    rw [show 16 * (k + 1) = 16 + 16 * k by omega, ptsToUninit_add (by omega),
        BitVec.add_assoc, ← BitVec.ofNat_add, show 16 * s + 16 = 16 * (s + 1) by omega]
    exact .rfl

private theorem kyberE2SpillRegion_demote {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {vecs : Fin 32 → BitVec 128} {R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit (sp + 0x640#64) 0x220 ∗ R) post) :
    Reaches onExit pc (kyberE2SpillRegion sp vecs ∗ R) post := by
  dsimp only [kyberE2SpillRegion]
  rw [kyberE2Spill30Slots_eq]
  have h30 : vec32SlotsFrom (sp + 0x640#64) .full vecs 0 30 ⊢
      |==> ptsToUninit (sp + 0x640#64) 0x1e0 := by
    simpa [BitVec.add_zero] using vec32SlotsFrom_bupd_uninit (sp + 0x640#64) vecs 0 30 (by decide)
  let tail4 : SepProp :=
    ptsToUninit (sp + 0x820#64) 16 ∗ ptsTo (sp + 0x830#64) .full (leBytes128 (vecs (fin32 30 1 rfl))) ∗
    ptsToUninit (sp + 0x840#64) 16 ∗ ptsTo (sp + 0x850#64) .full (leBytes128 (vecs (fin32 31 0 rfl)))
  refine Reaches.bupd_left
    (Q := ptsToUninit (sp + 0x640#64) 0x1e0 ∗ (tail4 ∗ R))
    (by
      change (vec32SlotsFrom (sp + 0x640#64) .full vecs 0 30 ∗ tail4) ∗ R ⊢ _
      rw [sepConj_assoc]
      exact Entails.trans (sepConj_mono h30 (.refl _)) (bupd_frame_r _ _)) ?_
  dsimp only [tail4]
  refine forget_ptsTo_at (addr := sp + 0x830#64) (bs := leBytes128 (vecs (fin32 30 1 rfl))) ?_
  refine forget_ptsTo_at (addr := sp + 0x850#64) (bs := leBytes128 (vecs (fin32 31 0 rfl))) ?_
  simp only [AtomSep.Pure.leBytes128_length]
  refine merge_uninit_sp sp 0x840 16 16 0x850 32 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x830 16 32 0x840 48 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x820 16 48 0x830 64 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x640 0x1e0 64 0x820 0x220 rfl rfl (by decide) ?_
  exact Reaches.mono_pre (Entails.of_eq (by sep_perm)) hcont

private def zeroSlots16 (sp : BitVec 64) (off : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 => ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 0#128) ∗
              zeroSlots16 sp (off + 16) n

private theorem leBytes128_zero_eq : leBytes128 0#128 = List.replicate 16 0#8 := by decide

private theorem zeroSlots16_eq_ptsTo_replicate (sp : BitVec 64) (off n : Nat)
    (hbnd : 16 * n ≤ 4096 := by decide) :
    zeroSlots16 sp off n =
      ptsTo (sp + BitVec.ofNat 64 off) .full (List.replicate (16 * n) 0#8) := by
  induction n generalizing off with
  | zero => simp [zeroSlots16, ptsTo_nil]
  | succ k ih =>
    dsimp only [zeroSlots16]
    rw [leBytes128_zero_eq, ih (off + 16) (by omega),
        show 16 * (k + 1) = 16 + 16 * k by omega, List.replicate_add,
        ptsTo_append (by simp; omega), List.length_replicate, BitVec.add_assoc, ← BitVec.ofNat_add]

/-! ## 2. Sub-Atoms (`+0xbfd4 .. +0xc5a8`) -/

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

private def winVPrep : List (BitVec 8) :=
  kyber_slice_bytes% kyberDecapsNeonAtom 0xbfd4 0x05d4

private theorem winVPrep_eq :
    winVPrep = (kyberDecapsNeonAtom.bytes.drop 0xbfd4).take 0x05d4 :=
  fast_slice_eq rfl rfl

private theorem winVPrep_len : winVPrep.length = 0x05d4 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem vPrep_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0xbfd4 ≤ start := by decide)
    (hbnd : start - 0xbfd4 + len ≤ 0x05d4 := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0xbfd4) winVPrep)).isSome = true := by rfl) :
    sub = (kyberDecapsNeonAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := winVPrep) (start := start - 0xbfd4) (len := len) hlen hm
  rw [winVPrep_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0xbfd4 + (start - 0xbfd4) = start by omega] at hsub
  exact hsub

private theorem vPrep_call26_word {off : Nat}
    (hge : 0xbfd4 ≤ off := by decide)
    (hbnd : off - 0xbfd4 + 4 ≤ 0x05d4 := by decide)
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off - 0xbfd4) winVPrep) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    Arm64.word32OfBytesLE kyberDecapsNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  have htake := vPrep_slice_eq (sub := (winVPrep.drop (off - 0xbfd4)).take 4) (start := off) (len := 4)
    hge hbnd
    (by rw [AtomSep.Process.fastLenBytes_eq_length, List.length_take, List.length_drop, winVPrep_len]; omega)
    (by
      rw [AtomSep.Process.fastDropBytes_eq_drop]
      have hpre := AtomSep.Process.fastMatchBytes_of_prefix
        ((winVPrep.drop (off - 0xbfd4)).take 4) ((winVPrep.drop (off - 0xbfd4)).drop 4)
      rw [List.take_append_drop] at hpre
      rw [hpre]; rfl)
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      Arm64.word32OfBytesLE xs k = Arm64.word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [Arm64.word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw kyberDecapsNeonAtom.bytes off, ← htake]
  rw [AtomSep.Process.fastDropBytes_eq_drop] at h
  have hhead : Arm64.word32OfBytesLE ((winVPrep.drop (off - 0xbfd4)).take 4) 0 =
      AtomSep.ObjLink.headWord4 (winVPrep.drop (off - 0xbfd4)) := by
    have hlen4 : 4 ≤ (winVPrep.drop (off - 0xbfd4)).length := by rw [List.length_drop, winVPrep_len]; omega
    rcases hd : winVPrep.drop (off - 0xbfd4) with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
    · simp [hd] at hlen4
    · simp [hd] at hlen4
    · simp [hd] at hlen4
    · simp [hd] at hlen4
    · rfl
  rw [hhead]; exact h

private def vRCopyBytes : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0xbfd4 0x1c

private def vPrepAAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5661 }
    align := 4
    bytes := kyber_slice_bytes% kyberDecapsNeonAtom 0xbff4 0x02a8
    relocs := slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom 0xbff4 0x02a8 }

private theorem vPrepAAtom_ok :
    checkSubCodeAtom kyberDecapsNeonAtom vPrepAAtom 0xbff4 = true := by decide +kernel

private theorem ctx_vPrepA (pl : LinkPlacement) :
    let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id vPrepAAtom.id 0xbff4
    Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded vPrepAAtom plSub ∗ RODataAtomLoaded cst16_off2330Atom plSub := by
  intro plSub
  have hc : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded vPrepAAtom plSub :=
    (ctx_decNeon pl).trans (codeAtomLoaded_subAtom vPrepAAtom_ok)
  have hro0 : Kyber1024LoadedCtx pl ⊢ KyberDecapsRodataCtx pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  have hro : KyberDecapsRodataCtx pl ⊢ RODataAtomLoaded cst16_off2330Atom plSub := by
    dsimp only [KyberDecapsRodataCtx, plSub]
    rw [roDataAtomLoaded_shiftAtomPl_eq]
    sep_cancel
  conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
  exact sepConj_mono hc (hro0.trans hro)

private def vPrepBAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5662 }
    align := 4
    bytes := kyber_slice_bytes% kyberDecapsNeonAtom 0xc29c 0x01c4
    relocs := slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom 0xc29c 0x01c4 }

private theorem vPrepBAtom_ok :
    checkSubCodeAtom kyberDecapsNeonAtom vPrepBAtom 0xc29c = true := by decide +kernel

private def vPrepCBytes : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0xc460 0x0148

/-! ## 3. Three-Stage Symbolic Execution (`+0xbff4 .. +0xc5a8`) -/

private theorem drop_ro_anywhere {A P Q : SepProp} (heq : P = A ∗ Q) : P ⊢ Q :=
  heq ▸ sepConj_elim_right A Q

section VPrepStages
attribute [local irreducible]
  Kyber1024LoadedCtx PolyVec128 decodeAndDecompress hwDecompress1ByteVec mWord

private theorem step_v_prep_partA {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {spF ctPtr : BitVec 64} (e2 : Poly16) (m' : List (BitVec 8))
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rb0.sp = spF) (hm' : m'.length = 32)
    (hcont : ∀ rbM : MachineRegs,
      let mPoly16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
      rbM.sp = spF → rbM.x8 = 0#64 → rbM.x11 = 0x0d01#64 → rbM.x12 = spF + 0x7770#64 →
      rbM.x19 = rb0.x19 → rbM.x20 = rb0.x20 → rbM.x22 = ctPtr → rbM.x29 = rb0.x29 →
      rbM.simd.v0 = 0x00010001000100010001000100010001#128 →
      rbM.simd.v1 = 0xfff9fffafffbfffcfffdfffe00ff0000#128 →
      rbM.simd.v2 = dup8x16 0x0681#16 →
      rbM.simd.v18 = PolyVec128 mPoly16 ⟨12, by decide⟩ →
      rbM.simd.v6 = PolyVec128 mPoly16 ⟨13, by decide⟩ →
      rbM.simd.v16 = simdSshl8h (dup8x16 ((m'.getD 14 0#8).zeroExtend 16))
        0xfff9fffafffbfffcfffdfffeffff0000#128 →
      rbM.simd.v7 = simdSshl8h (dup8x16 ((m'.getD 15 0#8).zeroExtend 16))
        0xfff9fffafffbfffcfffdfffeffff0000#128 →
      rbM.simd.v19 = dup8x16 ((m'.getD 16 0#8).zeroExtend 16) →
      rbM.simd.v4 = dup8x16 ((m'.getD 17 0#8).zeroExtend 16) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc29c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbM ∗
          mSpillSlotsA spF m' ∗ ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
          vec32SlotsFrom (spF + 0x640#64) .full (PolyVec128 e2) 0 30 ∗
          ptsTo (spF + 0x830#64) .full (leBytes128 (PolyVec128 e2 ⟨30, by decide⟩)) ∗
          vec32SlotsFrom (spF + 0x6750#64) .full (PolyVec128 mPoly16) 0 12 ∗
          vec32SlotsFrom (spF + 0x8170#64) .full (PolyVec128 e2) 0 31 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbff4#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb0 ∗
        mSpillSlotsA spF m' ∗ ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
        vec32SlotsFrom (spF + 0x640#64) .full (PolyVec128 e2) 0 30 ∗
        ptsTo (spF + 0x830#64) .full (leBytes128 (PolyVec128 e2 ⟨30, by decide⟩)) ∗
        ptsToUninit (spF + 0x6750#64) 0xc0 ∗
        ptsToUninit (spF + 0x8170#64) 0x1f0 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id vPrepAAtom.id 0xbff4
  have hpc_in : pl.atomAddr kyberDecapsNeonAtom.id + 0xbff4#64 =
      plSub.atomAddr vPrepAAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in, ptsToUninit_eq_uninitSlots spF 0x6750 16 12 (by decide),
      ptsToUninit_eq_uninitSlots spF 0x8170 16 31 (by decide),
      show rb0 = { rb0 with sp := spF } by cases rb0; dsimp only at hrsp; subst hrsp; rfl]
  refine Reaches.mono_pre
    (AtomSep.extract_pers ((by sep_cancel : _ ⊢ Kyber1024LoadedCtx pl).trans (ctx_vPrepA pl))) ?_
  dsimp only [mSpillSlotsA, vec32SlotsFrom, uninitSlots, Nat.reduceAdd, Nat.reduceMul,
    Nat.reduceMod, BitVec.ofNat_eq_ofNat]
  simp only [sepConj_emp, BitVec.add_zero, sepConj_assoc]
  decaps_fast_steps to 0x02a8
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd,
    zext_mWord_trunc16, cst16_off2330_word128, sshl_cst2330_eq, hd1_eq]
  have hmVec : ∀ (k : Nat) (hk : k < 32),
      hwDecompress1ByteVec (m'.getD k 0#8) =
        PolyVec128 ((decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c) ⟨k, hk⟩ :=
    fun k hk => hwDecompress1ByteVec_eq_polyVec128 hm' ⟨k, hk⟩
  refine bind_regs_code fun rbM hrbM => ?_
  have hpc_out : plSub.atomAddr vPrepAAtom.id + 0x2a8#64 =
      pl.atomAddr kyberDecapsNeonAtom.id + 0xc29c#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc_out]
  refine Reaches.mono_pre (sepConj_elim_right (CodeAtomLoaded vPrepAAtom plSub) _) ?_
  refine Reaches.mono_pre (drop_ro_anywhere (A := RODataAtomLoaded cst16_off2330Atom plSub) ?_)
    (hcont rbM
      (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl)
      (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl)
      (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl)
      (by subst hrbM; exact hmVec 12 (by decide))
      (by subst hrbM; exact hmVec 13 (by decide))
      (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl) (by subst hrbM; rfl))
  dsimp only [mSpillSlotsA, vec32SlotsFrom, Nat.reduceMul, Nat.reduceMod]
  simp only [sepConj_emp, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add,
    hmVec 0 (by decide), hmVec 1 (by decide), hmVec 2 (by decide), hmVec 3 (by decide),
    hmVec 4 (by decide), hmVec 5 (by decide), hmVec 6 (by decide), hmVec 7 (by decide),
    hmVec 8 (by decide), hmVec 9 (by decide), hmVec 10 (by decide), hmVec 11 (by decide)]
  sep_perm

private theorem step_v_prep_partB {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbM : MachineRegs) {spF : BitVec 64} (e2 : Poly16) (m' : List (BitVec 8))
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rbM.sp = spF) (hm' : m'.length = 32)
    (hv0 : rbM.simd.v0 = 0x00010001000100010001000100010001#128)
    (hv1 : rbM.simd.v1 = 0xfff9fffafffbfffcfffdfffe00ff0000#128)
    (hv2 : rbM.simd.v2 = dup8x16 0x0681#16)
    (hv18 : rbM.simd.v18 = PolyVec128 ((decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c) ⟨12, by decide⟩)
    (hv6 : rbM.simd.v6 = PolyVec128 ((decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c) ⟨13, by decide⟩)
    (hv16 : rbM.simd.v16 = simdSshl8h (dup8x16 ((m'.getD 14 0#8).zeroExtend 16))
      0xfff9fffafffbfffcfffdfffeffff0000#128)
    (hv7 : rbM.simd.v7 = simdSshl8h (dup8x16 ((m'.getD 15 0#8).zeroExtend 16))
      0xfff9fffafffbfffcfffdfffeffff0000#128)
    (hv19 : rbM.simd.v19 = dup8x16 ((m'.getD 16 0#8).zeroExtend 16))
    (hv4 : rbM.simd.v4 = dup8x16 ((m'.getD 17 0#8).zeroExtend 16))
    (hcont : ∀ rbB : MachineRegs,
      let mPoly16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
      rbB.sp = spF → rbB.x8 = rbM.x8 → rbB.x9 = pl.atomAddr zetaAtom.id + 134#64 →
      rbB.x10 = 0xf301#64 → rbB.x11 = rbM.x11 → rbB.x12 = rbM.x12 →
      rbB.x19 = rbM.x19 → rbB.x20 = rbM.x20 → rbB.x22 = rbM.x22 → rbB.x29 = rbM.x29 →
      rbB.simd.v3 = PolyVec128 mPoly16 ⟨28, by decide⟩ →
      rbB.simd.v4 = PolyVec128 mPoly16 ⟨29, by decide⟩ →
      rbB.simd.v1 = PolyVec128 mPoly16 ⟨30, by decide⟩ →
      rbB.simd.v2 = PolyVec128 mPoly16 ⟨31, by decide⟩ →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc460#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbB ∗
          mSpillSlotsB spF m' ∗
          ptsTo (spF + 0x850#64) .full (leBytes128 (PolyVec128 e2 ⟨31, by decide⟩)) ∗
          vec32SlotsFrom (spF + 0x6750#64) .full (PolyVec128 mPoly16) 12 16 ∗
          vec32SlotsFrom (spF + 0x8170#64) .full (PolyVec128 e2) 31 1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc29c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rbM ∗ mSpillSlotsB spF m' ∗
        ptsTo (spF + 0x850#64) .full (leBytes128 (PolyVec128 e2 ⟨31, by decide⟩)) ∗
        ptsToUninit (spF + 0x6810#64) 0x100 ∗ ptsToUninit (spF + 0x8360#64) 0x10 ∗ R) post := by
  let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id vPrepBAtom.id 0xc29c
  have hpc_in : pl.atomAddr kyberDecapsNeonAtom.id + 0xc29c#64 =
      plSub.atomAddr vPrepBAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in, ptsToUninit_eq_uninitSlots spF 0x6810 16 16 (by decide),
      ptsToUninit_eq_uninitSlots spF 0x8360 16 1 (by decide),
      show rbM = { rbM with
        sp := spF,
        simd := { rbM.simd with
          v0 := 0x00010001000100010001000100010001#128,
          v1 := 0xfff9fffafffbfffcfffdfffe00ff0000#128,
          v2 := dup8x16 0x0681#16,
          v4 := dup8x16 ((m'.getD 17 0#8).zeroExtend 16),
          v6 := PolyVec128 ((decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c) ⟨13, by decide⟩,
          v7 := simdSshl8h (dup8x16 ((m'.getD 15 0#8).zeroExtend 16))
            0xfff9fffafffbfffcfffdfffeffff0000#128,
          v16 := simdSshl8h (dup8x16 ((m'.getD 14 0#8).zeroExtend 16))
            0xfff9fffafffbfffcfffdfffeffff0000#128,
          v18 := PolyVec128 ((decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c) ⟨12, by decide⟩,
          v19 := dup8x16 ((m'.getD 16 0#8).zeroExtend 16) } }
      by
        rcases rbM with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsp, _, _, sr⟩
        cases sr; dsimp only at *; subst hrsp hv0 hv1 hv2 hv4 hv6 hv7 hv16 hv18 hv19; rfl]
  refine Reaches.mono_pre
    (AtomSep.extract_pers ((by sep_cancel : _ ⊢ Kyber1024LoadedCtx pl).trans
      ((ctx_decNeon pl).trans (codeAtomLoaded_subAtom vPrepBAtom_ok)))) ?_
  dsimp only [mSpillSlotsB, uninitSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  simp only [sepConj_emp, sepConj_assoc]
  decaps_fast_steps to 0x01c4
  simp only [zext_mWord_trunc16, sshl_cst2330_eq, hd1_eq]
  have hmVec : ∀ (k : Nat) (hk : k < 32),
      hwDecompress1ByteVec (m'.getD k 0#8) =
        PolyVec128 ((decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c) ⟨k, hk⟩ :=
    fun k hk => hwDecompress1ByteVec_eq_polyVec128 hm' ⟨k, hk⟩
  refine bind_regs_code fun rbB hrbB => ?_
  have hpc_out : plSub.atomAddr vPrepBAtom.id + 0x1c4#64 =
      pl.atomAddr kyberDecapsNeonAtom.id + 0xc460#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  have hx9_out : rbB.x9 = pl.atomAddr zetaAtom.id + 134#64 := by
    have hres : plSub.atomAddr zetaAtom.id = pl.atomAddr zetaAtom.id :=
      shiftAtomPl_atomAddr_ne pl kyberDecapsNeonAtom.id vPrepBAtom.id zetaAtom.id 0xc29c
    dsimp only [zetaAtom, lanon_20fd3809e27370e8d94213001821c248_0Atom] at hres
    subst hrbB; dsimp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    rw [BitVec.add_zero, hres]; rfl
  rw [hpc_out]
  refine Reaches.mono_pre (sepConj_elim_right (CodeAtomLoaded vPrepBAtom plSub) _) ?_
  refine Reaches.mono_pre ?_
    (hcont rbB
      (by subst hrbB; rfl) (by subst hrbB; rfl) hx9_out (by subst hrbB; rfl)
      (by subst hrbB; rfl) (by subst hrbB; rfl) (by subst hrbB; rfl) (by subst hrbB; rfl)
      (by subst hrbB; rfl) (by subst hrbB; rfl)
      (by subst hrbB; exact hmVec 28 (by decide))
      (by subst hrbB; exact hmVec 29 (by decide))
      (by subst hrbB; exact hmVec 30 (by decide))
      (by subst hrbB; exact hmVec 31 (by decide)))
  dsimp only [mSpillSlotsB, vec32SlotsFrom, Nat.reduceMul, Nat.reduceMod]
  simp only [sepConj_emp, BitVec.add_assoc, ← BitVec.ofNat_add,
    hmVec 14 (by decide), hmVec 15 (by decide), hmVec 16 (by decide), hmVec 17 (by decide),
    hmVec 18 (by decide), hmVec 19 (by decide), hmVec 20 (by decide), hmVec 21 (by decide),
    hmVec 22 (by decide), hmVec 23 (by decide), hmVec 24 (by decide), hmVec 25 (by decide),
    hmVec 26 (by decide), hmVec 27 (by decide)]
  exact Entails.of_eq (by sep_perm)

private theorem step_v_prep_partC {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbB : MachineRegs) {spF : BitVec 64} (mPoly16 : Poly16)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hrsp : rbB.sp = spF)
    (hv3 : rbB.simd.v3 = PolyVec128 mPoly16 ⟨28, by decide⟩)
    (hv4 : rbB.simd.v4 = PolyVec128 mPoly16 ⟨29, by decide⟩)
    (hv1 : rbB.simd.v1 = PolyVec128 mPoly16 ⟨30, by decide⟩)
    (hv2 : rbB.simd.v2 = PolyVec128 mPoly16 ⟨31, by decide⟩)
    (hcont : ∀ rbOut : MachineRegs,
      rbOut.sp = spF → rbOut.x8 = rbB.x8 → rbOut.x9 = rbB.x9 →
      rbOut.x10 = rbB.x10 → rbOut.x11 = rbB.x11 → rbOut.x12 = rbB.x12 →
      rbOut.x19 = rbB.x19 → rbOut.x20 = rbB.x20 → rbOut.x22 = rbB.x22 → rbOut.x29 = rbB.x29 →
      rbOut.simd.v0 = 0#128 → HybridZeroRegs rbOut →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc5a8#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗
          vec32SlotsFrom (spF + 0x6750#64) .full (PolyVec128 mPoly16) 28 4 ∗
          ptsTo (spF + 0x930#64) .full (List.replicate 208 0#8) ∗
          ptsToUninit (spF + 0x6f50#64) 512 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc460#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rbB ∗ ptsToUninit (spF + 0x6910#64) 0x40 ∗
        ptsToUninit (spF + 0x930#64) 0xd0 ∗ ptsToUninit (spF + 0x6f50#64) 0x200 ∗ R) post := by
  rw [ptsToUninit_eq_uninitSlots spF 0x6910 16 4 (by decide),
      ptsToUninit_eq_uninitSlots spF 0x930 16 13 (by decide),
      ptsToUninit_eq_uninitSlots spF 0x6f50 16 32 (by decide),
      show rbB = { rbB with
        sp := spF,
        simd := { rbB.simd with
          v1 := PolyVec128 mPoly16 ⟨30, by decide⟩,
          v2 := PolyVec128 mPoly16 ⟨31, by decide⟩,
          v3 := PolyVec128 mPoly16 ⟨28, by decide⟩,
          v4 := PolyVec128 mPoly16 ⟨29, by decide⟩ } }
      by
        rcases rbB with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rsp, _, _, sr⟩
        cases sr; dsimp only at *; subst hrsp hv1 hv2 hv3 hv4; rfl]
  dsimp only [uninitSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  simp only [sepConj_emp, sepConj_assoc]
  refine enter_dec_subAtom 5663 0xc460 0x148 vPrepCBytes (hbs := vPrep_slice_eq) ?_
  decaps_fast_steps to 0x148
  refine exit_dec_subAtom 5663 0xc460 0x148 0xc5a8 vPrepCBytes rfl ?_
  have hz13 := zeroSlots16_eq_ptsTo_replicate spF 0x930 13
  have hz32 := zeroSlots16_eq_ptsTo_replicate spF 0x6f50 32
  dsimp only [zeroSlots16, Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hz13 hz32
  simp only [sepConj_emp] at hz13 hz32
  refine bind_regs_head fun rbOut hrbOut => ?_
  refine Reaches.mono_pre
    (P' := ptsTo (spF + 0x6f50#64) .full (List.replicate 512 0#8) ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗
        vec32SlotsFrom (spF + 0x6750#64) .full (PolyVec128 mPoly16) 28 4 ∗
        ptsTo (spF + 0x930#64) .full (List.replicate 208 0#8) ∗ R))
    (by
      rw [← hz13, ← hz32]
      dsimp only [vec32SlotsFrom, Nat.reduceMul, Nat.reduceMod]
      simp only [sepConj_emp, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact Entails.of_eq (by sep_perm)) ?_
  refine forget_ptsTo_at (addr := spF + 0x6f50#64) (bs := List.replicate 512 0#8) ?_
  rw [List.length_replicate]
  have hzRegs : HybridZeroRegs rbOut := by
    subst hrbOut; unfold HybridZeroRegs; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (hcont rbOut
      (by subst hrbOut; rfl) (by subst hrbOut; rfl) (by subst hrbOut; rfl)
      (by subst hrbOut; rfl) (by subst hrbOut; rfl) (by subst hrbOut; rfl)
      (by subst hrbOut; rfl) (by subst hrbOut; rfl) (by subst hrbOut; rfl)
      (by subst hrbOut; rfl) (by subst hrbOut; rfl) hzRegs)

private theorem step_v_rcopy_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hrb_sp : rb.sp = spF) (hx19 : rb.x19 = spF + 0x30c0#64) (hx29 : rb.x29 = spF + 0x8830#64)
    (hcont : ∀ rbC : MachineRegs,
      rbC.sp = spF → rbC.x0 = spF + 0x38e0#64 → rbC.x1 = spF + 0x6750#64 → rbC.x2 = 0x800#64 →
      rbC.x19 = spF + 0x30c0#64 → rbC.x20 = spF + 0x38e0#64 → rbC.x29 = spF + 0x8830#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbff0#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbC ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbfd4#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  rw [show rb = { rb with sp := spF, x19 := spF + 0x30c0#64, x29 := spF + 0x8830#64 }
      by cases rb; dsimp only at hrb_sp hx19 hx29; subst hrb_sp hx19 hx29; rfl]
  refine enter_dec_subAtom 5660 0xbfd4 0x1c vRCopyBytes (hbs := vPrep_slice_eq) ?_; ntt768_chunk_steps to 0x1c
  refine exit_dec_subAtom 5660 0xbfd4 0x1c 0xbff0 vRCopyBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_head fun rbC hrbC => ?_
  exact Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (hcont rbC (by subst hrbC; rfl) (by subst hrbC; rfl) (by subst hrbC; rfl)
      (by subst hrbC; rfl) (by subst hrbC; rfl) (by subst hrbC; rfl) (by subst hrbC; rfl))

end VPrepStages

/-! ## 4. Full `step_decaps_v_prep` (`+0xbfd4 .. +0xc5a8`) -/

section VPrepTop
attribute [local irreducible]
  BitVec.add leBytes64 leBytes128
  Kyber1024LoadedCtx PolyVec128 decodeAndDecompress vec32SlotsFrom polyVecSlots
  mSpillSlotsA mSpillSlotsB

/-- Steps `kyberDecapsNeonAtom` `+0xbfd4 .. +0xc5a8`: copies `rHat'[0..3]` to `[0x38e0..0x40e0)`,
    copies `e2Poly` to `[0x8170..0x8370)`, decompresses `m'` to `mPoly16` at `[0x6750..0x6950)`,
    reloads `x22 = ctPtr`, and initializes `[0x930..0xa00)` + `HybridZeroRegs` for `dot_dec_v`. -/
theorem step_decaps_v_prep {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (rb : MachineRegs) {spF ctPtr : BitVec 64}
    {rHat0Bs rHat1Bs rHat2Bs rHat3Bs m' : List (BitVec 8)} {e2Poly : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hrb_sp : rb.sp = spF) (hx19 : rb.x19 = spF + 0x30c0#64) (hx29 : rb.x29 = spF + 0x8830#64)
    (hr0 : rHat0Bs.length = 512) (hr1 : rHat1Bs.length = 512)
    (hr2 : rHat2Bs.length = 512) (hr3 : rHat3Bs.length = 512)
    (hm' : m'.length = 32)
    (hcont : ∀ rbOut : MachineRegs,
      let mPoly16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
      PolyBounded16 1665 mPoly16 →
      PolyRepresents mPoly16 (decodeAndDecompress 1 m') →
      rbOut.sp = spF → rbOut.x8 = 0#64 → rbOut.x9 = pl.atomAddr zetaAtom.id + 134#64 →
      rbOut.x10 = 0xf301#64 → rbOut.x11 = 0x0d01#64 → rbOut.x12 = spF + 0x7770#64 →
      rbOut.x19 = spF + 0x30c0#64 → rbOut.x20 = spF + 0x38e0#64 →
      rbOut.x22 = ctPtr → rbOut.x29 = spF + 0x8830#64 →
      rbOut.simd.v0 = 0#128 → HybridZeroRegs rbOut →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xc5a8#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsToUninit spF 0x80 ∗ ptsToUninit (spF + 0x88#64) 8 ∗
          ptsToUninit (spF + 0x640#64) 0x220 ∗
          ptsTo (spF + 0x930#64) .full (List.replicate 208 0#8) ∗
          ptsTo (spF + 0x38e0#64) .full rHat0Bs ∗ ptsTo (spF + 0x3ae0#64) .full rHat1Bs ∗
          ptsTo (spF + 0x3ce0#64) .full rHat2Bs ∗ ptsTo (spF + 0x3ee0#64) .full rHat3Bs ∗
          polyVecSlots (spF + 0x6750#64) .full mPoly16 ∗
          ptsToUninit (spF + 0x6950#64) 0x600 ∗
          ptsToUninit (spF + 0x6f50#64) 512 ∗
          polyVecSlots (spF + 0x8170#64) .full e2Poly ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbfd4#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo spF .full (decMsgSpillBytes m') ∗
        ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
        kyberE2SpillRegion spF (PolyVec128 e2Poly) ∗
        ptsToUninit (spF + 0x930#64) 0xd0 ∗
        ptsToUninit (spF + 0x38e0#64) 0x800 ∗
        ptsTo (spF + 0x6750#64) .full rHat0Bs ∗ ptsTo (spF + 0x6950#64) .full rHat1Bs ∗
        ptsTo (spF + 0x6b50#64) .full rHat2Bs ∗ ptsTo (spF + 0x6d50#64) .full rHat3Bs ∗
        ptsToUninit (spF + 0x6f50#64) 0x200 ∗
        ptsToUninit (spF + 0x8170#64) 0x200 ∗ R) post := by
  obtain ⟨hm_bnd, hm_rep⟩ := decodeAndDecompress1_poly16_spec m'
  have hrAll_len : (rHat0Bs ++ rHat1Bs ++ rHat2Bs ++ rHat3Bs).length = 2048 := by
    simp [hr0, hr1, hr2, hr3]
  have hm6750 :
      (ptsTo (spF + 0x6750#64) .full rHat0Bs ∗ ptsTo (spF + 0x6950#64) .full rHat1Bs ∗
       ptsTo (spF + 0x6b50#64) .full rHat2Bs ∗ ptsTo (spF + 0x6d50#64) .full rHat3Bs) =
      ptsTo (spF + 0x6750#64) .full (rHat0Bs ++ rHat1Bs ++ rHat2Bs ++ rHat3Bs) := by
    simpa [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (ptsTo_merge4_512 spF 0x6750 hr0 hr1 hr2 hr3).symm
  -- 1. `+0xbfd4..+0xbff4`: `memcpy(spF + 0x38e0, spF + 0x6750, 2048)`
  let frameC : SepProp :=
    ptsTo spF .full (decMsgSpillBytes m') ∗ ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
    kyberE2SpillRegion spF (PolyVec128 e2Poly) ∗ ptsToUninit (spF + 0x930#64) 0xd0 ∗
    ptsToUninit (spF + 0x6f50#64) 0x200 ∗ ptsToUninit (spF + 0x8170#64) 0x200 ∗ R
  refine Reaches.mono_pre
    (P' := (ptsTo (spF + 0x6750#64) .full rHat0Bs ∗ ptsTo (spF + 0x6950#64) .full rHat1Bs ∗
            ptsTo (spF + 0x6b50#64) .full rHat2Bs ∗ ptsTo (spF + 0x6d50#64) .full rHat3Bs) ∗
           (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
            ptsToUninit (spF + 0x38e0#64) 2048 ∗ frameC))
    (Entails.of_eq (by dsimp only [frameC]; sep_perm)) ?_
  rw [hm6750]
  refine Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (step_v_rcopy_prep rb hrb_sp hx19 hx29
      (R := StackBelow spF 1136 ∗ ptsToUninit (spF + 0x38e0#64) 2048 ∗
        ptsTo (spF + 0x6750#64) .full (rHat0Bs ++ rHat1Bs ++ rHat2Bs ++ rHat3Bs) ∗ frameC)
      fun rbC hsp_C hx0_C hx1_C hx2_C hx19_C hx20_C hx29_C => ?_)
  refine step_call26_kyber (cap := 1136) (Frame := frameC)
    (r := { offset := 0xbff0, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (memcpyUninitSpec_frameX30 .full (rHat0Bs ++ rHat1Bs ++ rHat2Bs ++ rHat3Bs))
    (ctx_decNeon pl) (by decide +kernel) (hpl.veneer_decaps 0xbff0) rfl
    (kyberCtx_memcpy_uninit_ok hpl .full (rHat0Bs ++ rHat1Bs ++ rHat2Bs ++ rHat3Bs))
    (hndef := rfl) (hw0 := vPrep_call26_word) (hsp := by rw [hsp_C]; exact hsp_al)
    (hcap := by dsimp [memcpyUninitSpec]; decide)
    (hpre := by
      dsimp -zeta only [memcpyUninitSpec]
      rw [hsp_C, hx0_C, hx1_C, hx2_C, show (0x800#64 : BitVec 64).toNat = 2048 from rfl]
      have hφ : (rHat0Bs ++ rHat1Bs ++ rHat2Bs ++ rHat3Bs).length = 2048 ∧
          (spF + 0x38e0#64).toNat + 2048 ≤ 2 ^ 64 ∧ (spF + 0x6750#64).toNat + 2048 ≤ 2 ^ 64 :=
        ⟨hrAll_len, spF_off_bnd hsp_va 0x38e0 2048, spF_off_bnd hsp_va 0x6750 2048⟩
      sep_frame)
    (hcont := fun rb0 hcs0 => ?_)
  dsimp only [memcpyUninitSpec, frameC]
  apply Reaches.assert_pure (φ := rb0.x0 = rbC.x0) (by sep_cancel); intro _
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow rbC.sp 1136 ∗
      ptsTo rbC.x0 .full (rHat0Bs ++ rHat1Bs ++ rHat2Bs ++ rHat3Bs) ∗
      ptsTo rbC.x1 .full (rHat0Bs ++ rHat1Bs ++ rHat2Bs ++ rHat3Bs) ∗
      ptsTo spF .full (decMsgSpillBytes m') ∗ ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
      kyberE2SpillRegion spF (PolyVec128 e2Poly) ∗ ptsToUninit (spF + 0x930#64) 0xd0 ∗
      ptsToUninit (spF + 0x6f50#64) 0x200 ∗ ptsToUninit (spF + 0x8170#64) 0x200 ∗ R)
    (by sep_cancel) ?_
  rw [hsp_C, hx0_C, hx1_C, ptsTo_merge4_512 spF 0x38e0 hr0 hr1 hr2 hr3]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine forget_ptsTo_at (addr := spF + 0x6750#64) (bs := rHat0Bs ++ rHat1Bs ++ rHat2Bs ++ rHat3Bs) ?_
  rw [hrAll_len, sp_uninit_split spF 0x6750 0x200 0x600,
      sp_uninit_split spF 0x6750 0xc0 0x140, sp_uninit_split spF 0x6810 0x100 0x40,
      sp_uninit_split spF 0x8170 0x1f0 0x10, ptsTo_decMsgSpillBytes_split spF m']
  dsimp only [kyberE2SpillRegion, fin32, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  rw [kyberE2Spill30Slots_eq]
  have hpc_bff4 : pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 (0xbff0 + 4) =
      pl.atomAddr kyberDecapsNeonAtom.id + 0xbff4#64 := rfl
  have hsp0 : rb0.sp = spF := hcs0.sp_eq.trans hsp_C
  have hx19_0 : rb0.x19 = spF + 0x30c0#64 := hcs0.x19_eq.trans hx19_C
  have hx20_0 : rb0.x20 = spF + 0x38e0#64 := hcs0.x20_eq.trans hx20_C
  have hx29_0 : rb0.x29 = spF + 0x8830#64 := hcs0.x29_eq.trans hx29_C
  rw [hpc_bff4]
  let tailR : SepProp :=
    StackBelow spF 1136 ∗ ptsToUninit (spF + 0x820#64) 16 ∗ ptsToUninit (spF + 0x840#64) 16 ∗
    ptsTo (spF + 0x38e0#64) .full rHat0Bs ∗ ptsTo (spF + 0x3ae0#64) .full rHat1Bs ∗
    ptsTo (spF + 0x3ce0#64) .full rHat2Bs ∗ ptsTo (spF + 0x3ee0#64) .full rHat3Bs ∗
    ptsToUninit (spF + 0x6950#64) 0x600 ∗ R
  -- 2. Part A (`+0xbff4 .. +0xc29c`)
  let f30 : Fin 32 := ⟨30, by decide⟩; let f31 : Fin 32 := ⟨31, by decide⟩
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [tailR, f31]; sep_perm))
    (step_v_prep_partA rb0 (ctPtr := ctPtr) e2Poly m' hsp_al hsp0 hm'
      (R := mSpillSlotsB spF m' ∗ ptsTo (spF + 0x850#64) .full (leBytes128 (PolyVec128 e2Poly f31)) ∗
        ptsToUninit (spF + 0x930#64) 0xd0 ∗ ptsToUninit (spF + 0x6810#64) 0x100 ∗ ptsToUninit (spF + 0x6910#64) 0x40 ∗
        ptsToUninit (spF + 0x6f50#64) 0x200 ∗ ptsToUninit (spF + 0x8360#64) 0x10 ∗ tailR)
      fun rbM hspM hx8M hx11M hx12M hx19M hx20M hx22M hx29M hv0M hv1M hv2M hv18M hv6M hv16M hv7M hv19M hv4M => ?_)
  -- 3. Part B (`+0xc29c .. +0xc460`)
  let mPoly16 : Poly16 := (decodeAndDecompress 1 m').map fun c => BitVec.ofNat 16 c
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [f30, f31]; sep_perm))
    (step_v_prep_partB rbM e2Poly m' hsp_al hspM hm' hv0M hv1M hv2M hv18M hv6M hv16M hv7M hv19M hv4M
      (R := mSpillSlotsA spF m' ∗ ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
        vec32SlotsFrom (spF + 0x640#64) .full (PolyVec128 e2Poly) 0 30 ∗
        ptsTo (spF + 0x830#64) .full (leBytes128 (PolyVec128 e2Poly f30)) ∗
        vec32SlotsFrom (spF + 0x6750#64) .full (PolyVec128 mPoly16) 0 12 ∗
        vec32SlotsFrom (spF + 0x8170#64) .full (PolyVec128 e2Poly) 0 31 ∗
        ptsToUninit (spF + 0x930#64) 0xd0 ∗ ptsToUninit (spF + 0x6910#64) 0x40 ∗ ptsToUninit (spF + 0x6f50#64) 0x200 ∗ tailR)
      fun rbB hspB hx8B hx9B hx10B hx11B hx12B hx19B hx20B hx22B hx29B hv3B hv4B hv1B hv2B => ?_)
  -- 4. Part C (`+0xc460 .. +0xc5a8`)
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [mPoly16, f30, f31]; sep_perm))
    (step_v_prep_partC rbB mPoly16 hsp_al hspB hv3B hv4B hv1B hv2B
      (R := mSpillSlotsA spF m' ∗ mSpillSlotsB spF m' ∗ ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
        vec32SlotsFrom (spF + 0x640#64) .full (PolyVec128 e2Poly) 0 30 ∗
        ptsTo (spF + 0x830#64) .full (leBytes128 (PolyVec128 e2Poly f30)) ∗
        ptsTo (spF + 0x850#64) .full (leBytes128 (PolyVec128 e2Poly f31)) ∗
        vec32SlotsFrom (spF + 0x6750#64) .full (PolyVec128 mPoly16) 0 12 ∗
        vec32SlotsFrom (spF + 0x6750#64) .full (PolyVec128 mPoly16) 12 16 ∗
        vec32SlotsFrom (spF + 0x8170#64) .full (PolyVec128 e2Poly) 0 31 ∗
        vec32SlotsFrom (spF + 0x8170#64) .full (PolyVec128 e2Poly) 31 1 ∗ tailR)
      fun rbOut hspO hx8O hx9O hx10O hx11O hx12O hx19O hx20O hx22O hx29O hv0O hzO => ?_)
  -- 5. Fold `mPoly16` & `e2Poly` into `polyVecSlots` and demote consumed spills
  have hmMerge :
      (vec32SlotsFrom (spF + 0x6750#64) .full (PolyVec128 mPoly16) 0 12 ∗
       vec32SlotsFrom (spF + 0x6750#64) .full (PolyVec128 mPoly16) 12 16 ∗
       vec32SlotsFrom (spF + 0x6750#64) .full (PolyVec128 mPoly16) 28 4) =
      polyVecSlots (spF + 0x6750#64) .full mPoly16 := by
    rw [← sepConj_assoc, ← vec32SlotsFrom_add (spF + 0x6750#64) .full (PolyVec128 mPoly16) 0 12 16,
        ← vec32SlotsFrom_add (spF + 0x6750#64) .full (PolyVec128 mPoly16) 0 28 4,
        vec32SlotsFrom_eq_polyVecSlots]
  have he2Merge :
      (vec32SlotsFrom (spF + 0x8170#64) .full (PolyVec128 e2Poly) 0 31 ∗
       vec32SlotsFrom (spF + 0x8170#64) .full (PolyVec128 e2Poly) 31 1) =
      polyVecSlots (spF + 0x8170#64) .full e2Poly := by
    rw [← vec32SlotsFrom_add (spF + 0x8170#64) .full (PolyVec128 e2Poly) 0 31 1,
        vec32SlotsFrom_eq_polyVecSlots]
  dsimp only [tailR]
  refine Reaches.mono_pre
    (P' := ptsTo spF .full (decMsgSpillBytes m') ∗ ptsTo (spF + 0x88#64) .full (leBytes64 ctPtr) ∗
      kyberE2SpillRegion spF (PolyVec128 e2Poly) ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0x930#64) .full (List.replicate 208 0#8) ∗
        ptsTo (spF + 0x38e0#64) .full rHat0Bs ∗ ptsTo (spF + 0x3ae0#64) .full rHat1Bs ∗
        ptsTo (spF + 0x3ce0#64) .full rHat2Bs ∗ ptsTo (spF + 0x3ee0#64) .full rHat3Bs ∗
        polyVecSlots (spF + 0x6750#64) .full mPoly16 ∗ ptsToUninit (spF + 0x6950#64) 0x600 ∗
        ptsToUninit (spF + 0x6f50#64) 512 ∗ polyVecSlots (spF + 0x8170#64) .full e2Poly ∗ R))
    (by
      rw [ptsTo_decMsgSpillBytes_split spF m', ← hmMerge, ← he2Merge]
      dsimp only [kyberE2SpillRegion, fin32]; rw [kyberE2Spill30Slots_eq]
      exact Entails.of_eq (by sep_perm)) ?_
  refine forget_ptsTo_at (addr := spF) (bs := decMsgSpillBytes m') ?_
  refine forget_ptsTo_at (addr := spF + 0x88#64) (bs := leBytes64 ctPtr) ?_
  rw [KyberDecapsDecrypt0a.decMsgSpillBytes_length, AtomSep.Pure.leBytes64_length]
  refine Reaches.mono_pre
    (P' := kyberE2SpillRegion spF (PolyVec128 e2Poly) ∗
      (ptsToUninit spF 0x80 ∗ ptsToUninit (spF + 0x88#64) 8 ∗
        Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0x930#64) .full (List.replicate 208 0#8) ∗
        ptsTo (spF + 0x38e0#64) .full rHat0Bs ∗ ptsTo (spF + 0x3ae0#64) .full rHat1Bs ∗
        ptsTo (spF + 0x3ce0#64) .full rHat2Bs ∗ ptsTo (spF + 0x3ee0#64) .full rHat3Bs ∗
        polyVecSlots (spF + 0x6750#64) .full mPoly16 ∗ ptsToUninit (spF + 0x6950#64) 0x600 ∗
        ptsToUninit (spF + 0x6f50#64) 512 ∗ polyVecSlots (spF + 0x8170#64) .full e2Poly ∗ R))
    (Entails.of_eq (by sep_perm)) (kyberE2SpillRegion_demote ?_)
  exact Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (hcont rbOut hm_bnd hm_rep hspO
      (hx8O.trans hx8B |>.trans hx8M) (hx9O.trans hx9B) (hx10O.trans hx10B)
      (hx11O.trans hx11B |>.trans hx11M) (hx12O.trans hx12B |>.trans hx12M)
      (hx19O.trans hx19B |>.trans hx19M |>.trans hx19_0)
      (hx20O.trans hx20B |>.trans hx20M |>.trans hx20_0)
      (hx22O.trans hx22B |>.trans hx22M)
      (hx29O.trans hx29B |>.trans hx29M |>.trans hx29_0) hv0O hzO)

end VPrepTop

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV1a
