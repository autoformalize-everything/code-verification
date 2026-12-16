/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust.Proofs.Contracts
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.MemcpyBase
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
meta import Lean
meta import ProofLib.SymExec.Stepper
meta import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base

/-!
# SIMD-Preserving `memcpy` & `c1'` 11-Bit Serialization Loop (`KyberDecapsUV0b`)

Proves:
1. `kyberCtx_memcpy_uninit_simd_ok`: strengthens `memcpyAtom` for `129 ≤ srcBs.length ≤ 4096`
   with `rb'.simd = rb.simd` (`musl` `memcpy.S` touches only GPRs `x0..x14`), preserving hoisted
   128-bit `v8..v12` across the 5 per-iteration `bl memcpy` calls in `c1'`.
2. `step_decaps_c1_ser11` (`kyberDecapsNeonAtom` `+0xbc58 .. +0xbfd4`): copies `u'[0..3]` to
   `[spF + 0x38f0 .. 0x40f0)`, loads `cst8_off118/120/128`, runs the 4-iteration
   `compress_11 + serialize_11` loop (`Ntt1024Ser11.dec_ser11_loop_bdc4`), and writes `1408` bytes
   `c1' = (List.range 4).flatMap (fun k => compressAndEncode 11 (uSpec.getD k #[]))` at
   `spF + 0x6100#64` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0b

open Arm64 (PState leBytes64 leBytes128 word64OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk AbiSpec CalleeSavedPreserved Dfrac Entails MachineRegs Reaches
  SepProp StackBelow bupd_mono pers_dup ptsTo ptsTo_append ptsTo_uninit_of_full
  ptsToUninit ptsToUninit_add ptsToUninit_zero pure_intro regsOwn sepConj_assoc
  sepConj_elim_right sepConj_emp sepConj_mono sepConj_mono_left subPState)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded)
open VerifiedLibraries.MuslRust (
  memcpyAtom memcpyUninitSpec memcpyUninitSpec_frameX30
)
private theorem bv64_eq_ofNat_toNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
open scoped VerifiedLibraries.MuslRust.MemcpyTac
open VerifiedLibraries.MuslRust.MemcpyTac (
  DstPrefix dstPrefix_zero dstPrefix_full take_append_readSlice
  add_len_neg_lit sub_low_add_lit add_sub16_add_lit add_off_add_lit
)
open CryptoGames.MLKEM (Poly bytesToPoly16 compressAndEncode)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom
  cst8_off118Atom cst8_off120Atom cst8_off128Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (byteEncodeChunkVec_length)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  uninitSlots ptsToUninit_eq_uninitSlots dup4x32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  KyberDecapsRodataCtx cst8_off118_word64 cst8_off120_word64 cst8_off128_word64
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024SerBase (
  polyBounded16_imp_compress_bounds chunkPrefixBytes_length
  compressChunkVec_flatten_eq_compressAndEncode
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11 (ser11ChunkAt dec_ser11_loop_bdc4)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (
  sp_uninit_split rw_sep_at forget_ptsTo_at forget_zero8_sp
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx kyberCtx_memcpy_uninit_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (step_call26_kyber)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self
  checkSubCodeAtom codeAtomLoaded_subAtom roDataAtomLoaded_shiftAtomPl_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)

/-! ## 1. SIMD-Preserving `memcpy` Contract (`129 ≤ srcBs.length ≤ 4096`) -/

@[expose] def memcpyUninitSimdSpec (dq : Dfrac) (srcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜srcBs.length = rb.x2.toNat ∧ 129 ≤ srcBs.length ∧ srcBs.length ≤ 4096 ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBs
  post := fun rb rb' =>
    ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗
    ⌜rb'.x0 = rb.x0 ∧ rb'.simd = rb.simd⌝

#derive_abi_frames memcpyUninitSimdSpec

theorem extract_memcpy_simd_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb rb' : MachineRegs} {cap : Nat} {dq : Dfrac} {srcBs : List (BitVec 8)}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (h : rb'.x0 = rb.x0 ∧ rb'.simd = rb.simd →
      Reaches onExit pc
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ Frame) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (memcpyUninitSimdSpec dq srcBs).post rb rb' ∗ Frame) post := by
  dsimp only [memcpyUninitSimdSpec]
  apply Reaches.assert_pure (φ := rb'.x0 = rb.x0 ∧ rb'.simd = rb.simd) (by sep_cancel)
  intro hp
  exact Reaches.mono_pre (by sep_cancel) (h hp)

private theorem and_15_toNat_eq_mod (x : BitVec 64) : (x &&& 15#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 4 - 1) = x.toNat % 16
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

private theorem and_not15_eq_sub_and15 (x : BitVec 64) :
    x &&& 0xfffffffffffffff0#64 = x - (x &&& 15#64) := by
  have hmask : ∀ j : Fin 64,
      (0xfffffffffffffff0#64 : BitVec 64).getLsbD j.val = decide (4 ≤ j.val) := by decide
  have hlsl : x &&& 0xfffffffffffffff0#64 = (x >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hm := hmask ⟨i, hi⟩
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
      decide_true, Bool.true_and, hm]
    by_cases h4 : i < 4
    · simp [h4, show ¬ (4 ≤ i) by omega]
    · simp [h4, show 4 ≤ i by omega]
  have hsum : (x &&& 0xfffffffffffffff0#64) + (x &&& 15#64) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [hlsl, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, and_15_toNat_eq_mod]
    have hdiv : (x.toNat / 16) * 16 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt
    rw [Nat.mod_eq_of_lt hdiv, show (x.toNat / 16) * 16 = 16 * (x.toNat / 16) by omega,
        Nat.div_add_mod, Nat.mod_eq_of_lt x.isLt]
  conv => rhs; arg 1; rw [← hsum]
  rw [BitVec.add_sub_cancel]

private theorem sub_low_eq_add_head_sub16 (base : BitVec 64) {low : Nat} (hlow : low < 16) :
    base - BitVec.ofNat 64 low = base + BitVec.ofNat 64 (16 - low) - 16#64 := by
  have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 (16 - low) + BitVec.ofNat 64 low := by
    rw [← BitVec.ofNat_add, show (16 - low) + low = 16 by omega]
  rw [h16, ← BitVec.sub_sub, BitVec.add_sub_cancel]

private theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  conv => lhs; arg 1; rw [(Nat.sub_add_cancel hle).symm]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem x3_step_64 (base : BitVec 64) (curOff : Nat) :
    base + BitVec.ofNat 64 curOff - 16#64 + 64#64 =
      base + BitVec.ofNat 64 (curOff + 64) - 16#64 := by
  have h1 : (64#64 : BitVec 64) = 16#64 + 48#64 := rfl
  have hsum : (base + BitVec.ofNat 64 curOff - 16#64 + 64#64) + 16#64 =
      base + BitVec.ofNat 64 (curOff + 64) := by
    rw [h1, ← BitVec.add_assoc (base + BitVec.ofNat 64 curOff - 16#64), BitVec.sub_add_cancel,
        BitVec.add_assoc (base + _), show (48#64 : BitVec 64) + 16#64 = 64#64 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← hsum, BitVec.add_sub_cancel]

private theorem hi_true_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (BitVec.ofNat 64 c < x) = true) : c + 1 ≤ len := by
  have hlt : BitVec.ofNat 64 c < x := of_decide_eq_true h
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hlt; exact hlt

private theorem hi_false_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (BitVec.ofNat 64 c < x) = false) : len ≤ c := by
  have hnlt : ¬ (BitVec.ofNat 64 c < x) := of_decide_eq_false h
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hnlt
  exact Nat.not_lt.mp hnlt

private theorem ls_true_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (x ≤ BitVec.ofNat 64 c) = true) : len ≤ c := by
  have hle : x ≤ BitVec.ofNat 64 c := of_decide_eq_true h
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hle; exact hle

private theorem ls_false_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (x ≤ BitVec.ofNat 64 c) = false) : c + 1 ≤ len := by
  have hnle : ¬ (x ≤ BitVec.ofNat 64 c) := of_decide_eq_false h
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hnle; omega

private theorem step_memcpy_ret_simd {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)} {rb rb' : MachineRegs}
    (hx30 : rb'.x30 = rb.x30) (hcs : CalleeSavedPreserved rb rb')
    (hx0 : rb'.x0 = rb.x0) (hsimd : rb'.simd = rb.simd) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x188)
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb' ∗ ptsTo rb.x1 dq srcBs ∗
        ptsTo rb.x0 .full srcBs ∗ StackBelow rb.sp 0)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb'', ⌜CalleeSavedPreserved rb rb''⌝ ∗ regsOwn rb'' ∗
            StackBelow rb.sp 0 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗
              ⌜rb''.x0 = rb.x0 ∧ rb''.simd = rb.simd⌝)) := by
  refine AtomSep.step_atom_pure_noReloc (ctx := CodeAtomLoaded memcpyAtom pl)
    (inst := .ret .x30)
    Entails.rfl (by decide) (by decide) rfl rfl (by decide) rfl ?_
  dsimp only [MachineRegs.readReg64, MachineRegs.readGpr]
  rw [hx30]
  refine Reaches.ret rfl hcs ?_
  rw [hx0, hsimd]
  sep_frame

private theorem readSlice_take_of_le {bs : List (BitVec 8)} {k off w : Nat}
    (hkw : off + w ≤ k) :
    AtomSep.Pure.readSlice (bs.take k) off w = AtomSep.Pure.readSlice bs off w := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private theorem writeSlice_take_readSlice_eq {bs : List (BitVec 8)} {k off w : Nat}
    (hk : k ≤ bs.length) (hkw : off + w ≤ k) :
    AtomSep.Pure.writeSlice (bs.take k) off (AtomSep.Pure.readSlice bs off w) = bs.take k := by
  have hbnd : off + w ≤ (bs.take k).length := by simp [hk]; omega
  rw [← readSlice_take_of_le hkw]
  unfold AtomSep.Pure.writeSlice
  rw [AtomSep.Pure.readSlice_length hbnd]
  exact (AtomSep.Pure.split_slice_three hbnd).symm

private theorem step_atom_copy_chunk {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [AtomSep.SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {inst : Arm64.Instr} {rb rb' : MachineRegs} {nextPc dst addr : BitVec 64}
    {srcBs newBs : List (BitVec 8)} {m k offSlice W : Nat}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : AtomSep.ObjLink.relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) = some inst)
    (hsp : AtomSep.checkMemSPAligned inst rb = true)
    (heval : AtomSep.evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = dst + BitVec.ofNat 64 offSlice)
    (hnew : newBs = AtomSep.Pure.readSlice srcBs offSlice W)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hm_le : m ≤ srcBs.length)
    (hk_le : k ≤ m)
    (hoff_le_k : offSlice ≤ k)
    (hbnd : offSlice + W ≤ m)
    (hcont : Reaches onExit nextPc
      (ctx ∗ regsOwn rb' ∗ DstPrefix dst srcBs m (max k (offSlice + W)) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ DstPrefix dst srcBs m k ∗ R) post := by
  have hbnd_src : offSlice + W ≤ srcBs.length := Nat.le_trans hbnd hm_le
  have hk_src : k ≤ srcBs.length := Nat.le_trans hk_le hm_le
  have hnew_len : newBs.length = W := hnew ▸ AtomSep.Pure.readSlice_length hbnd_src
  by_cases hinside : offSlice + W ≤ k
  · have hmax : max k (offSlice + W) = k := by omega
    unfold DstPrefix
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ ptsTo dst .full (srcBs.take k) ∗
      (ptsToUninit (dst + BitVec.ofNat 64 k) (m - k) ∗ R)) (by sep_cancel) ?_
    have hslice_bnd : offSlice + newBs.length ≤ (srcBs.take k).length := by simp [hk_src]; omega
    refine AtomSep.step_atom_memWrite_slice_noReloc hctx hoff_align hoff_bound hnone halign_atom
      hdec hsp heval haddr hslice_bnd ?_
    rw [hnew, writeSlice_take_readSlice_eq hk_src hinside]
    refine Reaches.mono_pre ?_ hcont
    rw [hmax]; unfold DstPrefix; sep_cancel
  · have hk_lt : k ≤ offSlice + W := by omega
    have hmax : max k (offSlice + W) = offSlice + W := by omega
    have hcarve :
        (ctx ∗ regsOwn rb ∗ DstPrefix dst srcBs m k ∗ R) ⊢
        |==> (ctx ∗ regsOwn rb ∗
          ptsTo dst .full (srcBs.take offSlice) ∗
          (ptsToUninit (dst + BitVec.ofNat 64 offSlice) (k - offSlice) ∗
            ptsToUninit (dst + BitVec.ofNat 64 k) ((offSlice + W) - k)) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (offSlice + W)) (m - (offSlice + W)) ∗ R) := by
      unfold DstPrefix
      have htake_take : (srcBs.take k).take offSlice = srcBs.take offSlice := by
        rw [List.take_take, Nat.min_eq_left hoff_le_k]
      have hk_add : (dst + BitVec.ofNat 64 k) + BitVec.ofNat 64 ((offSlice + W) - k) =
          dst + BitVec.ofNat 64 (offSlice + W) := by
        rw [AtomSep.atomAddr_add_off_add, show k + (offSlice + W - k) = offSlice + W by omega]
      have hrem_sub : (m - k) - ((offSlice + W) - k) = m - (offSlice + W) := by omega
      rw [← htake_take, ← hk_add, ← hrem_sub]
      sep_frame
    have hu_merge :
        (ptsToUninit (dst + BitVec.ofNat 64 offSlice) (k - offSlice) ∗
          ptsToUninit (dst + BitVec.ofNat 64 k) ((offSlice + W) - k)) =
        ptsToUninit (dst + BitVec.ofNat 64 offSlice) W := by
      symm
      conv => lhs; rw [show W = (k - offSlice) + ((offSlice + W) - k) by omega]
      rw [ptsToUninit_add (by omega), AtomSep.atomAddr_add_off_add,
          show offSlice + (k - offSlice) = k by omega]
    refine Reaches.bupd_left
      (Q := ctx ∗ regsOwn rb ∗ ptsToUninit (dst + BitVec.ofNat 64 offSlice) W ∗
        (ptsTo dst .full (srcBs.take offSlice) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (offSlice + W)) (m - (offSlice + W)) ∗ R))
      (Entails.trans hcarve (bupd_mono (by rw [hu_merge]; sep_cancel))) ?_
    refine AtomSep.step_atom_memWrite_uninit_exact_noReloc hctx hoff_align hoff_bound hnone halign_atom
      hdec hsp heval haddr hnew_len ?_
    have hlen_t1 : (srcBs.take offSlice).length = offSlice := by simp [Nat.le_trans hoff_le_k hk_src]
    have hpts_recomb :
        (ptsTo dst .full (srcBs.take offSlice) ∗
          ptsTo (dst + BitVec.ofNat 64 offSlice) .full newBs) =
        ptsTo dst .full (srcBs.take (offSlice + W)) := by
      rw [hnew]
      have happ := ptsTo_append (addr := dst) (dq := .full)
        (bs1 := srcBs.take offSlice) (bs2 := AtomSep.Pure.readSlice srcBs offSlice W)
        (by rw [hlen_t1, AtomSep.Pure.readSlice_length hbnd_src]; omega)
      rw [hlen_t1, take_append_readSlice] at happ
      exact happ.symm
    refine Reaches.mono_pre ?_ hcont
    rw [hmax]; unfold DstPrefix; rw [← hpts_recomb]; sep_cancel

private theorem encode_pair64_readSlice {srcBs : List (BitVec 8)} {offSlice : Nat}
    (hbnd : offSlice + 16 ≤ srcBs.length) :
    leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice srcBs offSlice 16) 0) ++
      leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice srcBs offSlice 16) 8) =
      AtomSep.Pure.readSlice srcBs offSlice 16 := by
  have hlen : (AtomSep.Pure.readSlice srcBs offSlice 16).length = 16 :=
    AtomSep.Pure.readSlice_length hbnd
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero]
  change (AtomSep.Pure.readSlice srcBs offSlice 16).take 8 ++
    AtomSep.Pure.readSlice (AtomSep.Pure.readSlice srcBs offSlice 16) 8 8 = _
  rw [take_append_readSlice, List.take_of_length_le (by omega)]

private theorem add_assoc_len_neg_lit {base : BitVec 64} {n offSlice m : Nat} {negLit : BitVec 64}
    (hm : (0#64 - negLit).toNat = m)
    (hneg : BitVec.ofNat 64 m + negLit = 0#64)
    (hle : m ≤ n) (heq : n - m = offSlice) :
    base + (BitVec.ofNat 64 n + negLit) = base + BitVec.ofNat 64 offSlice := by
  rw [← BitVec.add_assoc]
  exact add_len_neg_lit hm hneg hle heq

private theorem add_folded_neg_lit {base : BitVec 64} {n negNat offSlice m : Nat}
    (_hm : 18446744073709551616 - negNat = m)
    (hsum : m + negNat = 18446744073709551616)
    (hle : m ≤ n) (heq : n - m = offSlice) :
    base + BitVec.ofNat 64 (n + negNat) = base + BitVec.ofNat 64 offSlice := by
  subst heq
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hn : n + negNat = (n - m) + 2 ^ 64 := by
    change n + negNat = (n - m) + 18446744073709551616
    omega
  rw [hn, Nat.add_mod_right]

private theorem step_memcpy_load {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {off offSlice width : Nat} {inst : Arm64.Instr}
    {pc nextPc src addr : BitVec 64}
    {rb rb' : MachineRegs}
    {dq : Dfrac} {srcBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hpc0 : pc = pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ memcpyAtom.bytes.length)
    (hnone : AtomSep.ObjLink.relocSiteAt memcpyAtom.relocs off = none)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE memcpyAtom.bytes off) = some inst)
    (hsp : AtomSep.checkMemSPAligned inst rb = true)
    (had : AtomSep.evalMemReadAddr? (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, width))
    (hfin : AtomSep.evalMemReadFinish? (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off) inst rb
      (AtomSep.Pure.readSlice srcBs offSlice width) = some (nextPc, rb'))
    (haddr : addr = src + BitVec.ofNat 64 offSlice)
    (hbnd : offSlice + width ≤ srcBs.length)
    (hcont : Reaches onExit nextPc
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb' ∗ ptsTo src dq srcBs ∗ R) post) :
    Reaches onExit pc
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ ptsTo src dq srcBs ∗ R) post := by
  rw [hpc0]
  exact AtomSep.step_atom_memRead_slice_noReloc (ctx := CodeAtomLoaded memcpyAtom pl)
    Entails.rfl hoff_align hoff_bound hnone rfl hdec hsp had haddr hbnd hfin hcont

private theorem step_memcpy_store {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {off offSlice W : Nat} {inst : Arm64.Instr}
    {pc nextPc src dst addr : BitVec 64}
    {rb rb' : MachineRegs}
    {dq : Dfrac} {srcBs newBs : List (BitVec 8)} {m k : Nat}
    {post : BitVec 64 → SepProp}
    (hpc0 : pc = pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ memcpyAtom.bytes.length)
    (hnone : AtomSep.ObjLink.relocSiteAt memcpyAtom.relocs off = none)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE memcpyAtom.bytes off) = some inst)
    (hsp : AtomSep.checkMemSPAligned inst rb = true)
    (heval : AtomSep.evalMemWrite? (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = dst + BitVec.ofNat 64 offSlice)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hm_le : m ≤ srcBs.length)
    (hk_le : k ≤ m)
    (hoff_le_k : offSlice ≤ k)
    (hbnd : offSlice + W ≤ m)
    (hnew : newBs = AtomSep.Pure.readSlice srcBs offSlice W)
    (hcont : Reaches onExit nextPc
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb' ∗ ptsTo src dq srcBs ∗
        DstPrefix dst srcBs m (max k (offSlice + W)) ∗ R) post) :
    Reaches onExit pc
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ ptsTo src dq srcBs ∗
        DstPrefix dst srcBs m k ∗ R) post := by
  rw [hpc0]
  refine Reaches.mono_pre (P' := CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗
    DstPrefix dst srcBs m k ∗ (ptsTo src dq srcBs ∗ R)) (by sep_cancel) ?_
  refine step_atom_copy_chunk (ctx := CodeAtomLoaded memcpyAtom pl)
    Entails.rfl hoff_align hoff_bound hnone rfl hdec hsp heval haddr hnew
    hdst_bound hm_le hk_le hoff_le_k hbnd ?_
  exact Reaches.mono_pre (by sep_cancel) hcont

section MemcpySimdMeta
open Lean Meta Elab Tactic
open AtomSep.SymExecImpl (
  bv8Type bv32Type bv64Type evalClosedBitVecNat? evalMemReadAddrMeta?
  evalMemReadFinishMeta evalMemWriteMeta? preReduceConcreteRegs
  proveCheckMemSPAligned withStepperRecDepth
)

private meta def getForallBinderNamesAux (ty : Expr) (n : Nat) : Array Name := Id.run do
  let mut cur := ty
  let mut names : Array Name := Array.mkEmpty n
  for _ in [0 : n] do
    match cur with
    | .forallE nm _ body _ =>
      names := names.push nm
      cur := body
    | _ => break
  return names

private meta def applyMemcpyThm (mvarId : MVarId) (thmName : Name)
    (namedArgs : Array (Name × Expr)) : MetaM (List (Name × MVarId) × MVarId) :=
  mvarId.withContext do
    let info ← getConstInfo thmName
    let us ← mkFreshLevelMVarsFor info
    let cExpr := mkConst thmName us
    let thmType := info.instantiateTypeLevelParams us
    let (xs, bis, concl) ← forallMetaTelescope thmType
    let bNames := getForallBinderNamesAux thmType xs.size
    let goalType ← instantiateMVars (← mvarId.getType)
    unless (← isDefEq concl goalType) do
      throwError "memcpy `{thmName}` conclusion mismatch:\n  concl: {← instantiateMVars concl}\n  goal:  {goalType}"
    for (nm, val) in namedArgs do
      for k in [0 : bNames.size] do
        if bNames[k]! == nm && !(← xs[k]!.mvarId!.isAssigned) then
          let xTy ← instantiateMVars (← xs[k]!.mvarId!.getType)
          let valTy ← instantiateMVars (← inferType val)
          unless (← isDefEq xTy valTy) do
            throwError "memcpy `{thmName}` arg `{nm}` mismatch:\n  expected: {xTy}\n  got:      {valTy}"
          xs[k]!.mvarId!.assign val
          break
    let mut sideGoals : List (Name × MVarId) := []
    let mut contGoal? : Option MVarId := none
    for k in [0 : xs.size] do
      let xm := xs[k]!.mvarId!
      if !(← xm.isAssigned) then
        let bn := if k < bNames.size then bNames[k]! else Name.anonymous
        if bn == `hcont then
          xm.setKind .syntheticOpaque
          contGoal? := some xm
        else if bis[k]!.isInstImplicit then
          xm.assign (← synthInstance (← instantiateMVars (← xm.getType)))
        else
          xm.setKind .syntheticOpaque
          sideGoals := sideGoals ++ [(bn, xm)]
    mvarId.assign (← instantiateMVars (mkAppN cExpr xs))
    let some contGoal := contGoal?
      | throwError "memcpy `{thmName}` missing `hcont`"
    return (sideGoals, contGoal)

private meta def decodeMemcpyAt (off : Nat) : MetaM (Expr × Expr × Expr × Expr × Expr) :=
  withStepperRecDepth do
    let atomC := mkConst ``memcpyAtom
    let bytesExpr := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomC
    let relocsExpr := mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.relocs) atomC
    let offLit := mkNatLit off
    let hAlign ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
    let lenExpr := mkApp2 (mkConst ``List.length [Level.zero]) bv8Type bytesExpr
    let hLen396 ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 396))
      (← mkEq lenExpr (mkNatLit 396))
    let hBound396 ← mkDecideProof
      (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], mkNatLit 396])
    let hBound ← mkEqMP (← mkCongrArg (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4]])
      (← mkEqSymm hLen396)) hBound396
    let optRelTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``AtomSep.ObjLink.RelocSite)
    let noneRel := mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``AtomSep.ObjLink.RelocSite)
    let hNone ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) optRelTy noneRel)
      (← mkEq (mkApp2 (mkConst ``AtomSep.ObjLink.relocSiteAt) relocsExpr offLit) noneRel)
    let w0 := mkApp2 (mkConst ``Arm64.word32OfBytesLE) bytesExpr offLit
    let some wVal ← evalClosedBitVecNat? 32 w0
      | throwError "memcpy: failed to read word at {off}"
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wVal.toNat)
    let hw ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv32Type wLit) (← mkEq w0 wLit)
    let decLitCall := mkApp (mkConst ``Arm64.decode) wLit
    let decW ← whnf decLitCall
    unless decW.isAppOfArity ``Option.some 2 do
      throwError "memcpy: failed to decode word at {off}"
    let instExpr ← preReduceConcreteRegs (decW.getArg! 1)
    let optInstTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Arm64.Instr)
    let someInst := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr
    let hDecLit ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) optInstTy someInst)
      (← mkEq decLitCall someInst)
    let hDec ← mkEqTrans (← mkCongrArg (mkConst ``Arm64.decode) hw) hDecLit
    return (instExpr, hAlign, hBound, hNone, hDec)

private meta def parseMemcpyGoal (mvarId : MVarId) (off : Nat) :
    MetaM (Expr × Expr × Expr × Expr × Expr) :=
  mvarId.withContext do
    let gTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``Reaches 4 do
      throwError "memcpy: expected Reaches goal"
    let pcOrig := gTy.getArg! 1
    let pre := (gTy.getArg! 2).cleanupAnnotations
    let pl := (pre.getArg! 0).cleanupAnnotations.getArg! 1
    let r1 := (pre.getArg! 1).cleanupAnnotations
    let rb := (r1.getArg! 0).cleanupAnnotations.getArg! 0
    let r2 := (r1.getArg! 1).cleanupAnnotations
    let srcBs := (r2.getArg! 0).cleanupAnnotations.getArg! 2
    let baseExpr := mkApp2 (mkConst ``AtomSep.ObjLink.LinkPlacement.atomAddr) pl
      (mkApp (mkConst ``AtomSep.ObjLink.CodeAtom.id) (mkConst ``memcpyAtom))
    let targetPc ← mkAppM ``HAdd.hAdd
      #[baseExpr, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)]
    let hPc0 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type targetPc)
      (← mkEq pcOrig targetPc)
    return (baseExpr, targetPc, hPc0, rb, srcBs)

private meta def closeMemcpySideGoals (sideGoals : List (Name × MVarId)) (contGoal : MVarId)
    (restGoals : List MVarId) : TacticM Unit := do
  for (bn, sg) in sideGoals do
    if !(← sg.isAssigned) then
      setGoals [sg]
      if bn == `haddr then
        evalTactic (← `(tactic| first
          | with_reducible rfl
          | simp only [AtomSep.atomAddr_add_zero, BitVec.add_zero]
          | ((with_reducible apply add_folded_neg_lit) <;> first | rfl | omega)
          | ((with_reducible apply add_len_neg_lit) <;> first | rfl | omega)
          | ((with_reducible apply add_assoc_len_neg_lit) <;> first | rfl | omega)
          | ((with_reducible apply sub_low_add_lit) <;> omega)
          | ((with_reducible apply add_sub16_add_lit) <;> omega)
          | ((with_reducible apply add_off_add_lit); omega)))
      else if bn == `hdst_bound then
        evalTactic (← `(tactic| first | assumption | omega))
      else if bn == `hnew then
        evalTactic (← `(tactic| (apply encode_pair64_readSlice; omega)))
      else
        evalTactic (← `(tactic| omega))
      unless (← getUnsolvedGoals).isEmpty do
        throwError "memcpy: unsolved side goal `{bn}`:\n{← ppGoal sg}"
  setGoals (contGoal :: restGoals)

private meta def evalMemcpyLoad (offStx : TSyntax `num) (offSliceStx : TSyntax `term)
    (wStx : TSyntax `num) : TacticM Unit :=
  withMainContext do
    let off := offStx.getNat
    let w := wStx.getNat
    let offSliceExpr ← elabTermEnsuringType offSliceStx (mkConst ``Nat)
    let g :: restGoals ← getUnsolvedGoals | throwNoGoalsToBeSolved
    let (sideGoals, contGoal) ← liftMetaM <| withStepperRecDepth do
      let (baseExpr, targetPc, hPc0, rb, srcBs) ← parseMemcpyGoal g off
      let (instExpr, hAlign, hBound, hNone, hDec) ← decodeMemcpyAt off
      let hSp ← proveCheckMemSPAligned instExpr rb
      let some (_eaNorm, wNat, hAd) ← evalMemReadAddrMeta? targetPc instExpr rb
        | throwError "memcpy_load: evalMemReadAddr? failed at {off}"
      unless wNat == w do
        throwError "memcpy_load: width {wNat} ≠ expected {w}"
      let rawSlice := mkApp3 (mkConst ``AtomSep.Pure.readSlice) srcBs offSliceExpr (mkNatLit w)
      let (_pcN, _rbN, hFin) ← evalMemReadFinishMeta baseExpr targetPc instExpr rb rawSlice rawSlice none off
      applyMemcpyThm g ``step_memcpy_load
        #[(`off, mkNatLit off), (`offSlice, offSliceExpr), (`width, mkNatLit w), (`inst, instExpr),
          (`hpc0, hPc0), (`hoff_align, hAlign), (`hoff_bound, hBound), (`hnone, hNone),
          (`hdec, hDec), (`hsp, hSp), (`had, hAd), (`hfin, hFin)]
    closeMemcpySideGoals sideGoals contGoal restGoals

private meta def evalMemcpyStore (offStx : TSyntax `num) (offSliceStx : TSyntax `term)
    (wStx : TSyntax `num) : TacticM Unit :=
  withMainContext do
    let off := offStx.getNat
    let w := wStx.getNat
    let offSliceExpr ← elabTermEnsuringType offSliceStx (mkConst ``Nat)
    let g :: restGoals ← getUnsolvedGoals | throwNoGoalsToBeSolved
    let (sideGoals, contGoal) ← liftMetaM <| withStepperRecDepth do
      let (baseExpr, targetPc, hPc0, rb, _srcBs) ← parseMemcpyGoal g off
      let (instExpr, hAlign, hBound, hNone, hDec) ← decodeMemcpyAt off
      let hSp ← proveCheckMemSPAligned instExpr rb
      let some (_eaNorm, _bsNorm, _bsLen, _pcNorm, _rbNorm, hWrite) ←
          evalMemWriteMeta? baseExpr targetPc instExpr rb off
        | throwError "memcpy_store: evalMemWrite? failed at {off}"
      applyMemcpyThm g ``step_memcpy_store
        #[(`off, mkNatLit off), (`offSlice, offSliceExpr), (`W, mkNatLit w), (`inst, instExpr),
          (`hpc0, hPc0), (`hoff_align, hAlign), (`hoff_bound, hBound), (`hnone, hNone),
          (`hdec, hDec), (`hsp, hSp), (`heval, hWrite)]
    closeMemcpySideGoals sideGoals contGoal restGoals

end MemcpySimdMeta

local syntax (name := memcpyLoadTac) "memcpy_load " num ppSpace term:max ppSpace num : tactic
local elab_rules : tactic
  | `(tactic| memcpy_load $offStx:num $offSliceStx:term $wStx:num) =>
    evalMemcpyLoad offStx offSliceStx wStx

local syntax (name := memcpyStoreTac) "memcpy_store " num ppSpace term:max ppSpace num : tactic
local elab_rules : tactic
  | `(tactic| memcpy_store $offStx:num $offSliceStx:term $wStx:num) =>
    evalMemcpyStore offStx offSliceStx wStx

private theorem memcpy_epilogue_ge_129_simd {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (rb : MachineRegs) (curOff k : Nat)
    (x1Init x2Init x14Init : BitVec 64) (psInit : PState)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_64 : 64 ≤ srcBs.length) (hk_le : k ≤ srcBs.length) (hcur_le_k : curOff ≤ k)
    (hcur_bnd : curOff + 64 ≤ srcBs.length) (htail_cov : srcBs.length - 64 ≤ curOff + 64) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x158)
      (CodeAtomLoaded memcpyAtom pl ∗
        regsOwn { rb with
          x1 := x1Init, x2 := x2Init, x3 := rb.x0 + BitVec.ofNat 64 curOff - 16#64,
          x4 := rb.x1 + BitVec.ofNat 64 srcBs.length, x5 := rb.x0 + BitVec.ofNat 64 srcBs.length,
          x6 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs curOff 16) 0,
          x7 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs curOff 16) 8,
          x8 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 16) 16) 0,
          x9 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 16) 16) 8,
          x10 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 32) 16) 0,
          x11 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 32) 16) 8,
          x12 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 48) 16) 0,
          x13 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 48) 16) 8,
          x14 := x14Init, pstate := psInit } ∗
        ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs srcBs.length k ∗ StackBelow rb.sp 0)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 0 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗
              ⌜rb'.x0 = rb.x0 ∧ rb'.simd = rb.simd⌝)) := by
  have _ := hdst_bound
  memcpy_load 0x158 (srcBs.length - 64) 16
  memcpy_store 0x15c curOff 16
  memcpy_load 0x160 (srcBs.length - 48) 16
  memcpy_store 0x164 (curOff + 16) 16
  memcpy_load 0x168 (srcBs.length - 32) 16
  memcpy_store 0x16c (curOff + 32) 16
  memcpy_load 0x170 (srcBs.length - 16) 16
  memcpy_store 0x174 (curOff + 48) 16
  memcpy_store 0x178 (srcBs.length - 64) 16
  memcpy_store 0x17c (srcBs.length - 48) 16
  memcpy_store 0x180 (srcBs.length - 32) 16
  memcpy_store 0x184 (srcBs.length - 16) 16
  rw [show max (max (max (max (max (max (max (max k (curOff + 16)) ((curOff + 16) + 16))
        ((curOff + 32) + 16)) ((curOff + 48) + 16)) ((srcBs.length - 64) + 16))
        ((srcBs.length - 48) + 16)) ((srcBs.length - 32) + 16)) ((srcBs.length - 16) + 16) =
        srcBs.length by omega, dstPrefix_full]
  exact step_memcpy_ret_simd rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl

private theorem memcpy_loop_ge_129_simd {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (extra curOff curRem k : Nat) (x14Init : BitVec 64) (psInit : PState) (rb : MachineRegs)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64) (hn_lt : srcBs.length < 2 ^ 64)
    (hk_le : k ≤ srcBs.length) (hcur_le_k : curOff ≤ k)
    (hsum : curOff + 128 + curRem = srcBs.length)
    (hrem_lo : extra * 64 + 1 ≤ curRem) (hrem_hi : curRem ≤ (extra + 1) * 64) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x130)
      (CodeAtomLoaded memcpyAtom pl ∗
        regsOwn { rb with
          x1 := rb.x1 + BitVec.ofNat 64 (curOff + 48), x2 := BitVec.ofNat 64 curRem,
          x3 := rb.x0 + BitVec.ofNat 64 curOff - 16#64,
          x4 := rb.x1 + BitVec.ofNat 64 srcBs.length, x5 := rb.x0 + BitVec.ofNat 64 srcBs.length,
          x6 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs curOff 16) 0,
          x7 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs curOff 16) 8,
          x8 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 16) 16) 0,
          x9 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 16) 16) 8,
          x10 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 32) 16) 0,
          x11 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 32) 16) 8,
          x12 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 48) 16) 0,
          x13 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 48) 16) 8,
          x14 := x14Init, pstate := psInit } ∗
        ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs srcBs.length k ∗ StackBelow rb.sp 0)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 0 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗
              ⌜rb'.x0 = rb.x0 ∧ rb'.simd = rb.simd⌝)) := by
  have _ := hdst_bound
  induction extra generalizing curOff curRem k psInit with
  | zero =>
    memcpy_store 0x130 curOff 16; memcpy_load 0x134 (curOff + 64) 16
    memcpy_store 0x138 (curOff + 16) 16; memcpy_load 0x13c (curOff + 80) 16
    memcpy_store 0x140 (curOff + 32) 16; memcpy_load 0x144 (curOff + 96) 16
    memcpy_store 0x148 (curOff + 48) 16; memcpy_load 0x14c (curOff + 112) 16
    sym_steps 1
    sym_branch hhi
    · exfalso
      have hgt64 : 64 + 1 ≤ curRem :=
        hi_true_to_le (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) hhi
      omega
    · rw [x3_step_64]
      refine Reaches.mono_pre ?_
        (memcpy_epilogue_ge_129_simd rb (curOff + 64)
          (max (max (max (max k (curOff + 16)) ((curOff + 16) + 16)) ((curOff + 32) + 16))
            ((curOff + 48) + 16))
          (rb.x1 + BitVec.ofNat 64 (curOff + 112)) (BitVec.ofNat 64 curRem - 64#64) x14Init
          (subPState (BitVec.ofNat 64 curRem) 64#64)
          hdst_bound (by omega) (by omega) (by omega) (by omega) (by omega))
      simp only [show curOff + 48 + 64 = curOff + 112 by omega,
        show (curOff + 64) + 16 = curOff + 80 by omega,
        show (curOff + 64) + 32 = curOff + 96 by omega]
      sep_perm
  | succ extra ih =>
    memcpy_store 0x130 curOff 16; memcpy_load 0x134 (curOff + 64) 16
    memcpy_store 0x138 (curOff + 16) 16; memcpy_load 0x13c (curOff + 80) 16
    memcpy_store 0x140 (curOff + 32) 16; memcpy_load 0x144 (curOff + 96) 16
    memcpy_store 0x148 (curOff + 48) 16; memcpy_load 0x14c (curOff + 112) 16
    sym_steps 1
    sym_branch hhi
    · have hx2_step : BitVec.ofNat 64 curRem - 64#64 = BitVec.ofNat 64 (curRem - 64) :=
        bv64_ofNat_sub (by omega)
      rw [x3_step_64, hx2_step, show curOff + 48 + 64 = (curOff + 64) + 48 by omega]
      refine Reaches.mono_pre ?_
        (ih (curOff + 64) (curRem - 64)
          (max (max (max (max k (curOff + 16)) ((curOff + 16) + 16)) ((curOff + 32) + 16))
            ((curOff + 48) + 16))
          (subPState (BitVec.ofNat 64 curRem) 64#64)
          (by omega) (by omega) (by omega) (by omega) (by omega))
      simp only [show (curOff + 64) + 16 = curOff + 80 by omega,
        show (curOff + 64) + 32 = curOff + 96 by omega,
        show (curOff + 64) + 48 = curOff + 112 by omega]
      sep_perm
    · exfalso
      have hle64 : curRem ≤ 64 :=
        hi_false_to_le (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) hhi
      omega

private theorem memcpy_case_ge_129_simd {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (rb : MachineRegs) (ps : PState)
    (hx2 : rb.x2 = BitVec.ofNat 64 srcBs.length)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 129 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 4096) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x100)
      (CodeAtomLoaded memcpyAtom pl ∗
        regsOwn { rb with x4 := rb.x1 + BitVec.ofNat 64 srcBs.length,
                          x5 := rb.x0 + BitVec.ofNat 64 srcBs.length, pstate := ps } ∗
        ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs srcBs.length 0 ∗ StackBelow rb.sp 0)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 0 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗
              ⌜rb'.x0 = rb.x0 ∧ rb'.simd = rb.simd⌝)) := by
  have _ := hdst_bound
  let n := srcBs.length
  let low := (rb.x0 &&& 15#64).toNat
  let head := 16 - low
  have hlow_lt : low < 16 := by
    change (rb.x0 &&& 15#64).toNat < 16
    rw [and_15_toNat_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hm_lt : n + low < 2 ^ 64 := by omega
  have hx14_eq : rb.x0 &&& 15#64 = BitVec.ofNat 64 low := bv64_eq_ofNat_toNat _
  have hx3_eq : rb.x0 &&& 0xfffffffffffffff0#64 = rb.x0 - BitVec.ofNat 64 low := by
    rw [and_not15_eq_sub_and15, hx14_eq]
  have hx2_add : rb.x2 + BitVec.ofNat 64 low = BitVec.ofNat 64 (n + low) := by
    rw [hx2, ← BitVec.ofNat_add]
  memcpy_load 0x100 0 16
  sym_steps 4
  rw [hx14_eq, hx3_eq, hx2_add]
  memcpy_load 0x114 head 16; memcpy_store 0x118 0 16
  memcpy_load 0x11c (head + 16) 16; memcpy_load 0x120 (head + 32) 16; memcpy_load 0x124 (head + 48) 16
  sym_steps 1
  have hm_toNat : n + low = (BitVec.ofNat 64 (n + low)).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt]
  sym_branch hle144
  · have hm_le144 : n + low ≤ 144 := ls_true_to_le (by decide) hm_toNat hle144
    rw [sub_low_eq_add_head_sub16 rb.x0 hlow_lt]
    refine Reaches.mono_pre ?_
      (memcpy_epilogue_ge_129_simd rb head (max 0 (0 + 16))
        (rb.x1 - BitVec.ofNat 64 low + 64#64) (BitVec.ofNat 64 (n + low) - 144#64)
        (BitVec.ofNat 64 low) (subPState (BitVec.ofNat 64 (n + low)) 144#64)
        hdst_bound (by omega) (by omega) (by omega) (by omega) (by omega))
    sep_perm
  · have hm_ge145 : 145 ≤ n + low := ls_false_to_le (by decide) hm_toNat hle144
    let rem := (n + low) - 144
    let extra := (rem - 1) / 64
    have hx1_init : rb.x1 - BitVec.ofNat 64 low + 64#64 = rb.x1 + BitVec.ofNat 64 (head + 48) :=
      sub_low_add_lit (by omega) (by omega)
    have hx2_init : BitVec.ofNat 64 (n + low) - 144#64 = BitVec.ofNat 64 rem :=
      bv64_ofNat_sub (by omega)
    rw [sub_low_eq_add_head_sub16 rb.x0 hlow_lt, hx1_init, hx2_init]
    refine Reaches.mono_pre ?_
      (memcpy_loop_ge_129_simd extra head rem (max 0 (0 + 16))
        (BitVec.ofNat 64 low) (subPState (BitVec.ofNat 64 (n + low)) 144#64) rb
        hdst_bound (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    sep_perm

theorem kyberCtx_memcpy_uninit_simd_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memcpy")
      (Kyber1024LoadedCtx pl) (memcpyUninitSimdSpec dq srcBs) := by
  have hctx : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded memcpyAtom pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  refine AbiCallOk.mono_ctx hctx ?_
  rw [hpl.sym_memcpy]
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [memcpyUninitSimdSpec]
  apply Reaches.assert_pure
    (φ := srcBs.length = rb.x2.toNat ∧ 129 ≤ srcBs.length ∧ srcBs.length ≤ 4096 ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hlen, hn_lo, hn_hi, hdst_bound, _hsrc_bound⟩
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ ptsTo rb.x1 dq srcBs ∗
      ptsToUninit rb.x0 rb.x2.toNat ∗ StackBelow rb.sp 0)
    (by sep_cancel) ?_
  have hx2_eq : rb.x2 = BitVec.ofNat 64 srcBs.length := hlen ▸ bv64_eq_ofNat_toNat rb.x2
  have hdst_bound' : rb.x0.toNat + srcBs.length ≤ 2 ^ 64 := by rwa [hlen]
  have hx4_eq : rb.x1 + rb.x2 = rb.x1 + BitVec.ofNat 64 srcBs.length := by rw [hx2_eq]
  have hx5_eq : rb.x0 + rb.x2 = rb.x0 + BitVec.ofNat 64 srcBs.length := by rw [hx2_eq]
  sym_steps 3
  sym_branch hgt128
  · rw [← hlen, dstPrefix_zero rb.x0 srcBs srcBs.length, hx4_eq, hx5_eq]
    refine Reaches.mono_pre ?_
      (memcpy_case_ge_129_simd rb (subPState rb.x2 128#64) hx2_eq hdst_bound' hn_lo hn_hi)
    sep_perm
  · exfalso
    have hle128 : srcBs.length ≤ 128 := hi_false_to_le (c := 128) (by decide) hlen hgt128
    omega

/-! ## 2. Sub-Atoms & Helpers for `c1'` Serialization (`+0xbc58 .. +0xbfd4`) -/

theorem ctx_decNeon (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl := by
  dsimp only [Kyber1024LoadedCtx]; sep_cancel

theorem spF_off_bnd {spF : BitVec 64} (hsp_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (off len : Nat) (hoff : off < 34800 := by decide) (h : off + len ≤ 34800 := by decide) :
    (spF + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hp64 : 2 ^ 64 = 18446744073709551616 := rfl
  rw [hp64] at hsp_va ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show off < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show spF.toNat + off < 18446744073709551616 by omega)]; omega

theorem bind_regs_head {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = r → Reaches onExit pc (regsOwn rb' ∗ R) post) :
    Reaches onExit pc (regsOwn r ∗ R) post := h r rfl

theorem enter_dec_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len : Nat) (bs : List (BitVec 8)) {P : SepProp} {post : BitVec 64 → SepProp}
    (hsub : Reaches onExit
      ((shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)) ∗ P) post)
    (hbs : bs = (kyberDecapsNeonAtom.bytes.drop start).take len := by decide +kernel)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (htot : start + len ≤ 59184 := by decide)
    (hrel : kyberDecapsNeonAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide +kernel)
    (hctx : P ⊢ Kyber1024LoadedCtx pl ∗ P := by
      (conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]); sep_frame) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start) P post := by
  have hsub' : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)) :=
    codeAtomLoaded_subslice_noRelocs kyberDecapsNeonAtom_bytes_len hbs hlen4 hstart4
      (by decide) htot hrel
  exact Reaches.mono_pre (hctx.trans (sepConj_mono_left P ((ctx_decNeon pl).trans hsub'))) hsub

theorem exit_dec_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len endOff : Nat) (bs : List (BitVec 8)) {R : SepProp} {post : BitVec 64 → SepProp}
    (hend : start + len = endOff := by rfl)
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 endOff) R post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + BitVec.ofNat 64 len)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)) ∗ R) post := by
  subst hend
  have hpc : (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)).atomAddr
      (subAtom idx bs).id + BitVec.ofNat 64 len =
      pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 (start + len) := by
    dsimp only [shiftPl]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hpc]; exact Reaches.mono_pre (sepConj_elim_right _ _) hcont

theorem merge_uninit_sp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (sp : BitVec 64) (m n k mn tot : Nat) {post : BitVec 64 → SepProp}
    (hmn : m + n = mn := by rfl) (htot : n + k = tot := by rfl)
    (hnk : n + k ≤ 2 ^ 64 := by decide)
    (hcont : Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 m) tot ∗ R) post)
    (hp : P ⊢ (ptsToUninit (sp + BitVec.ofNat 64 m) n ∗
      ptsToUninit (sp + BitVec.ofNat 64 mn) k) ∗ R := by
        try dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
        sep_frame; exact .rfl) :
    Reaches onExit pc P post := by
  subst hmn htot
  exact Reaches.mono_pre (hp.trans (by rw [← sp_uninit_split sp m n k hnk]; exact .rfl)) hcont

theorem compressAndEncode11_length {uBs : List (BitVec 8)} {f : Poly}
    (_huBs : uBs.length = 512) (hf : f.size = 256)
    (hbnd : PolyBounded16 1664 (bytesToPoly16 uBs)) (hrep : PolyRepresents (bytesToPoly16 uBs) f) :
    (compressAndEncode 11 f).length = 352 := by
  rw [← compressChunkVec_flatten_eq_compressAndEncode (d := 11)
        (Or.inr (Or.inr (Or.inr rfl))) hf
        (polyBounded16_imp_compress_bounds (by decide) hbnd) hrep]
  exact chunkPrefixBytes_length (stride := 22) _ (fun _ => byteEncodeChunkVec_length 11 _ _) 16

theorem ptsTo_split_8_504 (sp : BitVec 64) (off : Nat) {bs : List (BitVec 8)}
    (hbs : bs.length = 512) :
    ptsTo (sp + BitVec.ofNat 64 off) .full bs =
      (ptsTo (sp + BitVec.ofNat 64 off) .full (bs.take 8) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 8)) .full (bs.drop 8)) := by
  have ht : (bs.take 8).length = 8 := by simp [hbs]
  have hd : (bs.drop 8).length = 504 := by simp [hbs]
  conv_lhs => rw [← List.take_append_drop 8 bs]
  rw [ptsTo_append (by rw [ht, hd]; decide), ht, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ptsTo_merge_8_512 (sp : BitVec 64) (off : Nat) {hdr uBs : List (BitVec 8)}
    (hhdr : hdr.length = 8) (huBs : uBs.length = 512) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full hdr ∗
      ptsTo (sp + BitVec.ofNat 64 (off + 8)) .full uBs) =
    ptsTo (sp + BitVec.ofNat 64 off) .full (hdr ++ uBs) := by
  rw [ptsTo_append (by rw [hhdr, huBs]; decide), hhdr, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem ptsTo_merge4_512 (sp : BitVec 64) (off : Nat)
    {b0 b1 b2 b3 : List (BitVec 8)}
    (h0 : b0.length = 512) (h1 : b1.length = 512) (h2 : b2.length = 512) (h3 : b3.length = 512) :
    ptsTo (sp + BitVec.ofNat 64 off) .full (b0 ++ b1 ++ b2 ++ b3) =
      (ptsTo (sp + BitVec.ofNat 64 off) .full b0 ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 512)) .full b1 ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 1024)) .full b2 ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 1536)) .full b3) := by
  have h01 : (b0 ++ b1).length = 1024 := by simp [h0, h1]
  have h012 : (b0 ++ b1 ++ b2).length = 1536 := by simp [h0, h1, h2]
  rw [ptsTo_append (bs1 := b0 ++ b1 ++ b2) (bs2 := b3) (by rw [h012, h3]; decide), h012,
      ptsTo_append (bs1 := b0 ++ b1) (bs2 := b2) (by rw [h01, h2]; decide), h01,
      ptsTo_append (bs1 := b0) (bs2 := b1) (by rw [h0, h1]; decide), h0]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, sepConj_assoc]

theorem ptsTo_merge4_352 (sp : BitVec 64) (off : Nat)
    {c0 c1 c2 c3 : List (BitVec 8)}
    (h0 : c0.length = 352) (h1 : c1.length = 352) (h2 : c2.length = 352) (h3 : c3.length = 352) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full c0 ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 352)) .full c1 ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 704)) .full c2 ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 1056)) .full c3) =
    ptsTo (sp + BitVec.ofNat 64 off) .full (c0 ++ c1 ++ c2 ++ c3) := by
  have h01 : (c0 ++ c1).length = 704 := by simp [h0, h1]
  have h012 : (c0 ++ c1 ++ c2).length = 1056 := by simp [h0, h1, h2]
  symm
  rw [ptsTo_append (bs1 := c0 ++ c1 ++ c2) (bs2 := c3) (by rw [h012, h3]; decide), h012,
      ptsTo_append (bs1 := c0 ++ c1) (bs2 := c2) (by rw [h01, h2]; decide), h01,
      ptsTo_append (bs1 := c0) (bs2 := c1) (by rw [h0, h1]; decide), h0]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, sepConj_assoc]

@[expose] def c1Ser11Spills (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x9c0#64) .full (leBytes128 (dup4x32 10321340#32)) ∗
  ptsTo (sp + 0x9d0#64) .full (leBytes128 (dup4x32 1664#32)) ∗
  ptsTo (sp + 0x9e0#64) .full (leBytes128 (dup4x32 0x07fff800#32)) ∗
  ptsTo (sp + 0x9f0#64) .full (leBytes128 (dup8x16 3329#16))

@[expose] def C1LoopInvRegs (sp : BitVec 64) (k : Nat) (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x19 = sp + 0x30c0#64 ∧ rb.x20 = sp + 0x7770#64 ∧ rb.x21 = sp + 0x38f0#64 ∧
  rb.x23 = BitVec.ofNat 64 k ∧ rb.x24 = sp + 0x8170#64 ∧ rb.x25 = 0x160#64 ∧
  rb.x26 = sp + 0x84e0#64 ∧ rb.x27 = sp + 0x6100#64 ∧ rb.x29 = sp + 0x8830#64 ∧
  rb.simd.v8 = 0x0000000000000000ffff000000000000#128 ∧
  rb.simd.v9 = 0x00000000000000000000ffff0000ffff#128 ∧
  rb.simd.v10 = 0x0000000000000000fffffff9fffffff6#128 ∧
  rb.simd.v11 = 0x0000000000000000fffffffe00000000#128 ∧
  rb.simd.v12 = 0x00000000000000000007040100060300#128

private def c1CopyAllBytes : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0xbc58 0x24

private def c1SetupAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5641 }
    align := 4
    bytes := kyber_slice_bytes% kyberDecapsNeonAtom 0xbc80 0x0080
    relocs := slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom 0xbc80 0x0080 }

private theorem c1SetupAtom_ok :
    checkSubCodeAtom kyberDecapsNeonAtom c1SetupAtom 0xbc80 = true := by decide +kernel

private theorem ctx_c1Setup (pl : LinkPlacement) :
    let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id c1SetupAtom.id 0xbc80
    Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded c1SetupAtom plSub ∗ RODataAtomLoaded cst8_off118Atom plSub ∗
      RODataAtomLoaded cst8_off120Atom plSub ∗ RODataAtomLoaded cst8_off128Atom plSub := by
  intro plSub
  have hc : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded c1SetupAtom plSub :=
    (ctx_decNeon pl).trans (codeAtomLoaded_subAtom c1SetupAtom_ok)
  have hro0 : Kyber1024LoadedCtx pl ⊢ KyberDecapsRodataCtx pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  have hro : KyberDecapsRodataCtx pl ⊢
      RODataAtomLoaded cst8_off118Atom plSub ∗ RODataAtomLoaded cst8_off120Atom plSub ∗
      RODataAtomLoaded cst8_off128Atom plSub := by
    dsimp only [KyberDecapsRodataCtx, plSub]
    repeat rw [roDataAtomLoaded_shiftAtomPl_eq]
    sep_cancel
  conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
  exact sepConj_mono hc (hro0.trans hro)

/-! ## 3. Copy `u'[0..3]` & Setup (`+0xbc58 .. +0xbd00`) -/

section C1Setup
attribute [local irreducible] Kyber1024LoadedCtx

theorem step_c1_copy_and_setup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (rb : MachineRegs) {spF : BitVec 64}
    {uBs0 uBs1 uBs2 uBs3 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hrb_sp : rb.sp = spF) (hx19 : rb.x19 = spF + 0x30c0#64) (hx29 : rb.x29 = spF + 0x8830#64)
    (hu0 : uBs0.length = 512) (hu1 : uBs1.length = 512)
    (hu2 : uBs2.length = 512) (hu3 : uBs3.length = 512)
    (hcont : ∀ rb0 : MachineRegs, C1LoopInvRegs spF 0 rb0 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbd00#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow spF 1136 ∗
          c1Ser11Spills spF ∗
          ptsToUninit (spF + 0x38e0#64) 8 ∗ ptsTo (spF + 0x38e8#64) .full (leBytes64 4#64) ∗
          ptsTo (spF + 0x38f0#64) .full uBs0 ∗ ptsTo (spF + 0x3af0#64) .full uBs1 ∗
          ptsTo (spF + 0x3cf0#64) .full uBs2 ∗ ptsTo (spF + 0x3ef0#64) .full uBs3 ∗
          ptsTo (spF + 0x40f0#64) .full (leBytes64 0#64) ∗
          ptsToUninit (spF + 0x40f8#64) 0x2008 ∗
          ptsTo (spF + 0x7770#64) .full (uBs0.take 8) ∗
          ptsToUninit (spF + 0x7778#64) 0x7f8 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbc58#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsToUninit (spF + 0x9c0#64) 0x40 ∗
        ptsToUninit (spF + 0x38e0#64) 0x2820 ∗
        ptsTo (spF + 0x7770#64) .full uBs0 ∗ ptsTo (spF + 0x7970#64) .full uBs1 ∗
        ptsTo (spF + 0x7b70#64) .full uBs2 ∗ ptsTo (spF + 0x7d70#64) .full uBs3 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hall_len : (uBs0 ++ uBs1 ++ uBs2 ++ uBs3).length = 2048 := by simp [hu0, hu1, hu2, hu3]
  have hm7770 :
      (ptsTo (spF + 0x7770#64) .full uBs0 ∗ ptsTo (spF + 0x7970#64) .full uBs1 ∗
       ptsTo (spF + 0x7b70#64) .full uBs2 ∗ ptsTo (spF + 0x7d70#64) .full uBs3 ∗ R) =
      (ptsTo (spF + 0x7770#64) .full (uBs0 ++ uBs1 ++ uBs2 ++ uBs3) ∗ R) := by
    have hm := ptsTo_merge4_512 spF 0x7770 hu0 hu1 hu2 hu3
    dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hm
    rw [hm]; simp only [sepConj_assoc]
  rw [hm7770,
      sp_uninit_split spF 0x38e0 8 0x2818, sp_uninit_split spF 0x38e8 8 0x2810,
      sp_uninit_split spF 0x38f0 0x800 0x2010, sp_uninit_split spF 0x40f0 8 0x2008,
      show rb = { rb with sp := spF, x29 := spF + 0x8830#64 } by cases rb; simp_all]
  refine enter_dec_subAtom 5640 0xbc58 0x24 c1CopyAllBytes ?_
  ntt768_chunk_steps to 0x24
  refine exit_dec_subAtom 5640 0xbc58 0x24 0xbc7c c1CopyAllBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_head fun rbC hrbC => ?_
  have hsp_C : rbC.sp = spF := by subst hrbC; rfl
  have hx0_C : rbC.x0 = spF + 0x38f0#64 := by subst hrbC; rfl
  have hx1_C : rbC.x1 = spF + 0x7770#64 := by subst hrbC; rfl
  have hx2_C : rbC.x2 = 0x800#64 := by subst hrbC; rfl
  let frameC : SepProp :=
    ptsToUninit (spF + 0x9c0#64) 64 ∗
    ptsToUninit (spF + 0x38e0#64) 8 ∗ ptsToUninit (spF + 0x38e8#64) 8 ∗
    ptsToUninit (spF + 0x40f0#64) 8 ∗ ptsToUninit (spF + 0x40f8#64) 0x2008 ∗ R
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rbC ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x38f0#64) 2048 ∗
        ptsTo (spF + 0x7770#64) .full (uBs0 ++ uBs1 ++ uBs2 ++ uBs3) ∗ frameC))
    (Entails.of_eq (by dsimp only [frameC, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)) ?_
  refine step_call26_kyber (cap := 1136) (Frame := frameC)
    (r := { offset := 0xbc7c, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (memcpyUninitSpec_frameX30 .full (uBs0 ++ uBs1 ++ uBs2 ++ uBs3))
    (ctx_decNeon pl) (by decide +kernel) (hpl.veneer_decaps 0xbc7c) rfl
    (kyberCtx_memcpy_uninit_ok hpl .full (uBs0 ++ uBs1 ++ uBs2 ++ uBs3))
    (hndef := rfl) (hw0 := by decide +kernel) (hsp := by rw [hsp_C]; exact hsp_al)
    (hcap := by dsimp [memcpyUninitSpec]; decide)
    (hpre := by
      dsimp -zeta only [memcpyUninitSpec]
      rw [hsp_C, hx0_C, hx1_C, hx2_C, show (0x800#64 : BitVec 64).toNat = 2048 from rfl]
      have hφ : (uBs0 ++ uBs1 ++ uBs2 ++ uBs3).length = 2048 ∧
          (spF + 0x38f0#64).toNat + 2048 ≤ 2 ^ 64 ∧ (spF + 0x7770#64).toNat + 2048 ≤ 2 ^ 64 :=
        ⟨hall_len, spF_off_bnd hsp_va 0x38f0 2048, spF_off_bnd hsp_va 0x7770 2048⟩
      sep_frame)
    (hcont := fun rbS hcsS => ?_)
  dsimp only [memcpyUninitSpec, frameC]
  apply Reaches.assert_pure (φ := rbS.x0 = rbC.x0) (by sep_cancel)
  intro _
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rbS ∗ StackBelow rbC.sp 1136 ∗
      ptsTo rbC.x0 .full (uBs0 ++ uBs1 ++ uBs2 ++ uBs3) ∗
      ptsTo rbC.x1 .full (uBs0 ++ uBs1 ++ uBs2 ++ uBs3) ∗
      ptsToUninit (spF + 0x9c0#64) 64 ∗
      ptsToUninit (spF + 0x38e0#64) 8 ∗ ptsToUninit (spF + 0x38e8#64) 8 ∗
      ptsToUninit (spF + 0x40f0#64) 8 ∗ ptsToUninit (spF + 0x40f8#64) 0x2008 ∗ R)
    (by sep_cancel) ?_
  rw [hsp_C, hx0_C, hx1_C, ptsTo_merge4_512 spF 0x38f0 hu0 hu1 hu2 hu3,
      ptsTo_merge4_512 spF 0x7770 hu0 hu1 hu2 hu3, ptsTo_split_8_504 spF 0x7770 hu0]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine forget_ptsTo_at (addr := spF + 0x7778#64) (bs := uBs0.drop 8) ?_
  refine forget_ptsTo_at (addr := spF + 0x7970#64) (bs := uBs1) ?_
  refine forget_ptsTo_at (addr := spF + 0x7b70#64) (bs := uBs2) ?_
  refine forget_ptsTo_at (addr := spF + 0x7d70#64) (bs := uBs3) ?_
  rw [show (uBs0.drop 8).length = 504 by simp [hu0], hu1, hu2, hu3]
  refine merge_uninit_sp spF 0x7b70 512 512 0x7d70 1024 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x7970 512 1024 0x7b70 1536 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x7778 504 1536 0x7970 0x7f8 rfl rfl (by decide) ?_
  let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id c1SetupAtom.id 0xbc80
  have hpc_in : pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 (0xbc7c + 4) =
      plSub.atomAddr c1SetupAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  have hsp_S : rbS.sp = spF := by rw [hcsS.sp_eq]; subst hrbC; rfl
  have hx19_S : rbS.x19 = spF + 0x30c0#64 := by rw [hcsS.x19_eq]; subst hrbC; exact hx19
  have hx20_S : rbS.x20 = spF + 0x7770#64 := by rw [hcsS.x20_eq]; subst hrbC; rfl
  have hx21_S : rbS.x21 = spF + 0x38f0#64 := by rw [hcsS.x21_eq]; subst hrbC; rfl
  have hx29_S : rbS.x29 = spF + 0x8830#64 := by rw [hcsS.x29_eq]; subst hrbC; rfl
  rw [hpc_in, ptsToUninit_eq_uninitSlots spF 0x9c0 16 4 (by decide),
      show rbS = { rbS with
        sp := spF, x19 := spF + 0x30c0#64, x20 := spF + 0x7770#64,
        x21 := spF + 0x38f0#64, x29 := spF + 0x8830#64 }
      by cases rbS; simp_all]
  refine Reaches.mono_pre
    (AtomSep.extract_pers ((by sep_cancel : _ ⊢ Kyber1024LoadedCtx pl).trans (ctx_c1Setup pl))) ?_
  dsimp only [uninitSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  simp only [sepConj_emp, sepConj_assoc]
  ntt768_chunk_steps (chunk := 32, maxChunks := 2) to 0x80
  refine bind_regs_code fun rb0 hrb0 => ?_
  have hpc_out : plSub.atomAddr c1SetupAtom.id + 0x80#64 =
      pl.atomAddr kyberDecapsNeonAtom.id + 0xbd00#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]
    exact AtomSep.atomAddr_add_off_add (pl.atomAddr kyberDecapsNeonAtom.id) 0xbc80 0x80
  rw [hpc_out]
  refine Reaches.mono_pre (sepConj_elim_right (CodeAtomLoaded c1SetupAtom plSub) _) ?_
  refine Reaches.mono_pre
    (P' := (RODataAtomLoaded cst8_off118Atom plSub ∗ RODataAtomLoaded cst8_off120Atom plSub ∗
      RODataAtomLoaded cst8_off128Atom plSub) ∗ _)
    (by sep_frame; exact .rfl) ?_
  refine Reaches.mono_pre (sepConj_elim_right _ _) ?_
  have hinv : C1LoopInvRegs spF 0 rb0 := by
    rw [hrb0]; unfold C1LoopInvRegs; dsimp only
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, ?_, rfl,
      by decide, by decide, ?_, ?_, ?_⟩
    · change (spF + 32768#64) + 368#64 = spF + 33136#64; rw [BitVec.add_assoc]; rfl
    · change (spF + 32768#64) + 1248#64 = spF + 34016#64; rw [BitVec.add_assoc]; rfl
    · change (spF + 24576#64) + 256#64 = spF + 24832#64; rw [BitVec.add_assoc]; rfl
    · rw [cst8_off118_word64]; decide
    · rw [cst8_off120_word64]; decide
    · rw [cst8_off128_word64]; decide
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre ?_ (hcont rb0 hinv)
  dsimp only [c1Ser11Spills, dup8x16, dup4x32]
  sep_perm

end C1Setup

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0b
