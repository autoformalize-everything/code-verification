/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0b -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust.Proofs.Contracts
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base

/-!
# 4-Iteration `c1'` 11-Bit Compression & Serialization Loop (`KyberDecapsUV0c`)

Verifies `kyberDecapsNeonAtom` `+0xbc58 .. +0xbfd4` (`step_decaps_c1_ser11`), composing
`KyberDecapsUV0b.step_c1_copy_and_setup` with 4 iterations of `step_c1_ser11_iter`
(`+0xbd00 .. +0xbfd4`) to serialize `c1' = (List.range 4).flatMap (fun k =>
compressAndEncode 11 (uSpec.getD k #[]))` (`1408` B) at `spF + 0x6100#64` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0c

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (Entails MachineRegs Reaches SepProp StackBelow pers_dup ptsTo ptsTo_append
  ptsTo_nil ptsToUninit pure_intro regsOwn sepConj_assoc sepConj_elim_right
  sepConj_emp sepConj_mono)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open CryptoGames.MLKEM (Poly bytesToPoly16 compressAndEncode)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom uninitSlots ptsToUninit_eq_uninitSlots dup4x32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Ser11 (dec_ser11_loop_bdc4)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (
  sp_uninit_split rw_sep_at forget_ptsTo_at
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (step_call26_kyber)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self checkSubCodeAtom codeAtomLoaded_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0b (
  memcpyUninitSimdSpec memcpyUninitSimdSpec_frameX30 extract_memcpy_simd_pure
  kyberCtx_memcpy_uninit_simd_ok
  ctx_decNeon spF_off_bnd bind_regs_head enter_dec_subAtom exit_dec_subAtom
  merge_uninit_sp compressAndEncode11_length ptsTo_split_8_504 ptsTo_merge_8_512
  ptsTo_merge4_352 c1Ser11Spills C1LoopInvRegs step_c1_copy_and_setup
)

/-! ## 1. Sub-Atoms & Zero-Slot Demotion Helpers -/

private def c1Mc1Bytes : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0xbd00 0x14
private def c1Mc2Bytes : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0xbd18 0x14
private def c1Mc3Bytes : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0xbd30 0x10
private def c1PreSerBytes : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0xbd44 0x80
private def c1Mc4Bytes : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0xbfa0 0x14
private def c1Mc5Bytes : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0xbfb8 0x10

private def c1LoopSpanAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5648 }
    align := 4
    bytes := kyber_slice_bytes% kyberDecapsNeonAtom 0xbd00 0x02d4
    relocs := slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom 0xbd00 0x02d4 }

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

private theorem c1Win_eq :
    c1LoopSpanAtom.bytes = (kyberDecapsNeonAtom.bytes.drop 0xbd00).take 0x2d4 :=
  fast_slice_eq rfl rfl

private theorem c1Win_len : c1LoopSpanAtom.bytes.length = 0x2d4 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem c1_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0xbd00 ≤ start := by decide)
    (hbnd : start - 0xbd00 + len ≤ 0x2d4 := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0xbd00) c1LoopSpanAtom.bytes)).isSome = true := by rfl) :
    sub = (kyberDecapsNeonAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := c1LoopSpanAtom.bytes) (start := start - 0xbd00) (len := len) hlen hm
  rw [c1Win_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0xbd00 + (start - 0xbd00) = start by omega] at hsub
  exact hsub

private theorem c1_call26_word {off : Nat}
    (hge : 0xbd00 ≤ off := by decide)
    (hbnd : off - 0xbd00 + 4 ≤ 0x2d4 := by decide)
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off - 0xbd00) c1LoopSpanAtom.bytes) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    Arm64.word32OfBytesLE kyberDecapsNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  have htake := c1_slice_eq (sub := (c1LoopSpanAtom.bytes.drop (off - 0xbd00)).take 4) (start := off) (len := 4)
    hge hbnd
    (by rw [AtomSep.Process.fastLenBytes_eq_length, List.length_take, List.length_drop, c1Win_len]; omega)
    (by
      rw [AtomSep.Process.fastDropBytes_eq_drop]
      have hpre := AtomSep.Process.fastMatchBytes_of_prefix
        ((c1LoopSpanAtom.bytes.drop (off - 0xbd00)).take 4) ((c1LoopSpanAtom.bytes.drop (off - 0xbd00)).drop 4)
      rw [List.take_append_drop] at hpre
      rw [hpre]; rfl)
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      Arm64.word32OfBytesLE xs k = Arm64.word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [Arm64.word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw kyberDecapsNeonAtom.bytes off, ← htake, ← hw c1LoopSpanAtom.bytes (off - 0xbd00),
      ← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private theorem c1LoopSpanAtom_ok :
    checkSubCodeAtom kyberDecapsNeonAtom c1LoopSpanAtom 0xbd00 = true := by decide +kernel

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

/-! ## 2. Single-Iteration `step_c1_ser11_iter` (`+0xbd00 .. +0xbfd4`) -/

section C1Iter
attribute [local irreducible] Kyber1024LoadedCtx compressAndEncode

private theorem step_c1_ser11_iter_post {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (k : Nat) (hk : k < 4)
    (rbS11 : MachineRegs) {spF : BitVec 64} {uBs : List (BitVec 8)} {uSpec : Poly}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hinvS : C1LoopInvRegs spF (k + 1) rbS11)
    (hx22S : rbS11.x22 = BitVec.ofNat 64 (352 * k))
    (hc1_len : (compressAndEncode 11 uSpec).length = 352)
    (hcont : ∀ rb' : MachineRegs, C1LoopInvRegs spF (k + 1) rb' →
      Reaches onExit
        (if k + 1 < 4 then pl.atomAddr kyberDecapsNeonAtom.id + 0xbd00#64
         else pl.atomAddr kyberDecapsNeonAtom.id + 0xbfd4#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spF 1136 ∗
          c1Ser11Spills spF ∗
          ptsTo (spF + BitVec.ofNat 64 (0x38f0 + 512 * k)) .full uBs ∗
          ptsTo (spF + BitVec.ofNat 64 (0x6100 + 352 * k)) .full (compressAndEncode 11 uSpec) ∗
          ptsTo (spF + 0x7770#64) .full (uBs.take 8) ∗
          ptsToUninit (spF + 0x7778#64) 512 ∗
          ptsToUninit (spF + 0x8170#64) 520 ∗
          ptsToUninit (spF + 0x8380#64) 352 ∗
          ptsToUninit (spF + 0x84e0#64) 352 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbfa0#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rbS11 ∗ StackBelow spF 1136 ∗
        c1Ser11Spills spF ∗
        ptsTo (spF + BitVec.ofNat 64 (0x38f0 + 512 * k)) .full uBs ∗
        ptsToUninit (spF + BitVec.ofNat 64 (0x6100 + 352 * k)) 352 ∗
        ptsTo (spF + 0x7770#64) .full (uBs.take 8) ∗
        ptsToUninit (spF + 0x7778#64) 512 ∗
        ptsToUninit (spF + 0x8170#64) 520 ∗
        ptsToUninit (spF + 0x8380#64) 352 ∗
        ptsTo (spF + 0x84e0#64) .full (compressAndEncode 11 uSpec) ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  rcases hinvS with ⟨hsp_S, hx19_S, hx20_S, hx21_S, hx23_S, hx24_S, hx25_S, hx26_S, hx27_S,
    hx29_S, hv8_S, hv9_S, hv10_S, hv11_S, hv12_S⟩
  -- 6. `bfa0..bfb4`: `memcpy(spF + 0x8380, spF + 0x84e0, 352)`
  rw [show rbS11 = { rbS11 with sp := spF } by cases rbS11; dsimp only at hsp_S; subst hsp_S; rfl]
  refine enter_dec_subAtom 5646 0xbfa0 0x14 c1Mc4Bytes (hbs := c1_slice_eq) ?_
  ntt768_chunk_steps to 0x14
  refine exit_dec_subAtom 5646 0xbfa0 0x14 0xbfb4 c1Mc4Bytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_head fun rbA4 hrbA4 => ?_
  have hx0_4 : rbA4.x0 = spF + 0x8380#64 := by subst hrbA4; rfl
  have hx1_4 : rbA4.x1 = spF + 0x84e0#64 := by subst hrbA4; rfl
  have hx2_4 : rbA4.x2 = 0x160#64 := by subst hrbA4; rfl
  have hsp_4 : rbA4.sp = spF := by subst hrbA4; rfl
  let frame4 : SepProp :=
    c1Ser11Spills spF ∗ ptsTo (spF + BitVec.ofNat 64 (0x38f0 + 512 * k)) .full uBs ∗
    ptsToUninit (spF + BitVec.ofNat 64 (0x6100 + 352 * k)) 352 ∗
    ptsTo (spF + 0x7770#64) .full (uBs.take 8) ∗ ptsToUninit (spF + 0x7778#64) 512 ∗
    ptsToUninit (spF + 0x8170#64) 520 ∗ R
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rbA4 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x8380#64) 352 ∗
        ptsTo (spF + 0x84e0#64) .full (compressAndEncode 11 uSpec) ∗ frame4))
    (Entails.of_eq (by dsimp only [frame4, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)) ?_
  refine step_call26_kyber (cap := 1136) (Frame := frame4)
    (r := { offset := 0xbfb4, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (memcpyUninitSimdSpec_frameX30 .full (compressAndEncode 11 uSpec))
    (ctx_decNeon pl) (by decide +kernel) (hpl.veneer_decaps 0xbfb4) rfl
    (kyberCtx_memcpy_uninit_simd_ok hpl .full (compressAndEncode 11 uSpec))
    (hndef := rfl) (hw0 := c1_call26_word) (hsp := by rw [hsp_4]; exact hsp_al)
    (hcap := by dsimp [memcpyUninitSimdSpec]; decide)
    (hpre := by
      dsimp -zeta only [memcpyUninitSimdSpec]
      rw [hsp_4, hx0_4, hx1_4, hx2_4, show (0x160#64 : BitVec 64).toNat = 352 from rfl]
      have hφ : (compressAndEncode 11 uSpec).length = 352 ∧
          129 ≤ (compressAndEncode 11 uSpec).length ∧
          (compressAndEncode 11 uSpec).length ≤ 4096 ∧
          (spF + 0x8380#64).toNat + 352 ≤ 2 ^ 64 ∧ (spF + 0x84e0#64).toNat + 352 ≤ 2 ^ 64 :=
        ⟨hc1_len, by omega, by omega, spF_off_bnd hsp_va 0x8380 352, spF_off_bnd hsp_va 0x84e0 352⟩
      sep_frame)
    (hcont := fun rb4 hcs4 => extract_memcpy_simd_pure fun ⟨_, hsimd4⟩ => ?_)
  dsimp only [frame4]
  rw [hsp_4, hx0_4, hx1_4]
  refine forget_ptsTo_at (addr := spF + 0x84e0#64) (bs := compressAndEncode 11 uSpec) ?_
  rw [hc1_len]
  -- 7. `bfb8..bfc8`: `memcpy(spF + 0x6100 + 352 * k, spF + 0x8380, 352)`
  have hsp_r4 : rb4.sp = spF := by rw [hcs4.sp_eq]; exact hsp_4
  have hx22_r4 : rb4.x22 = BitVec.ofNat 64 (352 * k) := by
    rw [hcs4.x22_eq]; subst hrbA4; exact hx22S
  have hx27_r4 : rb4.x27 = spF + 0x6100#64 := by
    rw [hcs4.x27_eq]; subst hrbA4; exact hx27_S
  have hc1Dst_eq : (spF + 0x6100#64) + BitVec.ofNat 64 (352 * k) =
      spF + BitVec.ofNat 64 (0x6100 + 352 * k) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show rb4 = { rb4 with sp := spF, x22 := BitVec.ofNat 64 (352 * k), x27 := spF + 0x6100#64 }
      by cases rb4; dsimp only at hsp_r4 hx22_r4 hx27_r4; subst hsp_r4 hx22_r4 hx27_r4; rfl]
  refine enter_dec_subAtom 5647 0xbfb8 0x10 c1Mc5Bytes (hbs := c1_slice_eq) ?_
  ntt768_chunk_steps to 0x10
  refine exit_dec_subAtom 5647 0xbfb8 0x10 0xbfc8 c1Mc5Bytes rfl ?_
  simp only [hadd_norm]
  refine bind_regs_head fun rbA5 hrbA5 => ?_
  have hx0_5 : rbA5.x0 = spF + BitVec.ofNat 64 (0x6100 + 352 * k) := by
    subst hrbA5; exact hc1Dst_eq
  have hx1_5 : rbA5.x1 = spF + 0x8380#64 := by
    subst hrbA5; dsimp only; rw [BitVec.add_assoc]; rfl
  have hx2_5 : rbA5.x2 = 0x160#64 := by subst hrbA5; rfl
  have hsp_5 : rbA5.sp = spF := by subst hrbA5; rfl
  let frame5 : SepProp :=
    c1Ser11Spills spF ∗ ptsTo (spF + BitVec.ofNat 64 (0x38f0 + 512 * k)) .full uBs ∗
    ptsTo (spF + 0x7770#64) .full (uBs.take 8) ∗ ptsToUninit (spF + 0x7778#64) 512 ∗
    ptsToUninit (spF + 0x8170#64) 520 ∗ ptsToUninit (spF + 0x84e0#64) 352 ∗ R
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rbA5 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + BitVec.ofNat 64 (0x6100 + 352 * k)) 352 ∗
        ptsTo (spF + 0x8380#64) .full (compressAndEncode 11 uSpec) ∗ frame5))
    (Entails.of_eq (by dsimp only [frame5]; sep_perm)) ?_
  refine step_call26_kyber (cap := 1136) (Frame := frame5)
    (r := { offset := 0xbfc8, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (memcpyUninitSimdSpec_frameX30 .full (compressAndEncode 11 uSpec))
    (ctx_decNeon pl) (by decide +kernel) (hpl.veneer_decaps 0xbfc8) rfl
    (kyberCtx_memcpy_uninit_simd_ok hpl .full (compressAndEncode 11 uSpec))
    (hndef := rfl) (hw0 := c1_call26_word) (hsp := by rw [hsp_5]; exact hsp_al)
    (hcap := by dsimp [memcpyUninitSimdSpec]; decide)
    (hpre := by
      dsimp -zeta only [memcpyUninitSimdSpec]
      rw [hsp_5, hx0_5, hx1_5, hx2_5, show (0x160#64 : BitVec 64).toNat = 352 from rfl]
      have hφ : (compressAndEncode 11 uSpec).length = 352 ∧
          129 ≤ (compressAndEncode 11 uSpec).length ∧
          (compressAndEncode 11 uSpec).length ≤ 4096 ∧
          (spF + BitVec.ofNat 64 (0x6100 + 352 * k)).toNat + 352 ≤ 2 ^ 64 ∧
          (spF + 0x8380#64).toNat + 352 ≤ 2 ^ 64 :=
        ⟨hc1_len, by omega, by omega,
         spF_off_bnd hsp_va (0x6100 + 352 * k) 352 (by omega) (by omega),
         spF_off_bnd hsp_va 0x8380 352⟩
      sep_frame)
    (hcont := fun rb5 hcs5 => extract_memcpy_simd_pure fun ⟨_, hsimd5⟩ => ?_)
  dsimp only [frame5]
  rw [hsp_5, hx0_5, hx1_5]
  refine forget_ptsTo_at (addr := spF + 0x8380#64) (bs := compressAndEncode 11 uSpec) ?_
  rw [hc1_len]
  -- 8. `bfcc..bfd4`: `cmp x23, #0x4; b.ne 0xbd00` via `c1LoopSpanAtom` (`+0x2cc..+0x2d4`)
  let plSpan := shiftAtomPl pl kyberDecapsNeonAtom.id c1LoopSpanAtom.id 0xbd00
  have hpc_span : pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 (0xbfc8 + 4) =
      plSpan.atomAddr c1LoopSpanAtom.id + 0x2cc#64 := by
    dsimp only [plSpan]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  have hsp_r5 : rb5.sp = spF := by rw [hcs5.sp_eq]; exact hsp_5
  have hx19_r5 : rb5.x19 = spF + 0x30c0#64 := by
    rw [hcs5.x19_eq]; subst hrbA5; dsimp only; rw [hcs4.x19_eq]; subst hrbA4; exact hx19_S
  have hx20_r5 : rb5.x20 = spF + 0x7770#64 := by
    rw [hcs5.x20_eq]; subst hrbA5; dsimp only; rw [hcs4.x20_eq]; subst hrbA4; exact hx20_S
  have hx21_r5 : rb5.x21 = spF + 0x38f0#64 := by
    rw [hcs5.x21_eq]; subst hrbA5; dsimp only; rw [hcs4.x21_eq]; subst hrbA4; exact hx21_S
  have hx23_r5 : rb5.x23 = BitVec.ofNat 64 (k + 1) := by
    rw [hcs5.x23_eq]; subst hrbA5; dsimp only; rw [hcs4.x23_eq]; subst hrbA4; exact hx23_S
  have hx24_r5 : rb5.x24 = spF + 0x8170#64 := by
    rw [hcs5.x24_eq]; subst hrbA5; dsimp only; rw [hcs4.x24_eq]; subst hrbA4; exact hx24_S
  have hx25_r5 : rb5.x25 = 0x160#64 := by
    rw [hcs5.x25_eq]; subst hrbA5; dsimp only; rw [hcs4.x25_eq]; subst hrbA4; exact hx25_S
  have hx26_r5 : rb5.x26 = spF + 0x84e0#64 := by
    rw [hcs5.x26_eq]; subst hrbA5; dsimp only; rw [hcs4.x26_eq]; subst hrbA4; exact hx26_S
  have hx27_r5 : rb5.x27 = spF + 0x6100#64 := by rw [hcs5.x27_eq]; subst hrbA5; rfl
  have hx29_r5 : rb5.x29 = spF + 0x8830#64 := by
    rw [hcs5.x29_eq]; subst hrbA5; dsimp only; rw [hcs4.x29_eq]; subst hrbA4; exact hx29_S
  have hsimd_r5 : rb5.simd = rbS11.simd := by
    rw [hsimd5, show rbA5.simd = rb4.simd by subst hrbA5; rfl,
        hsimd4, show rbA4.simd = rbS11.simd by subst hrbA4; rfl]
  rw [hpc_span, show rb5 = { rb5 with sp := spF, x23 := BitVec.ofNat 64 (k + 1) }
      by cases rb5; dsimp only at hsp_r5 hx23_r5; subst hsp_r5 hx23_r5; rfl]
  refine Reaches.mono_pre
    (AtomSep.extract_pers ((by sep_cancel : _ ⊢ Kyber1024LoadedCtx pl).trans
      ((ctx_decNeon pl).trans (codeAtomLoaded_subAtom c1LoopSpanAtom_ok)))) ?_
  ntt768_chunk_steps to 0x2d0
  sym_branch hbr_end
  · have hklt : k + 1 < 4 := by
      by_contra hge
      have hk3 : k = 3 := by omega
      subst hk3; cases hbr_end
    simp only [hklt, ↓reduceIte] at hcont
    have hpc0 : plSpan.atomAddr c1LoopSpanAtom.id + 0#64 =
        pl.atomAddr kyberDecapsNeonAtom.id + 0xbd00#64 := by
      dsimp only [plSpan]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
    rw [hpc0]
    refine bind_regs_code fun rbEnd hrbEnd => ?_
    refine Reaches.mono_pre (sepConj_elim_right (CodeAtomLoaded c1LoopSpanAtom plSpan) _) ?_
    have hinv_end : C1LoopInvRegs spF (k + 1) rbEnd := by
      subst hrbEnd
      exact ⟨rfl, hx19_r5, hx20_r5, hx21_r5, rfl, hx24_r5, hx25_r5, hx26_r5, hx27_r5, hx29_r5,
        by dsimp only; rw [hsimd_r5]; exact hv8_S, by dsimp only; rw [hsimd_r5]; exact hv9_S,
        by dsimp only; rw [hsimd_r5]; exact hv10_S, by dsimp only; rw [hsimd_r5]; exact hv11_S,
        by dsimp only; rw [hsimd_r5]; exact hv12_S⟩
    exact Reaches.mono_pre (by sep_perm) (hcont rbEnd hinv_end)
  · have hknot : ¬ (k + 1 < 4) := by
      intro hlt
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> cases hbr_end
    simp only [hknot, ↓reduceIte] at hcont
    have hpc4 : plSpan.atomAddr c1LoopSpanAtom.id + 0x2d4#64 =
        pl.atomAddr kyberDecapsNeonAtom.id + 0xbfd4#64 := by
      dsimp only [plSpan]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
    rw [hpc4]
    refine bind_regs_code fun rbEnd hrbEnd => ?_
    refine Reaches.mono_pre (sepConj_elim_right (CodeAtomLoaded c1LoopSpanAtom plSpan) _) ?_
    have hinv_end : C1LoopInvRegs spF (k + 1) rbEnd := by
      subst hrbEnd
      exact ⟨rfl, hx19_r5, hx20_r5, hx21_r5, rfl, hx24_r5, hx25_r5, hx26_r5, hx27_r5, hx29_r5,
        by dsimp only; rw [hsimd_r5]; exact hv8_S, by dsimp only; rw [hsimd_r5]; exact hv9_S,
        by dsimp only; rw [hsimd_r5]; exact hv10_S, by dsimp only; rw [hsimd_r5]; exact hv11_S,
        by dsimp only; rw [hsimd_r5]; exact hv12_S⟩
    exact Reaches.mono_pre (by sep_perm) (hcont rbEnd hinv_end)

theorem step_c1_ser11_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (k : Nat) (hk : k < 4)
    (rb : MachineRegs) {spF : BitVec 64} {hdr8 uBs : List (BitVec 8)} {uSpec : Poly}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hinv : C1LoopInvRegs spF k rb)
    (hhdr : hdr8.length = 8) (huBs : uBs.length = 512) (huSpec : uSpec.size = 256)
    (hbnd : PolyBounded16 1664 (bytesToPoly16 uBs))
    (hrep : PolyRepresents (bytesToPoly16 uBs) uSpec)
    (hcont : ∀ rb' : MachineRegs, C1LoopInvRegs spF (k + 1) rb' →
      Reaches onExit
        (if k + 1 < 4 then pl.atomAddr kyberDecapsNeonAtom.id + 0xbd00#64
         else pl.atomAddr kyberDecapsNeonAtom.id + 0xbfd4#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow spF 1136 ∗
          c1Ser11Spills spF ∗
          ptsTo (spF + BitVec.ofNat 64 (0x38f0 + 512 * k)) .full uBs ∗
          ptsTo (spF + BitVec.ofNat 64 (0x6100 + 352 * k)) .full (compressAndEncode 11 uSpec) ∗
          ptsTo (spF + 0x7770#64) .full (uBs.take 8) ∗
          ptsToUninit (spF + 0x7778#64) 512 ∗
          ptsToUninit (spF + 0x8170#64) 520 ∗
          ptsToUninit (spF + 0x8380#64) 352 ∗
          ptsToUninit (spF + 0x84e0#64) 352 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbd00#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        c1Ser11Spills spF ∗
        ptsTo (spF + BitVec.ofNat 64 (0x38f0 + 512 * k)) .full uBs ∗
        ptsToUninit (spF + BitVec.ofNat 64 (0x6100 + 352 * k)) 352 ∗
        ptsTo (spF + 0x7770#64) .full hdr8 ∗
        ptsToUninit (spF + 0x7778#64) 512 ∗
        ptsToUninit (spF + 0x8170#64) 520 ∗
        ptsToUninit (spF + 0x8380#64) 352 ∗
        ptsToUninit (spF + 0x84e0#64) 352 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  rcases hinv with ⟨hsp0, hx19_0, hx20_0, hx21_0, hx23_0, hx24_0, hx25_0, hx26_0, hx27_0, hx29_0,
    hv8_0, hv9_0, hv10_0, hv11_0, hv12_0⟩
  have h520_len : (hdr8 ++ uBs).length = 520 := by simp [hhdr, huBs]
  have hc1_len : (compressAndEncode 11 uSpec).length = 352 :=
    compressAndEncode11_length huBs huSpec hbnd hrep
  have huSrc_eq : (spF + 0x38f0#64) + (BitVec.ofNat 64 k <<< 9) =
      spF + BitVec.ofNat 64 (0x38f0 + 512 * k) := by
    rw [BitVec.add_assoc]; congr 1
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hk1_eq : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  -- 1. `bd00..bd14`: `memcpy(spF + 0x7778, uSrc, 512)`
  rw [show rb = { rb with
        sp := spF, x20 := spF + 0x7770#64, x21 := spF + 0x38f0#64,
        x23 := BitVec.ofNat 64 k, x24 := spF + 0x8170#64, x25 := 0x160#64,
        x26 := spF + 0x84e0#64, x27 := spF + 0x6100#64, x29 := spF + 0x8830#64 }
      by cases rb; simp_all]
  refine enter_dec_subAtom 5642 0xbd00 0x14 c1Mc1Bytes (hbs := c1_slice_eq) ?_
  ntt768_chunk_steps to 0x14
  refine exit_dec_subAtom 5642 0xbd00 0x14 0xbd14 c1Mc1Bytes rfl ?_
  simp only [hadd_norm]
  refine bind_regs_head fun rbA1 hrbA1 => ?_
  have hx0_1 : rbA1.x0 = spF + 0x7778#64 := by
    subst hrbA1; dsimp only; rw [BitVec.add_assoc]; rfl
  have hx1_1 : rbA1.x1 = spF + BitVec.ofNat 64 (0x38f0 + 512 * k) := by
    subst hrbA1; exact huSrc_eq
  have hx2_1 : rbA1.x2 = 0x200#64 := by subst hrbA1; rfl
  have hsp_1 : rbA1.sp = spF := by subst hrbA1; rfl
  let frame1 : SepProp :=
    c1Ser11Spills spF ∗ ptsToUninit (spF + BitVec.ofNat 64 (0x6100 + 352 * k)) 352 ∗
    ptsTo (spF + 0x7770#64) .full hdr8 ∗ ptsToUninit (spF + 0x8170#64) 520 ∗
    ptsToUninit (spF + 0x8380#64) 352 ∗ ptsToUninit (spF + 0x84e0#64) 352 ∗ R
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rbA1 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x7778#64) 512 ∗
        ptsTo (spF + BitVec.ofNat 64 (0x38f0 + 512 * k)) .full uBs ∗ frame1))
    (Entails.of_eq (by dsimp only [frame1]; sep_perm)) ?_
  refine step_call26_kyber (cap := 1136) (Frame := frame1)
    (r := { offset := 0xbd14, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (memcpyUninitSimdSpec_frameX30 .full uBs)
    (ctx_decNeon pl) (by decide +kernel) (hpl.veneer_decaps 0xbd14) rfl
    (kyberCtx_memcpy_uninit_simd_ok hpl .full uBs)
    (hndef := rfl) (hw0 := c1_call26_word) (hsp := by rw [hsp_1]; exact hsp_al)
    (hcap := by dsimp [memcpyUninitSimdSpec]; decide)
    (hpre := by
      dsimp -zeta only [memcpyUninitSimdSpec]
      rw [hsp_1, hx0_1, hx1_1, hx2_1, show (0x200#64 : BitVec 64).toNat = 512 from rfl]
      have hφ : uBs.length = 512 ∧ 129 ≤ uBs.length ∧ uBs.length ≤ 4096 ∧
          (spF + 0x7778#64).toNat + 512 ≤ 2 ^ 64 ∧
          (spF + BitVec.ofNat 64 (0x38f0 + 512 * k)).toNat + 512 ≤ 2 ^ 64 :=
        ⟨huBs, by omega, by omega, spF_off_bnd hsp_va 0x7778 512,
         spF_off_bnd hsp_va (0x38f0 + 512 * k) 512 (by omega) (by omega)⟩
      sep_frame)
    (hcont := fun rb1 hcs1 => extract_memcpy_simd_pure fun ⟨_, hsimd1⟩ => ?_)
  dsimp only [frame1]
  rw [hsp_1, hx0_1, hx1_1]
  refine rw_sep_at (ptsTo_merge_8_512 spF 0x7770 hhdr huBs) ?_
  -- 2. `bd18..bd2c`: `memcpy(spF + 0x8170, spF + 0x7770, 520)`
  have hsp_r1 : rb1.sp = spF := by rw [hcs1.sp_eq]; exact hsp_1
  rw [show rb1 = { rb1 with sp := spF } by cases rb1; simp_all]
  refine enter_dec_subAtom 5643 0xbd18 0x14 c1Mc2Bytes (hbs := c1_slice_eq) ?_
  ntt768_chunk_steps to 0x14
  refine exit_dec_subAtom 5643 0xbd18 0x14 0xbd2c c1Mc2Bytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_head fun rbA2 hrbA2 => ?_
  have hx0_2 : rbA2.x0 = spF + 0x8170#64 := by subst hrbA2; rfl
  have hx1_2 : rbA2.x1 = spF + 0x7770#64 := by subst hrbA2; rfl
  have hx2_2 : rbA2.x2 = 0x208#64 := by subst hrbA2; rfl
  have hsp_2 : rbA2.sp = spF := by subst hrbA2; rfl
  let frame2 : SepProp :=
    c1Ser11Spills spF ∗ ptsTo (spF + BitVec.ofNat 64 (0x38f0 + 512 * k)) .full uBs ∗
    ptsToUninit (spF + BitVec.ofNat 64 (0x6100 + 352 * k)) 352 ∗
    ptsToUninit (spF + 0x8380#64) 352 ∗ ptsToUninit (spF + 0x84e0#64) 352 ∗ R
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rbA2 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x8170#64) 520 ∗
        ptsTo (spF + 0x7770#64) .full (hdr8 ++ uBs) ∗ frame2))
    (Entails.of_eq (by dsimp only [frame2, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)) ?_
  refine step_call26_kyber (cap := 1136) (Frame := frame2)
    (r := { offset := 0xbd2c, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (memcpyUninitSimdSpec_frameX30 .full (hdr8 ++ uBs))
    (ctx_decNeon pl) (by decide +kernel) (hpl.veneer_decaps 0xbd2c) rfl
    (kyberCtx_memcpy_uninit_simd_ok hpl .full (hdr8 ++ uBs))
    (hndef := rfl) (hw0 := c1_call26_word) (hsp := by rw [hsp_2]; exact hsp_al)
    (hcap := by dsimp [memcpyUninitSimdSpec]; decide)
    (hpre := by
      dsimp -zeta only [memcpyUninitSimdSpec]
      rw [hsp_2, hx0_2, hx1_2, hx2_2, show (0x208#64 : BitVec 64).toNat = 520 from rfl]
      have hφ : (hdr8 ++ uBs).length = 520 ∧ 129 ≤ (hdr8 ++ uBs).length ∧
          (hdr8 ++ uBs).length ≤ 4096 ∧ (spF + 0x8170#64).toNat + 520 ≤ 2 ^ 64 ∧
          (spF + 0x7770#64).toNat + 520 ≤ 2 ^ 64 :=
        ⟨h520_len, by omega, by omega, spF_off_bnd hsp_va 0x8170 520, spF_off_bnd hsp_va 0x7770 520⟩
      sep_frame)
    (hcont := fun rb2 hcs2 => extract_memcpy_simd_pure fun ⟨_, hsimd2⟩ => ?_)
  dsimp only [frame2]
  rw [hsp_2, hx0_2, hx1_2]
  refine rw_sep_at (ptsTo_merge_8_512 spF 0x8170 hhdr huBs).symm ?_
  refine forget_ptsTo_at (addr := spF + 0x7770#64) (bs := hdr8 ++ uBs) ?_
  rw [h520_len, sp_uninit_split spF 0x7770 512 8]
  -- 3. `bd30..bd40`: `memcpy(spF + 0x7770, spF + 0x8178, 512)`
  have hsp_r2 : rb2.sp = spF := by rw [hcs2.sp_eq]; exact hsp_2
  have hx24_r2 : rb2.x24 = spF + 0x8170#64 := by
    rw [hcs2.x24_eq]; subst hrbA2; dsimp only; rw [hcs1.x24_eq]; subst hrbA1; rfl
  rw [show rb2 = { rb2 with sp := spF, x24 := spF + 0x8170#64 } by cases rb2; simp_all]
  refine enter_dec_subAtom 5644 0xbd30 0x10 c1Mc3Bytes (hbs := c1_slice_eq) ?_
  ntt768_chunk_steps to 0x10
  refine exit_dec_subAtom 5644 0xbd30 0x10 0xbd40 c1Mc3Bytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_head fun rbA3 hrbA3 => ?_
  have hx0_3 : rbA3.x0 = spF + 0x7770#64 := by subst hrbA3; rfl
  have hx1_3 : rbA3.x1 = spF + 0x8178#64 := by subst hrbA3; rfl
  have hx2_3 : rbA3.x2 = 0x200#64 := by subst hrbA3; rfl
  have hsp_3 : rbA3.sp = spF := by subst hrbA3; rfl
  let frame3 : SepProp :=
    c1Ser11Spills spF ∗ ptsTo (spF + BitVec.ofNat 64 (0x38f0 + 512 * k)) .full uBs ∗
    ptsToUninit (spF + BitVec.ofNat 64 (0x6100 + 352 * k)) 352 ∗
    ptsToUninit (spF + 0x7970#64) 8 ∗ ptsTo (spF + 0x8170#64) .full hdr8 ∗
    ptsToUninit (spF + 0x8380#64) 352 ∗ ptsToUninit (spF + 0x84e0#64) 352 ∗ R
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rbA3 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x7770#64) 512 ∗
        ptsTo (spF + 0x8178#64) .full uBs ∗ frame3))
    (Entails.of_eq (by dsimp only [frame3, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)) ?_
  refine step_call26_kyber (cap := 1136) (Frame := frame3)
    (r := { offset := 0xbd40, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (memcpyUninitSimdSpec_frameX30 .full uBs)
    (ctx_decNeon pl) (by decide +kernel) (hpl.veneer_decaps 0xbd40) rfl
    (kyberCtx_memcpy_uninit_simd_ok hpl .full uBs)
    (hndef := rfl) (hw0 := c1_call26_word) (hsp := by rw [hsp_3]; exact hsp_al)
    (hcap := by dsimp [memcpyUninitSimdSpec]; decide)
    (hpre := by
      dsimp -zeta only [memcpyUninitSimdSpec]
      rw [hsp_3, hx0_3, hx1_3, hx2_3, show (0x200#64 : BitVec 64).toNat = 512 from rfl]
      have hφ : uBs.length = 512 ∧ 129 ≤ uBs.length ∧ uBs.length ≤ 4096 ∧
          (spF + 0x7770#64).toNat + 512 ≤ 2 ^ 64 ∧ (spF + 0x8178#64).toNat + 512 ≤ 2 ^ 64 :=
        ⟨huBs, by omega, by omega, spF_off_bnd hsp_va 0x7770 512, spF_off_bnd hsp_va 0x8178 512⟩
      sep_frame)
    (hcont := fun rb3 hcs3 => extract_memcpy_simd_pure fun ⟨_, hsimd3⟩ => ?_)
  dsimp only [frame3]
  rw [hsp_3, hx0_3, hx1_3]
  refine forget_ptsTo_at (addr := spF + 0x8170#64) (bs := hdr8) ?_
  refine forget_ptsTo_at (addr := spF + 0x8178#64) (bs := uBs) ?_
  rw [hhdr, huBs]
  refine merge_uninit_sp spF 0x8170 8 512 0x8178 520 rfl rfl (by decide) ?_
  -- 4. `bd44..bdc4`: bounds check + load `[0x9c0..0xa00)` + zero `[0x84e0..0x8640)`
  have hsimd_chain : rb3.simd = rb.simd := by
    rw [hsimd3, show rbA3.simd = rb2.simd by subst hrbA3; rfl,
        hsimd2, show rbA2.simd = rb1.simd by subst hrbA2; rfl,
        hsimd1, show rbA1.simd = rb.simd by subst hrbA1; rfl]
  have hsp_r3 : rb3.sp = spF := by rw [hcs3.sp_eq]; exact hsp_3
  have hx20_r3 : rb3.x20 = spF + 0x7770#64 := by
    rw [hcs3.x20_eq]; subst hrbA3; dsimp only; rw [hcs2.x20_eq]; subst hrbA2; dsimp only
    rw [hcs1.x20_eq]; subst hrbA1; rfl
  have hx21_r3 : rb3.x21 = spF + 0x38f0#64 := by
    rw [hcs3.x21_eq]; subst hrbA3; dsimp only; rw [hcs2.x21_eq]; subst hrbA2; dsimp only
    rw [hcs1.x21_eq]; subst hrbA1; rfl
  have hx23_r3 : rb3.x23 = BitVec.ofNat 64 (k + 1) := by
    rw [hcs3.x23_eq]; subst hrbA3; dsimp only; rw [hcs2.x23_eq]; subst hrbA2; dsimp only
    rw [hcs1.x23_eq]; subst hrbA1; exact hk1_eq
  have hx24_r3 : rb3.x24 = spF + 0x8170#64 := by rw [hcs3.x24_eq]; subst hrbA3; rfl
  have hx25_r3 : rb3.x25 = 0x160#64 := by
    rw [hcs3.x25_eq]; subst hrbA3; dsimp only; rw [hcs2.x25_eq]; subst hrbA2; dsimp only
    rw [hcs1.x25_eq]; subst hrbA1; rfl
  have hx26_r3 : rb3.x26 = spF + 0x84e0#64 := by
    rw [hcs3.x26_eq]; subst hrbA3; dsimp only; rw [hcs2.x26_eq]; subst hrbA2; dsimp only
    rw [hcs1.x26_eq]; subst hrbA1; rfl
  have hx27_r3 : rb3.x27 = spF + 0x6100#64 := by
    rw [hcs3.x27_eq]; subst hrbA3; dsimp only; rw [hcs2.x27_eq]; subst hrbA2; dsimp only
    rw [hcs1.x27_eq]; subst hrbA1; rfl
  have hx28_r3 : rb3.x28 = BitVec.ofNat 64 k := by
    rw [hcs3.x28_eq]; subst hrbA3; dsimp only; rw [hcs2.x28_eq]; subst hrbA2; dsimp only
    rw [hcs1.x28_eq]; subst hrbA1; rfl
  have hx29_r3 : rb3.x29 = spF + 0x8830#64 := by
    rw [hcs3.x29_eq]; subst hrbA3; dsimp only; rw [hcs2.x29_eq]; subst hrbA2; dsimp only
    rw [hcs1.x29_eq]; subst hrbA1; rfl
  rw [ptsToUninit_eq_uninitSlots spF 0x84e0 16 22 (by decide),
      show rb3 = { rb3 with
        sp := spF, x20 := spF + 0x7770#64, x21 := spF + 0x38f0#64,
        x23 := BitVec.ofNat 64 (k + 1), x24 := spF + 0x8170#64, x25 := 0x160#64,
        x26 := spF + 0x84e0#64, x27 := spF + 0x6100#64, x28 := BitVec.ofNat 64 k,
        x29 := spF + 0x8830#64, simd := rb.simd } by cases rb3; simp_all]
  dsimp only [c1Ser11Spills, uninitSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat, sepConj_emp]
  refine enter_dec_subAtom 5645 0xbd44 0x80 c1PreSerBytes (hbs := c1_slice_eq) ?_
  ntt768_chunk_steps to 0x08
  sym_branch hbeq4
  · exfalso
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> cases hbeq4
  · decaps_fast_steps to 0x80
    refine exit_dec_subAtom 5645 0xbd44 0x80 0xbdc4 c1PreSerBytes rfl ?_
    simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
    have hz22 := zeroSlots16_eq_ptsTo_replicate spF 0x84e0 22
    dsimp only [zeroSlots16, Nat.reduceAdd, Nat.reduceMul, BitVec.ofNat_eq_ofNat] at hz22
    simp only [sepConj_emp] at hz22
    refine bind_regs_head fun rbPreS hrbPreS => ?_
    refine Reaches.mono_pre
      (P' := ptsTo (spF + 0x84e0#64) .full (List.replicate 352 0#8) ∗
        (Kyber1024LoadedCtx pl ∗ regsOwn rbPreS ∗ ptsTo (spF + 0x7770#64) .full uBs ∗
          c1Ser11Spills spF ∗ StackBelow spF 1136 ∗
          ptsTo (spF + BitVec.ofNat 64 (0x38f0 + 512 * k)) .full uBs ∗
          ptsToUninit (spF + BitVec.ofNat 64 (0x6100 + 352 * k)) 352 ∗
          ptsToUninit (spF + 0x7970#64) 8 ∗ ptsToUninit (spF + 0x8170#64) 520 ∗
          ptsToUninit (spF + 0x8380#64) 352 ∗ R))
      (by rw [← hz22]; dsimp only [c1Ser11Spills]; sep_perm) ?_
    refine forget_ptsTo_at (addr := spF + 0x84e0#64) (bs := List.replicate 352 0#8) ?_
    rw [List.length_replicate]
    refine Reaches.mono_pre
      (P' := Kyber1024LoadedCtx pl ∗ (regsOwn rbPreS ∗
        ptsTo (spF + 0x7770#64) .full uBs ∗ ptsToUninit (spF + 0x84e0#64) 352 ∗
        (c1Ser11Spills spF ∗ StackBelow spF 1136 ∗
          ptsTo (spF + BitVec.ofNat 64 (0x38f0 + 512 * k)) .full uBs ∗
          ptsToUninit (spF + BitVec.ofNat 64 (0x6100 + 352 * k)) 352 ∗
          ptsToUninit (spF + 0x7970#64) 8 ∗ ptsToUninit (spF + 0x8170#64) 520 ∗
          ptsToUninit (spF + 0x8380#64) 352 ∗ R)))
      (Entails.of_eq (by sep_perm)) ?_
    -- 5. `bdc4..bfa0`: `Ntt1024Ser11.dec_ser11_loop_bdc4`
    refine dec_ser11_loop_bdc4 (inPtr := spF + 0x7770#64) (dstPtr := spF + 0x84e0#64)
      (ctx_decNeon pl) huBs huSpec (by decide) hbnd hrep
      (by subst hrbPreS; rfl)
      (by subst hrbPreS; dsimp only; rw [BitVec.add_assoc]; rfl)
      (by subst hrbPreS; rfl)
      (by subst hrbPreS; exact hv8_0) (by subst hrbPreS; exact hv9_0)
      (by subst hrbPreS; exact hv10_0) (by subst hrbPreS; exact hv11_0)
      (by subst hrbPreS; exact hv12_0)
      (by rw [hrbPreS]) (by rw [hrbPreS])
      (by rw [hrbPreS]) (by rw [hrbPreS])
      fun rbS11 hs11 => ?_
    rcases hs11 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrbS11⟩
    rw [ptsTo_split_8_504 spF 0x7770 huBs]
    dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
    refine forget_ptsTo_at (addr := spF + 0x7778#64) (bs := uBs.drop 8) ?_
    rw [show (uBs.drop 8).length = 504 by simp [huBs]]
    refine merge_uninit_sp spF 0x7778 504 8 0x7970 512 rfl rfl (by decide) ?_
    have hx19_r3 : rb3.x19 = spF + 0x30c0#64 := by
      rw [hcs3.x19_eq]; subst hrbA3; dsimp only; rw [hcs2.x19_eq]; subst hrbA2; dsimp only
      rw [hcs1.x19_eq]; subst hrbA1; exact hx19_0
    have hinvS : C1LoopInvRegs spF (k + 1) rbS11 := by
      rw [hrbS11, hrbPreS]; dsimp only
      exact ⟨rfl, hx19_r3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        hv8_0, hv9_0, hv10_0, hv11_0, hv12_0⟩
    have hx22S : rbS11.x22 = BitVec.ofNat 64 (352 * k) := by
      rw [hrbS11, hrbPreS]; dsimp only
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
    exact Reaches.mono_pre (Entails.of_eq (by sep_perm))
      (step_c1_ser11_iter_post hpl k hk rbS11 hsp_al hsp_va hinvS hx22S hc1_len hcont)

/-! ## 3. Full 4-Iteration `c1'` Loop (`+0xbc58 .. +0xbfd4`) -/

/-- Steps `kyberDecapsNeonAtom` `+0xbc58 .. +0xbfd4`: serializes `c1'` (`1408` B) at
    `spF + 0x6100#64` and restores all scratch buffers to `ptsToUninit`. -/
theorem step_decaps_c1_ser11 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (rb : MachineRegs) {spF : BitVec 64}
    {uBs0 uBs1 uBs2 uBs3 : List (BitVec 8)} {uSpec : Array Poly}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 34800 ≤ 2 ^ 64)
    (hrb_sp : rb.sp = spF) (hx19 : rb.x19 = spF + 0x30c0#64) (hx29 : rb.x29 = spF + 0x8830#64)
    (hu0 : uBs0.length = 512) (hu1 : uBs1.length = 512)
    (hu2 : uBs2.length = 512) (hu3 : uBs3.length = 512)
    (husz : ∀ k < 4, (uSpec.getD k #[]).size = 256)
    (hb0 : PolyBounded16 1664 (bytesToPoly16 uBs0))
    (hb1 : PolyBounded16 1664 (bytesToPoly16 uBs1))
    (hb2 : PolyBounded16 1664 (bytesToPoly16 uBs2))
    (hb3 : PolyBounded16 1664 (bytesToPoly16 uBs3))
    (hr0 : PolyRepresents (bytesToPoly16 uBs0) (uSpec.getD 0 #[]))
    (hr1 : PolyRepresents (bytesToPoly16 uBs1) (uSpec.getD 1 #[]))
    (hr2 : PolyRepresents (bytesToPoly16 uBs2) (uSpec.getD 2 #[]))
    (hr3 : PolyRepresents (bytesToPoly16 uBs3) (uSpec.getD 3 #[]))
    (hcont : ∀ rbOut : MachineRegs,
      rbOut.sp = spF → rbOut.x19 = spF + 0x30c0#64 → rbOut.x29 = spF + 0x8830#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbfd4#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          ptsToUninit (spF + 0x9c0#64) 0x40 ∗
          ptsToUninit (spF + 0x38e0#64) 0x2820 ∗
          ptsTo (spF + 0x6100#64) .full
            ((List.range 4).flatMap fun k => compressAndEncode 11 (uSpec.getD k #[])) ∗
          ptsToUninit (spF + 0x7770#64) 0x800 ∗
          ptsToUninit (spF + 0x8170#64) 0x4d0 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xbc58#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsToUninit (spF + 0x9c0#64) 0x40 ∗
        ptsToUninit (spF + 0x38e0#64) 0x2820 ∗
        ptsToUninit (spF + 0x6100#64) 0x580 ∗
        ptsTo (spF + 0x7770#64) .full uBs0 ∗ ptsTo (spF + 0x7970#64) .full uBs1 ∗
        ptsTo (spF + 0x7b70#64) .full uBs2 ∗ ptsTo (spF + 0x7d70#64) .full uBs3 ∗
        ptsToUninit (spF + 0x8170#64) 0x4d0 ∗ R) post := by
  refine Reaches.mono_pre (Entails.of_eq (by sep_perm))
    (step_c1_copy_and_setup hpl rb hsp_al hsp_va hrb_sp hx19 hx29 hu0 hu1 hu2 hu3
      (R := ptsToUninit (spF + 0x6100#64) 0x580 ∗ ptsToUninit (spF + 0x8170#64) 0x4d0 ∗ R)
      fun rb0 hinv0 => ?_)
  rw [sp_uninit_split spF 0x6100 352 1056, sp_uninit_split spF 0x6260 352 704,
      sp_uninit_split spF 0x63c0 352 352,
      sp_uninit_split spF 0x7778 512 0x5f8,
      sp_uninit_split spF 0x8170 520 712, sp_uninit_split spF 0x8378 8 704,
      sp_uninit_split spF 0x8380 352 352]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  let baseR : SepProp :=
    ptsToUninit (spF + 0x38e0#64) 8 ∗ ptsTo (spF + 0x38e8#64) .full (leBytes64 4#64) ∗
    ptsTo (spF + 0x40f0#64) .full (leBytes64 0#64) ∗ ptsToUninit (spF + 0x40f8#64) 0x2008 ∗
    ptsToUninit (spF + 0x7978#64) 0x5f8 ∗ ptsToUninit (spF + 0x8378#64) 8 ∗ R
  -- `k = 0`
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [baseR, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm))
    (step_c1_ser11_iter hpl 0 (by decide) rb0 (hdr8 := uBs0.take 8) (uBs := uBs0)
      (uSpec := uSpec.getD 0 #[]) hsp_al hsp_va hinv0
      (by simp [hu0]) hu0 (husz 0 (by decide)) hb0 hr0
      (R := ptsTo (spF + 0x3af0#64) .full uBs1 ∗ ptsTo (spF + 0x3cf0#64) .full uBs2 ∗
            ptsTo (spF + 0x3ef0#64) .full uBs3 ∗
            ptsToUninit (spF + 0x6260#64) 352 ∗ ptsToUninit (spF + 0x63c0#64) 352 ∗
            ptsToUninit (spF + 0x6520#64) 352 ∗ baseR)
      fun rb1 hinv1 => ?_)
  dsimp only [show 0 + 1 < 4 by decide, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  -- `k = 1`
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm))
    (step_c1_ser11_iter hpl 1 (by decide) rb1 (hdr8 := uBs0.take 8) (uBs := uBs1)
      (uSpec := uSpec.getD 1 #[]) hsp_al hsp_va hinv1
      (by simp [hu0]) hu1 (husz 1 (by decide)) hb1 hr1
      (R := ptsTo (spF + 0x38f0#64) .full uBs0 ∗ ptsTo (spF + 0x3cf0#64) .full uBs2 ∗
            ptsTo (spF + 0x3ef0#64) .full uBs3 ∗
            ptsTo (spF + 0x6100#64) .full (compressAndEncode 11 (uSpec.getD 0 #[])) ∗
            ptsToUninit (spF + 0x63c0#64) 352 ∗ ptsToUninit (spF + 0x6520#64) 352 ∗ baseR)
      fun rb2 hinv2 => ?_)
  dsimp only [show 1 + 1 < 4 by decide, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  -- `k = 2`
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm))
    (step_c1_ser11_iter hpl 2 (by decide) rb2 (hdr8 := uBs1.take 8) (uBs := uBs2)
      (uSpec := uSpec.getD 2 #[]) hsp_al hsp_va hinv2
      (by simp [hu1]) hu2 (husz 2 (by decide)) hb2 hr2
      (R := ptsTo (spF + 0x38f0#64) .full uBs0 ∗ ptsTo (spF + 0x3af0#64) .full uBs1 ∗
            ptsTo (spF + 0x3ef0#64) .full uBs3 ∗
            ptsTo (spF + 0x6100#64) .full (compressAndEncode 11 (uSpec.getD 0 #[])) ∗
            ptsTo (spF + 0x6260#64) .full (compressAndEncode 11 (uSpec.getD 1 #[])) ∗
            ptsToUninit (spF + 0x6520#64) 352 ∗ baseR)
      fun rb3 hinv3 => ?_)
  dsimp only [show 2 + 1 < 4 by decide, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  -- `k = 3`
  refine Reaches.mono_pre (Entails.of_eq (by dsimp only [Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm))
    (step_c1_ser11_iter hpl 3 (by decide) rb3 (hdr8 := uBs2.take 8) (uBs := uBs3)
      (uSpec := uSpec.getD 3 #[]) hsp_al hsp_va hinv3
      (by simp [hu2]) hu3 (husz 3 (by decide)) hb3 hr3
      (R := ptsTo (spF + 0x38f0#64) .full uBs0 ∗ ptsTo (spF + 0x3af0#64) .full uBs1 ∗
            ptsTo (spF + 0x3cf0#64) .full uBs2 ∗
            ptsTo (spF + 0x6100#64) .full (compressAndEncode 11 (uSpec.getD 0 #[])) ∗
            ptsTo (spF + 0x6260#64) .full (compressAndEncode 11 (uSpec.getD 1 #[])) ∗
            ptsTo (spF + 0x63c0#64) .full (compressAndEncode 11 (uSpec.getD 2 #[])) ∗ baseR)
      fun rb4 hinv4 => ?_)
  dsimp only [baseR, show ¬ (3 + 1 < 4) by decide, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  -- Merge `c1'[0..3]` (`4 × 352 = 1408` B) and demote all scratch slots
  have hc0 := compressAndEncode11_length hu0 (husz 0 (by decide)) hb0 hr0
  have hc1 := compressAndEncode11_length hu1 (husz 1 (by decide)) hb1 hr1
  have hc2 := compressAndEncode11_length hu2 (husz 2 (by decide)) hb2 hr2
  have hc3 := compressAndEncode11_length hu3 (husz 3 (by decide)) hb3 hr3
  refine rw_sep_at (ptsTo_merge4_352 spF 0x6100 hc0 hc1 hc2 hc3) ?_
  have hflat : compressAndEncode 11 (uSpec.getD 0 #[]) ++ compressAndEncode 11 (uSpec.getD 1 #[]) ++
      compressAndEncode 11 (uSpec.getD 2 #[]) ++ compressAndEncode 11 (uSpec.getD 3 #[]) =
      ((List.range 4).flatMap fun k => compressAndEncode 11 (uSpec.getD k #[])) := by
    have hr4 : List.range 4 = [0, 1, 2, 3] := rfl
    rw [hr4]; simp [List.flatMap, List.append_assoc]
  rw [hflat]
  dsimp only [c1Ser11Spills]
  refine forget_ptsTo_at (addr := spF + 0x9c0#64) (bs := leBytes128 (dup4x32 10321340#32)) ?_
  refine forget_ptsTo_at (addr := spF + 0x9d0#64) (bs := leBytes128 (dup4x32 1664#32)) ?_
  refine forget_ptsTo_at (addr := spF + 0x9e0#64) (bs := leBytes128 (dup4x32 0x07fff800#32)) ?_
  refine forget_ptsTo_at (addr := spF + 0x9f0#64) (bs := leBytes128 (dup8x16 3329#16)) ?_
  refine forget_ptsTo_at (addr := spF + 0x38e8#64) (bs := leBytes64 4#64) ?_
  refine forget_ptsTo_at (addr := spF + 0x38f0#64) (bs := uBs0) ?_
  refine forget_ptsTo_at (addr := spF + 0x3af0#64) (bs := uBs1) ?_
  refine forget_ptsTo_at (addr := spF + 0x3cf0#64) (bs := uBs2) ?_
  refine forget_ptsTo_at (addr := spF + 0x3ef0#64) (bs := uBs3) ?_
  refine forget_ptsTo_at (addr := spF + 0x40f0#64) (bs := leBytes64 0#64) ?_
  refine forget_ptsTo_at (addr := spF + 0x7770#64) (bs := uBs3.take 8) ?_
  simp only [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes64_length, hu0, hu1, hu2, hu3,
    show (uBs3.take 8).length = 8 by simp [hu3]]
  refine merge_uninit_sp spF 0x9e0 16 16 0x9f0 32 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x9d0 16 32 0x9e0 48 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x9c0 16 48 0x9d0 0x40 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x40f0 8 0x2008 0x40f8 0x2010 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x3ef0 512 0x2010 0x40f0 0x2210 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x3cf0 512 0x2210 0x3ef0 0x2410 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x3af0 512 0x2410 0x3cf0 0x2610 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x38f0 512 0x2610 0x3af0 0x2810 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x38e8 8 0x2810 0x38f0 0x2818 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x38e0 8 0x2818 0x38e8 0x2820 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x7778 512 0x5f8 0x7978 0x7f8 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x7770 8 0x7f8 0x7778 0x800 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x8380 352 352 0x84e0 704 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x8378 8 704 0x8380 712 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x8170 520 712 0x8378 0x4d0 rfl rfl (by decide) ?_
  exact Reaches.mono_pre (by sep_perm)
    (hcont rb4 hinv4.1 hinv4.2.1 hinv4.2.2.2.2.2.2.2.2.2.1)

end C1Iter

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsUV0c
