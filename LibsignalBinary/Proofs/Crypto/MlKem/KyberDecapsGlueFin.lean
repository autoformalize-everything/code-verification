/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsGlueFin0
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0

/-!
# Composed Final KDFs, Constant-Time Select, & Epilogue (`+0xe544 .. +0xe6e4`) for `neon::kyber_decapsulate` (`KyberDecapsGlueFin`)

Chains `step_dfinA..F`, the five calls (`memcpy`, `2x SHA3-256`, `2x SHAKE-256`,
`compare_ciphertexts_select_shared_secret_in_constant_time`), local frame demotion,
and `step_decaps_epilogue_ret` into `step_decaps_finish` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsGlueFin

open Arm64 (leBytes64 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (CalleeSavedPreserved Dfrac MachineRegs Reaches SepProp StackBelow ptsTo ptsToUninit regsOwn)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement relocSiteAt)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX30)
open LibsignalBinary.Generated.Crypto (
  rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (sha3_256List shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_256List_length shake256List_length)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_06Atom keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes
  keccak2_136_06SingleSpec keccak2_136_06SingleSpec_frameX30
  keccak2_136_1fSingleSpec keccak2_136_1fSingleSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.MlKem.ConstantTimeOps (
  compareCiphertextsSelectSharedSecretSpec compareCiphertextsSelectSharedSecretSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberDecapsNeonAtom shiftPl)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  decapsNeonCallOffs Kyber1024Placement Kyber1024LoadedCtx
  kyberCtx_memcpy_uninit_ok kyberCtx_keccak2_136_06_single_ok
  kyberCtx_keccak2_136_1f_single_ok kyberCtx_compare_select_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (
  calleeSaveSlot160 with_subAtom step_call26_kyber step_decaps_epilogue_ret)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (uninit_split_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsGlueFin0 (
  segDecFinA segDecFinB segDecFinC segDecFinD segDecFinE segDecFinF
  subslice_dfinA subslice_dfinB subslice_dfinC subslice_dfinD subslice_dfinE subslice_dfinF
  step_dfinA step_dfinB step_dfinC step_dfinD step_dfinE step_dfinF)

private theorem getD_take_lt {α : Type} (xs : List α) (len k : Nat) (d : α) (hk : k < len) :
    (xs.take len).getD k d = xs.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

private theorem word32_of_slice {block slice : List (BitVec 8)} {off len sub offFull : Nat}
    (hsl : (block.drop off).take len = slice) (hoff : off + sub = offFull) (hbnd : sub + 4 ≤ len)
    (hw : (word32OfBytesLE slice sub) &&& 0xfc000000#32 = 0x94000000#32) :
    (word32OfBytesLE block offFull) &&& 0xfc000000#32 = 0x94000000#32 := by
  subst hoff; rw [← hw, ← hsl]; unfold word32OfBytesLE
  rw [getD_take_lt _ len (sub + 3) 0#8 (by omega),
      getD_take_lt _ len (sub + 2) 0#8 (by omega),
      getD_take_lt _ len (sub + 1) 0#8 (by omega),
      getD_take_lt _ len sub 0#8 (by omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

private theorem fast_slice_eq_symm {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true) :
    (xs.drop start).take len = sub := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private def decFinCallSlice : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0xe55c 340
private theorem decFinCallSlice_eq :
    (kyberDecapsNeonAtom.bytes.drop 0xe55c).take 340 = decFinCallSlice :=
  fast_slice_eq_symm rfl rfl

private theorem dec_rel_e55c :
    relocSiteAt kyberDecapsNeonAtom.relocs 0xe55c =
      some { offset := 0xe55c, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by
  decide +kernel
private theorem dec_rel_e59c :
    relocSiteAt kyberDecapsNeonAtom.relocs 0xe59c =
      some { offset := 0xe59c, kind := .call26, target := .atom keccak2_136_06Atom.id 0, addend := 0 } := by
  decide +kernel
private theorem dec_rel_e5f4 :
    relocSiteAt kyberDecapsNeonAtom.relocs 0xe5f4 =
      some { offset := 0xe5f4, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 } := by
  decide +kernel
private theorem dec_rel_e634 :
    relocSiteAt kyberDecapsNeonAtom.relocs 0xe634 =
      some { offset := 0xe634, kind := .call26, target := .atom keccak2_136_06Atom.id 0, addend := 0 } := by
  decide +kernel
private theorem dec_rel_e680 :
    relocSiteAt kyberDecapsNeonAtom.relocs 0xe680 =
      some { offset := 0xe680, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 } := by
  decide +kernel
private theorem dec_rel_e6ac :
    relocSiteAt kyberDecapsNeonAtom.relocs 0xe6ac =
      some { offset := 0xe6ac, kind := .call26,
             target := .atom rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id 0,
             addend := 0 } := by
  decide +kernel

private theorem dec_w0_e55c : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0xe55c) &&& 0xfc000000#32 = 0x94000000#32 :=
  word32_of_slice (sub := 0x000) decFinCallSlice_eq rfl (by omega) (by decide +kernel)
private theorem dec_w0_e59c : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0xe59c) &&& 0xfc000000#32 = 0x94000000#32 :=
  word32_of_slice (sub := 0x040) decFinCallSlice_eq rfl (by omega) (by decide +kernel)
private theorem dec_w0_e5f4 : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0xe5f4) &&& 0xfc000000#32 = 0x94000000#32 :=
  word32_of_slice (sub := 0x098) decFinCallSlice_eq rfl (by omega) (by decide +kernel)
private theorem dec_w0_e634 : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0xe634) &&& 0xfc000000#32 = 0x94000000#32 :=
  word32_of_slice (sub := 0x0d8) decFinCallSlice_eq rfl (by omega) (by decide +kernel)
private theorem dec_w0_e680 : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0xe680) &&& 0xfc000000#32 = 0x94000000#32 :=
  word32_of_slice (sub := 0x124) decFinCallSlice_eq rfl (by omega) (by decide +kernel)
private theorem dec_w0_e6ac : (word32OfBytesLE kyberDecapsNeonAtom.bytes 0xe6ac) &&& 0xfc000000#32 = 0x94000000#32 :=
  word32_of_slice (sub := 0x150) decFinCallSlice_eq rfl (by omega) (by decide +kernel)

private theorem dec_mem_e55c : 0xe55c ∈ decapsNeonCallOffs := by decide +kernel
private theorem dec_mem_e59c : 0xe59c ∈ decapsNeonCallOffs := by decide +kernel
private theorem dec_mem_e5f4 : 0xe5f4 ∈ decapsNeonCallOffs := by decide +kernel
private theorem dec_mem_e634 : 0xe634 ∈ decapsNeonCallOffs := by decide +kernel
private theorem dec_mem_e680 : 0xe680 ∈ decapsNeonCallOffs := by decide +kernel
private theorem dec_mem_e6ac : 0xe6ac ∈ decapsNeonCallOffs := by decide +kernel

/-- Steps `kyberDecapsNeonAtom` `+0xe544 .. +0xe6e4`: `ctPrime` copy, `ssRej`/`ssGood` KDFs,
    `compare_ciphertexts_select_shared_secret`, local frame demotion, and `ret`. -/
theorem step_decaps_finish {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    {dqCt : Dfrac} {ct : List.Vector (BitVec 8) 1568}
    {rb0 rb : MachineRegs} {sp1 spF sretPtr ctPtr : BitVec 64}
    {kBar ctPrime kRejPre : List (BitVec 8)} {Q : SepProp}
    (hkBar : kBar.length = 32) (hctP : ctPrime.length = 1568) (hkRej : kRejPre.length = 32)
    (hsp0_ge : 36096 ≤ rb0.sp.toNat) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp1_def : sp1 = rb0.sp - 160#64) (hspF_def : spF = (sp1 - 32768#64) - 2032#64)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x8830#64)
    (hx22 : rb.x22 = ctPtr) :
    let hCt := sha3_256List ct.toList
    let ssGood := shake256List 32 (kBar ++ hCt)
    let ssRej := shake256List 32 (kRejPre ++ hCt)
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xe544#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32 ∗
        ptsToUninit spF 0x80 ∗
        ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗
        ptsToUninit (spF + 0x88#64) 0x9b8 ∗
        ptsTo (spF + 0xa40#64) .full kBar ∗
        ptsToUninit (spF + 0xa60#64) 0x56a0 ∗
        ptsTo (spF + 0x6100#64) .full ctPrime ∗
        ptsToUninit (spF + 0x6720#64) 0x1fe0 ∗
        ptsTo (spF + 0x8700#64) .full kRejPre ∗
        ptsToUninit (spF + 0x8720#64) 0xd0 ∗
        calleeSaveSlot160 sp1 rb0 ∗ Q)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 36096 ∗
          ptsTo ctPtr dqCt ct.toList ∗
          ptsTo sretPtr .full (if ct.toList == ctPrime then ssGood else ssRej) ∗ Q) := by
  intro hCt ssGood ssRej
  have hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  have hct_len : ct.toList.length = 1568 := ct.2
  have hsp0_lt := rb0.sp.isLt
  have hspF_nat : spF.toNat = rb0.sp.toNat - 34960 := by
    rw [hspF_def, hsp1_def]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hspF_va : spF.toNat + 0x87f0 ≤ 2 ^ 64 := by omega
  refine Reaches.mono_pre
    (P' := ptsTo ctPtr dqCt ct.toList ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗ ptsToUninit sretPtr 32 ∗
        ptsToUninit spF 0x80 ∗ ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗
        ptsToUninit (spF + 0x88#64) 0x9b8 ∗ ptsTo (spF + 0xa40#64) .full kBar ∗
        ptsToUninit (spF + 0xa60#64) 0x56a0 ∗ ptsTo (spF + 0x6100#64) .full ctPrime ∗
        ptsToUninit (spF + 0x6720#64) 0x1fe0 ∗ ptsTo (spF + 0x8700#64) .full kRejPre ∗
        ptsToUninit (spF + 0x8720#64) 0xd0 ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))
    (by sep_frame) ?_
  refine AtomSep.Reaches_ptsTo_va_bound (by intro h; rw [h] at hct_len; simp at hct_len) fun hct_va => ?_
  have ha60_part :
      ptsToUninit (spF + 0xa60#64) 0x56a0 =
        (ptsToUninit (spF + 0xa60#64) 0x660 ∗ ptsToUninit (spF + 0x10c0#64) 32 ∗
         ptsToUninit (spF + 0x10e0#64) 0x2800 ∗ ptsToUninit (spF + 0x38e0#64) 32 ∗
         ptsToUninit (spF + 0x3900#64) 32 ∗ ptsToUninit (spF + 0x3920#64) 0x27e0) := by
    rw [uninit_split_at spF 0xa60 0x660 0x5040, uninit_split_at spF 0x10c0 32 0x5020,
        uninit_split_at spF 0x10e0 0x2800 0x2820, uninit_split_at spF 0x38e0 32 0x2800,
        uninit_split_at spF 0x3900 32 0x27e0]
  have h6720_part :
      ptsToUninit (spF + 0x6720#64) 0x1fe0 =
        (ptsToUninit (spF + 0x6720#64) 0x830 ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗
         ptsToUninit (spF + 0x6f70#64) 0x800 ∗ ptsToUninit (spF + 0x7770#64) 1568 ∗
         ptsToUninit (spF + 0x7d90#64) 0x930 ∗ ptsToUninit (spF + 0x86c0#64) 32 ∗
         ptsToUninit (spF + 0x86e0#64) 32) := by
    rw [uninit_split_at spF 0x6720 0x830 0x17b0, uninit_split_at spF 0x6f50 32 0x1790,
        uninit_split_at spF 0x6f70 0x800 0xf90, uninit_split_at spF 0x7770 1568 0x970,
        uninit_split_at spF 0x7d90 0x930 64, uninit_split_at spF 0x86c0 32 32]
  have h8720_part :
      ptsToUninit (spF + 0x8720#64) 0xd0 =
        (ptsToUninit (spF + 0x8720#64) 0x80 ∗ ptsToUninit (spF + 0x87a0#64) 32 ∗
         ptsToUninit (spF + 0x87c0#64) 32 ∗ ptsToUninit (spF + 0x87e0#64) 16) := by
    rw [uninit_split_at spF 0x8720 0x80 0x50, uninit_split_at spF 0x87a0 32 0x30,
        uninit_split_at spF 0x87c0 32 16]
  let bgIdle : SepProp :=
    ptsToUninit spF 0x80 ∗ ptsToUninit (spF + 0x88#64) 0x9b8 ∗
    ptsToUninit (spF + 0xa60#64) 0x660 ∗ ptsToUninit (spF + 0x10e0#64) 0x2800 ∗
    ptsToUninit (spF + 0x3920#64) 0x27e0 ∗ ptsToUninit (spF + 0x6720#64) 0x830 ∗
    ptsToUninit (spF + 0x6f70#64) 0x800 ∗ ptsToUninit (spF + 0x7d90#64) 0x930 ∗
    ptsToUninit (spF + 0x8720#64) 0x80 ∗ ptsToUninit (spF + 0x87e0#64) 16
  have h7770_va : (spF + 0x7770#64).toNat + 1568 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt]
    · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have h6100_va : (spF + 0x6100#64).toNat + 1568 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt]
    · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have h38e0_va : (spF + 0x38e0#64).toNat + 64 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt]
    · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have hct_va64 : ctPtr.toNat + 1568 ≤ 2 ^ 64 := by
    have hlim : Arm64.USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    omega
  -- 1. DecFinA + memcpy(spF + 0x7770, spF + 0x6100, 1568)
  change Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0xe544) _ _
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb ∗ StackBelow spF 1136 ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32 ∗
        ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗ ptsTo (spF + 0xa40#64) .full kBar ∗
        ptsToUninit (spF + 0x10c0#64) 32 ∗ ptsToUninit (spF + 0x38e0#64) 32 ∗
        ptsToUninit (spF + 0x3900#64) 32 ∗ ptsTo (spF + 0x6100#64) .full ctPrime ∗
        ptsToUninit (spF + 0x6f50#64) 32 ∗ ptsToUninit (spF + 0x7770#64) 1568 ∗
        ptsToUninit (spF + 0x86c0#64) 32 ∗ ptsToUninit (spF + 0x86e0#64) 32 ∗
        ptsTo (spF + 0x8700#64) .full kRejPre ∗ ptsToUninit (spF + 0x87a0#64) 32 ∗
        ptsToUninit (spF + 0x87c0#64) 32 ∗ bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))
    (by dsimp only [bgIdle]; sep_rw [ha60_part]; sep_rw [h6720_part]; sep_rw [h8720_part]; sep_frame) ?_
  refine with_subAtom hcode (subslice_dfinA pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecFinA (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe544#64)) ∗
      regsOwn rb ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32 ∗
        ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗ ptsTo (spF + 0xa40#64) .full kBar ∗
        ptsToUninit (spF + 0x10c0#64) 32 ∗ ptsToUninit (spF + 0x38e0#64) 32 ∗
        ptsToUninit (spF + 0x3900#64) 32 ∗ ptsTo (spF + 0x6100#64) .full ctPrime ∗
        ptsToUninit (spF + 0x6f50#64) 32 ∗ ptsToUninit (spF + 0x7770#64) 1568 ∗
        ptsToUninit (spF + 0x86c0#64) 32 ∗ ptsToUninit (spF + 0x86e0#64) 32 ∗
        ptsTo (spF + 0x8700#64) .full kRejPre ∗ ptsToUninit (spF + 0x87a0#64) 32 ∗
        ptsToUninit (spF + 0x87c0#64) 32 ∗ bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))
    (by sep_frame) ?_
  refine step_dfinA hsp fun rb1 hsp1 hx29_1 hx22_1 hx0_1 hx1_1 hx2_1 hx19_1 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe544#64)).atomAddr
      segDecFinA.id + 0x0018#64 = pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0xe55c by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
      (StackBelow spF 1136 ∗ ptsToUninit (spF + 0x7770#64) 1568 ∗ ptsTo (spF + 0x6100#64) .full ctPrime ∗
        (ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32 ∗
          ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗ ptsTo (spF + 0xa40#64) .full kBar ∗
          ptsToUninit (spF + 0x10c0#64) 32 ∗ ptsToUninit (spF + 0x38e0#64) 32 ∗
          ptsToUninit (spF + 0x3900#64) 32 ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗
          ptsToUninit (spF + 0x86c0#64) 32 ∗ ptsToUninit (spF + 0x86e0#64) 32 ∗
          ptsTo (spF + 0x8700#64) .full kRejPre ∗ ptsToUninit (spF + 0x87a0#64) 32 ∗
          ptsToUninit (spF + 0x87c0#64) 32 ∗ bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)))
    (by sep_cancel) ?_
  refine step_call26_kyber (off := 0xe55c) (cap := 1136)
    (r := { offset := 0xe55c, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (memcpyUninitSpec_frameX30 .full ctPrime)
    hcode dec_rel_e55c (hpl.veneer_decaps 0xe55c dec_mem_e55c) rfl
    (kyberCtx_memcpy_uninit_ok hpl .full ctPrime)
    (hndef := rfl) (hw0 := dec_w0_e55c) (halign_atom := rfl) (hsp := by rw [hsp1]; exact hspF_al)
    (hcap := by dsimp [memcpyUninitSpec]; decide)
    (hpre := by
      dsimp -zeta only [memcpyUninitSpec]
      have hφ : 1568 = 1568 ∧ (spF + 0x7770#64).toNat + 1568 ≤ 2 ^ 64 ∧ (spF + 0x6100#64).toNat + 1568 ≤ 2 ^ 64 :=
        ⟨rfl, h7770_va, h6100_va⟩
      rw [hsp1, hx0_1, hx1_1, show rb1.x2.toNat = 1568 by rw [hx2_1]; rfl, hctP,
          eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb2 hcs2 => ?_)
  dsimp -zeta only [memcpyUninitSpec]
  rw [hsp1, hx0_1, hx1_1]
  refine Reaches.mono_pre
    (P' := ⌜rb2.x0 = spF + 0x7770#64⌝ ∗
      (Kyber1024LoadedCtx pl ∗
        (regsOwn rb2 ∗ ptsTo (spF + 0x8700#64) .full kRejPre ∗
          ptsToUninit (spF + 0x10c0#64) 32 ∗ ptsToUninit (spF + 0x38e0#64) 32 ∗
          ptsToUninit (spF + 0x87a0#64) 32 ∗
          (StackBelow spF 1136 ∗ ptsTo (spF + 0x7770#64) .full ctPrime ∗
            ptsTo (spF + 0x6100#64) .full ctPrime ∗ ptsTo ctPtr dqCt ct.toList ∗
            ptsToUninit sretPtr 32 ∗ ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗
            ptsTo (spF + 0xa40#64) .full kBar ∗ ptsToUninit (spF + 0x3900#64) 32 ∗
            ptsToUninit (spF + 0x6f50#64) 32 ∗ ptsToUninit (spF + 0x86c0#64) 32 ∗
            ptsToUninit (spF + 0x86e0#64) 32 ∗ ptsToUninit (spF + 0x87c0#64) 32 ∗
            bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))))
    (by sep_frame) ?_
  refine Reaches.pure_left fun _ => ?_
  have hsp2 : rb2.sp = spF := hcs2.sp_eq.trans hsp1
  have hx29_2 : rb2.x29 = spF + 0x8830#64 := hcs2.x29_eq.trans (hx29_1.trans hx29)
  have hx19_2 : rb2.x19 = 0x620#64 := hcs2.x19_eq.trans hx19_1
  have hx22_2 : rb2.x22 = ctPtr := hcs2.x22_eq.trans (hx22_1.trans hx22)
  -- 2. DecFinB + SHA3-256(ct) (#1)
  refine with_subAtom hcode (subslice_dfinB pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecFinB (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe560#64)) ∗
      regsOwn rb2 ∗ ptsTo (spF + 0x8700#64) .full kRejPre ∗
      ptsToUninit (spF + 0x10c0#64) 32 ∗ ptsToUninit (spF + 0x38e0#64) 32 ∗
      ptsToUninit (spF + 0x87a0#64) 32 ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗ ptsTo (spF + 0x7770#64) .full ctPrime ∗
        ptsTo (spF + 0x6100#64) .full ctPrime ∗ ptsTo ctPtr dqCt ct.toList ∗
        ptsToUninit sretPtr 32 ∗ ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗
        ptsTo (spF + 0xa40#64) .full kBar ∗ ptsToUninit (spF + 0x3900#64) 32 ∗
        ptsToUninit (spF + 0x6f50#64) 32 ∗ ptsToUninit (spF + 0x86c0#64) 32 ∗
        ptsToUninit (spF + 0x86e0#64) 32 ∗ ptsToUninit (spF + 0x87c0#64) 32 ∗
        bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))
    (by sep_frame) ?_
  refine step_dfinB hkRej hsp2 hspF_al hx19_2 hx22_2 hx29_2
    fun rb3 hsp3 hx29_3 hx19_3 hx22_3 hx0_3 hx1_3 hx2_3 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe560#64)).atomAddr
      segDecFinB.id + 0x003c#64 = pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0xe59c by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb3 ∗
      (StackBelow spF 1136 ∗
        ptsTo (spF + 0x10c0#64) .full (keccakSlicePairBytes ctPtr 1568 ctPtr 1568) ∗
        ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit (spF + 0x87a0#64) 32 ∗
        ptsToUninit (spF + 0x6f50#64) 32 ∗
        (ptsTo (spF + 0x7770#64) .full ctPrime ∗ ptsTo (spF + 0x6100#64) .full ctPrime ∗
          ptsToUninit sretPtr 32 ∗ ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0xa40#64) .full kBar ∗ ptsTo (spF + 0x38e0#64) .full kRejPre ∗
          ptsToUninit (spF + 0x3900#64) 32 ∗ ptsToUninit (spF + 0x86c0#64) 32 ∗
          ptsToUninit (spF + 0x86e0#64) 32 ∗ ptsTo (spF + 0x8700#64) .full kRejPre ∗
          ptsToUninit (spF + 0x87c0#64) 32 ∗ bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)))
    (by sep_cancel) ?_
  refine step_call26_kyber (off := 0xe59c) (cap := 1136)
    (r := { offset := 0xe59c, kind := .call26, target := .atom keccak2_136_06Atom.id 0, addend := 0 })
    (keccak2_136_06SingleSpec_frameX30 .full dqCt ctPtr ct.toList)
    hcode dec_rel_e59c (hpl.veneer_decaps 0xe59c dec_mem_e59c) (BitVec.add_zero _)
    (kyberCtx_keccak2_136_06_single_ok hk .full dqCt ctPtr ct.toList)
    (hndef := rfl) (hw0 := dec_w0_e59c) (halign_atom := rfl) (hsp := by rw [hsp3]; exact hspF_al)
    (hcap := by dsimp [keccak2_136_06SingleSpec]; decide)
    (hpre := by
      dsimp -zeta only [keccak2_136_06SingleSpec]
      have hφ : 1568 < 2 ^ 32 ∧ ctPtr.toNat + 1568 ≤ 2 ^ 64 := ⟨by decide, hct_va64⟩
      rw [hsp3, hx0_3, hx1_3, hx2_3, hct_len, eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb4 hcs4 => ?_)
  dsimp -zeta only [keccak2_136_06SingleSpec]
  rw [hsp3, hx0_3, hx1_3, hx2_3]
  have hhCt_len : hCt.length = 32 := sha3_256List_length ct.toList
  have hsp4 : rb4.sp = spF := hcs4.sp_eq.trans hsp3
  have hx29_4 : rb4.x29 = spF + 0x8830#64 := hcs4.x29_eq.trans hx29_3
  have hx19_4 : rb4.x19 = 0x620#64 := hcs4.x19_eq.trans hx19_3
  have hx22_4 : rb4.x22 = ctPtr := hcs4.x22_eq.trans hx22_3
  demote_ptsTo (spF + 0x10c0#64) 32 (by simp)
  demote_ptsTo (spF + 0x6f50#64) 32 hhCt_len
  -- 3. DecFinC + SHAKE-256_32(kRejPre ++ hCt)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb4 ∗ ptsToUninit (spF + 0x10c0#64) 32 ∗
        ptsTo (spF + 0x38e0#64) .full kRejPre ∗ ptsToUninit (spF + 0x3900#64) 32 ∗
        ptsToUninit (spF + 0x86c0#64) 32 ∗ ptsTo (spF + 0x87a0#64) .full hCt ∗
        (StackBelow spF 1136 ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32 ∗
          ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗ ptsTo (spF + 0xa40#64) .full kBar ∗
          ptsTo (spF + 0x6100#64) .full ctPrime ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗
          ptsTo (spF + 0x7770#64) .full ctPrime ∗ ptsToUninit (spF + 0x86e0#64) 32 ∗
          ptsTo (spF + 0x8700#64) .full kRejPre ∗ ptsToUninit (spF + 0x87c0#64) 32 ∗
          bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)))
    (by dsimp only [hCt]; sep_frame) ?_
  refine with_subAtom hcode (subslice_dfinC pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecFinC (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe5a0#64)) ∗
      regsOwn rb4 ∗ ptsToUninit (spF + 0x10c0#64) 32 ∗
      ptsTo (spF + 0x38e0#64) .full kRejPre ∗ ptsToUninit (spF + 0x3900#64) 32 ∗
      ptsToUninit (spF + 0x86c0#64) 32 ∗ ptsTo (spF + 0x87a0#64) .full hCt ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32 ∗
        ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗ ptsTo (spF + 0xa40#64) .full kBar ∗
        ptsTo (spF + 0x6100#64) .full ctPrime ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗
        ptsTo (spF + 0x7770#64) .full ctPrime ∗ ptsToUninit (spF + 0x86e0#64) 32 ∗
        ptsTo (spF + 0x8700#64) .full kRejPre ∗ ptsToUninit (spF + 0x87c0#64) 32 ∗
        bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))
    (by sep_frame) ?_
  refine step_dfinC hkRej hhCt_len hsp4 hspF_al hx29_4
    fun rb5 hsp5 hx29_5 hx19_5 hx20_5 hx21_5 hx22_5 hx0_5 hx1_5 hx2_5 hx3_5 hx4_5 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe5a0#64)).atomAddr
      segDecFinC.id + 0x0054#64 = pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0xe5f4 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb5 ∗
      (StackBelow spF 1136 ∗
        ptsTo (spF + 0x10c0#64) .full (keccakSlicePairBytes (spF + 0x38e0#64) 64 (spF + 0x38e0#64) 64) ∗
        ptsTo (spF + 0x38e0#64) .full (kRejPre ++ hCt) ∗
        ptsToUninit (spF + 0x86c0#64) 32 ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗
        (ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32 ∗
          ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗ ptsTo (spF + 0xa40#64) .full kBar ∗
          ptsTo (spF + 0x6100#64) .full ctPrime ∗ ptsTo (spF + 0x7770#64) .full ctPrime ∗
          ptsToUninit (spF + 0x86e0#64) 32 ∗ ptsTo (spF + 0x8700#64) .full kRejPre ∗
          ptsToUninit (spF + 0x87a0#64) 32 ∗ ptsToUninit (spF + 0x87c0#64) 32 ∗
          bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)))
    (by sep_cancel) ?_
  refine step_call26_kyber (off := 0xe5f4) (cap := 1136)
    (r := { offset := 0xe5f4, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 })
    (keccak2_136_1fSingleSpec_frameX30 32 .full .full (spF + 0x38e0#64) (kRejPre ++ hCt))
    hcode dec_rel_e5f4 (hpl.veneer_decaps 0xe5f4 dec_mem_e5f4) (BitVec.add_zero _)
    (kyberCtx_keccak2_136_1f_single_ok hk 32 .full .full (spF + 0x38e0#64) (kRejPre ++ hCt))
    (hndef := rfl) (hw0 := dec_w0_e5f4) (halign_atom := rfl) (hsp := by rw [hsp5]; exact hspF_al)
    (hcap := by dsimp [keccak2_136_1fSingleSpec]; decide)
    (hpre := by
      dsimp -zeta only [keccak2_136_1fSingleSpec]
      have hφ : (32 = 32 ∨ 32 = 128) ∧ 32#64 = BitVec.ofNat 64 32 ∧ 32#64 = BitVec.ofNat 64 32 ∧
          64 < 2 ^ 32 ∧ (spF + 0x38e0#64).toNat + 64 ≤ 2 ^ 64 :=
        ⟨Or.inl rfl, rfl, rfl, by decide, h38e0_va⟩
      rw [hsp5, hx0_5, hx1_5, hx2_5, hx3_5, hx4_5,
          show (kRejPre ++ hCt).length = 64 by rw [List.length_append, hkRej, hhCt_len],
          eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb6 hcs6 => ?_)
  dsimp -zeta only [keccak2_136_1fSingleSpec]
  rw [hsp5, hx0_5, hx1_5, hx3_5]
  have hssRej_len : ssRej.length = 32 := shake256List_length 32 (kRejPre ++ hCt)
  have hsp6 : rb6.sp = spF := hcs6.sp_eq.trans hsp5
  have hx29_6 : rb6.x29 = spF + 0x8830#64 := hcs6.x29_eq.trans hx29_5
  have hx19_6 : rb6.x19 = 0x620#64 := hcs6.x19_eq.trans (hx19_5.trans hx19_4)
  have hx20_6 : rb6.x20 = spF + 0x38e0#64 := hcs6.x20_eq.trans hx20_5
  have hx21_6 : rb6.x21 = 64#64 := hcs6.x21_eq.trans hx21_5
  have hx22_6 : rb6.x22 = ctPtr := hcs6.x22_eq.trans (hx22_5.trans hx22_4)
  demote_ptsTo (spF + 0x10c0#64) 32 (by simp)
  demote_ptsTo (spF + 0x38e0#64) 64 (by rw [List.length_append, hkRej, hhCt_len])
  demote_ptsTo (spF + 0x6f50#64) 32 hssRej_len
  have h38e0_part :
      ptsToUninit (spF + 0x38e0#64) 64 =
        (ptsToUninit (spF + 0x38e0#64) 32 ∗ ptsToUninit (spF + 0x3900#64) 32) :=
    uninit_split_at spF 0x38e0 32 32
  -- 4. DecFinD + SHA3-256(ct) (#2)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb6 ∗ ptsTo (spF + 0xa40#64) .full kBar ∗
        ptsToUninit (spF + 0x10c0#64) 32 ∗ ptsToUninit (spF + 0x38e0#64) 32 ∗
        ptsToUninit (spF + 0x87c0#64) 32 ∗
        (StackBelow spF 1136 ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32 ∗
          ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗ ptsToUninit (spF + 0x3900#64) 32 ∗
          ptsTo (spF + 0x6100#64) .full ctPrime ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗
          ptsTo (spF + 0x7770#64) .full ctPrime ∗ ptsTo (spF + 0x86c0#64) .full ssRej ∗
          ptsToUninit (spF + 0x86e0#64) 32 ∗ ptsTo (spF + 0x8700#64) .full kRejPre ∗
          ptsToUninit (spF + 0x87a0#64) 32 ∗ bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)))
    (by dsimp only [ssRej, hCt]; sep_rw [h38e0_part]; sep_frame) ?_
  refine with_subAtom hcode (subslice_dfinD pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecFinD (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe5f8#64)) ∗
      regsOwn rb6 ∗ ptsTo (spF + 0xa40#64) .full kBar ∗
      ptsToUninit (spF + 0x10c0#64) 32 ∗ ptsToUninit (spF + 0x38e0#64) 32 ∗
      ptsToUninit (spF + 0x87c0#64) 32 ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32 ∗
        ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗ ptsToUninit (spF + 0x3900#64) 32 ∗
        ptsTo (spF + 0x6100#64) .full ctPrime ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗
        ptsTo (spF + 0x7770#64) .full ctPrime ∗ ptsTo (spF + 0x86c0#64) .full ssRej ∗
        ptsToUninit (spF + 0x86e0#64) 32 ∗ ptsTo (spF + 0x8700#64) .full kRejPre ∗
        ptsToUninit (spF + 0x87a0#64) 32 ∗ bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))
    (by sep_frame) ?_
  refine step_dfinD hkBar hsp6 hspF_al hx19_6 hx22_6 hx29_6
    fun rb7 hsp7 hx29_7 hx19_7 hx20_7 hx21_7 hx22_7 hx0_7 hx1_7 hx2_7 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe5f8#64)).atomAddr
      segDecFinD.id + 0x003c#64 = pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0xe634 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb7 ∗
      (StackBelow spF 1136 ∗
        ptsTo (spF + 0x10c0#64) .full (keccakSlicePairBytes ctPtr 1568 ctPtr 1568) ∗
        ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit (spF + 0x87c0#64) 32 ∗
        ptsToUninit (spF + 0x6f50#64) 32 ∗
        (ptsToUninit sretPtr 32 ∗ ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0xa40#64) .full kBar ∗ ptsTo (spF + 0x38e0#64) .full kBar ∗
          ptsToUninit (spF + 0x3900#64) 32 ∗ ptsTo (spF + 0x6100#64) .full ctPrime ∗
          ptsTo (spF + 0x7770#64) .full ctPrime ∗ ptsTo (spF + 0x86c0#64) .full ssRej ∗
          ptsToUninit (spF + 0x86e0#64) 32 ∗ ptsTo (spF + 0x8700#64) .full kRejPre ∗
          ptsToUninit (spF + 0x87a0#64) 32 ∗ bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)))
    (by sep_cancel) ?_
  refine step_call26_kyber (off := 0xe634) (cap := 1136)
    (r := { offset := 0xe634, kind := .call26, target := .atom keccak2_136_06Atom.id 0, addend := 0 })
    (keccak2_136_06SingleSpec_frameX30 .full dqCt ctPtr ct.toList)
    hcode dec_rel_e634 (hpl.veneer_decaps 0xe634 dec_mem_e634) (BitVec.add_zero _)
    (kyberCtx_keccak2_136_06_single_ok hk .full dqCt ctPtr ct.toList)
    (hndef := rfl) (hw0 := dec_w0_e634) (halign_atom := rfl) (hsp := by rw [hsp7]; exact hspF_al)
    (hcap := by dsimp [keccak2_136_06SingleSpec]; decide)
    (hpre := by
      dsimp -zeta only [keccak2_136_06SingleSpec]
      have hφ : 1568 < 2 ^ 32 ∧ ctPtr.toNat + 1568 ≤ 2 ^ 64 := ⟨by decide, hct_va64⟩
      rw [hsp7, hx0_7, hx1_7, hx2_7, hct_len, eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb8 hcs8 => ?_)
  dsimp -zeta only [keccak2_136_06SingleSpec]
  rw [hsp7, hx0_7, hx1_7, hx2_7]
  have hsp8 : rb8.sp = spF := hcs8.sp_eq.trans hsp7
  have hx29_8 : rb8.x29 = spF + 0x8830#64 := hcs8.x29_eq.trans hx29_7
  have hx20_8 : rb8.x20 = spF + 0x38e0#64 := hcs8.x20_eq.trans (hx20_7.trans hx20_6)
  have hx21_8 : rb8.x21 = 64#64 := hcs8.x21_eq.trans (hx21_7.trans hx21_6)
  have hx22_8 : rb8.x22 = ctPtr := hcs8.x22_eq.trans hx22_7
  demote_ptsTo (spF + 0x10c0#64) 32 (by simp)
  demote_ptsTo (spF + 0x6f50#64) 32 hhCt_len
  -- 5. DecFinE + SHAKE-256_32(kBar ++ hCt)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb8 ∗ ptsToUninit (spF + 0x10c0#64) 32 ∗
        ptsTo (spF + 0x38e0#64) .full kBar ∗ ptsToUninit (spF + 0x3900#64) 32 ∗
        ptsToUninit (spF + 0x86e0#64) 32 ∗ ptsTo (spF + 0x87c0#64) .full hCt ∗
        (StackBelow spF 1136 ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32 ∗
          ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗ ptsTo (spF + 0xa40#64) .full kBar ∗
          ptsTo (spF + 0x6100#64) .full ctPrime ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗
          ptsTo (spF + 0x7770#64) .full ctPrime ∗ ptsTo (spF + 0x86c0#64) .full ssRej ∗
          ptsTo (spF + 0x8700#64) .full kRejPre ∗ ptsToUninit (spF + 0x87a0#64) 32 ∗
          bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)))
    (by dsimp only [hCt]; sep_frame) ?_
  refine with_subAtom hcode (subslice_dfinE pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecFinE (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe638#64)) ∗
      regsOwn rb8 ∗ ptsToUninit (spF + 0x10c0#64) 32 ∗
      ptsTo (spF + 0x38e0#64) .full kBar ∗ ptsToUninit (spF + 0x3900#64) 32 ∗
      ptsToUninit (spF + 0x86e0#64) 32 ∗ ptsTo (spF + 0x87c0#64) .full hCt ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32 ∗
        ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗ ptsTo (spF + 0xa40#64) .full kBar ∗
        ptsTo (spF + 0x6100#64) .full ctPrime ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗
        ptsTo (spF + 0x7770#64) .full ctPrime ∗ ptsTo (spF + 0x86c0#64) .full ssRej ∗
        ptsTo (spF + 0x8700#64) .full kRejPre ∗ ptsToUninit (spF + 0x87a0#64) 32 ∗
        bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))
    (by sep_frame) ?_
  refine step_dfinE hkBar hhCt_len hsp8 hspF_al hx20_8 hx21_8 hx29_8
    fun rb9 hsp9 hx29_9 hx22_9 hx0_9 hx1_9 hx2_9 hx3_9 hx4_9 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe638#64)).atomAddr
      segDecFinE.id + 0x0048#64 = pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0xe680 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb9 ∗
      (StackBelow spF 1136 ∗
        ptsTo (spF + 0x10c0#64) .full (keccakSlicePairBytes (spF + 0x38e0#64) 64 (spF + 0x38e0#64) 64) ∗
        ptsTo (spF + 0x38e0#64) .full (kBar ++ hCt) ∗
        ptsToUninit (spF + 0x86e0#64) 32 ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗
        (ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32 ∗
          ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗ ptsTo (spF + 0xa40#64) .full kBar ∗
          ptsTo (spF + 0x6100#64) .full ctPrime ∗ ptsTo (spF + 0x7770#64) .full ctPrime ∗
          ptsTo (spF + 0x86c0#64) .full ssRej ∗ ptsTo (spF + 0x8700#64) .full kRejPre ∗
          ptsToUninit (spF + 0x87a0#64) 32 ∗ ptsToUninit (spF + 0x87c0#64) 32 ∗
          bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)))
    (by sep_cancel) ?_
  refine step_call26_kyber (off := 0xe680) (cap := 1136)
    (r := { offset := 0xe680, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 })
    (keccak2_136_1fSingleSpec_frameX30 32 .full .full (spF + 0x38e0#64) (kBar ++ hCt))
    hcode dec_rel_e680 (hpl.veneer_decaps 0xe680 dec_mem_e680) (BitVec.add_zero _)
    (kyberCtx_keccak2_136_1f_single_ok hk 32 .full .full (spF + 0x38e0#64) (kBar ++ hCt))
    (hndef := rfl) (hw0 := dec_w0_e680) (halign_atom := rfl) (hsp := by rw [hsp9]; exact hspF_al)
    (hcap := by dsimp [keccak2_136_1fSingleSpec]; decide)
    (hpre := by
      dsimp -zeta only [keccak2_136_1fSingleSpec]
      have hφ : (32 = 32 ∨ 32 = 128) ∧ 32#64 = BitVec.ofNat 64 32 ∧ 32#64 = BitVec.ofNat 64 32 ∧
          64 < 2 ^ 32 ∧ (spF + 0x38e0#64).toNat + 64 ≤ 2 ^ 64 :=
        ⟨Or.inl rfl, rfl, rfl, by decide, h38e0_va⟩
      rw [hsp9, hx0_9, hx1_9, hx2_9, hx3_9, hx4_9,
          show (kBar ++ hCt).length = 64 by rw [List.length_append, hkBar, hhCt_len],
          eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb10 hcs10 => ?_)
  dsimp -zeta only [keccak2_136_1fSingleSpec]
  rw [hsp9, hx0_9, hx1_9, hx3_9]
  have hssGood_len : ssGood.length = 32 := shake256List_length 32 (kBar ++ hCt)
  have hsp10 : rb10.sp = spF := hcs10.sp_eq.trans hsp9
  have hx22_10 : rb10.x22 = ctPtr := hcs10.x22_eq.trans (hx22_9.trans hx22_8)
  demote_ptsTo (spF + 0x10c0#64) 32 (by simp)
  demote_ptsTo (spF + 0x38e0#64) 64 (by rw [List.length_append, hkBar, hhCt_len])
  demote_ptsTo (spF + 0x6f50#64) 32 hssGood_len
  -- 6. DecFinF + compare_ciphertexts_select_shared_secret_in_constant_time
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb10 ∗ ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗
        (StackBelow spF 1136 ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32 ∗
          ptsTo (spF + 0xa40#64) .full kBar ∗ ptsToUninit (spF + 0x10c0#64) 32 ∗
          ptsToUninit (spF + 0x38e0#64) 64 ∗ ptsTo (spF + 0x6100#64) .full ctPrime ∗
          ptsToUninit (spF + 0x6f50#64) 32 ∗ ptsTo (spF + 0x7770#64) .full ctPrime ∗
          ptsTo (spF + 0x86c0#64) .full ssRej ∗ ptsTo (spF + 0x86e0#64) .full ssGood ∗
          ptsTo (spF + 0x8700#64) .full kRejPre ∗ ptsToUninit (spF + 0x87a0#64) 32 ∗
          ptsToUninit (spF + 0x87c0#64) 32 ∗ bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)))
    (by dsimp only [ssGood, ssRej, hCt]; sep_frame) ?_
  refine with_subAtom hcode (subslice_dfinF pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segDecFinF (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe684#64)) ∗
      regsOwn rb10 ∗ ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗ ptsTo ctPtr dqCt ct.toList ∗ ptsToUninit sretPtr 32 ∗
        ptsTo (spF + 0xa40#64) .full kBar ∗ ptsToUninit (spF + 0x10c0#64) 32 ∗
        ptsToUninit (spF + 0x38e0#64) 64 ∗ ptsTo (spF + 0x6100#64) .full ctPrime ∗
        ptsToUninit (spF + 0x6f50#64) 32 ∗ ptsTo (spF + 0x7770#64) .full ctPrime ∗
        ptsTo (spF + 0x86c0#64) .full ssRej ∗ ptsTo (spF + 0x86e0#64) .full ssGood ∗
        ptsTo (spF + 0x8700#64) .full kRejPre ∗ ptsToUninit (spF + 0x87a0#64) 32 ∗
        ptsToUninit (spF + 0x87c0#64) 32 ∗ bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))
    (by sep_frame) ?_
  refine step_dfinF hsp10 hspF_al hx22_10
    fun rb11 hsp11 hx0_11 hx1_11 hx2_11 hx3_11 hx4_11 hx5_11 hx6_11 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe684#64)).atomAddr
      segDecFinF.id + 0x0028#64 = pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 0xe6ac by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb11 ∗
      (StackBelow spF 1136 ∗
        ptsTo ctPtr dqCt ct.toList ∗ ptsTo (spF + 0x7770#64) .full ctPrime ∗
        ptsTo (spF + 0x86e0#64) .full ssGood ∗ ptsTo (spF + 0x86c0#64) .full ssRej ∗
        ptsToUninit sretPtr 32 ∗
        (ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗ ptsTo (spF + 0xa40#64) .full kBar ∗
          ptsToUninit (spF + 0x10c0#64) 32 ∗ ptsToUninit (spF + 0x38e0#64) 64 ∗
          ptsTo (spF + 0x6100#64) .full ctPrime ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗
          ptsTo (spF + 0x8700#64) .full kRejPre ∗ ptsToUninit (spF + 0x87a0#64) 32 ∗
          ptsToUninit (spF + 0x87c0#64) 32 ∗ bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)))
    (by dsimp only [ssGood, ssRej, hCt]; sep_cancel) ?_
  refine step_call26_kyber (off := 0xe6ac) (cap := 1136)
    (r := { offset := 0xe6ac, kind := .call26,
            target := .atom rNvNtCsfhQiQHXAZCx_14libcrux_ml_kem17constant_time_ops57compare_ciphertexts_select_shared_secret_in_constant_timeAtom.id 0,
            addend := 0 })
    (compareCiphertextsSelectSharedSecretSpec_frameX30 49 dqCt .full .full .full ct.toList ctPrime ssGood ssRej)
    hcode dec_rel_e6ac (hpl.veneer_decaps 0xe6ac dec_mem_e6ac) (BitVec.add_zero _)
    (kyberCtx_compare_select_ok hpl 49 dqCt .full .full .full ct.toList ctPrime ssGood ssRej)
    (hndef := rfl) (hw0 := dec_w0_e6ac) (halign_atom := rfl) (hsp := by rw [hsp11]; exact hspF_al)
    (hcap := by dsimp [compareCiphertextsSelectSharedSecretSpec]; decide)
    (hpre := by
      dsimp -zeta only [compareCiphertextsSelectSharedSecretSpec]
      have hφ : 1 ≤ 49 ∧ 49 ≤ 63 ∧ 1568 = 32 * 49 ∧ 1568 = 32 * 49 ∧
          32 = 32 ∧ 32 = 32 ∧ 1568#64 = BitVec.ofNat 64 (32 * 49) ∧ 1568#64 = BitVec.ofNat 64 (32 * 49) :=
        ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [hsp11, hx0_11, hx1_11, hx2_11, hx3_11, hx4_11, hx5_11, hx6_11,
          hct_len, hctP, hssGood_len, hssRej_len, eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]
      dsimp only [ssGood, ssRej, hCt]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb12 hcs12 => ?_)
  dsimp -zeta only [compareCiphertextsSelectSharedSecretSpec]
  rw [hsp11, hx0_11, hx1_11, hx3_11, hx5_11, hx6_11]
  have hsp12 : rb12.sp = spF := hcs12.sp_eq.trans hsp11
  demote_ptsTo (spF + 0x80#64) 8 (by simp)
  demote_ptsTo (spF + 0xa40#64) 32 hkBar
  demote_ptsTo (spF + 0x6100#64) 1568 hctP
  demote_ptsTo (spF + 0x7770#64) 1568 hctP
  demote_ptsTo (spF + 0x86c0#64) 32 hssRej_len
  demote_ptsTo (spF + 0x86e0#64) 32 hssGood_len
  demote_ptsTo (spF + 0x8700#64) 32 hkRej
  have hframe_reunite :
      ptsToUninit spF 0x87f0 =
        (ptsToUninit spF 0x80 ∗ ptsToUninit (spF + 0x80#64) 8 ∗
         ptsToUninit (spF + 0x88#64) 0x9b8 ∗ ptsToUninit (spF + 0xa40#64) 32 ∗
         ptsToUninit (spF + 0xa60#64) 0x660 ∗ ptsToUninit (spF + 0x10c0#64) 32 ∗
         ptsToUninit (spF + 0x10e0#64) 0x2800 ∗ ptsToUninit (spF + 0x38e0#64) 64 ∗
         ptsToUninit (spF + 0x3920#64) 0x27e0 ∗ ptsToUninit (spF + 0x6100#64) 1568 ∗
         ptsToUninit (spF + 0x6720#64) 0x830 ∗ ptsToUninit (spF + 0x6f50#64) 32 ∗
         ptsToUninit (spF + 0x6f70#64) 0x800 ∗ ptsToUninit (spF + 0x7770#64) 1568 ∗
         ptsToUninit (spF + 0x7d90#64) 0x930 ∗ ptsToUninit (spF + 0x86c0#64) 32 ∗
         ptsToUninit (spF + 0x86e0#64) 32 ∗ ptsToUninit (spF + 0x8700#64) 32 ∗
         ptsToUninit (spF + 0x8720#64) 0x80 ∗ ptsToUninit (spF + 0x87a0#64) 32 ∗
         ptsToUninit (spF + 0x87c0#64) 32 ∗ ptsToUninit (spF + 0x87e0#64) 16) := by
    conv_lhs =>
      rw [← BitVec.add_zero spF, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          uninit_split_at spF 0 0x80 0x8770, uninit_split_at spF 0x80 8 0x8768,
          uninit_split_at spF 0x88 0x9b8 0x7db0, uninit_split_at spF 0xa40 32 0x7d90,
          uninit_split_at spF 0xa60 0x660 0x7730, uninit_split_at spF 0x10c0 32 0x7710,
          uninit_split_at spF 0x10e0 0x2800 0x4f10, uninit_split_at spF 0x38e0 64 0x4ed0,
          uninit_split_at spF 0x3920 0x27e0 0x26f0, uninit_split_at spF 0x6100 1568 0x20d0,
          uninit_split_at spF 0x6720 0x830 0x18a0, uninit_split_at spF 0x6f50 32 0x1880,
          uninit_split_at spF 0x6f70 0x800 0x1080, uninit_split_at spF 0x7770 1568 0xa60,
          uninit_split_at spF 0x7d90 0x930 0x130, uninit_split_at spF 0x86c0 32 0x110,
          uninit_split_at spF 0x86e0 32 0xf0, uninit_split_at spF 0x8700 32 0xd0,
          uninit_split_at spF 0x8720 0x80 0x50, uninit_split_at spF 0x87a0 32 0x30,
          uninit_split_at spF 0x87c0 32 16]
    simp only [Nat.reduceAdd, BitVec.add_zero]
  have hsp12_def : rb12.sp = ((rb0.sp - 160#64) - 32768#64) - 2032#64 := by
    rw [hsp12, hspF_def, hsp1_def]
  refine Reaches.mono_pre ?_
    (step_decaps_epilogue_ret
      (Q := ptsTo ctPtr dqCt ct.toList ∗
        ptsTo sretPtr .full (if ct.toList == ctPrime then ssGood else ssRej) ∗ Q)
      hcode hsp0_ge hsp0_al hsp12_def)
  dsimp only [bgIdle, ssGood, ssRej, hCt]
  sep_rw [hframe_reunite.symm]
  rw [hspF_def, hsp1_def]
  sep_cancel

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsGlueFin
