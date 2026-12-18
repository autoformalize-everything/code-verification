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
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0

/-!
# Final KDF, Ciphertext Copy, & Epilogue Return (`+0xabe8 .. +0xacf8`) for `neon::kyber_encapsulate` (`KyberEncapsGlueFin`)

Verifies the concluding pipeline of `neon::kyber_encapsulate`: copying `ct` (`1568` B) to `sretPtr`,
computing `hCt := SHA3-256(ct)` and `ss := SHAKE-256_32(kBar || hCt)`, writing `ss` (`32` B) to
`sretPtr + 1568`, demoting the `32,992`-byte local stack frame back to `ptsToUninit spF 0x80e0`,
and returning via `step_encaps_epilogue_ret` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueFin

open Arm64 (leBytes64 leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (CalleeSavedPreserved MachineRegs Reaches SepProp StackBelow ptsTo ptsToUninit regsOwn)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement relocSiteAt)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX30)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  sha3_256List shake256List
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  sha3_256List_length shake256List_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccak2_136_06Atom keccak2_136_1fAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes
  keccak2_136_06SingleSpec keccak2_136_06SingleSpec_frameX30
  keccak2_136_1fSingleSpec keccak2_136_1fSingleSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  encapsNeonCallOffs Kyber1024Placement Kyber1024LoadedCtx
  kyberCtx_memcpy_uninit_ok kyberCtx_keccak2_136_06_single_ok kyberCtx_keccak2_136_1f_single_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (
  calleeSaveSlot160 bind_regs with_subAtom step_call26_kyber step_encaps_epilogue_ret
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (
  bv64_add_sub uninit_split_at ptsTo_merge_at keccak_desc_merge
  leBytes128_pair_32 leBytes128_slice16_pair_32
)

/-! ## 1. Sub-Atom Slices (`+0xabe8 .. +0xacc4`) -/

@[expose] def segEncFinA : CodeAtom := subAtom 5030 (kyber_slice_bytes% kyberEncapsNeonAtom 0xabe8 0x0020)
@[expose] def segEncFinB : CodeAtom := subAtom 5031 (kyber_slice_bytes% kyberEncapsNeonAtom 0xac0c 0x0014)
@[expose] def segEncFinC : CodeAtom := subAtom 5032 (kyber_slice_bytes% kyberEncapsNeonAtom 0xac24 0x0038)
@[expose] def segEncFinD : CodeAtom := subAtom 5033 (kyber_slice_bytes% kyberEncapsNeonAtom 0xac60 0x0050)
@[expose] def segEncFinE : CodeAtom := subAtom 5034 (kyber_slice_bytes% kyberEncapsNeonAtom 0xacb4 0x0010)

theorem segEncFinA_len : segEncFinA.bytes.length = 0x0020 := rfl
theorem segEncFinA_norel : segEncFinA.relocs = [] := rfl
theorem segEncFinA_al : Nat.max segEncFinA.align 4 % 4 = 0 := rfl

theorem segEncFinB_len : segEncFinB.bytes.length = 0x0014 := rfl
theorem segEncFinB_norel : segEncFinB.relocs = [] := rfl
theorem segEncFinB_al : Nat.max segEncFinB.align 4 % 4 = 0 := rfl

theorem segEncFinC_len : segEncFinC.bytes.length = 0x0038 := rfl
theorem segEncFinC_norel : segEncFinC.relocs = [] := rfl
theorem segEncFinC_al : Nat.max segEncFinC.align 4 % 4 = 0 := rfl

theorem segEncFinD_len : segEncFinD.bytes.length = 0x0050 := rfl
theorem segEncFinD_norel : segEncFinD.relocs = [] := rfl
theorem segEncFinD_al : Nat.max segEncFinD.align 4 % 4 = 0 := rfl

theorem segEncFinE_len : segEncFinE.bytes.length = 0x0010 := rfl
theorem segEncFinE_norel : segEncFinE.relocs = [] := rfl
theorem segEncFinE_al : Nat.max segEncFinE.align 4 % 4 = 0 := rfl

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

private def encFinWin : List (BitVec 8) := kyber_slice_bytes% kyberEncapsNeonAtom 0xabe8 0x00dc

private theorem encFinWin_eq :
    encFinWin = (kyberEncapsNeonAtom.bytes.drop 0xabe8).take 0x00dc :=
  fast_slice_eq rfl rfl

private theorem encFin_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0xabe8 ≤ start := by decide)
    (hbnd : start - 0xabe8 + len ≤ 0x00dc := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0xabe8) encFinWin)).isSome = true := by rfl) :
    sub = (kyberEncapsNeonAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := encFinWin) (start := start - 0xabe8) (len := len) hlen hm
  rw [encFinWin_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0xabe8 + (start - 0xabe8) = start by omega] at hsub
  exact hsub

theorem subslice_finA (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segEncFinA (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xabe8#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0xabe8) (len := 0x0020)
    kyberEncapsNeonAtom_bytes_len encFin_slice_eq (hrel := by decide +kernel)

theorem subslice_finB (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segEncFinB (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xac0c#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0xac0c) (len := 0x0014)
    kyberEncapsNeonAtom_bytes_len encFin_slice_eq (hrel := by decide +kernel)

theorem subslice_finC (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segEncFinC (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xac24#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0xac24) (len := 0x0038)
    kyberEncapsNeonAtom_bytes_len encFin_slice_eq (hrel := by decide +kernel)

theorem subslice_finD (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segEncFinD (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xac60#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0xac60) (len := 0x0050)
    kyberEncapsNeonAtom_bytes_len encFin_slice_eq (hrel := by decide +kernel)

theorem subslice_finE (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded segEncFinE (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xacb4#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0xacb4) (len := 0x0010)
    kyberEncapsNeonAtom_bytes_len encFin_slice_eq (hrel := by decide +kernel)

/-! ## 2. Straight-Line Segments `FinA .. FinE` (`+0xabe8 .. +0xacc4`) -/

private theorem step_finA {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = spF + 0x70e0#64 → rb1.x1 = spF + 0x5a70#64 → rb1.x2 = 0x620#64 →
      rb1.x19 = 0x620#64 → rb1.x20 = spF + 0x70e0#64 →
      Reaches onExit (pl.atomAddr segEncFinA.id + 0x0020#64)
        (CodeAtomLoaded segEncFinA pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr segEncFinA.id + 0#64)
      (CodeAtomLoaded segEncFinA pl ∗ regsOwn rb ∗ R) post := by
  subst hsp
  sym_kyber_seg segEncFinA segEncFinA_len segEncFinA_norel segEncFinA_al to 0x0020
  apply bind_regs; intro rb1 hrb1
  exact hcont rb1
    (by subst hrb1; rfl) (by subst hrb1; rfl)
    (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
    (by subst hrb1; rfl) (by subst hrb1; rfl)

private theorem step_finB {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {spF sretPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 →
      rb1.x0 = sretPtr → rb1.x1 = spF + 0x70e0#64 → rb1.x2 = 0x620#64 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = sretPtr →
      Reaches onExit (pl.atomAddr segEncFinB.id + 0x0014#64)
        (CodeAtomLoaded segEncFinB pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗ R) post) :
    Reaches onExit (pl.atomAddr segEncFinB.id + 0#64)
      (CodeAtomLoaded segEncFinB pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗ R) post := by
  subst hsp
  sym_kyber_seg segEncFinB segEncFinB_len segEncFinB_norel segEncFinB_al to 0x0014
  apply bind_regs; intro rb1 hrb1
  exact hcont rb1
    (by subst hrb1; rfl) (by subst hrb1; rfl)
    (by subst hrb1; rfl)
    (by subst hrb1; rfl) (by subst hrb1; rfl)
    (by subst hrb1; rfl) (by subst hrb1; rfl)
    (by subst hrb1; rfl)

private theorem step_finC {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {kBar : List (BitVec 8)}
    {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hkBar : kBar.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx19 : rb.x19 = 0x620#64) (hx20 : rb.x20 = spF + 0x70e0#64)
    (hx29 : rb.x29 = spF + 0x8120#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = spF + 0x8120#64 →
      rb1.x0 = spF + 0xa30#64 → rb1.x1 = spF + 0x8090#64 → rb1.x2 = spF + 0x68c0#64 →
      rb1.x21 = rb.x21 →
      Reaches onExit (pl.atomAddr segEncFinC.id + 0x0038#64)
        (CodeAtomLoaded segEncFinC pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x9f0#64) .full kBar ∗
          ptsTo (spF + 0xa30#64) .full (keccakSlicePairBytes (spF + 0x70e0#64) 1568 (spF + 0x70e0#64) 1568) ∗
          ptsTo (spF + 0x3250#64) .full kBar ∗
          ptsToUninit (spF + 0x8090#64) 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr segEncFinC.id + 0#64)
      (CodeAtomLoaded segEncFinC pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x9f0#64) .full kBar ∗
        ptsToUninit (spF + 0xa30#64) 32 ∗
        ptsToUninit (spF + 0x3250#64) 32 ∗
        ptsToUninit (spF + 0x8090#64) 32 ∗ R) post := by
  subst hsp
  have ha30_split : ptsToUninit (rb.sp + 0xa30#64) 32 = uninitSlots rb.sp 0xa30 8 4 :=
    ptsToUninit_eq_uninitSlots rb.sp 0xa30 8 4 (by decide)
  have h3250_split : ptsToUninit (rb.sp + 0x3250#64) 32 = uninitSlots rb.sp 0x3250 16 2 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x3250 16 2 (by decide)
  have h8090_to_x29 : rb.sp + 0x8090#64 = rb.x29 - 144#64 := by
    rw [hx29, bv64_add_sub]; rfl
  have h8090_from_x29 : (rb.sp + 0x8120#64) - 144#64 = rb.sp + 0x8090#64 := by
    rw [bv64_add_sub]; rfl
  have h8090_pre : ptsToUninit (rb.sp + 0x8090#64) 32 = ptsToUninit (rb.x29 - 144#64) 32 := by
    rw [h8090_to_x29]
  sep_rw [ha30_split]; sep_rw [h3250_split]; sep_rw [h8090_pre]
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segEncFinC segEncFinC_len segEncFinC_norel segEncFinC_al to 0x0038
  apply bind_regs; intro rb1 hrb1
  simp only [hx19, hx20, hx29, h8090_from_x29] at hrb1 ⊢
  demote_ptsTo (rb.sp + 0x8090#64) 32 (by simp)
  have hdesc := keccak_desc_merge rb.sp 0xa30 (rb.sp + 0x70e0#64) 1568 (rb.sp + 0x70e0#64) 1568
  simp only [Nat.reduceAdd] at hdesc
  have hm3250 :
      (ptsTo (rb.sp + 0x3250#64) .full
         (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kBar 0 16) 0)) ∗
       ptsTo (rb.sp + 0x3260#64) .full
         (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kBar 16 16) 0))) =
      ptsTo (rb.sp + 0x3250#64) .full kBar := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0x3250) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kBar 0 16) 0))
      (bs2 := leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kBar 16 16) 0)) (by simp)
    simp only [AtomSep.Pure.leBytes128_length, Nat.reduceAdd, leBytes128_slice16_pair_32 hkBar] at h
    exact h
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl))
  sep_rw [hdesc]; sep_rw [hm3250]; sep_frame

private theorem step_finD {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {kBar hCt : List (BitVec 8)}
    {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hkBar : kBar.length = 32) (hhCt : hCt.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx29 : rb.x29 = spF + 0x8120#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = spF + 0x8120#64 →
      rb1.x0 = spF + 0xa30#64 → rb1.x1 = spF + 0x7ff0#64 → rb1.x2 = 32#64 →
      rb1.x3 = spF + 0x68c0#64 → rb1.x4 = 32#64 →
      rb1.x21 = rb.x21 →
      Reaches onExit (pl.atomAddr segEncFinD.id + 0x0050#64)
        (CodeAtomLoaded segEncFinD pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0xa30#64) .full (keccakSlicePairBytes (spF + 0x3250#64) 64 (spF + 0x3250#64) 64) ∗
          ptsTo (spF + 0x3250#64) .full (kBar ++ hCt) ∗
          ptsToUninit (spF + 0x7ff0#64) 32 ∗
          ptsToUninit (spF + 0x8090#64) 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr segEncFinD.id + 0#64)
      (CodeAtomLoaded segEncFinD pl ∗ regsOwn rb ∗
        ptsToUninit (spF + 0xa30#64) 32 ∗
        ptsTo (spF + 0x3250#64) .full kBar ∗
        ptsToUninit (spF + 0x3270#64) 32 ∗
        ptsToUninit (spF + 0x7ff0#64) 32 ∗
        ptsTo (spF + 0x8090#64) .full hCt ∗ R) post := by
  subst hsp
  have ha30_split : ptsToUninit (rb.sp + 0xa30#64) 32 = uninitSlots rb.sp 0xa30 8 4 :=
    ptsToUninit_eq_uninitSlots rb.sp 0xa30 8 4 (by decide)
  have h3270_split : ptsToUninit (rb.sp + 0x3270#64) 32 = uninitSlots rb.sp 0x3270 16 2 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x3270 16 2 (by decide)
  have h7ff0_split : ptsToUninit (rb.sp + 0x7ff0#64) 32 = uninitSlots rb.sp 0x7ff0 16 2 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x7ff0 16 2 (by decide)
  have h8090_to_x29 : rb.sp + 0x8090#64 = rb.x29 - 144#64 := by
    rw [hx29, bv64_add_sub]; rfl
  have h8090_from_x29 : (rb.sp + 0x8120#64) - 144#64 = rb.sp + 0x8090#64 := by
    rw [bv64_add_sub]; rfl
  have h8090_pre : ptsTo (rb.sp + 0x8090#64) .full hCt = ptsTo (rb.x29 - 144#64) .full hCt := by
    rw [h8090_to_x29]
  sep_rw [ha30_split]; sep_rw [h3270_split]; sep_rw [h7ff0_split]; sep_rw [h8090_pre]
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segEncFinD segEncFinD_len segEncFinD_norel segEncFinD_al to 0x0050
  apply bind_regs; intro rb1 hrb1
  simp only [hx29, h8090_from_x29] at hrb1 ⊢
  demote_ptsTo (rb.sp + 0x8090#64) 32 hhCt
  demote_ptsTo (rb.sp + 0x7ff0#64) 16 (by simp)
  demote_ptsTo (rb.sp + 0x8000#64) 16 (by simp)
  have hm7ff0 : (ptsToUninit (rb.sp + 0x7ff0#64) 16 ∗ ptsToUninit (rb.sp + 0x8000#64) 16) =
      ptsToUninit (rb.sp + 0x7ff0#64) 32 :=
    (uninit_split_at rb.sp 0x7ff0 16 16).symm
  have hdesc := keccak_desc_merge rb.sp 0xa30 (rb.sp + 0x3250#64) 64 (rb.sp + 0x3250#64) 64
  simp only [Nat.reduceAdd] at hdesc
  have hm3270 :
      (ptsTo (rb.sp + 0x3270#64) .full (leBytes128 (word128OfBytesLE hCt 0)) ∗
       ptsTo (rb.sp + 0x3280#64) .full (leBytes128 (word128OfBytesLE hCt 16))) =
      ptsTo (rb.sp + 0x3270#64) .full hCt := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0x3270) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE hCt 0))
      (bs2 := leBytes128 (word128OfBytesLE hCt 16)) (by simp)
    have hp := leBytes128_pair_32 hhCt
    rw [AtomSep.readSlice_zero_full hhCt] at hp
    simp only [AtomSep.Pure.leBytes128_length, Nat.reduceAdd, hp] at h
    exact h
  have hm3250 :
      (ptsTo (rb.sp + 0x3250#64) .full kBar ∗ ptsTo (rb.sp + 0x3270#64) .full hCt) =
      ptsTo (rb.sp + 0x3250#64) .full (kBar ++ hCt) := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0x3250) (dq := .full)
      (bs1 := kBar) (bs2 := hCt) (by omega)
    rwa [hkBar] at h
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))
  sep_rw [hm7ff0]; sep_rw [hdesc]; sep_rw [hm3270]; sep_rw [hm3250]; sep_frame

private theorem step_finE {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ss : List (BitVec 8)}
    {rb : MachineRegs} {spF sretPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hss : ss.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx21 : rb.x21 = sretPtr)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF →
      Reaches onExit (pl.atomAddr segEncFinE.id + 0x0010#64)
        (CodeAtomLoaded segEncFinE pl ∗ regsOwn rb1 ∗
          ptsToUninit (spF + 0x7ff0#64) 32 ∗
          ptsTo (sretPtr + 0x620#64) .full ss ∗ R) post) :
    Reaches onExit (pl.atomAddr segEncFinE.id + 0#64)
      (CodeAtomLoaded segEncFinE pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x7ff0#64) .full ss ∗
        ptsToUninit (sretPtr + 0x620#64) 32 ∗ R) post := by
  subst hsp hx21
  have hsret_split : ptsToUninit (rb.x21 + 0x620#64) 32 = uninitSlots rb.x21 0x620 16 2 :=
    ptsToUninit_eq_uninitSlots rb.x21 0x620 16 2 (by decide)
  sep_rw [hsret_split]
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segEncFinE segEncFinE_len segEncFinE_norel segEncFinE_al to 0x0010
  apply bind_regs; intro rb1 hrb1
  demote_ptsTo (rb.sp + 0x7ff0#64) 32 hss
  have hmsret :
      (ptsTo (rb.x21 + 0x620#64) .full
         (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice ss 0 16) 0)) ∗
       ptsTo (rb.x21 + 0x630#64) .full
         (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice ss 16 16) 0))) =
      ptsTo (rb.x21 + 0x620#64) .full ss := by
    have h := ptsTo_merge_at (base := rb.x21) (off := 0x620) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice ss 0 16) 0))
      (bs2 := leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice ss 16 16) 0)) (by simp)
    simp only [AtomSep.Pure.leBytes128_length, Nat.reduceAdd, leBytes128_slice16_pair_32 hss] at h
    exact h
  refine Reaches.mono_pre ?_ (hcont rb1 (by subst hrb1; rfl))
  sep_rw [hmsret]; sep_frame

/-! ## 3. Composed `step_encaps_finish` (`+0xabe8 .. +0xacf8`) -/

private theorem getD_take_lt {α : Type} (xs : List α) (len k : Nat) (d : α) (hk : k < len) :
    (xs.take len).getD k d = xs.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

private theorem word32_of_slice {block slice : List (BitVec 8)} {off len sub offFull : Nat}
    (hsl : (block.drop off).take len = slice) (hoff : off + sub = offFull) (hbnd : sub + 4 ≤ len)
    (hw : (word32OfBytesLE slice sub) &&& 0xfc000000#32 = 0x94000000#32) :
    (word32OfBytesLE block offFull) &&& 0xfc000000#32 = 0x94000000#32 := by
  subst hoff; rw [← hw, ← hsl]; unfold word32OfBytesLE
  rw [getD_take_lt _ len (sub + 3) 0#8 (by omega), getD_take_lt _ len (sub + 2) 0#8 (by omega),
      getD_take_lt _ len (sub + 1) 0#8 (by omega), getD_take_lt _ len sub 0#8 (by omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]

private def encFinCallSlice : List (BitVec 8) := kyber_slice_bytes% kyberEncapsNeonAtom 0xac08 172
private theorem encFinCallSlice_eq :
    (kyberEncapsNeonAtom.bytes.drop 0xac08).take 172 = encFinCallSlice :=
  (encFin_slice_eq (sub := encFinCallSlice) (start := 0xac08) (len := 172)).symm

private theorem enc_rel_ac08 :
    relocSiteAt kyberEncapsNeonAtom.relocs 0xac08 =
      some { offset := 0xac08, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by
  decide +kernel
private theorem enc_rel_ac20 :
    relocSiteAt kyberEncapsNeonAtom.relocs 0xac20 =
      some { offset := 0xac20, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by
  decide +kernel
private theorem enc_rel_ac5c :
    relocSiteAt kyberEncapsNeonAtom.relocs 0xac5c =
      some { offset := 0xac5c, kind := .call26, target := .atom keccak2_136_06Atom.id 0, addend := 0 } := by
  decide +kernel
private theorem enc_rel_acb0 :
    relocSiteAt kyberEncapsNeonAtom.relocs 0xacb0 =
      some { offset := 0xacb0, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 } := by
  decide +kernel

private theorem enc_w0_ac08 : (word32OfBytesLE kyberEncapsNeonAtom.bytes 0xac08) &&& 0xfc000000#32 = 0x94000000#32 :=
  word32_of_slice (sub := 0x00) encFinCallSlice_eq rfl (by omega) (by decide +kernel)
private theorem enc_w0_ac20 : (word32OfBytesLE kyberEncapsNeonAtom.bytes 0xac20) &&& 0xfc000000#32 = 0x94000000#32 :=
  word32_of_slice (sub := 0x18) encFinCallSlice_eq rfl (by omega) (by decide +kernel)
private theorem enc_w0_ac5c : (word32OfBytesLE kyberEncapsNeonAtom.bytes 0xac5c) &&& 0xfc000000#32 = 0x94000000#32 :=
  word32_of_slice (sub := 0x54) encFinCallSlice_eq rfl (by omega) (by decide +kernel)
private theorem enc_w0_acb0 : (word32OfBytesLE kyberEncapsNeonAtom.bytes 0xacb0) &&& 0xfc000000#32 = 0x94000000#32 :=
  word32_of_slice (sub := 0xa8) encFinCallSlice_eq rfl (by omega) (by decide +kernel)

private theorem enc_mem_ac08 : 0xac08 ∈ encapsNeonCallOffs := by decide +kernel
private theorem enc_mem_ac20 : 0xac20 ∈ encapsNeonCallOffs := by decide +kernel
private theorem enc_mem_ac5c : 0xac5c ∈ encapsNeonCallOffs := by decide +kernel
private theorem enc_mem_acb0 : 0xacb0 ∈ encapsNeonCallOffs := by decide +kernel

/-- Steps `kyberEncapsNeonAtom` `+0xabe8 .. +0xacf8` through `memcpy(ct)`, `SHA3-256(ct)`,
    `SHAKE-256_32(kBar || hCt)`, `sretPtr` write, local stack frame demotion, and `ret`. -/
theorem step_encaps_finish {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    {rb0 rb : MachineRegs} {sp1 spF sretPtr : BitVec 64} {kBar ct : List (BitVec 8)}
    {Q : SepProp}
    (hkBar : kBar.length = 32) (hct : ct.length = 1568)
    (hsp0_ge : 34288 ≤ rb0.sp.toNat) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hsp1_def : sp1 = rb0.sp - 160#64) (hspF_def : spF = (sp1 - 32768#64) - 224#64)
    (hsp : rb.sp = spF) (hx29 : rb.x29 = spF + 0x8120#64) :
    let hCt := sha3_256List ct
    let ss := shake256List 32 (kBar ++ hCt)
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xabe8#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsToUninit sretPtr 1600 ∗
        ptsToUninit spF 0x08 ∗
        ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
        ptsToUninit (spF + 0x10#64) 0x9e0 ∗
        ptsTo (spF + 0x9f0#64) .full kBar ∗
        ptsToUninit (spF + 0xa10#64) 0x5060 ∗
        ptsTo (spF + 0x5a70#64) .full ct ∗
        ptsToUninit (spF + 0x6090#64) 0x2050 ∗
        calleeSaveSlot160 sp1 rb0 ∗ Q)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 34288 ∗
          ptsTo sretPtr .full (ct ++ ss) ∗ Q) := by
  intro hCt ss
  have hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  have hsp0_lt := rb0.sp.isLt
  have hspF_nat : spF.toNat = rb0.sp.toNat - 33152 := by
    rw [hspF_def, hsp1_def]
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  have hspF_al : spF.toNat % 16 = 0 := by omega
  have hspF_va : spF.toNat + 0x80e0 ≤ 2 ^ 64 := by omega
  refine Reaches.mono_pre
    (P' := ptsToUninit sretPtr 1600 ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsToUninit spF 0x08 ∗ ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
        ptsToUninit (spF + 0x10#64) 0x9e0 ∗ ptsTo (spF + 0x9f0#64) .full kBar ∗
        ptsToUninit (spF + 0xa10#64) 0x5060 ∗ ptsTo (spF + 0x5a70#64) .full ct ∗
        ptsToUninit (spF + 0x6090#64) 0x2050 ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))
    (by sep_frame) ?_
  refine AtomSep.Reaches_ptsToUninit_va_bound (by decide) fun hsret_va => ?_
  have hsret_va64 : sretPtr.toNat + 1600 ≤ 2 ^ 64 :=
    Nat.le_trans (m := Arm64.USER_VA_LIMIT) hsret_va (by decide)
  have hsret_part :
      ptsToUninit sretPtr 1600 =
        (ptsToUninit sretPtr 1568 ∗ ptsToUninit (sretPtr + 0x620#64) 32) := by
    conv_lhs =>
      rw [← BitVec.add_zero sretPtr, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          uninit_split_at sretPtr 0 1568 32]
    simp only [Nat.reduceAdd, BitVec.add_zero]
  have ha10_part :
      ptsToUninit (spF + 0xa10#64) 0x5060 =
        (ptsToUninit (spF + 0xa10#64) 0x20 ∗ ptsToUninit (spF + 0xa30#64) 32 ∗
         ptsToUninit (spF + 0xa50#64) 0x2800 ∗ ptsToUninit (spF + 0x3250#64) 32 ∗
         ptsToUninit (spF + 0x3270#64) 32 ∗ ptsToUninit (spF + 0x3290#64) 0x27e0) := by
    rw [uninit_split_at spF 0xa10 0x20 0x5040, uninit_split_at spF 0xa30 32 0x5020,
        uninit_split_at spF 0xa50 0x2800 0x2820, uninit_split_at spF 0x3250 32 0x2800,
        uninit_split_at spF 0x3270 32 0x27e0]
  have h6090_part :
      ptsToUninit (spF + 0x6090#64) 0x2050 =
        (ptsToUninit (spF + 0x6090#64) 0x830 ∗ ptsToUninit (spF + 0x68c0#64) 32 ∗
         ptsToUninit (spF + 0x68e0#64) 0x800 ∗ ptsToUninit (spF + 0x70e0#64) 1568 ∗
         ptsToUninit (spF + 0x7700#64) 0x8f0 ∗ ptsToUninit (spF + 0x7ff0#64) 32 ∗
         ptsToUninit (spF + 0x8010#64) 0x80 ∗ ptsToUninit (spF + 0x8090#64) 32 ∗
         ptsToUninit (spF + 0x80b0#64) 0x30) := by
    rw [uninit_split_at spF 0x6090 0x830 0x1820, uninit_split_at spF 0x68c0 32 0x1800,
        uninit_split_at spF 0x68e0 0x800 0x1000, uninit_split_at spF 0x70e0 1568 0x9e0,
        uninit_split_at spF 0x7700 0x8f0 0xf0, uninit_split_at spF 0x7ff0 32 0xd0,
        uninit_split_at spF 0x8010 0x80 0x50, uninit_split_at spF 0x8090 32 0x30]
  let bgIdle : SepProp :=
    ptsToUninit spF 0x08 ∗ ptsToUninit (spF + 0x10#64) 0x9e0 ∗
    ptsToUninit (spF + 0xa10#64) 0x20 ∗ ptsToUninit (spF + 0xa50#64) 0x2800 ∗
    ptsToUninit (spF + 0x3290#64) 0x27e0 ∗ ptsToUninit (spF + 0x6090#64) 0x830 ∗
    ptsToUninit (spF + 0x68e0#64) 0x800 ∗ ptsToUninit (spF + 0x7700#64) 0x8f0 ∗
    ptsToUninit (spF + 0x8010#64) 0x80 ∗ ptsToUninit (spF + 0x80b0#64) 0x30
  -- 1. FinA + memcpy(spF + 0x70e0, spF + 0x5a70, 1568)
  change Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 0xabe8) _ _
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsToUninit sretPtr 1568 ∗ ptsToUninit (sretPtr + 0x620#64) 32 ∗
        ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
        ptsTo (spF + 0x9f0#64) .full kBar ∗
        ptsToUninit (spF + 0xa30#64) 32 ∗ ptsToUninit (spF + 0x3250#64) 32 ∗
        ptsToUninit (spF + 0x3270#64) 32 ∗ ptsTo (spF + 0x5a70#64) .full ct ∗
        ptsToUninit (spF + 0x68c0#64) 32 ∗ ptsToUninit (spF + 0x70e0#64) 1568 ∗
        ptsToUninit (spF + 0x7ff0#64) 32 ∗ ptsToUninit (spF + 0x8090#64) 32 ∗
        bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))
    (by dsimp only [bgIdle]; sep_rw [hsret_part]; sep_rw [ha10_part]; sep_rw [h6090_part]; sep_frame) ?_
  refine with_subAtom hcode (subslice_finA pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEncFinA (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xabe8#64)) ∗
      regsOwn rb ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗
        ptsToUninit sretPtr 1568 ∗ ptsToUninit (sretPtr + 0x620#64) 32 ∗
        ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
        ptsTo (spF + 0x9f0#64) .full kBar ∗
        ptsToUninit (spF + 0xa30#64) 32 ∗ ptsToUninit (spF + 0x3250#64) 32 ∗
        ptsToUninit (spF + 0x3270#64) 32 ∗ ptsTo (spF + 0x5a70#64) .full ct ∗
        ptsToUninit (spF + 0x68c0#64) 32 ∗ ptsToUninit (spF + 0x70e0#64) 1568 ∗
        ptsToUninit (spF + 0x7ff0#64) 32 ∗ ptsToUninit (spF + 0x8090#64) 32 ∗
        bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))
    (by sep_frame) ?_
  refine step_finA hsp fun rb1 hsp1 hx29_1 hx0_1 hx1_1 hx2_1 hx19_1 hx20_1 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xabe8#64)).atomAddr
      segEncFinA.id + 0x0020#64 = pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 0xac08 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have h70e0_va : (spF + 0x70e0#64).toNat + 1568 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt]
    · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  have h5a70_va : (spF + 0x5a70#64).toNat + 1568 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt]
    · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
      (StackBelow spF 1136 ∗
        ptsToUninit (spF + 0x70e0#64) 1568 ∗ ptsTo (spF + 0x5a70#64) .full ct ∗
        (ptsToUninit sretPtr 1568 ∗ ptsToUninit (sretPtr + 0x620#64) 32 ∗
          ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0x9f0#64) .full kBar ∗
          ptsToUninit (spF + 0xa30#64) 32 ∗ ptsToUninit (spF + 0x3250#64) 32 ∗
          ptsToUninit (spF + 0x3270#64) 32 ∗ ptsToUninit (spF + 0x68c0#64) 32 ∗
          ptsToUninit (spF + 0x7ff0#64) 32 ∗ ptsToUninit (spF + 0x8090#64) 32 ∗
          bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)))
    (by sep_cancel) ?_
  refine step_call26_kyber (off := 0xac08) (cap := 1136)
    (r := { offset := 0xac08, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (memcpyUninitSpec_frameX30 .full ct)
    hcode enc_rel_ac08 (hpl.veneer_encaps 0xac08 enc_mem_ac08) rfl
    (kyberCtx_memcpy_uninit_ok hpl .full ct)
    (hndef := rfl) (hw0 := enc_w0_ac08) (halign_atom := rfl) (hsp := by rw [hsp1]; exact hspF_al)
    (hcap := by dsimp [memcpyUninitSpec]; decide)
    (hpre := by
      dsimp only [memcpyUninitSpec]
      have hφ : 1568 = 1568 ∧ (spF + 0x70e0#64).toNat + 1568 ≤ 2 ^ 64 ∧ (spF + 0x5a70#64).toNat + 1568 ≤ 2 ^ 64 :=
        ⟨rfl, h70e0_va, h5a70_va⟩
      rw [hsp1, hx0_1, hx1_1, show rb1.x2.toNat = 1568 by rw [hx2_1]; rfl, hct,
          eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb2 hcs2 => ?_)
  dsimp only [memcpyUninitSpec]
  rw [hsp1, hx0_1, hx1_1]
  refine Reaches.mono_pre
    (P' := ⌜rb2.x0 = spF + 0x70e0#64⌝ ∗
      (Kyber1024LoadedCtx pl ∗
        (regsOwn rb2 ∗ ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
          (StackBelow spF 1136 ∗ ptsTo (spF + 0x70e0#64) .full ct ∗
            ptsTo (spF + 0x5a70#64) .full ct ∗
            ptsToUninit sretPtr 1568 ∗ ptsToUninit (sretPtr + 0x620#64) 32 ∗
            ptsTo (spF + 0x9f0#64) .full kBar ∗
            ptsToUninit (spF + 0xa30#64) 32 ∗ ptsToUninit (spF + 0x3250#64) 32 ∗
            ptsToUninit (spF + 0x3270#64) 32 ∗ ptsToUninit (spF + 0x68c0#64) 32 ∗
            ptsToUninit (spF + 0x7ff0#64) 32 ∗ ptsToUninit (spF + 0x8090#64) 32 ∗
            bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))))
    (by sep_frame) ?_
  refine Reaches.pure_left fun _ => ?_
  have hsp2 : rb2.sp = spF := hcs2.sp_eq.trans hsp1
  have hx29_2 : rb2.x29 = spF + 0x8120#64 := hcs2.x29_eq.trans (hx29_1.trans hx29)
  have hx19_2 : rb2.x19 = 0x620#64 := hcs2.x19_eq.trans hx19_1
  have hx20_2 : rb2.x20 = spF + 0x70e0#64 := hcs2.x20_eq.trans hx20_1
  -- 2. FinB + memcpy(sretPtr, spF + 0x70e0, 1568)
  refine with_subAtom hcode (subslice_finB pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEncFinB (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xac0c#64)) ∗
      regsOwn rb2 ∗ ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0x70e0#64) .full ct ∗ ptsTo (spF + 0x5a70#64) .full ct ∗
        ptsToUninit sretPtr 1568 ∗ ptsToUninit (sretPtr + 0x620#64) 32 ∗
        ptsTo (spF + 0x9f0#64) .full kBar ∗
        ptsToUninit (spF + 0xa30#64) 32 ∗ ptsToUninit (spF + 0x3250#64) 32 ∗
        ptsToUninit (spF + 0x3270#64) 32 ∗ ptsToUninit (spF + 0x68c0#64) 32 ∗
        ptsToUninit (spF + 0x7ff0#64) 32 ∗ ptsToUninit (spF + 0x8090#64) 32 ∗
        bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))
    (by sep_frame) ?_
  refine step_finB hsp2 hspF_al fun rb3 hsp3 hx29_3 hx0_3 hx1_3 hx2_3 hx19_3 hx20_3 hx21_3 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xac0c#64)).atomAddr
      segEncFinB.id + 0x0014#64 = pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 0xac20 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb3 ∗
      (StackBelow spF 1136 ∗
        ptsToUninit sretPtr 1568 ∗ ptsTo (spF + 0x70e0#64) .full ct ∗
        (ptsToUninit (sretPtr + 0x620#64) 32 ∗
          ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0x5a70#64) .full ct ∗
          ptsTo (spF + 0x9f0#64) .full kBar ∗
          ptsToUninit (spF + 0xa30#64) 32 ∗ ptsToUninit (spF + 0x3250#64) 32 ∗
          ptsToUninit (spF + 0x3270#64) 32 ∗ ptsToUninit (spF + 0x68c0#64) 32 ∗
          ptsToUninit (spF + 0x7ff0#64) 32 ∗ ptsToUninit (spF + 0x8090#64) 32 ∗
          bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)))
    (by sep_cancel) ?_
  refine step_call26_kyber (off := 0xac20) (cap := 1136)
    (r := { offset := 0xac20, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (memcpyUninitSpec_frameX30 .full ct)
    hcode enc_rel_ac20 (hpl.veneer_encaps 0xac20 enc_mem_ac20) rfl
    (kyberCtx_memcpy_uninit_ok hpl .full ct)
    (hndef := rfl) (hw0 := enc_w0_ac20) (halign_atom := rfl) (hsp := by rw [hsp3]; exact hspF_al)
    (hcap := by dsimp [memcpyUninitSpec]; decide)
    (hpre := by
      dsimp -zeta only [memcpyUninitSpec]
      have hφ : 1568 = 1568 ∧ sretPtr.toNat + 1568 ≤ 2 ^ 64 ∧ (spF + 0x70e0#64).toNat + 1568 ≤ 2 ^ 64 :=
        ⟨rfl, by omega, h70e0_va⟩
      rw [hsp3, hx0_3, hx1_3, show rb3.x2.toNat = 1568 by rw [hx2_3]; rfl, hct,
          eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb4 hcs4 => ?_)
  dsimp only [memcpyUninitSpec]
  rw [hsp3, hx0_3, hx1_3]
  refine Reaches.mono_pre
    (P' := ⌜rb4.x0 = sretPtr⌝ ∗
      (Kyber1024LoadedCtx pl ∗
        (regsOwn rb4 ∗ ptsTo (spF + 0x9f0#64) .full kBar ∗
          ptsToUninit (spF + 0xa30#64) 32 ∗ ptsToUninit (spF + 0x3250#64) 32 ∗
          ptsToUninit (spF + 0x8090#64) 32 ∗
          (StackBelow spF 1136 ∗ ptsTo sretPtr .full ct ∗
            ptsToUninit (sretPtr + 0x620#64) 32 ∗
            ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
            ptsTo (spF + 0x5a70#64) .full ct ∗ ptsTo (spF + 0x70e0#64) .full ct ∗
            ptsToUninit (spF + 0x3270#64) 32 ∗ ptsToUninit (spF + 0x68c0#64) 32 ∗
            ptsToUninit (spF + 0x7ff0#64) 32 ∗
            bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))))
    (by sep_frame) ?_
  refine Reaches.pure_left fun _ => ?_
  have hsp4 : rb4.sp = spF := hcs4.sp_eq.trans hsp3
  have hx29_4 : rb4.x29 = spF + 0x8120#64 := hcs4.x29_eq.trans (hx29_3.trans hx29_2)
  have hx19_4 : rb4.x19 = 0x620#64 := hcs4.x19_eq.trans (hx19_3.trans hx19_2)
  have hx20_4 : rb4.x20 = spF + 0x70e0#64 := hcs4.x20_eq.trans (hx20_3.trans hx20_2)
  have hx21_4 : rb4.x21 = sretPtr := hcs4.x21_eq.trans hx21_3
  -- 3. FinC + SHA3-256(ct)
  refine with_subAtom hcode (subslice_finC pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEncFinC (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xac24#64)) ∗
      regsOwn rb4 ∗ ptsTo (spF + 0x9f0#64) .full kBar ∗
      ptsToUninit (spF + 0xa30#64) 32 ∗ ptsToUninit (spF + 0x3250#64) 32 ∗
      ptsToUninit (spF + 0x8090#64) 32 ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗
        ptsTo sretPtr .full ct ∗ ptsToUninit (sretPtr + 0x620#64) 32 ∗
        ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
        ptsTo (spF + 0x5a70#64) .full ct ∗ ptsTo (spF + 0x70e0#64) .full ct ∗
        ptsToUninit (spF + 0x3270#64) 32 ∗ ptsToUninit (spF + 0x68c0#64) 32 ∗
        ptsToUninit (spF + 0x7ff0#64) 32 ∗
        bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))
    (by sep_frame) ?_
  refine step_finC hkBar hsp4 hspF_al hx19_4 hx20_4 hx29_4
    fun rb5 hsp5 hx29_5 hx0_5 hx1_5 hx2_5 hx21_5 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xac24#64)).atomAddr
      segEncFinC.id + 0x0038#64 = pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 0xac5c by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb5 ∗
      (StackBelow spF 1136 ∗
        ptsTo (spF + 0xa30#64) .full (keccakSlicePairBytes (spF + 0x70e0#64) 1568 (spF + 0x70e0#64) 1568) ∗
        ptsTo (spF + 0x70e0#64) .full ct ∗
        ptsToUninit (spF + 0x8090#64) 32 ∗ ptsToUninit (spF + 0x68c0#64) 32 ∗
        (ptsTo sretPtr .full ct ∗ ptsToUninit (sretPtr + 0x620#64) 32 ∗
          ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0x9f0#64) .full kBar ∗ ptsTo (spF + 0x3250#64) .full kBar ∗
          ptsToUninit (spF + 0x3270#64) 32 ∗ ptsTo (spF + 0x5a70#64) .full ct ∗
          ptsToUninit (spF + 0x7ff0#64) 32 ∗
          bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)))
    (by sep_cancel) ?_
  refine step_call26_kyber (off := 0xac5c) (cap := 1136)
    (r := { offset := 0xac5c, kind := .call26, target := .atom keccak2_136_06Atom.id 0, addend := 0 })
    (keccak2_136_06SingleSpec_frameX30 .full .full (spF + 0x70e0#64) ct)
    hcode enc_rel_ac5c (hpl.veneer_encaps 0xac5c enc_mem_ac5c) (BitVec.add_zero _)
    (kyberCtx_keccak2_136_06_single_ok hk .full .full (spF + 0x70e0#64) ct)
    (hndef := rfl) (hw0 := enc_w0_ac5c) (halign_atom := rfl) (hsp := by rw [hsp5]; exact hspF_al)
    (hcap := by dsimp [keccak2_136_06SingleSpec]; decide)
    (hpre := by
      dsimp only [keccak2_136_06SingleSpec]
      have hφ : 1568 < 2 ^ 32 ∧ (spF + 0x70e0#64).toNat + 1568 ≤ 2 ^ 64 := ⟨by decide, h70e0_va⟩
      rw [hsp5, hx0_5, hx1_5, hx2_5, hct, eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb6 hcs6 => ?_)
  dsimp only [keccak2_136_06SingleSpec]
  rw [hsp5, hx0_5, hx1_5, hx2_5]
  have hhCt_len : hCt.length = 32 := sha3_256List_length ct
  have hsp6 : rb6.sp = spF := hcs6.sp_eq.trans hsp5
  have hx29_6 : rb6.x29 = spF + 0x8120#64 := hcs6.x29_eq.trans hx29_5
  have hx21_6 : rb6.x21 = sretPtr := hcs6.x21_eq.trans (hx21_5.trans hx21_4)
  demote_ptsTo (spF + 0xa30#64) 32 (by simp)
  demote_ptsTo (spF + 0x68c0#64) 32 hhCt_len
  -- 4. FinD + SHAKE-256_32(kBar ++ hCt)
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb6 ∗ ptsToUninit (spF + 0xa30#64) 32 ∗
        ptsTo (spF + 0x3250#64) .full kBar ∗ ptsToUninit (spF + 0x3270#64) 32 ∗
        ptsToUninit (spF + 0x7ff0#64) 32 ∗ ptsTo (spF + 0x8090#64) .full hCt ∗
        (StackBelow spF 1136 ∗ ptsTo sretPtr .full ct ∗ ptsToUninit (sretPtr + 0x620#64) 32 ∗
          ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0x9f0#64) .full kBar ∗ ptsTo (spF + 0x5a70#64) .full ct ∗
          ptsToUninit (spF + 0x68c0#64) 32 ∗ ptsTo (spF + 0x70e0#64) .full ct ∗
          bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)))
    (by dsimp only [hCt]; sep_frame) ?_
  refine with_subAtom hcode (subslice_finD pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEncFinD (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xac60#64)) ∗
      regsOwn rb6 ∗ ptsToUninit (spF + 0xa30#64) 32 ∗
      ptsTo (spF + 0x3250#64) .full kBar ∗ ptsToUninit (spF + 0x3270#64) 32 ∗
      ptsToUninit (spF + 0x7ff0#64) 32 ∗ ptsTo (spF + 0x8090#64) .full hCt ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗
        ptsTo sretPtr .full ct ∗ ptsToUninit (sretPtr + 0x620#64) 32 ∗
        ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
        ptsTo (spF + 0x9f0#64) .full kBar ∗ ptsTo (spF + 0x5a70#64) .full ct ∗
        ptsToUninit (spF + 0x68c0#64) 32 ∗ ptsTo (spF + 0x70e0#64) .full ct ∗
        bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))
    (by sep_frame) ?_
  refine step_finD hkBar hhCt_len hsp6 hspF_al hx29_6
    fun rb7 hsp7 hx29_7 hx0_7 hx1_7 hx2_7 hx3_7 hx4_7 hx21_7 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xac60#64)).atomAddr
      segEncFinD.id + 0x0050#64 = pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 0xacb0 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have h3250_va : (spF + 0x3250#64).toNat + 64 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add_of_lt]
    · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
    · simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]; omega
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb7 ∗
      (StackBelow spF 1136 ∗
        ptsTo (spF + 0xa30#64) .full (keccakSlicePairBytes (spF + 0x3250#64) 64 (spF + 0x3250#64) 64) ∗
        ptsTo (spF + 0x3250#64) .full (kBar ++ hCt) ∗
        ptsToUninit (spF + 0x7ff0#64) 32 ∗ ptsToUninit (spF + 0x68c0#64) 32 ∗
        (ptsTo sretPtr .full ct ∗ ptsToUninit (sretPtr + 0x620#64) 32 ∗
          ptsTo (spF + 0x08#64) .full (leBytes64 sretPtr) ∗
          ptsTo (spF + 0x9f0#64) .full kBar ∗ ptsTo (spF + 0x5a70#64) .full ct ∗
          ptsTo (spF + 0x70e0#64) .full ct ∗ ptsToUninit (spF + 0x8090#64) 32 ∗
          bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)))
    (by sep_cancel) ?_
  refine step_call26_kyber (off := 0xacb0) (cap := 1136)
    (r := { offset := 0xacb0, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 })
    (keccak2_136_1fSingleSpec_frameX30 32 .full .full (spF + 0x3250#64) (kBar ++ hCt))
    hcode enc_rel_acb0 (hpl.veneer_encaps 0xacb0 enc_mem_acb0) (BitVec.add_zero _)
    (kyberCtx_keccak2_136_1f_single_ok hk 32 .full .full (spF + 0x3250#64) (kBar ++ hCt))
    (hndef := rfl) (hw0 := enc_w0_acb0) (halign_atom := rfl) (hsp := by rw [hsp7]; exact hspF_al)
    (hcap := by dsimp [keccak2_136_1fSingleSpec]; decide)
    (hpre := by
      dsimp -zeta only [keccak2_136_1fSingleSpec]
      have hφ : (32 = 32 ∨ 32 = 128) ∧ 32#64 = BitVec.ofNat 64 32 ∧ 32#64 = BitVec.ofNat 64 32 ∧
          64 < 2 ^ 32 ∧ (spF + 0x3250#64).toNat + 64 ≤ 2 ^ 64 :=
        ⟨Or.inl rfl, rfl, rfl, by decide, h3250_va⟩
      rw [hsp7, hx0_7, hx1_7, hx2_7, hx3_7, hx4_7,
          show (kBar ++ hCt).length = 64 by rw [List.length_append, hkBar, hhCt_len],
          eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_cancel; exact AtomSep.Entails.rfl)
    (hcont := fun rb8 hcs8 => ?_)
  dsimp -zeta only [keccak2_136_1fSingleSpec]
  rw [hsp7, hx0_7, hx1_7, hx3_7]
  have hss_len : ss.length = 32 := shake256List_length 32 (kBar ++ hCt)
  have hsp8 : rb8.sp = spF := hcs8.sp_eq.trans hsp7
  have hx21_8 : rb8.x21 = sretPtr := hcs8.x21_eq.trans (hx21_7.trans hx21_6)
  demote_ptsTo (spF + 0x08#64) 8 (by simp)
  demote_ptsTo (spF + 0x9f0#64) 32 hkBar
  demote_ptsTo (spF + 0xa30#64) 32 (by simp)
  demote_ptsTo (spF + 0x3250#64) 64 (by rw [List.length_append, hkBar, hhCt_len])
  demote_ptsTo (spF + 0x5a70#64) 1568 hct
  demote_ptsTo (spF + 0x68c0#64) 32 hss_len
  demote_ptsTo (spF + 0x70e0#64) 1568 hct
  -- 5. FinE + local frame reunion + step_encaps_epilogue_ret
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗
      (regsOwn rb8 ∗ ptsTo (spF + 0x7ff0#64) .full ss ∗ ptsToUninit (sretPtr + 0x620#64) 32 ∗
        (StackBelow spF 1136 ∗ ptsTo sretPtr .full ct ∗
          ptsToUninit (spF + 0x08#64) 8 ∗ ptsToUninit (spF + 0x9f0#64) 32 ∗
          ptsToUninit (spF + 0xa30#64) 32 ∗ ptsToUninit (spF + 0x3250#64) 64 ∗
          ptsToUninit (spF + 0x5a70#64) 1568 ∗ ptsToUninit (spF + 0x68c0#64) 32 ∗
          ptsToUninit (spF + 0x70e0#64) 1568 ∗ ptsToUninit (spF + 0x8090#64) 32 ∗
          bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q)))
    (by dsimp only [ss]; sep_frame) ?_
  refine with_subAtom hcode (subslice_finE pl) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded segEncFinE (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xacb4#64)) ∗
      regsOwn rb8 ∗ ptsTo (spF + 0x7ff0#64) .full ss ∗ ptsToUninit (sretPtr + 0x620#64) 32 ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow spF 1136 ∗ ptsTo sretPtr .full ct ∗
        ptsToUninit (spF + 0x08#64) 8 ∗ ptsToUninit (spF + 0x9f0#64) 32 ∗
        ptsToUninit (spF + 0xa30#64) 32 ∗ ptsToUninit (spF + 0x3250#64) 64 ∗
        ptsToUninit (spF + 0x5a70#64) 1568 ∗ ptsToUninit (spF + 0x68c0#64) 32 ∗
        ptsToUninit (spF + 0x70e0#64) 1568 ∗ ptsToUninit (spF + 0x8090#64) 32 ∗
        bgIdle ∗ calleeSaveSlot160 sp1 rb0 ∗ Q))
    (by sep_frame) ?_
  refine step_finE hss_len hsp8 hspF_al hx21_8 fun rb9 hsp9 => ?_
  rw [show (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0xacb4#64)).atomAddr
      segEncFinE.id + 0x0010#64 = pl.atomAddr kyberEncapsNeonAtom.id + 0xacc4#64 by
    dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  have hsret_merge :
      (ptsTo sretPtr .full ct ∗ ptsTo (sretPtr + 0x620#64) .full ss) =
      ptsTo sretPtr .full (ct ++ ss) := by
    have h := (AtomSep.ptsTo_append (addr := sretPtr) (dq := .full) (bs1 := ct) (bs2 := ss)
      (by omega)).symm
    rwa [hct] at h
  have hframe_reunite :
      ptsToUninit spF 0x80e0 =
        (ptsToUninit spF 0x08 ∗ ptsToUninit (spF + 0x08#64) 8 ∗
         ptsToUninit (spF + 0x10#64) 0x9e0 ∗ ptsToUninit (spF + 0x9f0#64) 32 ∗
         ptsToUninit (spF + 0xa10#64) 0x20 ∗ ptsToUninit (spF + 0xa30#64) 32 ∗
         ptsToUninit (spF + 0xa50#64) 0x2800 ∗ ptsToUninit (spF + 0x3250#64) 64 ∗
         ptsToUninit (spF + 0x3290#64) 0x27e0 ∗ ptsToUninit (spF + 0x5a70#64) 1568 ∗
         ptsToUninit (spF + 0x6090#64) 0x830 ∗ ptsToUninit (spF + 0x68c0#64) 32 ∗
         ptsToUninit (spF + 0x68e0#64) 0x800 ∗ ptsToUninit (spF + 0x70e0#64) 1568 ∗
         ptsToUninit (spF + 0x7700#64) 0x8f0 ∗ ptsToUninit (spF + 0x7ff0#64) 32 ∗
         ptsToUninit (spF + 0x8010#64) 0x80 ∗ ptsToUninit (spF + 0x8090#64) 32 ∗
         ptsToUninit (spF + 0x80b0#64) 0x30) := by
    conv_lhs =>
      rw [← BitVec.add_zero spF, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
          uninit_split_at spF 0 0x08 0x80d8, uninit_split_at spF 0x08 8 0x80d0,
          uninit_split_at spF 0x10 0x9e0 0x76f0, uninit_split_at spF 0x9f0 32 0x76d0,
          uninit_split_at spF 0xa10 0x20 0x76b0, uninit_split_at spF 0xa30 32 0x7690,
          uninit_split_at spF 0xa50 0x2800 0x4e90, uninit_split_at spF 0x3250 64 0x4e50,
          uninit_split_at spF 0x3290 0x27e0 0x2670, uninit_split_at spF 0x5a70 1568 0x2050,
          uninit_split_at spF 0x6090 0x830 0x1820, uninit_split_at spF 0x68c0 32 0x1800,
          uninit_split_at spF 0x68e0 0x800 0x1000, uninit_split_at spF 0x70e0 1568 0x9e0,
          uninit_split_at spF 0x7700 0x8f0 0xf0, uninit_split_at spF 0x7ff0 32 0xd0,
          uninit_split_at spF 0x8010 0x80 0x50, uninit_split_at spF 0x8090 32 0x30]
    simp only [Nat.reduceAdd, BitVec.add_zero]
  have hsp9_def : rb9.sp = ((rb0.sp - 160#64) - 32768#64) - 224#64 := by
    rw [hsp9, hspF_def, hsp1_def]
  refine Reaches.mono_pre ?_
    (step_encaps_epilogue_ret (Q := ptsTo sretPtr .full (ct ++ ss) ∗ Q)
      hcode hsp0_ge hsp0_al hsp9_def)
  dsimp only [bgIdle]
  sep_rw [hsret_merge]
  sep_rw [hframe_reunite.symm]
  rw [hspF_def, hsp1_def]
  sep_cancel

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueFin
