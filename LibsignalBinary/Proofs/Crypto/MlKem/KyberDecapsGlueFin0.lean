/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 -- proof-setup: allow-public-import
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
# Final KDFs, Constant-Time Select, & Epilogue (`+0xe544 .. +0xe6e4`) for `neon::kyber_decapsulate` (`KyberDecapsGlueFin0`)

Verifies the Round-3 CRYSTALS-Kyber-1024 decapsulation suffix (`+0xe544 .. +0xe6e4`):
1. `memcpy(spF + 0x7770, spF + 0x6100, 1568)` (`ctPrime` staged at `spF + 0x7770`)
2. `hCt <- SHA3-256(ct)` (`+0xe59c`) and `ssRej <- SHAKE-256_32(kRejPre || hCt)` (`+0xe5f4`)
3. `hCt <- SHA3-256(ct)` (`+0xe634`) and `ssGood <- SHAKE-256_32(kBar || hCt)` (`+0xe680`)
4. `compare_ciphertexts_select_shared_secret_in_constant_time(sretPtr, ctPtr, ctPrime, ssGood, ssRej)` (`+0xe6ac`)
5. Local `34,800`-byte frame demotion, `StackBelow rb0.sp 36096` reunion, and `ret` (`+0xe6b0 .. +0xe6e4`)
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsGlueFin0

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs Reaches SepProp ptsTo ptsToUninit regsOwn)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
  uninitSlots ptsToUninit_eq_uninitSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (
  bind_regs)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (
  bv64_add_sub uninit_split_at ptsTo_merge_at keccak_desc_merge
  leBytes128_pair_32 leBytes128_slice16_pair_32)

/-! ## 1. Sub-Atom Slices (`+0xe544 .. +0xe6ac`) -/

@[expose] def segDecFinA : CodeAtom := subAtom 5071 (kyber_slice_bytes% kyberDecapsNeonAtom 0xe544 0x0018)
@[expose] def segDecFinB : CodeAtom := subAtom 5072 (kyber_slice_bytes% kyberDecapsNeonAtom 0xe560 0x003c)
@[expose] def segDecFinC : CodeAtom := subAtom 5073 (kyber_slice_bytes% kyberDecapsNeonAtom 0xe5a0 0x0054)
@[expose] def segDecFinD : CodeAtom := subAtom 5074 (kyber_slice_bytes% kyberDecapsNeonAtom 0xe5f8 0x003c)
@[expose] def segDecFinE : CodeAtom := subAtom 5075 (kyber_slice_bytes% kyberDecapsNeonAtom 0xe638 0x0048)
@[expose] def segDecFinF : CodeAtom := subAtom 5076 (kyber_slice_bytes% kyberDecapsNeonAtom 0xe684 0x0028)

private theorem segDecFinA_len : segDecFinA.bytes.length = 0x0018 := rfl
private theorem segDecFinB_len : segDecFinB.bytes.length = 0x003c := rfl
private theorem segDecFinC_len : segDecFinC.bytes.length = 0x0054 := rfl
private theorem segDecFinD_len : segDecFinD.bytes.length = 0x003c := rfl
private theorem segDecFinE_len : segDecFinE.bytes.length = 0x0048 := rfl
private theorem segDecFinF_len : segDecFinF.bytes.length = 0x0028 := rfl

private theorem segDecFinA_norel : segDecFinA.relocs = [] := rfl
private theorem segDecFinB_norel : segDecFinB.relocs = [] := rfl
private theorem segDecFinC_norel : segDecFinC.relocs = [] := rfl
private theorem segDecFinD_norel : segDecFinD.relocs = [] := rfl
private theorem segDecFinE_norel : segDecFinE.relocs = [] := rfl
private theorem segDecFinF_norel : segDecFinF.relocs = [] := rfl

private theorem segDecFinA_al : Nat.max segDecFinA.align 4 % 4 = 0 := rfl
private theorem segDecFinB_al : Nat.max segDecFinB.align 4 % 4 = 0 := rfl
private theorem segDecFinC_al : Nat.max segDecFinC.align 4 % 4 = 0 := rfl
private theorem segDecFinD_al : Nat.max segDecFinD.align 4 % 4 = 0 := rfl
private theorem segDecFinE_al : Nat.max segDecFinE.align 4 % 4 = 0 := rfl
private theorem segDecFinF_al : Nat.max segDecFinF.align 4 % 4 = 0 := rfl

private theorem take_drop_of_window {α : Type} {xs win bs : List α} {base total k start len : Nat}
    (hwin : (xs.drop base).take total = win) (hk : base + k = start) (hbnd : k + len ≤ total)
    (hbs : bs = (win.drop k).take len) :
    bs = (xs.drop start).take len := by
  subst hk; rw [hbs, ← hwin, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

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

private def decFinWin : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0xe544 0x0168
private theorem decFinWin_eq :
    (kyberDecapsNeonAtom.bytes.drop 0xe544).take 0x0168 = decFinWin :=
  fast_slice_eq_symm rfl rfl

theorem subslice_dfinA (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecFinA (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe544#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0xe544) (len := 0x0018)
    kyberDecapsNeonAtom_bytes_len
    (take_drop_of_window (k := 0x000) decFinWin_eq rfl (by omega) (by decide +kernel))
    (hrel := by decide +kernel)
theorem subslice_dfinB (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecFinB (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe560#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0xe560) (len := 0x003c)
    kyberDecapsNeonAtom_bytes_len
    (take_drop_of_window (k := 0x01c) decFinWin_eq rfl (by omega) (by decide +kernel))
    (hrel := by decide +kernel)
theorem subslice_dfinC (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecFinC (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe5a0#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0xe5a0) (len := 0x0054)
    kyberDecapsNeonAtom_bytes_len
    (take_drop_of_window (k := 0x05c) decFinWin_eq rfl (by omega) (by decide +kernel))
    (hrel := by decide +kernel)
theorem subslice_dfinD (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecFinD (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe5f8#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0xe5f8) (len := 0x003c)
    kyberDecapsNeonAtom_bytes_len
    (take_drop_of_window (k := 0x0b4) decFinWin_eq rfl (by omega) (by decide +kernel))
    (hrel := by decide +kernel)
theorem subslice_dfinE (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecFinE (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe638#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0xe638) (len := 0x0048)
    kyberDecapsNeonAtom_bytes_len
    (take_drop_of_window (k := 0x0f4) decFinWin_eq rfl (by omega) (by decide +kernel))
    (hrel := by decide +kernel)
theorem subslice_dfinF (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded segDecFinF (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xe684#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0xe684) (len := 0x0028)
    kyberDecapsNeonAtom_bytes_len
    (take_drop_of_window (k := 0x140) decFinWin_eq rfl (by omega) (by decide +kernel))
    (hrel := by decide +kernel)

/-! ## 2. Straight-Line Segments `DecFinA .. DecFinF` (`+0xe544 .. +0xe6ac`) -/

theorem step_dfinA {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = rb.x29 → rb1.x22 = rb.x22 →
      rb1.x0 = spF + 0x7770#64 → rb1.x1 = spF + 0x6100#64 → rb1.x2 = 0x620#64 →
      rb1.x19 = 0x620#64 →
      Reaches onExit (pl.atomAddr segDecFinA.id + 0x0018#64)
        (CodeAtomLoaded segDecFinA pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr segDecFinA.id + 0#64)
      (CodeAtomLoaded segDecFinA pl ∗ regsOwn rb ∗ R) post := by
  subst hsp
  sym_kyber_seg segDecFinA segDecFinA_len segDecFinA_norel segDecFinA_al to 0x0018
  apply bind_regs; intro rb1 hrb1
  exact hcont rb1
    (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
    (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)

theorem step_dfinB {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {kRejPre : List (BitVec 8)}
    {rb : MachineRegs} {spF ctPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hkRej : kRejPre.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx19 : rb.x19 = 0x620#64) (hx22 : rb.x22 = ctPtr) (hx29 : rb.x29 = spF + 0x8830#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = spF + 0x8830#64 → rb1.x19 = 0x620#64 → rb1.x22 = ctPtr →
      rb1.x0 = spF + 0x10c0#64 → rb1.x1 = spF + 0x87a0#64 → rb1.x2 = spF + 0x6f50#64 →
      Reaches onExit (pl.atomAddr segDecFinB.id + 0x003c#64)
        (CodeAtomLoaded segDecFinB pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x8700#64) .full kRejPre ∗
          ptsTo (spF + 0x10c0#64) .full (keccakSlicePairBytes ctPtr 1568 ctPtr 1568) ∗
          ptsTo (spF + 0x38e0#64) .full kRejPre ∗
          ptsToUninit (spF + 0x87a0#64) 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr segDecFinB.id + 0#64)
      (CodeAtomLoaded segDecFinB pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x8700#64) .full kRejPre ∗
        ptsToUninit (spF + 0x10c0#64) 32 ∗
        ptsToUninit (spF + 0x38e0#64) 32 ∗
        ptsToUninit (spF + 0x87a0#64) 32 ∗ R) post := by
  subst hsp
  have h10c0_split : ptsToUninit (rb.sp + 0x10c0#64) 32 = uninitSlots rb.sp 0x10c0 8 4 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x10c0 8 4 (by decide)
  have h38e0_split : ptsToUninit (rb.sp + 0x38e0#64) 32 = uninitSlots rb.sp 0x38e0 16 2 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x38e0 16 2 (by decide)
  have h87a0_to_x29 : rb.sp + 0x87a0#64 = rb.x29 - 144#64 := by
    rw [hx29, bv64_add_sub]; rfl
  have h87a0_from_x29 : (rb.sp + 0x8830#64) - 144#64 = rb.sp + 0x87a0#64 := by
    rw [bv64_add_sub]; rfl
  have h87a0_pre : ptsToUninit (rb.sp + 0x87a0#64) 32 = ptsToUninit (rb.x29 - 144#64) 32 := by
    rw [h87a0_to_x29]
  sep_rw [h10c0_split]; sep_rw [h38e0_split]; sep_rw [h87a0_pre]
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segDecFinB segDecFinB_len segDecFinB_norel segDecFinB_al to 0x003c
  apply bind_regs; intro rb1 hrb1
  simp only [hx19, hx22, hx29, h87a0_from_x29] at hrb1 ⊢
  demote_ptsTo (rb.sp + 0x87a0#64) 32 (by simp)
  have hdesc := keccak_desc_merge rb.sp 0x10c0 ctPtr 1568 ctPtr 1568
  simp only [Nat.reduceAdd] at hdesc
  have hm38e0 :
      (ptsTo (rb.sp + 0x38e0#64) .full
         (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kRejPre 0 16) 0)) ∗
       ptsTo (rb.sp + 0x38f0#64) .full
         (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kRejPre 16 16) 0))) =
      ptsTo (rb.sp + 0x38e0#64) .full kRejPre := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0x38e0) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kRejPre 0 16) 0))
      (bs2 := leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kRejPre 16 16) 0)) (by simp)
    simp only [AtomSep.Pure.leBytes128_length, Nat.reduceAdd, leBytes128_slice16_pair_32 hkRej] at h
    exact h
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))
  sep_rw [hdesc]; sep_rw [hm38e0]; sep_frame

theorem step_dfinC {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {kRejPre hCt : List (BitVec 8)}
    {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hkRej : kRejPre.length = 32) (hhCt : hCt.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx29 : rb.x29 = spF + 0x8830#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = spF + 0x8830#64 →
      rb1.x19 = rb.x19 → rb1.x20 = spF + 0x38e0#64 → rb1.x21 = 64#64 → rb1.x22 = rb.x22 →
      rb1.x0 = spF + 0x10c0#64 → rb1.x1 = spF + 0x86c0#64 → rb1.x2 = 32#64 →
      rb1.x3 = spF + 0x6f50#64 → rb1.x4 = 32#64 →
      Reaches onExit (pl.atomAddr segDecFinC.id + 0x0054#64)
        (CodeAtomLoaded segDecFinC pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x10c0#64) .full (keccakSlicePairBytes (spF + 0x38e0#64) 64 (spF + 0x38e0#64) 64) ∗
          ptsTo (spF + 0x38e0#64) .full (kRejPre ++ hCt) ∗
          ptsToUninit (spF + 0x86c0#64) 32 ∗
          ptsToUninit (spF + 0x87a0#64) 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr segDecFinC.id + 0#64)
      (CodeAtomLoaded segDecFinC pl ∗ regsOwn rb ∗
        ptsToUninit (spF + 0x10c0#64) 32 ∗
        ptsTo (spF + 0x38e0#64) .full kRejPre ∗
        ptsToUninit (spF + 0x3900#64) 32 ∗
        ptsToUninit (spF + 0x86c0#64) 32 ∗
        ptsTo (spF + 0x87a0#64) .full hCt ∗ R) post := by
  subst hsp
  have h10c0_split : ptsToUninit (rb.sp + 0x10c0#64) 32 = uninitSlots rb.sp 0x10c0 8 4 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x10c0 8 4 (by decide)
  have h3900_split : ptsToUninit (rb.sp + 0x3900#64) 32 = uninitSlots rb.sp 0x3900 16 2 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x3900 16 2 (by decide)
  have h86c0_split : ptsToUninit (rb.sp + 0x86c0#64) 32 = uninitSlots rb.sp 0x86c0 16 2 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x86c0 16 2 (by decide)
  have h87a0_to_x29 : rb.sp + 0x87a0#64 = rb.x29 - 144#64 := by
    rw [hx29, bv64_add_sub]; rfl
  have h87a0_from_x29 : (rb.sp + 0x8830#64) - 144#64 = rb.sp + 0x87a0#64 := by
    rw [bv64_add_sub]; rfl
  have h87a0_pre : ptsTo (rb.sp + 0x87a0#64) .full hCt = ptsTo (rb.x29 - 144#64) .full hCt := by
    rw [h87a0_to_x29]
  sep_rw [h10c0_split]; sep_rw [h3900_split]; sep_rw [h86c0_split]; sep_rw [h87a0_pre]
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segDecFinC segDecFinC_len segDecFinC_norel segDecFinC_al to 0x0054
  apply bind_regs; intro rb1 hrb1
  simp only [hx29, h87a0_from_x29] at hrb1 ⊢
  demote_ptsTo (rb.sp + 0x87a0#64) 32 hhCt
  demote_ptsTo (rb.sp + 0x86c0#64) 16 (by simp)
  demote_ptsTo (rb.sp + 0x86d0#64) 16 (by simp)
  have hm86c0 : (ptsToUninit (rb.sp + 0x86c0#64) 16 ∗ ptsToUninit (rb.sp + 0x86d0#64) 16) =
      ptsToUninit (rb.sp + 0x86c0#64) 32 :=
    (uninit_split_at rb.sp 0x86c0 16 16).symm
  have hdesc := keccak_desc_merge rb.sp 0x10c0 (rb.sp + 0x38e0#64) 64 (rb.sp + 0x38e0#64) 64
  simp only [Nat.reduceAdd] at hdesc
  have hm3900 :
      (ptsTo (rb.sp + 0x3900#64) .full (leBytes128 (word128OfBytesLE hCt 0)) ∗
       ptsTo (rb.sp + 0x3910#64) .full (leBytes128 (word128OfBytesLE hCt 16))) =
      ptsTo (rb.sp + 0x3900#64) .full hCt := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0x3900) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE hCt 0))
      (bs2 := leBytes128 (word128OfBytesLE hCt 16)) (by simp)
    have hp := leBytes128_pair_32 hhCt
    rw [AtomSep.readSlice_zero_full hhCt] at hp
    simp only [AtomSep.Pure.leBytes128_length, Nat.reduceAdd, hp] at h
    exact h
  have hm38e0 :
      (ptsTo (rb.sp + 0x38e0#64) .full kRejPre ∗ ptsTo (rb.sp + 0x3900#64) .full hCt) =
      ptsTo (rb.sp + 0x38e0#64) .full (kRejPre ++ hCt) := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0x38e0) (dq := .full)
      (bs1 := kRejPre) (bs2 := hCt) (by omega)
    rwa [hkRej] at h
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl))
  sep_rw [hm86c0]; sep_rw [hdesc]; sep_rw [hm3900]; sep_rw [hm38e0]; sep_frame

theorem step_dfinD {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {kBar : List (BitVec 8)}
    {rb : MachineRegs} {spF ctPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hkBar : kBar.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx19 : rb.x19 = 0x620#64) (hx22 : rb.x22 = ctPtr) (hx29 : rb.x29 = spF + 0x8830#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = spF + 0x8830#64 →
      rb1.x19 = 0x620#64 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = ctPtr →
      rb1.x0 = spF + 0x10c0#64 → rb1.x1 = spF + 0x87c0#64 → rb1.x2 = spF + 0x6f50#64 →
      Reaches onExit (pl.atomAddr segDecFinD.id + 0x003c#64)
        (CodeAtomLoaded segDecFinD pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0xa40#64) .full kBar ∗
          ptsTo (spF + 0x10c0#64) .full (keccakSlicePairBytes ctPtr 1568 ctPtr 1568) ∗
          ptsTo (spF + 0x38e0#64) .full kBar ∗
          ptsToUninit (spF + 0x87c0#64) 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr segDecFinD.id + 0#64)
      (CodeAtomLoaded segDecFinD pl ∗ regsOwn rb ∗
        ptsTo (spF + 0xa40#64) .full kBar ∗
        ptsToUninit (spF + 0x10c0#64) 32 ∗
        ptsToUninit (spF + 0x38e0#64) 32 ∗
        ptsToUninit (spF + 0x87c0#64) 32 ∗ R) post := by
  subst hsp
  have h10c0_split : ptsToUninit (rb.sp + 0x10c0#64) 32 = uninitSlots rb.sp 0x10c0 8 4 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x10c0 8 4 (by decide)
  have h38e0_split : ptsToUninit (rb.sp + 0x38e0#64) 32 = uninitSlots rb.sp 0x38e0 16 2 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x38e0 16 2 (by decide)
  have h87c0_to_x29 : rb.sp + 0x87c0#64 = rb.x29 - 112#64 := by
    rw [hx29, bv64_add_sub]; rfl
  have h87c0_from_x29 : (rb.sp + 0x8830#64) - 112#64 = rb.sp + 0x87c0#64 := by
    rw [bv64_add_sub]; rfl
  have h87c0_pre : ptsToUninit (rb.sp + 0x87c0#64) 32 = ptsToUninit (rb.x29 - 112#64) 32 := by
    rw [h87c0_to_x29]
  sep_rw [h10c0_split]; sep_rw [h38e0_split]; sep_rw [h87c0_pre]
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segDecFinD segDecFinD_len segDecFinD_norel segDecFinD_al to 0x003c
  apply bind_regs; intro rb1 hrb1
  simp only [hx19, hx22, hx29, h87c0_from_x29] at hrb1 ⊢
  demote_ptsTo (rb.sp + 0x87c0#64) 32 (by simp)
  have hdesc := keccak_desc_merge rb.sp 0x10c0 ctPtr 1568 ctPtr 1568
  simp only [Nat.reduceAdd] at hdesc
  have hm38e0 :
      (ptsTo (rb.sp + 0x38e0#64) .full
         (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kBar 0 16) 0)) ∗
       ptsTo (rb.sp + 0x38f0#64) .full
         (leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kBar 16 16) 0))) =
      ptsTo (rb.sp + 0x38e0#64) .full kBar := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0x38e0) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kBar 0 16) 0))
      (bs2 := leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice kBar 16 16) 0)) (by simp)
    simp only [AtomSep.Pure.leBytes128_length, Nat.reduceAdd, leBytes128_slice16_pair_32 hkBar] at h
    exact h
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))
  sep_rw [hdesc]; sep_rw [hm38e0]; sep_frame

theorem step_dfinE {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {kBar hCt : List (BitVec 8)}
    {rb : MachineRegs} {spF : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hkBar : kBar.length = 32) (hhCt : hCt.length = 32)
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0)
    (hx20 : rb.x20 = spF + 0x38e0#64) (hx21 : rb.x21 = 64#64) (hx29 : rb.x29 = spF + 0x8830#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x29 = spF + 0x8830#64 → rb1.x22 = rb.x22 →
      rb1.x0 = spF + 0x10c0#64 → rb1.x1 = spF + 0x86e0#64 → rb1.x2 = 32#64 →
      rb1.x3 = spF + 0x6f50#64 → rb1.x4 = 32#64 →
      Reaches onExit (pl.atomAddr segDecFinE.id + 0x0048#64)
        (CodeAtomLoaded segDecFinE pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x10c0#64) .full (keccakSlicePairBytes (spF + 0x38e0#64) 64 (spF + 0x38e0#64) 64) ∗
          ptsTo (spF + 0x38e0#64) .full (kBar ++ hCt) ∗
          ptsToUninit (spF + 0x86e0#64) 32 ∗
          ptsToUninit (spF + 0x87c0#64) 32 ∗ R) post) :
    Reaches onExit (pl.atomAddr segDecFinE.id + 0#64)
      (CodeAtomLoaded segDecFinE pl ∗ regsOwn rb ∗
        ptsToUninit (spF + 0x10c0#64) 32 ∗
        ptsTo (spF + 0x38e0#64) .full kBar ∗
        ptsToUninit (spF + 0x3900#64) 32 ∗
        ptsToUninit (spF + 0x86e0#64) 32 ∗
        ptsTo (spF + 0x87c0#64) .full hCt ∗ R) post := by
  subst hsp
  have h10c0_split : ptsToUninit (rb.sp + 0x10c0#64) 32 = uninitSlots rb.sp 0x10c0 8 4 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x10c0 8 4 (by decide)
  have h3900_split : ptsToUninit (rb.sp + 0x3900#64) 32 = uninitSlots rb.sp 0x3900 16 2 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x3900 16 2 (by decide)
  have h86e0_split : ptsToUninit (rb.sp + 0x86e0#64) 32 = uninitSlots rb.sp 0x86e0 16 2 :=
    ptsToUninit_eq_uninitSlots rb.sp 0x86e0 16 2 (by decide)
  have h87c0_to_x29 : rb.sp + 0x87c0#64 = rb.x29 - 112#64 := by
    rw [hx29, bv64_add_sub]; rfl
  have h87c0_from_x29 : (rb.sp + 0x8830#64) - 112#64 = rb.sp + 0x87c0#64 := by
    rw [bv64_add_sub]; rfl
  have h87c0_pre : ptsTo (rb.sp + 0x87c0#64) .full hCt = ptsTo (rb.x29 - 112#64) .full hCt := by
    rw [h87c0_to_x29]
  sep_rw [h10c0_split]; sep_rw [h3900_split]; sep_rw [h86e0_split]; sep_rw [h87c0_pre]
  simp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  sym_kyber_seg segDecFinE segDecFinE_len segDecFinE_norel segDecFinE_al to 0x0048
  apply bind_regs; intro rb1 hrb1
  simp only [hx20, hx21, hx29, h87c0_from_x29] at hrb1 ⊢
  demote_ptsTo (rb.sp + 0x87c0#64) 32 hhCt
  demote_ptsTo (rb.sp + 0x86e0#64) 16 (by simp)
  demote_ptsTo (rb.sp + 0x86f0#64) 16 (by simp)
  have hm86e0 : (ptsToUninit (rb.sp + 0x86e0#64) 16 ∗ ptsToUninit (rb.sp + 0x86f0#64) 16) =
      ptsToUninit (rb.sp + 0x86e0#64) 32 :=
    (uninit_split_at rb.sp 0x86e0 16 16).symm
  have hdesc := keccak_desc_merge rb.sp 0x10c0 (rb.sp + 0x38e0#64) 64 (rb.sp + 0x38e0#64) 64
  simp only [Nat.reduceAdd] at hdesc
  have hm3900 :
      (ptsTo (rb.sp + 0x3900#64) .full (leBytes128 (word128OfBytesLE hCt 0)) ∗
       ptsTo (rb.sp + 0x3910#64) .full (leBytes128 (word128OfBytesLE hCt 16))) =
      ptsTo (rb.sp + 0x3900#64) .full hCt := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0x3900) (dq := .full)
      (bs1 := leBytes128 (word128OfBytesLE hCt 0))
      (bs2 := leBytes128 (word128OfBytesLE hCt 16)) (by simp)
    have hp := leBytes128_pair_32 hhCt
    rw [AtomSep.readSlice_zero_full hhCt] at hp
    simp only [AtomSep.Pure.leBytes128_length, Nat.reduceAdd, hp] at h
    exact h
  have hm38e0 :
      (ptsTo (rb.sp + 0x38e0#64) .full kBar ∗ ptsTo (rb.sp + 0x3900#64) .full hCt) =
      ptsTo (rb.sp + 0x38e0#64) .full (kBar ++ hCt) := by
    have h := ptsTo_merge_at (base := rb.sp) (off := 0x38e0) (dq := .full)
      (bs1 := kBar) (bs2 := hCt) (by omega)
    rwa [hkBar] at h
  refine Reaches.mono_pre ?_
    (hcont rb1
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl))
  sep_rw [hm86e0]; sep_rw [hdesc]; sep_rw [hm3900]; sep_rw [hm38e0]; sep_frame

theorem step_dfinF {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {rb : MachineRegs} {spF sretPtr ctPtr : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = spF) (hsp_al : spF.toNat % 16 = 0) (hx22 : rb.x22 = ctPtr)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = spF → rb1.x0 = sretPtr → rb1.x1 = ctPtr → rb1.x2 = 1568#64 →
      rb1.x3 = spF + 0x7770#64 → rb1.x4 = 1568#64 →
      rb1.x5 = spF + 0x86e0#64 → rb1.x6 = spF + 0x86c0#64 →
      Reaches onExit (pl.atomAddr segDecFinF.id + 0x0028#64)
        (CodeAtomLoaded segDecFinF pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗ R) post) :
    Reaches onExit (pl.atomAddr segDecFinF.id + 0#64)
      (CodeAtomLoaded segDecFinF pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x80#64) .full (leBytes64 sretPtr) ∗ R) post := by
  subst hsp
  sym_kyber_seg segDecFinF segDecFinF_len segDecFinF_norel segDecFinF_al to 0x0028
  apply bind_regs; intro rb1 hrb1
  exact hcont rb1
    (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; exact hx22) (by subst hrb1; rfl)
    (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)


end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsGlueFin0
