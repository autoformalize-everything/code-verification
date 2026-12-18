/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase -- proof-setup: allow-public-import
import ProofLib
import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Post-Refill Slot Shift & `12 × memcpy` Column Write-Back (`KyberKeyGenSampleRow`)

Proves `kg_sample_row_ok : KgSampleRowSpec` (`+0x31d0 → +0x023c` of `kyberKeyGenNeonAtom`),
shifting the four `512`-byte sampled polynomials in `[sp + 0x0950 .. sp + 0x11d0)`, executing
the four `3 × memcpy` bounce triples into strided column `aColSep sp c`, restoring scratch
buffers to `ptsToUninit`, and proving `Col4Represents col16 (sampleMatrixWith sampleNtt 4 rho true) c`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRow

open Arm64 (word32OfBytesLE leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs CalleeSavedPreserved Reaches
  regsOwn ptsTo ptsToUninit
)
open AtomSep.ObjLink (CodeAtom LinkPlacement relocSiteAt CodeAtomLoaded word32OfBytesLE_drop_take)
open CryptoGames.MLKEM (Poly Poly16 bytesToPoly16 sampleNtt sampleMatrixWith zeroPoly)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE packHalfwordsLE_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  poly32Bytes poly32Bytes_polyVec128_bytesToPoly16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (sampleMatrixPoly_of_clamped256)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (slots4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  sp_off_no_wrap slotWordsFrom slot34WordsAt poly32WordsAt
  unfold_slot544_to_words34 fold_words32_to_take512
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  bupd_uninit_at_tail step_sample_memcpy_uninit
  RowClampedInv enter_seg_block exit_seg_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  ctx_kyberKeyGenNeon ctx_memcpy
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase (
  Col4Represents aColSep aColUninit
  kgColHdrOff kgPostRefillOff
  KgPostSqzRegs KgColEndRegs kgRowConsts KgSampleRowSpec
)

/-! ## 1. Tight Region Slice (`+0x31d0 .. +0x376c`, `1,436` B) & Sub-Atoms -/

private theorem kgNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 0x72d4 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
private theorem kgNeonAtom_align : Nat.max kyberKeyGenNeonAtom.align 4 % 4 = 0 := rfl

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

private def kgTailBytes : List (BitVec 8) :=
  kyber_slice_bytes% kyberKeyGenNeonAtom 0x31d0 0x59c

set_option maxRecDepth 4000 in
private theorem kgTailBytes_eq :
    kgTailBytes = (kyberKeyGenNeonAtom.bytes.drop 0x31d0).take 0x59c :=
  fast_slice_eq rfl rfl

set_option maxRecDepth 4000 in
private theorem kgTailBytes_len : kgTailBytes.length = 0x59c := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem kgSub_bytes_eq {off len : Nat} {bs : List (BitVec 8)}
    (hle : off + len ≤ 0x59c := by decide)
    (hlen : AtomSep.Process.fastLenBytes bs = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes bs (AtomSep.Process.fastDropBytes off kgTailBytes)).isSome = true := by rfl) :
    bs = (kyberKeyGenNeonAtom.bytes.drop (0x31d0 + off)).take len := by
  have hslice := fast_slice_eq (xs := kgTailBytes) (start := off) (len := len) hlen hm
  rw [hslice, kgTailBytes_eq, List.drop_take, List.take_take, List.drop_drop,
      Nat.min_eq_left (by omega)]

private theorem kgBlWord_of_off {off : Nat} (hge : 0x31d0 ≤ off := by decide)
    (hle : off - 0x31d0 + 4 ≤ 0x59c := by decide)
    (hw : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off - 0x31d0) kgTailBytes) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    (word32OfBytesLE kyberKeyGenNeonAtom.bytes off) &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [show off = 0x31d0 + (off - 0x31d0) by omega,
      ← word32OfBytesLE_drop_take kyberKeyGenNeonAtom.bytes hle, ← kgTailBytes_eq,
      ← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact hw

local macro "def_kg_row_sub" nm:ident lenNm:ident nrNm:ident alNm:ident subNm:ident
    idx:num start:num len:num rel:num : command => `(
  private def $nm : CodeAtom := subAtom $idx (kyber_slice_bytes% kyberKeyGenNeonAtom $start $len)
  set_option maxRecDepth 4000 in
  private theorem $lenNm : ($nm).bytes.length = $len := by
    rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
  private theorem $nrNm : ($nm).relocs = [] := rfl
  private theorem $alNm : Nat.max ($nm).align 4 % 4 = 0 := rfl
  set_option maxRecDepth 4000 in
  private theorem $subNm (pl : LinkPlacement) :
      CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
        CodeAtomLoaded $nm (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 $start)) := by
    rw [show $nm = subAtom $idx ($nm).bytes from rfl]
    exact codeAtomLoaded_subslice_noRelocs (start := $start) (len := $len) kgNeonAtom_len
      (kgSub_bytes_eq (off := $rel)) (by decide) (by decide) rfl (by decide) (by decide)
)

def_kg_row_sub kgShift1Atom kgShift1Atom_len kgShift1Atom_norel kgShift1Atom_align kgShift1Atom_sub 1450 0x31d0 0x1ec 0x000
def_kg_row_sub kgShift2Atom kgShift2Atom_len kgShift2Atom_norel kgShift2Atom_align kgShift2Atom_sub 1451 0x33bc 0x228 0x1ec
def_kg_row_sub kgShift3Atom kgShift3Atom_len kgShift3Atom_norel kgShift3Atom_align kgShift3Atom_sub 1452 0x35e4 0x08 0x414
def_kg_row_sub kgRow0PreAtom kgRow0PreAtom_len kgRow0PreAtom_norel kgRow0PreAtom_align kgRow0PreAtom_sub 1453 0x35ec 0x2c 0x41c
def_kg_row_sub kgMidAtom kgMidAtom_len kgMidAtom_norel kgMidAtom_align kgRow0MidAtom_sub 1454 0x361c 0x14 0x44c
def_kg_row_sub kgRow0FinAtom kgRow0FinAtom_len kgRow0FinAtom_norel kgRow0FinAtom_align kgRow0FinAtom_sub 1455 0x3634 0x14 0x464
def_kg_row_sub kgRow1BrAtom kgRow1BrAtom_len kgRow1BrAtom_norel kgRow1BrAtom_align kgRow1BrAtom_sub 1456 0x364c 0x28 0x47c
def_kg_row_sub kgRow1FinAtom kgRow1FinAtom_len kgRow1FinAtom_norel kgRow1FinAtom_align kgRow1FinAtom_sub 1457 0x3690 0x14 0x4c0
def_kg_row_sub kgRow2BrAtom kgRow2BrAtom_len kgRow2BrAtom_norel kgRow2BrAtom_align kgRow2BrAtom_sub 1458 0x36a8 0x30 0x4d8
def_kg_row_sub kgRow2FinAtom kgRow2FinAtom_len kgRow2FinAtom_norel kgRow2FinAtom_align kgRow2FinAtom_sub 1459 0x36f4 0x14 0x524
def_kg_row_sub kgRow3BrAtom kgRow3BrAtom_len kgRow3BrAtom_norel kgRow3BrAtom_align kgRow3BrAtom_sub 1460 0x370c 0x20 0x53c
def_kg_row_sub kgRow3FinAtom kgRow3FinAtom_len kgRow3FinAtom_norel kgRow3FinAtom_align kgRow3FinAtom_sub 1461 0x3748 0x18 0x578
def_kg_row_sub kgRow3JmpAtom kgRow3JmpAtom_len kgRow3JmpAtom_norel kgRow3JmpAtom_align kgRow3JmpAtom_sub 1462 0x3764 0x08 0x594

set_option maxRecDepth 4000 in
private theorem kgMid_sub (pl : LinkPlacement) (start rel : Nat)
    (hs : start = 0x31d0 + rel := by decide) (hle : rel + 0x14 ≤ 0x59c := by decide)
    (hstart4 : start % 4 = 0 := by decide)
    (hm : (AtomSep.Process.fastMatchBytes kgMidAtom.bytes (AtomSep.Process.fastDropBytes rel kgTailBytes)).isSome = true := by rfl)
    (hrel : kyberKeyGenNeonAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + 0x14 ≤ r.offset)) = true := by decide) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgMidAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 start)) := by
  rw [show kgMidAtom = subAtom 1454 kgMidAtom.bytes from rfl]
  exact codeAtomLoaded_subslice_noRelocs (start := start) (len := 0x14) kgNeonAtom_len
    (by subst hs; exact kgSub_bytes_eq hle rfl hm) (by decide) hstart4 rfl (by omega) hrel

/-! ## 2. NEON Slot-Shift Phase (`+0x31d0 → +0x35ec`) -/

private theorem slots4_0950_eq (sp : BitVec 64) (h0 h1 h2 h3 : List (BitVec 16)) :
    slots4 (sp + 0x0950#64) h0 h1 h2 h3 =
      (ptsTo (sp + 0x0950#64) .full (packHalfwordsLE h0) ∗
       ptsTo (sp + 0x0b70#64) .full (packHalfwordsLE h1) ∗
       ptsTo (sp + 0x0d90#64) .full (packHalfwordsLE h2) ∗
       ptsTo (sp + 0x0fb0#64) .full (packHalfwordsLE h3)) := by
  unfold slots4
  rw [show (sp + 0x0950#64) + 544#64 = sp + 0x0b70#64 by rw [BitVec.add_assoc]; rfl,
      show (sp + 0x0950#64) + 1088#64 = sp + 0x0d90#64 by rw [BitVec.add_assoc]; rfl,
      show (sp + 0x0950#64) + 1632#64 = sp + 0x0fb0#64 by rw [BitVec.add_assoc]; rfl]

private theorem split_hdr128_0_4 (sp : BitVec 64) :
    ptsTo (sp + 0x0950#64) .full (leBytes128 0x00000000000000040000000000000000#128) =
      (ptsTo (sp + 0x0950#64) .full (leBytes64 0#64) ∗
       ptsTo (sp + 0x0958#64) .full (leBytes64 4#64)) := by
  rw [show leBytes128 0x00000000000000040000000000000000#128 = leBytes64 0#64 ++ leBytes64 4#64 by decide,
      AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes64, AtomSep.length_leBytes64]; decide),
      AtomSep.length_leBytes64, AtomSep.atomAddr_add_off_add sp 0x0950 8]

private theorem uninit_split2 (sp : BitVec 64) (off a b : Nat) (h : a + b ≤ 2 ^ 64 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 off) (a + b) =
      (ptsToUninit (sp + BitVec.ofNat 64 off) a ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + a)) b) := by
  rw [AtomSep.ptsToUninit_add h, AtomSep.atomAddr_add_off_add sp off a]

private def kgRowConstsTail (sp : BitVec 64) (rho : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x0050#64) .full (leBytes128 0x000000000000000000000000001f0300#128) ∗
  ptsTo (sp + 0x0060#64) .full (leBytes128 0x000000000000000000000000001f0200#128) ∗
  ptsTo (sp + 0x0070#64) .full (leBytes128 0x000000000000000000000000001f0100#128) ∗
  ptsToUninit (sp + 0x0080#64) 8 ∗
  ptsTo (sp + 0x0088#64) .full (leBytes64 ((sp + 0x5bd0#64) + 11#64)) ∗
  ptsTo (sp + 0x0090#64) .full (leBytes64 ((sp + 0x5250#64) + 11#64)) ∗
  ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x5358#64)) ∗
  ptsToUninit (sp + 0x00a0#64) 32 ∗
  ptsTo (sp + 0x00c0#64) .full (leBytes128 0xffffffffffffffffffffffffff0000ff#128) ∗
  ptsTo (sp + 0x00d0#64) .full (leBytes128 (Ntt1024Base.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (Arm64.word128OfBytesLE rho 16) ⟨1, by decide⟩))) ∗
  ptsTo (sp + 0x00e0#64) .full (leBytes128 (Ntt1024Base.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (Arm64.word128OfBytesLE rho 16) ⟨0, by decide⟩))) ∗
  ptsTo (sp + 0x00f0#64) .full (leBytes128 (Ntt1024Base.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (Arm64.word128OfBytesLE rho 0) ⟨1, by decide⟩))) ∗
  ptsTo (sp + 0x0100#64) .full (leBytes128 (Ntt1024Base.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (Arm64.word128OfBytesLE rho 0) ⟨0, by decide⟩)))

private theorem kgRowConsts_eq_head_tail (sp : BitVec 64) (rho : List (BitVec 8)) :
    kgRowConsts sp rho =
      (ptsTo (sp + 0x0040#64) .full (leBytes128 0x00000000000000040000000000000000#128) ∗
       kgRowConstsTail sp rho) := rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private theorem kg_shift_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {R : SepProp} {sp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {rho : List (BitVec 8)} {c : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hh0 : h0.length = 272) (hh1 : h1.length = 272) (hh2 : h2.length = 272) (hh3 : h3.length = 272)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (hps : KgPostSqzRegs pl sp c rb)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (c + 1) → rb'.x19 = sp + 0x0950#64 →
      rb'.x20 = pl.atomAddr keccakRcAtom.id → rb'.x21 = BitVec.ofNat 64 c → rb'.x22 = 4#64 →
      rb'.x23 = 544#64 → rb'.x24 = sp + 0x61d0#64 → rb'.x27 = sp + 0x5cd8#64 →
      rb'.x28 = 0#64 → rb'.x29 = sp + 0x63a0#64 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x35ec#64)
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗
          (kgRowConsts sp rho ∗
           ptsTo (sp + 0x0960#64) .full ((packHalfwordsLE h0).take 512) ∗
           ptsTo (sp + 0x0b60#64) .full ((packHalfwordsLE h1).take 512) ∗
           ptsTo (sp + 0x0d60#64) .full ((packHalfwordsLE h2).take 512) ∗
           ptsTo (sp + 0x0f60#64) .full ((packHalfwordsLE h3).take 512) ∗
           ptsToUninit (sp + 0x0950#64) 16 ∗ ptsToUninit (sp + 0x1160#64) 8 ∗
           ptsToUninit (sp + 0x1168#64) 104 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgPostRefillOff)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗
        (kgRowConsts sp rho ∗ slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗ R))) post := by
  have hb0 : (packHalfwordsLE h0).length = 544 := by rw [packHalfwordsLE_length, hh0]
  have hb1 : (packHalfwordsLE h1).length = 544 := by rw [packHalfwordsLE_length, hh1]
  have hb2 : (packHalfwordsLE h2).length = 544 := by rw [packHalfwordsLE_length, hh2]
  have hb3 : (packHalfwordsLE h3).length = 544 := by rw [packHalfwordsLE_length, hh3]
  rcases hps with ⟨⟨hsp, hx29, hx19, hx20, hx21, _, hx23, hx24, _, _, hx27, _⟩, hx1⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv
  dsimp only at hsp hx1 hx19 hx20 hx21 hx23 hx24 hx27 hx29; cases hsp.symm
  dsimp only [kgPostRefillOff]
  rw [slots4_0950_eq sp h0 h1 h2 h3,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x0950) hb0,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x0b70) hb1,
      kgRowConsts_eq_head_tail]
  dsimp only [slot34WordsAt, slotWordsFrom, Nat.reduceAdd]
  flat_sp
  refine enter_seg_block 0x31d0 (ctx_kyberKeyGenNeon pl) (kgShift1Atom_sub pl) ?_
  ntt768_chunk_steps (latch := false) to 0x1ec
  refine bind_regs_code fun rbS1 hrbS1 => ?_
  exit_seg 0x31d0 0x1ec; flat_sp; pull_sp sp [0x0950]; rw [split_hdr128_0_4 sp]
  rw [unfold_slot544_to_words34 (sp := sp) (startOff := 0x0d90) hb2,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x0fb0) hb3]
  dsimp only [slot34WordsAt, slotWordsFrom, Nat.reduceAdd]
  flat_sp
  rw [hrbS1]
  refine enter_seg_block 0x33bc (ctx_kyberKeyGenNeon pl) (kgShift2Atom_sub pl) ?_
  ntt768_chunk_steps (latch := false) to 0x228
  refine bind_regs_code fun rbS2 hrbS2 => ?_
  exit_seg 0x33bc 0x228; flat_sp; prep_sp16 sp [] [0x1160]
  rw [uninit_split2 sp 0x1160 8 8, show BitVec.ofNat 64 (0x1160 + 8) = 0x1168#64 from rfl]
  flat_sp; rw [hrbS2]
  refine enter_seg_block 0x35e4 (ctx_kyberKeyGenNeon pl) (kgShift3Atom_sub pl) ?_
  sym_sample_seg kgShift3Atom kgShift3Atom_len kgShift3Atom_norel kgShift3Atom_align hsp16 to 0x04
  sym_branch hbr
  refine bind_regs_code fun rb' hrb' => ?_
  exit_seg 0x35e4 0x08; flat_sp
  pull_sp16_group sp 0x0960 32
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x0960 (packHalfwordsLE h0) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x0b60 32
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x0b60 (packHalfwordsLE h1) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x0d60 32
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x0d60 (packHalfwordsLE h2) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x0f60 32
  change Reaches onExit _ (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x0f60 (packHalfwordsLE h3) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  uninit_sp8 sp [0x0950, 0x0958, 0x1160]
  pull_sp_group sp [0x0950, 0x0958]
  rw [← uninit_split2 sp 0x0950 8 8]
  prep_sp16_flat sp [] [0x1170, 0x1180, 0x1190, 0x11a0, 0x11b0, 0x11c0]
  pull_sp_group sp [0x1168, 0x1170, 0x1180, 0x1190, 0x11a0, 0x11b0, 0x11c0]
  rw [show (ptsToUninit (sp + 0x1168#64) 8 ∗
      (ptsToUninit (sp + 0x1170#64) 16 ∗ (ptsToUninit (sp + 0x1180#64) 16 ∗
        (ptsToUninit (sp + 0x1190#64) 16 ∗ (ptsToUninit (sp + 0x11a0#64) 16 ∗
          (ptsToUninit (sp + 0x11b0#64) 16 ∗ ptsToUninit (sp + 0x11c0#64) 16)))))) =
      ptsToUninit (sp + 0x1168#64) 104 by
    symm
    rw [show (104 : Nat) = 8 + (16 + (16 + (16 + (16 + (16 + 16))))) from rfl]
    repeat rw [AtomSep.ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  have hCont' := hcont rb' (by rw [hrb']) (by rw [hrb']; exact hx1) (by rw [hrb']; exact hx19)
    (by rw [hrb']; exact hx20) (by rw [hrb']; exact hx21) (by rw [hrb'])
    (by rw [hrb']; exact hx23) (by rw [hrb']; exact hx24) (by rw [hrb']; exact hx27)
    (by rw [hrb']) (by rw [hrb']; exact hx29)
  rw [kgRowConsts_eq_head_tail] at hCont'
  refine AtomSep.Reaches.mono_pre (by sep_perm) hCont'

/-! ## 3. Shared `3 × memcpy` Row Bounce Combinator & 4-Row Column Dispatch (`+0x35ec → +0x023c`) -/

private theorem merge_8_512 {sp : BitVec 64} (off off8 : Nat) (hoff8 : off + 8 = off8)
    {hdr p : List (BitVec 8)} (hhdr : hdr.length = 8) (hp : p.length = 512) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full hdr ∗ ptsTo (sp + BitVec.ofNat 64 off8) .full p) =
      ptsTo (sp + BitVec.ofNat 64 off) .full (hdr ++ p) := by
  subst hoff8
  rw [AtomSep.ptsTo_append (by rw [hhdr, hp]; decide), hhdr, AtomSep.atomAddr_add_off_add sp off 8]

private def KgColKeepRegs (pl : LinkPlacement) (sp colPtr : BitVec 64) (c rNext : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x19 = sp + 0x0950#64 ∧ rb.x20 = pl.atomAddr keccakRcAtom.id ∧
  rb.x21 = colPtr ∧ rb.x22 = 4#64 ∧ rb.x23 = 544#64 ∧
  rb.x24 = sp + 0x61d0#64 ∧ rb.x25 = BitVec.ofNat 64 (c + 1) ∧
  rb.x26 = BitVec.ofNat 64 rNext ∧ rb.x27 = sp + 0x5cd8#64 ∧
  rb.x28 = 0#64 ∧ rb.x29 = sp + 0x63a0#64

private theorem colKeep_of_cs {pl : LinkPlacement} {sp colPtr : BitVec 64} {c rNext : Nat}
    {rb rb' : MachineRegs} (h : KgColKeepRegs pl sp colPtr c rNext rb)
    (hcs : CalleeSavedPreserved rb rb') : KgColKeepRegs pl sp colPtr c rNext rb' := by
  rcases h with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  exact ⟨hcs.sp_eq.trans hsp, hcs.x19_eq.trans h19, hcs.x20_eq.trans h20,
    hcs.x21_eq.trans h21, hcs.x22_eq.trans h22, hcs.x23_eq.trans h23,
    hcs.x24_eq.trans h24, hcs.x25_eq.trans h25, hcs.x26_eq.trans h26,
    hcs.x27_eq.trans h27, hcs.x28_eq.trans h28, hcs.x29_eq.trans h29⟩

private theorem colPtr_eq {sp : BitVec 64} {c : Nat} (hc : c < 4) :
    (sp + 0x29d0#64) + (BitVec.ofNat 64 c <<< 9) = sp + BitVec.ofNat 64 (0x29d0 + 0x0200 * c) := by
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;>
    (rw [BitVec.add_assoc]; rfl)

private theorem step_kg_row_bounce {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {R : SepProp} (hpl : KyberKeyGenPlacement pl)
    {sp colPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hcolBnd : colPtr.toNat + 0x1a00 ≤ 2 ^ 64)
    {c rNext : Nat} {hdr8 pBs : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp : pBs.length = 512)
    (off1 off2 off3 srcOff dstOff : Nat)
    (hmid_step : ∀ (rb1 : MachineRegs) (rT : SepProp) (pst : BitVec 64 → SepProp),
      KgColKeepRegs pl sp colPtr c rNext rb1 →
      (∀ rb2 : MachineRegs, KgColKeepRegs pl sp colPtr c rNext rb2 →
        rb2.x0 = sp + 0x5bd0#64 → rb2.x1 = sp + 0x5250#64 → rb2.x2.toNat = 520 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off2)
          (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb2 ∗ rT)) pst) →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off1 + 4))
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb1 ∗ rT)) pst)
    (hfin_step : ∀ (rb3 : MachineRegs) (rT : SepProp) (pst : BitVec 64 → SepProp),
      KgColKeepRegs pl sp colPtr c rNext rb3 →
      (∀ rb4 : MachineRegs, KgColKeepRegs pl sp colPtr c rNext rb4 →
        rb4.x0 = colPtr + BitVec.ofNat 64 dstOff → rb4.x1 = sp + 0x5bd8#64 → rb4.x2.toNat = 512 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off3)
          (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb4 ∗ rT)) pst) →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off2 + 4))
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb3 ∗ rT)) pst)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hkeep : KgColKeepRegs pl sp colPtr c rNext rb)
    (hx0 : rb.x0 = sp + 0x5258#64) (hx1 : rb.x1 = sp + BitVec.ofNat 64 srcOff) (hx2 : rb.x2.toNat = 512)
    (hcont : ∀ rb' : MachineRegs, KgColKeepRegs pl sp colPtr c rNext rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (off3 + 4))
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗
          (ptsTo (colPtr + BitVec.ofNat 64 dstOff) .full pBs ∗
           ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
           ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5258#64) 512 ∗
           ptsToUninit (sp + 0x5bd0#64) 520 ∗ R))) post)
    (hsrcOff : srcOff + 512 ≤ 0x6400 := by decide) (hdstOff : dstOff + 512 ≤ 0x1a00 := by decide)
    (hven1 : pl.veneerAt kyberKeyGenNeonAtom.id off1 = none := by exact KyberKeyGenPlacement.veneerAt_none ‹_›)
    (hrel1 : relocSiteAt kyberKeyGenNeonAtom.relocs off1 = some ⟨off1, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel)
    (hw1 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes off1) &&& 0xfc000000#32 = 0x94000000#32 := by exact kgBlWord_of_off)
    (hven2 : pl.veneerAt kyberKeyGenNeonAtom.id off2 = none := by exact KyberKeyGenPlacement.veneerAt_none ‹_›)
    (hrel2 : relocSiteAt kyberKeyGenNeonAtom.relocs off2 = some ⟨off2, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel)
    (hw2 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes off2) &&& 0xfc000000#32 = 0x94000000#32 := by exact kgBlWord_of_off)
    (hven3 : pl.veneerAt kyberKeyGenNeonAtom.id off3 = none := by exact KyberKeyGenPlacement.veneerAt_none ‹_›)
    (hrel3 : relocSiteAt kyberKeyGenNeonAtom.relocs off3 = some ⟨off3, .call26, .sym "memcpy" false, 0⟩ := by decide +kernel)
    (hw3 : (word32OfBytesLE kyberKeyGenNeonAtom.bytes off3) &&& 0xfc000000#32 = 0x94000000#32 := by exact kgBlWord_of_off) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 off1)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x5258#64) 512 ∗ ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
         ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5bd0#64) 520 ∗
         ptsToUninit (colPtr + BitVec.ofNat 64 dstOff) 512 ∗ R))) post := by
  have h520 : (hdr8 ++ pBs).length = 520 := by rw [List.length_append, hhdr, hp]
  have hd_bnd : (colPtr + BitVec.ofNat 64 dstOff).toNat + 512 ≤ 2 ^ 64 := by
    by_cases h0 : dstOff = 0
    · subst h0; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; omega
    · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine step_sample_memcpy_uninit (ctx_kyberKeyGenNeon pl) (ctx_memcpy pl) hpl.sym_memcpy hven1 hrel1 hw1
    kgNeonAtom_align (by rw [hkeep.1]; exact hsp16) hx0 hx1 hx2 hp
    (sp_off_no_wrap hspBnd (by decide)) (sp_off_no_wrap hspBnd hsrcOff) fun rb1 hcs1 _ => ?_
  refine hmid_step rb1 _ post (colKeep_of_cs hkeep hcs1) fun rb2 hk2 hx0_2 hx1_2 hx2_2 => ?_
  flat_sp; pull_sp_group sp [0x5250, 0x5258]; rw [merge_8_512 0x5250 0x5258 rfl hhdr hp]; pull_sp sp [0x5bd0, 0x5250]
  refine step_sample_memcpy_uninit (ctx_kyberKeyGenNeon pl) (ctx_memcpy pl) hpl.sym_memcpy hven2 hrel2 hw2
    kgNeonAtom_align (by rw [hk2.1]; exact hsp16) hx0_2 hx1_2 hx2_2 h520
    (sp_off_no_wrap hspBnd (by decide)) (sp_off_no_wrap hspBnd (by decide)) fun rb3 hcs3 _ => ?_
  refine hfin_step rb3 _ post (colKeep_of_cs hk2 hcs3) fun rb4 hk4 hx0_4 hx1_4 hx2_4 => ?_
  rw [← merge_8_512 0x5bd0 0x5bd8 rfl hhdr hp]; flat_sp
  pull_sp sp [0x5250]; rw [← merge_8_512 0x5250 0x5258 rfl hhdr hp]; flat_sp
  pull_sp sp [0x5258]; refine bupd_uninit_at_tail hp rfl ?_
  refine AtomSep.Reaches.mono_pre (P' := KyberKeyGenLoadedCtx pl ∗ (regsOwn rb4 ∗
      (ptsToUninit (colPtr + BitVec.ofNat 64 dstOff) 512 ∗
       (ptsTo (sp + 0x5bd8#64) .full pBs ∗
        (ptsTo (sp + 0x5bd0#64) .full hdr8 ∗ ptsTo (sp + BitVec.ofNat 64 srcOff) .full pBs ∗
         ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5258#64) 512 ∗ R))))) (by sep_perm) ?_
  refine step_sample_memcpy_uninit (ctx_kyberKeyGenNeon pl) (ctx_memcpy pl) hpl.sym_memcpy hven3 hrel3 hw3
    kgNeonAtom_align (by rw [hk4.1]; exact hsp16) hx0_4 hx1_4 hx2_4
    hp hd_bnd (sp_off_no_wrap hspBnd (by decide)) fun rb5 hcs5 _ => ?_
  have hk5 := colKeep_of_cs hk4 hcs5
  flat_sp; pull_sp_group sp [0x5bd0, 0x5bd8]; rw [merge_8_512 0x5bd0 0x5bd8 rfl hhdr hp]
  refine bupd_uninit_at_tail h520 rfl ?_
  exact AtomSep.Reaches.mono_pre (by sep_perm) (hcont rb5 hk5)

private theorem step_kg_mid5 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {sp colPtr : BitVec 64} {c rNext startOff : Nat}
    (_hsp16 : sp.toNat % 16 = 0)
    (hsub : CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded kgMidAtom (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 startOff)))
    (rb1 : MachineRegs) (rT : SepProp) (pst : BitVec 64 → SepProp)
    (hk1 : KgColKeepRegs pl sp colPtr c rNext rb1)
    (hc : ∀ rb2 : MachineRegs, KgColKeepRegs pl sp colPtr c rNext rb2 →
      rb2.x0 = sp + 0x5bd0#64 → rb2.x1 = sp + 0x5250#64 → rb2.x2.toNat = 520 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 (startOff + 0x14))
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb2 ∗ rT)) pst) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + BitVec.ofNat 64 startOff)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb1 ∗ rT)) pst := by
  rcases hk1 with ⟨hs1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv1⟩; cases sv1
  dsimp only at *; cases hs1.symm
  refine enter_seg_block startOff (ctx_kyberKeyGenNeon pl) hsub ?_
  sym_sample_seg kgMidAtom kgMidAtom_len kgMidAtom_norel kgMidAtom_align _hsp16 to 0x14
  refine bind_regs_code fun rb2 hrb2 => ?_
  refine exit_seg_block startOff 0x14 ?_
  exact hc rb2 (by rw [hrb2]; exact ⟨rfl, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩)
    (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]; rfl)

local macro "prove_kg_fin" startStx:num lenStx:num atomId:ident lenId:ident norelId:ident alId:ident
    subId:ident plId:ident hsp16Id:ident : term =>
  `(fun rb3 _ _ hk3 hc => by
    rcases hk3 with ⟨hs3, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
    rcases rb3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv3⟩; cases sv3
    dsimp only at *; cases hs3.symm; cases h21.symm
    refine enter_seg_block $startStx (ctx_kyberKeyGenNeon $plId) ($subId $plId) ?_
    sym_sample_seg $atomId $lenId $norelId $alId $hsp16Id to $lenStx
    refine bind_regs_code fun rb4 hrb4 => ?_
    refine exit_seg_block $startStx $lenStx ?_
    exact hc rb4 (by rw [hrb4]; exact ⟨rfl, h19, h20, rfl, h22, h23, h24, h25, h26, h27, h28, h29⟩)
      (by rw [hrb4]; try (dsimp only; first | rfl | rw [BitVec.add_zero])) (by rw [hrb4]) (by rw [hrb4]; rfl))

set_option maxHeartbeats 400000 in
private theorem kg_row0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {R : SepProp} (hpl : KyberKeyGenPlacement pl)
    {sp colPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hcolBnd : colPtr.toNat + 0x1a00 ≤ 2 ^ 64)
    {c : Nat} (hc : c < 4) (hcolPtr : colPtr = sp + BitVec.ofNat 64 (0x29d0 + 0x0200 * c))
    {hdr8 p0 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp0 : p0.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hx1 : rb.x1 = BitVec.ofNat 64 (c + 1))
    (hx19 : rb.x19 = sp + 0x0950#64) (hx20 : rb.x20 = pl.atomAddr keccakRcAtom.id)
    (hx21 : rb.x21 = BitVec.ofNat 64 c) (hx22 : rb.x22 = 4#64)
    (hx23 : rb.x23 = 544#64) (hx24 : rb.x24 = sp + 0x61d0#64)
    (hx27 : rb.x27 = sp + 0x5cd8#64) (hx28 : rb.x28 = 0#64) (hx29 : rb.x29 = sp + 0x63a0#64)
    (hcont : ∀ rb' : MachineRegs, KgColKeepRegs pl sp colPtr c 1 rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x364c#64)
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗
          (ptsTo (colPtr + 0#64) .full p0 ∗ ptsTo (sp + 0x0960#64) .full p0 ∗
           ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5258#64) 512 ∗
           ptsToUninit (sp + 0x5bd0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x35ec#64)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x5258#64) 512 ∗ ptsTo (sp + 0x0960#64) .full p0 ∗
         ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5bd0#64) 520 ∗
         ptsToUninit (colPtr + 0#64) 512 ∗ R))) post := by
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv
  dsimp only at hsp hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx27 hx28 hx29
  cases hsp.symm; subst hx1 hx19 hx21 hx22 hx28
  refine enter_seg_block 0x35ec (ctx_kyberKeyGenNeon pl) (kgRow0PreAtom_sub pl) ?_
  sym_sample_seg kgRow0PreAtom kgRow0PreAtom_len kgRow0PreAtom_norel kgRow0PreAtom_align hsp16 to 0x2c
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x35ec 0x2c
  have hk0 : KgColKeepRegs pl sp colPtr c 1 rb0 := by
    rw [hrb0]
    exact ⟨rfl, rfl, hx20, by dsimp only; rw [hcolPtr]; exact colPtr_eq hc, rfl, hx23, hx24, rfl, rfl, hx27, rfl, hx29⟩
  exact step_kg_row_bounce (onExit := onExit) (post := post) hpl hsp16 hspBnd hcolBnd hhdr hp0
    0x3618 0x3630 0x3648 0x0960 0
    (hmid_step := step_kg_mid5 hsp16 (kgRow0MidAtom_sub pl))
    (hfin_step := prove_kg_fin 0x3634 0x14 kgRow0FinAtom kgRow0FinAtom_len kgRow0FinAtom_norel kgRow0FinAtom_align kgRow0FinAtom_sub pl hsp16)
    hk0 (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; rfl) hcont

set_option maxHeartbeats 400000 in
private theorem kg_row1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {R : SepProp} (hpl : KyberKeyGenPlacement pl)
    {sp colPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hcolBnd : colPtr.toNat + 0x1a00 ≤ 2 ^ 64)
    {c : Nat} {hdr8 p1 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp1 : p1.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : KgColKeepRegs pl sp colPtr c 1 rb)
    (hcont : ∀ rb' : MachineRegs, KgColKeepRegs pl sp colPtr c 2 rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x36a8#64)
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗
          (ptsTo (colPtr + 0x0800#64) .full p1 ∗ ptsTo (sp + 0x0b60#64) .full p1 ∗
           ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5258#64) 512 ∗
           ptsToUninit (sp + 0x5bd0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x364c#64)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x5258#64) 512 ∗ ptsTo (sp + 0x0b60#64) .full p1 ∗
         ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5bd0#64) 520 ∗
         ptsToUninit (colPtr + 0x0800#64) 512 ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv
  dsimp only at hsp h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  cases hsp.symm; cases h21.symm; subst h19 h22 h25 h26 h28
  refine enter_seg_block 0x364c (ctx_kyberKeyGenNeon pl) (kgRow1BrAtom_sub pl) ?_
  sym_sample_seg kgRow1BrAtom kgRow1BrAtom_len kgRow1BrAtom_norel kgRow1BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg kgRow1BrAtom kgRow1BrAtom_len kgRow1BrAtom_norel kgRow1BrAtom_align hsp16 to 0x28
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x364c 0x28
  have hk0 : KgColKeepRegs pl sp colPtr c 2 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, h20, rfl, rfl, h23, h24, rfl, rfl, h27, rfl, h29⟩
  exact step_kg_row_bounce (onExit := onExit) (post := post) hpl hsp16 hspBnd hcolBnd hhdr hp1
    0x3674 0x368c 0x36a4 0x0b60 0x0800
    (hmid_step := step_kg_mid5 hsp16 (kgMid_sub pl 0x3678 0x4a8))
    (hfin_step := prove_kg_fin 0x3690 0x14 kgRow1FinAtom kgRow1FinAtom_len kgRow1FinAtom_norel kgRow1FinAtom_align kgRow1FinAtom_sub pl hsp16)
    hk0 (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; rfl) hcont

set_option maxHeartbeats 400000 in
private theorem kg_row2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {R : SepProp} (hpl : KyberKeyGenPlacement pl)
    {sp colPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hcolBnd : colPtr.toNat + 0x1a00 ≤ 2 ^ 64)
    {c : Nat} {hdr8 p2 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp2 : p2.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : KgColKeepRegs pl sp colPtr c 2 rb)
    (hcont : ∀ rb' : MachineRegs, KgColKeepRegs pl sp colPtr c 3 rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x370c#64)
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗
          (ptsTo (colPtr + 0x1000#64) .full p2 ∗ ptsTo (sp + 0x0d60#64) .full p2 ∗
           ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5258#64) 512 ∗
           ptsToUninit (sp + 0x5bd0#64) 520 ∗ ptsToUninit (sp + 0x1160#64) 8 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x36a8#64)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x1160#64) 8 ∗ ptsToUninit (sp + 0x5258#64) 512 ∗
         ptsTo (sp + 0x0d60#64) .full p2 ∗ ptsTo (sp + 0x5250#64) .full hdr8 ∗
         ptsToUninit (sp + 0x5bd0#64) 520 ∗
         ptsToUninit (colPtr + 0x1000#64) 512 ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv
  dsimp only at hsp h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  cases hsp.symm; cases h21.symm; subst h19 h22 h25 h26 h28
  refine enter_seg_block 0x36a8 (ctx_kyberKeyGenNeon pl) (kgRow2BrAtom_sub pl) ?_
  sym_sample_seg kgRow2BrAtom kgRow2BrAtom_len kgRow2BrAtom_norel kgRow2BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg kgRow2BrAtom kgRow2BrAtom_len kgRow2BrAtom_norel kgRow2BrAtom_align hsp16 to 0x30
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x36a8 0x30; flat_sp; uninit_sp8 sp [0x1160]
  have hk0 : KgColKeepRegs pl sp colPtr c 3 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, h20, rfl, rfl, h23, h24, rfl, rfl, h27, rfl, h29⟩
  exact AtomSep.Reaches.mono_pre (by sep_perm)
    (step_kg_row_bounce (onExit := onExit) (post := post) hpl hsp16 hspBnd hcolBnd hhdr hp2
      0x36d8 0x36f0 0x3708 0x0d60 0x1000
      (hmid_step := step_kg_mid5 hsp16 (kgMid_sub pl 0x36dc 0x50c))
      (hfin_step := prove_kg_fin 0x36f4 0x14 kgRow2FinAtom kgRow2FinAtom_len kgRow2FinAtom_norel kgRow2FinAtom_align kgRow2FinAtom_sub pl hsp16)
      hk0 (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; rfl) hcont)

set_option maxHeartbeats 400000 in
private theorem kg_row3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {R : SepProp} (hpl : KyberKeyGenPlacement pl)
    {sp colPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hcolBnd : colPtr.toNat + 0x1a00 ≤ 2 ^ 64)
    {c : Nat} {hdr8 p3 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp3 : p3.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : KgColKeepRegs pl sp colPtr c 3 rb)
    (hcont : ∀ rb' : MachineRegs, KgColEndRegs pl sp (c + 1) rb' →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgColHdrOff)
        (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb' ∗
          (ptsTo (colPtr + 0x1800#64) .full p3 ∗ ptsTo (sp + 0x0f60#64) .full p3 ∗
           ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5258#64) 512 ∗
           ptsToUninit (sp + 0x5bd0#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x370c#64)
      (KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x5258#64) 512 ∗ ptsTo (sp + 0x0f60#64) .full p3 ∗
         ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5bd0#64) 520 ∗
         ptsToUninit (colPtr + 0x1800#64) 512 ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv
  dsimp only at hsp h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29
  cases hsp.symm; cases h21.symm; subst h19 h22 h25 h26 h28
  refine enter_seg_block 0x370c (ctx_kyberKeyGenNeon pl) (kgRow3BrAtom_sub pl) ?_
  sym_sample_seg kgRow3BrAtom kgRow3BrAtom_len kgRow3BrAtom_norel kgRow3BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg kgRow3BrAtom kgRow3BrAtom_len kgRow3BrAtom_norel kgRow3BrAtom_align hsp16 to 0x20
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x370c 0x20
  have hk0 : KgColKeepRegs pl sp colPtr c 3 rb0 := by
    rw [hrb0]; exact ⟨rfl, rfl, h20, rfl, rfl, h23, h24, rfl, rfl, h27, rfl, h29⟩
  refine step_kg_row_bounce (onExit := onExit) (post := post) hpl hsp16 hspBnd hcolBnd hhdr hp3
    0x372c 0x3744 0x3760 0x0f60 0x1800
    (hmid_step := step_kg_mid5 hsp16 (kgMid_sub pl 0x3730 0x560))
    (hfin_step := prove_kg_fin 0x3748 0x18 kgRow3FinAtom kgRow3FinAtom_len kgRow3FinAtom_norel kgRow3FinAtom_align kgRow3FinAtom_sub pl hsp16)
    hk0 (by rw [hrb0]) (by rw [hrb0]) (by rw [hrb0]; rfl) fun rb5 hk5 => ?_
  rcases hk5 with ⟨hs5, h19_5, h20_5, _, _, h23_5, h24_5, h25_5, _, h27_5, _, h29_5⟩
  rcases rb5 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv5⟩; cases sv5
  dsimp only at *; cases hs5.symm; subst h25_5
  refine enter_seg_block 0x3764 (ctx_kyberKeyGenNeon pl) (kgRow3JmpAtom_sub pl) ?_
  sym_sample_seg kgRow3JmpAtom kgRow3JmpAtom_len kgRow3JmpAtom_norel kgRow3JmpAtom_align hsp16 to 0x04
  sym_step
  refine bind_regs_code fun rbJ hrbJ => ?_
  exit_seg_back 0x3764 0x3528
  exact hcont rbJ (by rw [hrbJ]; exact ⟨rfl, h29_5, rfl, h19_5, h20_5, h23_5, h24_5, h27_5⟩)

/-! ## 4. Transpose Indexing Bridge & Main Theorem (`kg_sample_row_ok`) -/

private theorem sampleMatrixWith_true_eq_false {rho : List (BitVec 8)} {r c : Nat}
    (hr : r < 4) (hc : c < 4) :
    ((sampleMatrixWith sampleNtt 4 rho true).getD r #[]).getD c zeroPoly =
      ((sampleMatrixWith sampleNtt 4 rho false).getD c #[]).getD r zeroPoly := by
  unfold sampleMatrixWith; simp [Array.getD, hr, hc]

set_option maxHeartbeats 400000 in
/-- Discharges `KgSampleRowSpec` (`+0x31d0 → +0x023c`). -/
theorem kg_sample_row_ok : KgSampleRowSpec := by
  constructor
  intro onExit pl hpl sp rho hdr8 c extra h0 h1 h2 h3 rb R post
    hrho hhdr hsp16 hspBnd hps hinv hcont
  have hok0 := sampleMatrixPoly_of_clamped256 hrho c.isLt (j := 0) (by decide) hinv.1
  have hok1 := sampleMatrixPoly_of_clamped256 hrho c.isLt (j := 1) (by decide) hinv.2.1
  have hok2 := sampleMatrixPoly_of_clamped256 hrho c.isLt (j := 2) (by decide) hinv.2.2.1
  have hok3 := sampleMatrixPoly_of_clamped256 hrho c.isLt (j := 3) (by decide) hinv.2.2.2
  refine AtomSep.Reaches.mono_pre
    (P' := KyberKeyGenLoadedCtx pl ∗ (regsOwn rb ∗
      (kgRowConsts sp rho ∗ slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗
       (ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5258#64) 0x0200 ∗
        ptsToUninit (sp + 0x5bd0#64) 0x0208 ∗ aColUninit sp c ∗ R)))) (by sep_perm) ?_
  refine kg_shift_ok hsp16 hinv.1.1.1 hinv.2.1.1.1 hinv.2.2.1.1.1 hinv.2.2.2.1.1 hps
    fun rbS hspS hx1S hx19S hx20S hx21S hx22S hx23S hx24S hx27S hx28S hx29S => ?_
  let colPtr := sp + BitVec.ofNat 64 (0x29d0 + 0x0200 * c.val)
  have hcolBnd : colPtr.toNat + 0x1a00 ≤ 2 ^ 64 := by
    have hc4 := c.isLt; dsimp only [colPtr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hc0 : ptsToUninit colPtr 512 = ptsToUninit (colPtr + 0#64) 512 := by rw [BitVec.add_zero]
  unfold aColUninit; dsimp only
  change Reaches onExit _
    (KyberKeyGenLoadedCtx pl ∗ (regsOwn rbS ∗
      (kgRowConsts sp rho ∗
       ptsTo (sp + 0x0960#64) .full ((packHalfwordsLE h0).take 512) ∗
       ptsTo (sp + 0x0b60#64) .full ((packHalfwordsLE h1).take 512) ∗
       ptsTo (sp + 0x0d60#64) .full ((packHalfwordsLE h2).take 512) ∗
       ptsTo (sp + 0x0f60#64) .full ((packHalfwordsLE h3).take 512) ∗
       ptsToUninit (sp + 0x0950#64) 16 ∗ ptsToUninit (sp + 0x1160#64) 8 ∗
       ptsToUninit (sp + 0x1168#64) 104 ∗
       (ptsTo (sp + 0x5250#64) .full hdr8 ∗ ptsToUninit (sp + 0x5258#64) 512 ∗
        ptsToUninit (sp + 0x5bd0#64) 520 ∗
        (ptsToUninit colPtr 512 ∗ ptsToUninit (colPtr + 0x0800#64) 512 ∗
         ptsToUninit (colPtr + 0x1000#64) 512 ∗ ptsToUninit (colPtr + 0x1800#64) 512) ∗ R)))) post
  rw [hc0]; flat_sp
  pull_sp colPtr [0]; pull_sp sp [0x5258, 0x0960, 0x5250, 0x5bd0]
  refine kg_row0_ok hpl hsp16 hspBnd hcolBnd c.isLt rfl hhdr hok0.1
    hspS hx1S hx19S hx20S hx21S hx22S hx23S hx24S hx27S hx28S hx29S fun rbR0 hkR0 => ?_
  pull_sp colPtr [0x0800]; pull_sp sp [0x5258, 0x0b60, 0x5250, 0x5bd0]
  refine kg_row1_ok hpl hsp16 hspBnd hcolBnd hhdr hok1.1 hkR0 fun rbR1 hkR1 => ?_
  pull_sp colPtr [0x1000]; pull_sp sp [0x1160, 0x5258, 0x0d60, 0x5250, 0x5bd0]
  refine kg_row2_ok hpl hsp16 hspBnd hcolBnd hhdr hok2.1 hkR1 fun rbR2 hkR2 => ?_
  pull_sp colPtr [0x1800]; pull_sp sp [0x5258, 0x0f60, 0x5250, 0x5bd0]
  refine kg_row3_ok hpl hsp16 hspBnd hcolBnd hhdr hok3.1 hkR2 fun rbOut hendOut => ?_
  flat_sp
  pull_sp sp [0x0960]; refine bupd_uninit_at_tail hok0.1 rfl ?_
  pull_sp sp [0x0b60]; refine bupd_uninit_at_tail hok1.1 rfl ?_
  pull_sp sp [0x0d60]; refine bupd_uninit_at_tail hok2.1 rfl ?_
  pull_sp sp [0x0f60]; refine bupd_uninit_at_tail hok3.1 rfl ?_
  pull_sp sp [0x5250]; refine bupd_uninit_at_tail hhdr rfl ?_
  pull_sp_group sp [0x0950, 0x0960, 0x0b60, 0x0d60, 0x0f60, 0x1160, 0x1168]
  rw [show (ptsToUninit (sp + 0x0950#64) 16 ∗
      (ptsToUninit (sp + 0x0960#64) 512 ∗ (ptsToUninit (sp + 0x0b60#64) 512 ∗
        (ptsToUninit (sp + 0x0d60#64) 512 ∗ (ptsToUninit (sp + 0x0f60#64) 512 ∗
          (ptsToUninit (sp + 0x1160#64) 8 ∗ ptsToUninit (sp + 0x1168#64) 104)))))) =
      ptsToUninit (sp + 0x0950#64) 0x0880 by
    symm
    rw [show (0x0880 : Nat) = 16 + (512 + (512 + (512 + (512 + (8 + 104))))) from rfl]
    repeat rw [AtomSep.ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]]
  pull_sp_group sp [0x5250, 0x5258]
  rw [← uninit_split2 sp 0x5250 8 512]
  let col16 : Fin 4 → Poly16 := fun r =>
    match r.val with
    | 0 => bytesToPoly16 ((packHalfwordsLE h0).take 512)
    | 1 => bytesToPoly16 ((packHalfwordsLE h1).take 512)
    | 2 => bytesToPoly16 ((packHalfwordsLE h2).take 512)
    | _ => bytesToPoly16 ((packHalfwordsLE h3).take 512)
  have hrep : Col4Represents col16 (sampleMatrixWith sampleNtt 4 rho true) c := by
    intro ⟨rv, hrv⟩
    rw [sampleMatrixWith_true_eq_false hrv c.isLt]
    rcases (by omega : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3) with rfl | rfl | rfl | rfl
    · exact ⟨hok0.2.2.1, hok0.2.2.2⟩
    · exact ⟨hok1.2.2.1, hok1.2.2.2⟩
    · exact ⟨hok2.2.2.1, hok2.2.2.2⟩
    · exact ⟨hok3.2.2.1, hok3.2.2.2⟩
  have hcolSep :
      aColSep sp c .full col16 =
        (ptsTo (colPtr + 0#64) .full ((packHalfwordsLE h0).take 512) ∗
         ptsTo (colPtr + 0x0800#64) .full ((packHalfwordsLE h1).take 512) ∗
         ptsTo (colPtr + 0x1000#64) .full ((packHalfwordsLE h2).take 512) ∗
         ptsTo (colPtr + 0x1800#64) .full ((packHalfwordsLE h3).take 512)) := by
    unfold aColSep
    rw [show col16 0 = bytesToPoly16 ((packHalfwordsLE h0).take 512) from rfl,
        show col16 1 = bytesToPoly16 ((packHalfwordsLE h1).take 512) from rfl,
        show col16 2 = bytesToPoly16 ((packHalfwordsLE h2).take 512) from rfl,
        show col16 3 = bytesToPoly16 ((packHalfwordsLE h3).take 512) from rfl,
        poly32Bytes_polyVec128_bytesToPoly16 hok0.1,
        poly32Bytes_polyVec128_bytesToPoly16 hok1.1,
        poly32Bytes_polyVec128_bytesToPoly16 hok2.1,
        poly32Bytes_polyVec128_bytesToPoly16 hok3.1,
        show ptsTo (colPtr + 0#64) .full ((packHalfwordsLE h0).take 512) =
          ptsTo colPtr .full ((packHalfwordsLE h0).take 512) by rw [BitVec.add_zero]]
  have hcont' := hcont rbOut col16 hendOut hrep
  rw [hcolSep] at hcont'
  exact AtomSep.Reaches.mono_pre (by sep_perm) hcont'

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleRow
