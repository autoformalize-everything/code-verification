/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncapsa
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge

/-!
# Kyber-1024 Decaps `SampleNTT` Per-Row Shift & `4 × 3` `memcpy` Dispatch (`KyberSampleDecapsa`)

Proves `dec_row_copy_ok` (`kyberDecapsNeonAtom` `+0x70f0 -> +0x412c`), shifting the four `512`-byte
sampled polynomials in `sp + 0x10c0..0x1940`, executing the four `memcpy` bounce triples into
`sp + 0x38e0 + 0x800 * i + 0x200 * j` (`j = 0..3`), restoring scratch buffers to `ptsToUninit`,
and discharging `PolyBounded16 3328` and `PolyRepresents` via `sampleMatrixPoly_of_clamped256`
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecapsa

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs CalleeSavedPreserved Reaches
  regsOwn ptsTo ptsToUninit
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (bytesToPoly16 sampleNtt sampleMatrixWith zeroPoly)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  packHalfwordsLE packHalfwordsLE_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4 slots4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  slotWordsFrom slot34WordsAt poly32WordsAt
  unfold_slot544_to_words34 fold_words32_to_take512
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  bupd_uninit_at_tail RowClampedInv enter_seg_block exit_seg_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (sampleMatrixPoly_of_clamped256)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps0a (
  KyberSampleDecapsPlacement DecapsSampleCtx decRowConsts
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a (DecPostSqueezeRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps2a (cnts4_6750_eq slots4_10c0_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncapsa (
  split_hdr128_0_4_at rowPtr_eq_at uninit_split2 uninit_merge_4x8
  uninit_merge_104 uninit_merge_2176 uninit_merge_2016 step_col_bounce_gen
)

/-! ## 1. Output Polynomial Bundle & Sub-Atoms -/

/-- Functional and range guarantees for the `(i, j)` sampled matrix polynomial (`512` B). -/
@[expose] def DecSamplePolyOk (rho : List (BitVec 8)) (i j : Nat) (pBs : List (BitVec 8)) : Prop :=
  let matPoly := ((sampleMatrixWith sampleNtt 4 rho false).getD i #[]).getD j zeroPoly
  pBs.length = 512 ∧
  bytesToPoly16 pBs = matPoly.map (BitVec.ofNat 16 ·) ∧
  PolyBounded16 3328 (bytesToPoly16 pBs) ∧
  PolyRepresents (bytesToPoly16 pBs) matPoly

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

private def decWinBytes : List (BitVec 8) :=
  kyber_slice_bytes% kyberDecapsNeonAtom 0x70f0 0x0598

set_option maxRecDepth 4000 in
private theorem decWinBytes_eq :
    decWinBytes = (kyberDecapsNeonAtom.bytes.drop 0x70f0).take 0x0598 :=
  fast_slice_eq rfl rfl

set_option maxRecDepth 4000 in
private theorem decWinBytes_len : decWinBytes.length = 0x0598 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem decWin_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0x70f0 ≤ start := by decide)
    (hbnd : start - 0x70f0 + len ≤ 0x0598 := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0x70f0) decWinBytes)).isSome = true := by rfl) :
    sub = (kyberDecapsNeonAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := decWinBytes) (start := start - 0x70f0) (len := len) hlen hm
  rw [decWinBytes_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0x70f0 + (start - 0x70f0) = start by omega] at hsub
  exact hsub

private theorem decWin_call26_word {off : Nat}
    (hge : 0x70f0 ≤ off := by decide)
    (hbnd : off - 0x70f0 + 4 ≤ 0x0598 := by decide)
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off - 0x70f0) decWinBytes) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    Arm64.word32OfBytesLE kyberDecapsNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  have htake := decWin_slice_eq (sub := (decWinBytes.drop (off - 0x70f0)).take 4) (start := off) (len := 4)
    hge hbnd
    (by rw [AtomSep.Process.fastLenBytes_eq_length, List.length_take, List.length_drop, decWinBytes_len]; omega)
    (by
      rw [AtomSep.Process.fastDropBytes_eq_drop]
      have hpre := AtomSep.Process.fastMatchBytes_of_prefix
        ((decWinBytes.drop (off - 0x70f0)).take 4) ((decWinBytes.drop (off - 0x70f0)).drop 4)
      rw [List.take_append_drop] at hpre
      rw [hpre]; rfl)
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      Arm64.word32OfBytesLE xs k = Arm64.word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [Arm64.word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw kyberDecapsNeonAtom.bytes off, ← htake, ← hw decWinBytes (off - 0x70f0),
      ← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

local macro "def_dec_sub" nm:ident id:num off:num len:num : command => do
  let lenNm := Lean.mkIdent (nm.getId.appendAfter "_len")
  let nrNm := Lean.mkIdent (nm.getId.appendAfter "_norel")
  let alNm := Lean.mkIdent (nm.getId.appendAfter "_align")
  let subNm := Lean.mkIdent (nm.getId.appendAfter "_sub")
  `(@[expose] def $nm : CodeAtom := subAtom $id (kyber_slice_bytes% kyberDecapsNeonAtom $off $len)
    set_option maxRecDepth 4000 in
    theorem $lenNm : ($nm).bytes.length = $len := by
      rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
    theorem $nrNm : ($nm).relocs = [] := rfl
    theorem $alNm : Nat.max ($nm).align 4 % 4 = 0 := rfl
    set_option maxRecDepth 4000 in
    theorem $subNm (pl : LinkPlacement) :
        CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
          CodeAtomLoaded $nm (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 $off)) := by
      rw [show $nm = subAtom $id ($nm).bytes from rfl]
      exact codeAtomLoaded_subslice_noRelocs (start := $off) (len := $len)
        kyberDecapsNeonAtom_bytes_len decWin_slice_eq (by decide) (by decide)
        rfl (by decide +kernel) rfl)

def_dec_sub decShift1Atom 1240 0x70f0 0x1ec
def_dec_sub decShift2Atom 1241 0x72dc 0x228
def_dec_sub decShift3Atom 1255 0x7504 0x08
def_dec_sub decCol0PreAtom 1242 0x750c 0x2c
def_dec_sub decCol0MidAtom 1243 0x753c 0x14
def_dec_sub decCol0FinAtom 1244 0x7554 0x14
def_dec_sub decCol1BrAtom 1245 0x756c 0x28
def_dec_sub decCol1MidAtom 1246 0x7598 0x14
def_dec_sub decCol1FinAtom 1247 0x75b0 0x14
def_dec_sub decCol2BrAtom 1248 0x75c8 0x30
def_dec_sub decCol2MidAtom 1249 0x75fc 0x14
def_dec_sub decCol2FinAtom 1250 0x7614 0x14
def_dec_sub decCol3BrAtom 1251 0x762c 0x20
def_dec_sub decCol3MidAtom 1252 0x7650 0x14
def_dec_sub decCol3FinAtom 1253 0x7668 0x14
def_dec_sub decCol3JmpAtom 1254 0x7680 0x08

private theorem kyberDecapsNeonAtom_align : Nat.max kyberDecapsNeonAtom.align 4 % 4 = 0 := rfl

/-! ## 2. NEON Slot-Shift Phase (`+0x70f0 -> +0x750c`) -/

private def decRowConstsTail (sp : BitVec 64) (dq108 : Dfrac) (rho : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x0c0#64) .full (Arm64.leBytes128 0x000000000000000000000000001f0300#128) ∗
  ptsTo (sp + 0x0d0#64) .full (Arm64.leBytes128 0x000000000000000000000000001f0200#128) ∗
  ptsTo (sp + 0x0e0#64) .full (Arm64.leBytes128 0x000000000000000000000000001f0100#128) ∗
  ptsTo (sp + 0x0f8#64) .full (Arm64.leBytes64 ((sp + 0x6f50#64) + 11#64)) ∗
  ptsTo (sp + 0x100#64) .full (Arm64.leBytes64 ((sp + 0x7770#64) + 11#64)) ∗
  ptsTo (sp + 0x108#64) dq108 (Arm64.leBytes64 (sp + 0x7878#64)) ∗
  ptsTo (sp + 0x130#64) .full (Arm64.leBytes128 0xffffffffffffffffffffffffff0000ff#128) ∗
  ptsTo (sp + 0x140#64) .full (Arm64.leBytes128 (Ntt1024Base.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (Arm64.word128OfBytesLE rho 16) ⟨1, by decide⟩))) ∗
  ptsTo (sp + 0x150#64) .full (Arm64.leBytes128 (Ntt1024Base.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (Arm64.word128OfBytesLE rho 16) ⟨0, by decide⟩))) ∗
  ptsTo (sp + 0x160#64) .full (Arm64.leBytes128 (Ntt1024Base.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (Arm64.word128OfBytesLE rho 0) ⟨1, by decide⟩))) ∗
  ptsTo (sp + 0x170#64) .full (Arm64.leBytes128 (Ntt1024Base.dup2x64 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 (Arm64.word128OfBytesLE rho 0) ⟨0, by decide⟩)))

private theorem decRowConsts_eq_head_tail (sp : BitVec 64) (dq108 : Dfrac) (rho : List (BitVec 8)) :
    decRowConsts sp dq108 rho =
      (ptsTo (sp + 0x0b0#64) .full (Arm64.leBytes128 0x00000000000000040000000000000000#128) ∗
       decRowConstsTail sp dq108 rho) := rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
theorem dec_shift_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0)
    {dq108 : Dfrac} {rho : List (BitVec 8)} {i : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    (hh0 : h0.length = 272) (hh1 : h1.length = 272) (hh2 : h2.length = 272) (hh3 : h3.length = 272)
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (hps : DecPostSqueezeRegs pl sp fp i rb)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) → rb'.x19 = pl.atomAddr keccakRcAtom.id →
      rb'.x20 = sp + 0x7058#64 → rb'.x21 = BitVec.ofNat 64 i → rb'.x22 = sp + 0x10c0#64 →
      rb'.x24 = sp + 0x6750#64 → rb'.x25 = 4#64 → rb'.x26 = 0#64 →
      rb'.x27 = 544#64 → rb'.x29 = fp →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x750c#64)
        (ctx ∗ (regsOwn rb' ∗
          (decRowConsts sp dq108 rho ∗
           ptsTo (sp + 0x10d0#64) .full ((packHalfwordsLE h0).take 512) ∗
           ptsTo (sp + 0x12d0#64) .full ((packHalfwordsLE h1).take 512) ∗
           ptsTo (sp + 0x14d0#64) .full ((packHalfwordsLE h2).take 512) ∗
           ptsTo (sp + 0x16d0#64) .full ((packHalfwordsLE h3).take 512) ∗
           ptsToUninit (sp + 0x10c0#64) 16 ∗ ptsToUninit (sp + 0x18d0#64) 8 ∗
           ptsToUninit (sp + 0x18d8#64) 104 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x70f0#64)
      (ctx ∗ (regsOwn rb ∗ (decRowConsts sp dq108 rho ∗ slots4 (sp + 0x10c0#64) h0 h1 h2 h3 ∗ R))) post := by
  have hb0 : (packHalfwordsLE h0).length = 544 := by rw [packHalfwordsLE_length, hh0]
  have hb1 : (packHalfwordsLE h1).length = 544 := by rw [packHalfwordsLE_length, hh1]
  have hb2 : (packHalfwordsLE h2).length = 544 := by rw [packHalfwordsLE_length, hh2]
  have hb3 : (packHalfwordsLE h3).length = 544 := by rw [packHalfwordsLE_length, hh3]
  rcases hps with ⟨hsp, hx1, hx19, hx20, hx21, hx22, _, hx24, _, _, hx27, hx29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv
  dsimp only at hsp hx1 hx19 hx20 hx21 hx22 hx24 hx27 hx29; cases hsp.symm
  rw [slots4_10c0_eq sp h0 h1 h2 h3,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x10c0) hb0,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x12e0) hb1,
      decRowConsts_eq_head_tail]
  dsimp only [slot34WordsAt, slotWordsFrom, Nat.reduceAdd]
  flat_sp
  refine enter_seg_block 0x70f0 hctx.code (decShift1Atom_sub pl) ?_
  ntt768_chunk_steps (latch := false) to 0x1ec
  refine bind_regs_code fun rbS1 hrbS1 => ?_
  exit_seg 0x70f0 0x1ec; flat_sp; pull_sp sp [0x10c0]; rw [split_hdr128_0_4_at sp 0x10c0 0x10c8]
  rw [unfold_slot544_to_words34 (sp := sp) (startOff := 0x1500) hb2,
      unfold_slot544_to_words34 (sp := sp) (startOff := 0x1720) hb3]
  dsimp only [slot34WordsAt, slotWordsFrom, Nat.reduceAdd]
  flat_sp
  rw [hrbS1]
  refine enter_seg_block 0x72dc hctx.code (decShift2Atom_sub pl) ?_
  ntt768_chunk_steps (latch := false) to 0x228
  refine bind_regs_code fun rbS2 hrbS2 => ?_
  exit_seg 0x72dc 0x228; flat_sp; prep_sp16 sp [] [0x18d0]
  rw [uninit_split2 sp 0x18d0 0x18d8 8 8 16]; flat_sp; rw [hrbS2]
  refine enter_seg_block 0x7504 hctx.code (decShift3Atom_sub pl) ?_
  sym_sample_seg decShift3Atom decShift3Atom_len decShift3Atom_norel decShift3Atom_align hsp16 to 0x04
  sym_branch hbr
  refine bind_regs_code fun rb' hrb' => ?_
  exit_seg 0x7504 0x08; flat_sp
  pull_sp16_group sp 0x10d0 32
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x10d0 (packHalfwordsLE h0) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x12d0 32
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x12d0 (packHalfwordsLE h1) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x14d0 32
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x14d0 (packHalfwordsLE h2) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  pull_sp16_group sp 0x16d0 32
  change Reaches onExit _ (ctx ∗ (regsOwn rb' ∗ (poly32WordsAt sp 0x16d0 (packHalfwordsLE h3) ∗ _))) post
  rw [fold_words32_to_take512 (by omega)]
  uninit_sp8 sp [0x10c0, 0x10c8, 0x18d0]
  pull_sp_group sp [0x10c0, 0x10c8]; rw [← uninit_split2 sp 0x10c0 0x10c8 8 8 16]
  prep_sp16_flat sp [] [0x18e0, 0x18f0, 0x1900, 0x1910, 0x1920, 0x1930]
  pull_sp_group sp [0x18d8, 0x18e0, 0x18f0, 0x1900, 0x1910, 0x1920, 0x1930]
  rw [uninit_merge_104 sp 0x18d8 0x18e0 0x18f0 0x1900 0x1910 0x1920 0x1930]
  have hCont' := hcont rb' (by rw [hrb']) (by rw [hrb']; exact hx1) (by rw [hrb']; exact hx19)
    (by rw [hrb']; exact hx20) (by rw [hrb']; exact hx21) (by rw [hrb']; exact hx22)
    (by rw [hrb']; exact hx24) (by rw [hrb']) (by rw [hrb'])
    (by rw [hrb']; exact hx27) (by rw [hrb']; exact hx29)
  rw [decRowConsts_eq_head_tail] at hCont'
  refine AtomSep.Reaches.mono_pre ?_ hCont'
  sep_perm

/-! ## 3. Decaps `4 × 3` `memcpy` Column Dispatch (`+0x750c -> +0x412c`) -/

@[expose] def DecColKeepRegs (pl : LinkPlacement) (sp fp rowPtr : BitVec 64) (i j : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x19 = pl.atomAddr keccakRcAtom.id ∧ rb.x20 = sp + 0x7058#64 ∧
  rb.x21 = rowPtr ∧ rb.x22 = sp + 0x10c0#64 ∧ rb.x23 = BitVec.ofNat 64 j ∧
  rb.x24 = sp + 0x6750#64 ∧ rb.x25 = 4#64 ∧ rb.x26 = 0#64 ∧
  rb.x27 = 544#64 ∧ rb.x28 = BitVec.ofNat 64 (i + 1) ∧ rb.x29 = fp

private theorem colKeep_of_cs {pl : LinkPlacement} {sp fp rowPtr : BitVec 64} {i j : Nat}
    {rb rb' : MachineRegs} (h : DecColKeepRegs pl sp fp rowPtr i j rb)
    (hcs : CalleeSavedPreserved rb rb') : DecColKeepRegs pl sp fp rowPtr i j rb' := by
  rcases h with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  exact ⟨hcs.sp_eq.trans hsp, hcs.x19_eq.trans h19, hcs.x20_eq.trans h20,
    hcs.x21_eq.trans h21, hcs.x22_eq.trans h22, hcs.x23_eq.trans h23,
    hcs.x24_eq.trans h24, hcs.x25_eq.trans h25, hcs.x26_eq.trans h26,
    hcs.x27_eq.trans h27, hcs.x28_eq.trans h28, hcs.x29_eq.trans h29⟩

local macro "prove_mid5" startStx:num atomId:ident lenId:ident norelId:ident alId:ident
    subId:ident plId:ident hctxId:ident hsp16Id:ident : term =>
  `(fun rb1 _ _ hk1 hc => by
    rcases hk1 with ⟨hs1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
    rcases rb1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv1⟩; cases sv1; dsimp only at *; cases hs1.symm
    refine enter_seg_block $startStx ($hctxId).code ($subId $plId) ?_
    sym_sample_seg $atomId $lenId $norelId $alId $hsp16Id to 0x14
    refine bind_regs_code fun rb2 hrb2 => ?_
    refine exit_seg_block $startStx 0x14 ?_
    exact hc rb2 (by rw [hrb2]; exact ⟨rfl, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩)
      (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]; rfl))

local macro "prove_fin5" startStx:num atomId:ident lenId:ident norelId:ident alId:ident
    subId:ident plId:ident hctxId:ident hsp16Id:ident : term =>
  `(fun rb3 _ _ hk3 hc => by
    rcases hk3 with ⟨hs3, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
    rcases rb3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv3⟩; cases sv3; dsimp only at *; cases hs3.symm; cases h21.symm
    refine enter_seg_block $startStx ($hctxId).code ($subId $plId) ?_
    sym_sample_seg $atomId $lenId $norelId $alId $hsp16Id to 0x14
    refine bind_regs_code fun rb4 hrb4 => ?_
    refine exit_seg_block $startStx 0x14 ?_
    exact hc rb4 (by rw [hrb4]; exact ⟨rfl, h19, h20, rfl, h22, h23, h24, h25, h26, h27, h28, h29⟩)
      (by rw [hrb4]; try (dsimp only; rw [BitVec.add_zero])) (by rw [hrb4]) (by rw [hrb4]; rfl))

local macro "step_dec_bounce" hpl:ident hctx:ident hsp16:ident hspBnd:ident hrowBnd:ident
    hhdr:ident hp:ident o1:num o2:num o3:num srcOff:num dstOff:num
    v1:term:max v2:term:max v3:term:max
    mOff:num mAtom:ident mLen:ident mNr:ident mAl:ident mSub:ident
    fOff:num fAtom:ident fLen:ident fNr:ident fAl:ident fSub:ident
    pl:ident hk0:ident hrb0:term:max hcont:term:max : term =>
  `(step_col_bounce_gen $hsp16 $hspBnd $hrowBnd ($hctx).code ($hctx).memcpy ($hpl).sym_memcpy
      kyberDecapsNeonAtom_align 0x7770 0x7778 0x6f50 0x6f58 rfl rfl (by decide) (by decide)
      (fun _ h => h.1) (fun _ _ => colKeep_of_cs) $hhdr $hp $o1 $o2 $o3 $srcOff $dstOff
      (by decide) (by decide) $v1 (by decide +kernel) decWin_call26_word
      $v2 (by decide +kernel) decWin_call26_word $v3 (by decide +kernel) decWin_call26_word
      (prove_mid5 $mOff $mAtom $mLen $mNr $mAl $mSub $pl $hctx $hsp16)
      (prove_fin5 $fOff $fAtom $fLen $fNr $fAl $fSub $pl $hctx $hsp16)
      $hk0 (by rw [$hrb0:term]) (by rw [$hrb0:term]) (by rw [$hrb0:term]; rfl) $hcont)

set_option maxHeartbeats 400000 in
private theorem dec_col0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} (hi : i < 4) (hrowPtr : rowPtr = sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i))
    {hdr8 p0 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp0 : p0.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hx1 : rb.x1 = BitVec.ofNat 64 (i + 1))
    (hx19 : rb.x19 = pl.atomAddr keccakRcAtom.id) (hx20 : rb.x20 = sp + 0x7058#64)
    (hx21 : rb.x21 = BitVec.ofNat 64 i) (hx22 : rb.x22 = sp + 0x10c0#64)
    (hx24 : rb.x24 = sp + 0x6750#64) (hx25 : rb.x25 = 4#64) (hx26 : rb.x26 = 0#64)
    (hx27 : rb.x27 = 544#64) (hx29 : rb.x29 = fp)
    (hcont : ∀ rb' : MachineRegs, DecColKeepRegs pl sp fp rowPtr i 1 rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x756c#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0#64) .full p0 ∗ ptsTo (sp + 0x10d0#64) .full p0 ∗
           ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x7778#64) 512 ∗
           ptsToUninit (sp + 0x6f50#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x750c#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x7778#64) 512 ∗ ptsTo (sp + 0x10d0#64) .full p0 ∗
         ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x6f50#64) 520 ∗
         ptsTo (rowPtr + 0#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv
  dsimp only at hsp hx1 hx19 hx20 hx21 hx22 hx24 hx25 hx26 hx27 hx29
  cases hsp.symm; subst hx1 hx21 hx22 hx25 hx26
  refine enter_seg_block 0x750c hctx.code (decCol0PreAtom_sub pl) ?_
  sym_sample_seg decCol0PreAtom decCol0PreAtom_len decCol0PreAtom_norel decCol0PreAtom_align hsp16 to 0x2c
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x750c 0x2c
  have hk0 : DecColKeepRegs pl sp fp rowPtr i 1 rb0 := by
    rw [hrb0]; exact ⟨rfl, hx19, hx20, by dsimp only; rw [hrowPtr]; exact rowPtr_eq_at 0x38e0 hi, rfl, rfl, hx24, rfl, rfl, hx27, rfl, hx29⟩
  exact step_dec_bounce hpl hctx hsp16 hspBnd hrowBnd hhdr hp0 0x7538 0x7550 0x7568 0x10d0 0
    hpl.ven_7538 hpl.ven_7550 hpl.ven_7568
    0x753c decCol0MidAtom decCol0MidAtom_len decCol0MidAtom_norel decCol0MidAtom_align decCol0MidAtom_sub
    0x7554 decCol0FinAtom decCol0FinAtom_len decCol0FinAtom_norel decCol0FinAtom_align decCol0FinAtom_sub
    pl hk0 hrb0 hcont

set_option maxHeartbeats 400000 in
private theorem dec_col1_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} {hdr8 p1 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp1 : p1.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : DecColKeepRegs pl sp fp rowPtr i 1 rb)
    (hcont : ∀ rb' : MachineRegs, DecColKeepRegs pl sp fp rowPtr i 2 rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x75c8#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0x200#64) .full p1 ∗ ptsTo (sp + 0x12d0#64) .full p1 ∗
           ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x7778#64) 512 ∗
           ptsToUninit (sp + 0x6f50#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x756c#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x7778#64) 512 ∗ ptsTo (sp + 0x12d0#64) .full p1 ∗
         ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x6f50#64) 520 ∗
         ptsTo (rowPtr + 0x200#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv; dsimp only at *; cases hsp.symm; cases h21.symm; subst h22 h23 h25 h26 h28
  refine enter_seg_block 0x756c hctx.code (decCol1BrAtom_sub pl) ?_
  sym_sample_seg decCol1BrAtom decCol1BrAtom_len decCol1BrAtom_norel decCol1BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg decCol1BrAtom decCol1BrAtom_len decCol1BrAtom_norel decCol1BrAtom_align hsp16 to 0x28
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x756c 0x28
  have hk0 : DecColKeepRegs pl sp fp rowPtr i 2 rb0 := by
    rw [hrb0]; exact ⟨rfl, h19, h20, rfl, rfl, rfl, h24, rfl, rfl, h27, rfl, h29⟩
  exact step_dec_bounce hpl hctx hsp16 hspBnd hrowBnd hhdr hp1 0x7594 0x75ac 0x75c4 0x12d0 0x200
    hpl.ven_7594 hpl.ven_75ac hpl.ven_75c4
    0x7598 decCol1MidAtom decCol1MidAtom_len decCol1MidAtom_norel decCol1MidAtom_align decCol1MidAtom_sub
    0x75b0 decCol1FinAtom decCol1FinAtom_len decCol1FinAtom_norel decCol1FinAtom_align decCol1FinAtom_sub
    pl hk0 hrb0 hcont

set_option maxHeartbeats 400000 in
private theorem dec_col2_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} {hdr8 p2 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp2 : p2.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : DecColKeepRegs pl sp fp rowPtr i 2 rb)
    (hcont : ∀ rb' : MachineRegs, DecColKeepRegs pl sp fp rowPtr i 3 rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x762c#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0x400#64) .full p2 ∗ ptsTo (sp + 0x14d0#64) .full p2 ∗
           ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x7778#64) 512 ∗
           ptsToUninit (sp + 0x6f50#64) 520 ∗ ptsToUninit (sp + 0x18d0#64) 8 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x75c8#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x18d0#64) 8 ∗ ptsToUninit (sp + 0x7778#64) 512 ∗
         ptsTo (sp + 0x14d0#64) .full p2 ∗ ptsTo (sp + 0x7770#64) .full hdr8 ∗
         ptsToUninit (sp + 0x6f50#64) 520 ∗
         ptsTo (rowPtr + 0x400#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv; dsimp only at *; cases hsp.symm; cases h21.symm; subst h22 h23 h25 h26 h28
  refine enter_seg_block 0x75c8 hctx.code (decCol2BrAtom_sub pl) ?_
  sym_sample_seg decCol2BrAtom decCol2BrAtom_len decCol2BrAtom_norel decCol2BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg decCol2BrAtom decCol2BrAtom_len decCol2BrAtom_norel decCol2BrAtom_align hsp16 to 0x30
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x75c8 0x30; flat_sp; uninit_sp8 sp [0x18d0]
  have hk0 : DecColKeepRegs pl sp fp rowPtr i 3 rb0 := by
    rw [hrb0]; exact ⟨rfl, h19, h20, rfl, rfl, rfl, h24, rfl, rfl, h27, rfl, h29⟩
  exact AtomSep.Reaches.mono_pre (by sep_perm)
    (step_dec_bounce hpl hctx hsp16 hspBnd hrowBnd hhdr hp2 0x75f8 0x7610 0x7628 0x14d0 0x400
      hpl.ven_75f8 hpl.ven_7610 hpl.ven_7628
      0x75fc decCol2MidAtom decCol2MidAtom_len decCol2MidAtom_norel decCol2MidAtom_align decCol2MidAtom_sub
      0x7614 decCol2FinAtom decCol2FinAtom_len decCol2FinAtom_norel decCol2FinAtom_align decCol2FinAtom_sub
      pl hk0 hrb0 hcont)

set_option maxHeartbeats 400000 in
private theorem dec_col3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp rowPtr : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    (hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64)
    {i : Nat} {hdr8 p3 : List (BitVec 8)} (hhdr : hdr8.length = 8) (hp3 : p3.length = 512)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hk : DecColKeepRegs pl sp fp rowPtr i 3 rb)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) →
      rb'.x19 = pl.atomAddr keccakRcAtom.id → rb'.x20 = sp + 0x7058#64 →
      rb'.x22 = sp + 0x10c0#64 → rb'.x24 = sp + 0x6750#64 →
      rb'.x27 = 544#64 → rb'.x29 = fp →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x412c#64)
        (ctx ∗ (regsOwn rb' ∗
          (ptsTo (rowPtr + 0x600#64) .full p3 ∗ ptsTo (sp + 0x16d0#64) .full p3 ∗
           ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x7778#64) 512 ∗
           ptsToUninit (sp + 0x6f50#64) 520 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x762c#64)
      (ctx ∗ (regsOwn rb ∗
        (ptsToUninit (sp + 0x7778#64) 512 ∗ ptsTo (sp + 0x16d0#64) .full p3 ∗
         ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x6f50#64) 520 ∗
         ptsTo (rowPtr + 0x600#64) .full (List.replicate 512 0#8) ∗ R))) post := by
  rcases hk with ⟨hsp, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩
  rcases rb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv⟩; cases sv; dsimp only at *; cases hsp.symm; cases h21.symm; subst h22 h23 h25 h26 h28
  refine enter_seg_block 0x762c hctx.code (decCol3BrAtom_sub pl) ?_
  sym_sample_seg decCol3BrAtom decCol3BrAtom_len decCol3BrAtom_norel decCol3BrAtom_align hsp16 to 0x08
  sym_branch hbr
  sym_sample_seg decCol3BrAtom decCol3BrAtom_len decCol3BrAtom_norel decCol3BrAtom_align hsp16 to 0x20
  refine bind_regs_code fun rb0 hrb0 => ?_
  exit_seg 0x762c 0x20
  have hk0 : DecColKeepRegs pl sp fp rowPtr i 3 rb0 := by
    rw [hrb0]; exact ⟨rfl, h19, h20, rfl, rfl, rfl, h24, rfl, rfl, h27, rfl, h29⟩
  refine step_dec_bounce hpl hctx hsp16 hspBnd hrowBnd hhdr hp3 0x764c 0x7664 0x767c 0x16d0 0x600
    hpl.ven_764c hpl.ven_7664 hpl.ven_767c
    0x7650 decCol3MidAtom decCol3MidAtom_len decCol3MidAtom_norel decCol3MidAtom_align decCol3MidAtom_sub
    0x7668 decCol3FinAtom decCol3FinAtom_len decCol3FinAtom_norel decCol3FinAtom_align decCol3FinAtom_sub
    pl hk0 hrb0 (fun rb5 hk5 => ?_)
  rcases hk5 with ⟨hs5, h19_5, h20_5, _, h22_5, _, h24_5, _, _, h27_5, h28_5, h29_5⟩
  rcases rb5 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, sv5⟩; cases sv5; dsimp only at *; cases hs5.symm; subst h28_5
  refine enter_seg_block 0x7680 hctx.code (decCol3JmpAtom_sub pl) ?_
  sym_sample_seg decCol3JmpAtom decCol3JmpAtom_len decCol3JmpAtom_norel decCol3JmpAtom_align hsp16 to 0x04
  sym_step
  refine bind_regs_code fun rbJ hrbJ => ?_
  exit_seg_back 0x7680 0x3554
  exact hcont rbJ (by rw [hrbJ]) (by rw [hrbJ]) (by rw [hrbJ]; exact h19_5)
    (by rw [hrbJ]; exact h20_5) (by rw [hrbJ]; exact h22_5) (by rw [hrbJ]; exact h24_5)
    (by rw [hrbJ]; exact h27_5) (by rw [hrbJ]; exact h29_5)

/-! ## 4. Full Per-Row Shift + Copy + Scratch-Restore Stepper (`+0x70f0 -> +0x412c`) -/

set_option maxHeartbeats 400000 in
theorem dec_row_copy_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hpl : KyberSampleDecapsPlacement pl) (hctx : DecapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dq108 : Dfrac} {rho hdr8 : List (BitVec 8)} (hrho : rho.length = 32) (hhdr8 : hdr8.length = 8)
    {i extra : Nat} (hi : i < 4) {h0 h1 h2 h3 : List (BitVec 16)}
    (hinv : RowClampedInv rho i extra 256 256 256 256 h0 h1 h2 h3)
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hps : DecPostSqueezeRegs pl sp fp i rb)
    (hcont : ∀ (rb' : MachineRegs) (p0 p1 p2 p3 : List (BitVec 8)),
      rb'.sp = sp → rb'.x1 = BitVec.ofNat 64 (i + 1) →
      rb'.x19 = pl.atomAddr keccakRcAtom.id → rb'.x20 = sp + 0x7058#64 →
      rb'.x22 = sp + 0x10c0#64 → rb'.x24 = sp + 0x6750#64 →
      rb'.x27 = 544#64 → rb'.x29 = fp →
      DecSamplePolyOk rho i 0 p0 → DecSamplePolyOk rho i 1 p1 →
      DecSamplePolyOk rho i 2 p2 → DecSamplePolyOk rho i 3 p3 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x412c#64)
        (ctx ∗ (regsOwn rb' ∗
          (decRowConsts sp dq108 rho ∗
           ptsTo (sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i)) .full p0 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ae0 + 0x800 * i)) .full p1 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ce0 + 0x800 * i)) .full p2 ∗
           ptsTo (sp + BitVec.ofNat 64 (0x3ee0 + 0x800 * i)) .full p3 ∗
           ptsToUninit (sp + 0x6750#64) 32 ∗ ptsToUninit (sp + 0x10c0#64) 2176 ∗
           ptsToUninit (sp + 0x6f50#64) 672 ∗ ptsToUninit (sp + 0x7770#64) 2016 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x70f0#64)
      (ctx ∗ (regsOwn rb ∗
        (decRowConsts sp dq108 rho ∗ cnts4 (sp + 0x6750#64) 256 256 256 256 ∗
         slots4 (sp + 0x10c0#64) h0 h1 h2 h3 ∗ ptsToUninit (sp + 0x6f50#64) 672 ∗
         ptsTo (sp + 0x7770#64) .full hdr8 ∗ ptsToUninit (sp + 0x7778#64) 2008 ∗
         ptsTo (sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3ae0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3ce0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗
         ptsTo (sp + BitVec.ofNat 64 (0x3ee0 + 0x800 * i)) .full (List.replicate 512 0#8) ∗ R))) post := by
  have hok0 := sampleMatrixPoly_of_clamped256 hrho hi (j := 0) (by decide) hinv.1
  have hok1 := sampleMatrixPoly_of_clamped256 hrho hi (j := 1) (by decide) hinv.2.1
  have hok2 := sampleMatrixPoly_of_clamped256 hrho hi (j := 2) (by decide) hinv.2.2.1
  have hok3 := sampleMatrixPoly_of_clamped256 hrho hi (j := 3) (by decide) hinv.2.2.2
  rw [← AtomSep.sepConj_assoc (cnts4 (sp + 0x6750#64) 256 256 256 256) (slots4 (sp + 0x10c0#64) h0 h1 h2 h3),
      AtomSep.sepConj_comm (cnts4 (sp + 0x6750#64) 256 256 256 256) (slots4 (sp + 0x10c0#64) h0 h1 h2 h3),
      AtomSep.sepConj_assoc]
  refine dec_shift_ok hctx hsp16 hinv.1.1.1 hinv.2.1.1.1 hinv.2.2.1.1.1 hinv.2.2.2.1.1 hps
    fun rbS hspS hx1S hx19S hx20S hx21S hx22S hx24S hx25S hx26S hx27S hx29S => ?_
  rw [cnts4_6750_eq sp 256 256 256 256]; flat_sp
  uninit_sp8 sp [0x6750, 0x6758, 0x6760, 0x6768]
  pull_sp_group sp [0x6750, 0x6758, 0x6760, 0x6768]; rw [uninit_merge_4x8 sp 0x6750 0x6758 0x6760 0x6768]
  let rowPtr := sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i)
  have hrowBnd : rowPtr.toNat + 0x800 ≤ 2 ^ 64 := by
    dsimp only [rowPtr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hr0 : sp + BitVec.ofNat 64 (0x38e0 + 0x800 * i) = rowPtr + 0#64 := (BitVec.add_zero _).symm
  have hr1 : sp + BitVec.ofNat 64 (0x3ae0 + 0x800 * i) = rowPtr + 0x200#64 := by
    dsimp only [rowPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hr2 : sp + BitVec.ofNat 64 (0x3ce0 + 0x800 * i) = rowPtr + 0x400#64 := by
    dsimp only [rowPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hr3 : sp + BitVec.ofNat 64 (0x3ee0 + 0x800 * i) = rowPtr + 0x600#64 := by
    dsimp only [rowPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have h6f50 := uninit_split2 sp 0x6f50 0x7158 520 152 672
  have h7778 := uninit_split2 sp 0x7778 0x7978 512 1496 2008
  rw [hr0, hr1, hr2, hr3, h6f50, h7778]; flat_sp
  pull_sp rowPtr [0]; pull_sp sp [0x7778, 0x10d0, 0x7770, 0x6f50]
  refine dec_col0_ok hpl hctx hsp16 hspBnd hrowBnd hi rfl hhdr8 hok0.1
    hspS hx1S hx19S hx20S hx21S hx22S hx24S hx25S hx26S hx27S hx29S fun rbC0 hkC0 => ?_
  pull_sp rowPtr [0x200]; pull_sp sp [0x7778, 0x12d0, 0x7770, 0x6f50]
  refine dec_col1_ok hpl hctx hsp16 hspBnd hrowBnd hhdr8 hok1.1 hkC0 fun rbC1 hkC1 => ?_
  pull_sp rowPtr [0x400]; pull_sp sp [0x18d0, 0x7778, 0x14d0, 0x7770, 0x6f50]
  refine dec_col2_ok hpl hctx hsp16 hspBnd hrowBnd hhdr8 hok2.1 hkC1 fun rbC2 hkC2 => ?_
  pull_sp rowPtr [0x600]; pull_sp sp [0x7778, 0x16d0, 0x7770, 0x6f50]
  refine dec_col3_ok hpl hctx hsp16 hspBnd hrowBnd hhdr8 hok3.1 hkC2
    fun rbOut hspOut hx1Out hx19Out hx20Out hx22Out hx24Out hx27Out hx29Out => ?_
  flat_sp
  pull_sp sp [0x10d0]; refine bupd_uninit_at_tail hok0.1 rfl ?_
  pull_sp sp [0x12d0]; refine bupd_uninit_at_tail hok1.1 rfl ?_
  pull_sp sp [0x14d0]; refine bupd_uninit_at_tail hok2.1 rfl ?_
  pull_sp sp [0x16d0]; refine bupd_uninit_at_tail hok3.1 rfl ?_
  pull_sp sp [0x7770]; refine bupd_uninit_at_tail hhdr8 rfl ?_
  pull_sp_group sp [0x10c0, 0x10d0, 0x12d0, 0x14d0, 0x16d0, 0x18d0, 0x18d8]
  rw [uninit_merge_2176 sp 0x10c0 0x10d0 0x12d0 0x14d0 0x16d0 0x18d0 0x18d8]
  pull_sp_group sp [0x6f50, 0x7158]; rw [← h6f50]
  pull_sp_group sp [0x7770, 0x7778, 0x7978]; rw [uninit_merge_2016 sp 0x7770 0x7778 0x7978]
  rw [← hr0, ← hr1, ← hr2, ← hr3]
  refine AtomSep.Reaches.mono_pre ?_
    (hcont rbOut _ _ _ _ hspOut hx1Out hx19Out hx20Out hx22Out hx24Out hx27Out hx29Out
      hok0 hok1 hok2 hok3)
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecapsa
