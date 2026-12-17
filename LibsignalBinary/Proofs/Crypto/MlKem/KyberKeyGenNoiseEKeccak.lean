/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEBase -- proof-setup: allow-public-import
import ProofLib
import VerifiedLibraries.MuslRust
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenCallBase
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep

/-!
# `eHat` `SHAKE-256(sigma ‖ [4..7])` (`KyberKeyGenNoiseEKeccak`)

Proves `kg_noiseE_keccak_ok : KgNoiseEKeccakSpec` (`+0x5114 .. +0x527c` of `kyberKeyGenNeonAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEKeccak

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp MachineRegs Entails Reaches
  regsOwn ptsTo ptsToUninit ptsTo_uninit_of_full
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open CryptoGames.SHA3 (shake256List)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (bind_regs)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeCall (reaches_bupd_at reaches_forget_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  keccakSlicePairBytes keccakSlicePairBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenLoadedCtx kgCbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenCallBase (
  kg_drop_take_of_region kg_call_bl_of_region kg_sp_off_len_bound
  kg_uninit_split_at kg_ptsTo_merge_at kg_ptsTo_split32_16_16 kg_keccak_desc_merge
  reaches_with_kg_code reaches_drop_kg_code reaches_enter_kg_subAtom reaches_exit_kg_subAtom
  step_kg_memset_uninit step_kg_keccak2_1f
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEBase (
  kgNoiseEPostKeccakOff kgNoiseE4Bufs KgNoiseEKeccakSpec
)

/-! ## 1. Tight Region Slice & Relocation-Free Sub-Atoms (`+0x5114 .. +0x527c`) -/

private def noiseERegionBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberKeyGenNeonAtom 0x5114 0x168

private theorem noiseERegionBytes_eq :
    noiseERegionBytes = (kyberKeyGenNeonAtom.bytes.drop 0x5114).take 0x168 := by decide +kernel

local macro "def_ne_blk" bNm:ident aNm:ident eqNm:ident idx:num start:num len:num rel:num : command => `(
  private def $bNm : List (BitVec 8) := slice_atom_bytes% kyberKeyGenNeonAtom $start $len
  private def $aNm : CodeAtom := subAtom $idx $bNm
  private theorem $eqNm : $bNm = (kyberKeyGenNeonAtom.bytes.drop $start).take $len := by
    rw [show ($start : Nat) = 0x5114 + $rel from rfl,
        kg_drop_take_of_region noiseERegionBytes_eq (rel := $rel) (len := $len)]; decide +kernel
)

def_ne_blk noiseEBlk1Bytes noiseEBlk1SubAtom noiseEBlk1_eq 7301 0x5114 0x10 0x00
def_ne_blk noiseEBlk2aBytes noiseEBlk2aSubAtom noiseEBlk2a_eq 7302 0x5128 0x84 0x14
def_ne_blk noiseEBlk2bBytes noiseEBlk2bSubAtom noiseEBlk2b_eq 7303 0x51ac 0x90 0x98
def_ne_blk noiseEBlk3Bytes noiseEBlk3SubAtom noiseEBlk3_eq 7304 0x5240 0x38 0x12c

/-! ## 2. Local Byte-Merge & Demote Helpers -/

private theorem readSlice_self_16 {bs : List (BitVec 8)} (h : bs.length = 16) :
    leBytes128 (word128OfBytesLE bs 0) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]

private theorem merge_sigma_nonce (sp : BitVec 64) (off : Nat) {sigma : List (BitVec 8)}
    (hsig : sigma.length = 32) (b : BitVec 8) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full
       (leBytes128 (word128OfBytesLE (sigma.take 16) 0)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full
       (leBytes128 (word128OfBytesLE (sigma.drop 16) 0)) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 32)) .full [b]) =
    ptsTo (sp + BitVec.ofNat 64 off) .full (sigma ++ [b]) := by
  have hl0 : (sigma.take 16).length = 16 := by simp [hsig]
  have hl1 : (sigma.drop 16).length = 16 := by simp [hsig]
  rw [readSlice_self_16 hl0, readSlice_self_16 hl1]
  have hm1 := kg_ptsTo_merge_at (ptr := sp) (off := off) (dq := .full)
    (bs1 := sigma.take 16) (bs2 := sigma.drop 16) (by omega)
  rw [hl0, List.take_append_drop] at hm1
  have hm2 := kg_ptsTo_merge_at (ptr := sp) (off := off) (dq := .full)
    (bs1 := sigma) (bs2 := [b]) (by simp [hsig])
  rw [hsig] at hm2; rw [← AtomSep.sepConj_assoc, hm1, hm2]

private theorem uninit_32_u64s (sp : BitVec 64) (off : Nat) :
    ptsToUninit (sp + BitVec.ofNat 64 off) 32 =
      (ptsToUninit (sp + BitVec.ofNat 64 off) 8 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 8)) 8 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 16)) 8 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 24)) 8) := by
  rw [kg_uninit_split_at sp off 8 24, kg_uninit_split_at sp (off + 8) 8 16,
      kg_uninit_split_at sp (off + 8 + 8) 8 8]

private theorem uninit_128_u128s (sp : BitVec 64) (off : Nat) :
    ptsToUninit (sp + BitVec.ofNat 64 off) 128 =
      (ptsToUninit (sp + BitVec.ofNat 64 off) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 16)) 16 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 32)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 48)) 16 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 64)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 80)) 16 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 96)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 112)) 16) := by
  rw [kg_uninit_split_at sp off 16 112, kg_uninit_split_at sp (off + 16) 16 96,
      kg_uninit_split_at sp (off + 16 + 16) 16 80, kg_uninit_split_at sp (off + 16 + 16 + 16) 16 64,
      kg_uninit_split_at sp (off + 16 + 16 + 16 + 16) 16 48,
      kg_uninit_split_at sp (off + 16 + 16 + 16 + 16 + 16) 16 32,
      kg_uninit_split_at sp (off + 16 + 16 + 16 + 16 + 16 + 16) 16 16]

private theorem uninit_33_slots (sp : BitVec 64) (off : Nat) :
    ptsToUninit (sp + BitVec.ofNat 64 off) 33 =
      (ptsToUninit (sp + BitVec.ofNat 64 off) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 16)) 16 ∗
       ptsToUninit (sp + BitVec.ofNat 64 (off + 32)) 1) := by
  rw [kg_uninit_split_at sp off 16 17, kg_uninit_split_at sp (off + 16) 16 1]

private theorem slots16_8_to_uninit (sp : BitVec 64) (off : Nat) (v : BitVec 128) :
    (ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 v) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 16)) .full (leBytes128 v) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 32)) .full (leBytes128 v) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 48)) .full (leBytes128 v) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 64)) .full (leBytes128 v) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 80)) .full (leBytes128 v) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 96)) .full (leBytes128 v) ∗
     ptsTo (sp + BitVec.ofNat 64 (off + 112)) .full (leBytes128 v)) ⊢
    |==> ptsToUninit (sp + BitVec.ofNat 64 off) 128 := by
  have hl : (leBytes128 v).length = 16 := AtomSep.Pure.leBytes128_length v
  have step : ∀ k bs, bs.length = 16 * k → k < 8 →
      (ptsTo (sp + BitVec.ofNat 64 (off + 16 * (7 - k))) .full (leBytes128 v) ∗
       ptsTo (sp + BitVec.ofNat 64 (off + 16 * (8 - k))) .full bs) =
      ptsTo (sp + BitVec.ofNat 64 (off + 16 * (7 - k))) .full (leBytes128 v ++ bs) := fun k bs hbs hk => by
    have h := kg_ptsTo_merge_at (ptr := sp) (off := off + 16 * (7 - k)) (dq := .full)
      (bs1 := leBytes128 v) (bs2 := bs) (by omega)
    rwa [hl, show off + 16 * (7 - k) + 16 = off + 16 * (8 - k) by omega] at h
  have h7 := step 7 (leBytes128 v ++ (leBytes128 v ++ (leBytes128 v ++
      (leBytes128 v ++ (leBytes128 v ++ (leBytes128 v ++ leBytes128 v)))))) (by simp [hl]) (by decide)
  simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] at h7
  rw [step 1 _ hl (by decide), step 2 _ (by simp [hl]) (by decide),
      step 3 _ (by simp [hl]) (by decide), step 4 _ (by simp [hl]) (by decide),
      step 5 _ (by simp [hl]) (by decide), step 6 _ (by simp [hl]) (by decide), h7]
  simpa only [List.length_append, hl, Nat.add_zero] using
    ptsTo_uninit_of_full (sp + BitVec.ofNat 64 off)
      (leBytes128 v ++ (leBytes128 v ++ (leBytes128 v ++ (leBytes128 v ++
        (leBytes128 v ++ (leBytes128 v ++ (leBytes128 v ++ leBytes128 v)))))))

/-! ## 3. Straight-Line Sub-Atom Block Proofs (`noiseEBlk1 .. noiseEBlk3`) -/

private theorem step_blk1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x29 = rb.x29 → rb1.x19 = rb.x19 → rb1.x24 = rb.x24 →
      rb1.x0 = sp + 0x0950#64 → rb1.x1.truncate 8 = 0#8 → rb1.x2.toNat = 0x0800 →
      rb1.x23 = sp + 0x0950#64 →
      Reaches onExit (pl.atomAddr noiseEBlk1SubAtom.id + 0x10#64)
        (CodeAtomLoaded noiseEBlk1SubAtom pl ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit (pl.atomAddr noiseEBlk1SubAtom.id + 0#64)
      (CodeAtomLoaded noiseEBlk1SubAtom pl ∗ regsOwn rb ∗ R) post := by
  subst hsp
  mlkem_chunk_steps (maxChunks := 2) to 0x10
  apply bind_regs; intro rb1 hrb1
  exact hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
    (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)

private theorem step_blk2a {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {sp : BitVec 64} {sigma : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsig : sigma.length = 32) (hsp : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hx24 : rb.x24 = sp + 0x61d0#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x29 = rb.x29 → rb1.x19 = rb.x19 → rb1.x23 = rb.x23 →
      rb1.x0 = sp + 0x5bd0#64 → rb1.x1 = sp + 0x5a30#64 → rb1.x2 = 128#64 →
      rb1.x3 = sp + 0x5ab0#64 → rb1.x4 = 128#64 →
      rb1.x8 = sp + 0x61d0#64 → rb1.x9 = sp + 0x61f1#64 →
      rb1.x20 = 33#64 → rb1.x21 = sp + 0x6212#64 → rb1.x22 = sp + 0x6233#64 →
      Reaches onExit (pl.atomAddr noiseEBlk2aSubAtom.id + 0x84#64)
        (CodeAtomLoaded noiseEBlk2aSubAtom pl ∗ regsOwn rb1 ∗
         ptsTo (sp + 0x5210#64) .full sigma ∗
         ptsTo (sp + 0x61d0#64) .full (sigma ++ [4#8]) ∗
         ptsTo (sp + 0x61f1#64) .full (sigma ++ [5#8]) ∗
         ptsTo (sp + 0x6212#64) .full (sigma ++ [6#8]) ∗
         ptsTo (sp + 0x6233#64) .full (sigma ++ [7#8]) ∗ R) post) :
    Reaches onExit (pl.atomAddr noiseEBlk2aSubAtom.id + 0#64)
      (CodeAtomLoaded noiseEBlk2aSubAtom pl ∗ regsOwn rb ∗
       ptsTo (sp + 0x5210#64) .full sigma ∗ ptsToUninit (sp + 0x61d0#64) 132 ∗ R) post := by
  cases rb; dsimp only at hsp hx24; cases hsp.symm; subst hx24
  have hsig_sp := kg_ptsTo_split32_16_16 sp 0x5210 hsig
  have h132 : ptsToUninit (sp + 0x61d0#64) 132 =
      (ptsToUninit (sp + 0x61d0#64) 16 ∗ ptsToUninit (sp + 0x61e0#64) 16 ∗ ptsToUninit (sp + 0x61f0#64) 1 ∗
       ptsToUninit (sp + 0x61f1#64) 16 ∗ ptsToUninit (sp + 0x6201#64) 16 ∗ ptsToUninit (sp + 0x6211#64) 1 ∗
       ptsToUninit (sp + 0x6212#64) 16 ∗ ptsToUninit (sp + 0x6222#64) 16 ∗ ptsToUninit (sp + 0x6232#64) 1 ∗
       ptsToUninit (sp + 0x6233#64) 16 ∗ ptsToUninit (sp + 0x6243#64) 16 ∗ ptsToUninit (sp + 0x6253#64) 1) := by
    rw [kg_uninit_split_at sp 0x61d0 33 99, kg_uninit_split_at sp 0x61f1 33 66,
        kg_uninit_split_at sp 0x6212 33 33, uninit_33_slots sp 0x61d0, uninit_33_slots sp 0x61f1,
        uninit_33_slots sp 0x6212, uninit_33_slots sp 0x6233]
    simp only [Nat.reduceAdd, AtomSep.sepConj_assoc]
  sep_rw [hsig_sp]; sep_rw [h132]
  mlkem_chunk_steps (maxChunks := 4) to 0x84
  apply bind_regs; intro rb1 hrb1
  have h4b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)) = 4#8 := rfl
  have h5b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 5#64)) = 5#8 := rfl
  have h6b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 6#64)) = 6#8 := rfl
  have h7b : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 7#64)) = 7#8 := rfl
  have hm4 := merge_sigma_nonce sp 0x61d0 hsig 4#8
  have hm5 := merge_sigma_nonce sp 0x61f1 hsig 5#8
  have hm6 := merge_sigma_nonce sp 0x6212 hsig 6#8
  have hm7 := merge_sigma_nonce sp 0x6233 hsig 7#8
  simp only [Nat.reduceAdd] at hm4 hm5 hm6 hm7
  refine Reaches.mono_pre ?_
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl))
  rw [h4b, h5b, h6b, h7b]; sep_rw [← hsig_sp]
  sep_rw [hm4]; sep_rw [hm5]; sep_rw [hm6]; sep_rw [hm7]; sep_frame

private theorem step_blk2b {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hx8 : rb.x8 = sp + 0x61d0#64) (hx9 : rb.x9 = sp + 0x61f1#64) (hx20 : rb.x20 = 33#64)
    (hcont :
      Reaches onExit (pl.atomAddr noiseEBlk2bSubAtom.id + 0x90#64)
        (CodeAtomLoaded noiseEBlk2bSubAtom pl ∗ regsOwn rb ∗
         ptsToUninit (sp + 0x5250#64) 128 ∗ ptsToUninit (sp + 0x5a30#64) 128 ∗
         ptsToUninit (sp + 0x5ab0#64) 128 ∗ ptsToUninit (sp + 0x5b30#64) 128 ∗
         ptsTo (sp + 0x5bd0#64) .full
           (keccakSlicePairBytes (sp + 0x61d0#64) 33 (sp + 0x61f1#64) 33) ∗ R) post) :
    Reaches onExit (pl.atomAddr noiseEBlk2bSubAtom.id + 0#64)
      (CodeAtomLoaded noiseEBlk2bSubAtom pl ∗ regsOwn rb ∗
       ptsToUninit (sp + 0x5250#64) 128 ∗ ptsToUninit (sp + 0x5a30#64) 128 ∗
       ptsToUninit (sp + 0x5ab0#64) 128 ∗ ptsToUninit (sp + 0x5b30#64) 128 ∗
       ptsToUninit (sp + 0x5bd0#64) 32 ∗ R) post := by
  cases rb; rename_i sr; dsimp only at hsp hx8 hx9 hx20; cases hsp.symm; subst hx8 hx9 hx20
  have h5250 := uninit_128_u128s sp 0x5250; have h5a30 := uninit_128_u128s sp 0x5a30
  have h5ab0 := uninit_128_u128s sp 0x5ab0; have h5b30 := uninit_128_u128s sp 0x5b30
  have h5bd0 := uninit_32_u64s sp 0x5bd0
  simp only [Nat.reduceAdd] at h5250 h5a30 h5ab0 h5b30 h5bd0
  sep_rw [h5250]; sep_rw [h5a30]; sep_rw [h5ab0]; sep_rw [h5b30]; sep_rw [h5bd0]
  mlkem_chunk_steps (maxChunks := 4) to 0x90
  have hd5250 := slots16_8_to_uninit sp 0x5250 sr.v0; have hd5a30 := slots16_8_to_uninit sp 0x5a30 sr.v0
  have hd5ab0 := slots16_8_to_uninit sp 0x5ab0 sr.v0; have hd5b30 := slots16_8_to_uninit sp 0x5b30 sr.v0
  simp only [Nat.reduceAdd] at hd5250 hd5a30 hd5ab0 hd5b30
  refine reaches_bupd_at hd5250 ?_
  refine reaches_bupd_at hd5a30 ?_
  refine reaches_bupd_at hd5ab0 ?_
  refine reaches_bupd_at hd5b30 ?_
  have hdesc := kg_keccak_desc_merge sp 0x5bd0 (sp + 0x61d0#64) 33 (sp + 0x61f1#64) 33
  simp only [Nat.reduceAdd] at hdesc
  refine Reaches.mono_pre ?_ hcont; sep_rw [hdesc]; sep_frame

private theorem step_blk3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hx20 : rb.x20 = 33#64) (hx21 : rb.x21 = sp + 0x6212#64) (hx22 : rb.x22 = sp + 0x6233#64)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = sp → rb1.x29 = rb.x29 → rb1.x19 = rb.x19 → rb1.x23 = rb.x23 →
      rb1.x0 = sp + 0x5bd0#64 → rb1.x1 = sp + 0x5b30#64 → rb1.x2 = 128#64 →
      rb1.x3 = sp + 0x5250#64 → rb1.x4 = 128#64 → rb1.x21 = sp + 0x5250#64 →
      Reaches onExit (pl.atomAddr noiseEBlk3SubAtom.id + 0x38#64)
        (CodeAtomLoaded noiseEBlk3SubAtom pl ∗ regsOwn rb1 ∗
         ptsTo (sp + 0x5bd0#64) .full
           (keccakSlicePairBytes (sp + 0x6212#64) 33 (sp + 0x6233#64) 33) ∗ R) post) :
    Reaches onExit (pl.atomAddr noiseEBlk3SubAtom.id + 0#64)
      (CodeAtomLoaded noiseEBlk3SubAtom pl ∗ regsOwn rb ∗
       ptsToUninit (sp + 0x5bd0#64) 32 ∗ R) post := by
  cases rb; dsimp only at hsp hx20 hx21 hx22; cases hsp.symm; subst hx20 hx21 hx22
  have h5bd0 := uninit_32_u64s sp 0x5bd0; simp only [Nat.reduceAdd] at h5bd0
  sep_rw [h5bd0]
  mlkem_chunk_steps (maxChunks := 2) to 0x38
  apply bind_regs; intro rb1 hrb1
  have hdesc := kg_keccak_desc_merge sp 0x5bd0 (sp + 0x6212#64) 33 (sp + 0x6233#64) 33
  simp only [Nat.reduceAdd] at hdesc
  refine Reaches.mono_pre ?_
    (hcont rb1 (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl))
  sep_rw [hdesc]; sep_frame

/-! ## 4. Main Theorem (`kg_noiseE_keccak_ok`) -/

attribute [local irreducible] KyberKeyGenLoadedCtx kgCbd2CstSlots shake256List

/-- Discharges `KgNoiseEKeccakSpec` (`+0x5114 → +0x527c`). -/
theorem kg_noiseE_keccak_ok : KgNoiseEKeccakSpec := by
  constructor
  intro onExit pl hpl hk sp remCap sigma rb2 R post
    hsig hsp16 hsp_bnd hrem hrb_sp hrb_fp hrb_x19 hrb_x24 hcont
  have hsig32 : sigma.take 32 = sigma := List.take_of_length_le (by omega)
  have hlen4 : (sigma ++ [4#8]).length = 33 := by simp [hsig]
  have hlen5 : (sigma ++ [5#8]).length = 33 := by simp [hsig]
  have hlen6 : (sigma ++ [6#8]).length = 33 := by simp [hsig]
  have hlen7 : (sigma ++ [7#8]).length = 33 := by simp [hsig]
  have hsplit_0950 : ptsToUninit (sp + 0x0950#64) 0x1880 =
      (ptsToUninit (sp + 0x0950#64) 0x0800 ∗ ptsToUninit (sp + 0x1150#64) 0x1080) :=
    kg_uninit_split_at sp 0x0950 0x0800 0x1080
  have hsplit_5230 : ptsToUninit (sp + 0x5230#64) 0x1130 =
      (ptsToUninit (sp + 0x5230#64) 0x0020 ∗ ptsToUninit (sp + 0x5250#64) 128 ∗
       ptsToUninit (sp + 0x52d0#64) 0x0760 ∗ ptsToUninit (sp + 0x5a30#64) 128 ∗
       ptsToUninit (sp + 0x5ab0#64) 128 ∗ ptsToUninit (sp + 0x5b30#64) 128 ∗
       ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗ ptsToUninit (sp + 0x5bd0#64) 32 ∗
       ptsToUninit (sp + 0x5bf0#64) 0x05e0 ∗ ptsToUninit (sp + 0x61d0#64) 132 ∗
       ptsToUninit (sp + 0x6254#64) 0x010c) := by
    rw [kg_uninit_split_at sp 0x5230 0x0020 0x1110, kg_uninit_split_at sp 0x5250 128 0x1090,
        kg_uninit_split_at sp 0x52d0 0x0760 0x0930, kg_uninit_split_at sp 0x5a30 128 0x08b0,
        kg_uninit_split_at sp 0x5ab0 128 0x0830, kg_uninit_split_at sp 0x5b30 128 0x07b0,
        kg_uninit_split_at sp 0x5bb0 0x0020 0x0790, kg_uninit_split_at sp 0x5bd0 32 0x0770,
        kg_uninit_split_at sp 0x5bf0 0x05e0 0x0190, kg_uninit_split_at sp 0x61d0 132 0x010c]
  rw [hsplit_0950, hsplit_5230]
  refine reaches_with_kg_code ?_
  -- 1. `noiseEBlk1` + Call 1 (`memset(sp + 0x0950, 0, 0x0800)`)
  refine reaches_enter_kg_subAtom noiseEBlk1SubAtom rfl noiseEBlk1_eq fun pl1 hlink1 => ?_
  refine step_blk1 hrb_sp fun rb_1 hsp1 hfp1 hx19_1 hx24_1 hx0_1 hx1_1 hx2_1 hx23_1 => ?_
  refine reaches_exit_kg_subAtom noiseEBlk1SubAtom rfl hlink1 (stopOff := 0x10) (endOff := 0x5124)
    (hperm := Entails.refl _) ?_
  refine step_kg_memset_uninit (cap := remCap) hpl (hpl.veneerAt_none (off := 0x5124))
    hsp1 hsp16 hx0_1 hx1_1 hx2_1 (kg_sp_off_len_bound hsp_bnd 0x0950 0x0800)
    (kg_call_bl_of_region noiseERegionBytes_eq) (hcont := fun rb_2 hcs2 => ?_)
  have hsp2 : rb_2.sp = sp := hcs2.sp_eq.trans hsp1
  have hfp2 : rb_2.x29 = sp + 0x63a0#64 := hcs2.x29_eq.trans (hfp1.trans hrb_fp)
  have hx19_2 : rb_2.x19 = pl.atomAddr zetaAtom.id := hcs2.x19_eq.trans (hx19_1.trans hrb_x19)
  have hx23_2 : rb_2.x23 = sp + 0x0950#64 := hcs2.x23_eq.trans hx23_1
  have hx24_2 : rb_2.x24 = sp + 0x61d0#64 := hcs2.x24_eq.trans (hx24_1.trans hrb_x24)
  -- 2. `noiseEBlk2a`: `+0x5128 → +0x51ac`
  refine reaches_enter_kg_subAtom noiseEBlk2aSubAtom rfl noiseEBlk2a_eq fun pl2a hlink2a => ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded noiseEBlk2aSubAtom pl2a ∗ regsOwn rb_2 ∗
      ptsTo (sp + 0x5210#64) .full sigma ∗ ptsToUninit (sp + 0x61d0#64) 132 ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_blk2a hsig hsp2 hsp16 hx24_2
    fun rb_3 hsp3 hfp3 hx19_3 hx23_3 hx0_3 hx1_3 hx2_3 hx3_3 hx4_3
        hx8_3 hx9_3 hx20_3 hx21_3 hx22_3 => ?_
  refine reaches_exit_kg_subAtom noiseEBlk2aSubAtom rfl hlink2a (stopOff := 0x84) (endOff := 0x51ac) ?_
  -- 3. `noiseEBlk2b` + Call 2 (`keccak2<136, 0x1f>` on `sigma ‖ [4]`, `sigma ‖ [5]`)
  refine reaches_enter_kg_subAtom noiseEBlk2bSubAtom rfl noiseEBlk2b_eq fun pl2b hlink2b => ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded noiseEBlk2bSubAtom pl2b ∗ regsOwn rb_3 ∗
      ptsToUninit (sp + 0x5250#64) 128 ∗ ptsToUninit (sp + 0x5a30#64) 128 ∗
      ptsToUninit (sp + 0x5ab0#64) 128 ∗ ptsToUninit (sp + 0x5b30#64) 128 ∗
      ptsToUninit (sp + 0x5bd0#64) 32 ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_blk2b hsp3 hsp16 hx8_3 hx9_3 hx20_3 ?_
  refine reaches_exit_kg_subAtom noiseEBlk2bSubAtom rfl hlink2b (stopOff := 0x90) (endOff := 0x523c) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb_3 ∗ KyberKeyGenLoadedCtx pl ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_kg_keccak2_1f (cap := remCap) hk (sigma ++ [4#8]) (sigma ++ [5#8])
    (hpl.veneerAt_none (off := 0x523c)) hsp3 hsp16 hrem hlen4 hlen5
    (kg_sp_off_len_bound hsp_bnd 0x61d0 33) (kg_sp_off_len_bound hsp_bnd 0x61f1 33)
    hx0_3 hx1_3 hx2_3 hx3_3 hx4_3 (kg_call_bl_of_region noiseERegionBytes_eq)
    (hcont := fun rb_5 hcs5 => ?_)
  have hsp5 : rb_5.sp = sp := hcs5.sp_eq.trans hsp3
  have hfp5 : rb_5.x29 = sp + 0x63a0#64 := hcs5.x29_eq.trans (hfp3.trans hfp2)
  have hx19_5 : rb_5.x19 = pl.atomAddr zetaAtom.id := hcs5.x19_eq.trans (hx19_3.trans hx19_2)
  have hx20_5 : rb_5.x20 = 33#64 := hcs5.x20_eq.trans hx20_3
  have hx21_5 : rb_5.x21 = sp + 0x6212#64 := hcs5.x21_eq.trans hx21_3
  have hx22_5 : rb_5.x22 = sp + 0x6233#64 := hcs5.x22_eq.trans hx22_3
  have hx23_5 : rb_5.x23 = sp + 0x0950#64 := hcs5.x23_eq.trans (hx23_3.trans hx23_2)
  refine reaches_forget_at (addr := sp + 0x5bd0#64) (n := 32)
    (keccakSlicePairBytes_length (sp + 0x61d0#64) 33 (sp + 0x61f1#64) 33) ?_
  -- 4. `noiseEBlk3` + Call 3 (`keccak2<136, 0x1f>` on `sigma ‖ [6]`, `sigma ‖ [7]`)
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb_5 ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  refine reaches_enter_kg_subAtom noiseEBlk3SubAtom rfl noiseEBlk3_eq fun pl3 hlink3 => ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded noiseEBlk3SubAtom pl3 ∗ regsOwn rb_5 ∗ ptsToUninit (sp + 0x5bd0#64) 32 ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_blk3 hsp5 hsp16 hx20_5 hx21_5 hx22_5
    fun rb_6 hsp6 hfp6 hx19_6 hx23_6 hx0_6 hx1_6 hx2_6 hx3_6 hx4_6 hx21_6 => ?_
  refine reaches_exit_kg_subAtom noiseEBlk3SubAtom rfl hlink3 (stopOff := 0x38) (endOff := 0x5278) ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb_6 ∗ KyberKeyGenLoadedCtx pl ∗ _)
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_kg_keccak2_1f (cap := remCap) hk (sigma ++ [6#8]) (sigma ++ [7#8])
    (hpl.veneerAt_none (off := 0x5278)) hsp6 hsp16 hrem hlen6 hlen7
    (kg_sp_off_len_bound hsp_bnd 0x6212 33) (kg_sp_off_len_bound hsp_bnd 0x6233 33)
    hx0_6 hx1_6 hx2_6 hx3_6 hx4_6 (kg_call_bl_of_region noiseERegionBytes_eq)
    (hcont := fun rbK hcsK => ?_)
  -- 5. Demote `sigma`, descriptor, & 4 inputs; merge uninit ranges; hand off to `hcont`
  refine reaches_forget_at (addr := sp + 0x5210#64) (n := 32) hsig ?_
  refine reaches_forget_at (addr := sp + 0x5bd0#64) (n := 32)
    (keccakSlicePairBytes_length (sp + 0x6212#64) 33 (sp + 0x6233#64) 33) ?_
  refine reaches_forget_at (addr := sp + 0x61d0#64) (n := 33) hlen4 ?_
  refine reaches_forget_at (addr := sp + 0x61f1#64) (n := 33) hlen5 ?_
  refine reaches_forget_at (addr := sp + 0x6212#64) (n := 33) hlen6 ?_
  refine reaches_forget_at (addr := sp + 0x6233#64) (n := 33) hlen7 ?_
  have hm51d0 :
      (ptsToUninit (sp + 0x51d0#64) 0x0040 ∗ ptsToUninit (sp + 0x5210#64) 32 ∗
       ptsToUninit (sp + 0x5230#64) 0x0020) = ptsToUninit (sp + 0x51d0#64) 0x0080 := by
    rw [kg_uninit_split_at sp 0x51d0 0x0040 0x0040, kg_uninit_split_at sp 0x5210 32 0x0020]
  have hm5bb0 :
      (ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗ ptsToUninit (sp + 0x5bd0#64) 32 ∗
       ptsToUninit (sp + 0x5bf0#64) 0x05e0 ∗ ptsToUninit (sp + 0x61d0#64) 33 ∗
       ptsToUninit (sp + 0x61f1#64) 33 ∗ ptsToUninit (sp + 0x6212#64) 33 ∗
       ptsToUninit (sp + 0x6233#64) 33 ∗ ptsToUninit (sp + 0x6254#64) 0x010c) =
      ptsToUninit (sp + 0x5bb0#64) 0x07b0 := by
    rw [kg_uninit_split_at sp 0x5bb0 0x0020 0x0790, kg_uninit_split_at sp 0x5bd0 32 0x0770,
        kg_uninit_split_at sp 0x5bf0 0x05e0 0x0190, kg_uninit_split_at sp 0x61d0 33 0x016f,
        kg_uninit_split_at sp 0x61f1 33 0x014e, kg_uninit_split_at sp 0x6212 33 0x012d,
        kg_uninit_split_at sp 0x6233 33 0x010c]
  change Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgNoiseEPostKeccakOff) _ _
  refine reaches_drop_kg_code
    (hcont rbK (hcsK.sp_eq.trans hsp6) (hcsK.x29_eq.trans (hfp6.trans hfp5))
      (hcsK.x19_eq.trans (hx19_6.trans hx19_5)) (hcsK.x21_eq.trans hx21_6)
      (hcsK.x23_eq.trans (hx23_6.trans hx23_5)))
    (by unfold kgNoiseE4Bufs; dsimp only; rw [hsig32]; sep_rw [hm51d0]; sep_rw [hm5bb0]; sep_frame)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEKeccak
