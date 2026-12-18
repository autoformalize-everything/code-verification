/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd

/-!
# Single-Iteration `rHat` AdvSIMD `cbd2` (`+0x4154 .. +0x4748`) for `neon::kyber_encapsulate` (`KyberEncapsCbdR0`)

Verifies `kyberEncapsNeonAtom` `+0x4154 .. +0x4748` (Sub-Atom `5120`) via `AutoCbdEngine`,
preserving all hoisted `EncBinomConsts` GPRs (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR0

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Entails MachineRegs Reaches SepProp ptsTo ptsToUninit regsOwn subPState)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
)
open CryptoGames.MLKEM (bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (poly16Bytes bytesToPoly16_poly16Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (step_subAtom_lift_regs)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0 (encCbd2CstSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  fin2_cases pass_hNext polyBounded16_2_to_3 samplePolyCbd2_size
  cbdHalfSlots cbdPoly32Slots cbdUninit32 ptsToUninit_eq_cbdUninit32
  cbdPoly32Slots_eq_ptsTo_poly16 cbd2CstSlotsEnc cbdScratch25Uninit ptsToUninit_eq_cbdScratch25
  cbd_two_halves_generic
)

@[expose] def encRhatCbdBytes : List (BitVec 8) :=
  kyber_slice_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
    0x4154 0x05f4

@[expose] def encRhatCbdSubAtom : CodeAtom := subAtom 5120 encRhatCbdBytes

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

private theorem encRhatCbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encRhatCbdSubAtom
        (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x4154#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x4154) (len := 0x05f4)
    (fast_slice_eq rfl rfl) (by decide) (by decide) (by decide)
    (by rw [kyberEncapsNeonAtom_bytes_len]; decide) (by decide +kernel)

private theorem reaches_uninit16_to_vec {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ v : BitVec 128, Reaches onExit pc (ptsTo addr .full (leBytes128 v) ∗ P) post) :
    Reaches onExit pc (ptsToUninit addr 16 ∗ P) post :=
  AtomSep.Reaches.materialize_uninit addr 16 fun bs hbs => by
    have hle : leBytes128 (word128OfBytesLE bs 0) = bs := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
          List.take_of_length_le (Nat.le_of_eq hbs)]
    simpa only [hle] using h (word128OfBytesLE bs 0)

private def uninit16N (sp : BitVec 64) (off : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 => ptsToUninit (sp + BitVec.ofNat 64 off) 16 ∗ uninit16N sp (off + 16) n

private def vec16N (sp : BitVec 64) (off : Nat) (f : Nat → BitVec 128) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 => ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (f 0)) ∗
             vec16N sp (off + 16) (fun k => f (k + 1)) n

private theorem reaches_uninit16N_to_vec16N {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {off n : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ f : Nat → BitVec 128, Reaches onExit pc (vec16N sp off f n ∗ P) post) :
    Reaches onExit pc (uninit16N sp off n ∗ P) post := by
  induction n generalizing off P with
  | zero => exact h (fun _ => 0#128)
  | succ m ih =>
    dsimp only [uninit16N]
    refine Reaches.mono_pre (by rw [AtomSep.sepConj_assoc]; exact Entails.refl _)
      (reaches_uninit16_to_vec fun v =>
        Reaches.mono_pre (by sep_perm)
          (ih (off := off + 16) (P := ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 v) ∗ P) fun f =>
            Reaches.mono_pre (by dsimp only [vec16N]; sep_perm)
              (h (fun k => match k with | 0 => v | k' + 1 => f k'))))

private theorem cbdUninit32_eq_uninit16N (sp : BitVec 64) (off : Nat) :
    cbdUninit32 sp off = uninit16N sp off 32 := by
  dsimp only [cbdUninit32, uninit16N]
  simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]

private theorem reaches_cbdScratch25_to_vecs {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {off : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (f1 f2 : Nat → BitVec 128),
      Reaches onExit pc
        (vec16N sp off f1 17 ∗
          vec16N sp (off + 0x150) f2 4 ∗
          ptsToUninit (sp + BitVec.ofNat 64 (off + 0x110)) 32 ∗
          ptsToUninit (sp + BitVec.ofNat 64 (off + 0x130)) 32 ∗ P) post) :
    Reaches onExit pc (cbdScratch25Uninit sp off ∗ P) post := by
  have heq : cbdScratch25Uninit sp off =
      (uninit16N sp off 17 ∗
        uninit16N sp (off + 0x150) 4 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (off + 0x110)) 32 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (off + 0x130)) 32) := by
    dsimp only [cbdScratch25Uninit, uninit16N]
    simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
    sep_perm
  rw [heq]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninit16N_to_vec16N (off := off) (n := 17) fun f1 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16N_to_vec16N (off := off + 0x150) (n := 4) fun f2 =>
          Reaches.mono_pre (by sep_perm) (h f1 f2)))

private def cbdHalfPairsUninit (dst : BitVec 64) : SepProp :=
  ptsToUninit dst 32 ∗ ptsToUninit (dst + 0x20#64) 32 ∗ ptsToUninit (dst + 0x40#64) 32 ∗ ptsToUninit (dst + 0x60#64) 32 ∗
  ptsToUninit (dst + 0x80#64) 32 ∗ ptsToUninit (dst + 0xa0#64) 32 ∗ ptsToUninit (dst + 0xc0#64) 32 ∗ ptsToUninit (dst + 0xe0#64) 32

private def cbdHalfPairsPts (dst : BitVec 64) (f : Fin 16 → BitVec 128) : SepProp :=
  ptsTo dst .full (leBytes128 (f ⟨0, by decide⟩) ++ leBytes128 (f ⟨1, by decide⟩)) ∗ ptsTo (dst + 0x20#64) .full (leBytes128 (f ⟨2, by decide⟩) ++ leBytes128 (f ⟨3, by decide⟩)) ∗
  ptsTo (dst + 0x40#64) .full (leBytes128 (f ⟨4, by decide⟩) ++ leBytes128 (f ⟨5, by decide⟩)) ∗ ptsTo (dst + 0x60#64) .full (leBytes128 (f ⟨6, by decide⟩) ++ leBytes128 (f ⟨7, by decide⟩)) ∗
  ptsTo (dst + 0x80#64) .full (leBytes128 (f ⟨8, by decide⟩) ++ leBytes128 (f ⟨9, by decide⟩)) ∗ ptsTo (dst + 0xa0#64) .full (leBytes128 (f ⟨10, by decide⟩) ++ leBytes128 (f ⟨11, by decide⟩)) ∗
  ptsTo (dst + 0xc0#64) .full (leBytes128 (f ⟨12, by decide⟩) ++ leBytes128 (f ⟨13, by decide⟩)) ∗ ptsTo (dst + 0xe0#64) .full (leBytes128 (f ⟨14, by decide⟩) ++ leBytes128 (f ⟨15, by decide⟩))

private theorem ptsTo_pair16_eq (base : BitVec 64) (u v : BitVec 128) :
    ptsTo base .full (leBytes128 u ++ leBytes128 v) =
      (ptsTo base .full (leBytes128 u) ∗ ptsTo (base + 0x10#64) .full (leBytes128 v)) := by
  rw [AtomSep.ptsTo_append (by simp), AtomSep.length_leBytes128]

private theorem cbdHalfPairsPts_eq_cbdHalfSlots (sp : BitVec 64) (off : Nat) (f : Fin 16 → BitVec 128) :
    cbdHalfPairsPts (sp + BitVec.ofNat 64 off) f = cbdHalfSlots sp off f := by
  dsimp only [cbdHalfPairsPts, cbdHalfSlots]
  simp only [ptsTo_pair16_eq, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero, AtomSep.sepConj_assoc]

private theorem bupd_ptsTo32_cons {addr : BitVec 64} {u v : BitVec 128} {P Q : SepProp}
    (h : P ⊢ |==> Q) :
    (ptsTo addr .full (leBytes128 u ++ leBytes128 v) ∗ P) ⊢ |==> (ptsToUninit addr 32 ∗ Q) := by
  have h1 : ptsTo addr .full (leBytes128 u ++ leBytes128 v) ⊢ |==> ptsToUninit addr 32 := by
    simpa [List.length_append, AtomSep.length_leBytes128] using
      AtomSep.ptsTo_uninit_of_full addr (leBytes128 u ++ leBytes128 v)
  exact AtomSep.Entails.trans (AtomSep.sepConj_mono h1 h) (AtomSep.bupd_sepConj _ _)

private theorem cbdHalfSlots_to_pairsUninit (sp : BitVec 64) (off : Nat) (f : Fin 16 → BitVec 128) :
    cbdHalfSlots sp off f ⊢ |==> cbdHalfPairsUninit (sp + BitVec.ofNat 64 off) := by
  rw [← cbdHalfPairsPts_eq_cbdHalfSlots sp off f]
  dsimp only [cbdHalfPairsPts, cbdHalfPairsUninit]
  repeat refine bupd_ptsTo32_cons ?_
  simpa [List.length_append, AtomSep.length_leBytes128] using
    AtomSep.ptsTo_uninit_of_full ((sp + BitVec.ofNat 64 off) + 0xe0#64)
      (leBytes128 (f ⟨14, by decide⟩) ++ leBytes128 (f ⟨15, by decide⟩))

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_enc_rhat_half_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp dstPtr x0In curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8120#64) (hr19 : rb0.x19 = dstPtr)
    (hr0 : rb0.x0 = x0In) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr encRhatCbdSubAtom.id + 0x05f0#64)
        (CodeAtomLoaded encRhatCbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := x0In + 0x100#64,
            x2 := dstPtr + x0In,
            x9 := curPtr + 0x40#64,
            pstate := subPState (x0In + 0x100#64) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
          cbdHalfPairsPts (dstPtr + x0In) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr .full bs64 ∗ ptsToUninit (sp + 0x80d8#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr encRhatCbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded encRhatCbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
        cbdHalfPairsUninit (dstPtr + x0In) ∗ ptsTo curPtr .full bs64 ∗
        ptsToUninit (sp + 0x80d8#64) 8 ∗ R) post := by
  have hrb : rb0 = { rb0 with
      sp := sp, x29 := sp + 0x8120#64, x19 := dstPtr, x0 := x0In, x9 := curPtr } := by
    cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdScratch25_to_vecs (sp := sp) (off := 0x6c0) fun f1 f2 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded encRhatCbdSubAtom plSub ∗ regsOwn rb0 ∗ cbd2CstSlotsEnc sp 0x850 ∗
      vec16N sp 0x6c0 f1 17 ∗ vec16N sp (0x6c0 + 0x150) f2 4 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x6c0 + 0x110)) 32 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x6c0 + 0x130)) 32 ∗
      cbdHalfPairsUninit (dstPtr + x0In) ∗ ptsTo curPtr .full bs64 ∗
      ptsToUninit (sp + 0x80d8#64) 8 ∗ R) ?_
  dsimp only [encRhatCbdSubAtom]; rw [hrb]
  dsimp only [cbd2CstSlotsEnc, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x05f0
  bupd_match_state [cbd2CstSlotsEnc, cbdScratch25Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded (subAtom 5120 encRhatCbdBytes) plSub ∗
      regsOwn { rb0 with
        x0 := x0In + 0x100#64, x2 := dstPtr + x0In, x9 := curPtr + 0x40#64,
        pstate := subPState (x0In + 0x100#64) 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
      cbdHalfPairsPts (dstPtr + x0In) (hwCbd2OutVec bs64) ∗
      ptsTo curPtr .full bs64 ∗ ptsToUninit (sp + 0x80d8#64) 8 ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_enc_rhat_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8120#64) (hr19 : rb0.x19 = sp + 0x3250#64)
    (hr0 : rb0.x0 = BitVec.ofNat 64 (0x100 * half.val)) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr encRhatCbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05f4#64)
        (CodeAtomLoaded encRhatCbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x2 := sp + BitVec.ofNat 64 (0x3250 + 0x100 * half.val),
            x9 := curPtr + 0x40#64,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
          cbdHalfSlots sp (0x3250 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr .full bs64 ∗ ptsToUninit (sp + 0x80d8#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr encRhatCbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded encRhatCbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
        cbdHalfSlots sp (0x3250 + 0x100 * half.val) initH ∗ ptsTo curPtr .full bs64 ∗
        ptsToUninit (sp + 0x80d8#64) 8 ∗ R) post := by
  have hdst : (sp + 0x3250#64) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x3250 + 0x100 * half.val) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x3250 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_enc_rhat_half_core rb0 hsp hrsp hr29 hr19 hr0 hr9 hbs64 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x3250 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hNext ⊢
    dsimp only [encRhatCbdSubAtom]
    sym_branch hbr
    dsimp only [encRhatCbdSubAtom, Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

section SubCombineR
attribute [local irreducible]
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  cbd2CstSlotsEnc cbdScratch25Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  samplePolyCbd2 neonCbd2Poly16

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_enc_rhat_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8120#64)
    (hr19 : rb0.x19 = sp + 0x3250#64) (hr1 : rb0.x1 = inPtr)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr encRhatCbdSubAtom.id + 0x0090#64)
        (CodeAtomLoaded encRhatCbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64,
            pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x3250 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x3250 + 0x100) (fun _ => 0#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encRhatCbdSubAtom.id)
      (CodeAtomLoaded encRhatCbdSubAtom plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp 0x3250 ∗ R) post := by
  have hrb : rb0 = { rb0 with
      sp := sp, x29 := sp + 0x8120#64, x19 := sp + 0x3250#64, x1 := inPtr } := by
    cases rb0; simp_all
  rw [cbdUninit32_eq_uninit16N]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N fun f => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded encRhatCbdSubAtom plSub ∗ regsOwn rb0 ∗ vec16N sp 0x3250 f 32 ∗ R) ?_
  dsimp only [encRhatCbdSubAtom]; rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x0090
  bupd_match_state [cbdHalfSlots] (fun rbH =>
    CodeAtomLoaded (subAtom 5120 encRhatCbdBytes) plSub ∗
      regsOwn { rb0 with
        x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x3250 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x3250 + 0x100) (fun _ => 0#128) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [encRhatCbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

/-- Full `rHat` `cbd2` block (`kyberEncapsNeonAtom +0x4154 .. +0x4748`), preserving all hoisted
    `EncBinomConsts` GPRs (`x3..x7`, `x8`, `x10..x16`, `x20..x28`, `x30`) and `[sp + 0x6a0 .. 0x6c0)`. -/
theorem step_enc_rhat_cbd2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {bs : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8120#64)
    (hr19 : rb0.x19 = sp + 0x3250#64) (hr1 : rb0.x1 = inPtr)
    (hbs : bs.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      let inBs := poly16Bytes (neonCbd2Poly16 bs)
      inBs.length = 512 →
      (samplePolyCbd2 bs).size = 256 →
      PolyBounded16 3 (bytesToPoly16 inBs) →
      PolyRepresents (bytesToPoly16 inBs) (samplePolyCbd2 bs) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x4748#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗
          regsOwn { rb0 with
            x0 := 0x200#64, x2 := sp + 0x3350#64, x9 := inPtr + 0x80#64,
            x18 := rb0.x17 + 1#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          encCbd2CstSlots sp ∗ ptsToUninit (sp + 0x6c0#64) 0x190 ∗
          ptsTo (sp + 0x3250#64) .full inBs ∗
          ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x80d8#64) 8 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x4154#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗
        regsOwn rb0 ∗ encCbd2CstSlots sp ∗ ptsToUninit (sp + 0x6c0#64) 0x190 ∗
        ptsToUninit (sp + 0x3250#64) 0x200 ∗ ptsTo inPtr .full bs ∗
        ptsToUninit (sp + 0x80d8#64) 8 ∗ R) post := by
  have ⟨hb2, hrep⟩ := neonCbd2Poly16_spec hbs
  have hb3 := polyBounded16_2_to_3 hb2
  have hfsz := samplePolyCbd2_size bs
  have hconv : bytesToPoly16 (poly16Bytes (neonCbd2Poly16 bs)) = neonCbd2Poly16 bs :=
    bytesToPoly16_poly16Bytes hb2.1
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hp80 : (inPtr + 0x40#64) + 0x40#64 = inPtr + 0x80#64 := by rw [BitVec.add_assoc]; rfl
  rw [ptsToUninit_eq_cbdScratch25 sp 0x6c0, ptsToUninit_eq_cbdUninit32 sp 0x3250]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberEncapsNeonAtom pl ∗
      (regsOwn rb0 ∗ encCbd2CstSlots sp ∗ cbdScratch25Uninit sp 0x6c0 ∗
        cbdUninit32 sp 0x3250 ∗ ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x80d8#64) 8) ∗ R) ?_
  refine step_subAtom_lift_regs (len := 0x05f4)
    (ExitPre := fun rbS' =>
      regsOwn { rb0 with
        x0 := 0x200#64, x2 := sp + 0x3350#64, x9 := inPtr + 0x80#64, x18 := rb0.x17 + 1#64,
        pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
      encCbd2CstSlots sp ∗ cbdScratch25Uninit sp 0x6c0 ∗
      cbdPoly32Slots sp 0x3250 (PolyVec128 (neonCbd2Poly16 bs)) ∗
      ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x80d8#64) 8)
    (encRhatCbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbS' => ?_
  · refine Reaches.mono_pre (by dsimp only [encRhatCbdSubAtom, encCbd2CstSlots]; sep_perm)
      (cbd_two_halves_generic (Cst := cbd2CstSlotsEnc sp 0x850) (Scratch := cbdScratch25Uninit sp 0x6c0)
        (Extra := ptsToUninit (sp + 0x80d8#64) 8) (inPtr := inPtr) (R := R')
        (mkInit := fun rbH => { rb0 with
          x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64,
          pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd })
        (mkH0 := fun rb0' => { rb0 with
          x0 := 0x100#64, x2 := sp + 0x3250#64, x9 := inPtr + 0x40#64, x18 := rb0.x17 + 1#64,
          pstate := subPState 0x100#64 0x200#64, fpsr := rb0'.fpsr, simd := rb0'.simd })
        (mkH1 := fun rb1' => { rb0 with
          x0 := 0x200#64, x2 := sp + 0x3350#64, x9 := inPtr + 0x80#64, x18 := rb0.x17 + 1#64,
          pstate := rb1'.pstate, fpsr := rb1'.fpsr, simd := rb1'.simd })
        hbs
        (fun R'' h => step_enc_rhat_zero rb0 hsp hrsp hr29 hr19 hr1 h)
        (fun rbH R'' h => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm)
          (step_enc_rhat_half ⟨0, by decide⟩ (curPtr := inPtr) (R := R'')
            ({ rb0 with x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64,
                        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd })
            (fun _ => 0#128) hsp hrsp hr29 hr19 rfl rfl ht64
            fun r => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm) (h r)))
        (fun rb0' R'' h => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; sep_perm)
          (step_enc_rhat_half ⟨1, by decide⟩ (curPtr := inPtr + 0x40#64) (R := R'')
            ({ rb0 with x0 := 0x100#64, x2 := sp + 0x3250#64, x9 := inPtr + 0x40#64,
                        x18 := rb0.x17 + 1#64, pstate := subPState 0x100#64 0x200#64,
                        fpsr := rb0'.fpsr, simd := rb0'.simd })
            (fun _ => 0#128) hsp hrsp hr29 hr19 rfl rfl hd64
            fun r => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; rw [hp80]; sep_perm)
              (h { r with pstate := subPState 0x200#64 0x200#64 })))
        (fun rb1' => Reaches.mono_pre (by dsimp only [encRhatCbdSubAtom, encCbd2CstSlots]; sep_perm) (hDone rb1')))
  · dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
    rw [cbdPoly32Slots_eq_ptsTo_poly16 sp 0x3250, ← ptsToUninit_eq_cbdScratch25 sp 0x6c0]
    exact Reaches.mono_pre (by sep_perm)
      (hNext rbS' (by simp) hfsz (hconv.symm ▸ hb3) (hconv.symm ▸ hrep))

end SubCombineR

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR0
