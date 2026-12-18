/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros

/-!
# `e1[0..3]` & `e2` AdvSIMD `cbd2` Proofs for `neon::kyber_encapsulate` (`KyberEncapsCbdE0`)

Exports `encCbd2CstSlots` (`[spF + 0x850 .. 0x9b0)`), the 4-iteration `e1[0..3]` `cbd2` loop
`step_enc_e1_cbd2_loop` (`+0x599c .. +0x6044`), and the `e2` `cbd2` + 32-vector spill
`step_enc_e2_cbd2_and_spill` (`+0x60c0 .. +0x67ec`) via `AutoCbdEngine` + `AutoCbdMacros`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Entails MachineRegs Reaches SepProp ptsTo ptsToUninit regsOwn subPState)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (polyVecSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (
  step_subAtom_lift_regs ptsTo_split128_64)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  fin2_cases fin4_cases pass_hNext uninit_split_off
  cbdE1PartARegs cbdE2PartARegs
  cbdUninit8 cbdUninit32 ptsToUninit_eq_cbdUninit8 ptsToUninit_eq_cbdUninit32
  cbdHalfSlots cbdPoly32Slots cbdPairsUninit cbdPairsPts
  cbdHalves_eq_poly32Slots cbdPoly32Slots_eq_polyVecSlots
  cbdPairsUninit_eq_ptsToUninit cbdPairsPts_eq_polyVecSlots
  cbd2CstSlotsEnc cbd2CstSlotsEnc_to_uninit cbdScratch25Uninit ptsToUninit_eq_cbdScratch25)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros (
  cbdBs64Slots cbdBs64Slots_eq_ptsTo cbd_e1_loop4_generic)

/-! ## 1. Spilled `cbd2` `.rodata` Constants (`[sp + 0x850 .. 0x9b0)`) -/

@[expose] def encCbd2CstSlots (sp : BitVec 64) : SepProp := cbd2CstSlotsEnc sp 0x850

theorem encCbd2CstSlots_to_uninit (sp : BitVec 64) :
    encCbd2CstSlots sp ⊢ |==> ptsToUninit (sp + 0x850#64) 0x160 :=
  cbd2CstSlotsEnc_to_uninit sp 0x850

/-! ## 2. Fast Slice, Uninit-Materialization & Pair-Slot Helpers -/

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

private def encCbdEWin : List (BitVec 8) :=
  slice_atom_bytes% kyberEncapsNeonAtom 0x599c 0x0e50

private theorem encCbdEWin_eq :
    encCbdEWin = (kyberEncapsNeonAtom.bytes.drop 0x599c).take 0x0e50 :=
  fast_slice_eq rfl rfl

private theorem win_subslice_eq {sub : List (BitVec 8)} {off len : Nat}
    (hbnd : off + len ≤ 0x0e50)
    (hwin : sub = (encCbdEWin.drop off).take len) :
    sub = (kyberEncapsNeonAtom.bytes.drop (0x599c + off)).take len := by
  rw [hwin, encCbdEWin_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega)]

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

private theorem cbdUninit8_eq_uninit16N (sp : BitVec 64) (off : Nat) :
    cbdUninit8 sp off = uninit16N sp off 8 := by
  dsimp only [cbdUninit8, uninit16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]

private theorem cbdUninit32_eq_uninit16N (sp : BitVec 64) (off : Nat) :
    cbdUninit32 sp off = uninit16N sp off 32 := by
  dsimp only [cbdUninit32, uninit16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]

private theorem reaches_cbdScratch25_to_vecs {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {off : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (f1 f2 : Nat → BitVec 128),
      Reaches onExit pc
        (vec16N sp off f1 17 ∗ vec16N sp (off + 0x150) f2 4 ∗
          ptsToUninit (sp + BitVec.ofNat 64 (off + 0x110)) 32 ∗
          ptsToUninit (sp + BitVec.ofNat 64 (off + 0x130)) 32 ∗ P) post) :
    Reaches onExit pc (cbdScratch25Uninit sp off ∗ P) post := by
  have heq : cbdScratch25Uninit sp off =
      (uninit16N sp off 17 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (off + 0x110)) 32 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (off + 0x130)) 32 ∗
        uninit16N sp (off + 0x150) 4) := by
    dsimp only [cbdScratch25Uninit, uninit16N]
    simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, AtomSep.sepConj_assoc]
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

private def cbdPairsUninitAt (dst : BitVec 64) : SepProp :=
  ptsToUninit dst 32 ∗ ptsToUninit (dst + 0x20#64) 32 ∗ ptsToUninit (dst + 0x40#64) 32 ∗ ptsToUninit (dst + 0x60#64) 32 ∗
  ptsToUninit (dst + 0x80#64) 32 ∗ ptsToUninit (dst + 0xa0#64) 32 ∗ ptsToUninit (dst + 0xc0#64) 32 ∗ ptsToUninit (dst + 0xe0#64) 32 ∗
  ptsToUninit (dst + 0x100#64) 32 ∗ ptsToUninit (dst + 0x120#64) 32 ∗ ptsToUninit (dst + 0x140#64) 32 ∗ ptsToUninit (dst + 0x160#64) 32 ∗
  ptsToUninit (dst + 0x180#64) 32 ∗ ptsToUninit (dst + 0x1a0#64) 32 ∗ ptsToUninit (dst + 0x1c0#64) 32 ∗ ptsToUninit (dst + 0x1e0#64) 32

private def cbdPairsPtsAt (dst : BitVec 64) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo dst .full (leBytes128 (vecs ⟨0, by decide⟩) ++ leBytes128 (vecs ⟨1, by decide⟩)) ∗ ptsTo (dst + 0x20#64) .full (leBytes128 (vecs ⟨2, by decide⟩) ++ leBytes128 (vecs ⟨3, by decide⟩)) ∗
  ptsTo (dst + 0x40#64) .full (leBytes128 (vecs ⟨4, by decide⟩) ++ leBytes128 (vecs ⟨5, by decide⟩)) ∗ ptsTo (dst + 0x60#64) .full (leBytes128 (vecs ⟨6, by decide⟩) ++ leBytes128 (vecs ⟨7, by decide⟩)) ∗
  ptsTo (dst + 0x80#64) .full (leBytes128 (vecs ⟨8, by decide⟩) ++ leBytes128 (vecs ⟨9, by decide⟩)) ∗ ptsTo (dst + 0xa0#64) .full (leBytes128 (vecs ⟨10, by decide⟩) ++ leBytes128 (vecs ⟨11, by decide⟩)) ∗
  ptsTo (dst + 0xc0#64) .full (leBytes128 (vecs ⟨12, by decide⟩) ++ leBytes128 (vecs ⟨13, by decide⟩)) ∗ ptsTo (dst + 0xe0#64) .full (leBytes128 (vecs ⟨14, by decide⟩) ++ leBytes128 (vecs ⟨15, by decide⟩)) ∗
  ptsTo (dst + 0x100#64) .full (leBytes128 (vecs ⟨16, by decide⟩) ++ leBytes128 (vecs ⟨17, by decide⟩)) ∗ ptsTo (dst + 0x120#64) .full (leBytes128 (vecs ⟨18, by decide⟩) ++ leBytes128 (vecs ⟨19, by decide⟩)) ∗
  ptsTo (dst + 0x140#64) .full (leBytes128 (vecs ⟨20, by decide⟩) ++ leBytes128 (vecs ⟨21, by decide⟩)) ∗ ptsTo (dst + 0x160#64) .full (leBytes128 (vecs ⟨22, by decide⟩) ++ leBytes128 (vecs ⟨23, by decide⟩)) ∗
  ptsTo (dst + 0x180#64) .full (leBytes128 (vecs ⟨24, by decide⟩) ++ leBytes128 (vecs ⟨25, by decide⟩)) ∗ ptsTo (dst + 0x1a0#64) .full (leBytes128 (vecs ⟨26, by decide⟩) ++ leBytes128 (vecs ⟨27, by decide⟩)) ∗
  ptsTo (dst + 0x1c0#64) .full (leBytes128 (vecs ⟨28, by decide⟩) ++ leBytes128 (vecs ⟨29, by decide⟩)) ∗ ptsTo (dst + 0x1e0#64) .full (leBytes128 (vecs ⟨30, by decide⟩) ++ leBytes128 (vecs ⟨31, by decide⟩))

private theorem cbdPairsUninitAt_eq (sp : BitVec 64) (off : Nat) :
    cbdPairsUninitAt (sp + BitVec.ofNat 64 off) = cbdPairsUninit sp off := by
  dsimp only [cbdPairsUninitAt, cbdPairsUninit]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]

private theorem cbdPairsPtsAt_eq (sp : BitVec 64) (off : Nat) (vecs : Fin 32 → BitVec 128) :
    cbdPairsPtsAt (sp + BitVec.ofNat 64 off) vecs = cbdPairsPts sp off vecs := by
  dsimp only [cbdPairsPtsAt, cbdPairsPts]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]

/-! ## 3. `e1[0..3]` 4-Iteration AdvSIMD `cbd2` Loop (`+0x599c .. +0x6044`, Sub-Atom `5100`) -/

@[expose] def encE1CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberEncapsNeonAtom 0x599c 0x06a8

@[expose] def encE1CbdSubAtom : CodeAtom := subAtom 5100 encE1CbdBytes

private theorem encE1CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encE1CbdSubAtom
        (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x599c#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x599c) (len := 0x06a8)
    (win_subslice_eq (off := 0) (len := 0x06a8) (by decide) (fast_slice_eq rfl rfl))
    (by decide) (by decide) (by decide)
    (by rw [kyberEncapsNeonAtom_bytes_len]; decide) (by decide +kernel)

private def encE1CopyBodyBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberEncapsNeonAtom 0x5f74 0x00cc

private def encE1CopyBodySubAtom : CodeAtom := subAtom 5104 encE1CopyBodyBytes

private theorem encE1CopyBodySub_loaded (plSub : LinkPlacement) :
    CodeAtomLoaded encE1CbdSubAtom plSub ⊢
      CodeAtomLoaded encE1CopyBodySubAtom
        (shiftPl plSub (plSub.atomAddr encE1CbdSubAtom.id + 0x05d8#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x00cc)
    (fast_slice_eq rfl rfl) (by decide) (by decide) (by decide)
    (by rw [show encE1CbdSubAtom.bytes.length = 0x06a8 from by
        change encE1CbdBytes.length = 0x06a8
        rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl]; decide) (by decide)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_enc_e1_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr12 : rb0.x12 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x01b4#64)
        (CodeAtomLoaded encE1CbdSubAtom plSub ∗
          regsOwn (cbdE1PartARegs rb0 rbS (curPtr + 0x40#64)
            (sp + BitVec.ofNat 64 0x7f0) (sp + BitVec.ofNat 64 0x7d0) bs64) ∗
          cbd2CstSlotsEnc sp 0x850 ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsEnc sp 0x850 ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x12 := curPtr } := by cases rb0; simp_all
  dsimp only [encE1CbdSubAtom]; rw [hrb]; dsimp only [cbd2CstSlotsEnc, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x01b4
  bupd_match_state [cbd2CstSlotsEnc] (fun rbS =>
    CodeAtomLoaded (subAtom 5100 encE1CbdBytes) plSub ∗
      regsOwn (cbdE1PartARegs rb0 rbS (curPtr + 0x40#64)
        (sp + BitVec.ofNat 64 0x7f0) (sp + BitVec.ofNat 64 0x7d0) bs64) ∗
      cbd2CstSlotsEnc sp 0x850 ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdE1PartARegs; rw [hrsp]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_enc_e1_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp stagPtr x11In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr21 : rb0.x21 = stagPtr) (hr11 : rb0.x11 = x11In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x05d0#64)
        (CodeAtomLoaded encE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := x11In + 0x100#64, x12 := nextPtr,
            x13 := stagPtr + x11In, x14 := sp + BitVec.ofNat 64 0x7f0,
            pstate := subPState (x11In + 0x100#64) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
          cbdHalfPairsPts (stagPtr + x11In) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn (cbdE1PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x7f0) (sp + BitVec.ofNat 64 0x7d0) bs64) ∗
        cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
        cbdHalfPairsUninit (stagPtr + x11In) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x21 := stagPtr, x11 := x11In } := by cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdScratch25_to_vecs (sp := sp) (off := 0x6c0) fun f1 f2 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded encE1CbdSubAtom plSub ∗
      regsOwn (cbdE1PartARegs rb0 rbSA nextPtr
        (sp + BitVec.ofNat 64 0x7f0) (sp + BitVec.ofNat 64 0x7d0) bs64) ∗
      cbd2CstSlotsEnc sp 0x850 ∗ vec16N sp 0x6c0 f1 17 ∗ vec16N sp (0x6c0 + 0x150) f2 4 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x6c0 + 0x110)) 32 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x6c0 + 0x130)) 32 ∗
      cbdHalfPairsUninit (stagPtr + x11In) ∗ R) ?_
  dsimp only [encE1CbdSubAtom]; unfold cbdE1PartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsEnc, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x05d0
  bupd_match_state [cbd2CstSlotsEnc, cbdScratch25Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded (subAtom 5100 encE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x11 := x11In + 0x100#64, x12 := nextPtr,
        x13 := stagPtr + x11In, x14 := sp + BitVec.ofNat 64 0x7f0,
        pstate := subPState (x11In + 0x100#64) 0x200#64,
        fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
      cbdHalfPairsPts (stagPtr + x11In) (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_enc_e1_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr21 : rb0.x21 = sp + BitVec.ofNat 64 0x3250)
    (hr11 : rb0.x11 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05d4#64)
        (CodeAtomLoaded encE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x12 := nextPtr,
            x13 := sp + BitVec.ofNat 64 (0x3250 + 0x100 * half.val),
            x14 := sp + BitVec.ofNat 64 0x7f0,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
          cbdHalfSlots sp (0x3250 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn (cbdE1PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x7f0) (sp + BitVec.ofNat 64 0x7d0) bs64) ∗
        cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
        cbdHalfSlots sp (0x3250 + 0x100 * half.val) initH ∗ R) post := by
  have hdst : (sp + BitVec.ofNat 64 0x3250) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x3250 + 0x100 * half.val) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x3250 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_enc_e1_partB_core rb0 rbSA bs64 hsp hrsp hr21 hr11 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x3250 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hNext ⊢
    dsimp only [encE1CbdSubAtom]
    sym_branch hbr
    dsimp only [encE1CbdSubAtom, Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

private theorem step_enc_e1_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr21 : rb0.x21 = sp + BitVec.ofNat 64 0x3250)
    (hr11 : rb0.x11 = BitVec.ofNat 64 (0x100 * half.val)) (hr12 : rb0.x12 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05d4#64)
        (CodeAtomLoaded encE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x12 := curPtr + 0x40#64,
            x13 := sp + BitVec.ofNat 64 (0x3250 + 0x100 * half.val),
            x14 := sp + BitVec.ofNat 64 0x7f0,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
          cbdHalfSlots sp (0x3250 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
        cbdHalfSlots sp (0x3250 + 0x100 * half.val) initH ∗
        ptsTo curPtr .full bs64 ∗ R) post := by
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (step_enc_e1_partA rb0 hsp hrsp hr12 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
        (step_enc_e1_partB half rb0 rbSA bs64 initH hsp hrsp hr21 hr11 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

set_option maxHeartbeats 600000 in
set_option maxRecDepth 500000 in
private theorem step_enc_e1_copy_body {onExit : ProcessOutcome → Prop} {plBody : LinkPlacement}
    {sp dstPtr x9In x10In : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr11 : rb0.x11 = dstPtr) (hr9 : rb0.x9 = x9In) (hr10 : rb0.x10 = x10In)
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (plBody.atomAddr encE1CopyBodySubAtom.id + 0x00cc#64)
        (CodeAtomLoaded encE1CopyBodySubAtom plBody ∗
          regsOwn { rb0 with
            x8 := x10In, x9 := x9In + 0x80#64, x11 := dstPtr,
            pstate := subPState x10In 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
          cbdUninit32 sp 0x3250 ∗ cbdPairsPtsAt dstPtr vecs ∗ R) post) :
    Reaches onExit (plBody.atomAddr encE1CopyBodySubAtom.id)
      (CodeAtomLoaded encE1CopyBodySubAtom plBody ∗
        regsOwn rb0 ∗ cbdPoly32Slots sp 0x3250 vecs ∗ cbdPairsUninitAt dstPtr ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x11 := dstPtr, x9 := x9In, x10 := x10In } := by cases rb0; simp_all
  dsimp only [encE1CopyBodySubAtom]; rw [hrb]
  dsimp only [cbdPoly32Slots, cbdPairsUninitAt, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x00cc
  bupd_match_state [cbdUninit32, cbdPairsPtsAt] (fun rbC =>
    CodeAtomLoaded (subAtom 5104 encE1CopyBodyBytes) plBody ∗
      regsOwn { rb0 with
        x8 := x10In, x9 := x9In + 0x80#64, x11 := dstPtr,
        pstate := subPState x10In 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      cbdUninit32 sp 0x3250 ∗ cbdPairsPtsAt dstPtr vecs ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_enc_e1_copy {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (iter : Fin 4) {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x68c0)
    (hr8 : rb0.x8 = BitVec.ofNat 64 iter.val)
    (hr9 : rb0.x9 = sp + BitVec.ofNat 64 (0x70e0 + 0x80 * iter.val))
    (hr10 : rb0.x10 = BitVec.ofNat 64 (iter.val + 1))
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (if iter.val < 3 then plSub.atomAddr encE1CbdSubAtom.id
                      else plSub.atomAddr encE1CbdSubAtom.id + 0x06a8#64)
        (CodeAtomLoaded encE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (iter.val + 1),
            x9 := sp + BitVec.ofNat 64 (0x70e0 + 0x80 * (iter.val + 1)),
            x11 := sp + BitVec.ofNat 64 (0x68c0 + 0x200 * iter.val),
            pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) 4#64,
            fpsr := rbC.fpsr, simd := rbC.simd } ∗
          cbdUninit32 sp 0x3250 ∗ cbdPairsPts sp (0x68c0 + 0x200 * iter.val) vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbdPoly32Slots sp 0x3250 vecs ∗
        cbdPairsUninit sp (0x68c0 + 0x200 * iter.val) ∗ R) post := by
  have hsh : (sp + BitVec.ofNat 64 0x68c0) + (BitVec.ofNat 64 iter.val <<< 9) =
      sp + BitVec.ofNat 64 (0x68c0 + 0x200 * iter.val) := by
    rcases fin4_cases iter with h | h | h | h <;> subst h <;> rw [BitVec.add_assoc] <;> rfl
  have hrb1 : rb0 = { rb0 with x19 := sp + BitVec.ofNat 64 0x68c0, x8 := BitVec.ofNat 64 iter.val } := by
    cases rb0; simp_all
  dsimp only [encE1CbdSubAtom]; rw [hrb1]
  sym_step
  have hrb1' :
      ({ rb0 with
        x19 := sp + BitVec.ofNat 64 0x68c0, x8 := BitVec.ofNat 64 iter.val,
        x11 := (sp + BitVec.ofNat 64 0x68c0) + (BitVec.ofNat 64 iter.val <<< 9) } : MachineRegs) =
      { rb0 with x11 := sp + BitVec.ofNat 64 (0x68c0 + 0x200 * iter.val) } := by
    rw [hsh]; cases rb0; simp_all
  rw [hrb1']
  have h9add : (sp + BitVec.ofNat 64 (0x70e0 + 0x80 * iter.val)) + 0x80#64 =
      sp + BitVec.ofNat 64 (0x70e0 + 0x80 * (iter.val + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show 0x70e0 + 0x80 * iter.val + 0x80 = 0x70e0 + 0x80 * (iter.val + 1) by omega]
  rw [← cbdPairsUninitAt_eq sp (0x68c0 + 0x200 * iter.val)]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded encE1CbdSubAtom plSub ∗
      (regsOwn { rb0 with x11 := sp + BitVec.ofNat 64 (0x68c0 + 0x200 * iter.val) } ∗
        cbdPoly32Slots sp 0x3250 vecs ∗
        cbdPairsUninitAt (sp + BitVec.ofNat 64 (0x68c0 + 0x200 * iter.val))) ∗ R) ?_
  refine step_subAtom_lift_regs (len := 0x00cc)
    (ExitPre := fun rbC =>
      regsOwn { rb0 with
        x8 := BitVec.ofNat 64 (iter.val + 1),
        x9 := sp + BitVec.ofNat 64 (0x70e0 + 0x80 * (iter.val + 1)),
        x11 := sp + BitVec.ofNat 64 (0x68c0 + 0x200 * iter.val),
        pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) 4#64,
        fpsr := rbC.fpsr, simd := rbC.simd } ∗
      cbdUninit32 sp 0x3250 ∗ cbdPairsPtsAt (sp + BitVec.ofNat 64 (0x68c0 + 0x200 * iter.val)) vecs)
    (encE1CopyBodySub_loaded plSub) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbC => ?_
  · refine Reaches.mono_pre (by sep_perm)
      (step_enc_e1_copy_body { rb0 with x11 := sp + BitVec.ofNat 64 (0x68c0 + 0x200 * iter.val) }
        vecs hsp hrsp rfl hr9 hr10 fun rbC => ?_)
    rw [h9add]; exact Reaches.mono_pre (by sep_perm) (hDone rbC)
  · rw [cbdPairsPtsAt_eq sp (0x68c0 + 0x200 * iter.val) vecs]
    rcases fin4_cases iter with h | h | h | h <;> subst h
    all_goals
      dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
        BitVec.ofNat_eq_ofNat] at hNext ⊢
      sym_branch hbr; try simp only [BitVec.add_zero]
      dsimp only [encE1CbdSubAtom, Nat.reduceLT, ↓reduceIte, BitVec.ofNat_eq_ofNat] at hNext ⊢
      refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
      subst hr; sep_perm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_enc_e1_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hr21 : rb0.x21 = sp + BitVec.ofNat 64 0x3250) (hr9 : rb0.x9 = inPtr)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id + 0x0090#64)
        (CodeAtomLoaded encE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
            pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x3250 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x3250 + 0x100) (fun _ => 0#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE1CbdSubAtom.id)
      (CodeAtomLoaded encE1CbdSubAtom plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp 0x3250 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x21 := sp + BitVec.ofNat 64 0x3250, x9 := inPtr } := by
    cases rb0; simp_all
  rw [cbdUninit32_eq_uninit16N]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N fun f => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded encE1CbdSubAtom plSub ∗ regsOwn rb0 ∗ vec16N sp 0x3250 f 32 ∗ R) ?_
  dsimp only [encE1CbdSubAtom]; rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x0090
  bupd_match_state [cbdHalfSlots] (fun rbH =>
    CodeAtomLoaded (subAtom 5100 encE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x3250 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x3250 + 0x100) (fun _ => 0#128) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [encE1CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

section SubCombineE1
attribute [local irreducible]
  cbd2CstSlotsEnc cbdScratch25Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  cbdPairsUninit cbdPairsPts polyVecSlots hwCbd2OutVec neonCbd2Poly16 PolyVec128

mk_cbd_e1_comb step_enc_e1_body step_enc_e1_iter
  step_enc_e1_zero step_enc_e1_half step_enc_e1_copy
  encE1CbdSubAtom cbd2CstSlotsEnc 0x850 cbdScratch25Uninit 0x6c0
  0x3250 0x68c0 0x70e0 0x7f0 x21 4 3

/-- Full 4-iteration `e1[0..3]` `cbd2` loop (`kyberEncapsNeonAtom +0x599c .. +0x6044`). -/
theorem step_enc_e1_cbd2_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf4 prf5 prf6 prf7 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x70e0#64)
    (hr19 : rb0.x19 = sp + 0x68c0#64) (hr21 : rb0.x21 = sp + 0x3250#64)
    (hp4 : prf4.length = 128) (hp5 : prf5.length = 128)
    (hp6 : prf6.length = 128) (hp7 : prf7.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      PolyBounded16 2 (neonCbd2Poly16 prf4) →
      PolyRepresents (neonCbd2Poly16 prf4) (samplePolyCbd2 prf4) →
      PolyBounded16 2 (neonCbd2Poly16 prf5) →
      PolyRepresents (neonCbd2Poly16 prf5) (samplePolyCbd2 prf5) →
      PolyBounded16 2 (neonCbd2Poly16 prf6) →
      PolyRepresents (neonCbd2Poly16 prf6) (samplePolyCbd2 prf6) →
      PolyBounded16 2 (neonCbd2Poly16 prf7) →
      PolyRepresents (neonCbd2Poly16 prf7) (samplePolyCbd2 prf7) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6044#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗
          regsOwn { rb0 with
            x8 := 4#64, x9 := sp + 0x72e0#64, x10 := 4#64, x11 := sp + 0x6ec0#64,
            x12 := sp + 0x72e0#64, x13 := sp + 0x3350#64, x14 := sp + 0x7f0#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          encCbd2CstSlots sp ∗ ptsToUninit (sp + 0x6c0#64) 0x190 ∗
          ptsToUninit (sp + 0x3250#64) 0x200 ∗
          polyVecSlots (sp + 0x68c0#64) .full (neonCbd2Poly16 prf4) ∗
          polyVecSlots (sp + 0x6ac0#64) .full (neonCbd2Poly16 prf5) ∗
          polyVecSlots (sp + 0x6cc0#64) .full (neonCbd2Poly16 prf6) ∗
          polyVecSlots (sp + 0x6ec0#64) .full (neonCbd2Poly16 prf7) ∗
          ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
          ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x599c#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗
        regsOwn rb0 ∗ encCbd2CstSlots sp ∗ ptsToUninit (sp + 0x6c0#64) 0x190 ∗
        ptsToUninit (sp + 0x3250#64) 0x200 ∗
        ptsToUninit (sp + 0x68c0#64) 0x200 ∗ ptsToUninit (sp + 0x6ac0#64) 0x200 ∗
        ptsToUninit (sp + 0x6cc0#64) 0x200 ∗ ptsToUninit (sp + 0x6ec0#64) 0x200 ∗
        ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
        ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7 ∗ R) post := by
  have ⟨hb4, hr4⟩ := neonCbd2Poly16_spec hp4; have ⟨hb5, hr5⟩ := neonCbd2Poly16_spec hp5
  have ⟨hb6, hr6⟩ := neonCbd2Poly16_spec hp6; have ⟨hb7, hr7⟩ := neonCbd2Poly16_spec hp7
  rw [ptsToUninit_eq_cbdScratch25 sp 0x6c0, ptsToUninit_eq_cbdUninit32 sp 0x3250,
      cbdPairsUninit_eq_ptsToUninit sp 0x68c0, cbdPairsUninit_eq_ptsToUninit sp 0x6ac0,
      cbdPairsUninit_eq_ptsToUninit sp 0x6cc0, cbdPairsUninit_eq_ptsToUninit sp 0x6ec0]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberEncapsNeonAtom pl ∗
      (regsOwn rb0 ∗ encCbd2CstSlots sp ∗ cbdScratch25Uninit sp 0x6c0 ∗ cbdUninit32 sp 0x3250 ∗
        cbdPairsUninit sp 0x68c0 ∗ cbdPairsUninit sp 0x6ac0 ∗
        cbdPairsUninit sp 0x6cc0 ∗ cbdPairsUninit sp 0x6ec0 ∗
        ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
        ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7) ∗ R) ?_
  refine step_subAtom_lift_regs (len := 0x06a8)
    (ExitPre := fun rbS' =>
      regsOwn { rb0 with
        x8 := 4#64, x9 := sp + 0x72e0#64, x10 := 4#64, x11 := sp + 0x6ec0#64,
        x12 := sp + 0x72e0#64, x13 := sp + 0x3350#64, x14 := sp + 0x7f0#64,
        pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
      encCbd2CstSlots sp ∗ cbdScratch25Uninit sp 0x6c0 ∗ cbdUninit32 sp 0x3250 ∗
      cbdPairsPts sp 0x68c0 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
      cbdPairsPts sp 0x6ac0 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
      cbdPairsPts sp 0x6cc0 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
      cbdPairsPts sp 0x6ec0 (PolyVec128 (neonCbd2Poly16 prf7)) ∗
      ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
      ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7)
    (encE1CbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbS' => ?_
  · refine Reaches.mono_pre (by dsimp only [encE1CbdSubAtom, encCbd2CstSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
      (cbd_e1_loop4_generic (code := encE1CbdSubAtom) (stagOff := 0x3250) (dstBase := 0x68c0)
        (prfBase := 0x70e0) (x13A := 0x7f0) (Cst := cbd2CstSlotsEnc sp 0x850)
        (Scratch := cbdScratch25Uninit sp 0x6c0) rb0 hp4 hp5 hp6 hp7
        (fun iter rb bs Rf hsp' h19' _ h21' h8' h9' hbs' =>
          step_enc_e1_iter iter rb hsp (hsp'.trans hrsp) (h19'.trans hr19) (h21'.trans hr21) h8' h9' hbs')
        hr8 hr9 fun rbS' => Reaches.mono_pre (by dsimp only [encE1CbdSubAtom, encCbd2CstSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm) (hDone rbS'))
  · rw [cbdPairsPts_eq_polyVecSlots sp 0x68c0, cbdPairsPts_eq_polyVecSlots sp 0x6ac0,
        cbdPairsPts_eq_polyVecSlots sp 0x6cc0, cbdPairsPts_eq_polyVecSlots sp 0x6ec0,
        ← ptsToUninit_eq_cbdScratch25 sp 0x6c0, ← ptsToUninit_eq_cbdUninit32 sp 0x3250]
    exact Reaches.mono_pre (by sep_perm) (hNext rbS' hb4 hr4 hb5 hr5 hb6 hr6 hb7 hr7)

end SubCombineE1

/-! ## 4. `e2` AdvSIMD `cbd2` & 32-Vector Spill (`+0x60c0 .. +0x67ec`, Sub-Atoms `5101`, `5102`, `5103`) -/

@[expose] def encE2CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberEncapsNeonAtom 0x60c0 0x072c

@[expose] def encE2CbdSubAtom : CodeAtom := subAtom 5101 encE2CbdBytes

private def encE2BodyBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberEncapsNeonAtom 0x60c0 0x0614

private def encE2BodySubAtom : CodeAtom := subAtom 5102 encE2BodyBytes

private theorem encE2BodySub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encE2BodySubAtom
        (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x60c0#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x60c0) (len := 0x0614)
    (win_subslice_eq (off := 0x0724) (len := 0x0614) (by decide) (fast_slice_eq rfl rfl))
    (by decide) (by decide) (by decide)
    (by rw [kyberEncapsNeonAtom_bytes_len]; decide) (by decide +kernel)

private def encE2SpillBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberEncapsNeonAtom 0x66d4 0x0118

private def encE2SpillSubAtom : CodeAtom := subAtom 5103 encE2SpillBytes

private theorem encE2SpillSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded encE2SpillSubAtom
        (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x66d4#64)) :=
  codeAtomLoaded_subslice_noRelocs (start := 0x66d4) (len := 0x0118)
    (win_subslice_eq (off := 0x0d38) (len := 0x0118) (by decide) (fast_slice_eq rfl rfl))
    (by decide) (by decide) (by decide)
    (by rw [kyberEncapsNeonAtom_bytes_len]; decide) (by decide +kernel)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_enc_e2_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr9 : rb0.x9 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr encE2BodySubAtom.id + 0x01f4#64)
        (CodeAtomLoaded encE2BodySubAtom plSub ∗
          regsOwn (cbdE2PartARegs rb0 rbS (curPtr + 0x40#64)
            (sp + BitVec.ofNat 64 0x7f0) (sp + BitVec.ofNat 64 0x7d0) bs64) ∗
          cbd2CstSlotsEnc sp 0x850 ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE2BodySubAtom.id + 0x00d0#64)
      (CodeAtomLoaded encE2BodySubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsEnc sp 0x850 ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x9 := curPtr } := by cases rb0; simp_all
  dsimp only [encE2BodySubAtom]; rw [hrb]; dsimp only [cbd2CstSlotsEnc, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x01f4
  bupd_match_state [cbd2CstSlotsEnc] (fun rbS =>
    CodeAtomLoaded (subAtom 5102 encE2BodyBytes) plSub ∗
      regsOwn (cbdE2PartARegs rb0 rbS (curPtr + 0x40#64)
        (sp + BitVec.ofNat 64 0x7f0) (sp + BitVec.ofNat 64 0x7d0) bs64) ∗
      cbd2CstSlotsEnc sp 0x850 ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdE2PartARegs; rw [hrsp]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_enc_e2_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp stagPtr x8In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = stagPtr) (hr8 : rb0.x8 = x8In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr encE2BodySubAtom.id + 0x0610#64)
        (CodeAtomLoaded encE2BodySubAtom plSub ∗
          regsOwn { rb0 with
            x8 := x8In + 0x100#64, x9 := nextPtr,
            x10 := stagPtr + x8In, x11 := sp + BitVec.ofNat 64 0x7f0,
            pstate := subPState (x8In + 0x100#64) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
          cbdHalfPairsPts (stagPtr + x8In) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE2BodySubAtom.id + 0x01f4#64)
      (CodeAtomLoaded encE2BodySubAtom plSub ∗
        regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x7f0) (sp + BitVec.ofNat 64 0x7d0) bs64) ∗
        cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
        cbdHalfPairsUninit (stagPtr + x8In) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x19 := stagPtr, x8 := x8In } := by cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdScratch25_to_vecs (sp := sp) (off := 0x6c0) fun f1 f2 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded encE2BodySubAtom plSub ∗
      regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
        (sp + BitVec.ofNat 64 0x7f0) (sp + BitVec.ofNat 64 0x7d0) bs64) ∗
      cbd2CstSlotsEnc sp 0x850 ∗ vec16N sp 0x6c0 f1 17 ∗ vec16N sp (0x6c0 + 0x150) f2 4 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x6c0 + 0x110)) 32 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x6c0 + 0x130)) 32 ∗
      cbdHalfPairsUninit (stagPtr + x8In) ∗ R) ?_
  dsimp only [encE2BodySubAtom]; unfold cbdE2PartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsEnc, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x0610
  bupd_match_state [cbd2CstSlotsEnc, cbdScratch25Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded (subAtom 5102 encE2BodyBytes) plSub ∗
      regsOwn { rb0 with
        x8 := x8In + 0x100#64, x9 := nextPtr,
        x10 := stagPtr + x8In, x11 := sp + BitVec.ofNat 64 0x7f0,
        pstate := subPState (x8In + 0x100#64) 0x200#64,
        fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
      cbdHalfPairsPts (stagPtr + x8In) (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_enc_e2_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x3250)
    (hr8 : rb0.x8 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr encE2BodySubAtom.id + if half.val = 0 then 0x00d0#64 else 0x0614#64)
        (CodeAtomLoaded encE2BodySubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x9 := nextPtr,
            x10 := sp + BitVec.ofNat 64 (0x3250 + 0x100 * half.val),
            x11 := sp + BitVec.ofNat 64 0x7f0,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
          cbdHalfSlots sp (0x3250 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE2BodySubAtom.id + 0x01f4#64)
      (CodeAtomLoaded encE2BodySubAtom plSub ∗
        regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x7f0) (sp + BitVec.ofNat 64 0x7d0) bs64) ∗
        cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
        cbdHalfSlots sp (0x3250 + 0x100 * half.val) initH ∗ R) post := by
  have hdst : (sp + BitVec.ofNat 64 0x3250) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x3250 + 0x100 * half.val) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x3250 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_enc_e2_partB_core rb0 rbSA bs64 hsp hrsp hr19 hr8 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x3250 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hNext ⊢
    dsimp only [encE2BodySubAtom]
    sym_branch hbr
    dsimp only [encE2BodySubAtom, Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

private theorem step_enc_e2_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x3250)
    (hr8 : rb0.x8 = BitVec.ofNat 64 (0x100 * half.val)) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr encE2BodySubAtom.id + if half.val = 0 then 0x00d0#64 else 0x0614#64)
        (CodeAtomLoaded encE2BodySubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x9 := curPtr + 0x40#64,
            x10 := sp + BitVec.ofNat 64 (0x3250 + 0x100 * half.val),
            x11 := sp + BitVec.ofNat 64 0x7f0,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
          cbdHalfSlots sp (0x3250 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE2BodySubAtom.id + 0x00d0#64)
      (CodeAtomLoaded encE2BodySubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
        cbdHalfSlots sp (0x3250 + 0x100 * half.val) initH ∗
        ptsTo curPtr .full bs64 ∗ R) post := by
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (step_enc_e2_partA rb0 hsp hrsp hr9 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
        (step_enc_e2_partB half rb0 rbSA bs64 initH hsp hrsp hr19 hr8 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_enc_e2_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prfE2 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x3250) (hp : prfE2.length = 128)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr encE2BodySubAtom.id + 0x00d0#64)
        (CodeAtomLoaded encE2BodySubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 0#64, x9 := sp + BitVec.ofNat 64 0x8010,
            pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x3250 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x3250 + 0x100) (fun _ => 0#128) ∗
          ptsTo (sp + BitVec.ofNat 64 0x8010) .full (prfE2.take 64) ∗
          ptsTo (sp + BitVec.ofNat 64 (0x8010 + 0x40)) .full (prfE2.drop 64) ∗
          ptsTo (sp + BitVec.ofNat 64 0x70e0) .full prfE2 ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE2BodySubAtom.id)
      (CodeAtomLoaded encE2BodySubAtom plSub ∗ regsOwn rb0 ∗
        cbdUninit32 sp 0x3250 ∗ cbdUninit8 sp 0x8010 ∗
        ptsTo (sp + BitVec.ofNat 64 0x70e0) .full prfE2 ∗ R) post := by
  have ht64 : (prfE2.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (prfE2.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + BitVec.ofNat 64 0x3250 } := by cases rb0; simp_all
  rw [cbdUninit32_eq_uninit16N, cbdUninit8_eq_uninit16N]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninit16N_to_vec16N (off := 0x3250) (n := 32) fun f32 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16N_to_vec16N (off := 0x8010) (n := 8) fun f8 => ?_))
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded encE2BodySubAtom plSub ∗ regsOwn rb0 ∗
      vec16N sp 0x3250 f32 32 ∗ vec16N sp 0x8010 f8 8 ∗
      ptsTo (sp + BitVec.ofNat 64 0x70e0) .full prfE2 ∗ R) ?_
  dsimp only [encE2BodySubAtom]
  rw [ptsTo_split128_64 (sp + BitVec.ofNat 64 0x70e0) .full hp,
      show (sp + BitVec.ofNat 64 0x70e0) + 0x40#64 = sp + BitVec.ofNat 64 (0x70e0 + 0x40) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      ← cbdBs64Slots_eq_ptsTo sp 0x70e0 ht64, ← cbdBs64Slots_eq_ptsTo sp (0x70e0 + 0x40) hd64, hrb]
  unfold cbdBs64Slots
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x00d0
  bupd_match_state [cbdHalfSlots, cbdBs64Slots] (fun rbH =>
    CodeAtomLoaded (subAtom 5102 encE2BodyBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 0#64, x9 := sp + BitVec.ofNat 64 0x8010,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x3250 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x3250 + 0x100) (fun _ => 0#128) ∗
      cbdBs64Slots sp 0x8010 (prfE2.take 64) ∗
      cbdBs64Slots sp (0x8010 + 0x40) (prfE2.drop 64) ∗
      cbdBs64Slots sp 0x70e0 (prfE2.take 64) ∗
      cbdBs64Slots sp (0x70e0 + 0x40) (prfE2.drop 64) ∗ R)
  rotate_right 1
  · rw [cbdBs64Slots_eq_ptsTo sp 0x8010 ht64, cbdBs64Slots_eq_ptsTo sp (0x8010 + 0x40) hd64,
        cbdBs64Slots_eq_ptsTo sp 0x70e0 ht64, cbdBs64Slots_eq_ptsTo sp (0x70e0 + 0x40) hd64]
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [encE2BodySubAtom]
    rw [ptsTo_split128_64 (sp + BitVec.ofNat 64 0x70e0) .full hp,
        show (sp + BitVec.ofNat 64 0x70e0) + 0x40#64 = sp + BitVec.ofNat 64 (0x70e0 + 0x40) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    sep_perm
  close_bupd_eqs

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_enc_e2_spill_lo {onExit : ProcessOutcome → Prop} {plSp : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (fDst : Nat → BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSp.atomAddr encE2SpillSubAtom.id + 0x0098#64)
        (CodeAtomLoaded encE2SpillSubAtom plSp ∗
          regsOwn { rb0 with
            x0 := sp + 0x70e0#64, x1 := 0#64, x2 := 0x800#64, x21 := sp + 0x70e0#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          vec16N sp 0x5d0 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
          uninit16N sp 0x3250 16 ∗ R) post) :
    Reaches onExit (plSp.atomAddr encE2SpillSubAtom.id)
      (CodeAtomLoaded encE2SpillSubAtom plSp ∗
        regsOwn rb0 ∗ vec16N sp 0x5d0 fDst 16 ∗
        vec16N sp 0x3250 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp } := by cases rb0; simp_all
  dsimp only [encE2SpillSubAtom]; rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, Nat.reduceMod, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x0098
  bupd_match_state [vec16N, uninit16N] (fun rbSp =>
    CodeAtomLoaded (subAtom 5103 encE2SpillBytes) plSp ∗
      regsOwn { rb0 with
        x0 := sp + 0x70e0#64, x1 := 0#64, x2 := 0x800#64, x21 := sp + 0x70e0#64,
        pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      vec16N sp 0x5d0 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
      uninit16N sp 0x3250 16 ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [encE2SpillSubAtom]; exact Entails.refl _
  close_bupd_eqs

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_enc_e2_spill_hi {onExit : ProcessOutcome → Prop} {plSp : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (fDst : Nat → BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSp.atomAddr encE2SpillSubAtom.id + 0x0118#64)
        (CodeAtomLoaded encE2SpillSubAtom plSp ∗
          regsOwn { rb0 with pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          vec16N sp 0x6d0 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
          uninit16N sp 0x3350 16 ∗ R) post) :
    Reaches onExit (plSp.atomAddr encE2SpillSubAtom.id + 0x0098#64)
      (CodeAtomLoaded encE2SpillSubAtom plSp ∗
        regsOwn rb0 ∗ vec16N sp 0x6d0 fDst 16 ∗
        vec16N sp 0x3350 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp } := by cases rb0; simp_all
  dsimp only [encE2SpillSubAtom]; rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, Nat.reduceMod, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x0118
  bupd_match_state [vec16N, uninit16N] (fun rbSp =>
    CodeAtomLoaded (subAtom 5103 encE2SpillBytes) plSp ∗
      regsOwn { rb0 with pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      vec16N sp 0x6d0 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
      uninit16N sp 0x3350 16 ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [encE2SpillSubAtom]; exact Entails.refl _
  close_bupd_eqs

private theorem step_enc_e2_spill_sub {onExit : ProcessOutcome → Prop} {plSp : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSp.atomAddr encE2SpillSubAtom.id + 0x0118#64)
        (CodeAtomLoaded encE2SpillSubAtom plSp ∗
          regsOwn { rb0 with
            x0 := sp + 0x70e0#64, x1 := 0#64, x2 := 0x800#64, x21 := sp + 0x70e0#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          cbdPoly32Slots sp 0x5d0 vecs ∗ cbdUninit32 sp 0x3250 ∗ R) post) :
    Reaches onExit (plSp.atomAddr encE2SpillSubAtom.id)
      (CodeAtomLoaded encE2SpillSubAtom plSp ∗
        regsOwn rb0 ∗ cbdUninit32 sp 0x5d0 ∗ cbdPoly32Slots sp 0x3250 vecs ∗ R) post := by
  have hu5d0 : cbdUninit32 sp 0x5d0 = (uninit16N sp 0x5d0 16 ∗ uninit16N sp 0x6d0 16) := by
    dsimp only [cbdUninit32, uninit16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, AtomSep.sepConj_assoc]
  have hp32 : cbdPoly32Slots sp 0x3250 vecs =
      (vec16N sp 0x3250 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
        vec16N sp 0x3350 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 16) := by
    dsimp only [cbdPoly32Slots, vec16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod, AtomSep.sepConj_assoc]
  have hd32 : (vec16N sp 0x5d0 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
        vec16N sp 0x6d0 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 16) = cbdPoly32Slots sp 0x5d0 vecs := by
    dsimp only [cbdPoly32Slots, vec16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod, AtomSep.sepConj_assoc]
  have hu32 : (uninit16N sp 0x3250 16 ∗ uninit16N sp 0x3350 16) = cbdUninit32 sp 0x3250 := by
    dsimp only [cbdUninit32, uninit16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, AtomSep.sepConj_assoc]
  rw [hu5d0, hp32]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninit16N_to_vec16N (off := 0x5d0) (n := 16) fun fLo =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16N_to_vec16N (off := 0x6d0) (n := 16) fun fHi => ?_))
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_enc_e2_spill_lo rb0 vecs fLo hsp hrsp fun rbMid => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_enc_e2_spill_hi { rb0 with
        x0 := sp + 0x70e0#64, x1 := 0#64, x2 := 0x800#64, x21 := sp + 0x70e0#64,
        pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd }
      vecs fHi hsp hrsp fun rbSp => ?_)
  refine Reaches.mono_pre ?_ (hNext rbSp)
  rw [← hd32, ← hu32]; sep_perm

section SubCombineE2
attribute [local irreducible]
  cbd2CstSlotsEnc cbdScratch25Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32 cbdUninit8 polyVecSlots
  hwCbd2OutVec neonCbd2Poly16 PolyVec128

private theorem step_enc_e2_cbd2_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prfE2 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x3250) (hp : prfE2.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr encE2BodySubAtom.id + 0x0614#64)
        (CodeAtomLoaded encE2BodySubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 0x200#64, x9 := sp + BitVec.ofNat 64 (0x8010 + 0x80),
            x10 := sp + BitVec.ofNat 64 (0x3250 + 0x100), x11 := sp + BitVec.ofNat 64 0x7f0,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
          cbdPoly32Slots sp 0x3250 (PolyVec128 (neonCbd2Poly16 prfE2)) ∗
          ptsTo (sp + BitVec.ofNat 64 0x8010) .full prfE2 ∗
          ptsTo (sp + BitVec.ofNat 64 0x70e0) .full prfE2 ∗ R) post) :
    Reaches onExit (plSub.atomAddr encE2BodySubAtom.id)
      (CodeAtomLoaded encE2BodySubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsEnc sp 0x850 ∗ cbdScratch25Uninit sp 0x6c0 ∗
        cbdUninit32 sp 0x3250 ∗ cbdUninit8 sp 0x8010 ∗
        ptsTo (sp + BitVec.ofNat 64 0x70e0) .full prfE2 ∗ R) post := by
  have ht64 : (prfE2.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (prfE2.drop 64).length = 64 := by rw [List.length_drop]; omega
  have ha0 : (sp + BitVec.ofNat 64 0x8010) + 0x40#64 = sp + BitVec.ofNat 64 (0x8010 + 0x40) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha1 : (sp + BitVec.ofNat 64 (0x8010 + 0x40)) + 0x40#64 = sp + BitVec.ofNat 64 (0x8010 + 0x80) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (step_enc_e2_zero rb0 hsp hrsp hr19 hp fun rbH => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_frame; exact AtomSep.Entails.refl _)
    (step_enc_e2_half ⟨0, by decide⟩
      ({ rb0 with x8 := 0#64, x9 := sp + BitVec.ofNat 64 0x8010,
                  pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd })
      (fun _ => 0#128) hsp hrsp hr19 rfl rfl ht64 fun rbSB0 => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd]; rw [ha0]; sep_frame; exact AtomSep.Entails.refl _)
    (step_enc_e2_half ⟨1, by decide⟩
      ({ rb0 with x8 := 0x100#64, x9 := sp + BitVec.ofNat 64 (0x8010 + 0x40),
                  x10 := sp + BitVec.ofNat 64 0x3250, x11 := sp + BitVec.ofNat 64 0x7f0,
                  pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
      (fun _ => 0#128) hsp hrsp hr19 rfl rfl hd64 fun rbSB1 => ?_)
  refine Reaches.mono_pre ?_ (hNext { rbSB1 with pstate := subPState 0x200#64 0x200#64 })
  dsimp only [Nat.reduceMul, Nat.reduceAdd]
  rw [ha1, ← cbdHalves_eq_poly32Slots sp 0x3250,
      ptsTo_split128_64 (sp + BitVec.ofNat 64 0x8010) .full hp, ha0]
  sep_perm

/-- Steps `kyberEncapsNeonAtom` `+0x60c0 .. +0x67ec`: samples `e2` via NEON `cbd2` from `prf8` at
    `sp + 0x70e0` and spills all 32 vectors of `e2` to `[sp + 0x5d0 .. 0x7d0)`. -/
theorem step_enc_e2_cbd2_and_spill {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf8 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x3250#64)
    (hp8 : prf8.length = 128)
    (hNext : ∀ rbOut : MachineRegs,
      PolyBounded16 2 (neonCbd2Poly16 prf8) →
      PolyRepresents (neonCbd2Poly16 prf8) (samplePolyCbd2 prf8) →
      rbOut.sp = sp → rbOut.x0 = sp + 0x70e0#64 → rbOut.x1 = 0#64 → rbOut.x2 = 0x800#64 →
      rbOut.x20 = rb0.x20 → rbOut.x21 = sp + 0x70e0#64 → rbOut.x29 = rb0.x29 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x67ec#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rbOut ∗
          polyVecSlots (sp + 0x5d0#64) .full (neonCbd2Poly16 prf8) ∗
          ptsToUninit (sp + 0x7d0#64) 0x80 ∗ encCbd2CstSlots sp ∗
          ptsToUninit (sp + 0x3250#64) 0x200 ∗
          ptsTo (sp + 0x70e0#64) .full prf8 ∗ ptsTo (sp + 0x8010#64) .full prf8 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x60c0#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb0 ∗
        ptsToUninit (sp + 0x5d0#64) 0x280 ∗ encCbd2CstSlots sp ∗
        ptsToUninit (sp + 0x3250#64) 0x200 ∗
        ptsTo (sp + 0x70e0#64) .full prf8 ∗ ptsToUninit (sp + 0x8010#64) 0x80 ∗ R) post := by
  have ⟨hb8, hr8⟩ := neonCbd2Poly16_spec hp8
  have h5d0_pre : ptsToUninit (sp + 0x5d0#64) 0x280 =
      (ptsToUninit (sp + 0x5d0#64) 0xf0 ∗ cbdScratch25Uninit sp 0x6c0) := by
    rw [show (0x280 : Nat) = 0xf0 + 0x190 from rfl, uninit_split_off sp 0x5d0 0xf0 0x190,
        ptsToUninit_eq_cbdScratch25 sp 0x6c0]
  have h5d0_mid : (ptsToUninit (sp + 0x5d0#64) 0xf0 ∗ cbdScratch25Uninit sp 0x6c0) =
      (cbdUninit32 sp 0x5d0 ∗ ptsToUninit (sp + 0x7d0#64) 0x80) := by
    rw [← h5d0_pre, show (0x280 : Nat) = 0x200 + 0x80 from rfl,
        uninit_split_off sp 0x5d0 0x200 0x80, ptsToUninit_eq_cbdUninit32 sp 0x5d0]
  rw [h5d0_pre, ptsToUninit_eq_cbdUninit32 sp 0x3250, ptsToUninit_eq_cbdUninit8 sp 0x8010]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberEncapsNeonAtom pl ∗
      (regsOwn rb0 ∗ encCbd2CstSlots sp ∗ cbdScratch25Uninit sp 0x6c0 ∗
        cbdUninit32 sp 0x3250 ∗ cbdUninit8 sp 0x8010 ∗ ptsTo (sp + 0x70e0#64) .full prf8) ∗
      (ptsToUninit (sp + 0x5d0#64) 0xf0 ∗ R)) ?_
  refine step_subAtom_lift_regs (len := 0x0614)
    (ExitPre := fun rbMid =>
      regsOwn { rb0 with
        x8 := 0x200#64, x9 := sp + 0x8090#64, x10 := sp + 0x3350#64, x11 := sp + 0x7f0#64,
        pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd } ∗
      encCbd2CstSlots sp ∗ cbdScratch25Uninit sp 0x6c0 ∗
      cbdPoly32Slots sp 0x3250 (PolyVec128 (neonCbd2Poly16 prf8)) ∗
      ptsTo (sp + 0x8010#64) .full prf8 ∗ ptsTo (sp + 0x70e0#64) .full prf8)
    (encE2BodySub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbMid => ?_
  · refine Reaches.mono_pre (by dsimp only [encE2BodySubAtom, encCbd2CstSlots]; sep_perm)
      (@step_enc_e2_cbd2_sub _ _ rb0 _ _ R' _ hsp hrsp hr19 hp8 fun rbMid =>
        Reaches.mono_pre (by dsimp only [encE2BodySubAtom, encCbd2CstSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
          (hDone rbMid))
  · let rbMid' : MachineRegs := { rb0 with
      x8 := 0x200#64, x9 := sp + 0x8090#64, x10 := sp + 0x3350#64, x11 := sp + 0x7f0#64,
      pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd }
    refine Reaches.mono_pre (by
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (sp + 0x5d0#64) 0xf0 ∗ cbdScratch25Uninit sp 0x6c0) ∗ _) ?_
      rw [h5d0_mid]; sep_perm : _ ⊢
      CodeAtomLoaded kyberEncapsNeonAtom pl ∗
        (regsOwn rbMid' ∗ cbdUninit32 sp 0x5d0 ∗
          cbdPoly32Slots sp 0x3250 (PolyVec128 (neonCbd2Poly16 prf8))) ∗
        (ptsToUninit (sp + 0x7d0#64) 0x80 ∗ encCbd2CstSlots sp ∗
          ptsTo (sp + 0x8010#64) .full prf8 ∗ ptsTo (sp + 0x70e0#64) .full prf8 ∗ R)) ?_
    refine step_subAtom_lift_regs (len := 0x0118)
      (ExitPre := fun rbSp =>
        regsOwn { rbMid' with
          x0 := sp + 0x70e0#64, x1 := 0#64, x2 := 0x800#64, x21 := sp + 0x70e0#64,
          pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
        cbdPoly32Slots sp 0x5d0 (PolyVec128 (neonCbd2Poly16 prf8)) ∗ cbdUninit32 sp 0x3250)
      (encE2SpillSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbSp => ?_
    · exact Reaches.mono_pre (by sep_perm)
        (step_enc_e2_spill_sub rbMid' (PolyVec128 (neonCbd2Poly16 prf8)) hsp hrsp fun rbSp =>
          Reaches.mono_pre (by sep_perm) (hDone rbSp))
    · dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat, rbMid']
      rw [cbdPoly32Slots_eq_polyVecSlots sp 0x5d0, ← ptsToUninit_eq_cbdUninit32 sp 0x3250]
      let rbOut : MachineRegs := { rb0 with
        x0 := sp + 0x70e0#64, x1 := 0#64, x2 := 0x800#64,
        x8 := 0x200#64, x9 := sp + 0x8090#64, x10 := sp + 0x3350#64, x11 := sp + 0x7f0#64,
        x21 := sp + 0x70e0#64,
        pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd }
      exact Reaches.mono_pre (by sep_perm) (hNext rbOut hb8 hr8 hrsp rfl rfl rfl rfl rfl rfl)

end SubCombineE2

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0
