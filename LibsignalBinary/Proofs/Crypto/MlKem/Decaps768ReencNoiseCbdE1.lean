/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros

/-!
# ML-KEM-768 Decaps `e1` & `e2` AdvSIMD `cbd2` & Spill Proofs (`Decaps768ReencNoiseCbdE1`)

Proves the 3-iteration `e1[0..2]` `cbd2` loop `step_e1_cbd2_loop` (`+0x8c3c .. +0x92e4`) and
the `e2` `cbd2` + stack-spill contract `step_e2_cbd2_and_spill` (`+0x935c .. +0x9a8c`) in
`mlkem768::incremental::decapsulate_compressed_key` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdE1

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit subPState)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (decapsulateNeonAtom vec32ToBytes vec32SlotsFrom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (decaps_bytes_len cbd2CstSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (
  step_subAtom_lift_regs ptsTo_split128_64)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  fin2_cases fin3_cases pass_hNext uninit_split_off
  cbdE1PartARegs cbdE2PartARegs
  cbdUninit8 cbdUninit22 cbdUninit32 cbdUninit34
  ptsToUninit_eq_cbdUninit8 ptsToUninit_eq_cbdUninit22
  ptsToUninit_eq_cbdUninit32 ptsToUninit_eq_cbdUninit34
  cbdHalfSlots cbdPoly32Slots cbdSpill30Slots cbdPairsUninit cbdPairsPts
  cbdHalves_eq_poly32Slots cbdSpill30Slots_eq_vec32SlotsFrom
  cbdPairsUninit_eq_ptsToUninit cbdPairsPts_eq_ptsTo_vec32
  cbd2CstSlotsDec cbd2CstSlotsDec_to_uninit
  cbdEScratch26Uninit ptsToUninit_eq_cbdEScratch26)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros (
  cbdBs64Slots cbdBs64Slots_eq_ptsTo cbd_e1_loop3_generic)

private theorem cbd2CstSlots_eq_dec (sp : BitVec 64) :
    cbd2CstSlots sp = cbd2CstSlotsDec sp 0x7f0 := rfl

/-! ## 1. Fast Slice, Uninit-Materialization & Pair-Slot Helpers -/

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

private def reencCbdEWin : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x8c3c 0x0e50

private theorem reencCbdEWin_eq :
    reencCbdEWin = (decapsulateNeonAtom.bytes.drop 0x8c3c).take 0x0e50 :=
  fast_slice_eq rfl rfl

private theorem win_subslice_eq {sub : List (BitVec 8)} {off len : Nat}
    (hbnd : off + len ≤ 0x0e50)
    (hwin : sub = (reencCbdEWin.drop off).take len) :
    sub = (decapsulateNeonAtom.bytes.drop (0x8c3c + off)).take len := by
  rw [hwin, reencCbdEWin_eq, List.drop_take, List.drop_drop, List.take_take,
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

private theorem cbdUninit8_eq_uninit16N (sp : BitVec 64) (off : Nat) : cbdUninit8 sp off = uninit16N sp off 8 := by
  dsimp only [cbdUninit8, uninit16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
private theorem cbdUninit32_eq_uninit16N (sp : BitVec 64) (off : Nat) : cbdUninit32 sp off = uninit16N sp off 32 := by
  dsimp only [cbdUninit32, uninit16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
private theorem reaches_cbdEScratch26_to_vecs {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {off : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (f1 f2 : Nat → BitVec 128) (v15 : BitVec 128), Reaches onExit pc
      (vec16N sp off f1 17 ∗ ptsTo (sp + BitVec.ofNat 64 (off + 0x150)) .full (leBytes128 v15) ∗
        vec16N sp (off + 0x170) f2 3 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 0x110)) 32 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (off + 0x130)) 32 ∗ P) post) :
    Reaches onExit pc (cbdEScratch26Uninit sp off ∗ P) post := by
  have heq : cbdEScratch26Uninit sp off = (uninit16N sp off 17 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 0x150)) 16 ∗
      uninit16N sp (off + 0x170) 3 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 0x110)) 32 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (off + 0x130)) 32) := by
    dsimp only [cbdEScratch26Uninit, uninit16N]
    simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, AtomSep.sepConj_assoc]
  rw [heq]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N (off := off) (n := 17) fun f1 =>
    Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + BitVec.ofNat 64 (off + 0x150)) fun v15 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N (off := off + 0x170) (n := 3) fun f2 =>
        Reaches.mono_pre (by sep_perm) (h f1 f2 v15))))
private def cbdHalfPairsUninit (dst : BitVec 64) : SepProp :=
  ptsToUninit dst 32 ∗ ptsToUninit (dst + 0x20#64) 32 ∗ ptsToUninit (dst + 0x40#64) 32 ∗ ptsToUninit (dst + 0x60#64) 32 ∗
  ptsToUninit (dst + 0x80#64) 32 ∗ ptsToUninit (dst + 0xa0#64) 32 ∗ ptsToUninit (dst + 0xc0#64) 32 ∗ ptsToUninit (dst + 0xe0#64) 32
private def cbdHalfPairsPts (dst : BitVec 64) (f : Fin 16 → BitVec 128) : SepProp :=
  ptsTo dst .full (leBytes128 (f ⟨0, by decide⟩) ++ leBytes128 (f ⟨1, by decide⟩)) ∗ ptsTo (dst + 0x20#64) .full (leBytes128 (f ⟨2, by decide⟩) ++ leBytes128 (f ⟨3, by decide⟩)) ∗
  ptsTo (dst + 0x40#64) .full (leBytes128 (f ⟨4, by decide⟩) ++ leBytes128 (f ⟨5, by decide⟩)) ∗ ptsTo (dst + 0x60#64) .full (leBytes128 (f ⟨6, by decide⟩) ++ leBytes128 (f ⟨7, by decide⟩)) ∗
  ptsTo (dst + 0x80#64) .full (leBytes128 (f ⟨8, by decide⟩) ++ leBytes128 (f ⟨9, by decide⟩)) ∗ ptsTo (dst + 0xa0#64) .full (leBytes128 (f ⟨10, by decide⟩) ++ leBytes128 (f ⟨11, by decide⟩)) ∗
  ptsTo (dst + 0xc0#64) .full (leBytes128 (f ⟨12, by decide⟩) ++ leBytes128 (f ⟨13, by decide⟩)) ∗ ptsTo (dst + 0xe0#64) .full (leBytes128 (f ⟨14, by decide⟩) ++ leBytes128 (f ⟨15, by decide⟩))
private theorem ptsTo_pair16_eq (base : BitVec 64) (u v : BitVec 128) :
    ptsTo base .full (leBytes128 u ++ leBytes128 v) = (ptsTo base .full (leBytes128 u) ∗ ptsTo (base + 0x10#64) .full (leBytes128 v)) := by
  rw [AtomSep.ptsTo_append (by simp), AtomSep.length_leBytes128]
private theorem cbdHalfPairsPts_eq_cbdHalfSlots (sp : BitVec 64) (off : Nat) (f : Fin 16 → BitVec 128) :
    cbdHalfPairsPts (sp + BitVec.ofNat 64 off) f = cbdHalfSlots sp off f := by
  dsimp only [cbdHalfPairsPts, cbdHalfSlots]; simp only [ptsTo_pair16_eq, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero, AtomSep.sepConj_assoc]
private theorem bupd_ptsTo32_cons {addr : BitVec 64} {u v : BitVec 128} {P Q : SepProp} (h : P ⊢ |==> Q) :
    (ptsTo addr .full (leBytes128 u ++ leBytes128 v) ∗ P) ⊢ |==> (ptsToUninit addr 32 ∗ Q) :=
  AtomSep.Entails.trans (AtomSep.sepConj_mono (by simpa [List.length_append, AtomSep.length_leBytes128] using AtomSep.ptsTo_uninit_of_full addr (leBytes128 u ++ leBytes128 v)) h) (AtomSep.bupd_sepConj _ _)
private theorem cbdHalfSlots_to_pairsUninit (sp : BitVec 64) (off : Nat) (f : Fin 16 → BitVec 128) :
    cbdHalfSlots sp off f ⊢ |==> cbdHalfPairsUninit (sp + BitVec.ofNat 64 off) := by
  rw [← cbdHalfPairsPts_eq_cbdHalfSlots sp off f]; dsimp only [cbdHalfPairsPts, cbdHalfPairsUninit]
  repeat refine bupd_ptsTo32_cons ?_
  simpa [List.length_append, AtomSep.length_leBytes128] using AtomSep.ptsTo_uninit_of_full ((sp + BitVec.ofNat 64 off) + 0xe0#64) (leBytes128 (f ⟨14, by decide⟩) ++ leBytes128 (f ⟨15, by decide⟩))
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
private theorem cbdPairsUninitAt_eq (sp : BitVec 64) (off : Nat) : cbdPairsUninitAt (sp + BitVec.ofNat 64 off) = cbdPairsUninit sp off := by
  dsimp only [cbdPairsUninitAt, cbdPairsUninit]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]
private theorem cbdPairsPtsAt_eq (sp : BitVec 64) (off : Nat) (vecs : Fin 32 → BitVec 128) : cbdPairsPtsAt (sp + BitVec.ofNat 64 off) vecs = cbdPairsPts sp off vecs := by
  dsimp only [cbdPairsPtsAt, cbdPairsPts]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_zero]

/-! ## 2. `e1[0..2]` 3-Iteration AdvSIMD `cbd2` Loop (`+0x8c3c .. +0x92e4`, Sub-Atom `311`) -/

private def e1CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x8c3c 0x06a8

private def e1CbdSubAtom : CodeAtom := subAtom 311 e1CbdBytes

private theorem e1CbdBytes_eq :
    e1CbdBytes = (decapsulateNeonAtom.bytes.drop 0x8c3c).take 0x06a8 :=
  win_subslice_eq (off := 0) (len := 0x06a8) (by decide) (fast_slice_eq rfl rfl)

private theorem e1CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded e1CbdSubAtom
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x8c3c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x06a8) e1CbdBytes_eq (by decide) (by decide) (by decide)
    (by rw [decaps_bytes_len]; omega) (by decide +kernel)

private def e1CopyBodyBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x9214 0x00cc

private def e1CopyBodySubAtom : CodeAtom := subAtom 314 e1CopyBodyBytes

private theorem e1CopyBodySub_loaded (plSub : LinkPlacement) :
    CodeAtomLoaded e1CbdSubAtom plSub ⊢
      CodeAtomLoaded e1CopyBodySubAtom
        (shiftPl plSub (plSub.atomAddr e1CbdSubAtom.id + 0x05d8#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x00cc)
    (fast_slice_eq rfl rfl) (by decide) (by decide) (by decide)
    (by rw [show e1CbdSubAtom.bytes.length = 0x06a8 from by
        change e1CbdBytes.length = 0x06a8
        rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl]; decide) (by decide)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_e1_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr12 : rb0.x12 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x01b4#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn (cbdE1PartARegs rb0 rbS (curPtr + 0x40#64)
            (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x12 := curPtr } := by cases rb0; simp_all
  dsimp only [e1CbdSubAtom]; rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x01b4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded (subAtom 311 e1CbdBytes) plSub ∗
      regsOwn (cbdE1PartARegs rb0 rbS (curPtr + 0x40#64)
        (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdE1PartARegs; rw [hrsp]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_e1_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp stagPtr x11In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = stagPtr) (hr11 : rb0.x11 = x11In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x05d0#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := x11In + 0x100#64, x12 := nextPtr,
            x13 := stagPtr + x11In, x14 := sp + BitVec.ofNat 64 0x780,
            pstate := subPState (x11In + 0x100#64) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
          cbdHalfPairsPts (stagPtr + x11In) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn (cbdE1PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
        cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdHalfPairsUninit (stagPtr + x11In) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x20 := stagPtr, x11 := x11In } := by cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdEScratch26_to_vecs (sp := sp) (off := 0x650) fun f1 f2 v15 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded e1CbdSubAtom plSub ∗
      regsOwn (cbdE1PartARegs rb0 rbSA nextPtr
        (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ vec16N sp 0x650 f1 17 ∗
      ptsTo (sp + BitVec.ofNat 64 (0x650 + 0x150)) .full (leBytes128 v15) ∗
      vec16N sp (0x650 + 0x170) f2 3 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x650 + 0x110)) 32 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x650 + 0x130)) 32 ∗
      cbdHalfPairsUninit (stagPtr + x11In) ∗ R) ?_
  dsimp only [e1CbdSubAtom]; unfold cbdE1PartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsDec, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x05d0
  bupd_match_state [cbd2CstSlotsDec, cbdEScratch26Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded (subAtom 311 e1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x11 := x11In + 0x100#64, x12 := nextPtr,
        x13 := stagPtr + x11In, x14 := sp + BitVec.ofNat 64 0x780,
        pstate := subPState (x11In + 0x100#64) 0x200#64,
        fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
      cbdHalfPairsPts (stagPtr + x11In) (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_e1_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + BitVec.ofNat 64 0x2ed0)
    (hr11 : rb0.x11 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05d4#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x12 := nextPtr,
            x13 := sp + BitVec.ofNat 64 (0x2ed0 + 0x100 * half.val),
            x14 := sp + BitVec.ofNat 64 0x780,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
          cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn (cbdE1PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
        cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) initH ∗ R) post := by
  have hdst : (sp + BitVec.ofNat 64 0x2ed0) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x2ed0 + 0x100 * half.val) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x2ed0 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_e1_partB_core rb0 rbSA bs64 hsp hrsp hr20 hr11 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hNext ⊢
    dsimp only [e1CbdSubAtom]
    sym_branch hbr
    dsimp only [e1CbdSubAtom, Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

private theorem step_e1_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + BitVec.ofNat 64 0x2ed0)
    (hr11 : rb0.x11 = BitVec.ofNat 64 (0x100 * half.val)) (hr12 : rb0.x12 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05d4#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x12 := curPtr + 0x40#64,
            x13 := sp + BitVec.ofNat 64 (0x2ed0 + 0x100 * half.val),
            x14 := sp + BitVec.ofNat 64 0x780,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
          cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) initH ∗
        ptsTo curPtr .full bs64 ∗ R) post := by
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (step_e1_partA rb0 hsp hrsp hr12 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
        (step_e1_partB half rb0 rbSA bs64 initH hsp hrsp hr20 hr11 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

set_option maxHeartbeats 600000 in
set_option maxRecDepth 500000 in
private theorem step_e1_copy_body {onExit : ProcessOutcome → Prop} {plBody : LinkPlacement}
    {sp dstPtr x9In x10In : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr11 : rb0.x11 = dstPtr) (hr9 : rb0.x9 = x9In) (hr10 : rb0.x10 = x10In)
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (plBody.atomAddr e1CopyBodySubAtom.id + 0x00cc#64)
        (CodeAtomLoaded e1CopyBodySubAtom plBody ∗
          regsOwn { rb0 with
            x8 := x10In, x9 := x9In + 0x80#64, x11 := dstPtr,
            pstate := subPState x10In 3#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
          cbdUninit32 sp 0x2ed0 ∗ cbdPairsPtsAt dstPtr vecs ∗ R) post) :
    Reaches onExit (plBody.atomAddr e1CopyBodySubAtom.id)
      (CodeAtomLoaded e1CopyBodySubAtom plBody ∗
        regsOwn rb0 ∗ cbdPoly32Slots sp 0x2ed0 vecs ∗ cbdPairsUninitAt dstPtr ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x11 := dstPtr, x9 := x9In, x10 := x10In } := by cases rb0; simp_all
  dsimp only [e1CopyBodySubAtom]; rw [hrb]
  dsimp only [cbdPoly32Slots, cbdPairsUninitAt, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x00cc
  bupd_match_state [cbdUninit32, cbdPairsPtsAt] (fun rbC =>
    CodeAtomLoaded (subAtom 314 e1CopyBodyBytes) plBody ∗
      regsOwn { rb0 with
        x8 := x10In, x9 := x9In + 0x80#64, x11 := dstPtr,
        pstate := subPState x10In 3#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      cbdUninit32 sp 0x2ed0 ∗ cbdPairsPtsAt dstPtr vecs ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_e1_copy {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (iter : Fin 3) {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x5160)
    (hr8 : rb0.x8 = BitVec.ofNat 64 iter.val)
    (hr9 : rb0.x9 = sp + BitVec.ofNat 64 (0x5800 + 0x80 * iter.val))
    (hr10 : rb0.x10 = BitVec.ofNat 64 (iter.val + 1))
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (if iter.val < 2 then plSub.atomAddr e1CbdSubAtom.id
                      else plSub.atomAddr e1CbdSubAtom.id + 0x06a8#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (iter.val + 1),
            x9 := sp + BitVec.ofNat 64 (0x5800 + 0x80 * (iter.val + 1)),
            x11 := sp + BitVec.ofNat 64 (0x5160 + 0x200 * iter.val),
            pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) 3#64,
            fpsr := rbC.fpsr, simd := rbC.simd } ∗
          cbdUninit32 sp 0x2ed0 ∗ cbdPairsPts sp (0x5160 + 0x200 * iter.val) vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbdPoly32Slots sp 0x2ed0 vecs ∗
        cbdPairsUninit sp (0x5160 + 0x200 * iter.val) ∗ R) post := by
  have hsh : (sp + BitVec.ofNat 64 0x5160) + (BitVec.ofNat 64 iter.val <<< 9) =
      sp + BitVec.ofNat 64 (0x5160 + 0x200 * iter.val) := by
    rcases fin3_cases iter with h | h | h <;> subst h <;> rw [BitVec.add_assoc] <;> rfl
  have hrb1 : rb0 = { rb0 with x19 := sp + BitVec.ofNat 64 0x5160, x8 := BitVec.ofNat 64 iter.val } := by
    cases rb0; simp_all
  dsimp only [e1CbdSubAtom]; rw [hrb1]
  sym_step
  have hrb1' :
      ({ rb0 with
        x19 := sp + BitVec.ofNat 64 0x5160, x8 := BitVec.ofNat 64 iter.val,
        x11 := (sp + BitVec.ofNat 64 0x5160) + (BitVec.ofNat 64 iter.val <<< 9) } : MachineRegs) =
      { rb0 with x11 := sp + BitVec.ofNat 64 (0x5160 + 0x200 * iter.val) } := by
    rw [hsh]; cases rb0; simp_all
  rw [hrb1']
  have h9add : (sp + BitVec.ofNat 64 (0x5800 + 0x80 * iter.val)) + 0x80#64 =
      sp + BitVec.ofNat 64 (0x5800 + 0x80 * (iter.val + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show 0x5800 + 0x80 * iter.val + 0x80 = 0x5800 + 0x80 * (iter.val + 1) by omega]
  rw [← cbdPairsUninitAt_eq sp (0x5160 + 0x200 * iter.val)]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded e1CbdSubAtom plSub ∗
      (regsOwn { rb0 with x11 := sp + BitVec.ofNat 64 (0x5160 + 0x200 * iter.val) } ∗
        cbdPoly32Slots sp 0x2ed0 vecs ∗
        cbdPairsUninitAt (sp + BitVec.ofNat 64 (0x5160 + 0x200 * iter.val))) ∗ R) ?_
  refine step_subAtom_lift_regs (len := 0x00cc)
    (ExitPre := fun rbC =>
      regsOwn { rb0 with
        x8 := BitVec.ofNat 64 (iter.val + 1),
        x9 := sp + BitVec.ofNat 64 (0x5800 + 0x80 * (iter.val + 1)),
        x11 := sp + BitVec.ofNat 64 (0x5160 + 0x200 * iter.val),
        pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) 3#64,
        fpsr := rbC.fpsr, simd := rbC.simd } ∗
      cbdUninit32 sp 0x2ed0 ∗ cbdPairsPtsAt (sp + BitVec.ofNat 64 (0x5160 + 0x200 * iter.val)) vecs)
    (e1CopyBodySub_loaded plSub) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbC => ?_
  · refine Reaches.mono_pre (by sep_perm)
      (step_e1_copy_body { rb0 with x11 := sp + BitVec.ofNat 64 (0x5160 + 0x200 * iter.val) }
        vecs hsp hrsp rfl hr9 hr10 fun rbC => ?_)
    rw [h9add]; exact Reaches.mono_pre (by sep_perm) (hDone rbC)
  · rw [cbdPairsPtsAt_eq sp (0x5160 + 0x200 * iter.val) vecs]
    rcases fin3_cases iter with h | h | h <;> subst h
    all_goals
      dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
        BitVec.ofNat_eq_ofNat] at hNext ⊢
      sym_branch hbr; try simp only [BitVec.add_zero]
      dsimp only [e1CbdSubAtom, Nat.reduceLT, ↓reduceIte, BitVec.ofNat_eq_ofNat] at hNext ⊢
      refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
      subst hr; sep_perm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_e1_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hr20 : rb0.x20 = sp + BitVec.ofNat 64 0x2ed0) (hr9 : rb0.x9 = inPtr)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x0090#64)
        (CodeAtomLoaded e1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
            pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x2ed0 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x2ed0 + 0x100) (fun _ => 0#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp 0x2ed0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x20 := sp + BitVec.ofNat 64 0x2ed0, x9 := inPtr } := by
    cases rb0; simp_all
  rw [cbdUninit32_eq_uninit16N]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N fun f => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn rb0 ∗ vec16N sp 0x2ed0 f 32 ∗ R) ?_
  dsimp only [e1CbdSubAtom]; rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x0090
  bupd_match_state [cbdHalfSlots] (fun rbH =>
    CodeAtomLoaded (subAtom 311 e1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x2ed0 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x2ed0 + 0x100) (fun _ => 0#128) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [e1CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

section SubCombineE1
attribute [local irreducible]
  cbd2CstSlots cbd2CstSlotsDec cbdEScratch26Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  cbdPairsUninit cbdPairsPts hwCbd2OutVec neonCbd2Poly16 PolyVec128

mk_cbd_e1_comb step_e1_body step_e1_iter
  step_e1_zero step_e1_half step_e1_copy
  e1CbdSubAtom cbd2CstSlotsDec 0x7f0 cbdEScratch26Uninit 0x650
  0x2ed0 0x5160 0x5800 0x780 x20 3 2

/-- Full 3-iteration `e1[0..2]` `cbd2` loop (`+0x8c3c` -> `+0x92e4`). -/
theorem step_e1_cbd2_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf3 prf4 prf5 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x5800#64)
    (hr19 : rb0.x19 = sp + 0x5160#64) (hr20 : rb0.x20 = sp + 0x2ed0#64)
    (hp3 : prf3.length = 128) (hp4 : prf4.length = 128) (hp5 : prf5.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      PolyBounded16 2 (neonCbd2Poly16 prf3) →
      PolyRepresents (neonCbd2Poly16 prf3) (samplePolyCbd2 prf3) →
      PolyBounded16 2 (neonCbd2Poly16 prf4) →
      PolyRepresents (neonCbd2Poly16 prf4) (samplePolyCbd2 prf4) →
      PolyBounded16 2 (neonCbd2Poly16 prf5) →
      PolyRepresents (neonCbd2Poly16 prf5) (samplePolyCbd2 prf5) →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x92e4#64)
        (CodeAtomLoaded decapsulateNeonAtom pl ∗
          regsOwn { rb0 with
            x8 := 3#64, x9 := sp + 0x5980#64, x10 := 3#64, x11 := sp + 0x5560#64,
            x12 := sp + 0x5980#64, x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          cbd2CstSlots sp ∗ ptsToUninit (sp + 0x650#64) 0x1a0 ∗
          ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
          ptsTo (sp + 0x5160#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf3))) ∗
          ptsTo (sp + 0x5360#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf4))) ∗
          ptsTo (sp + 0x5560#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf5))) ∗
          ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
          ptsTo (sp + 0x5900#64) .full prf5 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x8c3c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl ∗
        regsOwn rb0 ∗ cbd2CstSlots sp ∗ ptsToUninit (sp + 0x650#64) 0x1a0 ∗
        ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
        ptsToUninit (sp + 0x5160#64) 0x200 ∗ ptsToUninit (sp + 0x5360#64) 0x200 ∗
        ptsToUninit (sp + 0x5560#64) 0x200 ∗
        ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
        ptsTo (sp + 0x5900#64) .full prf5 ∗ R) post := by
  have ⟨hb3, hr3⟩ := neonCbd2Poly16_spec hp3
  have ⟨hb4, hr4⟩ := neonCbd2Poly16_spec hp4
  have ⟨hb5, hr5⟩ := neonCbd2Poly16_spec hp5
  rw [cbd2CstSlots_eq_dec sp, ptsToUninit_eq_cbdEScratch26 sp 0x650, ptsToUninit_eq_cbdUninit32 sp 0x2ed0,
      cbdPairsUninit_eq_ptsToUninit sp 0x5160, cbdPairsUninit_eq_ptsToUninit sp 0x5360,
      cbdPairsUninit_eq_ptsToUninit sp 0x5560]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded decapsulateNeonAtom pl ∗
      (regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗ cbdUninit32 sp 0x2ed0 ∗
        cbdPairsUninit sp 0x5160 ∗ cbdPairsUninit sp 0x5360 ∗ cbdPairsUninit sp 0x5560 ∗
        ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
        ptsTo (sp + 0x5900#64) .full prf5) ∗
      (ptsToUninit (sp + 0x7b0#64) 16 ∗ R)) ?_
  refine step_subAtom_lift_regs (len := 0x06a8)
    (ExitPre := fun rbS' =>
      regsOwn { rb0 with
        x8 := 3#64, x9 := sp + 0x5980#64, x10 := 3#64, x11 := sp + 0x5560#64,
        x12 := sp + 0x5980#64, x13 := sp + 0x2fd0#64, x14 := sp + 0x780#64,
        pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗ cbdUninit32 sp 0x2ed0 ∗
      cbdPairsPts sp 0x5160 (PolyVec128 (neonCbd2Poly16 prf3)) ∗
      cbdPairsPts sp 0x5360 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
      cbdPairsPts sp 0x5560 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
      ptsTo (sp + 0x5800#64) .full prf3 ∗ ptsTo (sp + 0x5880#64) .full prf4 ∗
      ptsTo (sp + 0x5900#64) .full prf5)
    (e1CbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbS' => ?_
  · refine Reaches.mono_pre (by dsimp only [e1CbdSubAtom, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
      (cbd_e1_loop3_generic (code := e1CbdSubAtom) (stagOff := 0x2ed0) (dstBase := 0x5160)
        (prfBase := 0x5800) (x13A := 0x780) (Cst := cbd2CstSlotsDec sp 0x7f0)
        (Scratch := cbdEScratch26Uninit sp 0x650) rb0 hp3 hp4 hp5
        (fun iter rb bs Rf hsp' h19' h20' _ h8' h9' hbs' =>
          step_e1_iter iter rb hsp (hsp'.trans hrsp) (h19'.trans hr19) (h20'.trans hr20) h8' h9' hbs')
        hr8 hr9 fun rbS' => Reaches.mono_pre (by dsimp only [e1CbdSubAtom, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm) (hDone rbS'))
  · rw [cbdPairsPts_eq_ptsTo_vec32 sp 0x5160, cbdPairsPts_eq_ptsTo_vec32 sp 0x5360,
        cbdPairsPts_eq_ptsTo_vec32 sp 0x5560, ← ptsToUninit_eq_cbdUninit32 sp 0x2ed0,
        ← cbd2CstSlots_eq_dec sp]
    have h650 : (ptsToUninit (sp + 0x7b0#64) 16 ∗ cbdEScratch26Uninit sp 0x650) =
        ptsToUninit (sp + 0x650#64) 0x1a0 := by
      simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (ptsToUninit_eq_cbdEScratch26 sp 0x650).symm
    refine Reaches.mono_pre ?_ (hNext rbS' hb3 hr3 hb4 hr4 hb5 hr5)
    rw [← h650]; sep_perm

end SubCombineE1

/-! ## 3. `e2` AdvSIMD `cbd2` & Stack Spill (`+0x935c .. +0x9a8c`, Sub-Atoms `312` & `313`) -/

private def e2CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x935c 0x0614

private def e2CbdSubAtom : CodeAtom := subAtom 312 e2CbdBytes

private theorem e2CbdBytes_eq :
    e2CbdBytes = (decapsulateNeonAtom.bytes.drop 0x935c).take 0x0614 :=
  win_subslice_eq (off := 0x0720) (len := 0x0614) (by decide) (fast_slice_eq rfl rfl)

private theorem e2CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded e2CbdSubAtom
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x935c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0614) e2CbdBytes_eq (by decide) (by decide) (by decide)
    (by rw [decaps_bytes_len]; omega) (by decide +kernel)

private def e2SpillBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x9970 0x011c

private def e2SpillSubAtom : CodeAtom := subAtom 313 e2SpillBytes

private theorem e2SpillBytes_eq :
    e2SpillBytes = (decapsulateNeonAtom.bytes.drop 0x9970).take 0x011c :=
  win_subslice_eq (off := 0x0d34) (len := 0x011c) (by decide) (fast_slice_eq rfl rfl)

private theorem e2SpillSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded e2SpillSubAtom
        (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9970#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x011c) e2SpillBytes_eq (by decide) (by decide) (by decide)
    (by rw [decaps_bytes_len]; omega) (by decide +kernel)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_e2_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr9 : rb0.x9 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x01f4#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          regsOwn (cbdE2PartARegs rb0 rbS (curPtr + 0x40#64)
            (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x00d0#64)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x9 := curPtr } := by cases rb0; simp_all
  dsimp only [e2CbdSubAtom]; rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x01f4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded (subAtom 312 e2CbdBytes) plSub ∗
      regsOwn (cbdE2PartARegs rb0 rbS (curPtr + 0x40#64)
        (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdE2PartARegs; rw [hrsp]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_e2_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp stagPtr x8In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = stagPtr) (hr8 : rb0.x8 = x8In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x0610#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := x8In + 0x100#64, x9 := nextPtr,
            x10 := stagPtr + x8In, x11 := sp + BitVec.ofNat 64 0x780,
            pstate := subPState (x8In + 0x100#64) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
          cbdHalfPairsPts (stagPtr + x8In) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x01f4#64)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
        cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdHalfPairsUninit (stagPtr + x8In) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x19 := stagPtr, x8 := x8In } := by cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdEScratch26_to_vecs (sp := sp) (off := 0x650) fun f1 f2 v15 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded e2CbdSubAtom plSub ∗
      regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
        (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ vec16N sp 0x650 f1 17 ∗
      ptsTo (sp + BitVec.ofNat 64 (0x650 + 0x150)) .full (leBytes128 v15) ∗
      vec16N sp (0x650 + 0x170) f2 3 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x650 + 0x110)) 32 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x650 + 0x130)) 32 ∗
      cbdHalfPairsUninit (stagPtr + x8In) ∗ R) ?_
  dsimp only [e2CbdSubAtom]; unfold cbdE2PartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsDec, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x0610
  bupd_match_state [cbd2CstSlotsDec, cbdEScratch26Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded (subAtom 312 e2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := x8In + 0x100#64, x9 := nextPtr,
        x10 := stagPtr + x8In, x11 := sp + BitVec.ofNat 64 0x780,
        pstate := subPState (x8In + 0x100#64) 0x200#64,
        fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
      cbdHalfPairsPts (stagPtr + x8In) (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_e2_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x2ed0)
    (hr8 : rb0.x8 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + if half.val = 0 then 0x00d0#64 else 0x0614#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x9 := nextPtr,
            x10 := sp + BitVec.ofNat 64 (0x2ed0 + 0x100 * half.val),
            x11 := sp + BitVec.ofNat 64 0x780,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
          cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x01f4#64)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x780) (sp + BitVec.ofNat 64 0x760) bs64) ∗
        cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) initH ∗ R) post := by
  have hdst : (sp + BitVec.ofNat 64 0x2ed0) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x2ed0 + 0x100 * half.val) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x2ed0 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_e2_partB_core rb0 rbSA bs64 hsp hrsp hr19 hr8 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hNext ⊢
    dsimp only [e2CbdSubAtom]
    sym_branch hbr
    dsimp only [e2CbdSubAtom, Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

private theorem step_e2_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x2ed0)
    (hr8 : rb0.x8 = BitVec.ofNat 64 (0x100 * half.val)) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + if half.val = 0 then 0x00d0#64 else 0x0614#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x9 := curPtr + 0x40#64,
            x10 := sp + BitVec.ofNat 64 (0x2ed0 + 0x100 * half.val),
            x11 := sp + BitVec.ofNat 64 0x780,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
          cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x00d0#64)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdHalfSlots sp (0x2ed0 + 0x100 * half.val) initH ∗
        ptsTo curPtr .full bs64 ∗ R) post := by
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (step_e2_partA rb0 hsp hrsp hr9 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
        (step_e2_partB half rb0 rbSA bs64 initH hsp hrsp hr19 hr8 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_e2_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prfE2 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x2ed0) (hp : prfE2.length = 128)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x00d0#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 0#64, x9 := sp + BitVec.ofNat 64 0x5760,
            pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x2ed0 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x2ed0 + 0x100) (fun _ => 0#128) ∗
          ptsTo (sp + BitVec.ofNat 64 0x5760) .full (prfE2.take 64) ∗
          ptsTo (sp + BitVec.ofNat 64 (0x5760 + 0x40)) .full (prfE2.drop 64) ∗
          ptsTo (sp + BitVec.ofNat 64 0x5800) .full prfE2 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗ regsOwn rb0 ∗
        cbdUninit32 sp 0x2ed0 ∗ cbdUninit8 sp 0x5760 ∗
        ptsTo (sp + BitVec.ofNat 64 0x5800) .full prfE2 ∗ R) post := by
  have ht64 : (prfE2.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (prfE2.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + BitVec.ofNat 64 0x2ed0 } := by cases rb0; simp_all
  rw [cbdUninit32_eq_uninit16N, cbdUninit8_eq_uninit16N]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninit16N_to_vec16N (off := 0x2ed0) (n := 32) fun f32 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16N_to_vec16N (off := 0x5760) (n := 8) fun f8 => ?_))
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded e2CbdSubAtom plSub ∗ regsOwn rb0 ∗
      vec16N sp 0x2ed0 f32 32 ∗ vec16N sp 0x5760 f8 8 ∗
      ptsTo (sp + BitVec.ofNat 64 0x5800) .full prfE2 ∗ R) ?_
  dsimp only [e2CbdSubAtom]
  rw [ptsTo_split128_64 (sp + BitVec.ofNat 64 0x5800) .full hp,
      show (sp + BitVec.ofNat 64 0x5800) + 0x40#64 = sp + BitVec.ofNat 64 (0x5800 + 0x40) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      ← cbdBs64Slots_eq_ptsTo sp 0x5800 ht64, ← cbdBs64Slots_eq_ptsTo sp (0x5800 + 0x40) hd64, hrb]
  unfold cbdBs64Slots
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x00d0
  bupd_match_state [cbdHalfSlots, cbdBs64Slots] (fun rbH =>
    CodeAtomLoaded (subAtom 312 e2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 0#64, x9 := sp + BitVec.ofNat 64 0x5760,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x2ed0 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x2ed0 + 0x100) (fun _ => 0#128) ∗
      cbdBs64Slots sp 0x5760 (prfE2.take 64) ∗
      cbdBs64Slots sp (0x5760 + 0x40) (prfE2.drop 64) ∗
      cbdBs64Slots sp 0x5800 (prfE2.take 64) ∗
      cbdBs64Slots sp (0x5800 + 0x40) (prfE2.drop 64) ∗ R)
  rotate_right 1
  · rw [cbdBs64Slots_eq_ptsTo sp 0x5760 ht64, cbdBs64Slots_eq_ptsTo sp (0x5760 + 0x40) hd64,
        cbdBs64Slots_eq_ptsTo sp 0x5800 ht64, cbdBs64Slots_eq_ptsTo sp (0x5800 + 0x40) hd64]
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [e2CbdSubAtom]
    rw [ptsTo_split128_64 (sp + BitVec.ofNat 64 0x5800) .full hp,
        show (sp + BitVec.ofNat 64 0x5800) + 0x40#64 = sp + BitVec.ofNat 64 (0x5800 + 0x40) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    sep_perm
  close_bupd_eqs

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_e2_spill_lo {onExit : ProcessOutcome → Prop} {plSp : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (fDst : Nat → BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSp.atomAddr e2SpillSubAtom.id + 0x009c#64)
        (CodeAtomLoaded e2SpillSubAtom plSp ∗
          regsOwn { rb0 with
            x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
            x19 := 0x600#64, x20 := sp + 0x5800#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          vec16N sp 0x590 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
          uninit16N sp 0x2ed0 16 ∗ R) post) :
    Reaches onExit (plSp.atomAddr e2SpillSubAtom.id)
      (CodeAtomLoaded e2SpillSubAtom plSp ∗
        regsOwn rb0 ∗ vec16N sp 0x590 fDst 16 ∗
        vec16N sp 0x2ed0 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp } := by cases rb0; simp_all
  dsimp only [e2SpillSubAtom]; rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, Nat.reduceMod, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x009c
  bupd_match_state [vec16N, uninit16N] (fun rbSp =>
    CodeAtomLoaded (subAtom 313 e2SpillBytes) plSp ∗
      regsOwn { rb0 with
        x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
        x19 := 0x600#64, x20 := sp + 0x5800#64,
        pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      vec16N sp 0x590 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
      uninit16N sp 0x2ed0 16 ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [e2SpillSubAtom]; exact Entails.refl _
  close_bupd_eqs

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_e2_spill_hi {onExit : ProcessOutcome → Prop} {plSp : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (fDst : Nat → BitVec 128) (v30 v31 : BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSp.atomAddr e2SpillSubAtom.id + 0x011c#64)
        (CodeAtomLoaded e2SpillSubAtom plSp ∗
          regsOwn { rb0 with pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          vec16N sp 0x690 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 14 ∗
          ptsTo (sp + 0x780#64) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗
          ptsTo (sp + 0x7a0#64) .full (leBytes128 (vecs ⟨31, by decide⟩)) ∗
          uninit16N sp 0x2fd0 16 ∗ R) post) :
    Reaches onExit (plSp.atomAddr e2SpillSubAtom.id + 0x009c#64)
      (CodeAtomLoaded e2SpillSubAtom plSp ∗
        regsOwn rb0 ∗ vec16N sp 0x690 fDst 14 ∗
        ptsTo (sp + 0x780#64) .full (leBytes128 v30) ∗
        ptsTo (sp + 0x7a0#64) .full (leBytes128 v31) ∗
        vec16N sp 0x2fd0 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp } := by cases rb0; simp_all
  dsimp only [e2SpillSubAtom]; rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, Nat.reduceMod, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x011c
  bupd_match_state [vec16N, uninit16N] (fun rbSp =>
    CodeAtomLoaded (subAtom 313 e2SpillBytes) plSp ∗
      regsOwn { rb0 with pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      vec16N sp 0x690 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 14 ∗
      ptsTo (sp + 0x780#64) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗
      ptsTo (sp + 0x7a0#64) .full (leBytes128 (vecs ⟨31, by decide⟩)) ∗
      uninit16N sp 0x2fd0 16 ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [e2SpillSubAtom]; exact Entails.refl _
  close_bupd_eqs

private theorem step_e2_spill_sub {onExit : ProcessOutcome → Prop} {plSp : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSp.atomAddr e2SpillSubAtom.id + 0x011c#64)
        (CodeAtomLoaded e2SpillSubAtom plSp ∗
          regsOwn { rb0 with
            x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
            x19 := 0x600#64, x20 := sp + 0x5800#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          cbdSpill30Slots sp 0x590 vecs ∗
          ptsToUninit (sp + 0x770#64) 16 ∗
          ptsTo (sp + 0x780#64) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗
          ptsToUninit (sp + 0x790#64) 16 ∗
          ptsTo (sp + 0x7a0#64) .full (leBytes128 (vecs ⟨31, by decide⟩)) ∗
          cbdUninit32 sp 0x2ed0 ∗ R) post) :
    Reaches onExit (plSp.atomAddr e2SpillSubAtom.id)
      (CodeAtomLoaded e2SpillSubAtom plSp ∗
        regsOwn rb0 ∗ cbdUninit34 sp 0x590 ∗
        cbdPoly32Slots sp 0x2ed0 vecs ∗ R) post := by
  have hu34 : cbdUninit34 sp 0x590 =
      (uninit16N sp 0x590 16 ∗ uninit16N sp 0x690 14 ∗
        ptsToUninit (sp + 0x770#64) 16 ∗ ptsToUninit (sp + 0x780#64) 16 ∗
        ptsToUninit (sp + 0x790#64) 16 ∗ ptsToUninit (sp + 0x7a0#64) 16) := by
    dsimp only [cbdUninit34, cbdUninit32, uninit16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, AtomSep.sepConj_assoc]
  have hp32 : cbdPoly32Slots sp 0x2ed0 vecs =
      (vec16N sp 0x2ed0 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
        vec16N sp 0x2fd0 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 16) := by
    dsimp only [cbdPoly32Slots, vec16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod, AtomSep.sepConj_assoc]
  have hs30 : (vec16N sp 0x590 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
        vec16N sp 0x690 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 14) = cbdSpill30Slots sp 0x590 vecs := by
    dsimp only [cbdSpill30Slots, vec16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod, AtomSep.sepConj_assoc]
  have hu32 : (uninit16N sp 0x2ed0 16 ∗ uninit16N sp 0x2fd0 16) = cbdUninit32 sp 0x2ed0 := by
    dsimp only [cbdUninit32, uninit16N]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, AtomSep.sepConj_assoc]
  rw [hu34, hp32]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninit16N_to_vec16N (off := 0x590) (n := 16) fun fLo =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16N_to_vec16N (off := 0x690) (n := 14) fun fHi =>
          Reaches.mono_pre (by sep_frame; exact Entails.refl _)
            (reaches_uninit16_to_vec (addr := sp + 0x780#64) fun v30 =>
              Reaches.mono_pre (by sep_frame; exact Entails.refl _)
                (reaches_uninit16_to_vec (addr := sp + 0x7a0#64) fun v31 => ?_))))
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_e2_spill_lo rb0 vecs fLo hsp hrsp fun rbMid => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_e2_spill_hi { rb0 with
        x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
        x19 := 0x600#64, x20 := sp + 0x5800#64,
        pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd }
      vecs fHi v30 v31 hsp hrsp fun rbSp => ?_)
  refine Reaches.mono_pre ?_ (hNext rbSp)
  rw [← hs30, ← hu32]; sep_perm

section SubCombineE2
attribute [local irreducible]
  cbd2CstSlots cbd2CstSlotsDec cbdEScratch26Uninit cbdHalfSlots cbdPoly32Slots cbdSpill30Slots
  cbdUninit8 cbdUninit22 cbdUninit32 cbdUninit34 hwCbd2OutVec neonCbd2Poly16 PolyVec128

private theorem step_e2_cbd2_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prfE2 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x2ed0) (hp : prfE2.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr e2CbdSubAtom.id + 0x0614#64)
        (CodeAtomLoaded e2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 0x200#64, x9 := sp + BitVec.ofNat 64 (0x5760 + 0x80),
            x10 := sp + BitVec.ofNat 64 (0x2ed0 + 0x100), x11 := sp + BitVec.ofNat 64 0x780,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
          cbdPoly32Slots sp 0x2ed0 (PolyVec128 (neonCbd2Poly16 prfE2)) ∗
          ptsTo (sp + BitVec.ofNat 64 0x5760) .full prfE2 ∗
          ptsTo (sp + BitVec.ofNat 64 0x5800) .full prfE2 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2CbdSubAtom.id)
      (CodeAtomLoaded e2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdUninit32 sp 0x2ed0 ∗ cbdUninit8 sp 0x5760 ∗
        ptsTo (sp + BitVec.ofNat 64 0x5800) .full prfE2 ∗ R) post := by
  have ht64 : (prfE2.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (prfE2.drop 64).length = 64 := by rw [List.length_drop]; omega
  have ha0 : (sp + BitVec.ofNat 64 0x5760) + 0x40#64 = sp + BitVec.ofNat 64 (0x5760 + 0x40) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha1 : (sp + BitVec.ofNat 64 (0x5760 + 0x40)) + 0x40#64 = sp + BitVec.ofNat 64 (0x5760 + 0x80) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (step_e2_zero rb0 hsp hrsp hr19 hp fun rbH => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_frame; exact AtomSep.Entails.refl _)
    (step_e2_half ⟨0, by decide⟩
      ({ rb0 with x8 := 0#64, x9 := sp + BitVec.ofNat 64 0x5760,
                  pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd })
      (fun _ => 0#128) hsp hrsp hr19 rfl rfl ht64 fun rbSB0 => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd]; rw [ha0]; sep_frame; exact AtomSep.Entails.refl _)
    (step_e2_half ⟨1, by decide⟩
      ({ rb0 with x8 := 0x100#64, x9 := sp + BitVec.ofNat 64 (0x5760 + 0x40),
                  x10 := sp + BitVec.ofNat 64 0x2ed0, x11 := sp + BitVec.ofNat 64 0x780,
                  pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
      (fun _ => 0#128) hsp hrsp hr19 rfl rfl hd64 fun rbSB1 => ?_)
  refine Reaches.mono_pre ?_ (hNext { rbSB1 with pstate := subPState 0x200#64 0x200#64 })
  dsimp only [Nat.reduceMul, Nat.reduceAdd]
  rw [ha1, ← cbdHalves_eq_poly32Slots sp 0x2ed0,
      ptsTo_split128_64 (sp + BitVec.ofNat 64 0x5760) .full hp, ha0]
  sep_perm

/-- Full `e2` `cbd2` + stack-spill contract (`+0x935c` -> `+0x9a8c`), producing the spilled `e2`
layout at `sp + 0x590 .. 0x7b0` and reclaiming `sp + 0x7b0 .. 0x950` and `sp + 0x2ed0 .. 0x30d0`. -/
theorem step_e2_cbd2_and_spill {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf6 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x2ed0#64)
    (hp6 : prf6.length = 128)
    (hNext : ∀ rbSp : MachineRegs,
      PolyBounded16 2 (neonCbd2Poly16 prf6) →
      PolyRepresents (neonCbd2Poly16 prf6) (samplePolyCbd2 prf6) →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9a8c#64)
        (CodeAtomLoaded decapsulateNeonAtom pl ∗
          regsOwn { rb0 with
            x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
            x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
            x19 := 0x600#64, x20 := sp + 0x5800#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          vec32SlotsFrom (sp + 0x590#64) .full (PolyVec128 (neonCbd2Poly16 prf6)) 0 30 ∗
          ptsToUninit (sp + 0x770#64) 0x10 ∗
          ptsTo (sp + 0x780#64) .full
            (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨30, by decide⟩)) ∗
          ptsToUninit (sp + 0x790#64) 0x10 ∗
          ptsTo (sp + 0x7a0#64) .full
            (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨31, by decide⟩)) ∗
          ptsToUninit (sp + 0x7b0#64) 0x1a0 ∗
          ptsToUninit (sp + 0x2ed0#64) 0x200 ∗
          ptsToUninit (sp + 0x5760#64) 0x80 ∗
          ptsTo (sp + 0x5800#64) .full prf6 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x935c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl ∗
        regsOwn rb0 ∗ ptsToUninit (sp + 0x590#64) 0xc0 ∗
        ptsToUninit (sp + 0x650#64) 0x1a0 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x2ed0#64) 0x200 ∗ ptsToUninit (sp + 0x5760#64) 0x80 ∗
        ptsTo (sp + 0x5800#64) .full prf6 ∗ R) post := by
  have ⟨hb6, hr6⟩ := neonCbd2Poly16_spec hp6
  have h590_mid : (ptsToUninit (sp + 0x590#64) 0xc0 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗ cbdEScratch26Uninit sp 0x650) =
      (cbdUninit34 sp 0x590 ∗ ptsToUninit (sp + 0x7b0#64) 0x40) := by
    have h650 : (ptsToUninit (sp + 0x7b0#64) 16 ∗ cbdEScratch26Uninit sp 0x650) =
        ptsToUninit (sp + 0x650#64) 0x1a0 := by
      simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (ptsToUninit_eq_cbdEScratch26 sp 0x650).symm
    rw [h650, show (0x650 : Nat) = 0x590 + 0xc0 from rfl,
        ← uninit_split_off sp 0x590 0xc0 0x1a0,
        show (0xc0 + 0x1a0 : Nat) = 0x220 + 0x40 from rfl,
        uninit_split_off sp 0x590 0x220 0x40, ptsToUninit_eq_cbdUninit34 sp 0x590]
  rw [cbd2CstSlots_eq_dec sp, ptsToUninit_eq_cbdEScratch26 sp 0x650, ptsToUninit_eq_cbdUninit32 sp 0x2ed0,
      ptsToUninit_eq_cbdUninit8 sp 0x5760]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded decapsulateNeonAtom pl ∗
      (regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
        cbdUninit32 sp 0x2ed0 ∗ cbdUninit8 sp 0x5760 ∗ ptsTo (sp + 0x5800#64) .full prf6) ∗
      (ptsToUninit (sp + 0x590#64) 0xc0 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗ R)) ?_
  refine step_subAtom_lift_regs (len := 0x0614)
    (ExitPre := fun rbMid =>
      regsOwn { rb0 with
        x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
        pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd } ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ cbdEScratch26Uninit sp 0x650 ∗
      cbdPoly32Slots sp 0x2ed0 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
      ptsTo (sp + 0x5760#64) .full prf6 ∗ ptsTo (sp + 0x5800#64) .full prf6)
    (e2CbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbMid => ?_
  · refine Reaches.mono_pre (by dsimp only [e2CbdSubAtom]; sep_perm)
      (@step_e2_cbd2_sub _ _ rb0 _ _ R' _ hsp hrsp hr19 hp6 fun rbMid =>
        Reaches.mono_pre (by dsimp only [e2CbdSubAtom, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
          (hDone rbMid))
  · let rbMid' : MachineRegs := { rb0 with
      x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
      pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd }
    refine Reaches.mono_pre (by
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (sp + 0x590#64) 0xc0 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗ cbdEScratch26Uninit sp 0x650) ∗ _) ?_
      rw [h590_mid]; sep_perm : _ ⊢
      CodeAtomLoaded decapsulateNeonAtom pl ∗
        (regsOwn rbMid' ∗ cbdUninit34 sp 0x590 ∗
          cbdPoly32Slots sp 0x2ed0 (PolyVec128 (neonCbd2Poly16 prf6))) ∗
        (cbd2CstSlotsDec sp 0x7f0 ∗ ptsToUninit (sp + 0x7b0#64) 0x40 ∗
          ptsTo (sp + 0x5760#64) .full prf6 ∗ ptsTo (sp + 0x5800#64) .full prf6 ∗ R)) ?_
    refine step_subAtom_lift_regs (len := 0x011c)
      (ExitPre := fun rbSp =>
        regsOwn { rbMid' with
          x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
          x19 := 0x600#64, x20 := sp + 0x5800#64,
          pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
        cbdSpill30Slots sp 0x590 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
        ptsToUninit (sp + 0x770#64) 16 ∗
        ptsTo (sp + 0x780#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨30, by decide⟩)) ∗
        ptsToUninit (sp + 0x790#64) 16 ∗
        ptsTo (sp + 0x7a0#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨31, by decide⟩)) ∗
        cbdUninit32 sp 0x2ed0)
      (e2SpillSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbSp => ?_
    · exact Reaches.mono_pre (by sep_perm)
        (step_e2_spill_sub rbMid' (PolyVec128 (neonCbd2Poly16 prf6)) hsp hrsp fun rbSp =>
          Reaches.mono_pre (by sep_perm) (hDone rbSp))
    · refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
        (cbd2CstSlotsDec_to_uninit sp 0x7f0) ?_
      rw [cbdSpill30Slots_eq_vec32SlotsFrom sp 0x590, ← ptsToUninit_eq_cbdUninit32 sp 0x2ed0]
      have hm7b0 : (ptsToUninit (sp + 0x7b0#64) 0x40 ∗ ptsToUninit (sp + 0x7f0#64) 0x160) =
          ptsToUninit (sp + 0x7b0#64) 0x1a0 := by
        simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (uninit_split_off sp 0x7b0 0x40 0x160).symm
      refine Reaches.mono_pre (by rw [← hm7b0]; dsimp only [rbMid']; sep_perm : _ ⊢
        ptsTo (sp + 0x5760#64) .full prf6 ∗
          (CodeAtomLoaded decapsulateNeonAtom pl ∗
            regsOwn { rb0 with
              x0 := sp + 0x5800#64, x1 := 0#64, x2 := 0x600#64,
              x8 := 0x200#64, x9 := sp + 0x57e0#64, x10 := sp + 0x2fd0#64, x11 := sp + 0x780#64,
              x19 := 0x600#64, x20 := sp + 0x5800#64,
              pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
            vec32SlotsFrom (sp + 0x590#64) .full (PolyVec128 (neonCbd2Poly16 prf6)) 0 30 ∗
            ptsToUninit (sp + 0x770#64) 0x10 ∗
            ptsTo (sp + 0x780#64) .full
              (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨30, by decide⟩)) ∗
            ptsToUninit (sp + 0x790#64) 0x10 ∗
            ptsTo (sp + 0x7a0#64) .full
              (leBytes128 (PolyVec128 (neonCbd2Poly16 prf6) ⟨31, by decide⟩)) ∗
            ptsToUninit (sp + 0x7b0#64) 0x1a0 ∗
            ptsToUninit (sp + 0x2ed0#64) 0x200 ∗ ptsTo (sp + 0x5800#64) .full prf6 ∗ R)) ?_
      refine Reaches.bupd_left
        ((AtomSep.sepConj_mono_left _
          (by simpa [hp6] using AtomSep.ptsTo_uninit_of_full (sp + 0x5760#64) prf6)).trans
          (AtomSep.bupd_frame_r _ _)) ?_
      exact Reaches.mono_pre (by sep_perm) (hNext rbSp hb6 hr6)

end SubCombineE2

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdE1
