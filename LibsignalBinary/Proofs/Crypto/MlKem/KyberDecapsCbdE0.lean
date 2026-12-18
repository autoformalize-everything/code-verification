/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros

/-!
# Kyber-1024 Decaps `e1` & `e2` AdvSIMD `cbd2` & Spill Proofs (`KyberDecapsCbdE0`)

Exports `kyberCbd2CstSlots`, `kyberE2Spill30Slots`, `kyberE2SpillRegion`, the 4-iteration
`e1[0..3]` `cbd2` loop `step_kyber_e1_cbd2_loop` (`+0x92f8 .. +0x99a0`), and the `e2` `cbd2` +
stack-spill contract `step_kyber_e2_cbd2_and_spill` (`+0x9a2c .. +0xa158`) in
`neon::kyber_decapsulate` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails MachineRegs Reaches regsOwn ptsTo ptsToUninit subPState)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (vec32ToBytes vec32SlotsFrom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (
  step_subAtom_lift_regs ptsTo_split128_64)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlueInit0 (reaches_demote_ptsTo)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  fin2_cases fin4_cases pass_hNext uninit_split_off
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
  cbdBs64Slots cbdBs64Slots_eq_ptsTo cbd_e1_loop4_generic)

/-! ## 1. Spilled `cbd2` `.rodata` Constants & `e2` Spill Region -/

@[expose] def fin32 (k l : Nat) (h : 32 - k = l + 1) : Fin 32 := ⟨k, Nat.lt_of_sub_eq_succ h⟩

/-- The 22 spilled `16`-byte `.rodata` `cbd2` constants at `[sp + 0x8a0 .. sp + 0xa00)`. -/
@[expose] def kyberCbd2CstSlots (sp : BitVec 64) : SepProp := cbd2CstSlotsDec sp 0x8a0

/-- The 30 contiguous spilled `e2` vectors at `[sp + 0x640 .. sp + 0x820)`. -/
@[expose] def kyberE2Spill30Slots (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) : SepProp :=
  cbdSpill30Slots sp 0x640 vecs

theorem kyberE2Spill30Slots_eq_vec32SlotsFrom (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) :
    kyberE2Spill30Slots sp vecs = vec32SlotsFrom (sp + 0x640#64) .full vecs 0 30 :=
  cbdSpill30Slots_eq_vec32SlotsFrom sp 0x640 vecs

/-- Complete 32-vector `e2` spill bundle across `[sp + 0x640 .. sp + 0x860)`. -/
@[expose] def kyberE2SpillRegion (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) : SepProp :=
  kyberE2Spill30Slots sp vecs ∗
  ptsToUninit (sp + 0x820#64) 16 ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 (vecs (fin32 30 1 rfl))) ∗
  ptsToUninit (sp + 0x840#64) 16 ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (vecs (fin32 31 0 rfl)))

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

private def kyberCbdEWin : List (BitVec 8) :=
  slice_atom_bytes% kyberDecapsNeonAtom 0x92f8 0x0e60

private theorem kyberCbdEWin_eq :
    kyberCbdEWin = (kyberDecapsNeonAtom.bytes.drop 0x92f8).take 0x0e60 :=
  fast_slice_eq rfl rfl

private theorem win_subslice_eq {sub : List (BitVec 8)} {off len : Nat}
    (hbnd : off + len ≤ 0x0e60)
    (hwin : sub = (kyberCbdEWin.drop off).take len) :
    sub = (kyberDecapsNeonAtom.bytes.drop (0x92f8 + off)).take len := by
  rw [hwin, kyberCbdEWin_eq, List.drop_take, List.drop_drop, List.take_take,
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
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N fun f1 =>
    Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec fun v15 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N fun f2 =>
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

/-! ## 3. `e1[0..3]` 4-Iteration AdvSIMD `cbd2` Loop (`+0x92f8 .. +0x99a0`, Sub-Atom `5601`) -/

private def kyberE1CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberDecapsNeonAtom 0x92f8 0x06a8

private theorem kyberE1CbdBytes_eq :
    kyberE1CbdBytes = (kyberDecapsNeonAtom.bytes.drop 0x92f8).take 0x06a8 :=
  win_subslice_eq (off := 0) (len := 0x06a8) (by decide) (fast_slice_eq rfl rfl)

private def kyberE1CbdSubAtom : CodeAtom := subAtom 5601 kyberE1CbdBytes

private theorem kyberE1CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded kyberE1CbdSubAtom
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x92f8#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x06a8) kyberE1CbdBytes_eq
    (by decide) (by decide) (by decide)
    (by rw [kyberDecapsNeonAtom_bytes_len]; omega) (by decide +kernel)

private def kyberE1CopyBodyBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberDecapsNeonAtom 0x98d0 0x00cc

private def kyberE1CopyBodySubAtom : CodeAtom := subAtom 5604 kyberE1CopyBodyBytes

private theorem kyberE1CopyBodySub_loaded (plSub : LinkPlacement) :
    CodeAtomLoaded kyberE1CbdSubAtom plSub ⊢
      CodeAtomLoaded kyberE1CopyBodySubAtom
        (shiftPl plSub (plSub.atomAddr kyberE1CbdSubAtom.id + 0x05d8#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x00cc)
    (fast_slice_eq rfl rfl) (by decide) (by decide) (by decide)
    (by rw [show kyberE1CbdSubAtom.bytes.length = 0x06a8 from by
        change kyberE1CbdBytes.length = 0x06a8
        rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl]; decide) (by decide)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e1_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr12 : rb0.x12 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x01b4#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn (cbdE1PartARegs rb0 rbS (curPtr + 0x40#64)
            (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x8a0 ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x12 := curPtr } := by cases rb0; simp_all
  dsimp only [kyberE1CbdSubAtom]; rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x01b4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded (subAtom 5601 kyberE1CbdBytes) plSub ∗
      regsOwn (cbdE1PartARegs rb0 rbS (curPtr + 0x40#64)
        (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdE1PartARegs; rw [hrsp]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e1_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp stagPtr x11In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = stagPtr) (hr11 : rb0.x11 = x11In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x05d0#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := x11In + 0x100#64, x12 := nextPtr,
            x13 := stagPtr + x11In, x14 := sp + BitVec.ofNat 64 0x830,
            pstate := subPState (x11In + 0x100#64) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
          cbdHalfPairsPts (stagPtr + x11In) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn (cbdE1PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
        cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdHalfPairsUninit (stagPtr + x11In) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x20 := stagPtr, x11 := x11In } := by cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdEScratch26_to_vecs (sp := sp) (off := 0x700) fun f1 f2 v15 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
      regsOwn (cbdE1PartARegs rb0 rbSA nextPtr
        (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ vec16N sp 0x700 f1 17 ∗
      ptsTo (sp + BitVec.ofNat 64 (0x700 + 0x150)) .full (leBytes128 v15) ∗
      vec16N sp (0x700 + 0x170) f2 3 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x700 + 0x110)) 32 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x700 + 0x130)) 32 ∗
      cbdHalfPairsUninit (stagPtr + x11In) ∗ R) ?_
  dsimp only [kyberE1CbdSubAtom]; unfold cbdE1PartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsDec, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x05d0
  bupd_match_state [cbd2CstSlotsDec, cbdEScratch26Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded (subAtom 5601 kyberE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x11 := x11In + 0x100#64, x12 := nextPtr,
        x13 := stagPtr + x11In, x14 := sp + BitVec.ofNat 64 0x830,
        pstate := subPState (x11In + 0x100#64) 0x200#64,
        fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
      cbdHalfPairsPts (stagPtr + x11In) (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_kyber_e1_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + BitVec.ofNat 64 0x38e0)
    (hr11 : rb0.x11 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05d4#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x12 := nextPtr,
            x13 := sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val),
            x14 := sp + BitVec.ofNat 64 0x830,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
          cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn (cbdE1PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
        cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdHalfSlots sp (0x38e0 + 0x100 * half.val) initH ∗ R) post := by
  have hdst : (sp + BitVec.ofNat 64 0x38e0) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x38e0 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_kyber_e1_partB_core rb0 rbSA bs64 hsp hrsp hr20 hr11 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hNext ⊢
    dsimp only [kyberE1CbdSubAtom]
    sym_branch hbr
    dsimp only [kyberE1CbdSubAtom, Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

private theorem step_kyber_e1_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + BitVec.ofNat 64 0x38e0)
    (hr11 : rb0.x11 = BitVec.ofNat 64 (0x100 * half.val)) (hr12 : rb0.x12 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05d4#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x11 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x12 := curPtr + 0x40#64,
            x13 := sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val),
            x14 := sp + BitVec.ofNat 64 0x830,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
          cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdHalfSlots sp (0x38e0 + 0x100 * half.val) initH ∗
        ptsTo curPtr .full bs64 ∗ R) post := by
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (step_kyber_e1_partA rb0 hsp hrsp hr12 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
        (step_kyber_e1_partB half rb0 rbSA bs64 initH hsp hrsp hr20 hr11 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

set_option maxHeartbeats 600000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e1_copy_body {onExit : ProcessOutcome → Prop} {plBody : LinkPlacement}
    {sp dstPtr x9In x10In : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr11 : rb0.x11 = dstPtr) (hr9 : rb0.x9 = x9In) (hr10 : rb0.x10 = x10In)
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (plBody.atomAddr kyberE1CopyBodySubAtom.id + 0x00cc#64)
        (CodeAtomLoaded kyberE1CopyBodySubAtom plBody ∗
          regsOwn { rb0 with
            x8 := x10In, x9 := x9In + 0x80#64, x11 := dstPtr,
            pstate := subPState x10In 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
          cbdUninit32 sp 0x38e0 ∗ cbdPairsPtsAt dstPtr vecs ∗ R) post) :
    Reaches onExit (plBody.atomAddr kyberE1CopyBodySubAtom.id)
      (CodeAtomLoaded kyberE1CopyBodySubAtom plBody ∗
        regsOwn rb0 ∗ cbdPoly32Slots sp 0x38e0 vecs ∗ cbdPairsUninitAt dstPtr ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x11 := dstPtr, x9 := x9In, x10 := x10In } := by
    cases rb0; simp_all
  dsimp only [kyberE1CopyBodySubAtom]; rw [hrb]
  dsimp only [cbdPoly32Slots, cbdPairsUninitAt, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x00cc
  bupd_match_state [cbdUninit32, cbdPairsPtsAt] (fun rbC =>
    CodeAtomLoaded (subAtom 5604 kyberE1CopyBodyBytes) plBody ∗
      regsOwn { rb0 with
        x8 := x10In, x9 := x9In + 0x80#64, x11 := dstPtr,
        pstate := subPState x10In 4#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      cbdUninit32 sp 0x38e0 ∗ cbdPairsPtsAt dstPtr vecs ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_kyber_e1_copy {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (iter : Fin 4) {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x6f50)
    (hr8 : rb0.x8 = BitVec.ofNat 64 iter.val)
    (hr9 : rb0.x9 = sp + BitVec.ofNat 64 (0x7770 + 0x80 * iter.val))
    (hr10 : rb0.x10 = BitVec.ofNat 64 (iter.val + 1))
    (hNext : ∀ rbC : MachineRegs,
      Reaches onExit (if iter.val < 3 then plSub.atomAddr kyberE1CbdSubAtom.id
                      else plSub.atomAddr kyberE1CbdSubAtom.id + 0x06a8#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (iter.val + 1),
            x9 := sp + BitVec.ofNat 64 (0x7770 + 0x80 * (iter.val + 1)),
            x11 := sp + BitVec.ofNat 64 (0x6f50 + 0x200 * iter.val),
            pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) 4#64,
            fpsr := rbC.fpsr, simd := rbC.simd } ∗
          cbdUninit32 sp 0x38e0 ∗ cbdPairsPts sp (0x6f50 + 0x200 * iter.val) vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbdPoly32Slots sp 0x38e0 vecs ∗
        cbdPairsUninit sp (0x6f50 + 0x200 * iter.val) ∗ R) post := by
  have hsh : (sp + BitVec.ofNat 64 0x6f50) + (BitVec.ofNat 64 iter.val <<< 9) =
      sp + BitVec.ofNat 64 (0x6f50 + 0x200 * iter.val) := by
    rcases fin4_cases iter with h | h | h | h <;> subst h <;>
      rw [BitVec.add_assoc] <;> rfl
  have hrb1 : rb0 = { rb0 with x19 := sp + BitVec.ofNat 64 0x6f50, x8 := BitVec.ofNat 64 iter.val } := by
    cases rb0; simp_all
  dsimp only [kyberE1CbdSubAtom]; rw [hrb1]
  sym_step
  have hrb1' :
      ({ rb0 with
        x19 := sp + BitVec.ofNat 64 0x6f50, x8 := BitVec.ofNat 64 iter.val,
        x11 := (sp + BitVec.ofNat 64 0x6f50) + (BitVec.ofNat 64 iter.val <<< 9) } : MachineRegs) =
      { rb0 with x11 := sp + BitVec.ofNat 64 (0x6f50 + 0x200 * iter.val) } := by
    rw [hsh]; cases rb0; simp_all
  rw [hrb1']
  have h9add : (sp + BitVec.ofNat 64 (0x7770 + 0x80 * iter.val)) + 0x80#64 =
      sp + BitVec.ofNat 64 (0x7770 + 0x80 * (iter.val + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show 0x7770 + 0x80 * iter.val + 0x80 = 0x7770 + 0x80 * (iter.val + 1) by omega]
  rw [← cbdPairsUninitAt_eq sp (0x6f50 + 0x200 * iter.val)]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
      (regsOwn { rb0 with x11 := sp + BitVec.ofNat 64 (0x6f50 + 0x200 * iter.val) } ∗
        cbdPoly32Slots sp 0x38e0 vecs ∗
        cbdPairsUninitAt (sp + BitVec.ofNat 64 (0x6f50 + 0x200 * iter.val))) ∗ R) ?_
  refine step_subAtom_lift_regs (len := 0x00cc)
    (ExitPre := fun rbC =>
      regsOwn { rb0 with
        x8 := BitVec.ofNat 64 (iter.val + 1),
        x9 := sp + BitVec.ofNat 64 (0x7770 + 0x80 * (iter.val + 1)),
        x11 := sp + BitVec.ofNat 64 (0x6f50 + 0x200 * iter.val),
        pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) 4#64,
        fpsr := rbC.fpsr, simd := rbC.simd } ∗
      cbdUninit32 sp 0x38e0 ∗ cbdPairsPtsAt (sp + BitVec.ofNat 64 (0x6f50 + 0x200 * iter.val)) vecs)
    (kyberE1CopyBodySub_loaded plSub) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbC => ?_
  · refine Reaches.mono_pre (by sep_perm)
      (step_kyber_e1_copy_body { rb0 with x11 := sp + BitVec.ofNat 64 (0x6f50 + 0x200 * iter.val) }
        vecs hsp hrsp rfl hr9 hr10 fun rbC => ?_)
    rw [h9add]
    exact Reaches.mono_pre (by sep_perm) (hDone rbC)
  · rw [cbdPairsPtsAt_eq sp (0x6f50 + 0x200 * iter.val) vecs]
    rcases fin4_cases iter with h | h | h | h <;> subst h
    all_goals
      dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
        BitVec.ofNat_eq_ofNat] at hNext ⊢
      sym_branch hbr; try simp only [BitVec.add_zero]
      dsimp only [kyberE1CbdSubAtom, Nat.reduceLT, ↓reduceIte, BitVec.ofNat_eq_ofNat] at hNext ⊢
      refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
      subst hr; sep_perm

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e1_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hr20 : rb0.x20 = sp + BitVec.ofNat 64 0x38e0) (hr9 : rb0.x9 = inPtr)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id + 0x0090#64)
        (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
            pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x38e0 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x38e0 + 0x100) (fun _ => 0#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE1CbdSubAtom.id)
      (CodeAtomLoaded kyberE1CbdSubAtom plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp 0x38e0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x20 := sp + BitVec.ofNat 64 0x38e0, x9 := inPtr } := by
    cases rb0; simp_all
  rw [cbdUninit32_eq_uninit16N]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N fun f => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberE1CbdSubAtom plSub ∗ regsOwn rb0 ∗ vec16N sp 0x38e0 f 32 ∗ R) ?_
  dsimp only [kyberE1CbdSubAtom]; rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x0090
  bupd_match_state [cbdHalfSlots] (fun rbH =>
    CodeAtomLoaded (subAtom 5601 kyberE1CbdBytes) plSub ∗
      regsOwn { rb0 with
        x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x38e0 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x38e0 + 0x100) (fun _ => 0#128) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [kyberE1CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

section SubCombineE1
attribute [local irreducible]
  cbd2CstSlotsDec cbdEScratch26Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  cbdPairsUninit cbdPairsPts hwCbd2OutVec neonCbd2Poly16 PolyVec128

mk_cbd_e1_comb step_kyber_e1_body step_kyber_e1_iter
  step_kyber_e1_zero step_kyber_e1_half step_kyber_e1_copy
  kyberE1CbdSubAtom cbd2CstSlotsDec 0x8a0 cbdEScratch26Uninit 0x700
  0x38e0 0x6f50 0x7770 0x830 x20 4 3

/-- Full 4-iteration `e1[0..3]` `cbd2` loop (`+0x92f8` -> `+0x99a0`). -/
theorem step_kyber_e1_cbd2_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf4 prf5 prf6 prf7 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x7770#64)
    (hr19 : rb0.x19 = sp + 0x6f50#64) (hr20 : rb0.x20 = sp + 0x38e0#64)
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
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x99a0#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
          regsOwn { rb0 with
            x8 := 4#64, x9 := sp + 0x7970#64, x10 := 4#64, x11 := sp + 0x7550#64,
            x12 := sp + 0x7970#64, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          kyberCbd2CstSlots sp ∗ ptsToUninit (sp + 0x700#64) 0x1a0 ∗
          ptsToUninit (sp + 0x38e0#64) 0x200 ∗
          ptsTo (sp + 0x6f50#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf4))) ∗
          ptsTo (sp + 0x7150#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf5))) ∗
          ptsTo (sp + 0x7350#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf6))) ∗
          ptsTo (sp + 0x7550#64) .full (vec32ToBytes (PolyVec128 (neonCbd2Poly16 prf7))) ∗
          ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
          ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x92f8#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ ptsToUninit (sp + 0x700#64) 0x1a0 ∗
        ptsToUninit (sp + 0x38e0#64) 0x200 ∗
        ptsToUninit (sp + 0x6f50#64) 0x200 ∗ ptsToUninit (sp + 0x7150#64) 0x200 ∗
        ptsToUninit (sp + 0x7350#64) 0x200 ∗ ptsToUninit (sp + 0x7550#64) 0x200 ∗
        ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
        ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7 ∗ R) post := by
  have ⟨hb4, hr4⟩ := neonCbd2Poly16_spec hp4; have ⟨hb5, hr5⟩ := neonCbd2Poly16_spec hp5
  have ⟨hb6, hr6⟩ := neonCbd2Poly16_spec hp6; have ⟨hb7, hr7⟩ := neonCbd2Poly16_spec hp7
  rw [ptsToUninit_eq_cbdEScratch26 sp 0x700, ptsToUninit_eq_cbdUninit32 sp 0x38e0,
      cbdPairsUninit_eq_ptsToUninit sp 0x6f50, cbdPairsUninit_eq_ptsToUninit sp 0x7150,
      cbdPairsUninit_eq_ptsToUninit sp 0x7350, cbdPairsUninit_eq_ptsToUninit sp 0x7550]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberDecapsNeonAtom pl ∗
      (regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ cbdEScratch26Uninit sp 0x700 ∗ cbdUninit32 sp 0x38e0 ∗
        cbdPairsUninit sp 0x6f50 ∗ cbdPairsUninit sp 0x7150 ∗
        cbdPairsUninit sp 0x7350 ∗ cbdPairsUninit sp 0x7550 ∗
        ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
        ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7) ∗
      (ptsToUninit (sp + 0x860#64) 16 ∗ R)) ?_
  refine step_subAtom_lift_regs (len := 0x06a8)
    (ExitPre := fun rbS' =>
      regsOwn { rb0 with
        x8 := 4#64, x9 := sp + 0x7970#64, x10 := 4#64, x11 := sp + 0x7550#64,
        x12 := sp + 0x7970#64, x13 := sp + 0x39e0#64, x14 := sp + 0x830#64,
        pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
      kyberCbd2CstSlots sp ∗ cbdEScratch26Uninit sp 0x700 ∗ cbdUninit32 sp 0x38e0 ∗
      cbdPairsPts sp 0x6f50 (PolyVec128 (neonCbd2Poly16 prf4)) ∗
      cbdPairsPts sp 0x7150 (PolyVec128 (neonCbd2Poly16 prf5)) ∗
      cbdPairsPts sp 0x7350 (PolyVec128 (neonCbd2Poly16 prf6)) ∗
      cbdPairsPts sp 0x7550 (PolyVec128 (neonCbd2Poly16 prf7)) ∗
      ptsTo (sp + 0x7770#64) .full prf4 ∗ ptsTo (sp + 0x77f0#64) .full prf5 ∗
      ptsTo (sp + 0x7870#64) .full prf6 ∗ ptsTo (sp + 0x78f0#64) .full prf7)
    (kyberE1CbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbS' => ?_
  · refine Reaches.mono_pre (by dsimp only [kyberE1CbdSubAtom, kyberCbd2CstSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
      (cbd_e1_loop4_generic (code := kyberE1CbdSubAtom) (stagOff := 0x38e0) (dstBase := 0x6f50)
        (prfBase := 0x7770) (x13A := 0x830) (Cst := cbd2CstSlotsDec sp 0x8a0)
        (Scratch := cbdEScratch26Uninit sp 0x700) rb0 hp4 hp5 hp6 hp7
        (fun iter rb bs Rf hsp' h19' h20' _ h8' h9' hbs' =>
          step_kyber_e1_iter iter rb hsp (hsp'.trans hrsp) (h19'.trans hr19) (h20'.trans hr20) h8' h9' hbs')
        hr8 hr9 fun rbS' => Reaches.mono_pre (by dsimp only [kyberE1CbdSubAtom, kyberCbd2CstSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm) (hDone rbS'))
  · rw [cbdPairsPts_eq_ptsTo_vec32 sp 0x6f50, cbdPairsPts_eq_ptsTo_vec32 sp 0x7150,
        cbdPairsPts_eq_ptsTo_vec32 sp 0x7350, cbdPairsPts_eq_ptsTo_vec32 sp 0x7550,
        ← ptsToUninit_eq_cbdUninit32 sp 0x38e0]
    have h700 : (ptsToUninit (sp + 0x860#64) 16 ∗ cbdEScratch26Uninit sp 0x700) =
        ptsToUninit (sp + 0x700#64) 0x1a0 := by
      simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (ptsToUninit_eq_cbdEScratch26 sp 0x700).symm
    refine Reaches.mono_pre ?_ (hNext rbS' hb4 hr4 hb5 hr5 hb6 hr6 hb7 hr7)
    rw [← h700]; sep_perm

end SubCombineE1

/-! ## 4. `e2` AdvSIMD `cbd2` & Stack Spill (`+0x9a2c .. +0xa158`, Sub-Atoms `5602` & `5603`) -/

private def kyberE2CbdBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberDecapsNeonAtom 0x9a2c 0x0614

private theorem kyberE2CbdBytes_eq :
    kyberE2CbdBytes = (kyberDecapsNeonAtom.bytes.drop 0x9a2c).take 0x0614 :=
  win_subslice_eq (off := 0x0734) (len := 0x0614) (by decide) (fast_slice_eq rfl rfl)

private def kyberE2CbdSubAtom : CodeAtom := subAtom 5602 kyberE2CbdBytes

private theorem kyberE2CbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded kyberE2CbdSubAtom
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x9a2c#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0614) kyberE2CbdBytes_eq
    (by decide) (by decide) (by decide)
    (by rw [kyberDecapsNeonAtom_bytes_len]; omega) (by decide +kernel)

private def kyberE2SpillBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberDecapsNeonAtom 0xa040 0x0118

private theorem kyberE2SpillBytes_eq :
    kyberE2SpillBytes = (kyberDecapsNeonAtom.bytes.drop 0xa040).take 0x0118 :=
  win_subslice_eq (off := 0x0d48) (len := 0x0118) (by decide) (fast_slice_eq rfl rfl)

private def kyberE2SpillSubAtom : CodeAtom := subAtom 5603 kyberE2SpillBytes

private theorem kyberE2SpillSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded kyberE2SpillSubAtom
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0xa040#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0118) kyberE2SpillBytes_eq
    (by decide) (by decide) (by decide)
    (by rw [kyberDecapsNeonAtom_bytes_len]; omega) (by decide +kernel)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e2_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr9 : rb0.x9 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x01f4#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          regsOwn (cbdE2PartARegs rb0 rbS (curPtr + 0x40#64)
            (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x00d0#64)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x8a0 ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x9 := curPtr } := by cases rb0; simp_all
  dsimp only [kyberE2CbdSubAtom]; rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x01f4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded (subAtom 5602 kyberE2CbdBytes) plSub ∗
      regsOwn (cbdE2PartARegs rb0 rbS (curPtr + 0x40#64)
        (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdE2PartARegs; rw [hrsp]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e2_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp stagPtr x8In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = stagPtr) (hr8 : rb0.x8 = x8In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x0610#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := x8In + 0x100#64, x9 := nextPtr,
            x10 := stagPtr + x8In, x11 := sp + BitVec.ofNat 64 0x830,
            pstate := subPState (x8In + 0x100#64) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
          cbdHalfPairsPts (stagPtr + x8In) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x01f4#64)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
        cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdHalfPairsUninit (stagPtr + x8In) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x19 := stagPtr, x8 := x8In } := by cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdEScratch26_to_vecs (sp := sp) (off := 0x700) fun f1 f2 v15 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
      regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
        (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ vec16N sp 0x700 f1 17 ∗
      ptsTo (sp + BitVec.ofNat 64 (0x700 + 0x150)) .full (leBytes128 v15) ∗
      vec16N sp (0x700 + 0x170) f2 3 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x700 + 0x110)) 32 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x700 + 0x130)) 32 ∗
      cbdHalfPairsUninit (stagPtr + x8In) ∗ R) ?_
  dsimp only [kyberE2CbdSubAtom]; unfold cbdE2PartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsDec, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x0610
  bupd_match_state [cbd2CstSlotsDec, cbdEScratch26Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded (subAtom 5602 kyberE2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := x8In + 0x100#64, x9 := nextPtr,
        x10 := stagPtr + x8In, x11 := sp + BitVec.ofNat 64 0x830,
        pstate := subPState (x8In + 0x100#64) 0x200#64,
        fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
      cbdHalfPairsPts (stagPtr + x8In) (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_kyber_e2_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x38e0)
    (hr8 : rb0.x8 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id +
          if half.val = 0 then 0x00d0#64 else 0x0614#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x9 := nextPtr,
            x10 := sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val),
            x11 := sp + BitVec.ofNat 64 0x830,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
          cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x01f4#64)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x830) (sp + BitVec.ofNat 64 0x810) bs64) ∗
        cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdHalfSlots sp (0x38e0 + 0x100 * half.val) initH ∗ R) post := by
  have hdst : (sp + BitVec.ofNat 64 0x38e0) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x38e0 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_kyber_e2_partB_core rb0 rbSA bs64 hsp hrsp hr19 hr8 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hNext ⊢
    dsimp only [kyberE2CbdSubAtom]
    sym_branch hbr
    dsimp only [kyberE2CbdSubAtom, Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

private theorem step_kyber_e2_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x38e0)
    (hr8 : rb0.x8 = BitVec.ofNat 64 (0x100 * half.val)) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id +
          if half.val = 0 then 0x00d0#64 else 0x0614#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x9 := curPtr + 0x40#64,
            x10 := sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val),
            x11 := sp + BitVec.ofNat 64 0x830,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
          cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x00d0#64)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdHalfSlots sp (0x38e0 + 0x100 * half.val) initH ∗
        ptsTo curPtr .full bs64 ∗ R) post := by
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (step_kyber_e2_partA rb0 hsp hrsp hr9 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
        (step_kyber_e2_partB half rb0 rbSA bs64 initH hsp hrsp hr19 hr8 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e2_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prfE2 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x38e0) (hp : prfE2.length = 128)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x00d0#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 0#64, x9 := sp + BitVec.ofNat 64 0x8720,
            pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x38e0 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x38e0 + 0x100) (fun _ => 0#128) ∗
          ptsTo (sp + BitVec.ofNat 64 0x8720) .full (prfE2.take 64) ∗
          ptsTo (sp + BitVec.ofNat 64 (0x8720 + 0x40)) .full (prfE2.drop 64) ∗
          ptsTo (sp + BitVec.ofNat 64 0x7770) .full prfE2 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗ regsOwn rb0 ∗
        cbdUninit32 sp 0x38e0 ∗ cbdUninit8 sp 0x8720 ∗
        ptsTo (sp + BitVec.ofNat 64 0x7770) .full prfE2 ∗ R) post := by
  have ht64 : (prfE2.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (prfE2.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hrb : rb0 = { rb0 with sp := sp, x19 := sp + BitVec.ofNat 64 0x38e0 } := by cases rb0; simp_all
  rw [cbdUninit32_eq_uninit16N, cbdUninit8_eq_uninit16N]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninit16N_to_vec16N (off := 0x38e0) (n := 32) fun f32 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16N_to_vec16N (off := 0x8720) (n := 8) fun f8 => ?_))
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberE2CbdSubAtom plSub ∗ regsOwn rb0 ∗
      vec16N sp 0x38e0 f32 32 ∗ vec16N sp 0x8720 f8 8 ∗
      ptsTo (sp + BitVec.ofNat 64 0x7770) .full prfE2 ∗ R) ?_
  dsimp only [kyberE2CbdSubAtom]
  rw [ptsTo_split128_64 (sp + BitVec.ofNat 64 0x7770) .full hp,
      show (sp + BitVec.ofNat 64 0x7770) + 0x40#64 = sp + BitVec.ofNat 64 (0x7770 + 0x40) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      ← cbdBs64Slots_eq_ptsTo sp 0x7770 ht64, ← cbdBs64Slots_eq_ptsTo sp (0x7770 + 0x40) hd64, hrb]
  unfold cbdBs64Slots
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x00d0
  bupd_match_state [cbdHalfSlots, cbdBs64Slots] (fun rbH =>
    CodeAtomLoaded (subAtom 5602 kyberE2CbdBytes) plSub ∗
      regsOwn { rb0 with
        x8 := 0#64, x9 := sp + BitVec.ofNat 64 0x8720,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x38e0 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x38e0 + 0x100) (fun _ => 0#128) ∗
      cbdBs64Slots sp 0x8720 (prfE2.take 64) ∗
      cbdBs64Slots sp (0x8720 + 0x40) (prfE2.drop 64) ∗
      cbdBs64Slots sp 0x7770 (prfE2.take 64) ∗
      cbdBs64Slots sp (0x7770 + 0x40) (prfE2.drop 64) ∗ R)
  rotate_right 1
  · rw [cbdBs64Slots_eq_ptsTo sp 0x8720 ht64, cbdBs64Slots_eq_ptsTo sp (0x8720 + 0x40) hd64,
        cbdBs64Slots_eq_ptsTo sp 0x7770 ht64, cbdBs64Slots_eq_ptsTo sp (0x7770 + 0x40) hd64]
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [kyberE2CbdSubAtom]
    rw [ptsTo_split128_64 (sp + BitVec.ofNat 64 0x7770) .full hp,
        show (sp + BitVec.ofNat 64 0x7770) + 0x40#64 = sp + BitVec.ofNat 64 (0x7770 + 0x40) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
    sep_perm
  close_bupd_eqs

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e2_spill_lo {onExit : ProcessOutcome → Prop} {plSp : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (fDst : Nat → BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSp.atomAddr kyberE2SpillSubAtom.id + 0x0098#64)
        (CodeAtomLoaded kyberE2SpillSubAtom plSp ∗
          regsOwn { rb0 with
            x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64, x20 := sp + 0x7770#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          vec16N sp 0x640 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
          uninit16N sp 0x38e0 16 ∗ R) post) :
    Reaches onExit (plSp.atomAddr kyberE2SpillSubAtom.id)
      (CodeAtomLoaded kyberE2SpillSubAtom plSp ∗
        regsOwn rb0 ∗ vec16N sp 0x640 fDst 16 ∗
        vec16N sp 0x38e0 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp } := by cases rb0; simp_all
  dsimp only [kyberE2SpillSubAtom]; rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, Nat.reduceMod, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x0098
  bupd_match_state [vec16N, uninit16N] (fun rbSp =>
    CodeAtomLoaded (subAtom 5603 kyberE2SpillBytes) plSp ∗
      regsOwn { rb0 with
        x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64, x20 := sp + 0x7770#64,
        pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      vec16N sp 0x640 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
      uninit16N sp 0x38e0 16 ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [kyberE2SpillSubAtom]; exact Entails.refl _
  close_bupd_eqs

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_kyber_e2_spill_hi {onExit : ProcessOutcome → Prop} {plSp : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (fDst : Nat → BitVec 128) (v30 v31 : BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSp.atomAddr kyberE2SpillSubAtom.id + 0x0118#64)
        (CodeAtomLoaded kyberE2SpillSubAtom plSp ∗
          regsOwn { rb0 with pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          vec16N sp 0x740 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 14 ∗
          ptsTo (sp + 0x830#64) .full (leBytes128 (vecs (fin32 30 1 rfl))) ∗
          ptsTo (sp + 0x850#64) .full (leBytes128 (vecs (fin32 31 0 rfl))) ∗
          uninit16N sp 0x39e0 16 ∗ R) post) :
    Reaches onExit (plSp.atomAddr kyberE2SpillSubAtom.id + 0x0098#64)
      (CodeAtomLoaded kyberE2SpillSubAtom plSp ∗
        regsOwn rb0 ∗ vec16N sp 0x740 fDst 14 ∗
        ptsTo (sp + 0x830#64) .full (leBytes128 v30) ∗
        ptsTo (sp + 0x850#64) .full (leBytes128 v31) ∗
        vec16N sp 0x39e0 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp } := by cases rb0; simp_all
  dsimp only [kyberE2SpillSubAtom]; rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, Nat.reduceMod, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x0118
  bupd_match_state [vec16N, uninit16N] (fun rbSp =>
    CodeAtomLoaded (subAtom 5603 kyberE2SpillBytes) plSp ∗
      regsOwn { rb0 with pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
      vec16N sp 0x740 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 14 ∗
      ptsTo (sp + 0x830#64) .full (leBytes128 (vecs (fin32 30 1 rfl))) ∗
      ptsTo (sp + 0x850#64) .full (leBytes128 (vecs (fin32 31 0 rfl))) ∗
      uninit16N sp 0x39e0 16 ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [kyberE2SpillSubAtom]; exact Entails.refl _
  close_bupd_eqs

private theorem step_kyber_e2_spill_sub {onExit : ProcessOutcome → Prop} {plSp : LinkPlacement}
    {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hNext : ∀ rbSp : MachineRegs,
      Reaches onExit (plSp.atomAddr kyberE2SpillSubAtom.id + 0x0118#64)
        (CodeAtomLoaded kyberE2SpillSubAtom plSp ∗
          regsOwn { rb0 with
            x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64, x20 := sp + 0x7770#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          cbdSpill30Slots sp 0x640 vecs ∗
          ptsToUninit (sp + 0x820#64) 16 ∗
          ptsTo (sp + 0x830#64) .full (leBytes128 (vecs (fin32 30 1 rfl))) ∗
          ptsToUninit (sp + 0x840#64) 16 ∗
          ptsTo (sp + 0x850#64) .full (leBytes128 (vecs (fin32 31 0 rfl))) ∗
          cbdUninit32 sp 0x38e0 ∗ R) post) :
    Reaches onExit (plSp.atomAddr kyberE2SpillSubAtom.id)
      (CodeAtomLoaded kyberE2SpillSubAtom plSp ∗
        regsOwn rb0 ∗ cbdUninit34 sp 0x640 ∗
        cbdPoly32Slots sp 0x38e0 vecs ∗ R) post := by
  have hu34 : cbdUninit34 sp 0x640 =
      (uninit16N sp 0x640 16 ∗ uninit16N sp 0x740 14 ∗
        ptsToUninit (sp + 0x820#64) 16 ∗ ptsToUninit (sp + 0x830#64) 16 ∗
        ptsToUninit (sp + 0x840#64) 16 ∗ ptsToUninit (sp + 0x850#64) 16) := by
    dsimp only [cbdUninit34, cbdUninit32, uninit16N]
    simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, AtomSep.sepConj_assoc]
  have hp32 : cbdPoly32Slots sp 0x38e0 vecs =
      (vec16N sp 0x38e0 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
        vec16N sp 0x39e0 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 16) := by
    dsimp only [cbdPoly32Slots, vec16N]
    simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod, AtomSep.sepConj_assoc]
  have hs30 : (vec16N sp 0x640 (fun k => vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) 16 ∗
        vec16N sp 0x740 (fun k => vecs ⟨(16 + k) % 32, Nat.mod_lt _ (by decide)⟩) 14) = cbdSpill30Slots sp 0x640 vecs := by
    dsimp only [cbdSpill30Slots, vec16N]
    simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, Nat.reduceMod, AtomSep.sepConj_assoc]
  have hu32 : (uninit16N sp 0x38e0 16 ∗ uninit16N sp 0x39e0 16) = cbdUninit32 sp 0x38e0 := by
    dsimp only [cbdUninit32, uninit16N]
    simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.reduceAdd, AtomSep.sepConj_assoc]
  rw [hu34, hp32]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninit16N_to_vec16N (off := 0x640) (n := 16) fun fLo =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16N_to_vec16N (off := 0x740) (n := 14) fun fHi =>
          Reaches.mono_pre (by sep_frame; exact Entails.refl _)
            (reaches_uninit16_to_vec (addr := sp + 0x830#64) fun v30 =>
              Reaches.mono_pre (by sep_frame; exact Entails.refl _)
                (reaches_uninit16_to_vec (addr := sp + 0x850#64) fun v31 => ?_))))
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_kyber_e2_spill_lo rb0 vecs fLo hsp hrsp fun rbMid => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_kyber_e2_spill_hi { rb0 with
        x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64, x20 := sp + 0x7770#64,
        pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd }
      vecs fHi v30 v31 hsp hrsp fun rbSp => ?_)
  refine Reaches.mono_pre ?_ (hNext rbSp)
  rw [← hs30, ← hu32]; sep_perm

section SubCombineE2
attribute [local irreducible]
  cbd2CstSlotsDec cbdEScratch26Uninit cbdHalfSlots cbdPoly32Slots cbdSpill30Slots
  cbdUninit8 cbdUninit22 cbdUninit32 cbdUninit34 hwCbd2OutVec neonCbd2Poly16 PolyVec128

private theorem step_kyber_e2_cbd2_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prfE2 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x38e0) (hp : prfE2.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id + 0x0614#64)
        (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
          regsOwn { rb0 with
            x8 := 0x200#64, x9 := sp + BitVec.ofNat 64 (0x8720 + 0x80),
            x10 := sp + BitVec.ofNat 64 (0x38e0 + 0x100), x11 := sp + BitVec.ofNat 64 0x830,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
          cbdPoly32Slots sp 0x38e0 (PolyVec128 (neonCbd2Poly16 prfE2)) ∗
          ptsTo (sp + BitVec.ofNat 64 0x8720) .full prfE2 ∗
          ptsTo (sp + BitVec.ofNat 64 0x7770) .full prfE2 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberE2CbdSubAtom.id)
      (CodeAtomLoaded kyberE2CbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x8a0 ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdUninit32 sp 0x38e0 ∗ cbdUninit8 sp 0x8720 ∗
        ptsTo (sp + BitVec.ofNat 64 0x7770) .full prfE2 ∗ R) post := by
  have ht64 : (prfE2.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (prfE2.drop 64).length = 64 := by rw [List.length_drop]; omega
  have ha0 : (sp + BitVec.ofNat 64 0x8720) + 0x40#64 = sp + BitVec.ofNat 64 (0x8720 + 0x40) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha1 : (sp + BitVec.ofNat 64 (0x8720 + 0x40)) + 0x40#64 = sp + BitVec.ofNat 64 (0x8720 + 0x80) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (step_kyber_e2_zero rb0 hsp hrsp hr19 hp fun rbH => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_frame; exact AtomSep.Entails.refl _)
    (step_kyber_e2_half ⟨0, by decide⟩
      ({ rb0 with x8 := 0#64, x9 := sp + BitVec.ofNat 64 0x8720,
                  pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd })
      (fun _ => 0#128) hsp hrsp hr19 rfl rfl ht64 fun rbSB0 => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd]; rw [ha0]; sep_frame; exact AtomSep.Entails.refl _)
    (step_kyber_e2_half ⟨1, by decide⟩
      ({ rb0 with x8 := 0x100#64, x9 := sp + BitVec.ofNat 64 (0x8720 + 0x40),
                  x10 := sp + BitVec.ofNat 64 0x38e0, x11 := sp + BitVec.ofNat 64 0x830,
                  pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
      (fun _ => 0#128) hsp hrsp hr19 rfl rfl hd64 fun rbSB1 => ?_)
  refine Reaches.mono_pre ?_ (hNext { rbSB1 with pstate := subPState 0x200#64 0x200#64 })
  dsimp only [Nat.reduceMul, Nat.reduceAdd]
  rw [ha1, ← cbdHalves_eq_poly32Slots sp 0x38e0,
      ptsTo_split128_64 (sp + BitVec.ofNat 64 0x8720) .full hp, ha0]
  sep_perm

/-- Full `e2` `cbd2` + stack spill block (`+0x9a2c` -> `+0xa158`), demoting `prf8` scratch at
    `0x7770` and `0x8720` and reclaiming `[sp + 0x860 .. sp + 0xa00)` (`0x1a0` B). -/
theorem step_kyber_e2_cbd2_and_spill {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf8 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + 0x38e0#64)
    (hp8 : prf8.length = 128)
    (hNext : ∀ rbSp : MachineRegs,
      PolyBounded16 2 (neonCbd2Poly16 prf8) →
      PolyRepresents (neonCbd2Poly16 prf8) (samplePolyCbd2 prf8) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa158#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
          regsOwn { rb0 with
            x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64,
            x8 := 0x200#64, x9 := sp + 0x87a0#64, x10 := sp + 0x39e0#64, x11 := sp + 0x830#64,
            x20 := sp + 0x7770#64,
            pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
          kyberE2SpillRegion sp (PolyVec128 (neonCbd2Poly16 prf8)) ∗
          ptsToUninit (sp + 0x860#64) 0x1a0 ∗
          ptsToUninit (sp + 0x38e0#64) 0x200 ∗
          ptsToUninit (sp + 0x7770#64) 0x80 ∗
          ptsToUninit (sp + 0x8720#64) 0x80 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9a2c#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗
        ptsToUninit (sp + 0x640#64) 0x260 ∗
        ptsToUninit (sp + 0x38e0#64) 0x200 ∗
        ptsTo (sp + 0x7770#64) .full prf8 ∗
        ptsToUninit (sp + 0x8720#64) 0x80 ∗ R) post := by
  have ⟨hb8, hr8⟩ := neonCbd2Poly16_spec hp8
  have h640_pre : ptsToUninit (sp + 0x640#64) 0x260 =
      (ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ cbdEScratch26Uninit sp 0x700) := by
    rw [show (0x260 : Nat) = 0xc0 + 0x1a0 from rfl, uninit_split_off sp 0x640 0xc0 0x1a0,
        show (0x640 + 0xc0 : Nat) = 0x700 from rfl, ptsToUninit_eq_cbdEScratch26 sp 0x700]
  have h640_mid : (ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ cbdEScratch26Uninit sp 0x700) =
      (cbdUninit34 sp 0x640 ∗ ptsToUninit (sp + 0x860#64) 0x40) := by
    rw [← h640_pre, show (0x260 : Nat) = 0x220 + 0x40 from rfl,
        uninit_split_off sp 0x640 0x220 0x40, ptsToUninit_eq_cbdUninit34 sp 0x640]
  rw [h640_pre, ptsToUninit_eq_cbdUninit32 sp 0x38e0, ptsToUninit_eq_cbdUninit8 sp 0x8720]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberDecapsNeonAtom pl ∗
      (regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ cbdEScratch26Uninit sp 0x700 ∗
        cbdUninit32 sp 0x38e0 ∗ cbdUninit8 sp 0x8720 ∗ ptsTo (sp + 0x7770#64) .full prf8) ∗
      (ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ R)) ?_
  refine step_subAtom_lift_regs (len := 0x0614)
    (ExitPre := fun rbMid =>
      regsOwn { rb0 with
        x8 := 0x200#64, x9 := sp + 0x87a0#64, x10 := sp + 0x39e0#64, x11 := sp + 0x830#64,
        pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd } ∗
      kyberCbd2CstSlots sp ∗ cbdEScratch26Uninit sp 0x700 ∗
      cbdPoly32Slots sp 0x38e0 (PolyVec128 (neonCbd2Poly16 prf8)) ∗
      ptsTo (sp + 0x8720#64) .full prf8 ∗ ptsTo (sp + 0x7770#64) .full prf8)
    (kyberE2CbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbMid => ?_
  · refine Reaches.mono_pre (by dsimp only [kyberE2CbdSubAtom, kyberCbd2CstSlots]; sep_perm)
      (@step_kyber_e2_cbd2_sub _ _ rb0 _ _ R' _ hsp hrsp hr19 hp8 fun rbMid =>
        Reaches.mono_pre (by dsimp only [kyberE2CbdSubAtom, kyberCbd2CstSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
          (hDone rbMid))
  · let rbMid' : MachineRegs := { rb0 with
      x8 := 0x200#64, x9 := sp + 0x87a0#64, x10 := sp + 0x39e0#64, x11 := sp + 0x830#64,
      pstate := rbMid.pstate, fpsr := rbMid.fpsr, simd := rbMid.simd }
    refine Reaches.mono_pre (by
      refine Entails.trans (by sep_perm : _ ⊢
        (ptsToUninit (sp + 0x640#64) 0xc0 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ cbdEScratch26Uninit sp 0x700) ∗ _) ?_
      rw [h640_mid]; sep_perm : _ ⊢
      CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        (regsOwn rbMid' ∗ cbdUninit34 sp 0x640 ∗
          cbdPoly32Slots sp 0x38e0 (PolyVec128 (neonCbd2Poly16 prf8))) ∗
        (kyberCbd2CstSlots sp ∗ ptsToUninit (sp + 0x860#64) 0x40 ∗
          ptsTo (sp + 0x8720#64) .full prf8 ∗ ptsTo (sp + 0x7770#64) .full prf8 ∗ R)) ?_
    refine step_subAtom_lift_regs (len := 0x0118)
      (ExitPre := fun rbSp =>
        regsOwn { rbMid' with
          x0 := sp + 0x7770#64, x1 := 0#64, x2 := 0x800#64, x20 := sp + 0x7770#64,
          pstate := rbSp.pstate, fpsr := rbSp.fpsr, simd := rbSp.simd } ∗
        cbdSpill30Slots sp 0x640 (PolyVec128 (neonCbd2Poly16 prf8)) ∗
        ptsToUninit (sp + 0x820#64) 16 ∗
        ptsTo (sp + 0x830#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf8) (fin32 30 1 rfl))) ∗
        ptsToUninit (sp + 0x840#64) 16 ∗
        ptsTo (sp + 0x850#64) .full (leBytes128 (PolyVec128 (neonCbd2Poly16 prf8) (fin32 31 0 rfl))) ∗
        cbdUninit32 sp 0x38e0)
      (kyberE2SpillSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbSp => ?_
    · exact Reaches.mono_pre (by sep_perm)
        (step_kyber_e2_spill_sub rbMid' (PolyVec128 (neonCbd2Poly16 prf8)) hsp hrsp fun rbSp =>
          Reaches.mono_pre (by sep_perm) (hDone rbSp))
    · refine AtomSep.Reaches.bupd_in_pre
        (by dsimp only [kyberCbd2CstSlots]; sep_frame; exact Entails.refl _)
        (cbd2CstSlotsDec_to_uninit sp 0x8a0) ?_
      rw [← ptsToUninit_eq_cbdUninit32 sp 0x38e0]
      refine reaches_demote_ptsTo (addr := sp + 0x8720#64) (bs := prf8) (n := 0x80) hp8
        (by sep_frame; exact .rfl) ?_
      refine reaches_demote_ptsTo (addr := sp + 0x7770#64) (bs := prf8) (n := 0x80) hp8
        (by sep_frame; exact .rfl) ?_
      have hm860 : (ptsToUninit (sp + 0x860#64) 0x40 ∗ ptsToUninit (sp + 0x8a0#64) 0x160) =
          ptsToUninit (sp + 0x860#64) 0x1a0 := by
        simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (uninit_split_off sp 0x860 0x40 0x160).symm
      refine Reaches.mono_pre ?_ (hNext rbSp hb8 hr8)
      dsimp only [kyberE2SpillRegion, kyberE2Spill30Slots, rbMid']
      sep_rw [hm860]; sep_perm

end SubCombineE2

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0
