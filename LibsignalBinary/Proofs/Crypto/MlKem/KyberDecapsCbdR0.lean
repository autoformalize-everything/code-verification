/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep

/-!
# `rHat` Gather, `.rodata` Spill, & AdvSIMD `cbd2` Block (`KyberDecapsCbdR0`)

Proves:
1. `step_decaps_rhat_gather` (`+0x783c .. +0x7ab0`): gathers `prf0..3` into `[spF + 0x7770 .. 0x7970)`,
   spills the 22 `cbd2` `.rodata` constants (`cst16_off21d0 .. cst16_off2320`) to
   `kyberCbd2CstSlots spF` (`[spF + 0x8a0 .. 0xa00)`), and establishes `DecBinomConsts`.
2. `step_kyber_rhat_cbd2` (`+0x7ab0 .. +0x8088`): samples one `rHat` binomial polynomial into
   `ptsTo (spF + 0x38e0#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs)))` while preserving
   all hoisted `DecBinomConsts` GPRs (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdR0

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac Entails MachineRegs Reaches SepProp pers_dup ptsTo ptsToUninit regsOwn
  sepConj_assoc sepConj_mono sepConj_mono_left sepConj_mono_right subPState)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement ObjDataAtom RODataAtomLoaded)
open CryptoGames.MLKEM (Poly16 bytesToPoly16)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom
  cst16_off21d0Atom cst16_off21e0Atom cst16_off21f0Atom cst16_off2200Atom cst16_off2200AtomId
  cst16_off2210Atom cst16_off2220Atom cst16_off2220AtomId cst16_off2230Atom cst16_off2230AtomId
  cst16_off2240Atom cst16_off2240AtomId cst16_off2250Atom cst16_off2250AtomId
  cst16_off2260Atom cst16_off2260AtomId cst16_off2270Atom cst16_off2270AtomId
  cst16_off2280Atom cst16_off2280AtomId cst16_off2290Atom cst16_off2290AtomId
  cst16_off22a0Atom cst16_off22a0AtomId cst16_off22b0Atom cst16_off22b0AtomId
  cst16_off22c0Atom cst16_off22c0AtomId cst16_off22d0Atom cst16_off22d0AtomId
  cst16_off22e0Atom cst16_off22e0AtomId cst16_off22f0Atom cst16_off22f0AtomId
  cst16_off2300Atom cst16_off2300AtomId cst16_off2310Atom cst16_off2310AtomId
  cst16_off2320Atom cst16_off2320AtomId
  libcrux_ml_kem_cst16_off460Atom libcrux_ml_kem_cst16_off470Atom
  libcrux_ml_kem_cst16_off480Atom libcrux_ml_kem_cst16_off490Atom
  libcrux_ml_kem_cst16_off4a0Atom libcrux_ml_kem_cst16_off4b0Atom
  libcrux_ml_kem_cst16_off4c0Atom libcrux_ml_kem_cst16_off4d0Atom
  libcrux_ml_kem_cst16_off4e0Atom libcrux_ml_kem_cst16_off4f0Atom
  libcrux_ml_kem_cst16_off500Atom libcrux_ml_kem_cst16_off510Atom
  libcrux_ml_kem_cst16_off520Atom libcrux_ml_kem_cst16_off530Atom
  libcrux_ml_kem_cst16_off540Atom libcrux_ml_kem_cst16_off550Atom
  libcrux_ml_kem_cst16_off560Atom libcrux_ml_kem_cst16_off570Atom
  libcrux_ml_kem_cst16_off580Atom libcrux_ml_kem_cst16_off590Atom
  libcrux_ml_kem_cst16_off5a0Atom libcrux_ml_kem_cst16_off5b0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  PolyVec128 vec128ToPoly16_polyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (
  neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len zetaAtom
  uninitSlots ptsToUninit_eq_uninitSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (
  KyberDecapsRodataCtx
  cst16_off21d0_word128 cst16_off21e0_word128 cst16_off21f0_word128 cst16_off2200_word128
  cst16_off2210_word128 cst16_off2220_word128 cst16_off2230_word128 cst16_off2240_word128
  cst16_off2250_word128 cst16_off2260_word128 cst16_off2270_word128 cst16_off2280_word128
  cst16_off2290_word128 cst16_off22a0_word128 cst16_off22b0_word128 cst16_off22c0_word128
  cst16_off22d0_word128 cst16_off22e0_word128 cst16_off22f0_word128 cst16_off2300_word128
  cst16_off2310_word128 cst16_off2320_word128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (
  poly32Bytes poly32Bytes_length bytesToPoly16_poly32Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom (DecBinomConsts)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (vec32ToBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (
  hwCbd2PartA hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (
  step_subAtom_lift_regs ptsTo_split128_64)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (
  oct_128_ptsTo rw_sep_at forget_ptsTo_at)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (Kyber1024LoadedCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  checkSubCodeAtom codeAtomLoaded_subAtom roDataAtomLoaded_shiftAtomPl_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0 (kyberCbd2CstSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  fin2_cases pass_hNext samplePolyCbd2_size
  cbdRhatPartARegs cbdUninit32 ptsToUninit_eq_cbdUninit32
  cbdHalfSlots cbdPoly32Slots cbdPoly32Slots_eq_ptsTo_vec32
  cbd2CstSlotsDec cbdRhatScratch26Uninit ptsToUninit_eq_cbdRhatScratch26
  cbd_two_halves_generic)

/-! ## 1. Pure Polynomial & Constant-Slot Bridges -/

theorem polyBounded16_2_to_3 {p : Poly16} (h : PolyBounded16 2 p) : PolyBounded16 3 p :=
  ⟨h.1, fun i hi => by have := h.2 i hi; omega⟩

theorem vec32ToBytes_eq_poly32Bytes (v : Fin 32 → BitVec 128) :
    vec32ToBytes v = poly32Bytes v := by
  have hfr : List.finRange 32 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
       16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by decide
  dsimp only [vec32ToBytes, poly32Bytes]
  rw [hfr]
  dsimp only [List.map, List.flatten, Fin.ofNat, Nat.reduceMod]
  simp only [List.append_eq, List.append_assoc, List.append_nil]

theorem bytesToPoly16_poly32Bytes_polyVec128 {p : Poly16} (hp : p.size = 256) :
    bytesToPoly16 (poly32Bytes (PolyVec128 p)) = p := by
  rw [bytesToPoly16_poly32Bytes, vec128ToPoly16_polyVec128 hp]

theorem kyberCbd2CstSlots_eq_decRodata (sp : BitVec 64) :
    (ptsTo (sp + 0x8a0#64) .full (leBytes128 (word128OfBytesLE cst16_off2320Atom.bytes 0)) ∗
     ptsTo (sp + 0x8b0#64) .full (leBytes128 (word128OfBytesLE cst16_off2310Atom.bytes 0)) ∗
     ptsTo (sp + 0x8c0#64) .full (leBytes128 (word128OfBytesLE cst16_off2300Atom.bytes 0)) ∗
     ptsTo (sp + 0x8d0#64) .full (leBytes128 (word128OfBytesLE cst16_off22f0Atom.bytes 0)) ∗
     ptsTo (sp + 0x8e0#64) .full (leBytes128 (word128OfBytesLE cst16_off22e0Atom.bytes 0)) ∗
     ptsTo (sp + 0x8f0#64) .full (leBytes128 (word128OfBytesLE cst16_off22d0Atom.bytes 0)) ∗
     ptsTo (sp + 0x900#64) .full (leBytes128 (word128OfBytesLE cst16_off22c0Atom.bytes 0)) ∗
     ptsTo (sp + 0x910#64) .full (leBytes128 (word128OfBytesLE cst16_off22b0Atom.bytes 0)) ∗
     ptsTo (sp + 0x920#64) .full (leBytes128 (word128OfBytesLE cst16_off22a0Atom.bytes 0)) ∗
     ptsTo (sp + 0x930#64) .full (leBytes128 (word128OfBytesLE cst16_off2290Atom.bytes 0)) ∗
     ptsTo (sp + 0x940#64) .full (leBytes128 (word128OfBytesLE cst16_off2280Atom.bytes 0)) ∗
     ptsTo (sp + 0x950#64) .full (leBytes128 (word128OfBytesLE cst16_off2270Atom.bytes 0)) ∗
     ptsTo (sp + 0x960#64) .full (leBytes128 (word128OfBytesLE cst16_off2260Atom.bytes 0)) ∗
     ptsTo (sp + 0x970#64) .full (leBytes128 (word128OfBytesLE cst16_off2240Atom.bytes 0)) ∗
     ptsTo (sp + 0x980#64) .full (leBytes128 (word128OfBytesLE cst16_off2210Atom.bytes 0)) ∗
     ptsTo (sp + 0x990#64) .full (leBytes128 (word128OfBytesLE cst16_off2200Atom.bytes 0)) ∗
     ptsTo (sp + 0x9a0#64) .full (leBytes128 (word128OfBytesLE cst16_off21f0Atom.bytes 0)) ∗
     ptsTo (sp + 0x9b0#64) .full (leBytes128 (word128OfBytesLE cst16_off21e0Atom.bytes 0)) ∗
     ptsTo (sp + 0x9c0#64) .full (leBytes128 (word128OfBytesLE cst16_off21d0Atom.bytes 0)) ∗
     ptsTo (sp + 0x9d0#64) .full (leBytes128 (word128OfBytesLE cst16_off2250Atom.bytes 0)) ∗
     ptsTo (sp + 0x9e0#64) .full (leBytes128 (word128OfBytesLE cst16_off2230Atom.bytes 0)) ∗
     ptsTo (sp + 0x9f0#64) .full (leBytes128 (word128OfBytesLE cst16_off2220Atom.bytes 0))) =
    kyberCbd2CstSlots sp := by
  dsimp only [kyberCbd2CstSlots, cbd2CstSlotsDec, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  have heq (a b : ObjDataAtom)
      (h : word128OfBytesLE a.bytes 0 = word128OfBytesLE b.bytes 0 := by decide +kernel) := h
  rw [heq cst16_off2320Atom libcrux_ml_kem_cst16_off5b0Atom,
      heq cst16_off2310Atom libcrux_ml_kem_cst16_off5a0Atom,
      heq cst16_off2300Atom libcrux_ml_kem_cst16_off590Atom,
      heq cst16_off22f0Atom libcrux_ml_kem_cst16_off580Atom,
      heq cst16_off22e0Atom libcrux_ml_kem_cst16_off570Atom,
      heq cst16_off22d0Atom libcrux_ml_kem_cst16_off560Atom,
      heq cst16_off22c0Atom libcrux_ml_kem_cst16_off550Atom,
      heq cst16_off22b0Atom libcrux_ml_kem_cst16_off540Atom,
      heq cst16_off22a0Atom libcrux_ml_kem_cst16_off530Atom,
      heq cst16_off2290Atom libcrux_ml_kem_cst16_off520Atom,
      heq cst16_off2280Atom libcrux_ml_kem_cst16_off510Atom,
      heq cst16_off2270Atom libcrux_ml_kem_cst16_off500Atom,
      heq cst16_off2260Atom libcrux_ml_kem_cst16_off4f0Atom,
      heq cst16_off2240Atom libcrux_ml_kem_cst16_off4d0Atom,
      heq cst16_off2210Atom libcrux_ml_kem_cst16_off4a0Atom,
      heq cst16_off2200Atom libcrux_ml_kem_cst16_off490Atom,
      heq cst16_off21f0Atom libcrux_ml_kem_cst16_off480Atom,
      heq cst16_off21e0Atom libcrux_ml_kem_cst16_off470Atom,
      heq cst16_off21d0Atom libcrux_ml_kem_cst16_off460Atom,
      heq cst16_off2250Atom libcrux_ml_kem_cst16_off4e0Atom,
      heq cst16_off2230Atom libcrux_ml_kem_cst16_off4c0Atom,
      heq cst16_off2220Atom libcrux_ml_kem_cst16_off4b0Atom]

/-! ## 2. Fast Slice, Uninit-Materialization, Pair-Slot, & `rHat` Gather (`+0x783c .. +0x7ab0`) -/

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

private theorem reaches_uninit16_to_vec {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ v : BitVec 128, Reaches onExit pc (ptsTo addr .full (leBytes128 v) ∗ P) post) :
    Reaches onExit pc (ptsToUninit addr 16 ∗ P) post :=
  AtomSep.Reaches.materialize_uninit addr 16 fun bs hbs => by
    have hle : leBytes128 (word128OfBytesLE bs 0) = bs := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
          List.take_of_length_le (Nat.le_of_eq hbs)]
    simpa only [hle] using h (word128OfBytesLE bs 0)

private def vec16N (sp : BitVec 64) (off : Nat) (f : Nat → BitVec 128) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 => ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (f 0)) ∗
             vec16N sp (off + 16) (fun k => f (k + 1)) n

private theorem reaches_uninitSlots16_to_vec16N {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {off n : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ f : Nat → BitVec 128, Reaches onExit pc (vec16N sp off f n ∗ P) post) :
    Reaches onExit pc (uninitSlots sp off 16 n ∗ P) post := by
  induction n generalizing off P with
  | zero => exact h (fun _ => 0#128)
  | succ m ih =>
    dsimp only [uninitSlots]
    refine Reaches.mono_pre (by rw [AtomSep.sepConj_assoc]; exact Entails.refl _)
      (reaches_uninit16_to_vec fun v =>
        Reaches.mono_pre (by sep_perm)
          (ih (off := off + 16) (P := ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 v) ∗ P) fun f =>
            Reaches.mono_pre (by dsimp only [vec16N]; sep_perm)
              (h (fun k => match k with | 0 => v | k' + 1 => f k'))))

private theorem forget_vec16_at {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {v : BitVec 128} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit addr 16 ∗ R) post)
    (hp : P ⊢ ptsTo addr .full (leBytes128 v) ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  refine forget_ptsTo_at (addr := addr) (bs := leBytes128 v) ?_ hp
  simpa only [AtomSep.length_leBytes128] using hcont

private theorem cbdUninit32_eq_uninitSlots16 (sp : BitVec 64) (off : Nat) :
    cbdUninit32 sp off = uninitSlots sp off 16 32 := by
  dsimp only [cbdUninit32, uninitSlots]
  simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]

private theorem reaches_cbdRhatScratch26_to_vecs {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {off : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (f1 f2 : Nat → BitVec 128) (v130 : BitVec 128),
      Reaches onExit pc
        (vec16N sp (off + 0x010) f1 17 ∗
          ptsTo (sp + BitVec.ofNat 64 (off + 0x130)) .full (leBytes128 v130) ∗
          vec16N sp (off + 0x170) f2 3 ∗
          ptsToUninit (sp + BitVec.ofNat 64 (off + 0x150)) 32 ∗ P) post) :
    Reaches onExit pc (cbdRhatScratch26Uninit sp off ∗ P) post := by
  have heq : cbdRhatScratch26Uninit sp off =
      (uninitSlots sp (off + 0x010) 16 17 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (off + 0x130)) 16 ∗
        uninitSlots sp (off + 0x170) 16 3 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (off + 0x150)) 32) := by
    dsimp only [cbdRhatScratch26Uninit, uninitSlots]
    simp only [AtomSep.sepConj_emp, Nat.add_assoc, Nat.reduceAdd, AtomSep.sepConj_assoc]
  rw [heq]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninitSlots16_to_vec16N (off := off + 0x010) (n := 17) fun f1 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16_to_vec (addr := sp + BitVec.ofNat 64 (off + 0x130)) fun v130 =>
          Reaches.mono_pre (by sep_frame; exact Entails.refl _)
            (reaches_uninitSlots16_to_vec16N (off := off + 0x170) (n := 3) fun f2 =>
              Reaches.mono_pre (by sep_perm) (h f1 f2 v130))))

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

private def decRhatGatherAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5611 }
    align := 4
    bytes := slice_atom_bytes% kyberDecapsNeonAtom 0x783c 0x0274
    relocs := slice_atom_relocs% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom 0x783c 0x0274 }

private theorem decRhatGatherAtom_ok :
    checkSubCodeAtom kyberDecapsNeonAtom decRhatGatherAtom 0x783c = true := by decide +kernel

private def gatherRodataA (plSub : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_off21d0Atom plSub ∗ RODataAtomLoaded cst16_off21e0Atom plSub ∗
  RODataAtomLoaded cst16_off21f0Atom plSub ∗ RODataAtomLoaded cst16_off2210Atom plSub

private def gatherRodataB (plSub : LinkPlacement) : SepProp :=
  RODataAtomLoaded cst16_off2200Atom plSub ∗ RODataAtomLoaded cst16_off2220Atom plSub ∗
  RODataAtomLoaded cst16_off2230Atom plSub ∗ RODataAtomLoaded cst16_off2240Atom plSub ∗
  RODataAtomLoaded cst16_off2250Atom plSub ∗ RODataAtomLoaded cst16_off2260Atom plSub ∗
  RODataAtomLoaded cst16_off2270Atom plSub ∗ RODataAtomLoaded cst16_off2280Atom plSub ∗
  RODataAtomLoaded cst16_off2290Atom plSub ∗ RODataAtomLoaded cst16_off22a0Atom plSub ∗
  RODataAtomLoaded cst16_off22b0Atom plSub ∗ RODataAtomLoaded cst16_off22c0Atom plSub ∗
  RODataAtomLoaded cst16_off22d0Atom plSub ∗ RODataAtomLoaded cst16_off22e0Atom plSub ∗
  RODataAtomLoaded cst16_off22f0Atom plSub ∗ RODataAtomLoaded cst16_off2300Atom plSub ∗
  RODataAtomLoaded cst16_off2310Atom plSub ∗ RODataAtomLoaded cst16_off2320Atom plSub

private theorem ctx_gatherRodata (pl : LinkPlacement) :
    let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id decRhatGatherAtom.id 0x783c
    Kyber1024LoadedCtx pl ⊢
      CodeAtomLoaded decRhatGatherAtom plSub ∗ gatherRodataA plSub ∗ gatherRodataB plSub := by
  intro plSub
  have hcode : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded decRhatGatherAtom plSub :=
    (by dsimp only [Kyber1024LoadedCtx]; sep_cancel :
      Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl).trans
      (codeAtomLoaded_subAtom decRhatGatherAtom_ok)
  have hro0 : Kyber1024LoadedCtx pl ⊢ KyberDecapsRodataCtx pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  have hro : KyberDecapsRodataCtx pl ⊢ gatherRodataA plSub ∗ gatherRodataB plSub := by
    dsimp only [KyberDecapsRodataCtx, gatherRodataA, gatherRodataB]
    repeat rw [roDataAtomLoaded_shiftAtomPl_eq]
    sep_cancel
  conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
  exact sepConj_mono hcode (hro0.trans hro)

private def RhatGatherMidRegs (plSub : LinkPlacement) (sp : BitVec 64)
    (prf1 prf2 : List (BitVec 8)) (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x0 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2260AtomId) ∧
  rb.x1 = sp + 0x7000#64 ∧ rb.x2 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2270AtomId) ∧
  rb.x3 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2280AtomId) ∧
  rb.x4 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2290AtomId) ∧
  rb.x5 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off22a0AtomId) ∧
  rb.x6 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off22b0AtomId) ∧
  rb.x7 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off22c0AtomId) ∧ rb.x8 = sp + 0x6760#64 ∧
  rb.x12 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2200AtomId) ∧
  rb.x14 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2220AtomId) ∧
  rb.x15 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2230AtomId) ∧
  rb.x16 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2240AtomId) ∧
  rb.x18 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2250AtomId) ∧ rb.x19 = sp + 0x38e0#64 ∧
  rb.x20 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off22d0AtomId) ∧
  rb.x21 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off22e0AtomId) ∧
  rb.x22 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off22f0AtomId) ∧
  rb.x23 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2300AtomId) ∧
  rb.x24 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2310AtomId) ∧
  rb.x25 = Arm64.Obj.pageOf (plSub.atomAddr cst16_off2320AtomId) ∧ rb.x29 = sp + 0x8830#64 ∧
  rb.simd.v0 = word128OfBytesLE cst16_off2210Atom.bytes 0 ∧
  rb.simd.v1 = word128OfBytesLE prf1 64 ∧ rb.simd.v2 = word128OfBytesLE prf2 96 ∧
  rb.simd.v3 = word128OfBytesLE prf2 112 ∧ rb.simd.v4 = word128OfBytesLE prf2 80 ∧
  rb.simd.v8 = word128OfBytesLE cst16_off21f0Atom.bytes 0 ∧
  rb.simd.v30 = word128OfBytesLE cst16_off21d0Atom.bytes 0 ∧
  rb.simd.v31 = word128OfBytesLE cst16_off21e0Atom.bytes 0

section GatherSetup
attribute [local irreducible]
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_decapsulateKj4_Kjc60_Kj600_Kj620_KB1F_KB1z_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB2k_KB2o_Kj640_EB8Atom
  Kyber1024LoadedCtx kyberCbd2CstSlots

private theorem step_dec_rhat_gather_a {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf0 prf1 prf2 prf3 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp) (hx19 : rb.x19 = sp + 0x38e0#64)
    (hx23 : rb.x23 = sp + 0x6750#64) (hx29 : rb.x29 = sp + 0x8830#64)
    (hp0 : prf0.length = 128) (hp1 : prf1.length = 128) (hp2 : prf2.length = 128)
    (hcont : ∀ rbMid : MachineRegs,
      RhatGatherMidRegs plSub sp prf1 prf2 rbMid →
      Reaches onExit (plSub.atomAddr decRhatGatherAtom.id + 0x128#64)
        (CodeAtomLoaded decRhatGatherAtom plSub ∗ gatherRodataA plSub ∗ regsOwn rbMid ∗
          ptsTo (sp + 0x7770#64) .full prf0 ∗
          ptsTo (sp + 0x77f0#64) .full (leBytes128 (word128OfBytesLE prf1 0)) ∗
          ptsTo (sp + 0x7800#64) .full (leBytes128 (word128OfBytesLE prf1 16)) ∗
          ptsTo (sp + 0x7810#64) .full (leBytes128 (word128OfBytesLE prf1 32)) ∗
          ptsTo (sp + 0x7820#64) .full (leBytes128 (word128OfBytesLE prf1 48)) ∗
          ptsToUninit (sp + 0x7830#64) 16 ∗
          ptsTo (sp + 0x7840#64) .full (leBytes128 (word128OfBytesLE prf1 80)) ∗
          ptsToUninit (sp + 0x7850#64) 16 ∗
          ptsTo (sp + 0x7860#64) .full (leBytes128 (word128OfBytesLE prf1 112)) ∗
          ptsTo (sp + 0x7870#64) .full (leBytes128 (word128OfBytesLE prf2 0)) ∗
          ptsTo (sp + 0x7880#64) .full (leBytes128 (word128OfBytesLE prf2 16)) ∗
          ptsTo (sp + 0x7890#64) .full (leBytes128 (word128OfBytesLE prf2 32)) ∗
          ptsTo (sp + 0x78a0#64) .full (leBytes128 (word128OfBytesLE prf2 48)) ∗
          ptsTo (sp + 0x78b0#64) .full (leBytes128 (word128OfBytesLE prf2 64)) ∗
          ptsToUninit (sp + 0x78c0#64) 16 ∗ ptsToUninit (sp + 0x78d0#64) 16 ∗
          ptsToUninit (sp + 0x78e0#64) 16 ∗
          ptsTo (sp + 0x78f0#64) .full (leBytes128 (word128OfBytesLE prf3 0)) ∗
          ptsToUninit (sp + 0x7900#64) 16 ∗ ptsToUninit (sp + 0x7910#64) 16 ∗
          ptsToUninit (sp + 0x7920#64) 16 ∗
          ptsTo (sp + 0x7930#64) .full (leBytes128 (word128OfBytesLE prf3 64)) ∗
          ptsToUninit (sp + 0x7940#64) 16 ∗ ptsToUninit (sp + 0x7950#64) 16 ∗
          ptsToUninit (sp + 0x7960#64) 16 ∗
          ptsTo (sp + 0x38e0#64) .full (leBytes128 (word128OfBytesLE prf3 0)) ∗
          ptsTo (sp + 0x3920#64) .full (leBytes128 (word128OfBytesLE prf3 64)) ∗
          ptsTo (sp + 0x8170#64) .full prf2 ∗
          ptsTo (sp + 0x8380#64) .full prf0 ∗
          ptsTo (sp + 0x84e0#64) .full prf1 ∗ R) post) :
    Reaches onExit (plSub.atomAddr decRhatGatherAtom.id + 0#64)
      (CodeAtomLoaded decRhatGatherAtom plSub ∗ gatherRodataA plSub ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x7770#64) 0x200 ∗
        ptsTo (sp + 0x38e0#64) .full (leBytes128 (word128OfBytesLE prf3 0)) ∗
        ptsTo (sp + 0x3920#64) .full (leBytes128 (word128OfBytesLE prf3 64)) ∗
        ptsTo (sp + 0x8170#64) .full prf2 ∗
        ptsTo (sp + 0x8380#64) .full prf0 ∗
        ptsTo (sp + 0x84e0#64) .full prf1 ∗ R) post := by
  rw [ptsToUninit_eq_uninitSlots sp 0x7770 16 32 (by decide),
      oct_128_ptsTo sp 0x8380 .full hp0, oct_128_ptsTo sp 0x84e0 .full hp1,
      oct_128_ptsTo sp 0x8170 .full hp2]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninitSlots16_to_vec16N (off := 0x7770) (n := 32) fun f => ?_)
  dsimp only [vec16N, gatherRodataA, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  simp only [AtomSep.sepConj_emp, AtomSep.sepConj_assoc]
  rw [show rb = { rb with
        sp := sp, x19 := sp + 0x38e0#64, x23 := sp + 0x6750#64, x29 := sp + 0x8830#64 }
      by cases rb; simp_all]
  ntt768_chunk_steps (chunk := 32, maxChunks := 4) to 0x128
  refine bind_regs_code fun rbMid hrbMid => ?_
  refine forget_vec16_at (addr := sp + 0x7830#64) (v := f 12) ?_
  refine forget_vec16_at (addr := sp + 0x7850#64) (v := f 14) ?_
  refine forget_vec16_at (addr := sp + 0x78c0#64) (v := f 21) ?_
  refine forget_vec16_at (addr := sp + 0x78d0#64) (v := f 22) ?_
  refine forget_vec16_at (addr := sp + 0x78e0#64) (v := f 23) ?_
  refine forget_vec16_at (addr := sp + 0x7900#64) (v := f 25) ?_
  refine forget_vec16_at (addr := sp + 0x7910#64) (v := f 26) ?_
  refine forget_vec16_at (addr := sp + 0x7920#64) (v := f 27) ?_
  refine forget_vec16_at (addr := sp + 0x7940#64) (v := f 29) ?_
  refine forget_vec16_at (addr := sp + 0x7950#64) (v := f 30) ?_
  refine forget_vec16_at (addr := sp + 0x7960#64) (v := f 31) ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x7770 .full hp0).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x8380 .full hp0).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x84e0 .full hp1).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x8170 .full hp2).symm ?_
  have hmid : RhatGatherMidRegs plSub sp prf1 prf2 rbMid := by
    rw [hrbMid]; unfold RhatGatherMidRegs; dsimp only
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    change (sp + 26448#64) + 16#64 = sp + 26464#64; rw [BitVec.add_assoc]; rfl
  exact Reaches.mono_pre (by dsimp only [gatherRodataA]; sep_perm) (hcont rbMid hmid)

private theorem step_dec_rhat_gather_b {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rbMid : MachineRegs) {sp : BitVec 64} {prf1 prf2 prf3 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0)
    (hmid : RhatGatherMidRegs plSub sp prf1 prf2 rbMid)
    (hp1 : prf1.length = 128) (hp2 : prf2.length = 128) (hp3 : prf3.length = 128)
    (hcont : ∀ rbOut : MachineRegs,
      DecBinomConsts rbOut →
      rbOut.sp = sp → rbOut.x1 = sp + 0x7770#64 → rbOut.x8 = sp + 0x6760#64 →
      rbOut.x17 = 0#64 → rbOut.x19 = sp + 0x38e0#64 →
      rbOut.x23 = plSub.atomAddr zetaAtom.id → rbOut.x29 = sp + 0x8830#64 →
      Reaches onExit (plSub.atomAddr decRhatGatherAtom.id + 0x274#64)
        (CodeAtomLoaded decRhatGatherAtom plSub ∗ gatherRodataB plSub ∗ regsOwn rbOut ∗
          kyberCbd2CstSlots sp ∗
          ptsTo (sp + 0x38e0#64) .full prf3 ∗
          ptsTo (sp + 0x77f0#64) .full prf1 ∗
          ptsTo (sp + 0x7870#64) .full prf2 ∗
          ptsTo (sp + 0x78f0#64) .full prf3 ∗
          ptsTo (sp + 0x8540#64) .full (leBytes128 (word128OfBytesLE prf1 96)) ∗ R) post) :
    Reaches onExit (plSub.atomAddr decRhatGatherAtom.id + 0x128#64)
      (CodeAtomLoaded decRhatGatherAtom plSub ∗ gatherRodataB plSub ∗ regsOwn rbMid ∗
        ptsToUninit (sp + 0x8a0#64) 0x160 ∗
        ptsTo (sp + 0x38e0#64) .full prf3 ∗
        ptsTo (sp + 0x8540#64) .full (leBytes128 (word128OfBytesLE prf1 96)) ∗
        ptsTo (sp + 0x77f0#64) .full (leBytes128 (word128OfBytesLE prf1 0)) ∗
        ptsTo (sp + 0x7800#64) .full (leBytes128 (word128OfBytesLE prf1 16)) ∗
        ptsTo (sp + 0x7810#64) .full (leBytes128 (word128OfBytesLE prf1 32)) ∗
        ptsTo (sp + 0x7820#64) .full (leBytes128 (word128OfBytesLE prf1 48)) ∗
        ptsToUninit (sp + 0x7830#64) 16 ∗
        ptsTo (sp + 0x7840#64) .full (leBytes128 (word128OfBytesLE prf1 80)) ∗
        ptsToUninit (sp + 0x7850#64) 16 ∗
        ptsTo (sp + 0x7860#64) .full (leBytes128 (word128OfBytesLE prf1 112)) ∗
        ptsTo (sp + 0x7870#64) .full (leBytes128 (word128OfBytesLE prf2 0)) ∗
        ptsTo (sp + 0x7880#64) .full (leBytes128 (word128OfBytesLE prf2 16)) ∗
        ptsTo (sp + 0x7890#64) .full (leBytes128 (word128OfBytesLE prf2 32)) ∗
        ptsTo (sp + 0x78a0#64) .full (leBytes128 (word128OfBytesLE prf2 48)) ∗
        ptsTo (sp + 0x78b0#64) .full (leBytes128 (word128OfBytesLE prf2 64)) ∗
        ptsToUninit (sp + 0x78c0#64) 16 ∗ ptsToUninit (sp + 0x78d0#64) 16 ∗
        ptsToUninit (sp + 0x78e0#64) 16 ∗
        ptsTo (sp + 0x78f0#64) .full (leBytes128 (word128OfBytesLE prf3 0)) ∗
        ptsToUninit (sp + 0x7900#64) 16 ∗ ptsToUninit (sp + 0x7910#64) 16 ∗
        ptsToUninit (sp + 0x7920#64) 16 ∗
        ptsTo (sp + 0x7930#64) .full (leBytes128 (word128OfBytesLE prf3 64)) ∗
        ptsToUninit (sp + 0x7940#64) 16 ∗ ptsToUninit (sp + 0x7950#64) 16 ∗
        ptsToUninit (sp + 0x7960#64) 16 ∗ R) post := by
  rcases hmid with ⟨hsp, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx12, hx14, hx15, hx16,
    hx18, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx29,
    hv0, hv1, hv2, hv3, hv4, hv8, hv30, hv31⟩
  rw [ptsToUninit_eq_uninitSlots sp 0x8a0 16 22 (by decide), oct_128_ptsTo sp 0x38e0 .full hp3]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x8a0) (n := 22) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x7830#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x7850#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x78c0#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x78d0#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x78e0#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x7900#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x7910#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x7920#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x7940#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x7950#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x7960#64) fun _ => ?_)
  dsimp only [vec16N, gatherRodataB, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  simp only [AtomSep.sepConj_emp, AtomSep.sepConj_assoc]
  cases rbMid; rename_i simd; cases simd
  dsimp only at hsp hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx12 hx14 hx15 hx16
  dsimp only at hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hv0 hv1 hv2 hv3 hv4 hv8 hv30 hv31
  rw [hsp]
  subst hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hx12 hx14 hx15 hx16
  subst hx18 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx29 hv0 hv1 hv2 hv3 hv4 hv8 hv30 hv31
  ntt768_chunk_steps (chunk := 32, maxChunks := 4) to 0x274
  refine bind_regs_code fun rbOut hrbOut => ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x77f0 .full hp1).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x7870 .full hp2).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x78f0 .full hp3).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x38e0 .full hp3).symm ?_
  refine rw_sep_at (kyberCbd2CstSlots_eq_decRodata sp) ?_
  have hcst : DecBinomConsts rbOut := by
    rw [hrbOut]; unfold DecBinomConsts; dsimp only
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx1_out : rbOut.x1 = sp + 0x7770#64 := by
    rw [hrbOut]; dsimp only
    change (sp + 28672#64) + 1904#64 = sp + 30576#64; rw [BitVec.add_assoc]; rfl
  have hx23_out : rbOut.x23 = plSub.atomAddr zetaAtom.id := by rw [hrbOut]; simp; rfl
  exact Reaches.mono_pre (by dsimp only [gatherRodataB]; sep_perm)
    (hcont rbOut hcst (by rw [hrbOut]) hx1_out (by rw [hrbOut]) (by rw [hrbOut])
      (by rw [hrbOut]) hx23_out (by rw [hrbOut]))

/-- Steps `kyberDecapsNeonAtom` `+0x783c .. +0x7ab0`: gathers `prf0..3` into `[0x7770..0x7970)`,
    spills `kyberCbd2CstSlots spF` (`[0x8a0..0xa00)`), demotes the 4 temporary PRF buffers, and
    sets `DecBinomConsts` + `x1 = spF + 0x7770`, `x8 = spF + 0x6760`, `x17 = 0`, `x23 = zetaAtom`. -/
theorem step_decaps_rhat_gather {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {spF : BitVec 64} {prf0 prf1 prf2 prf3 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0)
    (hrb_sp : rb.sp = spF) (hx19 : rb.x19 = spF + 0x38e0#64)
    (hx23 : rb.x23 = spF + 0x6750#64) (hx29 : rb.x29 = spF + 0x8830#64)
    (hp0 : prf0.length = 128) (hp1 : prf1.length = 128)
    (hp2 : prf2.length = 128) (hp3 : prf3.length = 128)
    (hcont : ∀ rb1 : MachineRegs,
      DecBinomConsts rb1 →
      rb1.sp = spF → rb1.x1 = spF + 0x7770#64 → rb1.x8 = spF + 0x6760#64 →
      rb1.x17 = 0#64 → rb1.x19 = spF + 0x38e0#64 →
      rb1.x23 = pl.atomAddr zetaAtom.id → rb1.x29 = spF + 0x8830#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x7ab0#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          kyberCbd2CstSlots spF ∗
          ptsToUninit (spF + 0x38e0#64) 0x80 ∗
          ptsTo (spF + 0x7770#64) .full prf0 ∗ ptsTo (spF + 0x77f0#64) .full prf1 ∗
          ptsTo (spF + 0x7870#64) .full prf2 ∗ ptsTo (spF + 0x78f0#64) .full prf3 ∗
          ptsToUninit (spF + 0x8170#64) 0x80 ∗ ptsToUninit (spF + 0x8380#64) 0x80 ∗
          ptsToUninit (spF + 0x84e0#64) 0x80 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x783c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsToUninit (spF + 0x8a0#64) 0x160 ∗
        ptsTo (spF + 0x38e0#64) .full prf3 ∗
        ptsToUninit (spF + 0x7770#64) 0x200 ∗
        ptsTo (spF + 0x8170#64) .full prf2 ∗
        ptsTo (spF + 0x8380#64) .full prf0 ∗
        ptsTo (spF + 0x84e0#64) .full prf1 ∗ R) post := by
  let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id decRhatGatherAtom.id 0x783c
  have hpers : Kyber1024LoadedCtx pl ⊢
      (CodeAtomLoaded decRhatGatherAtom plSub ∗ gatherRodataA plSub ∗ gatherRodataB plSub) ∗
        Kyber1024LoadedCtx pl := by
    conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
    exact sepConj_mono (ctx_gatherRodata pl) (.refl _)
  have hpc_in : pl.atomAddr kyberDecapsNeonAtom.id + 0x783c#64 =
      plSub.atomAddr decRhatGatherAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in, oct_128_ptsTo spF 0x38e0 .full hp3]
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono hpers (.refl _)) (by sep_frame; exact Entails.refl _))
    (step_dec_rhat_gather_a rb hsp_al hrb_sp hx19 hx23 hx29 hp0 hp1 hp2 fun rbMid hmid => ?_)
  refine rw_sep_at (oct_128_ptsTo spF 0x38e0 .full hp3).symm ?_
  refine Reaches.mono_pre
    (P' := gatherRodataA plSub ∗ _)
    (by sep_frame; exact Entails.refl _) ?_
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (gatherRodataA plSub) _) ?_
  refine forget_ptsTo_at (addr := spF + 0x8170#64) (bs := prf2) ?_
  refine forget_ptsTo_at (addr := spF + 0x8380#64) (bs := prf0) ?_
  rw [hp2, hp0, oct_128_ptsTo spF 0x84e0 .full hp1]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_dec_rhat_gather_b rbMid hsp_al hmid hp1 hp2 hp3
      fun rbOut hcst hsp' hx1' hx8' hx17' hx19' hx23' hx29' => ?_)
  have hpc_out : plSub.atomAddr decRhatGatherAtom.id + 0x274#64 =
      pl.atomAddr kyberDecapsNeonAtom.id + 0x7ab0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]
    exact AtomSep.atomAddr_add_off_add (pl.atomAddr kyberDecapsNeonAtom.id) 0x783c 0x274
  have hz_ne : plSub.atomAddr zetaAtom.id = pl.atomAddr zetaAtom.id :=
    shiftAtomPl_atomAddr_ne pl kyberDecapsNeonAtom.id decRhatGatherAtom.id zetaAtom.id 0x783c
  rw [hpc_out]
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (CodeAtomLoaded decRhatGatherAtom plSub) _) ?_
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (gatherRodataB plSub) _) ?_
  refine rw_sep_at (oct_128_ptsTo spF 0x84e0 .full hp1).symm ?_
  refine forget_ptsTo_at (addr := spF + 0x84e0#64) (bs := prf1) ?_
  refine forget_ptsTo_at (addr := spF + 0x38e0#64) (bs := prf3) ?_
  rw [hp1, hp3]
  exact Reaches.mono_pre (by sep_perm)
    (hcont rbOut hcst hsp' hx1' hx8' hx17' hx19' (hx23'.trans hz_ne) hx29')

end GatherSetup

/-! ## 3. `rHat` AdvSIMD `cbd2` Block (`+0x7ab0 .. +0x8088`, Sub-Atom `5610`) -/

private def kyberRhatCbdBytes : List (BitVec 8) :=
  slice_atom_bytes% kyberDecapsNeonAtom 0x7ab0 0x05d8

private theorem kyberRhatCbdBytes_eq :
    kyberRhatCbdBytes = (kyberDecapsNeonAtom.bytes.drop 0x7ab0).take 0x05d8 := fast_slice_eq rfl rfl

private def kyberRhatCbdSubAtom : CodeAtom := subAtom 5610 kyberRhatCbdBytes

private theorem kyberRhatCbdSub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded kyberRhatCbdSubAtom
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + 0x7ab0#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x05d8) kyberRhatCbdBytes_eq
    (by decide) (by decide) (by decide)
    (by rw [kyberDecapsNeonAtom_bytes_len]; omega) (by decide +kernel)

private theorem step_kyber_rhat_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8830#64) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + 0x01b4#64)
        (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
          regsOwn (cbdRhatPartARegs rb0 rbS (sp + 0x850#64) (curPtr + 0x40#64) bs64) ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ ptsTo curPtr .full bs64 ∗
          ptsTo (sp + 0x87e8#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x8a0 ∗
        ptsTo curPtr .full bs64 ∗ ptsToUninit (sp + 0x87e8#64) 8 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x8830#64, x9 := curPtr } := by
    cases rb0; simp_all
  dsimp only [kyberRhatCbdSubAtom]; rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd]
  ntt768_chunk_steps to 0x01b4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded (subAtom 5610 kyberRhatCbdBytes) plSub ∗
      regsOwn (cbdRhatPartARegs rb0 rbS (sp + 0x850#64) (curPtr + 0x40#64) bs64) ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ ptsTo curPtr .full bs64 ∗
      ptsTo (sp + 0x87e8#64) .full (leBytes64 rb0.x8) ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdRhatPartARegs; rw [hrsp, hr29]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
private theorem step_kyber_rhat_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp dstPtr x0In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8830#64)
    (hr19 : rb0.x19 = dstPtr) (hr0 : rb0.x0 = x0In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + 0x05d4#64)
        (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := x0In + 0x100#64, x2 := dstPtr + x0In, x9 := nextPtr,
            pstate := subPState (x0In + 0x100#64) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdRhatScratch26Uninit sp 0x700 ∗
          cbdHalfPairsPts (dstPtr + x0In) (hwCbd2OutVec bs64) ∗
          ptsToUninit (sp + 0x87e8#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
        regsOwn (cbdRhatPartARegs rb0 rbSA (sp + 0x850#64) nextPtr bs64) ∗
        cbd2CstSlotsDec sp 0x8a0 ∗ cbdRhatScratch26Uninit sp 0x700 ∗
        cbdHalfPairsUninit (dstPtr + x0In) ∗
        ptsTo (sp + 0x87e8#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x8830#64, x19 := dstPtr, x0 := x0In } := by
    cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdRhatScratch26_to_vecs (sp := sp) (off := 0x700) fun f1 f2 v130 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
      regsOwn (cbdRhatPartARegs rb0 rbSA (sp + 0x850#64) nextPtr bs64) ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ vec16N sp (0x700 + 0x010) f1 17 ∗
      ptsTo (sp + BitVec.ofNat 64 (0x700 + 0x130)) .full (leBytes128 v130) ∗
      vec16N sp (0x700 + 0x170) f2 3 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x700 + 0x150)) 32 ∗
      cbdHalfPairsUninit (dstPtr + x0In) ∗
      ptsTo (sp + 0x87e8#64) .full (leBytes64 rb0.x8) ∗ R) ?_
  dsimp only [kyberRhatCbdSubAtom]; unfold cbdRhatPartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsDec, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x05d4
  bupd_match_state [cbd2CstSlotsDec, cbdRhatScratch26Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded (subAtom 5610 kyberRhatCbdBytes) plSub ∗
      regsOwn { rb0 with
        x0 := x0In + 0x100#64, x2 := dstPtr + x0In, x9 := nextPtr,
        pstate := subPState (x0In + 0x100#64) 0x200#64,
        fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlotsDec sp 0x8a0 ∗ cbdRhatScratch26Uninit sp 0x700 ∗
      cbdHalfPairsPts (dstPtr + x0In) (hwCbd2OutVec bs64) ∗
      ptsToUninit (sp + 0x87e8#64) 8 ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_kyber_rhat_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8830#64)
    (hr19 : rb0.x19 = sp + 0x38e0#64) (hr0 : rb0.x0 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x2 := sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val), x9 := nextPtr,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdRhatScratch26Uninit sp 0x700 ∗
          cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsToUninit (sp + 0x87e8#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
        regsOwn (cbdRhatPartARegs rb0 rbSA (sp + 0x850#64) nextPtr bs64) ∗
        cbd2CstSlotsDec sp 0x8a0 ∗ cbdRhatScratch26Uninit sp 0x700 ∗
        cbdHalfSlots sp (0x38e0 + 0x100 * half.val) initH ∗
        ptsTo (sp + 0x87e8#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  have hdst : (sp + 0x38e0#64) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x38e0 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_kyber_rhat_partB_core rb0 rbSA bs64 hsp hrsp hr29 hr19 hr0 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hNext ⊢
    dsimp only [kyberRhatCbdSubAtom]
    sym_branch hbr
    dsimp only [kyberRhatCbdSubAtom, Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

private theorem step_kyber_rhat_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8830#64) (hr19 : rb0.x19 = sp + 0x38e0#64)
    (hr0 : rb0.x0 = BitVec.ofNat 64 (0x100 * half.val)) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x2 := sp + BitVec.ofNat 64 (0x38e0 + 0x100 * half.val), x9 := curPtr + 0x40#64,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x8a0 ∗ cbdRhatScratch26Uninit sp 0x700 ∗
          cbdHalfSlots sp (0x38e0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr .full bs64 ∗ ptsToUninit (sp + 0x87e8#64) 8 ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x8a0 ∗ cbdRhatScratch26Uninit sp 0x700 ∗
        cbdHalfSlots sp (0x38e0 + 0x100 * half.val) initH ∗
        ptsTo curPtr .full bs64 ∗ ptsToUninit (sp + 0x87e8#64) 8 ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_kyber_rhat_partA
      (R := cbdRhatScratch26Uninit sp 0x700 ∗ cbdHalfSlots sp (0x38e0 + 0x100 * half.val) initH ∗ R)
      rb0 hsp hrsp hr29 hr9 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_perm)
        (step_kyber_rhat_partB half (nextPtr := curPtr + 0x40#64) (R := ptsTo curPtr .full bs64 ∗ R)
          rb0 rbSA bs64 initH hsp hrsp hr29 hr19 hr0 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

section SubCombine
attribute [local irreducible]
  cbd2CstSlotsDec cbdRhatScratch26Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  hwCbd2OutVec neonCbd2Poly16 PolyVec128

private theorem step_kyber_rhat_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8830#64)
    (hr19 : rb0.x19 = sp + 0x38e0#64) (hr1 : rb0.x1 = inPtr)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id + 0x0090#64)
        (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗
          regsOwn { rb0 with
            x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64,
            pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x38e0 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x38e0 + 0x100) (fun _ => 0#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kyberRhatCbdSubAtom.id)
      (CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp 0x38e0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x8830#64, x19 := sp + 0x38e0#64, x1 := inPtr } := by
    cases rb0; simp_all
  rw [cbdUninit32_eq_uninitSlots16]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N fun f => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberRhatCbdSubAtom plSub ∗ regsOwn rb0 ∗ vec16N sp 0x38e0 f 32 ∗ R) ?_
  dsimp only [kyberRhatCbdSubAtom]; rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x0090
  bupd_match_state [cbdHalfSlots] (fun rbH =>
    CodeAtomLoaded (subAtom 5610 kyberRhatCbdBytes) plSub ∗
      regsOwn { rb0 with
        x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64,
        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x38e0 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x38e0 + 0x100) (fun _ => 0#128) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; dsimp only [kyberRhatCbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

/-- Full `rHat` `cbd2` block (`+0x7ab0` -> `+0x8088`), preserving all hoisted `DecBinomConsts` GPRs
    and writing `poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))` at `sp + 0x38e0#64`. -/
theorem step_kyber_rhat_cbd2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {bs : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x8830#64)
    (hr19 : rb0.x19 = sp + 0x38e0#64) (hr1 : rb0.x1 = inPtr) (hbs : bs.length = 128)
    (hNext : ∀ rbS' : MachineRegs,
      PolyBounded16 3 (neonCbd2Poly16 bs) →
      PolyRepresents (neonCbd2Poly16 bs) (samplePolyCbd2 bs) →
      (samplePolyCbd2 bs).size = 256 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x8088#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
          regsOwn { rb0 with
            x0 := 0x200#64, x2 := sp + 0x39e0#64, x9 := inPtr + 0x80#64,
            x18 := rb0.x17 + 1#64,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          kyberCbd2CstSlots sp ∗ ptsToUninit (sp + 0x700#64) 0x1a0 ∗
          ptsTo (sp + 0x38e0#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
          ptsTo inPtr .full bs ∗
          ptsToUninit (sp + 0x87e8#64) 8 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x7ab0#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗
        regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ ptsToUninit (sp + 0x700#64) 0x1a0 ∗
        ptsToUninit (sp + 0x38e0#64) 0x200 ∗ ptsTo inPtr .full bs ∗
        ptsToUninit (sp + 0x87e8#64) 8 ∗ R) post := by
  have ⟨hbnd2, hrep2⟩ := neonCbd2Poly16_spec hbs
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hp80 : (inPtr + 0x40#64) + 0x40#64 = inPtr + 0x80#64 := by rw [BitVec.add_assoc]; rfl
  rw [ptsToUninit_eq_cbdRhatScratch26 sp 0x700, ptsToUninit_eq_cbdUninit32 sp 0x38e0]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded kyberDecapsNeonAtom pl ∗
      (regsOwn rb0 ∗ kyberCbd2CstSlots sp ∗ cbdRhatScratch26Uninit sp 0x700 ∗
        cbdUninit32 sp 0x38e0 ∗ ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x87e8#64) 8) ∗
      (ptsToUninit (sp + 0x700#64) 16 ∗ ptsToUninit (sp + 0x820#64) 16 ∗
        ptsToUninit (sp + 0x840#64) 16 ∗ R)) ?_
  refine step_subAtom_lift_regs (len := 0x05d8)
    (ExitPre := fun rbS' =>
      regsOwn { rb0 with
        x0 := 0x200#64, x2 := sp + 0x39e0#64, x9 := inPtr + 0x80#64, x18 := rb0.x17 + 1#64,
        pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
      kyberCbd2CstSlots sp ∗ cbdRhatScratch26Uninit sp 0x700 ∗
      cbdPoly32Slots sp 0x38e0 (PolyVec128 (neonCbd2Poly16 bs)) ∗
      ptsTo inPtr .full bs ∗ ptsToUninit (sp + 0x87e8#64) 8)
    (kyberRhatCbdSub_loaded pl) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbS' => ?_
  · refine Reaches.mono_pre (by dsimp only [kyberRhatCbdSubAtom, kyberCbd2CstSlots]; sep_perm)
      (cbd_two_halves_generic (Cst := cbd2CstSlotsDec sp 0x8a0)
        (Scratch := cbdRhatScratch26Uninit sp 0x700)
        (Extra := ptsToUninit (sp + 0x87e8#64) 8) (inPtr := inPtr) (R := R')
        (mkInit := fun rbH => { rb0 with
          x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64,
          pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd })
        (mkH0 := fun rb0' => { rb0 with
          x0 := 0x100#64, x2 := sp + 0x38e0#64, x9 := inPtr + 0x40#64, x18 := rb0.x17 + 1#64,
          pstate := subPState 0x100#64 0x200#64, fpsr := rb0'.fpsr, simd := rb0'.simd })
        (mkH1 := fun rb1' => { rb0 with
          x0 := 0x200#64, x2 := sp + 0x39e0#64, x9 := inPtr + 0x80#64, x18 := rb0.x17 + 1#64,
          pstate := rb1'.pstate, fpsr := rb1'.fpsr, simd := rb1'.simd })
        hbs
        (fun R'' h => step_kyber_rhat_zero rb0 hsp hrsp hr29 hr19 hr1 h)
        (fun rbH R'' h => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm)
          (step_kyber_rhat_half ⟨0, by decide⟩ (curPtr := inPtr) (R := R'')
            ({ rb0 with x0 := 0#64, x9 := inPtr, x18 := rb0.x17 + 1#64,
                        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd })
            (fun _ => 0#128) hsp hrsp hr29 hr19 rfl rfl ht64
            fun r => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm) (h r)))
        (fun rb0' R'' h => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; sep_perm)
          (step_kyber_rhat_half ⟨1, by decide⟩ (curPtr := inPtr + 0x40#64) (R := R'')
            ({ rb0 with x0 := 0x100#64, x2 := sp + 0x38e0#64, x9 := inPtr + 0x40#64,
                        x18 := rb0.x17 + 1#64, pstate := subPState 0x100#64 0x200#64,
                        fpsr := rb0'.fpsr, simd := rb0'.simd })
            (fun _ => 0#128) hsp hrsp hr29 hr19 rfl rfl hd64
            fun r => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; rw [hp80]; sep_perm)
              (h { r with pstate := subPState 0x200#64 0x200#64 })))
        (fun rb1' => Reaches.mono_pre (by dsimp only [kyberRhatCbdSubAtom, kyberCbd2CstSlots]; sep_perm) (hDone rb1')))
  · rw [cbdPoly32Slots_eq_ptsTo_vec32 sp 0x38e0, vec32ToBytes_eq_poly32Bytes]
    have h700 : (ptsToUninit (sp + 0x700#64) 16 ∗ ptsToUninit (sp + 0x820#64) 16 ∗
        ptsToUninit (sp + 0x840#64) 16 ∗ cbdRhatScratch26Uninit sp 0x700) =
        ptsToUninit (sp + 0x700#64) 0x1a0 := by
      simpa only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat] using (ptsToUninit_eq_cbdRhatScratch26 sp 0x700).symm
    refine Reaches.mono_pre ?_ (hNext rbS' (polyBounded16_2_to_3 hbnd2) hrep2 (samplePolyCbd2_size bs))
    rw [← h700]; sep_perm

end SubCombine

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdR0
