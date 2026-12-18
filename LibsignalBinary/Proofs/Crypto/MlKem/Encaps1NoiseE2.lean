/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase

/-!
# `encapsulate1` Phase 3 (`e1[0..2]` & `e2` PRF + NEON `cbd2` + Spill, `Encaps1NoiseE2`)

Proves offsets `+0x4bfc .. +0x5c4c` of `encapsulate1SerializedAtom` (`memset`, `SHAKE-256` PRF
for `coins || [3..6]`, `AutoCbdEngine`-backed NEON `cbd2` loops for `e1[0..2]` and `e2`, reverse
spill into `e2SpillSlots`, and `u` zeroing), exporting `step_ser_phase3_e1e2` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseE2

open Arm64 (leBytes128 word128OfBytesLE word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs Entails Reaches AbiCallOk CalleeSavedPreserved StackBelow
  subPState regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded relocSiteAt)
open VerifiedLibraries.MuslRust (memsetUninitSpec memsetUninitSpec_frameX30 memset_uninit_sym_ok)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16 zeroPoly samplePolyCbd2 sampleVecCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1Placement Encaps1LoadedCtx ctx_memset ctx_keccak cbd2CstSlots
  vecSlotsFrom polySlots128 uninitSlots16 ptsToUninit_eq_uninitSlots16 e2RevSlotsFrom e2SpillSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccakSlicePairBytes_length
  keccak2_136_1fSpec keccak2_136_1fSpec_frameX30 keccak2_136_1fSingleSpec keccak2_136_1fSingleSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (step_subAtom_lift_regs ptsTo_split128_64)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  fin2_cases fin3_cases pass_hNext cbdE1PartARegs cbdE2PartARegs
  cbdUninit32 ptsToUninit_eq_cbdUninit32
  cbdHalfSlots cbdPoly32Slots cbdPairsUninit cbdPairsPts
  cbdHalves_eq_poly32Slots cbdPairsUninit_eq_ptsToUninit
  cbd2CstSlotsEnc cbdScratch25Uninit ptsToUninit_eq_cbdScratch25)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros (cbd_e1_loop3_generic)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (
  cbd2CstSlots_eq_enc cbdPoly32Slots_eq_polySlots128 cbdPairsPts_eq_polySlots128
  sampleVecCbd2_3_getD sp_off_bnd sp_uninit_split coins_pair_sp coins_msg33_sp slicePair_sp
  oct_128_ptsTo rw_sep_at forget_ptsTo_at forget_zero8_sp forget_polySlots128 forget_cbd2CstSlots
  p3RegionBytes enter_ser_subAtom exit_ser_subAtom k136_1f_target_eq step_p3_call)

/-! ## 1. Shared Phase 3 `bind_regs`, Fast-Slice, Uninit-Materialization & `memset` Wrappers -/

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop; rw [AtomSep.Process.fastLenBytes_eq_length] at hlen; rw [hdrop, ← hlen, List.take_left]
private theorem fast_call26_word {xs : List (BitVec 8)} {off : Nat}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) &&& 0xfc000000#32 = 0x94000000#32) :
    word32OfBytesLE xs off &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h
private theorem reaches_uninit16_to_vec {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ v : BitVec 128, Reaches onExit pc (ptsTo addr .full (leBytes128 v) ∗ P) post) : Reaches onExit pc (ptsToUninit addr 16 ∗ P) post :=
  AtomSep.Reaches.materialize_uninit addr 16 fun bs hbs => by
    have hle : leBytes128 (word128OfBytesLE bs 0) = bs := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (Nat.le_of_eq hbs)]
    simpa only [hle] using h (word128OfBytesLE bs 0)
private def vec16N (sp : BitVec 64) (off : Nat) (f : Nat → BitVec 128) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 => ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (f 0)) ∗ vec16N sp (off + 16) (fun k => f (k + 1)) n
private theorem reaches_uninitSlots16_to_vec16N {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64} {off n : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ f : Nat → BitVec 128, Reaches onExit pc (vec16N sp off f n ∗ P) post) : Reaches onExit pc (uninitSlots16 sp off n ∗ P) post := by
  induction n generalizing off P with
  | zero => exact h (fun _ => 0#128)
  | succ m ih =>
    dsimp only [uninitSlots16]
    refine Reaches.mono_pre (by rw [AtomSep.sepConj_assoc]; exact Entails.refl _) (reaches_uninit16_to_vec fun v =>
      Reaches.mono_pre (by sep_perm) (ih (off := off + 16) (P := ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 v) ∗ P) fun f =>
        Reaches.mono_pre (by dsimp only [vec16N]; sep_perm) (h (fun k => match k with | 0 => v | k' + 1 => f k'))))
private theorem cbdUninit32_eq_uninitSlots16 (sp : BitVec 64) (off : Nat) : cbdUninit32 sp off = uninitSlots16 sp off 32 := by
  dsimp only [cbdUninit32, uninitSlots16]; simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
private theorem reaches_cbdScratch25_to_vecs {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64} {off : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (f1 f2 : Nat → BitVec 128), Reaches onExit pc
      (vec16N sp off f1 17 ∗ vec16N sp (off + 0x150) f2 4 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 0x110)) 32 ∗
        ptsToUninit (sp + BitVec.ofNat 64 (off + 0x130)) 32 ∗ P) post) : Reaches onExit pc (cbdScratch25Uninit sp off ∗ P) post := by
  have heq : cbdScratch25Uninit sp off = (uninitSlots16 sp off 17 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 0x110)) 32 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (off + 0x130)) 32 ∗ uninitSlots16 sp (off + 0x150) 4) := by
    dsimp only [cbdScratch25Uninit, uninitSlots16]
    simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, AtomSep.sepConj_assoc]
  rw [heq]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := off) (n := 17) fun f1 =>
    Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := off + 0x150) (n := 4) fun f2 =>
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

private theorem bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R1 : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (hp : P ⊢ regsOwn r ∗ R1) (hc : let rb' := r; Reaches onExit pc (regsOwn rb' ∗ R1) post) :
    Reaches onExit pc P post := Reaches.mono_pre hp hc

private theorem step_p3_memset {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (rb : MachineRegs) {sp dst : BitVec 64} {cap len off : Nat}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt encapsulate1SerializedAtom.id off = none)
    (hsp : sp.toNat % 16 = 0) (hdst_bnd : dst.toNat + len ≤ 2 ^ 64)
    (hpre : P ⊢ Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗ ptsToUninit dst len ∗ R := by
      sep_cancel; exact Entails.refl _)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 (off + 4))
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗ ptsTo dst .full (List.replicate len 0#8) ∗ R) post)
    (hrel : relocSiteAt encapsulate1SerializedAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memset" false, addend := 0 } := by decide)
    (hge : 0x4bfc ≤ off := by decide) (hbnd : off - 0x4bfc + 4 ≤ 0x1050 := by decide)
    (hw : word32OfBytesLE p3RegionBytes (off - 0x4bfc) &&& 0xfc000000#32 = 0x94000000#32 := by exact fast_call26_word rfl)
    (hsp_eq : rb.sp = sp := by rfl) (hx0 : rb.x0 = dst := by rfl)
    (hx1 : rb.x1.truncate 8 = 0#8 := by rfl) (hx2 : rb.x2.toNat = len := by rfl) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 off) P post := by
  refine step_p3_call off (rb := rb) (cap := cap) (R := R) memsetUninitSpec_frameX30
    (by rw [hsp_eq]; exact hsp) (Nat.zero_le cap) hven
    (AbiCallOk.mono_ctx (ctx_memset pl) (memset_uninit_sym_ok hpl.sym_memset)) (fun rb' hcs => ?_) hrel rfl hge hbnd hw ?_
  · dsimp only [memsetUninitSpec]; rw [hsp_eq, hx0, hx1, hx2]
    exact Reaches.mono_pre
      (P' := ⌜rb'.x0 = dst⌝ ∗ (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗ ptsTo dst .full (List.replicate len 0#8) ∗ R))
      (by sep_frame) (Reaches.pure_left fun _ => hcont rb' hcs)
  · refine hpre.trans ?_; rw [← hsp_eq, ← hx0, ← hx2]; dsimp only [memsetUninitSpec]
    have hp : rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 := by rw [hx0, hx2]; exact hdst_bnd
    sep_frame

/-! ## 2. `e1[0..2]` 3-Iteration AdvSIMD `cbd2` Loop (`+0x4e04 .. +0x54ac`, Sub-Atom `301`) -/

private def e1CbdBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4e04 0x06a8
private def e1CbdSubAtom : CodeAtom := subAtom 301 e1CbdBytes
private def e1CopyBodyBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x53dc 0x00cc
private def e1CopyBodySubAtom : CodeAtom := subAtom 308 e1CopyBodyBytes
private theorem e1CopyBodySub_loaded (plSub : LinkPlacement) :
    CodeAtomLoaded e1CbdSubAtom plSub ⊢ CodeAtomLoaded e1CopyBodySubAtom (shiftPl plSub (plSub.atomAddr e1CbdSubAtom.id + 0x05d8#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x00cc) (fast_slice_eq rfl rfl) (by decide) (by decide) (by decide)
    (by rw [show e1CbdSubAtom.bytes.length = 0x06a8 from by change e1CbdBytes.length = 0x06a8; rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl]; decide) (by decide)
set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_e1_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp) (hr12 : rb0.x12 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs, Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn (cbdE1PartARegs rb0 rbS (curPtr + 0x40#64) (sp + BitVec.ofNat 64 0x6f0) (sp + BitVec.ofNat 64 0x6d0) bs64) ∗
        cbd2CstSlotsEnc sp 0x750 ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn rb0 ∗ cbd2CstSlotsEnc sp 0x750 ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x12 := curPtr } := by cases rb0; simp_all
  dsimp only [e1CbdSubAtom]; rw [hrb]; dsimp only [cbd2CstSlotsEnc, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x01b4
  bupd_match_state [cbd2CstSlotsEnc] (fun rbS => CodeAtomLoaded (subAtom 301 e1CbdBytes) plSub ∗
    regsOwn (cbdE1PartARegs rb0 rbS (curPtr + 0x40#64) (sp + BitVec.ofNat 64 0x6f0) (sp + BitVec.ofNat 64 0x6d0) bs64) ∗
    cbd2CstSlotsEnc sp 0x750 ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1; · exact hNext _
  · unfold cbdE1PartARegs; rw [hrsp]; rfl
  all_goals rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_e1_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp stagPtr x11In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = stagPtr) (hr11 : rb0.x11 = x11In)
    (hNext : ∀ rbSB : MachineRegs, Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x05d0#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn { rb0 with x11 := x11In + 0x100#64, x12 := nextPtr, x13 := stagPtr + x11In, x14 := sp + BitVec.ofNat 64 0x6f0, pstate := subPState (x11In + 0x100#64) 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
        cbd2CstSlotsEnc sp 0x750 ∗ cbdScratch25Uninit sp 0x5c0 ∗ cbdHalfPairsPts (stagPtr + x11In) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn (cbdE1PartARegs rb0 rbSA nextPtr (sp + BitVec.ofNat 64 0x6f0) (sp + BitVec.ofNat 64 0x6d0) bs64) ∗
        cbd2CstSlotsEnc sp 0x750 ∗ cbdScratch25Uninit sp 0x5c0 ∗ cbdHalfPairsUninit (stagPtr + x11In) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x20 := stagPtr, x11 := x11In } := by cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_cbdScratch25_to_vecs (sp := sp) (off := 0x5c0) fun f1 f2 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢ CodeAtomLoaded e1CbdSubAtom plSub ∗
    regsOwn (cbdE1PartARegs rb0 rbSA nextPtr (sp + BitVec.ofNat 64 0x6f0) (sp + BitVec.ofNat 64 0x6d0) bs64) ∗
    cbd2CstSlotsEnc sp 0x750 ∗ vec16N sp 0x5c0 f1 17 ∗ vec16N sp (0x5c0 + 0x150) f2 4 ∗
    ptsToUninit (sp + BitVec.ofNat 64 (0x5c0 + 0x110)) 32 ∗ ptsToUninit (sp + BitVec.ofNat 64 (0x5c0 + 0x130)) 32 ∗ cbdHalfPairsUninit (stagPtr + x11In) ∗ R) ?_
  dsimp only [e1CbdSubAtom]; unfold cbdE1PartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsEnc, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x05d0
  bupd_match_state [cbd2CstSlotsEnc, cbdScratch25Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded (subAtom 301 e1CbdBytes) plSub ∗ regsOwn { rb0 with x11 := x11In + 0x100#64, x12 := nextPtr, x13 := stagPtr + x11In, x14 := sp + BitVec.ofNat 64 0x6f0, pstate := subPState (x11In + 0x100#64) 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
    cbd2CstSlotsEnc sp 0x750 ∗ cbdScratch25Uninit sp 0x5c0 ∗ cbdHalfPairsPts (stagPtr + x11In) (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1; · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r); subst hr; exact Entails.refl _
  close_bupd_eqs
private theorem step_e1_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + BitVec.ofNat 64 0x10d0) (hr11 : rb0.x11 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs, Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05d4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn { rb0 with x11 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x12 := nextPtr, x13 := sp + BitVec.ofNat 64 (0x10d0 + 0x100 * half.val), x14 := sp + BitVec.ofNat 64 0x6f0, pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
        cbd2CstSlotsEnc sp 0x750 ∗ cbdScratch25Uninit sp 0x5c0 ∗ cbdHalfSlots sp (0x10d0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x01b4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn (cbdE1PartARegs rb0 rbSA nextPtr (sp + BitVec.ofNat 64 0x6f0) (sp + BitVec.ofNat 64 0x6d0) bs64) ∗
        cbd2CstSlotsEnc sp 0x750 ∗ cbdScratch25Uninit sp 0x5c0 ∗ cbdHalfSlots sp (0x10d0 + 0x100 * half.val) initH ∗ R) post := by
  have hdst : (sp + BitVec.ofNat 64 0x10d0) + BitVec.ofNat 64 (0x100 * half.val) = sp + BitVec.ofNat 64 (0x10d0 + 0x100 * half.val) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _) (cbdHalfSlots_to_pairsUninit sp (0x10d0 + 0x100 * half.val) initH) ?_
  rw [← hdst]; refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (step_e1_partB_core rb0 rbSA bs64 hsp hrsp hr20 hr11 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x10d0 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hNext ⊢
    dsimp only [e1CbdSubAtom]; sym_branch hbr
    dsimp only [e1CbdSubAtom, Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r); subst hr; sep_perm
private theorem step_e1_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + BitVec.ofNat 64 0x10d0) (hr11 : rb0.x11 = BitVec.ofNat 64 (0x100 * half.val)) (hr12 : rb0.x12 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs, Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + if half.val = 0 then 0x0090#64 else 0x05d4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn { rb0 with x11 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x12 := curPtr + 0x40#64, x13 := sp + BitVec.ofNat 64 (0x10d0 + 0x100 * half.val), x14 := sp + BitVec.ofNat 64 0x6f0, pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
        cbd2CstSlotsEnc sp 0x750 ∗ cbdScratch25Uninit sp 0x5c0 ∗ cbdHalfSlots sp (0x10d0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn rb0 ∗ cbd2CstSlotsEnc sp 0x750 ∗ cbdScratch25Uninit sp 0x5c0 ∗
        cbdHalfSlots sp (0x10d0 + 0x100 * half.val) initH ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _) (step_e1_partA rb0 hsp hrsp hr12 hbs64 fun rbSA =>
    Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _) (step_e1_partB half rb0 rbSA bs64 initH hsp hrsp hr20 hr11 fun rbSB =>
      Reaches.mono_pre (by sep_perm) (hNext rbSB)))
set_option maxHeartbeats 600000 in
set_option maxRecDepth 500000 in
private theorem step_e1_copy_body {onExit : ProcessOutcome → Prop} {plBody : LinkPlacement}
    {sp dstPtr x9In x10In : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp) (hr11 : rb0.x11 = dstPtr) (hr9 : rb0.x9 = x9In) (hr10 : rb0.x10 = x10In)
    (hNext : ∀ rbC : MachineRegs, Reaches onExit (plBody.atomAddr e1CopyBodySubAtom.id + 0x00cc#64)
      (CodeAtomLoaded e1CopyBodySubAtom plBody ∗ regsOwn { rb0 with x8 := x10In, x9 := x9In + 0x80#64, x11 := dstPtr, pstate := subPState x10In 3#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗ cbdUninit32 sp 0x10d0 ∗ cbdPairsPtsAt dstPtr vecs ∗ R) post) :
    Reaches onExit (plBody.atomAddr e1CopyBodySubAtom.id)
      (CodeAtomLoaded e1CopyBodySubAtom plBody ∗ regsOwn rb0 ∗ cbdPoly32Slots sp 0x10d0 vecs ∗ cbdPairsUninitAt dstPtr ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x11 := dstPtr, x9 := x9In, x10 := x10In } := by cases rb0; simp_all
  dsimp only [e1CopyBodySubAtom]; rw [hrb]; dsimp only [cbdPoly32Slots, cbdPairsUninitAt, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x00cc
  bupd_match_state [cbdUninit32, cbdPairsPtsAt] (fun rbC => CodeAtomLoaded (subAtom 308 e1CopyBodyBytes) plBody ∗
    regsOwn { rb0 with x8 := x10In, x9 := x9In + 0x80#64, x11 := dstPtr, pstate := subPState x10In 3#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
    cbdUninit32 sp 0x10d0 ∗ cbdPairsPtsAt dstPtr vecs ∗ R)
  rotate_right 1; · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r); subst hr; exact Entails.refl _
  close_bupd_eqs
private theorem step_e1_copy {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (iter : Fin 3) {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x36c0) (hr8 : rb0.x8 = BitVec.ofNat 64 iter.val)
    (hr9 : rb0.x9 = sp + BitVec.ofNat 64 (0x8b0 + 0x80 * iter.val)) (hr10 : rb0.x10 = BitVec.ofNat 64 (iter.val + 1))
    (hNext : ∀ rbC : MachineRegs, Reaches onExit (if iter.val < 2 then plSub.atomAddr e1CbdSubAtom.id else plSub.atomAddr e1CbdSubAtom.id + 0x06a8#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn { rb0 with x8 := BitVec.ofNat 64 (iter.val + 1), x9 := sp + BitVec.ofNat 64 (0x8b0 + 0x80 * (iter.val + 1)), x11 := sp + BitVec.ofNat 64 (0x36c0 + 0x200 * iter.val), pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) 3#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
        cbdUninit32 sp 0x10d0 ∗ cbdPairsPts sp (0x36c0 + 0x200 * iter.val) vecs ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x05d4#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn rb0 ∗ cbdPoly32Slots sp 0x10d0 vecs ∗ cbdPairsUninit sp (0x36c0 + 0x200 * iter.val) ∗ R) post := by
  have hsh : (sp + BitVec.ofNat 64 0x36c0) + (BitVec.ofNat 64 iter.val <<< 9) = sp + BitVec.ofNat 64 (0x36c0 + 0x200 * iter.val) := by
    rcases fin3_cases iter with h | h | h <;> subst h <;> rw [BitVec.add_assoc] <;> rfl
  have hrb1 : rb0 = { rb0 with x19 := sp + BitVec.ofNat 64 0x36c0, x8 := BitVec.ofNat 64 iter.val } := by cases rb0; simp_all
  dsimp only [e1CbdSubAtom]; rw [hrb1]; sym_step
  have hrb1' : ({ rb0 with x19 := sp + BitVec.ofNat 64 0x36c0, x8 := BitVec.ofNat 64 iter.val, x11 := (sp + BitVec.ofNat 64 0x36c0) + (BitVec.ofNat 64 iter.val <<< 9) } : MachineRegs) =
      { rb0 with x11 := sp + BitVec.ofNat 64 (0x36c0 + 0x200 * iter.val) } := by rw [hsh]; cases rb0; simp_all
  rw [hrb1']
  have h9add : (sp + BitVec.ofNat 64 (0x8b0 + 0x80 * iter.val)) + 0x80#64 = sp + BitVec.ofNat 64 (0x8b0 + 0x80 * (iter.val + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 0x8b0 + 0x80 * iter.val + 0x80 = 0x8b0 + 0x80 * (iter.val + 1) by omega]
  rw [← cbdPairsUninitAt_eq sp (0x36c0 + 0x200 * iter.val)]
  refine Reaches.mono_pre (by sep_perm : _ ⊢ CodeAtomLoaded e1CbdSubAtom plSub ∗
    (regsOwn { rb0 with x11 := sp + BitVec.ofNat 64 (0x36c0 + 0x200 * iter.val) } ∗ cbdPoly32Slots sp 0x10d0 vecs ∗ cbdPairsUninitAt (sp + BitVec.ofNat 64 (0x36c0 + 0x200 * iter.val))) ∗ R) ?_
  refine step_subAtom_lift_regs (len := 0x00cc)
    (ExitPre := fun rbC => regsOwn { rb0 with x8 := BitVec.ofNat 64 (iter.val + 1), x9 := sp + BitVec.ofNat 64 (0x8b0 + 0x80 * (iter.val + 1)), x11 := sp + BitVec.ofNat 64 (0x36c0 + 0x200 * iter.val), pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) 3#64, fpsr := rbC.fpsr, simd := rbC.simd } ∗
      cbdUninit32 sp 0x10d0 ∗ cbdPairsPtsAt (sp + BitVec.ofNat 64 (0x36c0 + 0x200 * iter.val)) vecs)
    (e1CopyBodySub_loaded plSub) (by rw [BitVec.add_assoc]; rfl) (fun R' hDone => ?_) fun rbC => ?_
  · refine Reaches.mono_pre (by sep_perm) (step_e1_copy_body { rb0 with x11 := sp + BitVec.ofNat 64 (0x36c0 + 0x200 * iter.val) } vecs hsp hrsp rfl hr9 hr10 fun rbC => ?_)
    rw [h9add]; exact Reaches.mono_pre (by sep_perm) (hDone rbC)
  · rw [cbdPairsPtsAt_eq sp (0x36c0 + 0x200 * iter.val) vecs]; rcases fin3_cases iter with h | h | h <;> subst h
    all_goals
      dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hNext ⊢
      sym_branch hbr; try simp only [BitVec.add_zero]
      dsimp only [e1CbdSubAtom, Nat.reduceLT, ↓reduceIte, BitVec.ofNat_eq_ofNat] at hNext ⊢
      refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r); subst hr; sep_perm
set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_e1_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp) (hr20 : rb0.x20 = sp + BitVec.ofNat 64 0x10d0) (hr9 : rb0.x9 = inPtr)
    (hNext : ∀ rbH : MachineRegs, Reaches onExit (plSub.atomAddr e1CbdSubAtom.id + 0x0090#64)
      (CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn { rb0 with x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr, pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
        cbdHalfSlots sp 0x10d0 (fun _ => 0#128) ∗ cbdHalfSlots sp (0x10d0 + 0x100) (fun _ => 0#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e1CbdSubAtom.id) (CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp 0x10d0 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x20 := sp + BitVec.ofNat 64 0x10d0, x9 := inPtr } := by cases rb0; simp_all
  rw [cbdUninit32_eq_uninitSlots16]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N fun f => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢ CodeAtomLoaded e1CbdSubAtom plSub ∗ regsOwn rb0 ∗ vec16N sp 0x10d0 f 32 ∗ R) ?_
  dsimp only [e1CbdSubAtom]; rw [hrb]; dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x0090
  bupd_match_state [cbdHalfSlots] (fun rbH => CodeAtomLoaded (subAtom 301 e1CbdBytes) plSub ∗
    regsOwn { rb0 with x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr, pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
    cbdHalfSlots sp 0x10d0 (fun _ => 0#128) ∗ cbdHalfSlots sp (0x10d0 + 0x100) (fun _ => 0#128) ∗ R)
  rotate_right 1; · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r); subst hr; dsimp only [e1CbdSubAtom]; exact Entails.refl _
  close_bupd_eqs

section SubCombineE1
attribute [local irreducible]
  cbd2CstSlotsEnc cbdScratch25Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  cbdPairsUninit cbdPairsPts hwCbd2OutVec neonCbd2Poly16 PolyVec128

mk_cbd_e1_comb step_e1_body step_e1_iter
  step_e1_zero step_e1_half step_e1_copy
  e1CbdSubAtom cbd2CstSlotsEnc 0x750 cbdScratch25Uninit 0x5c0
  0x10d0 0x36c0 0x8b0 0x6f0 x20 3 2

private theorem step_e1_cbd2_all {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} {prf0 prf1 prf2 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hp0 : prf0.length = 128) (hp1 : prf1.length = 128) (hp2 : prf2.length = 128)
    (hrsp : rb0.sp = sp) (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + 0x8b0#64)
    (hr19 : rb0.x19 = sp + 0x36c0#64) (hr20 : rb0.x20 = sp + 0x10d0#64)
    (hr29 : rb0.x29 = sp + 0x4240#64)
    (hNext : ∀ rbOut : MachineRegs,
      rbOut.sp = sp → rbOut.x26 = rb0.x26 → rbOut.x29 = sp + 0x4240#64 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x54ac#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rbOut ∗
          ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
          ptsTo (sp + 0x8b0#64) .full prf0 ∗ ptsTo (sp + 0x930#64) .full prf1 ∗
          ptsTo (sp + 0x9b0#64) .full prf2 ∗ ptsToUninit (sp + 0x10d0#64) 0x200 ∗
          polySlots128 (sp + 0x36c0#64) .full (PolyVec128 (neonCbd2Poly16 prf0)) ∗
          polySlots128 (sp + 0x38c0#64) .full (PolyVec128 (neonCbd2Poly16 prf1)) ∗
          polySlots128 (sp + 0x3ac0#64) .full (PolyVec128 (neonCbd2Poly16 prf2)) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4e04#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb0 ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsTo (sp + 0x8b0#64) .full prf0 ∗ ptsTo (sp + 0x930#64) .full prf1 ∗
        ptsTo (sp + 0x9b0#64) .full prf2 ∗ ptsToUninit (sp + 0x10d0#64) 0x200 ∗
        ptsToUninit (sp + 0x36c0#64) 512 ∗ ptsToUninit (sp + 0x38c0#64) 512 ∗
        ptsToUninit (sp + 0x3ac0#64) 512 ∗ R) post := by
  have h500 : ptsToUninit (sp + 0x500#64) 0x250 =
      (ptsToUninit (sp + 0x500#64) 0xc0 ∗ cbdScratch25Uninit sp 0x5c0) := by
    rw [sp_uninit_split sp 0x500 0xc0 0x190, ptsToUninit_eq_cbdScratch25 sp 0x5c0]
  rw [h500, cbd2CstSlots_eq_enc sp, ptsToUninit_eq_cbdUninit32 sp 0x10d0,
      cbdPairsUninit_eq_ptsToUninit sp 0x36c0, cbdPairsUninit_eq_ptsToUninit sp 0x38c0,
      cbdPairsUninit_eq_ptsToUninit sp 0x3ac0]
  refine enter_ser_subAtom 301 0x4e04 0x06a8 e1CbdBytes (hbs := fast_slice_eq rfl rfl) ?_
  refine Reaches.mono_pre (by dsimp only [e1CbdSubAtom, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
    (cbd_e1_loop3_generic (code := e1CbdSubAtom) (stagOff := 0x10d0) (dstBase := 0x36c0)
      (prfBase := 0x8b0) (x13A := 0x6f0) (Cst := cbd2CstSlotsEnc sp 0x750)
      (Scratch := cbdScratch25Uninit sp 0x5c0) (R' := Encaps1LoadedCtx pl ∗ ptsToUninit (sp + 0x500#64) 0xc0 ∗ R)
      rb0 hp0 hp1 hp2
      (fun iter rb bs Rf hsp' h19' h20' _ h8' h9' hbs' =>
        step_e1_iter iter rb hsp (hsp'.trans hrsp) (h19'.trans hr19) (h20'.trans hr20) h8' h9' hbs')
      hr8 hr9 fun rb3 => ?_)
  dsimp only [e1CbdSubAtom, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine exit_ser_subAtom 301 0x4e04 0x06a8 0x54ac e1CbdBytes rfl ?_
  rw [← ptsToUninit_eq_cbdUninit32 sp 0x10d0, ← cbd2CstSlots_eq_enc sp,
      cbdPairsPts_eq_polySlots128 sp 0x36c0, cbdPairsPts_eq_polySlots128 sp 0x38c0,
      cbdPairsPts_eq_polySlots128 sp 0x3ac0]
  refine Reaches.mono_pre ?_
    (hNext { rb0 with
        x8 := 3#64, x9 := sp + 0xa30#64, x10 := 3#64, x11 := sp + 0x3ac0#64,
        x12 := sp + 0xa30#64, x13 := sp + 0x11d0#64, x14 := sp + 0x6f0#64,
        pstate := rb3.pstate, fpsr := rb3.fpsr, simd := rb3.simd } hrsp rfl hr29)
  rw [h500]; sep_perm

end SubCombineE1

/-! ## 3. `e1` PRF Setup & `step_ser_e1` (`+0x4bfc .. +0x54ac`) -/

private def e1MemsetSetupBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4bfc 0x18
private def e1PrfSetupBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4c18 0xf0
private def e1K5SetupBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4d0c 0x2c
private def e1PrfCopyBytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x4d3c 0xc8

private theorem split_e1_0x8b0 (sp : BitVec 64) :
    ptsToUninit (sp + 0x8b0#64) 0xa20 =
      (ptsToUninit (sp + 0x8b0#64) 384 ∗ ptsToUninit (sp + 0xa30#64) 0x6a0 ∗ ptsToUninit (sp + 0x10d0#64) 8 ∗
       ptsToUninit (sp + 0x10d8#64) 8 ∗ ptsToUninit (sp + 0x10e0#64) 8 ∗ ptsToUninit (sp + 0x10e8#64) 8 ∗
       ptsToUninit (sp + 0x10f0#64) 96 ∗ ptsToUninit (sp + 0x1150#64) 0x180) := by
  rw [sp_uninit_split sp 0x8b0 384 0x8a0, sp_uninit_split sp 0xa30 0x6a0 0x200,
      sp_uninit_split sp 0x10d0 8 0x1f8, sp_uninit_split sp 0x10d8 8 0x1f0,
      sp_uninit_split sp 0x10e0 8 0x1e8, sp_uninit_split sp 0x10e8 8 0x1e0, sp_uninit_split sp 0x10f0 96 0x180]

private theorem split_e1_0x3cc0 (sp : BitVec 64) :
    ptsToUninit (sp + 0x3cc0#64) 0x540 =
      (uninitSlots16 sp 0x3cc0 2 ∗ ptsToUninit (sp + 0x3ce0#64) 1 ∗ uninitSlots16 sp 0x3ce1 2 ∗
       ptsToUninit (sp + 0x3d01#64) 1 ∗ uninitSlots16 sp 0x3d02 2 ∗ ptsToUninit (sp + 0x3d22#64) 1 ∗
       ptsToUninit (sp + 0x3d23#64) 0x3d ∗ uninitSlots16 sp 0x3d60 8 ∗ ptsToUninit (sp + 0x3de0#64) 0x190 ∗
       uninitSlots16 sp 0x3f70 8 ∗ ptsToUninit (sp + 0x3ff0#64) 0xc0 ∗ uninitSlots16 sp 0x40b0 8 ∗ ptsToUninit (sp + 0x4130#64) 0xd0) := by
  rw [sp_uninit_split sp 0x3cc0 32 0x520, ptsToUninit_eq_uninitSlots16 sp 0x3cc0 2 (by decide), sp_uninit_split sp 0x3ce0 1 0x51f,
      sp_uninit_split sp 0x3ce1 32 0x4ff, ptsToUninit_eq_uninitSlots16 sp 0x3ce1 2 (by decide), sp_uninit_split sp 0x3d01 1 0x4fe,
      sp_uninit_split sp 0x3d02 32 0x4de, ptsToUninit_eq_uninitSlots16 sp 0x3d02 2 (by decide), sp_uninit_split sp 0x3d22 1 0x4dd,
      sp_uninit_split sp 0x3d23 0x3d 0x4a0, sp_uninit_split sp 0x3d60 128 0x420,
      ptsToUninit_eq_uninitSlots16 sp 0x3d60 8 (by decide), sp_uninit_split sp 0x3de0 0x190 0x290, sp_uninit_split sp 0x3f70 128 0x210,
      ptsToUninit_eq_uninitSlots16 sp 0x3f70 8 (by decide), sp_uninit_split sp 0x3ff0 0xc0 0x150, sp_uninit_split sp 0x40b0 128 0xd0,
      ptsToUninit_eq_uninitSlots16 sp 0x40b0 8 (by decide)]

section E1Prf
attribute [local irreducible] PolyVec128 Encaps1LoadedCtx polySlots128 cbd2CstSlots

set_option maxHeartbeats 400000 in
set_option maxRecDepth 200000 in
private theorem step_ser_e1_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {coins : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64) (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64) (hcoins : coins.length = 32)
    (hcont : ∀ (rb3 : MachineRegs) (prf0 prf1 prf2 : List (BitVec 8)),
      prf0 = shake256List 128 (coins ++ [3#8]) → prf1 = shake256List 128 (coins ++ [4#8]) →
      prf2 = shake256List 128 (coins ++ [5#8]) →
      rb3.sp = sp → rb3.x8 = 0#64 → rb3.x9 = sp + 0x8b0#64 →
      rb3.x19 = sp + 0x36c0#64 → rb3.x20 = sp + 0x10d0#64 → rb3.x26 = rb.x26 → rb3.x29 = sp + 0x4240#64 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4e04#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb3 ∗ StackBelow sp remCap ∗ ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
          ptsTo (sp + 0x8b0#64) .full prf0 ∗ ptsTo (sp + 0x930#64) .full prf1 ∗ ptsTo (sp + 0x9b0#64) .full prf2 ∗
          ptsToUninit (sp + 0xa30#64) 0x6a0 ∗ ptsToUninit (sp + 0x10d0#64) 0x200 ∗
          ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
          ptsToUninit (sp + 0x36c0#64) 512 ∗ ptsToUninit (sp + 0x38c0#64) 512 ∗ ptsToUninit (sp + 0x3ac0#64) 512 ∗
          ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bfc#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗ ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x8b0#64) 0xa20 ∗ ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
        ptsToUninit (sp + 0x36c0#64) 0xb40 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hprf0_len : (shake256List 128 (coins ++ [3#8])).length = 128 := shake256List_length 128 _
  have hprf1_len : (shake256List 128 (coins ++ [4#8])).length = 128 := shake256List_length 128 _
  have hprf2_len : (shake256List 128 (coins ++ [5#8])).length = 128 := shake256List_length 128 _
  have hm3 : (coins ++ [3#8]).length = 33 := by simp [hcoins]
  have hm4 : (coins ++ [4#8]).length = 33 := by simp [hcoins]
  have hm5 : (coins ++ [5#8]).length = 33 := by simp [hcoins]
  have hb_36c0_1536 := sp_off_bnd hsp_bnd 0x36c0 1536; have hb_3cc0_33 := sp_off_bnd hsp_bnd 0x3cc0 33
  have hb_3ce1_33 := sp_off_bnd hsp_bnd 0x3ce1 33; have hb_3d02_33 := sp_off_bnd hsp_bnd 0x3d02 33
  rw [show rb = { rb with sp := sp, x29 := sp + 0x4240#64 } by cases rb; simp_all,
      sp_uninit_split sp 0x36c0 1536 0x540]
  refine enter_ser_subAtom 306 0x4bfc 0x18 e1MemsetSetupBytes (hbs := fast_slice_eq rfl rfl) ?_; ntt768_chunk_steps to 0x18
  refine exit_ser_subAtom 306 0x4bfc 0x18 0x4c14 e1MemsetSetupBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb0
  refine step_p3_memset hpl rb0 (sp := sp) (dst := sp + 0x36c0#64) (cap := remCap) (len := 1536)
    (off := 0x4c14) hpl.ven_4c14 hsp_align hb_36c0_1536 (hcont := fun rbM hcsM => ?_)
  have hsp_M : rbM.sp = sp := hcsM.sp_eq; have hx19_M : rbM.x19 = sp + 0x36c0#64 := hcsM.x19_eq
  have hx26_M : rbM.x26 = rb.x26 := hcsM.x26_eq; have hx29_M : rbM.x29 = sp + 0x4240#64 := hcsM.x29_eq
  rw [show rbM = { rbM with sp := sp, x19 := sp + 0x36c0#64, x26 := rb.x26, x29 := sp + 0x4240#64 } by cases rbM; simp_all]
  refine forget_ptsTo_at (addr := sp + 0x36c0#64) (bs := List.replicate 1536 0#8) ?_
  rw [List.length_replicate, sp_uninit_split sp 0x36c0 512 1024, sp_uninit_split sp 0x38c0 512 512,
      split_e1_0x8b0 sp, split_e1_0x3cc0 sp, coins_pair_sp sp 0x3090 .full hcoins]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x3cc0) (n := 2) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x3ce1) (n := 2) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x3d02) (n := 2) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x3d60) (n := 8) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x3f70) (n := 8) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x40b0) (n := 8) fun _ => ?_)
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine enter_ser_subAtom 304 0x4c18 0xf0 e1PrfSetupBytes (hbs := fast_slice_eq rfl rfl) ?_; ntt768_chunk_steps to 0xf0
  refine exit_ser_subAtom 304 0x4c18 0xf0 0x4d08 e1PrfSetupBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine rw_sep_at (coins_pair_sp sp 0x3090 .full hcoins).symm ?_
  refine forget_zero8_sp sp 0x3f70 ?_; refine forget_zero8_sp sp 0x40b0 ?_; refine forget_zero8_sp sp 0x3d60 ?_
  refine rw_sep_at (coins_msg33_sp sp 0x3cc0 3#8 hcoins) ?_; refine rw_sep_at (coins_msg33_sp sp 0x3ce1 4#8 hcoins) ?_
  refine rw_sep_at (coins_msg33_sp sp 0x3d02 5#8 hcoins) ?_; refine rw_sep_at (slicePair_sp sp 0x10d0 (sp + 0x3cc0#64) (sp + 0x3ce1#64) hm3 hm4) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb1
  refine step_p3_call 0x4d08 (rb := rb1) (cap := remCap)
    (keccak2_136_1fSpec_frameX30 128 .full .full .full (sp + 0x3cc0#64) (sp + 0x3ce1#64) (coins ++ [3#8]) (coins ++ [4#8]))
    hsp_align hcap hpl.ven_4d08
    (k136_1f_target_eq pl ▸ AbiCallOk.mono_ctx (ctx_keccak pl)
      (hk.keccak2_136_1f_ok onExit 128 .full .full .full (sp + 0x3cc0#64) (sp + 0x3ce1#64) (coins ++ [3#8]) (coins ++ [4#8])))
    (fun rbK1 hcsK1 => ?_) (hw := fast_call26_word rfl)
    (hpre := by
      dsimp only [keccak2_136_1fSpec]
      have hp : (128 = 32 ∨ 128 = 128) ∧ rb1.x2 = BitVec.ofNat 64 128 ∧ rb1.x4 = BitVec.ofNat 64 128 ∧
          (coins ++ [3#8]).length = (coins ++ [4#8]).length ∧ (coins ++ [3#8]).length < 2 ^ 32 ∧
          (sp + 0x3cc0#64).toNat + (coins ++ [3#8]).length ≤ 2 ^ 64 ∧
          (sp + 0x3ce1#64).toNat + (coins ++ [4#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm3, hm4], by rw [hm3]; decide,
         by rw [hm3]; exact hb_3cc0_33, by rw [hm4]; exact hb_3ce1_33⟩
      sep_frame; exact .rfl)
  dsimp only [keccak2_136_1fSpec]
  have hsp_K1 : rbK1.sp = sp := hcsK1.sp_eq; have hx19_K1 : rbK1.x19 = sp + 0x36c0#64 := hcsK1.x19_eq
  have hx20_K1 : rbK1.x20 = sp + 0x10d0#64 := hcsK1.x20_eq; have hx21_K1 : rbK1.x21 = 33#64 := hcsK1.x21_eq
  have hx22_K1 : rbK1.x22 = sp + 0x3d02#64 := hcsK1.x22_eq; have hx26_K1 : rbK1.x26 = rb.x26 := hcsK1.x26_eq
  have hx29_K1 : rbK1.x29 = sp + 0x4240#64 := hcsK1.x29_eq
  rw [show rbK1 = { rbK1 with
          sp := sp, x19 := sp + 0x36c0#64, x20 := sp + 0x10d0#64, x21 := 33#64,
          x22 := sp + 0x3d02#64, x26 := rb.x26, x29 := sp + 0x4240#64 } by cases rbK1; simp_all]
  refine rw_sep_at (sp_uninit_split sp 0x8b0 8 376) ?_; refine rw_sep_at (sp_uninit_split sp 0x8b8 8 368) ?_
  refine rw_sep_at (sp_uninit_split sp 0x8c0 8 360) ?_; refine rw_sep_at (sp_uninit_split sp 0x8c8 8 352) ?_
  refine enter_ser_subAtom 307 0x4d0c 0x2c e1K5SetupBytes (hbs := fast_slice_eq rfl rfl) ?_; ntt768_chunk_steps to 0x2c
  refine exit_ser_subAtom 307 0x4d0c 0x2c 0x4d38 e1K5SetupBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine rw_sep_at (slicePair_sp sp 0x8b0 (sp + 0x3d02#64) (sp + 0x3d02#64) hm5 hm5) ?_
  refine forget_ptsTo_at (addr := sp + 0x10d0#64) (bs := keccakSlicePairBytes (sp + 0x3cc0#64) (coins ++ [3#8]).length (sp + 0x3ce1#64) (coins ++ [4#8]).length) ?_
  rw [keccakSlicePairBytes_length]; refine rw_sep_at (sp_uninit_split sp 0x10d0 32 96).symm ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb2
  refine step_p3_call 0x4d38 (rb := rb2) (cap := remCap)
    (keccak2_136_1fSingleSpec_frameX30 128 .full .full (sp + 0x3d02#64) (coins ++ [5#8]))
    hsp_align hcap hpl.ven_4d38
    (k136_1f_target_eq pl ▸ AbiCallOk.mono_ctx (ctx_keccak pl)
      (hk.keccak2_136_1f_single_ok onExit 128 .full .full (sp + 0x3d02#64) (coins ++ [5#8])))
    (fun rbK2 hcsK2 => ?_) (hw := fast_call26_word rfl)
    (hpre := by
      dsimp only [keccak2_136_1fSingleSpec]
      have hp : (128 = 32 ∨ 128 = 128) ∧ rb2.x2 = BitVec.ofNat 64 128 ∧ rb2.x4 = BitVec.ofNat 64 128 ∧
          (coins ++ [5#8]).length < 2 ^ 32 ∧ (sp + 0x3d02#64).toNat + (coins ++ [5#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm5]; decide, by rw [hm5]; exact hb_3d02_33⟩
      sep_frame; exact .rfl)
  dsimp only [keccak2_136_1fSingleSpec]
  have hsp_K2 : rbK2.sp = sp := hcsK2.sp_eq; have hx19_K2 : rbK2.x19 = sp + 0x36c0#64 := hcsK2.x19_eq
  have hx20_K2 : rbK2.x20 = sp + 0x10d0#64 := hcsK2.x20_eq; have hx26_K2 : rbK2.x26 = rb.x26 := hcsK2.x26_eq
  have hx29_K2 : rbK2.x29 = sp + 0x4240#64 := hcsK2.x29_eq
  rw [show rbK2 = { rbK2 with sp := sp, x19 := sp + 0x36c0#64, x20 := sp + 0x10d0#64, x26 := rb.x26, x29 := sp + 0x4240#64 } by cases rbK2; simp_all]
  generalize hp0 : shake256List 128 (coins ++ [3#8]) = prf0 at hprf0_len ⊢
  generalize hp1 : shake256List 128 (coins ++ [4#8]) = prf1 at hprf1_len ⊢
  generalize hp2 : shake256List 128 (coins ++ [5#8]) = prf2 at hprf2_len ⊢
  refine forget_ptsTo_at (addr := sp + 0x10d0#64) (bs := prf2) ?_
  refine forget_ptsTo_at (addr := sp + 0x8b0#64) (bs := keccakSlicePairBytes (sp + 0x3d02#64) (coins ++ [5#8]).length (sp + 0x3d02#64) (coins ++ [5#8]).length) ?_
  rw [hprf2_len, keccakSlicePairBytes_length]
  have hx1_1 : rb1.x1 = sp + 0x3f70#64 := rfl; have hx3_1 : rb1.x3 = sp + 0x40b0#64 := rfl
  have hx1_2 : rb2.x1 = sp + 0x3d60#64 := rfl; have hsp_2 : rb2.sp = sp := rfl
  rw [hx1_1, hx3_1, hx1_2, hsp_2]
  refine rw_sep_at (sp_uninit_split sp 0x10d0 128 0x180).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x8b0 32 352).symm ?_
  rw [ptsToUninit_eq_uninitSlots16 sp 0x8b0 24 (by decide),
      oct_128_ptsTo sp 0x3f70 .full hprf0_len, oct_128_ptsTo sp 0x40b0 .full hprf1_len, oct_128_ptsTo sp 0x3d60 .full hprf2_len]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x8b0) (n := 24) fun _ => ?_)
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine enter_ser_subAtom 305 0x4d3c 0xc8 e1PrfCopyBytes (hbs := fast_slice_eq rfl rfl) ?_; ntt768_chunk_steps to 0xc8
  refine exit_ser_subAtom 305 0x4d3c 0xc8 0x4e04 e1PrfCopyBytes rfl ?_; simp only [hadd_norm]
  refine rw_sep_at (oct_128_ptsTo sp 0x8b0 .full hprf0_len).symm ?_; refine rw_sep_at (oct_128_ptsTo sp 0x930 .full hprf1_len).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x9b0 .full hprf2_len).symm ?_; refine rw_sep_at (oct_128_ptsTo sp 0x3f70 .full hprf0_len).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x40b0 .full hprf1_len).symm ?_; refine rw_sep_at (oct_128_ptsTo sp 0x3d60 .full hprf2_len).symm ?_
  refine forget_ptsTo_at (addr := sp + 0x3cc0#64) (bs := coins ++ [3#8]) ?_; refine forget_ptsTo_at (addr := sp + 0x3ce1#64) (bs := coins ++ [4#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x3d02#64) (bs := coins ++ [5#8]) ?_; refine forget_ptsTo_at (addr := sp + 0x3d60#64) (bs := prf2) ?_
  refine forget_ptsTo_at (addr := sp + 0x3f70#64) (bs := prf0) ?_; refine forget_ptsTo_at (addr := sp + 0x40b0#64) (bs := prf1) ?_
  rw [hm3, hm4, hm5, hprf0_len, hprf1_len, hprf2_len]
  refine rw_sep_at (sp_uninit_split sp 0x40b0 128 0xd0).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x3ff0 0xc0 0x150).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3f70 128 0x210).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x3de0 0x190 0x290).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3d60 128 0x420).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x3d23 0x3d 0x4a0).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3d02 33 0x4dd).symm ?_; refine rw_sep_at (sp_uninit_split sp 0x3ce1 33 0x4fe).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3cc0 33 0x51f).symm ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb3
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  exact Reaches.mono_pre (by sep_frame) (hcont rb3 prf0 prf1 prf2 hp0.symm hp1.symm hp2.symm rfl rfl rfl rfl rfl rfl rfl)

private theorem step_ser_e1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {coins : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64) (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64) (hcoins : coins.length = 32)
    (hcont : ∀ (rb1 : MachineRegs) (e1_0 e1_1 e1_2 : Poly16),
      rb1.sp = sp → rb1.x26 = rb.x26 → rb1.x29 = sp + 0x4240#64 →
      let e1 := sampleVecCbd2 3 coins 3
      PolyBounded16 2 e1_0 ∧ PolyBounded16 2 e1_1 ∧ PolyBounded16 2 e1_2 →
      PolyRepresents e1_0 (e1.getD 0 zeroPoly) ∧ PolyRepresents e1_1 (e1.getD 1 zeroPoly) ∧ PolyRepresents e1_2 (e1.getD 2 zeroPoly) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x54ac#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb1 ∗ StackBelow sp remCap ∗
          ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗ ptsToUninit (sp + 0x8b0#64) 0xa20 ∗
          ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
          polySlots128 (sp + 0x36c0#64) .full (PolyVec128 e1_0) ∗ polySlots128 (sp + 0x38c0#64) .full (PolyVec128 e1_1) ∗
          polySlots128 (sp + 0x3ac0#64) .full (PolyVec128 e1_2) ∗ ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bfc#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗ ptsToUninit (sp + 0x8b0#64) 0xa20 ∗
        ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗ ptsToUninit (sp + 0x36c0#64) 0xb40 ∗ R) post := by
  refine step_ser_e1_prf rb hpl hk hsp_align hsp_bnd hcap hrb_sp hrb_x29 hcoins
    fun rb3 prf0 prf1 prf2 hp0 hp1 hp2 hsp3 hx8_3 hx9_3 hx19_3 hx20_3 hx26_3 hx29_3 => ?_
  have hprf0_len : prf0.length = 128 := hp0 ▸ shake256List_length 128 _
  have hprf1_len : prf1.length = 128 := hp1 ▸ shake256List_length 128 _
  have hprf2_len : prf2.length = 128 := hp2 ▸ shake256List_length 128 _
  have hSpec0 := neonCbd2Poly16_spec hprf0_len; have hSpec1 := neonCbd2Poly16_spec hprf1_len
  have hSpec2 := neonCbd2Poly16_spec hprf2_len; have ⟨he1_0, he1_1, he1_2⟩ := sampleVecCbd2_3_getD hcoins
  rw [← hp0] at he1_0; rw [← hp1] at he1_1; rw [← hp2] at he1_2
  refine Reaches.mono_pre (by sep_perm)
    (step_e1_cbd2_all rb3 hsp_align hprf0_len hprf1_len hprf2_len hsp3 hx8_3 hx9_3 hx19_3 hx20_3 hx29_3
      (R := StackBelow sp remCap ∗ ptsToUninit (sp + 0xa30#64) 0x6a0 ∗
        ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
        ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R)
      fun rbOut hspOut hx26Out hx29Out => ?_)
  refine forget_ptsTo_at (addr := sp + 0x8b0#64) (bs := prf0) ?_
  refine forget_ptsTo_at (addr := sp + 0x930#64) (bs := prf1) ?_
  refine forget_ptsTo_at (addr := sp + 0x9b0#64) (bs := prf2) ?_
  rw [hprf0_len, hprf1_len, hprf2_len]
  refine rw_sep_at (sp_uninit_split sp 0xa30 0x6a0 0x200).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x9b0 128 0x8a0).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x930 128 0x920).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x8b0 128 0x9a0).symm ?_
  generalize neonCbd2Poly16 prf0 = p0 at hSpec0 ⊢
  generalize neonCbd2Poly16 prf1 = p1 at hSpec1 ⊢
  generalize neonCbd2Poly16 prf2 = p2 at hSpec2 ⊢
  refine (hcont rbOut p0 p1 p2 hspOut (hx26Out.trans hx26_3) hx29Out
    ⟨hSpec0.1, hSpec1.1, hSpec2.1⟩
    ⟨(congrArg (PolyRepresents p0) he1_0).mpr hSpec0.2,
     (congrArg (PolyRepresents p1) he1_1).mpr hSpec1.2,
     (congrArg (PolyRepresents p2) he1_2).mpr hSpec2.2⟩).mono_pre ?_
  sep_perm

end E1Prf

/-! ## 4. `e2` AdvSIMD `cbd2` Loop (`+0x55f4 .. +0x5b38`, Sub-Atom `311`) -/

private def e2Cbd2Bytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x55f0 0x548

private def e2Cbd2SubAtom : CodeAtom := subAtom 311 e2Cbd2Bytes

private theorem e2Cbd2Bytes_eq :
    e2Cbd2Bytes = (encapsulate1SerializedAtom.bytes.drop 0x55f0).take 0x548 := fast_slice_eq rfl rfl

private theorem e2Cbd2Sub_loaded (pl : LinkPlacement) :
    CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
      CodeAtomLoaded e2Cbd2SubAtom
        (Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x55f0#64)) :=
  Ntt768SimdBase.codeAtomLoaded_subslice_noRelocs (len := 0x548) e2Cbd2Bytes_eq
    (by decide) (by decide) (by decide)
    (by rw [show encapsulate1SerializedAtom.bytes.length = 31732 from by
        rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl]; decide) (by decide +kernel)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 500000 in
private theorem step_e2_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr9 : rb0.x9 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr e2Cbd2SubAtom.id + 0x0128#64)
        (CodeAtomLoaded e2Cbd2SubAtom plSub ∗
          regsOwn (cbdE2PartARegs rb0 rbS (curPtr + 0x40#64)
            (sp + BitVec.ofNat 64 0x6f0) (sp + BitVec.ofNat 64 0x6d0) bs64) ∗
          cbd2CstSlotsEnc sp 0x750 ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2Cbd2SubAtom.id + 0x0004#64)
      (CodeAtomLoaded e2Cbd2SubAtom plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsEnc sp 0x750 ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x9 := curPtr } := by cases rb0; simp_all
  dsimp only [e2Cbd2SubAtom]; rw [hrb]; dsimp only [cbd2CstSlotsEnc, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x0128
  bupd_match_state [cbd2CstSlotsEnc] (fun rbS =>
    CodeAtomLoaded (subAtom 311 e2Cbd2Bytes) plSub ∗
      regsOwn (cbdE2PartARegs rb0 rbS (curPtr + 0x40#64)
        (sp + BitVec.ofNat 64 0x6f0) (sp + BitVec.ofNat 64 0x6d0) bs64) ∗
      cbd2CstSlotsEnc sp 0x750 ∗ ptsTo curPtr .full bs64 ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdE2PartARegs; rw [hrsp]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_e2_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp stagPtr x8In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = stagPtr) (hr8 : rb0.x8 = x8In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e2Cbd2SubAtom.id + 0x0544#64)
        (CodeAtomLoaded e2Cbd2SubAtom plSub ∗
          regsOwn { rb0 with
            x8 := x8In + 0x100#64, x9 := nextPtr,
            x10 := stagPtr + x8In, x11 := sp + BitVec.ofNat 64 0x6f0,
            pstate := subPState (x8In + 0x100#64) 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsEnc sp 0x750 ∗ cbdScratch25Uninit sp 0x5c0 ∗
          cbdHalfPairsPts (stagPtr + x8In) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2Cbd2SubAtom.id + 0x0128#64)
      (CodeAtomLoaded e2Cbd2SubAtom plSub ∗
        regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x6f0) (sp + BitVec.ofNat 64 0x6d0) bs64) ∗
        cbd2CstSlotsEnc sp 0x750 ∗ cbdScratch25Uninit sp 0x5c0 ∗
        cbdHalfPairsUninit (stagPtr + x8In) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x19 := stagPtr, x8 := x8In } := by cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdScratch25_to_vecs (sp := sp) (off := 0x5c0) fun f1 f2 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded e2Cbd2SubAtom plSub ∗
      regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
        (sp + BitVec.ofNat 64 0x6f0) (sp + BitVec.ofNat 64 0x6d0) bs64) ∗
      cbd2CstSlotsEnc sp 0x750 ∗ vec16N sp 0x5c0 f1 17 ∗ vec16N sp (0x5c0 + 0x150) f2 4 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x5c0 + 0x110)) 32 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x5c0 + 0x130)) 32 ∗
      cbdHalfPairsUninit (stagPtr + x8In) ∗ R) ?_
  dsimp only [e2Cbd2SubAtom]; unfold cbdE2PartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsEnc, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps to 0x0544
  bupd_match_state [cbd2CstSlotsEnc, cbdScratch25Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded (subAtom 311 e2Cbd2Bytes) plSub ∗
      regsOwn { rb0 with
        x8 := x8In + 0x100#64, x9 := nextPtr,
        x10 := stagPtr + x8In, x11 := sp + BitVec.ofNat 64 0x6f0,
        pstate := subPState (x8In + 0x100#64) 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
      cbd2CstSlotsEnc sp 0x750 ∗ cbdScratch25Uninit sp 0x5c0 ∗
      cbdHalfPairsPts (stagPtr + x8In) (hwCbd2OutVec bs64) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_e2_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
    (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x10d0) (hr8 : rb0.x8 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e2Cbd2SubAtom.id + if half.val = 0 then 0x0004#64 else 0x0548#64)
        (CodeAtomLoaded e2Cbd2SubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x9 := nextPtr,
            x10 := sp + BitVec.ofNat 64 (0x10d0 + 0x100 * half.val), x11 := sp + BitVec.ofNat 64 0x6f0,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsEnc sp 0x750 ∗ cbdScratch25Uninit sp 0x5c0 ∗
          cbdHalfSlots sp (0x10d0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2Cbd2SubAtom.id + 0x0128#64)
      (CodeAtomLoaded e2Cbd2SubAtom plSub ∗
        regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
          (sp + BitVec.ofNat 64 0x6f0) (sp + BitVec.ofNat 64 0x6d0) bs64) ∗
        cbd2CstSlotsEnc sp 0x750 ∗ cbdScratch25Uninit sp 0x5c0 ∗
        cbdHalfSlots sp (0x10d0 + 0x100 * half.val) initH ∗ R) post := by
  have hdst : (sp + BitVec.ofNat 64 0x10d0) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x10d0 + 0x100 * half.val) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x10d0 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_e2_partB_core rb0 rbSA bs64 hsp hrsp hr19 hr8 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x10d0 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at hNext ⊢
    dsimp only [e2Cbd2SubAtom]
    sym_branch hbr
    dsimp only [e2Cbd2SubAtom, Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

private theorem step_e2_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 0x10d0)
    (hr8 : rb0.x8 = BitVec.ofNat 64 (0x100 * half.val)) (hr9 : rb0.x9 = curPtr) (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr e2Cbd2SubAtom.id + if half.val = 0 then 0x0004#64 else 0x0548#64)
        (CodeAtomLoaded e2Cbd2SubAtom plSub ∗
          regsOwn { rb0 with
            x8 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x9 := curPtr + 0x40#64,
            x10 := sp + BitVec.ofNat 64 (0x10d0 + 0x100 * half.val), x11 := sp + BitVec.ofNat 64 0x6f0,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          cbd2CstSlotsEnc sp 0x750 ∗ cbdScratch25Uninit sp 0x5c0 ∗
          cbdHalfSlots sp (0x10d0 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗ ptsTo curPtr .full bs64 ∗ R) post) :
    Reaches onExit (plSub.atomAddr e2Cbd2SubAtom.id + 0x0004#64)
      (CodeAtomLoaded e2Cbd2SubAtom plSub ∗ regsOwn rb0 ∗ cbd2CstSlotsEnc sp 0x750 ∗ cbdScratch25Uninit sp 0x5c0 ∗
        cbdHalfSlots sp (0x10d0 + 0x100 * half.val) initH ∗ ptsTo curPtr .full bs64 ∗ R) post := by
  refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
    (step_e2_partA rb0 hsp hrsp hr9 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
        (step_e2_partB half rb0 rbSA bs64 initH hsp hrsp hr19 hr8 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

section SubCombineE2
attribute [local irreducible]
  cbd2CstSlotsEnc cbdScratch25Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  hwCbd2OutVec neonCbd2Poly16 PolyVec128

private theorem step_e2_cbd2_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp inPtr : BitVec 64} {bs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hbs : bs.length = 128)
    (hrb_sp : rb.sp = sp) (hrb_x8 : rb.x8 = 0#64)
    (hrb_x9 : rb.x9 = inPtr) (hrb_x19 : rb.x19 = sp + 0x10d0#64)
    (hcont : ∀ rbL : MachineRegs,
      rbL.sp = sp → rbL.x26 = rb.x26 → rbL.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5b38#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rbL ∗ ptsTo inPtr .full bs ∗
          ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
          polySlots128 (sp + 0x10d0#64) .full (PolyVec128 (neonCbd2Poly16 bs)) ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x55f4#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ ptsTo inPtr .full bs ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        cbdHalfSlots sp 0x10d0 (fun _ => 0#128) ∗
        cbdHalfSlots sp (0x10d0 + 0x100) (fun _ => 0#128) ∗ R) post := by
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  have h500 : ptsToUninit (sp + 0x500#64) 0x250 =
      (ptsToUninit (sp + 0x500#64) 0xc0 ∗ cbdScratch25Uninit sp 0x5c0) := by
    rw [sp_uninit_split sp 0x500 0xc0 0x190, ptsToUninit_eq_cbdScratch25 sp 0x5c0]
  rw [h500, cbd2CstSlots_eq_enc sp, ptsTo_split128_64 inPtr .full hbs]
  have hpc0 : pl.atomAddr encapsulate1SerializedAtom.id + 0x55f4#64 =
      (Ntt768SimdBase.shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x55f0#64)).atomAddr
        e2Cbd2SubAtom.id + 0x0004#64 := by
    change _ = (pl.atomAddr encapsulate1SerializedAtom.id + 0x55f0#64) + 0x0004#64
    rw [BitVec.add_assoc]; rfl
  rw [hpc0]
  nth_rw 1 [AtomSep.pers_dup (Encaps1LoadedCtx pl)]
  rw [AtomSep.sepConj_assoc]
  refine Reaches.mono_pre
    (AtomSep.sepConj_mono_left _ ((Encaps1Defs.ctx_ser pl).trans (e2Cbd2Sub_loaded pl))) ?_
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_frame; exact AtomSep.Entails.refl _)
    (step_e2_half ⟨0, by decide⟩
      rb (fun _ => 0#128) hsp hrb_sp hrb_x19 hrb_x8 hrb_x9 ht64 fun rb0' => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte]; sep_frame; exact AtomSep.Entails.refl _)
    (step_e2_half ⟨1, by decide⟩
      ({ rb with
          x8 := 0x100#64, x9 := inPtr + 0x40#64, x10 := sp + 0x10d0#64,
          x11 := sp + 0x6f0#64, pstate := subPState 0x100#64 0x200#64,
          fpsr := rb0'.fpsr, simd := rb0'.simd })
      (fun _ => 0#128) hsp hrb_sp hrb_x19 rfl rfl hd64 fun rb1' => ?_)
  dsimp only [e2Cbd2SubAtom, Nat.reduceMul, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
  refine exit_ser_subAtom 311 0x55f0 0x548 0x5b38 e2Cbd2Bytes rfl ?_
  refine Reaches.mono_pre ?_
    (hcont { rb with
        x8 := 0x200#64, x9 := inPtr + 0x40#64 + 0x40#64, x10 := sp + 0x11d0#64,
        x11 := sp + 0x6f0#64, pstate := subPState 0x200#64 0x200#64,
        fpsr := rb1'.fpsr, simd := rb1'.simd } hrb_sp rfl rfl)
  rw [h500, cbd2CstSlots_eq_enc sp, ptsTo_split128_64 inPtr .full hbs,
      ← cbdPoly32Slots_eq_polySlots128 sp 0x10d0, ← cbdHalves_eq_poly32Slots sp 0x10d0]
  sep_perm

end SubCombineE2

/-! ## 5. `e2` PRF + Spill + `u` Zeroing & Combined Phase 3 (`+0x4bfc .. +0x5c4c`) -/

private def e2PrfSetupBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x54ac 0x74

private def e2PrfCopyZeroBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x5524 0xd0

private def e2SpillBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x5b38 0x110

private theorem split_e2_spill_dst (sp : BitVec 64) :
    ptsToUninit (sp + 0x500#64) 0x250 =
      (uninitSlots16 sp 0x500 30 ∗ ptsToUninit (sp + 0x6e0#64) 16 ∗
       ptsToUninit (sp + 0x6f0#64) 16 ∗ ptsToUninit (sp + 0x700#64) 16 ∗
       ptsToUninit (sp + 0x710#64) 16 ∗ ptsToUninit (sp + 0x720#64) 0x30) := by
  rw [sp_uninit_split sp 0x500 480 0x70, ptsToUninit_eq_uninitSlots16 sp 0x500 30 (by decide),
      sp_uninit_split sp 0x6e0 16 0x60, sp_uninit_split sp 0x6f0 16 0x50,
      sp_uninit_split sp 0x700 16 0x40, sp_uninit_split sp 0x710 16 0x30]

private theorem fold_e2SpillSlots (sp : BitVec 64) (vecs : Fin 32 → BitVec 128) :
    (ptsTo (sp + 0x500#64) .full (leBytes128 (vecs ⟨31, by decide⟩)) ∗ ptsTo (sp + 0x510#64) .full (leBytes128 (vecs ⟨30, by decide⟩)) ∗
     ptsTo (sp + 0x520#64) .full (leBytes128 (vecs ⟨29, by decide⟩)) ∗ ptsTo (sp + 0x530#64) .full (leBytes128 (vecs ⟨28, by decide⟩)) ∗
     ptsTo (sp + 0x540#64) .full (leBytes128 (vecs ⟨27, by decide⟩)) ∗ ptsTo (sp + 0x550#64) .full (leBytes128 (vecs ⟨26, by decide⟩)) ∗
     ptsTo (sp + 0x560#64) .full (leBytes128 (vecs ⟨25, by decide⟩)) ∗ ptsTo (sp + 0x570#64) .full (leBytes128 (vecs ⟨24, by decide⟩)) ∗
     ptsTo (sp + 0x580#64) .full (leBytes128 (vecs ⟨23, by decide⟩)) ∗ ptsTo (sp + 0x590#64) .full (leBytes128 (vecs ⟨22, by decide⟩)) ∗
     ptsTo (sp + 0x5a0#64) .full (leBytes128 (vecs ⟨21, by decide⟩)) ∗ ptsTo (sp + 0x5b0#64) .full (leBytes128 (vecs ⟨20, by decide⟩)) ∗
     ptsTo (sp + 0x5c0#64) .full (leBytes128 (vecs ⟨19, by decide⟩)) ∗ ptsTo (sp + 0x5d0#64) .full (leBytes128 (vecs ⟨18, by decide⟩)) ∗
     ptsTo (sp + 0x5e0#64) .full (leBytes128 (vecs ⟨17, by decide⟩)) ∗ ptsTo (sp + 0x5f0#64) .full (leBytes128 (vecs ⟨16, by decide⟩)) ∗
     ptsTo (sp + 0x600#64) .full (leBytes128 (vecs ⟨15, by decide⟩)) ∗ ptsTo (sp + 0x610#64) .full (leBytes128 (vecs ⟨14, by decide⟩)) ∗
     ptsTo (sp + 0x620#64) .full (leBytes128 (vecs ⟨13, by decide⟩)) ∗ ptsTo (sp + 0x630#64) .full (leBytes128 (vecs ⟨12, by decide⟩)) ∗
     ptsTo (sp + 0x640#64) .full (leBytes128 (vecs ⟨11, by decide⟩)) ∗ ptsTo (sp + 0x650#64) .full (leBytes128 (vecs ⟨10, by decide⟩)) ∗
     ptsTo (sp + 0x660#64) .full (leBytes128 (vecs ⟨9, by decide⟩)) ∗ ptsTo (sp + 0x670#64) .full (leBytes128 (vecs ⟨8, by decide⟩)) ∗
     ptsTo (sp + 0x680#64) .full (leBytes128 (vecs ⟨7, by decide⟩)) ∗ ptsTo (sp + 0x690#64) .full (leBytes128 (vecs ⟨6, by decide⟩)) ∗
     ptsTo (sp + 0x6a0#64) .full (leBytes128 (vecs ⟨5, by decide⟩)) ∗ ptsTo (sp + 0x6b0#64) .full (leBytes128 (vecs ⟨4, by decide⟩)) ∗
     ptsTo (sp + 0x6c0#64) .full (leBytes128 (vecs ⟨3, by decide⟩)) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 (vecs ⟨2, by decide⟩)) ∗
     ptsToUninit (sp + 0x6e0#64) 16 ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 (vecs ⟨1, by decide⟩)) ∗
     ptsToUninit (sp + 0x700#64) 16 ∗ ptsTo (sp + 0x710#64) .full (leBytes128 (vecs ⟨0, by decide⟩))) =
    e2SpillSlots sp vecs := by
  simp only [e2SpillSlots, e2RevSlotsFrom, Nat.reduceAdd, Nat.reduceMod,
    AtomSep.sepConj_emp, AtomSep.sepConj_assoc]

section E2Closure
attribute [local irreducible] PolyVec128 Encaps1LoadedCtx cbd2CstSlots shake256List samplePolyCbd2

set_option maxHeartbeats 400000 in
set_option maxRecDepth 200000 in
private theorem step_ser_e2_prf_cbd2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {coins : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hcoins : coins.length = 32)
    (hcont : ∀ (rbL : MachineRegs) (e2 : Poly16),
      rbL.sp = sp → rbL.x26 = rb.x26 → rbL.x29 = sp + 0x4240#64 →
      PolyBounded16 2 e2 →
      PolyRepresents e2 (samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5b38#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rbL ∗ StackBelow sp remCap ∗
          ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
          ptsToUninit (sp + 0x8b0#64) 0x820 ∗
          polySlots128 (sp + 0x10d0#64) .full (PolyVec128 e2) ∗
          ptsToUninit (sp + 0x3090#64) 48 ∗ ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x54ac#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x8b0#64) 0xa20 ∗
        ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
        ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hprf_len : (shake256List 128 (coins ++ [6#8])).length = 128 := shake256List_length 128 _
  have hm6 : (coins ++ [6#8]).length = 33 := by simp [hcoins]
  have hb_3090_33 := sp_off_bnd hsp_bnd 0x3090 33
  rw [show rb = { rb with sp := sp, x29 := sp + 0x4240#64 } by cases rb; simp_all]
  rw [sp_uninit_split sp 0x8b0 128 0x9a0, ptsToUninit_eq_uninitSlots16 sp 0x8b0 8 (by decide),
      sp_uninit_split sp 0x930 0x7a0 0x200, sp_uninit_split sp 0x10d0 128 384,
      coins_pair_sp sp 0x3090 .full hcoins, sp_uninit_split sp 0x30b0 1 15,
      sp_uninit_split sp 0x3cc0 128 0x4c0,
      sp_uninit_split sp 0x3d40 32 0x4a0, sp_uninit_split sp 0x3d60 8 0x498,
      sp_uninit_split sp 0x3d68 8 0x490, sp_uninit_split sp 0x3d70 8 0x488,
      sp_uninit_split sp 0x3d78 8 0x480]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x8b0) (n := 8) fun _ => ?_)
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine enter_ser_subAtom 312 0x54ac 0x74 e2PrfSetupBytes (hbs := fast_slice_eq rfl rfl) ?_
  ntt768_chunk_steps to 0x74
  refine exit_ser_subAtom 312 0x54ac 0x74 0x5520 e2PrfSetupBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc]
  refine forget_zero8_sp sp 0x8b0 ?_
  refine rw_sep_at (coins_msg33_sp sp 0x3090 6#8 hcoins) ?_
  refine rw_sep_at (slicePair_sp sp 0x3d60 (sp + 0x3090#64) (sp + 0x3090#64) hm6 hm6) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb0
  refine step_p3_call 0x5520 (rb := rb0) (cap := remCap)
    (keccak2_136_1fSingleSpec_frameX30 128 .full .full (sp + 0x3090#64) (coins ++ [6#8]))
    hsp_align hcap hpl.ven_5520
    (k136_1f_target_eq pl ▸ AbiCallOk.mono_ctx (ctx_keccak pl)
      (hk.keccak2_136_1f_single_ok onExit 128 .full .full (sp + 0x3090#64) (coins ++ [6#8])))
    (fun rbK hcsK => ?_) (hw := fast_call26_word rfl)
    (hpre := by
      dsimp only [keccak2_136_1fSingleSpec]
      have hp : (128 = 32 ∨ 128 = 128) ∧ rb0.x2 = BitVec.ofNat 64 128 ∧ rb0.x4 = BitVec.ofNat 64 128 ∧
          (coins ++ [6#8]).length < 2 ^ 32 ∧ (sp + 0x3090#64).toNat + (coins ++ [6#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm6]; decide, by rw [hm6]; exact hb_3090_33⟩
      sep_frame; exact .rfl)
  dsimp only [keccak2_136_1fSingleSpec]
  have hsp_K : rbK.sp = sp := hcsK.sp_eq; have hx19_K : rbK.x19 = sp + 0x10d0#64 := hcsK.x19_eq
  have hx26_K : rbK.x26 = rb.x26 := hcsK.x26_eq; have hx29_K : rbK.x29 = sp + 0x4240#64 := hcsK.x29_eq
  rw [show rbK = { rbK with sp := sp, x19 := sp + 0x10d0#64, x26 := rb.x26, x29 := sp + 0x4240#64 } by cases rbK; simp_all]
  have hSpecE2 := neonCbd2Poly16_spec hprf_len
  generalize hprf_def : shake256List 128 (coins ++ [6#8]) = prfE2 at hprf_len hSpecE2 ⊢
  refine forget_ptsTo_at (addr := sp + 0x3090#64) (bs := coins ++ [6#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x3d60#64)
    (bs := keccakSlicePairBytes (sp + 0x3090#64) (coins ++ [6#8]).length (sp + 0x3090#64) (coins ++ [6#8]).length) ?_
  refine forget_ptsTo_at (addr := sp + 0x10d0#64) (bs := prfE2) ?_
  rw [hm6, keccakSlicePairBytes_length, hprf_len]
  have hx1_0 : rb0.x1 = sp + 0x8b0#64 := rfl; have hsp_0 : rb0.sp = sp := rfl
  rw [hx1_0, hsp_0]
  refine rw_sep_at (sp_uninit_split sp 0x3090 33 15).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3d60 32 0x480).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x3d40 32 0x4a0).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x10d0 128 384).symm ?_
  rw [ptsToUninit_eq_uninitSlots16 sp 0x10d0 32 (by decide),
      ptsToUninit_eq_uninitSlots16 sp 0x3cc0 8 (by decide), oct_128_ptsTo sp 0x8b0 .full hprf_len]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x10d0) (n := 32) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x3cc0) (n := 8) fun _ => ?_)
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine enter_ser_subAtom 313 0x5524 0xd0 e2PrfCopyZeroBytes (hbs := fast_slice_eq rfl rfl) ?_
  ntt768_chunk_steps to 0xd0
  refine exit_ser_subAtom 313 0x5524 0xd0 0x55f4 e2PrfCopyZeroBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc]
  refine rw_sep_at (oct_128_ptsTo sp 0x3cc0 .full hprf_len).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x8b0 .full hprf_len).symm ?_
  refine forget_ptsTo_at (addr := sp + 0x8b0#64) (bs := prfE2) ?_; rw [hprf_len]
  refine rw_sep_at (sp_uninit_split sp 0x8b0 128 0x7a0).symm ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb1
  refine Reaches.mono_pre (by
    dsimp only [cbdHalfSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_perm)
    (step_e2_cbd2_loop rb1 hsp_align hprf_len rfl rfl rfl rfl
      (R := StackBelow sp remCap ∗ ptsToUninit (sp + 0x8b0#64) 0x820 ∗
        ptsToUninit (sp + 0x3090#64) 48 ∗ ptsToUninit (sp + 0x3d40#64) 0x4c0 ∗ R)
      fun rbL hspL hx26L hx29L => ?_)
  refine forget_ptsTo_at (addr := sp + 0x3cc0#64) (bs := prfE2) ?_; rw [hprf_len]
  refine rw_sep_at (sp_uninit_split sp 0x3cc0 128 0x4c0).symm ?_
  generalize neonCbd2Poly16 prfE2 = e2 at hSpecE2 ⊢
  have hrepE2 : PolyRepresents e2 (samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))) := by
    rw [hprf_def]; exact hSpecE2.2
  refine (hcont rbL e2 hspL hx26L hx29L hSpecE2.1 hrepE2).mono_pre ?_
  generalize polySlots128 (sp + 0x10d0#64) .full (PolyVec128 e2) = sOut
  sep_frame

set_option maxHeartbeats 400000 in
set_option maxRecDepth 200000 in
private theorem step_ser_e2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {coins : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hcoins : coins.length = 32)
    (hcont : ∀ (rb' : MachineRegs) (e2 : Poly16),
      rb'.sp = sp → rb'.x19 = sp + 0x8b0#64 → rb'.x26 = rb.x26 → rb'.x29 = sp + 0x4240#64 →
      PolyBounded16 2 e2 →
      PolyRepresents e2 (samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5c4c#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp remCap ∗
          e2SpillSlots sp (PolyVec128 e2) ∗ ptsToUninit (sp + 0x720#64) 0x190 ∗
          ptsTo (sp + 0x8b0#64) .full (List.replicate 1536 0#8) ∗
          ptsToUninit (sp + 0xeb0#64) 0x420 ∗ ptsToUninit (sp + 0x3090#64) 48 ∗
          ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x54ac#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x8b0#64) 0xa20 ∗
        ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
        ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post := by
  refine step_ser_e2_prf_cbd2 rb hpl hk hsp_align hsp_bnd hcap hrb_sp hrb_x29 hcoins
    fun rbL e2 hspL hx26L hx29L hbndE2 hrepE2 => ?_
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hb_8b0_1536 := sp_off_bnd hsp_bnd 0x8b0 1536
  rw [show rbL = { rbL with sp := sp, x26 := rb.x26, x29 := sp + 0x4240#64 } by cases rbL; simp_all]
  rw [split_e2_spill_dst sp]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x500) (n := 30) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x6f0#64) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16_to_vec (addr := sp + 0x710#64) fun _ => ?_)
  dsimp only [polySlots128, vecSlotsFrom, vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, Nat.add_zero, BitVec.ofNat_eq_ofNat]
  refine enter_ser_subAtom 314 0x5b38 0x110 e2SpillBytes (hbs := fast_slice_eq rfl rfl) ?_
  ntt768_chunk_steps to 0x110
  refine exit_ser_subAtom 314 0x5b38 0x110 0x5c48 e2SpillBytes rfl ?_
  simp only [hadd_norm]
  have hfold_src : vecSlotsFrom (sp + 0x10d0#64) .full (PolyVec128 e2) 0 0 32 =
      polySlots128 (sp + 0x10d0#64) .full (PolyVec128 e2) := rfl
  dsimp only [vecSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hfold_src
  refine rw_sep_at hfold_src ?_; refine forget_polySlots128 (sp + 0x10d0#64) (PolyVec128 e2) ?_
  refine forget_cbd2CstSlots sp ?_
  refine rw_sep_at (sp_uninit_split sp 0x720 0x30 0x160).symm ?_
  refine rw_sep_at (sp_uninit_split sp 0x8b0 0x820 0x200).symm ?_
  rw [sp_uninit_split sp 0x8b0 1536 0x420]
  refine rw_sep_at (fold_e2SpillSlots sp (PolyVec128 e2)) ?_
  refine bind_regs (by sep_cancel; exact Entails.refl _) ?_; intro rb2
  refine step_p3_memset hpl rb2 (sp := sp) (dst := sp + 0x8b0#64) (cap := remCap) (len := 1536)
    (off := 0x5c48) hpl.ven_5c48 hsp_align hb_8b0_1536 (hcont := fun rbM hcsM => ?_)
  have hspM : rbM.sp = sp := hcsM.sp_eq; have hx19M : rbM.x19 = sp + 0x8b0#64 := hcsM.x19_eq
  have hx26M : rbM.x26 = rb.x26 := hcsM.x26_eq; have hx29M : rbM.x29 = sp + 0x4240#64 := hcsM.x29_eq
  refine (hcont rbM e2 hspM hx19M hx26M hx29M hbndE2 hrepE2).mono_pre ?_
  generalize e2SpillSlots sp (PolyVec128 e2) = se2
  sep_frame

end E2Closure

section Phase3Top
attribute [local irreducible] PolyVec128 Encaps1LoadedCtx polySlots128 cbd2CstSlots e2SpillSlots

/-- Combined Phase 3 (`+0x4bfc .. +0x5c4c` of `encapsulate1SerializedAtom`): samples `e1[0..2]`
and `e2` via `SHAKE-256` PRF and NEON `cbd2`, spills `e2` into `e2SpillSlots sp (PolyVec128 e2)`,
and zeroes `u` (`1,536` B at `sp + 0x8b0`). -/
theorem step_ser_phase3_e1e2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {remCap : Nat} {coins : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hpl : Encaps1Placement pl) (hk : KeccakNeonContracts pl)
    (hsp_align : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hcap : 1136 ≤ remCap)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x4240#64)
    (hcoins : coins.length = 32)
    (hcont : ∀ (rb' : MachineRegs) (e1_0 e1_1 e1_2 e2 : Poly16),
      rb'.sp = sp → rb'.x19 = sp + 0x8b0#64 → rb'.x26 = rb.x26 → rb'.x29 = sp + 0x4240#64 →
      let e1 := sampleVecCbd2 3 coins 3
      let e2Spec := samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))
      (PolyBounded16 2 e1_0 ∧ PolyBounded16 2 e1_1 ∧ PolyBounded16 2 e1_2 ∧ PolyBounded16 2 e2) →
      (PolyRepresents e1_0 (e1.getD 0 zeroPoly) ∧
        PolyRepresents e1_1 (e1.getD 1 zeroPoly) ∧
        PolyRepresents e1_2 (e1.getD 2 zeroPoly) ∧
        PolyRepresents e2 e2Spec) →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x5c4c#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp remCap ∗
          e2SpillSlots sp (PolyVec128 e2) ∗
          ptsToUninit (sp + 0x720#64) 0x190 ∗
          ptsTo (sp + 0x8b0#64) .full (List.replicate 1536 0#8) ∗
          ptsToUninit (sp + 0xeb0#64) 0x420 ∗
          ptsToUninit (sp + 0x3090#64) 48 ∗
          polySlots128 (sp + 0x36c0#64) .full (PolyVec128 e1_0) ∗
          polySlots128 (sp + 0x38c0#64) .full (PolyVec128 e1_1) ∗
          polySlots128 (sp + 0x3ac0#64) .full (PolyVec128 e1_2) ∗
          ptsToUninit (sp + 0x3cc0#64) 0x540 ∗ R) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x4bfc#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x500#64) 0x250 ∗ cbd2CstSlots sp ∗
        ptsToUninit (sp + 0x8b0#64) 0xa20 ∗
        ptsTo (sp + 0x3090#64) .full coins ∗ ptsToUninit (sp + 0x30b0#64) 16 ∗
        ptsToUninit (sp + 0x36c0#64) 0xb40 ∗ R) post := by
  refine step_ser_e1 rb hpl hk hsp_align hsp_bnd hcap hrb_sp hrb_x29 hcoins
    fun rb1 e1_0 e1_1 e1_2 hsp1 hx26_1 hx29_1 hbnd1 hrep1 => ?_
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_ser_e2 rb1 hpl hk hsp_align hsp_bnd hcap hsp1 hx29_1 hcoins
      fun rb' e2 hsp' hx19' hx26' hx29' hbnd2 hrep2 => ?_)
  refine (hcont rb' e1_0 e1_1 e1_2 e2 hsp' hx19' (hx26'.trans hx26_1) hx29'
    ⟨hbnd1.1, hbnd1.2.1, hbnd1.2.2, hbnd2⟩ ⟨hrep1.1, hrep1.2.1, hrep1.2.2, hrep2⟩).mono_pre ?_
  sep_perm

end Phase3Top

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseE2
