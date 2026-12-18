/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEBase -- proof-setup: allow-public-import
import ProofLib
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd
import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttSSetup
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs

/-!
# `eHat` `cbd2` & Forward NTT (`KyberKeyGenNoiseECbdNtt`)

Verifies the rolled 4-iteration `cbd2` + binomial forward NTT loop for `eHat` (`+0x527c .. +0x69a4`,
`1,482` instructions) in `kyberKeyGenNeonAtom`:
- Reuses pure NEON `cbd2` and binomial NTT lemmas from `FromSeedCbdPure`, `FromSeedCbdBase`,
  `FromSeedNttPure`, `FromSeedNtt8hBase`, and `FromSeedNtt42BS`.
- Slices `+0x527c .. +0x69a4` into relocation-free `subAtom`s (`step_kgE_copy`, `step_kgCbd2E`,
  4-chunk `step_kgNtt8hE`, `step_kgNtt42BE`, and the loop back-edge).
- Composes 4 iterations (`nonces 4..7`) into `polyVec4Sep (sp + 0x0950#64) .full eHat16` and
  reclaims all temporary stack slots.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseECbdNtt

open Arm64 (PState leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails MachineRegs Reaches SepProp SimdRegs StackBelow
  ptsTo ptsTo_append ptsToUninit regsOwn subPState
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.SHA3 (shake256List)
open CryptoGames.MLKEM (Poly Poly16 zeroPoly polyNtt samplePolyCbd2 sampleVecCbd2)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  ctx_kyberKeyGenNeon ctx_zeta polyVec4Sep Vec4Represents kgCbd2CstSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseEBase (
  kgNoiseEPostKeccakOff kgNoiseE4Bufs KgNoiseECbdNttSpec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  zetaAtom vecSlotsFrom vecSlotsFrom_eq_ptsTo vecs128BytesFrom_length
  uninitSlots16 ptsToUninit_eq_uninitSlots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  bind_regs reaches_enter_named_subAtom reaches_exit_named_subAtom
  poly32Bytes reaches_with_scratch512 reaches_restore_scratch512
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedPolyBase (
  vecBinomLayer7 vecStage8h vecBinomAfter8 vecStage4 vecStage2 vecBarrett simdBarrett_mla_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase (
  genSlots16 reaches_with_genSlots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdBase (
  cbd2CstSlotsLitDec cbd2CstSlotsLitDec_eq_dec cbdScratch23Uninit ptsToUninit_eq_cbdScratch23
  cbdPoly32Slots_eq_poly32Bytes reaches_with_vecSlots reaches_restore_vecSlots
  reaches_poly32_to_cbdUninit32 cbdEPartARegs cbd_two_halves_dq
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure (binomNtt_cbd2_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  fin2_cases pass_hNext cbdUninit32 cbdHalfSlots cbdPoly32Slots
  cbd2CstSlotsDec cbd2CstSlotsDec_to_uninit
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure (
  poly32Bytes_nttBinom_cbd2
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase (
  rzr15 outPoly32Slots outPoly32Slots_eq_poly32
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt42BS (
  bne_0x40_true_of_lt bne_0x80_true_of_lt stage4_step_pair_eq stage2_step_pair_eq
  bv64_add_def trunc16_f301 readReg64_gpr9 readReg64_gpr18 bv_step4 bv_step8 pair_ptr_step32
  step_poly16_loop stage4_enter_pair stage4_exit_pair stage2_enter_pair stage2_exit_pair
  step_ntt42B_pipeline
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front bind_regs2
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseR18hStep (bnAt)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (
  sub_pc_enter_gen sub_pc_adv_gen
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttSSetup (
  sp_uninit_split oct_128_ptsTo rw_sep_at bind_regs_at forget_ptsTo_at
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonPolyNttBinomial16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)

/-! ## 1. Atom Length, Loop-Invariant GPR Bundle, & Shifted Constant/Scratch Partitions -/

private theorem kyberKeyGenNeonAtom_len : kyberKeyGenNeonAtom.bytes.length = 29396 :=
  (AtomSep.Process.fastLenBytes_eq_length _).symm.trans rfl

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

private def winKgE : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
    0x527c 0x1728

private theorem winKgE_eq :
    winKgE = (kyberKeyGenNeonAtom.bytes.drop 0x527c).take 0x1728 :=
  fast_slice_eq rfl rfl

private theorem kgE_slice_eq (sub : List (BitVec 8)) {off len : Nat}
    (hbound : off + len ≤ 0x1728)
    (hsub : sub = (winKgE.drop off).take len) :
    sub = (kyberKeyGenNeonAtom.bytes.drop (0x527c + off)).take len := by
  rw [hsub, winKgE_eq, List.drop_take, List.drop_drop, List.take_take,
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

private theorem cbdUninit32_eq_uninit16N (sp : BitVec 64) (off : Nat) :
    cbdUninit32 sp off = uninit16N sp off 32 := by
  dsimp only [cbdUninit32, uninit16N]
  simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]

private theorem reaches_cbdScratch23_to_vecs {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {off : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ (f1 f2 : Nat → BitVec 128),
      Reaches onExit pc
        (vec16N sp off f1 18 ∗
          ptsToUninit (sp + BitVec.ofNat 64 (off + 0x120)) 32 ∗
          vec16N sp (off + 0x140) f2 3 ∗ P) post) :
    Reaches onExit pc (cbdScratch23Uninit sp off ∗ P) post := by
  have heq : cbdScratch23Uninit sp off =
      (uninit16N sp off 18 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 0x120)) 32 ∗
        uninit16N sp (off + 0x140) 3) := by
    dsimp only [cbdScratch23Uninit, uninit16N]
    simp only [AtomSep.sepConj_emp, Nat.add_zero, Nat.add_assoc, Nat.reduceAdd]
    apply Entails.antisymm <;> sep_perm
  rw [heq]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninit16N_to_vec16N (off := off) (n := 18) fun f1 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninit16N_to_vec16N (off := off + 0x140) (n := 3) fun f2 =>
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

/-- Loop-invariant GPR constants live throughout the 4-iteration `eHat` loop
(`+0x53e0 .. +0x69a4`). -/
private structure KgELoopInv (sp zetaAddr : BitVec 64) (rb : MachineRegs) : Prop where
  hsp  : rb.sp  = sp
  hx29 : rb.x29 = sp + 0x63a0#64
  hx3  : rb.x3  = 0xfbb2#64
  hx4  : rb.x4  = 0xf9be#64
  hx5  : rb.x5  = 0x53be#64
  hx6  : rb.x6  = 0x997e#64
  hx7  : rb.x7  = 0xfd57#64
  hx10 : rb.x10 = 0x019b#64
  hx11 : rb.x11 = 0x229b#64
  hx12 : rb.x12 = 0x6833#64
  hx13 : rb.x13 = 0xf9dd#64
  hx14 : rb.x14 = 0xc0dd#64
  hx15 : rb.x15 = 0xf301#64
  hx16 : rb.x16 = 0x4ebf#64
  hx19 : rb.x19 = zetaAddr
  hx20 : rb.x20 = 0x47fa#64
  hx21 : rb.x21 = sp + 0x5250#64
  hx22 : rb.x22 = 0x9257#64
  hx23 : rb.x23 = 0x03f9#64
  hx24 : rb.x24 = 0x5ef9#64
  hx25 : rb.x25 = 0x02dc#64
  hx26 : rb.x26 = 0xd6dc#64
  hx27 : rb.x27 = 0x0260#64
  hx28 : rb.x28 = 0x2260#64
  hx30 : rb.x30 = 0xf9fa#64

private def kgCbdCstNtt (sp : BitVec 64) : SepProp :=
  ptsTo (sp + 0x660#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 0x03020302030203020100010001000100#128)

private theorem kgCbd2CstSlots_eq_ntt_dec (sp : BitVec 64) :
    kgCbd2CstSlots sp = (kgCbdCstNtt sp ∗ cbd2CstSlotsDec sp 0x7f0) := by
  rw [← cbd2CstSlotsLitDec_eq_dec sp 0x7f0]
  dsimp only [kgCbd2CstSlots, kgCbdCstNtt, cbd2CstSlotsLitDec, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  rw [AtomSep.sepConj_assoc]

/-! ## 2. PRF Buffer Copy & Constant Setup (`+0x527c .. +0x53e0`) -/

private def subKgECopy : CodeAtom :=
  subAtom 99600
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
      0x527c 0x164)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
private theorem step_kgE_copy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf4 prf5 prf6 prf7 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (_hsp : sp.toNat % 16 = 0)
    (hrsp : rb.sp = sp) (hr19 : rb.x19 = pl.atomAddr zetaAtom.id)
    (hr21 : rb.x21 = sp + 0x5250#64) (hr23 : rb.x23 = sp + 0x0950#64)
    (hr29 : rb.x29 = sp + 0x63a0#64)
    (hp4 : prf4.length = 128) (hp5 : prf5.length = 128)
    (hp6 : prf6.length = 128) (hp7 : prf7.length = 128)
    (hNext : ∀ rbE : MachineRegs,
      KgELoopInv sp (pl.atomAddr zetaAtom.id) rbE →
      rbE.x1 = sp + 0x5bd0#64 → rbE.x17 = 0#64 → rbE.x8 = (sp + 0x0950#64) + 16#64 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rbE ∗
         ptsTo (sp + 0x5bd0#64) .full prf4 ∗
         ptsTo (sp + 0x5c50#64) .full prf5 ∗
         ptsTo (sp + 0x5cd0#64) .full prf6 ∗
         ptsTo (sp + 0x5d50#64) .full prf7 ∗
         ptsToUninit (sp + 0x5250#64) 0x0080 ∗
         ptsToUninit (sp + 0x5a30#64) 0x0080 ∗
         ptsToUninit (sp + 0x5ab0#64) 0x0080 ∗
         ptsToUninit (sp + 0x5b30#64) 0x0080 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x527c#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗
       ptsToUninit (sp + 0x5bd0#64) 0x0200 ∗
       ptsTo (sp + 0x5250#64) .full prf7 ∗
       ptsTo (sp + 0x5a30#64) .full prf4 ∗
       ptsTo (sp + 0x5ab0#64) .full prf5 ∗
       ptsTo (sp + 0x5b30#64) .full prf6 ∗ R) post := by
  rw [show rb =
      { rb with sp := sp, x19 := pl.atomAddr zetaAtom.id,
                x21 := sp + 0x5250#64, x23 := sp + 0x0950#64, x29 := sp + 0x63a0#64 } by
      cases rb; simp_all]
  refine reaches_enter_named_subAtom (len := 0x164) subKgECopy rfl kyberKeyGenNeonAtom_len
    (kgE_slice_eq subKgECopy.bytes (off := 0) (len := 0x164) (by decide) (fast_slice_eq rfl rfl)) fun pl' hlink => ?_
  rw [ptsToUninit_eq_uninitSlots16 sp 0x5bd0 32 (by decide),
      oct_128_ptsTo sp 0x5250 .full hp7,
      oct_128_ptsTo sp 0x5a30 .full hp4,
      oct_128_ptsTo sp 0x5ab0 .full hp5,
      oct_128_ptsTo sp 0x5b30 .full hp6]
  dsimp only [uninitSlots16]
  decaps_fast_steps to 0x164
  refine reaches_exit_named_subAtom subKgECopy rfl hlink (endOff := 0x53e0) (by decide) ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5bd0 .full hp4).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5c50 .full hp5).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5cd0 .full hp6).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5d50 .full hp7).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5250 .full hp7).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5a30 .full hp4).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5ab0 .full hp5).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x5b30 .full hp6).symm ?_
  refine forget_ptsTo_at (addr := sp + 0x5250#64) (bs := prf7) ?_
  refine forget_ptsTo_at (addr := sp + 0x5a30#64) (bs := prf4) ?_
  refine forget_ptsTo_at (addr := sp + 0x5ab0#64) (bs := prf5) ?_
  refine forget_ptsTo_at (addr := sp + 0x5b30#64) (bs := prf6) ?_
  rw [hp4, hp5, hp6, hp7]
  refine bind_regs_at (by sep_cancel; exact Entails.refl _) fun rbEnd hrEnd => ?_
  have hinv : KgELoopInv sp (pl.atomAddr zetaAtom.id) rbEnd := by
    rw [hrEnd]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx1 : rbEnd.x1 = sp + 0x5bd0#64 := by
    rw [hrEnd]; change (sp + 20480#64) + 3024#64 = sp + 0x5bd0#64; rw [BitVec.add_assoc]; rfl
  have hx17 : rbEnd.x17 = 0#64 := by rw [hrEnd]
  have hx8 : rbEnd.x8 = (sp + 0x0950#64) + 16#64 := by rw [hrEnd]; rfl
  refine Reaches.mono_pre ?_ (hNext rbEnd hinv hx1 hx17 hx8)
  sep_cancel

/-! ## 3. `eHat` NEON `cbd2` Stepper (`+0x53e0 .. +0x59b8`) -/

private def subKgCbd2EBytes : List (BitVec 8) :=
  slice_atom_bytes%
    rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
    0x53e0 0x5d8

private def subKgCbd2E : CodeAtom := subAtom 99601 subKgCbd2EBytes
private #derive_code_word_tree subKgCbd2E

private theorem step_kgCbd2E_partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp curPtr oldX8 : BitVec 64} {dq : Dfrac} {bs64 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x63a0#64) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbS : MachineRegs,
      Reaches onExit (plSub.atomAddr subKgCbd2E.id + 0x01b4#64)
        (CodeAtomLoaded subKgCbd2E plSub ∗
          regsOwn (cbdEPartARegs rb0 rbS (sp + 0x7a0#64) (curPtr + 0x40#64) bs64) ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr dq bs64 ∗
          ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subKgCbd2E.id + 0x0090#64)
      (CodeAtomLoaded subKgCbd2E plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗
        ptsTo curPtr dq bs64 ∗ ptsTo (sp + 0x6358#64) .full (leBytes64 oldX8) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x63a0#64, x9 := curPtr } := by
    cases rb0; simp_all
  rw [hrb]; dsimp only [cbd2CstSlotsDec, Nat.reduceAdd]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x01b4
  bupd_match_state [cbd2CstSlotsDec] (fun rbS =>
    CodeAtomLoaded subKgCbd2E plSub ∗
      regsOwn (cbdEPartARegs rb0 rbS (sp + 0x7a0#64) (curPtr + 0x40#64) bs64) ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo curPtr dq bs64 ∗
      ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R)
  rotate_right 1
  · exact hNext _
  · unfold cbdEPartARegs; rw [hrsp, hr29]; rfl
  all_goals rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 500000 in
private theorem step_kgCbd2E_partB_core {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp dstPtr x18In nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8))
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x63a0#64)
    (hr21 : rb0.x21 = dstPtr) (hr18 : rb0.x18 = x18In)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subKgCbd2E.id + 0x05d4#64)
        (CodeAtomLoaded subKgCbd2E plSub ∗
          regsOwn { rb0 with
            x18 := x18In + 0x100#64, x2 := dstPtr + x18In, x9 := nextPtr,
            pstate := subPState (x18In + 0x100#64) 0x200#64, simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
          cbdHalfPairsPts (dstPtr + x18In) (hwCbd2OutVec bs64) ∗
          ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subKgCbd2E.id + 0x01b4#64)
      (CodeAtomLoaded subKgCbd2E plSub ∗
        regsOwn (cbdEPartARegs rb0 rbSA (sp + 0x7a0#64) nextPtr bs64) ∗
        cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
        cbdHalfPairsUninit (dstPtr + x18In) ∗
        ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x29 := sp + 0x63a0#64, x21 := dstPtr, x18 := x18In } := by
    cases rb0; simp_all
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_cbdScratch23_to_vecs (sp := sp) (off := 0x680) fun f1 f2 => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded subKgCbd2E plSub ∗ regsOwn (cbdEPartARegs rb0 rbSA (sp + 0x7a0#64) nextPtr bs64) ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ vec16N sp 0x680 f1 18 ∗
      ptsToUninit (sp + BitVec.ofNat 64 (0x680 + 0x120)) 32 ∗
      vec16N sp (0x680 + 0x140) f2 3 ∗
      cbdHalfPairsUninit (dstPtr + x18In) ∗
      ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R) ?_
  unfold cbdEPartARegs; rw [hrb]
  dsimp only [cbd2CstSlotsDec, vec16N, cbdHalfPairsUninit, AtomSep.sepConj_emp,
    Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x05d4
  bupd_match_state [cbd2CstSlotsDec, cbdScratch23Uninit, cbdHalfPairsPts] (fun rbSB =>
    CodeAtomLoaded subKgCbd2E plSub ∗
      regsOwn { rb0 with
        x18 := x18In + 0x100#64, x2 := dstPtr + x18In, x9 := nextPtr,
        pstate := subPState (x18In + 0x100#64) 0x200#64, simd := rbSB.simd } ∗
      cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
      cbdHalfPairsPts (dstPtr + x18In) (hwCbd2OutVec bs64) ∗
      ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_kgCbd2E_partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
    (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x63a0#64)
    (hr21 : rb0.x21 = sp + 0x5250#64) (hr18 : rb0.x18 = BitVec.ofNat 64 (0x100 * half.val))
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subKgCbd2E.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded subKgCbd2E plSub ∗
          regsOwn { rb0 with
            x18 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x2 := sp + BitVec.ofNat 64 (0x5250 + 0x100 * half.val), x9 := nextPtr,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
          cbdHalfSlots sp (0x5250 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subKgCbd2E.id + 0x01b4#64)
      (CodeAtomLoaded subKgCbd2E plSub ∗
        regsOwn (cbdEPartARegs rb0 rbSA (sp + 0x7a0#64) nextPtr bs64) ∗
        cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
        cbdHalfSlots sp (0x5250 + 0x100 * half.val) initH ∗
        ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R) post := by
  have hdst : (sp + 0x5250#64) + BitVec.ofNat 64 (0x100 * half.val) =
      sp + BitVec.ofNat 64 (0x5250 + 0x100 * half.val) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine AtomSep.Reaches.bupd_in_pre (by sep_frame; exact Entails.refl _)
    (cbdHalfSlots_to_pairsUninit sp (0x5250 + 0x100 * half.val) initH) ?_
  rw [← hdst]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (step_kgCbd2E_partB_core rb0 rbSA bs64 hsp hrsp hr29 hr21 hr18 fun rbSB => ?_)
  rw [hdst, cbdHalfPairsPts_eq_cbdHalfSlots sp (0x5250 + 0x100 * half.val) (hwCbd2OutVec bs64)]
  rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
  all_goals
    dsimp only [subKgCbd2E, Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd,
      BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at hNext ⊢
    sym_branch hbr
    refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; sep_perm

private theorem step_kgCbd2E_half {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (half : Fin 2) {sp curPtr oldX8 : BitVec 64} {dq : Dfrac} {bs64 : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
    (hrsp : rb0.sp = sp) (hr29 : rb0.x29 = sp + 0x63a0#64) (hr21 : rb0.x21 = sp + 0x5250#64)
    (hr18 : rb0.x18 = BitVec.ofNat 64 (0x100 * half.val)) (hr9 : rb0.x9 = curPtr)
    (hbs64 : bs64.length = 64)
    (hNext : ∀ rbSB : MachineRegs,
      Reaches onExit (plSub.atomAddr subKgCbd2E.id + if half.val = 0 then 0x0090#64 else 0x05d8#64)
        (CodeAtomLoaded subKgCbd2E plSub ∗
          regsOwn { rb0 with
            x18 := BitVec.ofNat 64 (0x100 * (half.val + 1)),
            x2 := sp + BitVec.ofNat 64 (0x5250 + 0x100 * half.val), x9 := curPtr + 0x40#64,
            pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
            simd := rbSB.simd } ∗
          cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
          cbdHalfSlots sp (0x5250 + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
          ptsTo curPtr dq bs64 ∗ ptsTo (sp + 0x6358#64) .full (leBytes64 rb0.x8) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subKgCbd2E.id + 0x0090#64)
      (CodeAtomLoaded subKgCbd2E plSub ∗
        regsOwn rb0 ∗ cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
        cbdHalfSlots sp (0x5250 + 0x100 * half.val) initH ∗
        ptsTo curPtr dq bs64 ∗ ptsTo (sp + 0x6358#64) .full (leBytes64 oldX8) ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_kgCbd2E_partA (dq := dq) (oldX8 := oldX8)
      (R := cbdScratch23Uninit sp 0x680 ∗ cbdHalfSlots sp (0x5250 + 0x100 * half.val) initH ∗ R)
      rb0 hsp hrsp hr29 hr9 hbs64 fun rbSA =>
      Reaches.mono_pre (by sep_perm)
        (step_kgCbd2E_partB half (nextPtr := curPtr + 0x40#64) (R := ptsTo curPtr dq bs64 ∗ R)
          rb0 rbSA bs64 initH hsp hrsp hr29 hr21 hr18 fun rbSB =>
          Reaches.mono_pre (by sep_perm) (hNext rbSB)))

section SubCombineKgE
attribute [local irreducible]
  cbd2CstSlotsDec cbdScratch23Uninit cbdHalfSlots cbdPoly32Slots cbdUninit32
  hwCbd2OutVec neonCbd2Poly16 PolyVec128

private theorem step_kgCbd2E_zero {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp) (hr1 : rb0.x1 = inPtr)
    (hNext : ∀ rbH : MachineRegs,
      Reaches onExit (plSub.atomAddr subKgCbd2E.id + 0x0090#64)
        (CodeAtomLoaded subKgCbd2E plSub ∗
          regsOwn { rb0 with x0 := rb0.x17 + 1#64, x18 := 0#64, x9 := inPtr, simd := rbH.simd } ∗
          cbdHalfSlots sp 0x5250 (fun _ => 0#128) ∗
          cbdHalfSlots sp (0x5250 + 0x100) (fun _ => 0#128) ∗ R) post) :
    Reaches onExit (plSub.atomAddr subKgCbd2E.id)
      (CodeAtomLoaded subKgCbd2E plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp 0x5250 ∗ R) post := by
  have hrb : rb0 = { rb0 with sp := sp, x1 := inPtr } := by cases rb0; simp_all
  rw [cbdUninit32_eq_uninit16N]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninit16N_to_vec16N fun f => ?_)
  refine Reaches.mono_pre (by sep_perm : _ ⊢
    CodeAtomLoaded subKgCbd2E plSub ∗ regsOwn rb0 ∗ vec16N sp 0x5250 f 32 ∗ R) ?_
  rw [hrb]
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0090
  bupd_match_state [cbdHalfSlots] (fun rbH =>
    CodeAtomLoaded subKgCbd2E plSub ∗
      regsOwn { rb0 with x0 := rb0.x17 + 1#64, x18 := 0#64, x9 := inPtr, simd := rbH.simd } ∗
      cbdHalfSlots sp 0x5250 (fun _ => 0#128) ∗
      cbdHalfSlots sp (0x5250 + 0x100) (fun _ => 0#128) ∗ R)
  rotate_right 1
  · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
    subst hr; exact Entails.refl _
  close_bupd_eqs

private theorem step_kgCbd2E {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp prfPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hbs : bs.length = 128)
    {s23 zInit : Fin 32 → BitVec 128} {old6358 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hrb_sp : rb.sp = sp) (hrb_x29 : rb.x29 = sp + 0x63a0#64)
    (hrb_x21 : rb.x21 = sp + 0x5250#64) (hrb_x1 : rb.x1 = prfPtr)
    (hcont : ∀ (simdOut : SimdRegs) (s23' : Fin 32 → BitVec 128),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x59b8#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
         regsOwn { rb with x0 := rb.x17 + 1#64, x18 := 0x200#64, x2 := sp + 0x5350#64,
                           x9 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64,
                           simd := simdOut } ∗
         kgCbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗ vecSlotsFrom sp .full s23' 0x680 0 23 ∗
         ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗
         ptsTo (sp + 0x5250#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
         Frame) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗
       kgCbd2CstSlots sp ∗ ptsTo prfPtr dq bs ∗ vecSlotsFrom sp .full s23 0x680 0 23 ∗
       ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
       ptsTo (sp + 0x5250#64) .full (poly32Bytes zInit) ∗ Frame) post := by
  have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
  have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
  have hp80 : (prfPtr + 0x40#64) + 0x40#64 = prfPtr + 128#64 := by rw [BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_restore_vecSlots (sp := sp) (f := s23) 0x680 0 23 (by decide) ?_)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_poly32_to_cbdUninit32 (sp := sp) 0x5250 (by decide) (z := zInit) ?_)
  rw [kgCbd2CstSlots_eq_ntt_dec sp, show (16 * 23 : Nat) = 0x170 from rfl,
      ptsToUninit_eq_cbdScratch23 sp 0x680]
  refine Reaches.mono_pre (by sep_perm)
    (reaches_enter_named_subAtom (rb := rb) (len := 0x5d8)
      (P := kgCbdCstNtt sp ∗ cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
        cbdUninit32 sp 0x5250 ∗ ptsTo prfPtr dq bs ∗
        ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗ Frame)
      subKgCbd2E rfl kyberKeyGenNeonAtom_len
        (kgE_slice_eq subKgCbd2E.bytes (off := 0x0164) (len := 0x5d8) (by decide) (fast_slice_eq rfl rfl)) fun pl' hlink => ?_)
  rw [BitVec.add_zero]
  refine Reaches.mono_pre (by sep_perm)
    (cbd_two_halves_dq (Cst := cbd2CstSlotsDec sp 0x7f0) (Scratch := cbdScratch23Uninit sp 0x680)
      (ExtraIn := ptsTo (sp + 0x6358#64) .full (leBytes64 old6358))
      (ExtraOut := ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8))
      (inPtr := prfPtr) (dq := dq)
      (R := CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ kgCbdCstNtt sp ∗ Frame)
      (mkInit := fun rbH => { rb with x0 := rb.x17 + 1#64, x18 := 0#64, x9 := prfPtr, simd := rbH.simd })
      (mkH0 := fun rb0' => { rb with
        x0 := rb.x17 + 1#64, x18 := 0x100#64, x2 := sp + 0x5250#64, x9 := prfPtr + 0x40#64,
        pstate := subPState 0x100#64 0x200#64, simd := rb0'.simd })
      (mkH1 := fun rb1' => { rb with
        x0 := rb.x17 + 1#64, x18 := 0x200#64, x2 := sp + 0x5350#64, x9 := prfPtr + 128#64,
        pstate := subPState 0x200#64 0x200#64, simd := rb1'.simd })
      hbs
      (fun R'' h => step_kgCbd2E_zero rb hsp16 hrb_sp hrb_x1 h)
      (fun rbH R'' h => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm)
        (step_kgCbd2E_half ⟨0, by decide⟩ (curPtr := prfPtr) (dq := dq) (oldX8 := old6358) (R := R'')
          ({ rb with x0 := rb.x17 + 1#64, x18 := 0#64, x9 := prfPtr, simd := rbH.simd })
          (fun _ => 0#128) hsp16 hrb_sp hrb_x29 hrb_x21 rfl rfl ht64
          fun r => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm) (h r)))
      (fun rb0' R'' h => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; sep_perm)
        (step_kgCbd2E_half ⟨1, by decide⟩ (curPtr := prfPtr + 0x40#64) (dq := dq) (oldX8 := rb.x8) (R := R'')
          ({ rb with x0 := rb.x17 + 1#64, x18 := 0x100#64, x2 := sp + 0x5250#64,
                     x9 := prfPtr + 0x40#64, pstate := subPState 0x100#64 0x200#64, simd := rb0'.simd })
          (fun _ => 0#128) hsp16 hrb_sp hrb_x29 hrb_x21 rfl rfl hd64
          fun r => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; rw [hp80]; sep_perm) (h r)))
      fun rb1' => ?_)
  refine reaches_exit_named_subAtom subKgCbd2E rfl hlink (endOff := 0x59b8) (by decide)
    (P' := cbd2CstSlotsDec sp 0x7f0 ∗ cbdScratch23Uninit sp 0x680 ∗
      cbdPoly32Slots sp 0x5250 (PolyVec128 (neonCbd2Poly16 bs)) ∗
      ptsTo prfPtr dq bs ∗ ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗ kgCbdCstNtt sp ∗ Frame) ?_
  rw [← ptsToUninit_eq_cbdScratch23 sp 0x680, cbdPoly32Slots_eq_poly32Bytes sp 0x5250]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (reaches_with_vecSlots (sp := sp) 0x680 23 (by decide) (by decide) fun s23' => ?_)
  refine Reaches.mono_pre ?_ (hcont rb1'.simd s23')
  rw [kgCbd2CstSlots_eq_ntt_dec sp]; sep_perm

end SubCombineKgE

/-! ## 4. `eHat` Binomial NTT Layer 7 & Stages `8h` (`+0x59b8 .. +0x6640`) -/

section KgNtt8hE

private def bnSlotsFrom (base : BitVec 64) (u : Fin 32 → BitVec 128) : Nat → Nat → Nat → SepProp
  | _, _, 0 => AtomSep.emp
  | startOff, k, n + 1 =>
    ptsTo (base + BitVec.ofNat 64 startOff) .full (leBytes128 (bnAt u k)) ∗
      bnSlotsFrom base u (startOff + 16) (k + 1) n

set_option maxRecDepth 262144 in
private theorem ptsTo_poly32_eq_bnSlots (base : BitVec 64) (off : Nat) (u : Fin 32 → BitVec 128)
    (h : off + 512 ≤ 2 ^ 64 := by decide) :
    ptsTo (base + BitVec.ofNat 64 off) .full (poly32Bytes u) = bnSlotsFrom base u off 0 32 := by
  have hv := vecSlotsFrom_eq_ptsTo base .full u off 0 32 h
  change vecSlotsFrom base .full u off 0 32 =
    ptsTo (base + BitVec.ofNat 64 off) .full (poly32Bytes u) at hv
  exact hv.symm

private theorem ptsTo_poly32_out_eq_bnSlots (outPtr : BitVec 64) (u : Fin 32 → BitVec 128) :
    ptsTo outPtr .full (poly32Bytes u) = bnSlotsFrom outPtr u 0 0 32 := by
  have h := ptsTo_poly32_eq_bnSlots outPtr 0 u
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h

private theorem pack_slots23_680 {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 : BitVec 128}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ s23' : Fin 32 → BitVec 128, Reaches onExit pc (vecSlotsFrom sp .full s23' 0x680 0 23 ∗ R) post) :
    Reaches onExit pc
      (ptsTo (sp + 0x680#64) .full (leBytes128 a0) ∗ ptsTo (sp + 0x690#64) .full (leBytes128 a1) ∗
       ptsTo (sp + 0x6a0#64) .full (leBytes128 a2) ∗ ptsTo (sp + 0x6b0#64) .full (leBytes128 a3) ∗
       ptsTo (sp + 0x6c0#64) .full (leBytes128 a4) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 a5) ∗
       ptsTo (sp + 0x6e0#64) .full (leBytes128 a6) ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 a7) ∗
       ptsTo (sp + 0x700#64) .full (leBytes128 a8) ∗ ptsTo (sp + 0x710#64) .full (leBytes128 a9) ∗
       ptsTo (sp + 0x720#64) .full (leBytes128 a10) ∗ ptsTo (sp + 0x730#64) .full (leBytes128 a11) ∗
       ptsTo (sp + 0x740#64) .full (leBytes128 a12) ∗ ptsTo (sp + 0x750#64) .full (leBytes128 a13) ∗
       ptsTo (sp + 0x760#64) .full (leBytes128 a14) ∗ ptsTo (sp + 0x770#64) .full (leBytes128 a15) ∗
       ptsTo (sp + 0x780#64) .full (leBytes128 a16) ∗ ptsTo (sp + 0x790#64) .full (leBytes128 a17) ∗
       ptsTo (sp + 0x7a0#64) .full (leBytes128 a18) ∗ ptsTo (sp + 0x7b0#64) .full (leBytes128 a19) ∗
       ptsTo (sp + 0x7c0#64) .full (leBytes128 a20) ∗ ptsTo (sp + 0x7d0#64) .full (leBytes128 a21) ∗
       ptsTo (sp + 0x7e0#64) .full (leBytes128 a22) ∗ R) post := by
  let s : Fin 32 → BitVec 128 := fun k => match k.val with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | 7 => a7
    | 8 => a8 | 9 => a9 | 10 => a10 | 11 => a11 | 12 => a12 | 13 => a13 | 14 => a14 | 15 => a15
    | 16 => a16 | 17 => a17 | 18 => a18 | 19 => a19 | 20 => a20 | 21 => a21 | 22 => a22
    | _ => 0#128
  refine Reaches.mono_pre ?_ (h s)
  dsimp only [vecSlotsFrom, s]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp]
  invntt_frame

set_option maxRecDepth 8192 in
private def kgE0Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x59b8 0x26c
set_option maxRecDepth 8192 in
private def kgE1Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x5c24 0x304
set_option maxRecDepth 8192 in
private def kgE2Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x5f28 0x390
set_option maxRecDepth 8192 in
private def kgE3Bytes : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x62b8 0x388

private theorem cal_kgE0 (pl : LinkPlacement) : CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8121 kgE0Bytes) (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x59b8#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8121) (start := 0x59b8) (len := 0x26c)
    (kgE_slice_eq kgE0Bytes (off := 0x073c) (len := 0x26c) (by decide) (fast_slice_eq rfl rfl))
    (by decide) (by decide) (by decide) (by rw [kyberKeyGenNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_kgE1 (pl : LinkPlacement) : CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8122 kgE1Bytes) (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x5c24#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8122) (start := 0x5c24) (len := 0x304)
    (kgE_slice_eq kgE1Bytes (off := 0x09a8) (len := 0x304) (by decide) (fast_slice_eq rfl rfl))
    (by decide) (by decide) (by decide) (by rw [kyberKeyGenNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_kgE2 (pl : LinkPlacement) : CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8123 kgE2Bytes) (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x5f28#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8123) (start := 0x5f28) (len := 0x390)
    (kgE_slice_eq kgE2Bytes (off := 0x0cac) (len := 0x390) (by decide) (fast_slice_eq rfl rfl))
    (by decide) (by decide) (by decide) (by rw [kyberKeyGenNeonAtom_len]; omega) (by decide +kernel)
private theorem cal_kgE3 (pl : LinkPlacement) : CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢ CodeAtomLoaded (subAtom 8124 kgE3Bytes) (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x62b8#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 8124) (start := 0x62b8) (len := 0x388)
    (kgE_slice_eq kgE3Bytes (off := 0x103c) (len := 0x388) (by decide) (fast_slice_eq rfl rfl))
    (by decide) (by decide) (by decide) (by rw [kyberKeyGenNeonAtom_len]; omega) (by decide +kernel)

attribute [local irreducible] bnAt vecBinomLayer7 vecStage8h

set_option maxHeartbeats 600000 in
set_option maxRecDepth 262144 in
private theorem step_kgNtt8hE {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp zetaAddr outPtr : BitVec 64}
    {v s23 out0 : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (_hsp16 : sp.toNat % 16 = 0)
    (hinv : KgELoopInv sp zetaAddr rb)
    (hout : (sp + 0x0950#64) + (rb.x17 <<< 9) = outPtr)
    (hcont : ∀ (s23' : Fin 32 → BitVec 128) (fpEnd : BitVec 32) (simdEnd : SimdRegs),
      simdEnd.v6 = 0x03020302030203020100010001000100#128 →
      simdEnd.v17 = dup8x16 0x0d01#16 →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x6640#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗
         regsOwn { rb with x17 := outPtr, x18 := 0#64, x9 := rb.x8, fpsr := fpEnd, simd := simdEnd } ∗
         kgCbdCstNtt sp ∗
         ptsTo (sp + 0x5250#64) .full (poly32Bytes v) ∗
         vecSlotsFrom sp .full s23' 0x680 0 23 ∗
         ptsTo outPtr .full (poly32Bytes (vecBinomAfter8 v)) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x59b8#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ regsOwn rb ∗
       kgCbdCstNtt sp ∗
       ptsTo (sp + 0x5250#64) .full (poly32Bytes v) ∗
       vecSlotsFrom sp .full s23 0x680 0 23 ∗
       ptsTo outPtr .full (poly32Bytes out0) ∗ Frame) post := by
  rw [show sp + 0x5250#64 = sp + BitVec.ofNat 64 0x5250 from rfl,
      ptsTo_poly32_eq_bnSlots sp 0x5250 v, ptsTo_poly32_out_eq_bnSlots outPtr out0]
  dsimp only [kgCbdCstNtt, vecSlotsFrom, bnSlotsFrom, Nat.reduceAdd, Nat.add_zero]
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp]
  rcases hinv with ⟨hsp, hx29, hx3, hx4, hx5, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
    hx16, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx29 hx3 hx4 hx5 hx6 hx7 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx30 hout ⊢
  cases hsp.symm
  subst hx29 hx3 hx4 hx5 hx6 hx7 hx10 hx11 hx12 hx13 hx14 hx15 hx16 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx30
  apply with_sub_front (cal_kgE0 pl); conv => arg 2; rw [sub_pc_enter_gen kyberKeyGenNeonAtom pl 8121 kgE0Bytes 0x59b8#64]
  fast_binom_steps to 0x26c
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberKeyGenNeonAtom pl 8121 kgE0Bytes 0x59b8#64 0x26c#64 0x5c24#64 rfl]
  apply with_sub_front (cal_kgE1 pl); conv => arg 2; rw [sub_pc_enter_gen kyberKeyGenNeonAtom pl 8122 kgE1Bytes 0x5c24#64]
  fast_binom_steps to 0x304
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberKeyGenNeonAtom pl 8122 kgE1Bytes 0x5c24#64 0x304#64 0x5f28#64 rfl]
  rw [hout]
  apply with_sub_front (cal_kgE2 pl); conv => arg 2; rw [sub_pc_enter_gen kyberKeyGenNeonAtom pl 8123 kgE2Bytes 0x5f28#64]
  fast_binom_steps to 0x390
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberKeyGenNeonAtom pl 8123 kgE2Bytes 0x5f28#64 0x390#64 0x62b8#64 rfl]
  apply with_sub_front (cal_kgE3 pl); conv => arg 2; rw [sub_pc_enter_gen kyberKeyGenNeonAtom pl 8124 kgE3Bytes 0x62b8#64]
  fast_binom_steps to 0x388
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_gen kyberKeyGenNeonAtom pl 8124 kgE3Bytes 0x62b8#64 0x388#64 0x6640#64 rfl]
  apply bind_regs2; intro rb' hrb'
  refine Reaches.mono_pre (by sep_cancel; exact AtomSep.Entails.rfl : _ ⊢
    ptsTo (sp + 0x680#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x690#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x6a0#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x6b0#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x6c0#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x6e0#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x700#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x710#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x720#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x730#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x740#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x750#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x760#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x770#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x780#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x790#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x7a0#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x7b0#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x7c0#64) .full (leBytes128 _) ∗ ptsTo (sp + 0x7d0#64) .full (leBytes128 _) ∗
    ptsTo (sp + 0x7e0#64) .full (leBytes128 _) ∗ _) ?_
  refine pack_slots23_680 fun s23' => ?_
  have hc := hcont s23' rb'.fpsr rb'.simd (by rw [hrb']) (by rw [hrb'])
  subst hrb'
  dsimp only at hc
  rw [show sp + 0x5250#64 = sp + BitVec.ofNat 64 0x5250 from rfl,
      ptsTo_poly32_eq_bnSlots sp 0x5250 v, ptsTo_poly32_out_eq_bnSlots outPtr (vecBinomAfter8 v)] at hc
  dsimp only [kgCbdCstNtt, vecBinomAfter8, bnSlotsFrom, Nat.reduceAdd, Nat.add_zero] at hc
  simp only [AtomSep.sepConj_assoc, AtomSep.sepConj_emp] at hc
  exact Reaches.mono_pre (by invntt_frame) hc

end KgNtt8hE

/-! ## 5. `eHat` Stage 4, Stage 2, & Barrett (`+0x6640 .. +0x69a0`) -/

private def subKgStage4E : CodeAtom := subAtom 99606 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x6640 0x060)
private def subKgStage2SetupE : CodeAtom := subAtom 99607 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x66a0 0x00c)
private def subKgStage2E : CodeAtom := subAtom 99608 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x66ac 0x058)
private def subKgBarrettE : CodeAtom := subAtom 99609 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom 0x6704 0x29c)

private def kgERegs (rb0 : MachineRegs) (sp zetaAddr x2v x9v x18v : BitVec 64)
    (pst : PState) (fp : BitVec 32) (sr : SimdRegs) : MachineRegs :=
  ⟨rb0.x0, rb0.x1, x2v, 0xfbb2#64, 0xf9be#64, 0x53be#64, 0x997e#64, 0xfd57#64,
   rb0.x8, x9v, 0x019b#64, 0x229b#64, 0x6833#64, 0xf9dd#64, 0xc0dd#64, 0xf301#64,
   0x4ebf#64, rb0.x17, x18v, zetaAddr, 0x47fa#64, sp + 0x5250#64, 0x9257#64,
   0x03f9#64, 0x5ef9#64, 0x02dc#64, 0xd6dc#64, 0x0260#64, 0x2260#64, sp + 0x63a0#64,
   0xf9fa#64, sp, pst, fp, sr⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
private theorem step_kgStage4E_body {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr x2v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (u : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hv6 : sr0.v6 = 0x03020302030203020100010001000100#128) (hv17 : sr0.v17 = dup8x16 0x0d01#16)
    (hNext : ∀ (x2' : BitVec 64) (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = dup8x16 0xf301#16 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl'.atomAddr subKgStage4E.id + 0x05c#64)
        (CodeAtomLoaded subKgStage4E pl' ∗
         regsOwn (kgERegs rb0 sp (pl.atomAddr zetaAtom.id) x2'
           ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64) (BitVec.ofNat 64 (4 * (b + 1)))
           (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) fp1 sr1) ∗
         RODataAtomLoaded zetaAtom pl ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (vecStage4 u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (vecStage4 u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subKgStage4E.id + 0#64)
      (CodeAtomLoaded subKgStage4E pl' ∗
       regsOwn (kgERegs rb0 sp (pl.atomAddr zetaAtom.id) x2v
         ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) (BitVec.ofNat 64 (4 * b)) pst0 fp0 sr0) ∗
       RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (u ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (u ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  refine stage4_enter_pair hb hout16 hz_bnd hout_bnd fun hpa_al hpa_bnd hza_bnd _hzLen => ?_
  generalize hpa_def : outPtr + BitVec.ofNat 64 (32 * b) = pairAddr at hpa_al hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (4 * b) = zOff at hza_bnd ⊢
  rcases sr0 with ⟨_, _, _, _, _, _, rv6, _, _, _, _, _, _, _, _, _, _, rv17, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [kgERegs] at hv6 hv17 ⊢
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x05c
  subst hpa_def hzOff_def; simp only [rzr15, readReg64_gpr18, trunc16_f301]
  have ⟨hLo, hHi⟩ := stage4_step_pair_eq u hb hv6 hv17
  apply bind_regs; intro rbCur hrbCur
  have hrb : rbCur = kgERegs rb0 sp (pl.atomAddr zetaAtom.id) rbCur.x2
      ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64) (BitVec.ofNat 64 (4 * (b + 1)))
      (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) rbCur.fpsr rbCur.simd := by
    rw [hrbCur]; dsimp only [kgERegs]; simp only [bv64_add_def, bv_step4, pair_ptr_step32]
  rw [hrb]
  exact stage4_exit_pair hLo hHi (hNext rbCur.x2 rbCur.fpsr rbCur.simd (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
private theorem step_kgStage2E_body {onExit : ProcessOutcome → Prop} {pl pl' : LinkPlacement}
    (rb0 : MachineRegs) {sp outPtr x2v : BitVec 64} {pst0 : PState} {fp0 : BitVec 32} {sr0 : SimdRegs}
    (v : Fin 32 → BitVec 128) {b : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : b < 16) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hv0 : sr0.v0 = dup8x16 0xf301#16) (hv6 : sr0.v6 = 0x07060706030203020504050401000100#128)
    (hv17 : sr0.v17 = dup8x16 0x0d01#16)
    (hNext : ∀ (x2' : BitVec 64) (fp1 : BitVec 32) (sr1 : SimdRegs),
      sr1.v0 = sr0.v0 → sr1.v6 = sr0.v6 → sr1.v17 = sr0.v17 →
      Reaches onExit (pl'.atomAddr subKgStage2E.id + 0x054#64)
        (CodeAtomLoaded subKgStage2E pl' ∗
         regsOwn (kgERegs rb0 sp (pl.atomAddr zetaAtom.id) x2' (BitVec.ofNat 64 (8 * (b + 1)))
           ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
           (subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64) fp1 sr1) ∗
         RODataAtomLoaded zetaAtom pl ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (vecStage2 v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
         ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (vecStage2 v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (pl'.atomAddr subKgStage2E.id + 0#64)
      (CodeAtomLoaded subKgStage2E pl' ∗
       regsOwn (kgERegs rb0 sp (pl.atomAddr zetaAtom.id) x2v (BitVec.ofNat 64 (8 * b))
         ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) pst0 fp0 sr0) ∗
       RODataAtomLoaded zetaAtom pl ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b)) .full (leBytes128 (v ⟨(2 * b) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
       ptsTo (outPtr + BitVec.ofNat 64 (32 * b + 16)) .full (leBytes128 (v ⟨(2 * b + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  refine stage2_enter_pair hb hout16 hz_bnd hout_bnd fun hpa_al hpa_bnd hza_bnd _hzLen => ?_
  generalize hpa_def : outPtr + BitVec.ofNat 64 (32 * b) = pairAddr at hpa_al hpa_bnd ⊢
  generalize hzOff_def : BitVec.ofNat 64 (8 * b) = zOff at hza_bnd ⊢
  rcases sr0 with ⟨rv0, _, _, _, _, _, rv6, _, _, _, _, _, _, _, _, _, _, rv17, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  dsimp only [kgERegs] at hv0 hv6 hv17 ⊢
  ntt768_chunk_steps (chunk := 32, maxChunks := 2, latch := false) to 0x054
  subst hpa_def hzOff_def; simp only [readReg64_gpr9]
  have ⟨hLo, hHi⟩ := stage2_step_pair_eq v hb hv0 hv6 hv17
  apply bind_regs; intro rbCur hrbCur
  have hrb : rbCur = kgERegs rb0 sp (pl.atomAddr zetaAtom.id) rbCur.x2 (BitVec.ofNat 64 (8 * (b + 1)))
      ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
      (subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64) rbCur.fpsr rbCur.simd := by
    rw [hrbCur]; dsimp only [kgERegs]; simp only [bv64_add_def, bv_step8, pair_ptr_step32]
  rw [hrb]
  exact stage2_exit_pair hLo hHi (hNext rbCur.x2 rbCur.fpsr rbCur.simd (by rw [hrbCur]) (by rw [hrbCur]) (by rw [hrbCur]))

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
private theorem step_kgNtt42BE {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp outPtr : BitVec 64}
    {u : Fin 32 → BitVec 128} {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64) (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hinv : KgELoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx17 : rb.x17 = outPtr) (hx18 : rb.x18 = 0#64) (hx8 : rb.x8 = outPtr + 16#64) (hx9 : rb.x9 = outPtr + 16#64)
    (hv6 : rb.simd.v6 = 0x03020302030203020100010001000100#128) (hv17 : rb.simd.v17 = dup8x16 0x0d01#16)
    (hcont : ∀ (x2End x18End : BitVec 64) (fpEnd : BitVec 32) (simdEnd : SimdRegs),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn { rb with x1 := rb.x1 + 128#64, x2 := x2End, x8 := rb.x8 + 512#64,
                           x9 := 0x80#64, x17 := rb.x0, x18 := x18End,
                           pstate := subPState rb.x0 4#64, fpsr := fpEnd, simd := simdEnd } ∗
         kgCbdCstNtt sp ∗ ptsTo outPtr .full (poly32Bytes (vecBarrett (vecStage2 (vecStage4 u)))) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x6640#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       kgCbdCstNtt sp ∗ ptsTo outPtr .full (poly32Bytes u) ∗ Frame) post := by
  have hrbE : rb = kgERegs rb sp (pl.atomAddr zetaAtom.id) rb.x2
      ((outPtr + BitVec.ofNat 64 (32 * 0)) + 16#64) (BitVec.ofNat 64 (4 * 0)) rb.pstate rb.fpsr rb.simd := by
    rcases hinv with ⟨hsp, hx29, hx3, hx4, hx5, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
      hx16, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
    cases rb; dsimp only [kgERegs] at *; simp_all [BitVec.add_zero]
  rw [hrbE]
  refine step_ntt42B_pipeline (parent := kyberKeyGenNeonAtom)
    (sub4 := subKgStage4E) (sub2Setup := subKgStage2SetupE) (sub2 := subKgStage2E) (subBar := subKgBarrettE)
    (off4 := 0x6640) (off2S := 0x66a0) (off2 := 0x66ac) (offBar := 0x6704) (barLen := 0x29c) (offEnd := 0x69a0)
    (P1 := fun r => ∃ x2' pst' fp' sr', r = kgERegs rb sp (pl.atomAddr zetaAtom.id) x2' ((outPtr + 512#64) + 16#64) 0x40#64 pst' fp' sr' ∧
      sr'.v0 = dup8x16 0xf301#16 ∧ sr'.v17 = dup8x16 0x0d01#16)
    (P2 := fun r => ∃ x2' pst' fp' sr', r = kgERegs rb sp (pl.atomAddr zetaAtom.id) x2' 0#64 ((outPtr + 0#64) + 16#64) pst' fp' sr' ∧
      sr'.v0 = dup8x16 0xf301#16 ∧ sr'.v6 = 0x07060706030203020504050401000100#128 ∧ sr'.v17 = dup8x16 0x0d01#16)
    (P3 := fun r => ∃ x2' pst' fp' sr', r = kgERegs rb sp (pl.atomAddr zetaAtom.id) x2' 0x80#64 ((outPtr + 512#64) + 16#64) pst' fp' sr')
    (P4 := fun r => ∃ x2' fp' sr', r = { rb with
      x1 := rb.x1 + 128#64, x2 := x2', x8 := rb.x8 + 512#64,
      x9 := 0x80#64, x17 := rb.x0, x18 := (outPtr + 512#64) + 16#64,
      pstate := subPState rb.x0 4#64, fpsr := fp', simd := sr' })
    kyberKeyGenNeonAtom_len rfl
    (kgE_slice_eq subKgStage4E.bytes (off := 0x13c4) (len := 0x060) (by decide) (fast_slice_eq rfl rfl)) rfl rfl
    (kgE_slice_eq subKgStage2SetupE.bytes (off := 0x1424) (len := 0x00c) (by decide) (fast_slice_eq rfl rfl)) rfl rfl
    (kgE_slice_eq subKgStage2E.bytes (off := 0x1430) (len := 0x058) (by decide) (fast_slice_eq rfl rfl)) rfl rfl
    (kgE_slice_eq subKgBarrettE.bytes (off := 0x1488) (len := 0x29c) (by decide) (fast_slice_eq rfl rfl)) rfl
    (hS4 := fun pl1 R' hDone =>
      step_poly16_loop (St := BitVec 64 × PState × BitVec 32 × SimdRegs)
        (RegsOf := fun b st => kgERegs rb sp (pl.atomAddr zetaAtom.id) st.1
          ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) (BitVec.ofNat 64 (4 * b)) st.2.1 st.2.2.1 st.2.2.2)
        (MidRegsOf := fun b st => kgERegs rb sp (pl.atomAddr zetaAtom.id) st.1
          ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64) (BitVec.ofNat 64 (4 * (b + 1)))
          (subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64) st.2.2.1 st.2.2.2)
        (Inv := fun st => st.2.2.2.v6 = 0x03020302030203020100010001000100#128 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
        (MidInv := fun st => st.2.2.2.v0 = dup8x16 0xf301#16 ∧
          st.2.2.2.v6 = 0x03020302030203020100010001000100#128 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
        (Post := fun st => st.2.2.2.v0 = dup8x16 0xf301#16 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
        (st0 := (rb.x2, rb.pstate, rb.fpsr, rb.simd)) ⟨hv6, hv17⟩
        (fun b hb ⟨x2v, pst0, fp0, sr0⟩ R'' hI hCont =>
          step_kgStage4E_body rb u hb hout16 hz_bnd hout_bnd hI.1 hI.2 fun x2' fp1 sr1 hv0' hv6' hv17' =>
            hCont (x2', pst0, fp1, sr1) ⟨hv0', hv6'.trans hI.1, hv17'.trans hI.2⟩)
        (fun b hlt ⟨x2', _, fp1, sr1⟩ R'' hM hCont => by
          dsimp only [kgERegs]; sym_branch hbr
          · exact hCont (x2', subPState (BitVec.ofNat 64 (4 * b) + 4#64) 0x40#64, fp1, sr1) ⟨hM.2.1, hM.2.2⟩
          · rw [bne_0x40_true_of_lt hlt] at hbr; cases hbr)
        (fun ⟨x2', _, fp1, sr1⟩ R'' hM hCont => by
          dsimp only [kgERegs]; sym_branch _hbr
          exact hCont (x2', subPState 0x40#64 0x40#64, fp1, sr1) ⟨hM.1, hM.2.2⟩)
        (fun ⟨x2', pst', fp', sr'⟩ hP => hDone _ ⟨x2', pst', fp', sr', rfl, hP.1, hP.2⟩))
    (hS2S := fun pl2 rb1 R' hP1 hDone => by
      rcases hP1 with ⟨x2', pst', fp', sr', rfl, hv0', hv17'⟩
      rcases sr' with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
        v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
      dsimp only [subKgStage2SetupE, kgCbdCstNtt, kgERegs] at *; rw [BitVec.add_zero]
      fast_raw_steps to 0x00c
      have hx80 : rb.x8 = (outPtr + 0#64) + 16#64 := by rw [hx8, BitVec.add_zero]
      apply bind_regs; intro rb2 hrb2
      have hc := hDone rb2 ⟨x2', pst', fp', rb2.simd,
        by rw [hrb2]; dsimp only [kgERegs]; rw [← hx80],
        by rw [hrb2]; exact hv0', by rw [hrb2], by rw [hrb2]; exact hv17'⟩
      exact Reaches.mono_pre (by sep_perm) hc)
    (hS2 := fun pl3 rb2 R' hP2 hDone => by
      rcases hP2 with ⟨x2', pst', fp', sr', rfl, hv0', hv6', hv17'⟩
      refine Reaches.mono_pre (by dsimp only [Nat.mul_zero]; sep_perm)
        (step_poly16_loop (St := BitVec 64 × PState × BitVec 32 × SimdRegs)
          (RegsOf := fun b st => kgERegs rb sp (pl.atomAddr zetaAtom.id) st.1 (BitVec.ofNat 64 (8 * b))
            ((outPtr + BitVec.ofNat 64 (32 * b)) + 16#64) st.2.1 st.2.2.1 st.2.2.2)
          (MidRegsOf := fun b st => kgERegs rb sp (pl.atomAddr zetaAtom.id) st.1 (BitVec.ofNat 64 (8 * (b + 1)))
            ((outPtr + BitVec.ofNat 64 (32 * (b + 1))) + 16#64)
            (subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64) st.2.2.1 st.2.2.2)
          (Inv := fun st => st.2.2.2.v0 = dup8x16 0xf301#16 ∧
            st.2.2.2.v6 = 0x07060706030203020504050401000100#128 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
          (MidInv := fun st => st.2.2.2.v0 = dup8x16 0xf301#16 ∧
            st.2.2.2.v6 = 0x07060706030203020504050401000100#128 ∧ st.2.2.2.v17 = dup8x16 0x0d01#16)
          (Post := fun _ => True)
          (st0 := (x2', pst', fp', sr')) ⟨hv0', hv6', hv17'⟩
          (fun b hb ⟨x2v, pst0, fp0, sr0⟩ R'' hI hCont =>
            step_kgStage2E_body rb (vecStage4 u) hb hout16 hz_bnd hout_bnd hI.1 hI.2.1 hI.2.2 fun x2'' fp1 sr1 h0 h6 h17 =>
              hCont (x2'', pst0, fp1, sr1) ⟨h0.trans hI.1, h6.trans hI.2.1, h17.trans hI.2.2⟩)
          (fun b hlt ⟨x2'', _, fp1, sr1⟩ R'' hM hCont => by
            dsimp only [kgERegs]; sym_branch hbr
            · exact hCont (x2'', subPState (BitVec.ofNat 64 (8 * b) + 8#64) 0x80#64, fp1, sr1) hM
            · rw [bne_0x80_true_of_lt hlt] at hbr; cases hbr)
          (fun ⟨x2'', _, fp1, sr1⟩ R'' _ hCont => by
            dsimp only [kgERegs]; sym_branch _hbr; exact hCont (x2'', subPState 0x80#64 0x80#64, fp1, sr1) trivial)
          (fun ⟨x2'', pst2, fp2, sr2⟩ _ => hDone _ ⟨x2'', pst2, fp2, sr2, rfl⟩)))
    (hBar := fun pl4 rb3 R' hP3 hDone => by
      rcases hP3 with ⟨x2', pst2, fp2, sr2, rfl⟩
      rcases sr2 with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
        v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
      dsimp only [subKgBarrettE, kgERegs, outPoly32Slots]; rw [hx17, BitVec.add_zero]
      fast_raw_steps to 0x020
      ntt768_chunk_steps (chunk := 1, maxChunks := 1, latch := false) to 0x024
      fast_raw_steps to 0x29c
      apply bind_regs; intro rb4 hrb4
      have hrbEnd : rb4 =
          { rb with
            x1 := rb.x1 + 128#64, x2 := x2', x8 := rb.x8 + 512#64,
            x9 := 0x80#64, x17 := rb.x0, x18 := (outPtr + 512#64) + 16#64,
            pstate := subPState rb.x0 4#64, fpsr := rb4.fpsr, simd := rb4.simd } := by
        rcases hinv with ⟨hsp, hx29, hx3, hx4, hx5, hx6, hx7, hx10, hx11, hx12, hx13, hx14, hx15,
          hx16, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx30⟩
        rw [hrb4]; cases rb; dsimp only [kgERegs] at *; simp_all; rfl
      rw [hrbEnd]; have hc := hDone _ ⟨x2', rb4.fpsr, rb4.simd, rfl⟩
      dsimp only [subKgBarrettE, outPoly32Slots, vecBarrett] at hc
      exact Reaches.mono_pre (by simp only [simdBarrett_mla_eq]; sep_cancel) hc)
    (hDone := fun rb4 hP4 => by
      rcases hP4 with ⟨x2', fp', sr', rfl⟩
      exact hcont x2' ((outPtr + 512#64) + 16#64) fp' sr')

/-! ## 6. 4-Iteration `eHat` Loop & Full `+0x527c .. +0x69a4` Closure -/

private def subKgELoopBr : CodeAtom :=
  subAtom 99610
    (slice_atom_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon22kyber_generate_keypairKj4_Kj600_Kjc60_Kj620_Kj2_Kj80_EB8Atom
      0x69a0 4)

private theorem kgELoop_sub (pl : LinkPlacement) :
    CodeAtomLoaded kyberKeyGenNeonAtom pl ⊢
      CodeAtomLoaded subKgELoopBr (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64)) :=
  codeAtomLoaded_subslice_noRelocs (len := 4)
    (kgE_slice_eq subKgELoopBr.bytes (off := 0x1724) (len := 4) (by decide) (fast_slice_eq rfl rfl))
    (by decide) (by decide) (by decide) (by rw [kyberKeyGenNeonAtom_len]; omega) (by decide +kernel)

private theorem kgELoop_enter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hBody : Reaches onExit
      ((shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64)).atomAddr subKgELoopBr.id + 0#64)
      (CodeAtomLoaded subKgELoopBr (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64)) ∗
       regsOwn rb ∗ (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ R)) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post := by
  have hSub := kgELoop_sub pl
  have hDup : (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) ⊢
      CodeAtomLoaded subKgELoopBr (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64)) ∗
      regsOwn rb ∗ (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ R) := by
    conv => lhs; lhs; rw [AtomSep.pers_dup (CodeAtomLoaded kyberKeyGenNeonAtom pl)]
    exact Entails.trans
      (AtomSep.sepConj_mono (AtomSep.sepConj_mono hSub (Entails.refl _)) (Entails.refl _))
      (by sep_perm)
  rw [show pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64 =
      (shiftPl pl (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64)).atomAddr subKgELoopBr.id + 0#64 by
        dsimp only [shiftPl]; rw [BitVec.add_zero]]
  exact Reaches.mono_pre hDup hBody

private theorem drop_loop_sub (subP mainP zP rP restP : SepProp) :
    (subP ∗ rP ∗ (mainP ∗ zP ∗ restP)) ⊢ mainP ∗ zP ∗ rP ∗ restP :=
  Entails.trans (AtomSep.sepConj_elim_right _ _) (by sep_perm)

private theorem step_kgNttE_branch_taken {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {idx1 : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpst : rb.pstate = subPState idx1 4#64) (_hne : (idx1 != 4#64) = true)
    (hNext : Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post := by
  refine kgELoop_enter ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr, sr⟩
  dsimp only at hpst; subst hpst; sym_branch _hbr
  dsimp only [shiftPl]
  rw [show (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64) - 0x15c0#64 =
      pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64 by
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre (drop_loop_sub _ _ _ _ _) hNext

private theorem step_kgNttE_branch_exit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hpst : rb.pstate = subPState 4#64 4#64)
    (hNext : Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a4#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗ R) post := by
  refine kgELoop_enter ?_
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, sp, pst, fpsr, sr⟩
  dsimp only at hpst; subst hpst; sym_branch _hbr
  dsimp only [shiftPl]
  rw [show (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64) + 4#64 =
      pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a4#64 by rw [BitVec.add_assoc]; rfl]
  exact Reaches.mono_pre (drop_loop_sub _ _ _ _ _) hNext

private theorem kg_sp_poly_align_bnd {sp : BitVec 64} {off : Nat}
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hoff16 : off % 16 = 0 := by decide) (hoff_hi : off + 512 ≤ 0x6400 := by decide) :
    (sp + BitVec.ofNat 64 off).toNat % 16 = 0 ∧
      (sp + BitVec.ofNat 64 off).toNat + 512 ≤ 2 ^ 64 := by
  have hoff_v : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add_of_lt (by omega), hoff_v]
  omega

private def mkVec4Poly16 (p0 p1 p2 p3 : Poly16) : Fin 4 → Poly16 :=
  fun i =>
    match i.val with
    | 0 => p0
    | 1 => p1
    | 2 => p2
    | _ => p3

private theorem mkVec4Poly16_val_0 (p0 p1 p2 p3 : Poly16) (hi : 0 < 4) :
    mkVec4Poly16 p0 p1 p2 p3 ⟨0, hi⟩ = p0 := rfl
private theorem mkVec4Poly16_val_1 (p0 p1 p2 p3 : Poly16) (hi : 1 < 4) :
    mkVec4Poly16 p0 p1 p2 p3 ⟨1, hi⟩ = p1 := rfl
private theorem mkVec4Poly16_val_2 (p0 p1 p2 p3 : Poly16) (hi : 2 < 4) :
    mkVec4Poly16 p0 p1 p2 p3 ⟨2, hi⟩ = p2 := rfl
private theorem mkVec4Poly16_val_3 (p0 p1 p2 p3 : Poly16) (hi : 3 < 4) :
    mkVec4Poly16 p0 p1 p2 p3 ⟨3, hi⟩ = p3 := rfl

private theorem polyVec4Sep_mkVec4 (base : BitVec 64) (dq : Dfrac) (p0 p1 p2 p3 : Poly16) :
    polyVec4Sep base dq (mkVec4Poly16 p0 p1 p2 p3) =
      (ptsTo base dq (poly32Bytes (PolyVec128 p0)) ∗
       ptsTo (base + 0x0200#64) dq (poly32Bytes (PolyVec128 p1)) ∗
       ptsTo (base + 0x0400#64) dq (poly32Bytes (PolyVec128 p2)) ∗
       ptsTo (base + 0x0600#64) dq (poly32Bytes (PolyVec128 p3))) := by
  unfold polyVec4Sep
  exact congrArg₂ AtomSep.sepConj
    (congrArg (ptsTo base dq) (congrArg poly32Bytes (congrArg PolyVec128 rfl)))
    (congrArg₂ AtomSep.sepConj
      (congrArg (ptsTo (base + 0x0200#64) dq) (congrArg poly32Bytes (congrArg PolyVec128 rfl)))
      (congrArg₂ AtomSep.sepConj
        (congrArg (ptsTo (base + 0x0400#64) dq) (congrArg poly32Bytes (congrArg PolyVec128 rfl)))
        (congrArg (ptsTo (base + 0x0600#64) dq) (congrArg poly32Bytes (congrArg PolyVec128 rfl)))))

private theorem map_ofFn_getD_4 (f : Fin 4 → Poly) (g : Poly → Poly) :
    ((Array.ofFn f).map g).getD 0 zeroPoly = g (f 0) ∧
    ((Array.ofFn f).map g).getD 1 zeroPoly = g (f 1) ∧
    ((Array.ofFn f).map g).getD 2 zeroPoly = g (f 2) ∧
    ((Array.ofFn f).map g).getD 3 zeroPoly = g (f 3) := by
  rw [Array.map_ofFn]
  unfold Array.getD
  have hsz : (Array.ofFn (g ∘ f)).size = 4 := Array.size_ofFn
  refine ⟨?_, ?_, ?_, ?_⟩ <;> {
    simp only [hsz, Nat.reduceLT, ↓reduceDIte]
    exact Array.getElem_ofFn (h := by simp)
  }

private theorem sampleVecCbd2_eHat4_getD {sigma : List (BitVec 8)} (hsig : sigma.length = 32) :
    ((sampleVecCbd2 4 sigma 4).map polyNtt).getD 0 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [4#8]))) ∧
    ((sampleVecCbd2 4 sigma 4).map polyNtt).getD 1 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [5#8]))) ∧
    ((sampleVecCbd2 4 sigma 4).map polyNtt).getD 2 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [6#8]))) ∧
    ((sampleVecCbd2 4 sigma 4).map polyNtt).getD 3 zeroPoly =
      polyNtt (samplePolyCbd2 (shake256List 128 (sigma ++ [7#8]))) := by
  have htake : sigma.take 32 = sigma := by rw [← hsig, List.take_length]
  unfold sampleVecCbd2; rw [htake]
  exact map_ofFn_getD_4 _ polyNtt

section LoopIrreducible
attribute [local irreducible] neonPolyNttBinomial16 neonCbd2Poly16 polyNtt samplePolyCbd2
  sampleVecCbd2 zeroPoly shake256List poly32Bytes PolyVec128 vecBinomAfter8 vecSlotsFrom
  kgCbd2CstSlots kgCbdCstNtt cbd2CstSlotsDec
  CodeAtomLoaded RODataAtomLoaded

private theorem step_kgNttE_one_iter {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp prfPtr outPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} (hbs : bs.length = 128)
    {s23 zInit out0 : Fin 32 → BitVec 128} {old6358 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0)
    (hout16 : outPtr.toNat % 16 = 0)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hout_bnd : outPtr.toNat + 512 ≤ 2 ^ 64)
    (hinv : KgELoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx1 : rb.x1 = prfPtr)
    (hx8 : rb.x8 = outPtr + 16#64)
    (hout_shift : (sp + 0x0950#64) + (rb.x17 <<< 9) = outPtr)
    (hcont : ∀ (rb' : MachineRegs) (s23' zAfter : Fin 32 → BitVec 128),
      let eHatI := neonPolyNttBinomial16 (neonCbd2Poly16 bs)
      KgELoopInv sp (pl.atomAddr zetaAtom.id) rb' →
      rb'.x1 = prfPtr + 128#64 →
      rb'.x8 = (outPtr + 512#64) + 16#64 →
      rb'.x17 = rb.x17 + 1#64 →
      rb'.pstate = subPState (rb.x17 + 1#64) 4#64 →
      PolyBounded16 1664 eHatI →
      PolyRepresents eHatI (polyNtt (samplePolyCbd2 bs)) →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a0#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn rb' ∗
         kgCbd2CstSlots sp ∗
         ptsTo prfPtr dq bs ∗
         vecSlotsFrom sp .full s23' 0x680 0 23 ∗
         ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗
         ptsTo (sp + 0x5250#64) .full (poly32Bytes zAfter) ∗
         ptsTo outPtr .full (poly32Bytes (PolyVec128 eHatI)) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       regsOwn rb ∗
       kgCbd2CstSlots sp ∗
       ptsTo prfPtr dq bs ∗
       vecSlotsFrom sp .full s23 0x680 0 23 ∗
       ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
       ptsTo (sp + 0x5250#64) .full (poly32Bytes zInit) ∗
       ptsTo outPtr .full (poly32Bytes out0) ∗ Frame) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_kgCbd2E rb (dq := dq) hbs hsp16 hinv.hsp hinv.hx29 hinv.hx21 hx1
      (s23 := s23) (zInit := zInit) (old6358 := old6358)
      (Frame := RODataAtomLoaded zetaAtom pl ∗ ptsTo outPtr .full (poly32Bytes out0) ∗ Frame)
      fun simd1 s23_1 => ?_)
  let rb1 : MachineRegs :=
    { rb with x0 := rb.x17 + 1#64, x18 := 0x200#64, x2 := sp + 0x5350#64,
              x9 := prfPtr + 128#64, pstate := subPState 0x200#64 0x200#64, simd := simd1 }
  have hinv1 : KgELoopInv sp (pl.atomAddr zetaAtom.id) rb1 :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx3, hinv.hx4, hinv.hx5, hinv.hx6, hinv.hx7, hinv.hx10,
     hinv.hx11, hinv.hx12, hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx26, hinv.hx27, hinv.hx28, hinv.hx30⟩
  rw [kgCbd2CstSlots_eq_ntt_dec sp]
  refine Reaches.mono_pre (by sep_perm)
    (step_kgNtt8hE rb1 hsp16 hinv1 hout_shift
      (v := PolyVec128 (neonCbd2Poly16 bs)) (s23 := s23_1) (out0 := out0)
      (Frame := RODataAtomLoaded zetaAtom pl ∗ cbd2CstSlotsDec sp 0x7f0 ∗
        ptsTo prfPtr dq bs ∗ ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗ Frame)
      fun s23_2 fp2 simd2 hv6 hv17 => ?_)
  let rb2 : MachineRegs :=
    { rb1 with x17 := outPtr, x18 := 0#64, x9 := rb1.x8, fpsr := fp2, simd := simd2 }
  have hinv2 : KgELoopInv sp (pl.atomAddr zetaAtom.id) rb2 :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx3, hinv.hx4, hinv.hx5, hinv.hx6, hinv.hx7, hinv.hx10,
     hinv.hx11, hinv.hx12, hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx26, hinv.hx27, hinv.hx28, hinv.hx30⟩
  refine Reaches.mono_pre (by sep_perm)
    (step_kgNtt42BE rb2 hsp16 hout16 hz_bnd hout_bnd hinv2 rfl rfl hx8 hx8 hv6 hv17
      (u := vecBinomAfter8 (PolyVec128 (neonCbd2Poly16 bs)))
      (Frame := cbd2CstSlotsDec sp 0x7f0 ∗ ptsTo prfPtr dq bs ∗
        ptsTo (sp + 0x5250#64) .full (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ∗
        vecSlotsFrom sp .full s23_2 0x680 0 23 ∗
        ptsTo (sp + 0x6358#64) .full (leBytes64 rb.x8) ∗ Frame)
      fun x2End x18End fp3 simd3 => ?_)
  rw [poly32Bytes_nttBinom_cbd2 bs]
  obtain ⟨hbnd, hrep⟩ := binomNtt_cbd2_spec hbs
  let rb3 : MachineRegs :=
    { rb2 with x1 := rb2.x1 + 128#64, x2 := x2End, x8 := rb2.x8 + 512#64,
               x9 := 0x80#64, x17 := rb2.x0, x18 := x18End,
               pstate := subPState rb2.x0 4#64, fpsr := fp3, simd := simd3 }
  have hinv3 : KgELoopInv sp (pl.atomAddr zetaAtom.id) rb3 :=
    ⟨hinv.hsp, hinv.hx29, hinv.hx3, hinv.hx4, hinv.hx5, hinv.hx6, hinv.hx7, hinv.hx10,
     hinv.hx11, hinv.hx12, hinv.hx13, hinv.hx14, hinv.hx15, hinv.hx16, hinv.hx19, hinv.hx20,
     hinv.hx21, hinv.hx22, hinv.hx23, hinv.hx24, hinv.hx25, hinv.hx26, hinv.hx27, hinv.hx28, hinv.hx30⟩
  have hx1_3 : rb3.x1 = prfPtr + 128#64 := by dsimp only [rb3, rb2, rb1]; rw [hx1]
  have hx8_3 : rb3.x8 = (outPtr + 512#64) + 16#64 := by
    dsimp only [rb3, rb2, rb1]; rw [hx8, BitVec.add_assoc, BitVec.add_assoc]; congr 1
  have hc := hcont rb3 s23_2 (PolyVec128 (neonCbd2Poly16 bs))
    hinv3 hx1_3 hx8_3 rfl rfl hbnd hrep
  rw [kgCbd2CstSlots_eq_ntt_dec sp] at hc
  refine Reaches.mono_pre ?_ hc
  dsimp only [rb3]
  sep_perm

private theorem step_kgNttE_loop_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {prf4 prf5 prf6 prf7 : List (BitVec 8)}
    {s23 zInit out0 out1 out2 out3 : Fin 32 → BitVec 128} {old6358 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hp4 : prf4.length = 128) (hp5 : prf5.length = 128)
    (hp6 : prf6.length = 128) (hp7 : prf7.length = 128)
    (hsp16 : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hinv : KgELoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx1 : rb.x1 = sp + 0x5bd0#64) (hx17 : rb.x17 = 0#64) (hx8 : rb.x8 = (sp + 0x0950#64) + 16#64)
    (hcont : ∀ (rbOut : MachineRegs) (s23Out zOut : Fin 32 → BitVec 128) (last6358 : BitVec 64),
      let p4 := neonPolyNttBinomial16 (neonCbd2Poly16 prf4)
      let p5 := neonPolyNttBinomial16 (neonCbd2Poly16 prf5)
      let p6 := neonPolyNttBinomial16 (neonCbd2Poly16 prf6)
      let p7 := neonPolyNttBinomial16 (neonCbd2Poly16 prf7)
      rbOut.sp = sp → rbOut.x29 = sp + 0x63a0#64 →
      PolyBounded16 1664 p4 → PolyRepresents p4 (polyNtt (samplePolyCbd2 prf4)) →
      PolyBounded16 1664 p5 → PolyRepresents p5 (polyNtt (samplePolyCbd2 prf5)) →
      PolyBounded16 1664 p6 → PolyRepresents p6 (polyNtt (samplePolyCbd2 prf6)) →
      PolyBounded16 1664 p7 → PolyRepresents p7 (polyNtt (samplePolyCbd2 prf7)) →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a4#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn rbOut ∗
         kgCbd2CstSlots sp ∗
         ptsTo (sp + 0x5bd0#64) .full prf4 ∗
         ptsTo (sp + 0x5c50#64) .full prf5 ∗
         ptsTo (sp + 0x5cd0#64) .full prf6 ∗
         ptsTo (sp + 0x5d50#64) .full prf7 ∗
         vecSlotsFrom sp .full s23Out 0x680 0 23 ∗
         ptsTo (sp + 0x6358#64) .full (leBytes64 last6358) ∗
         ptsTo (sp + 0x5250#64) .full (poly32Bytes zOut) ∗
         polyVec4Sep (sp + 0x0950#64) .full (mkVec4Poly16 p4 p5 p6 p7) ∗ Frame) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       regsOwn rb ∗
       kgCbd2CstSlots sp ∗
       ptsTo (sp + 0x5bd0#64) .full prf4 ∗
       ptsTo (sp + 0x5c50#64) .full prf5 ∗
       ptsTo (sp + 0x5cd0#64) .full prf6 ∗
       ptsTo (sp + 0x5d50#64) .full prf7 ∗
       vecSlotsFrom sp .full s23 0x680 0 23 ∗
       ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
       ptsTo (sp + 0x5250#64) .full (poly32Bytes zInit) ∗
       ptsTo (sp + 0x0950#64) .full (poly32Bytes out0) ∗
       ptsTo (sp + 0x0b50#64) .full (poly32Bytes out1) ∗
       ptsTo (sp + 0x0d50#64) .full (poly32Bytes out2) ∗
       ptsTo (sp + 0x0f50#64) .full (poly32Bytes out3) ∗ Frame) post := by
  have ⟨ha0, hb0⟩ := kg_sp_poly_align_bnd (off := 0x0950) hsp16 hsp_hi
  have ⟨ha1, hb1⟩ := kg_sp_poly_align_bnd (off := 0x0b50) hsp16 hsp_hi
  have ⟨ha2, hb2⟩ := kg_sp_poly_align_bnd (off := 0x0d50) hsp16 hsp_hi
  have ⟨ha3, hb3⟩ := kg_sp_poly_align_bnd (off := 0x0f50) hsp16 hsp_hi
  refine Reaches.mono_pre (by sep_perm)
    (step_kgNttE_one_iter rb (dq := .full) hp4 hsp16 ha0 hz_bnd hb0 hinv hx1 hx8
      (by rw [hx17]; change (sp + 0x0950#64) + 0#64 = _; exact BitVec.add_zero _)
      (s23 := s23) (zInit := zInit) (out0 := out0) (old6358 := old6358)
      (Frame := ptsTo (sp + 0x5c50#64) .full prf5 ∗ ptsTo (sp + 0x5cd0#64) .full prf6 ∗
        ptsTo (sp + 0x5d50#64) .full prf7 ∗
        ptsTo (sp + 0x0b50#64) .full (poly32Bytes out1) ∗
        ptsTo (sp + 0x0d50#64) .full (poly32Bytes out2) ∗
        ptsTo (sp + 0x0f50#64) .full (poly32Bytes out3) ∗ Frame)
      fun rb_1 s23_1 z_1 hinv_1 hx1_1 hx8_1 hx17_1 hpst_1 hB0 hR0 => ?_)
  have hx17_1' : rb_1.x17 = 1#64 := by rw [hx17_1, hx17]; rfl
  have hpst_1' : rb_1.pstate = subPState 1#64 4#64 := by rw [hpst_1, hx17]; rfl
  have hx1_1' : rb_1.x1 = sp + 0x5c50#64 := by rw [hx1_1, BitVec.add_assoc]; congr 1
  have hx8_1' : rb_1.x8 = (sp + 0x0b50#64) + 16#64 := by
    rw [hx8_1, show (sp + 0x0950#64) + 512#64 = sp + 0x0b50#64 by rw [BitVec.add_assoc]; congr 1]
  refine step_kgNttE_branch_taken hpst_1' (by decide) ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_kgNttE_one_iter rb_1 (dq := .full) hp5 hsp16 ha1 hz_bnd hb1 hinv_1 hx1_1' hx8_1'
      (by rw [hx17_1']; change (sp + 0x0950#64) + 0x200#64 = sp + 0x0b50#64; rw [BitVec.add_assoc]; congr 1)
      (s23 := s23_1) (zInit := z_1) (out0 := out1) (old6358 := rb.x8)
      (Frame := ptsTo (sp + 0x5bd0#64) .full prf4 ∗ ptsTo (sp + 0x5cd0#64) .full prf6 ∗
        ptsTo (sp + 0x5d50#64) .full prf7 ∗
        ptsTo (sp + 0x0950#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf4)))) ∗
        ptsTo (sp + 0x0d50#64) .full (poly32Bytes out2) ∗
        ptsTo (sp + 0x0f50#64) .full (poly32Bytes out3) ∗ Frame)
      fun rb_2 s23_2 z_2 hinv_2 hx1_2 hx8_2 hx17_2 hpst_2 hB1 hR1 => ?_)
  have hx17_2' : rb_2.x17 = 2#64 := by rw [hx17_2, hx17_1']; rfl
  have hpst_2' : rb_2.pstate = subPState 2#64 4#64 := by rw [hpst_2, hx17_1']; rfl
  have hx1_2' : rb_2.x1 = sp + 0x5cd0#64 := by rw [hx1_2, BitVec.add_assoc]; congr 1
  have hx8_2' : rb_2.x8 = (sp + 0x0d50#64) + 16#64 := by
    rw [hx8_2, show (sp + 0x0b50#64) + 512#64 = sp + 0x0d50#64 by rw [BitVec.add_assoc]; congr 1]
  refine step_kgNttE_branch_taken hpst_2' (by decide) ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_kgNttE_one_iter rb_2 (dq := .full) hp6 hsp16 ha2 hz_bnd hb2 hinv_2 hx1_2' hx8_2'
      (by rw [hx17_2']; change (sp + 0x0950#64) + 0x400#64 = sp + 0x0d50#64; rw [BitVec.add_assoc]; congr 1)
      (s23 := s23_2) (zInit := z_2) (out0 := out2) (old6358 := rb_1.x8)
      (Frame := ptsTo (sp + 0x5bd0#64) .full prf4 ∗ ptsTo (sp + 0x5c50#64) .full prf5 ∗
        ptsTo (sp + 0x5d50#64) .full prf7 ∗
        ptsTo (sp + 0x0950#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf4)))) ∗
        ptsTo (sp + 0x0b50#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf5)))) ∗
        ptsTo (sp + 0x0f50#64) .full (poly32Bytes out3) ∗ Frame)
      fun rb_3 s23_3 z_3 hinv_3 hx1_3 hx8_3 hx17_3 hpst_3 hB2 hR2 => ?_)
  have hx17_3' : rb_3.x17 = 3#64 := by rw [hx17_3, hx17_2']; rfl
  have hpst_3' : rb_3.pstate = subPState 3#64 4#64 := by rw [hpst_3, hx17_2']; rfl
  have hx1_3' : rb_3.x1 = sp + 0x5d50#64 := by rw [hx1_3, BitVec.add_assoc]; congr 1
  have hx8_3' : rb_3.x8 = (sp + 0x0f50#64) + 16#64 := by
    rw [hx8_3, show (sp + 0x0d50#64) + 512#64 = sp + 0x0f50#64 by rw [BitVec.add_assoc]; congr 1]
  refine step_kgNttE_branch_taken hpst_3' (by decide) ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_kgNttE_one_iter rb_3 (dq := .full) hp7 hsp16 ha3 hz_bnd hb3 hinv_3 hx1_3' hx8_3'
      (by rw [hx17_3']; change (sp + 0x0950#64) + 0x600#64 = sp + 0x0f50#64; rw [BitVec.add_assoc]; congr 1)
      (s23 := s23_3) (zInit := z_3) (out0 := out3) (old6358 := rb_2.x8)
      (Frame := ptsTo (sp + 0x5bd0#64) .full prf4 ∗ ptsTo (sp + 0x5c50#64) .full prf5 ∗
        ptsTo (sp + 0x5cd0#64) .full prf6 ∗
        ptsTo (sp + 0x0950#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf4)))) ∗
        ptsTo (sp + 0x0b50#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf5)))) ∗
        ptsTo (sp + 0x0d50#64) .full (poly32Bytes (PolyVec128 (neonPolyNttBinomial16 (neonCbd2Poly16 prf6)))) ∗ Frame)
      fun rb_4 s23_4 z_4 hinv_4 _ _ _ hpst_4 hB3 hR3 => ?_)
  have hpst_4' : rb_4.pstate = subPState 4#64 4#64 := by rw [hpst_4, hx17_3']; rfl
  refine step_kgNttE_branch_exit hpst_4' ?_
  refine Reaches.mono_pre ?_
    (hcont rb_4 s23_4 z_4 rb_3.x8 hinv_4.hsp hinv_4.hx29 hB0 hR0 hB1 hR1 hB2 hR2 hB3 hR3)
  rw [polyVec4Sep_mkVec4,
      show (sp + 0x0950#64) + 0x0200#64 = sp + 0x0b50#64 by rw [BitVec.add_assoc]; congr 1,
      show (sp + 0x0950#64) + 0x0400#64 = sp + 0x0d50#64 by rw [BitVec.add_assoc]; congr 1,
      show (sp + 0x0950#64) + 0x0600#64 = sp + 0x0f50#64 by rw [BitVec.add_assoc]; congr 1]
  sep_perm

private theorem step_kgNttE_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {sigma : List (BitVec 8)}
    {s23 zInit out0 out1 out2 out3 : Fin 32 → BitVec 128} {old6358 : BitVec 64}
    {Frame : SepProp} {post : BitVec 64 → SepProp}
    (hsig : sigma.length = 32)
    (hsp16 : sp.toNat % 16 = 0)
    (hsp_hi : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hz_bnd : (pl.atomAddr zetaAtom.id).toNat + 256 ≤ 2 ^ 64)
    (hinv : KgELoopInv sp (pl.atomAddr zetaAtom.id) rb)
    (hx1 : rb.x1 = sp + 0x5bd0#64)
    (hx17 : rb.x17 = 0#64)
    (hx8 : rb.x8 = (sp + 0x0950#64) + 16#64)
    (hcont : ∀ (rbOut : MachineRegs) (eHat16 : Fin 4 → Poly16)
        (s23Out zOut : Fin 32 → BitVec 128) (last6358 : BitVec 64),
      rbOut.sp = sp →
      rbOut.x29 = sp + 0x63a0#64 →
      Vec4Represents 1664 eHat16 ((sampleVecCbd2 4 sigma 4).map polyNtt) →
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a4#64)
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
         regsOwn rbOut ∗
         kgCbd2CstSlots sp ∗
         ptsTo (sp + 0x5bd0#64) .full (shake256List 128 (sigma ++ [4#8])) ∗
         ptsTo (sp + 0x5c50#64) .full (shake256List 128 (sigma ++ [5#8])) ∗
         ptsTo (sp + 0x5cd0#64) .full (shake256List 128 (sigma ++ [6#8])) ∗
         ptsTo (sp + 0x5d50#64) .full (shake256List 128 (sigma ++ [7#8])) ∗
         vecSlotsFrom sp .full s23Out 0x680 0 23 ∗
         ptsTo (sp + 0x6358#64) .full (leBytes64 last6358) ∗
         ptsTo (sp + 0x5250#64) .full (poly32Bytes zOut) ∗
         polyVec4Sep (sp + 0x0950#64) .full eHat16 ∗ Frame) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x53e0#64)
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       regsOwn rb ∗
       kgCbd2CstSlots sp ∗
       ptsTo (sp + 0x5bd0#64) .full (shake256List 128 (sigma ++ [4#8])) ∗
       ptsTo (sp + 0x5c50#64) .full (shake256List 128 (sigma ++ [5#8])) ∗
       ptsTo (sp + 0x5cd0#64) .full (shake256List 128 (sigma ++ [6#8])) ∗
       ptsTo (sp + 0x5d50#64) .full (shake256List 128 (sigma ++ [7#8])) ∗
       vecSlotsFrom sp .full s23 0x680 0 23 ∗
       ptsTo (sp + 0x6358#64) .full (leBytes64 old6358) ∗
       ptsTo (sp + 0x5250#64) .full (poly32Bytes zInit) ∗
       ptsTo (sp + 0x0950#64) .full (poly32Bytes out0) ∗
       ptsTo (sp + 0x0b50#64) .full (poly32Bytes out1) ∗
       ptsTo (sp + 0x0d50#64) .full (poly32Bytes out2) ∗
       ptsTo (sp + 0x0f50#64) .full (poly32Bytes out3) ∗ Frame) post := by
  refine step_kgNttE_loop_prf rb
    (shake256List_length 128 (sigma ++ [4#8]))
    (shake256List_length 128 (sigma ++ [5#8]))
    (shake256List_length 128 (sigma ++ [6#8]))
    (shake256List_length 128 (sigma ++ [7#8]))
    hsp16 hsp_hi hz_bnd hinv hx1 hx17 hx8
    fun rbOut s23Out zOut last6358 hsp h29 hB0 hR0 hB1 hR1 hB2 hR2 hB3 hR3 => ?_
  obtain ⟨hE0, hE1, hE2, hE3⟩ := sampleVecCbd2_eHat4_getD hsig
  refine hcont rbOut _ s23Out zOut last6358 hsp h29 ?_
  intro ⟨i, hi⟩
  match i with
  | 0 => change PolyBounded16 _ _ ∧ PolyRepresents _ (((sampleVecCbd2 4 sigma 4).map polyNtt).getD 0 zeroPoly)
         rw [mkVec4Poly16_val_0, hE0]; exact ⟨hB0, hR0⟩
  | 1 => change PolyBounded16 _ _ ∧ PolyRepresents _ (((sampleVecCbd2 4 sigma 4).map polyNtt).getD 1 zeroPoly)
         rw [mkVec4Poly16_val_1, hE1]; exact ⟨hB1, hR1⟩
  | 2 => change PolyBounded16 _ _ ∧ PolyRepresents _ (((sampleVecCbd2 4 sigma 4).map polyNtt).getD 2 zeroPoly)
         rw [mkVec4Poly16_val_2, hE2]; exact ⟨hB2, hR2⟩
  | 3 => change PolyBounded16 _ _ ∧ PolyRepresents _ (((sampleVecCbd2 4 sigma 4).map polyNtt).getD 3 zeroPoly)
         rw [mkVec4Poly16_val_3, hE3]; exact ⟨hB3, hR3⟩
  | n + 4 => omega

end LoopIrreducible

private theorem kg_genSlots16_23_eq (sp : BitVec 64) (f : Nat → BitVec 128) :
    genSlots16 sp 0x0680 f 23 =
      vecSlotsFrom sp .full (fun i => f i.val) 0x0680 0 23 := by
  simp only [genSlots16, vecSlotsFrom, Nat.reduceAdd, AtomSep.sepConj_emp]

private theorem with_scratch512_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (scratchPtr : BitVec 64) {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsToUninit scratchPtr 512 ∗ R)
    (hcont : ∀ z : Fin 32 → BitVec 128,
      Reaches onExit pc (ptsTo scratchPtr .full (poly32Bytes z) ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hp (reaches_with_scratch512 hcont)

private theorem restore_scratch512_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (scratchPtr : BitVec 64) {z : Fin 32 → BitVec 128} {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsTo scratchPtr .full (poly32Bytes z) ∗ R)
    (hcont : Reaches onExit pc (ptsToUninit scratchPtr 512 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hp (reaches_restore_scratch512 hcont)

private theorem with_kg_s23_at {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsToUninit (sp + 0x0680#64) 0x0170 ∗ R)
    (h : ∀ s23 : Fin 32 → BitVec 128,
      Reaches onExit pc (vecSlotsFrom sp .full s23 0x0680 0 23 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  change Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 0x0680) (16 * 23) ∗ R) post
  refine reaches_with_genSlots16 0x0680 23 (by decide) fun f => ?_
  rw [kg_genSlots16_23_eq sp f]
  exact h (fun i => f i.val)

private theorem restore_kg_s23_at {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {s23 : Fin 32 → BitVec 128} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hp : P ⊢ vecSlotsFrom sp .full s23 0x0680 0 23 ∗ R)
    (h : Reaches onExit pc (ptsToUninit (sp + 0x0680#64) 0x0170 ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  rw [vecSlotsFrom_eq_ptsTo sp .full s23 0x0680 0 23 (by decide)]
  refine forget_ptsTo_at (addr := sp + BitVec.ofNat 64 (0x0680 + 16 * 0)) ?_
  rw [vecs128BytesFrom_length]
  exact h

private theorem with_cell8_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (addr : BitVec 64) {post : BitVec 64 → SepProp}
    (hp : P ⊢ ptsToUninit addr 8 ∗ R)
    (h : ∀ w : BitVec 64, Reaches onExit pc (ptsTo addr .full (leBytes64 w) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  refine Reaches.materialize_uninit addr 8 fun bs hbs => ?_
  have hbs64 : bs = leBytes64 (word64OfBytesLE bs 0) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := 0) (by omega),
        List.drop_zero, List.take_of_length_le (by omega)]
  rw [hbs64]
  exact h (word64OfBytesLE bs 0)

private theorem forget_kgCbd2CstSlots {onExit : ProcessOutcome → Prop} {pc sp : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc
      ((ptsToUninit (sp + 0x0660#64) 0x0020 ∗ ptsToUninit (sp + 0x07f0#64) 0x0160) ∗ R) post)
    (hp : P ⊢ kgCbd2CstSlots sp ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hp ?_
  rw [kgCbd2CstSlots_eq_ntt_dec sp]
  refine Reaches.bupd_left
    ((by sep_perm : (kgCbdCstNtt sp ∗ cbd2CstSlotsDec sp 0x7f0) ∗ R ⊢
        cbd2CstSlotsDec sp 0x7f0 ∗ (kgCbdCstNtt sp ∗ R)).trans
      ((AtomSep.sepConj_mono_left _ (cbd2CstSlotsDec_to_uninit sp 0x7f0)).trans
        (AtomSep.bupd_frame_r _ _))) ?_
  unfold kgCbdCstNtt
  refine forget_ptsTo_at (addr := sp + 0x660#64) ?_
  refine forget_ptsTo_at (addr := sp + 0x670#64) ?_
  simp only [AtomSep.length_leBytes128]
  refine rw_sep_at (sp_uninit_split sp 0x0660 16 16).symm ?_
  exact Reaches.mono_pre (by sep_perm) hcont

private theorem with_kg_code_zeta {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc
      (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
       KyberKeyGenLoadedCtx pl ∗ R) post)
    (hp : P ⊢ KyberKeyGenLoadedCtx pl ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  have hcz : KyberKeyGenLoadedCtx pl ⊢
      CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
        KyberKeyGenLoadedCtx pl := by
    have h1 : KyberKeyGenLoadedCtx pl ⊢ KyberKeyGenLoadedCtx pl ∗ KyberKeyGenLoadedCtx pl := by
      rw [← AtomSep.pers_dup (KyberKeyGenLoadedCtx pl)]; exact Entails.refl _
    have h2 : KyberKeyGenLoadedCtx pl ⊢
        (CodeAtomLoaded kyberKeyGenNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl) ∗
          KyberKeyGenLoadedCtx pl :=
      h1.trans (AtomSep.sepConj_mono_left _
        (h1.trans (AtomSep.sepConj_mono (ctx_kyberKeyGenNeon pl) (ctx_zeta pl))))
    exact h2.trans (by rw [AtomSep.sepConj_assoc]; exact Entails.refl _)
  refine Reaches.mono_pre (hp.trans (AtomSep.sepConj_mono_left R hcz)) ?_
  refine Reaches.mono_pre (by sep_perm) hcont

section FullClosure
attribute [local irreducible] KyberKeyGenLoadedCtx shake256List kgCbd2CstSlots polyVec4Sep
  poly32Bytes PolyVec128 vecSlotsFrom CodeAtomLoaded RODataAtomLoaded

set_option maxHeartbeats 400000 in
set_option maxRecDepth 400000 in
/-- Complete `eHat` `cbd2` + forward NTT proof (`+0x527c → +0x69a4`): buffer copy, 4-iteration
and full scratch reclamation. -/
private theorem step_kgNoiseE_cbd_ntt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : KyberKeyGenPlacement pl)
    {sp : BitVec 64} {remCap : Nat} {sigma : List (BitVec 8)}
    {rbK : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsig : sigma.length = 32)
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
    (hrb_sp : rbK.sp = sp) (hrb_fp : rbK.x29 = sp + 0x63a0#64)
    (hrb_x19 : rbK.x19 = pl.atomAddr zetaAtom.id)
    (hrb_x21 : rbK.x21 = sp + 0x5250#64)
    (hrb_x23 : rbK.x23 = sp + 0x0950#64)
    (hcont :
      let eHat := (sampleVecCbd2 4 sigma 4).map polyNtt
      ∀ (rb3 : MachineRegs) (eHat16 : Fin 4 → Poly16),
        rb3.sp = sp →
        rb3.x29 = sp + 0x63a0#64 →
        Vec4Represents 1664 eHat16 eHat →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x69a4#64)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb3 ∗ StackBelow sp remCap ∗
           ptsToUninit (sp + 0x0040#64) 0x0910 ∗
           polyVec4Sep (sp + 0x0950#64) .full eHat16 ∗
           ptsToUninit (sp + 0x1150#64) 0x1080 ∗
           ptsToUninit (sp + 0x51d0#64) 0x1190 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x527c#64)
      (KyberKeyGenLoadedCtx pl ∗ regsOwn rbK ∗ StackBelow sp remCap ∗
       ptsToUninit (sp + 0x0040#64) 0x0620 ∗
       ptsToUninit (sp + 0x0680#64) 0x0170 ∗
       kgCbd2CstSlots sp ∗
       ptsToUninit (sp + 0x0950#64) 0x1880 ∗
       ptsToUninit (sp + 0x51d0#64) 0x0080 ∗
       (let s32 := sigma.take 32
        ptsTo (sp + 0x5250#64) .full (shake256List 128 (s32 ++ [7#8])) ∗
        ptsToUninit (sp + 0x52d0#64) 0x0760 ∗
        ptsTo (sp + 0x5a30#64) .full (shake256List 128 (s32 ++ [4#8])) ∗
        ptsTo (sp + 0x5ab0#64) .full (shake256List 128 (s32 ++ [5#8])) ∗
        ptsTo (sp + 0x5b30#64) .full (shake256List 128 (s32 ++ [6#8]))) ∗
       ptsToUninit (sp + 0x5bb0#64) 0x07b0 ∗ R) post := by
  have htake : sigma.take 32 = sigma := by rw [← hsig, List.take_length]
  dsimp only
  rw [htake]
  have hu_0950 : ptsToUninit (sp + 0x0950#64) 0x1880 =
      (ptsToUninit (sp + 0x0950#64) 512 ∗ ptsToUninit (sp + 0x0b50#64) 512 ∗
       ptsToUninit (sp + 0x0d50#64) 512 ∗ ptsToUninit (sp + 0x0f50#64) 512 ∗
       ptsToUninit (sp + 0x1150#64) 0x1080) := by
    rw [sp_uninit_split sp 0x0950 512 0x1680, sp_uninit_split sp 0x0b50 512 0x1480,
        sp_uninit_split sp 0x0d50 512 0x1280, sp_uninit_split sp 0x0f50 512 0x1080]
  have hu_52d0 : ptsToUninit (sp + 0x52d0#64) 0x0760 =
      (ptsToUninit (sp + 0x52d0#64) 0x0180 ∗ ptsToUninit (sp + 0x5450#64) 0x05e0) := by
    rw [sp_uninit_split sp 0x52d0 0x0180 0x05e0]
  have hu_5bb0 : ptsToUninit (sp + 0x5bb0#64) 0x07b0 =
      (ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗ ptsToUninit (sp + 0x5bd0#64) 0x0200 ∗
       ptsToUninit (sp + 0x5dd0#64) 0x0588 ∗ ptsToUninit (sp + 0x6358#64) 8) := by
    rw [sp_uninit_split sp 0x5bb0 0x0020 0x0790, sp_uninit_split sp 0x5bd0 0x0200 0x0590,
        sp_uninit_split sp 0x5dd0 0x0588 8]
  rw [hu_0950, hu_52d0, hu_5bb0]
  refine with_kg_code_zeta (pl := pl) ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_kgE_copy rbK hsp16 hrb_sp hrb_x19 hrb_x21 hrb_x23 hrb_fp
      (shake256List_length 128 (sigma ++ [4#8]))
      (shake256List_length 128 (sigma ++ [5#8]))
      (shake256List_length 128 (sigma ++ [6#8]))
      (shake256List_length 128 (sigma ++ [7#8]))
      (R := RODataAtomLoaded zetaAtom pl ∗ KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x0040#64) 0x0620 ∗ ptsToUninit (sp + 0x0680#64) 0x0170 ∗
        kgCbd2CstSlots sp ∗
        ptsToUninit (sp + 0x0950#64) 512 ∗ ptsToUninit (sp + 0x0b50#64) 512 ∗
        ptsToUninit (sp + 0x0d50#64) 512 ∗ ptsToUninit (sp + 0x0f50#64) 512 ∗
        ptsToUninit (sp + 0x1150#64) 0x1080 ∗
        ptsToUninit (sp + 0x51d0#64) 0x0080 ∗ ptsToUninit (sp + 0x52d0#64) 0x0180 ∗
        ptsToUninit (sp + 0x5450#64) 0x05e0 ∗ ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗
        ptsToUninit (sp + 0x5dd0#64) 0x0588 ∗ ptsToUninit (sp + 0x6358#64) 8 ∗ R)
      fun rbE hinvE hx1E hx17E hx8E => ?_)
  refine rw_sep_at (sp_uninit_split sp 0x5250 0x0080 0x0180).symm ?_
  refine with_scratch512_at (sp + 0x5250#64) (by sep_cancel; exact Entails.refl _) fun zInit => ?_
  refine with_scratch512_at (sp + 0x0950#64) (by sep_cancel; exact Entails.refl _) fun out0 => ?_
  refine with_scratch512_at (sp + 0x0b50#64) (by sep_cancel; exact Entails.refl _) fun out1 => ?_
  refine with_scratch512_at (sp + 0x0d50#64) (by sep_cancel; exact Entails.refl _) fun out2 => ?_
  refine with_scratch512_at (sp + 0x0f50#64) (by sep_cancel; exact Entails.refl _) fun out3 => ?_
  refine with_kg_s23_at (sp := sp) (by sep_cancel; exact Entails.refl _) fun s23_0 => ?_
  refine with_cell8_at (sp + 0x6358#64) (by sep_cancel; exact Entails.refl _) fun old6358 => ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_kgNttE_loop rbE hsig hsp16 hsp_bnd hpl.zeta_bound hinvE hx1E hx17E hx8E
      (s23 := s23_0) (zInit := zInit)
      (out0 := out0) (out1 := out1) (out2 := out2) (out3 := out3) (old6358 := old6358)
      (Frame := KyberKeyGenLoadedCtx pl ∗ StackBelow sp remCap ∗
        ptsToUninit (sp + 0x0040#64) 0x0620 ∗ ptsToUninit (sp + 0x1150#64) 0x1080 ∗
        ptsToUninit (sp + 0x51d0#64) 0x0080 ∗ ptsToUninit (sp + 0x5450#64) 0x05e0 ∗
        ptsToUninit (sp + 0x5a30#64) 0x0080 ∗ ptsToUninit (sp + 0x5ab0#64) 0x0080 ∗
        ptsToUninit (sp + 0x5b30#64) 0x0080 ∗ ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗
        ptsToUninit (sp + 0x5dd0#64) 0x0588 ∗ R)
      fun rb3 eHat16 s23Out zOut last6358 hsp3 hfp3 hRepE => ?_)
  refine Reaches.mono_pre
    (Entails.trans (AtomSep.sepConj_elim_right _ _) (AtomSep.sepConj_elim_right _ _)) ?_
  refine restore_scratch512_at (sp + 0x5250#64) (by sep_cancel; exact Entails.refl _) ?_
  refine restore_kg_s23_at (sp := sp) (by sep_cancel; exact Entails.refl _) ?_
  refine forget_kgCbd2CstSlots (sp := sp) ?_
  refine forget_ptsTo_at (addr := sp + 0x6358#64) (bs := leBytes64 last6358) ?_
  refine forget_ptsTo_at (addr := sp + 0x5bd0#64) (bs := shake256List 128 (sigma ++ [4#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x5c50#64) (bs := shake256List 128 (sigma ++ [5#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x5cd0#64) (bs := shake256List 128 (sigma ++ [6#8])) ?_
  refine forget_ptsTo_at (addr := sp + 0x5d50#64) (bs := shake256List 128 (sigma ++ [7#8])) ?_
  rw [AtomSep.length_leBytes64,
      shake256List_length, shake256List_length, shake256List_length, shake256List_length]
  have hm_0040 :
      (ptsToUninit (sp + 0x0040#64) 0x0620 ∗ ptsToUninit (sp + 0x0660#64) 0x0020 ∗
       ptsToUninit (sp + 0x0680#64) 0x0170 ∗ ptsToUninit (sp + 0x07f0#64) 0x0160) =
      ptsToUninit (sp + 0x0040#64) 0x0910 := by
    rw [sp_uninit_split sp 0x0040 0x0620 0x02f0, sp_uninit_split sp 0x0660 0x0020 0x02d0,
        sp_uninit_split sp 0x0680 0x0170 0x0160]
  have hm_51d0 :
      (ptsToUninit (sp + 0x51d0#64) 0x0080 ∗ ptsToUninit (sp + 0x5250#64) 512 ∗
       ptsToUninit (sp + 0x5450#64) 0x05e0 ∗ ptsToUninit (sp + 0x5a30#64) 0x0080 ∗
       ptsToUninit (sp + 0x5ab0#64) 0x0080 ∗ ptsToUninit (sp + 0x5b30#64) 0x0080 ∗
       ptsToUninit (sp + 0x5bb0#64) 0x0020 ∗ ptsToUninit (sp + 0x5bd0#64) 128 ∗
       ptsToUninit (sp + 0x5c50#64) 128 ∗ ptsToUninit (sp + 0x5cd0#64) 128 ∗
       ptsToUninit (sp + 0x5d50#64) 128 ∗ ptsToUninit (sp + 0x5dd0#64) 0x0588 ∗
       ptsToUninit (sp + 0x6358#64) 8) =
      ptsToUninit (sp + 0x51d0#64) 0x1190 := by
    rw [sp_uninit_split sp 0x51d0 0x0080 0x1110, sp_uninit_split sp 0x5250 512 0x0f10,
        sp_uninit_split sp 0x5450 0x05e0 0x0930, sp_uninit_split sp 0x5a30 0x0080 0x08b0,
        sp_uninit_split sp 0x5ab0 0x0080 0x0830, sp_uninit_split sp 0x5b30 0x0080 0x07b0,
        sp_uninit_split sp 0x5bb0 0x0020 0x0790, sp_uninit_split sp 0x5bd0 128 0x0710,
        sp_uninit_split sp 0x5c50 128 0x0690, sp_uninit_split sp 0x5cd0 128 0x0610,
        sp_uninit_split sp 0x5d50 128 0x0590, sp_uninit_split sp 0x5dd0 0x0588 8]
  refine rw_sep_at hm_0040 ?_
  refine rw_sep_at hm_51d0 ?_
  refine Reaches.mono_pre ?_ (hcont rb3 eHat16 hsp3 hfp3 hRepE)
  sep_perm

/-- Discharges `KgNoiseECbdNttSpec` (`+0x527c → +0x69a4`). -/
theorem kg_noiseE_cbd_ntt_ok : KgNoiseECbdNttSpec := by
  constructor
  intro onExit pl hpl sp remCap sigma rbK R post hsig hsp16 hsp_bnd hrb_sp hrb_fp hrb_x19
    hrb_x21 hrb_x23 hcont
  unfold kgNoiseEPostKeccakOff kgNoiseE4Bufs
  refine forget_ptsTo_at (addr := sp + 0x0950#64) (bs := List.replicate 0x0800 0#8) ?_
  rw [List.length_replicate]
  refine rw_sep_at (sp_uninit_split sp 0x0950 0x0800 0x1080).symm ?_
  refine Reaches.mono_pre ?_
    (step_kgNoiseE_cbd_ntt hpl hsig hsp16 hsp_bnd hrb_sp hrb_fp hrb_x19 hrb_x21 hrb_x23 hcont)
  dsimp only
  sep_perm

end FullClosure

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenNoiseECbdNtt
