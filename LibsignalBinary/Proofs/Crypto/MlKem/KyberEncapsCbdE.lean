/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memset -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep

/-!
# `e1[0..3]` + `e2` PRF / `cbd2` & `u`-Loop Setup (`+0x5718 .. +0x686c`) for `neon::kyber_encapsulate` (`KyberEncapsCbdE`)

Verifies `kyberEncapsNeonAtom` `+0x5718 .. +0x686c` (Boundary E3 -> Boundary E4):
1. `e1` PRF (`memset` + `SHAKE-256_128(r || [4..7])` + gather, `+0x5718 .. +0x599c`);
2. 4-iteration `e1[0..3]` NEON `cbd2` loop (`KyberEncapsCbdE0.step_enc_e1_cbd2_loop`, `+0x599c .. +0x6044`);
3. `e2` PRF (`SHAKE-256_128(r || [8])`, `+0x6044 .. +0x60c0`);
4. `e2` NEON `cbd2` + 32-vector spill (`KyberEncapsCbdE0.step_enc_e2_cbd2_and_spill`, `+0x60c0 .. +0x67ec`);
5. `u[0..3]` accumulator `memset` (`2048` B at `spF + 0x70e0`) and `u`-loop register/stack setup (`+0x67ec .. +0x686c`)
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE

open Arm64 (leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (Entails MachineRegs Reaches SepProp StackBelow pers_dup ptsTo ptsTo_append
  ptsToUninit regsOwn sepConj_mono_left)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open CryptoGames.MLKEM (Poly16)
open VerifiedLibraries.MuslRust (memsetUninitSpec memsetUninitSpec_frameX30)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  cst16_off2720Atom cst16_off2730Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccakSlicePairBytes_length
  keccak2_136_1fSpec keccak2_136_1fSpec_frameX30
  keccak2_136_1fSingleSpec keccak2_136_1fSingleSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom zetaAtom kyberEncapsNeonAtom_bytes_len
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (polyVecSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (
  sp_uninit_split coins_pair_sp coins_msg33_sp slicePair_sp oct_128_ptsTo
  rw_sep_at forget_ptsTo_at forget_zero8_sp
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx
  kyberCtx_memset_uninit_ok kyberCtx_keccak2_136_1f_ok kyberCtx_keccak2_136_1f_single_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (step_call26_kyber)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  checkSubCodeAtom codeAtomLoaded_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE0 (
  encCbd2CstSlots encCbd2CstSlots_to_uninit step_enc_e1_cbd2_loop step_enc_e2_cbd2_and_spill
)

/-! ## 1. Boundary E4 Register Predicate & Sub-Atom Helpers -/

/-- Exact live GPR and SIMD state established at `+0x686c` (Boundary E4) entering the 4-row `u` loop. -/
@[expose] def EncULoopInitRegs (pl : LinkPlacement) (spF : BitVec 64) (rb : MachineRegs) : Prop :=
  rb.sp = spF ∧
  rb.x0 = Arm64.Obj.pageOf (pl.atomAddr cst16_off2720Atom.id) ∧
  rb.x1 = 0x4ebf#64 ∧
  rb.x2 = Arm64.Obj.pageOf (pl.atomAddr cst16_off2730Atom.id) ∧
  rb.x8 = 0x800#64 ∧
  rb.x9 = spF + 0xa30#64 ∧
  rb.x10 = spF + 0x70f0#64 ∧
  rb.x11 = spF + 0x68d0#64 ∧
  rb.x12 = 0x10#64 ∧
  rb.x13 = 1#64 ∧
  rb.x14 = spF + 0x60c0#64 ∧
  rb.x16 = 0xf301#64 ∧
  rb.x17 = 0x0d01#64 ∧
  rb.x18 = spF + 0x3250#64 ∧
  rb.x19 = spF + 0x2a30#64 ∧
  rb.x20 = pl.atomAddr zetaAtom.id ∧
  rb.x21 = spF + 0x70e0#64 ∧
  rb.x22 = 0x5a1#64 ∧
  rb.x23 = 0xd8a1#64 ∧
  rb.x24 = spF + 0x70e0#64 ∧
  rb.x25 = 0#64 ∧
  rb.x26 = spF + 0xa30#64 ∧
  rb.x29 = spF + 0x8120#64 ∧
  rb.x30 = pl.atomAddr zetaAtom.id + 134#64 ∧
  rb.simd.v0 = 0#128 ∧
  rb.simd.v11 = dup8x16 1024#16 ∧
  rb.simd.v23 = dup8x16 0xf2ff#16

private theorem ctx_encNeon (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl := by
  dsimp only [Kyber1024LoadedCtx]; sep_cancel

private theorem spF_off_bnd {spF : BitVec 64} (hsp_va : spF.toNat + 32992 ≤ 2 ^ 64)
    (off len : Nat) (h : off + len ≤ 32990 := by decide) :
    (spF + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hp64 : 2 ^ 64 = 18446744073709551616 := rfl
  rw [hp64] at hsp_va ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show off < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show spF.toNat + off < 18446744073709551616 by omega)]; omega

private theorem bind_regs_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R1 : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = r → Reaches onExit pc (regsOwn rb' ∗ R1) post)
    (hp : P ⊢ regsOwn r ∗ R1 := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hp (h r rfl)

private theorem merge_uninit_sp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (sp : BitVec 64) (m n k mn tot : Nat) {post : BitVec 64 → SepProp}
    (hmn : m + n = mn := by rfl) (htot : n + k = tot := by rfl)
    (hnk : n + k ≤ 2 ^ 64 := by decide)
    (hcont : Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 m) tot ∗ R) post)
    (hp : P ⊢ (ptsToUninit (sp + BitVec.ofNat 64 m) n ∗
      ptsToUninit (sp + BitVec.ofNat 64 mn) k) ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  subst hmn htot
  exact Reaches.mono_pre (hp.trans (by rw [← sp_uninit_split sp m n k hnk]; exact Entails.refl _)) hcont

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

private def encE1PrfWin : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x5718 0x284

private theorem encE1PrfWin_eq :
    encE1PrfWin = (kyberEncapsNeonAtom.bytes.drop 0x5718).take 0x284 :=
  fast_slice_eq rfl rfl

private theorem encE1Prf_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0x5718 ≤ start := by decide)
    (hbnd : start - 0x5718 + len ≤ 0x284 := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0x5718) encE1PrfWin)).isSome = true := by rfl) :
    sub = (kyberEncapsNeonAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := encE1PrfWin) (start := start - 0x5718) (len := len) hlen hm
  rw [encE1PrfWin_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0x5718 + (start - 0x5718) = start by omega] at hsub
  exact hsub

private theorem encE1Prf_call26_word {off : Nat}
    (hge : 0x5718 ≤ off := by decide)
    (hbnd : off - 0x5718 + 4 ≤ 0x284 := by decide)
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off - 0x5718) encE1PrfWin) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    Arm64.word32OfBytesLE kyberEncapsNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  have htake := encE1Prf_slice_eq (sub := (encE1PrfWin.drop (off - 0x5718)).take 4) (start := off) (len := 4)
    hge hbnd
    (by rw [AtomSep.Process.fastLenBytes_eq_length, List.length_take, List.length_drop]
        have : encE1PrfWin.length = 0x284 := by rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
        omega)
    (by
      rw [AtomSep.Process.fastDropBytes_eq_drop]
      have hpre := AtomSep.Process.fastMatchBytes_of_prefix
        ((encE1PrfWin.drop (off - 0x5718)).take 4) ((encE1PrfWin.drop (off - 0x5718)).drop 4)
      rw [List.take_append_drop] at hpre
      rw [hpre]; rfl)
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      Arm64.word32OfBytesLE xs k = Arm64.word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [Arm64.word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw kyberEncapsNeonAtom.bytes off, ← htake, ← hw encE1PrfWin (off - 0x5718),
      ← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private theorem fast_call26_word {xs : List (BitVec 8)} {off : Nat}
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes off xs) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    Arm64.word32OfBytesLE xs off &&& 0xfc000000#32 = 0x94000000#32 := by
  rw [← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]; exact h

private theorem enter_enc_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len : Nat) (bs : List (BitVec 8)) {P : SepProp} {post : BitVec 64 → SepProp}
    (hsub : Reaches onExit
      ((shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 start)) ∗ P) post)
    (hctx : P ⊢ Kyber1024LoadedCtx pl ∗ P := by
      (conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]); sep_frame)
    (hbs : bs = (kyberEncapsNeonAtom.bytes.drop start).take len := by exact fast_slice_eq rfl rfl)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (htot : start + len ≤ 44356 := by decide)
    (hrel : kyberEncapsNeonAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide +kernel) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 start) P post := by
  have hbnd : start + len ≤ kyberEncapsNeonAtom.bytes.length := by
    rw [kyberEncapsNeonAtom_bytes_len]; exact htot
  have hsub' : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢
      CodeAtomLoaded (subAtom idx bs) (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 start)) :=
    codeAtomLoaded_subslice_noRelocs hbs hlen4 hstart4 (by decide) hbnd hrel
  exact Reaches.mono_pre (hctx.trans (sepConj_mono_left P ((ctx_encNeon pl).trans hsub'))) hsub

private theorem exit_enc_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len endOff : Nat) (bs : List (BitVec 8)) {R : SepProp} {post : BitVec 64 → SepProp}
    (hend : start + len = endOff := by rfl)
    (hcont : Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 endOff) R post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + BitVec.ofNat 64 len)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 start)) ∗ R) post := by
  subst hend
  have hpc : (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 start)).atomAddr
      (subAtom idx bs).id + BitVec.ofNat 64 len =
      pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 (start + len) := by
    dsimp only [shiftPl]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hpc]; exact Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) hcont

/-! ## 2. `e1` PRF (`+0x5718 .. +0x599c`), `e2` PRF (`+0x6044 .. +0x60c0`), & `u` Setup (`+0x67ec .. +0x686c`) -/

private theorem reaches_uninit16_to_vec {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ v : BitVec 128, Reaches onExit pc (ptsTo addr .full (Arm64.leBytes128 v) ∗ P) post) :
    Reaches onExit pc (ptsToUninit addr 16 ∗ P) post :=
  AtomSep.Reaches.materialize_uninit addr 16 fun bs hbs => by
    have hle : Arm64.leBytes128 (Arm64.word128OfBytesLE bs 0) = bs := by
      rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
          List.take_of_length_le (Nat.le_of_eq hbs)]
    simpa only [hle] using h (Arm64.word128OfBytesLE bs 0)

private def vec16N (sp : BitVec 64) (off : Nat) (f : Nat → BitVec 128) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 => ptsTo (sp + BitVec.ofNat 64 off) .full (Arm64.leBytes128 (f 0)) ∗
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
          (ih (off := off + 16) (P := ptsTo (sp + BitVec.ofNat 64 off) .full (Arm64.leBytes128 v) ∗ P) fun f =>
            Reaches.mono_pre (by dsimp only [vec16N]; sep_perm)
              (h (fun k => match k with | 0 => v | k' + 1 => f k'))))

private def e1MemsetBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x5718 0x18
private def e1PrfSetupBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x5734 0x11c
private def e1K2SetupBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x5854 0x38
private def e1GatherBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x5890 0x10c
private def e2PrfSetupBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x6044 0x78

private theorem split_e1_68c0 (sp : BitVec 64) :
    ptsToUninit (sp + 0x68c0#64) 0x1820 =
      (ptsToUninit (sp + 0x68c0#64) 0x800 ∗ ptsToUninit (sp + 0x70c0#64) 0x20 ∗
       uninitSlots sp 0x70e0 8 4 ∗ ptsToUninit (sp + 0x7100#64) 0x1e0 ∗
       ptsToUninit (sp + 0x72e0#64) 0x800 ∗
       uninitSlots sp 0x7ae0 16 2 ∗ ptsToUninit (sp + 0x7b00#64) 1 ∗
       uninitSlots sp 0x7b01 16 2 ∗ ptsToUninit (sp + 0x7b21#64) 1 ∗
       uninitSlots sp 0x7b22 16 2 ∗ ptsToUninit (sp + 0x7b42#64) 1 ∗
       uninitSlots sp 0x7b43 16 2 ∗ ptsToUninit (sp + 0x7b63#64) 1 ∗
       ptsToUninit (sp + 0x7b64#64) 0x18c ∗ uninitSlots sp 0x7cf0 16 8 ∗
       ptsToUninit (sp + 0x7d70#64) 0xe0 ∗ uninitSlots sp 0x7e50 16 8 ∗
       ptsToUninit (sp + 0x7ed0#64) 0x140 ∗ uninitSlots sp 0x8010 16 8 ∗
       ptsToUninit (sp + 0x8090#64) 0x50) := by
  rw [sp_uninit_split sp 0x68c0 0x800 0x1020, sp_uninit_split sp 0x70c0 0x20 0x1000,
      sp_uninit_split sp 0x70e0 32 0xfe0, ptsToUninit_eq_uninitSlots sp 0x70e0 8 4 (by decide),
      sp_uninit_split sp 0x7100 0x1e0 0xe00, sp_uninit_split sp 0x72e0 0x800 0x600,
      sp_uninit_split sp 0x7ae0 32 0x5e0, ptsToUninit_eq_uninitSlots sp 0x7ae0 16 2 (by decide), sp_uninit_split sp 0x7b00 1 0x5df,
      sp_uninit_split sp 0x7b01 32 0x5bf, ptsToUninit_eq_uninitSlots sp 0x7b01 16 2 (by decide), sp_uninit_split sp 0x7b21 1 0x5be,
      sp_uninit_split sp 0x7b22 32 0x59e, ptsToUninit_eq_uninitSlots sp 0x7b22 16 2 (by decide), sp_uninit_split sp 0x7b42 1 0x59d,
      sp_uninit_split sp 0x7b43 32 0x57d, ptsToUninit_eq_uninitSlots sp 0x7b43 16 2 (by decide), sp_uninit_split sp 0x7b63 1 0x57c,
      sp_uninit_split sp 0x7b64 0x18c 0x3f0, sp_uninit_split sp 0x7cf0 128 0x370,
      ptsToUninit_eq_uninitSlots sp 0x7cf0 16 8 (by decide), sp_uninit_split sp 0x7d70 0xe0 0x290,
      sp_uninit_split sp 0x7e50 128 0x210, ptsToUninit_eq_uninitSlots sp 0x7e50 16 8 (by decide),
      sp_uninit_split sp 0x7ed0 0x140 0xd0, sp_uninit_split sp 0x8010 128 0x50,
      ptsToUninit_eq_uninitSlots sp 0x8010 16 8 (by decide)]

private theorem step_enc_e1_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (rb : MachineRegs) {sp : BitVec 64} {r : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0) (hsp_va : sp.toNat + 32992 ≤ 2 ^ 64)
    (hrb_sp : rb.sp = sp) (hr : r.length = 32)
    (hcont : ∀ (rbOut : MachineRegs) (prf4 prf5 prf6 prf7 : List (BitVec 8)),
      prf4 = shake256List 128 (r ++ [4#8]) → prf5 = shake256List 128 (r ++ [5#8]) →
      prf6 = shake256List 128 (r ++ [6#8]) → prf7 = shake256List 128 (r ++ [7#8]) →
      rbOut.sp = sp → rbOut.x8 = 0#64 → rbOut.x9 = sp + 0x70e0#64 →
      rbOut.x19 = sp + 0x68c0#64 → rbOut.x20 = rb.x20 → rbOut.x21 = sp + 0x3250#64 →
      rbOut.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x599c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow sp 1136 ∗
          ptsToUninit (sp + 0x3250#64) 0x200 ∗ ptsTo (sp + 0x6090#64) .full r ∗
          ptsToUninit (sp + 0x68c0#64) 0x200 ∗ ptsToUninit (sp + 0x6ac0#64) 0x200 ∗
          ptsToUninit (sp + 0x6cc0#64) 0x200 ∗ ptsToUninit (sp + 0x6ec0#64) 0x200 ∗
          ptsToUninit (sp + 0x70c0#64) 0x20 ∗
          ptsTo (sp + 0x70e0#64) .full prf4 ∗ ptsTo (sp + 0x7160#64) .full prf5 ∗
          ptsTo (sp + 0x71e0#64) .full prf6 ∗ ptsTo (sp + 0x7260#64) .full prf7 ∗
          ptsToUninit (sp + 0x72e0#64) 0xe00 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5718#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp 1136 ∗
        ptsToUninit (sp + 0x3250#64) 0x200 ∗ ptsTo (sp + 0x6090#64) .full r ∗
        ptsToUninit (sp + 0x68c0#64) 0x1820 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hm4 : (r ++ [4#8]).length = 33 := by simp [hr]
  have hm5 : (r ++ [5#8]).length = 33 := by simp [hr]
  have hm6 : (r ++ [6#8]).length = 33 := by simp [hr]
  have hm7 : (r ++ [7#8]).length = 33 := by simp [hr]
  have hp4_len : (shake256List 128 (r ++ [4#8])).length = 128 := shake256List_length 128 _
  have hp5_len : (shake256List 128 (r ++ [5#8])).length = 128 := shake256List_length 128 _
  have hp6_len : (shake256List 128 (r ++ [6#8])).length = 128 := shake256List_length 128 _
  have hp7_len : (shake256List 128 (r ++ [7#8])).length = 128 := shake256List_length 128 _
  rw [show rb = { rb with sp := sp } by cases rb; simp_all,
      sp_uninit_split sp 0x3250 128 0x180, ptsToUninit_eq_uninitSlots sp 0x3250 16 8 (by decide),
      split_e1_68c0 sp, coins_pair_sp sp 0x6090 .full hr]
  refine enter_enc_subAtom 5102 0x5718 0x18 e1MemsetBytes (hbs := encE1Prf_slice_eq) ?_; ntt768_chunk_steps to 0x18
  refine exit_enc_subAtom 5102 0x5718 0x18 0x5730 e1MemsetBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine bind_regs_at fun rb0 hrb0 => ?_
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb0 ∗
      (StackBelow sp 1136 ∗ ptsToUninit (sp + 0x68c0#64) 2048 ∗ _))
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_call26_kyber (cap := 1136)
    (r := { offset := 0x5730, kind := .call26, target := .sym "memset" false, addend := 0 })
    memsetUninitSpec_frameX30 (ctx_encNeon pl) (by decide +kernel) (hpl.veneer_encaps 0x5730) rfl
    (kyberCtx_memset_uninit_ok hpl) (hndef := rfl) (hw0 := encE1Prf_call26_word)
    (hsp := by subst hrb0; exact hsp_al) (hcap := by dsimp [memsetUninitSpec]; decide)
    (hpre := by
      subst hrb0; dsimp -zeta only [memsetUninitSpec]
      have hφ : (sp + 0x68c0#64).toNat + 2048 ≤ 2 ^ 64 := spF_off_bnd hsp_va 0x68c0 2048
      change _ ⊢ StackBelow sp 1136 ∗ (⌜(sp + 0x68c0#64).toNat + 2048 ≤ 2 ^ 64⌝ ∗ ptsToUninit (sp + 0x68c0#64) 2048) ∗ _
      rw [eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_cancel; exact Entails.refl _)
    (hcont := fun rbM hcsM => ?_)
  dsimp only [memsetUninitSpec]; simp only [hrb0]
  refine Reaches.mono_pre
    (P' := ⌜rbM.x0 = sp + 0x68c0#64⌝ ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rbM ∗ StackBelow sp 1136 ∗
        ptsTo (sp + 0x68c0#64) .full (List.replicate 2048 0#8) ∗ _))
    (by sep_cancel; exact Entails.refl _) (Reaches.pure_left fun _ => ?_)
  have hspM : rbM.sp = sp := hcsM.sp_eq.trans (by subst hrb0; rfl)
  have hx19M : rbM.x19 = sp + 0x68c0#64 := hcsM.x19_eq.trans (by subst hrb0; rfl)
  have hx20M : rbM.x20 = rb.x20 := hcsM.x20_eq.trans (by subst hrb0; rfl)
  have hx29M : rbM.x29 = rb.x29 := hcsM.x29_eq.trans (by subst hrb0; rfl)
  rw [show rbM = { rbM with sp := sp, x19 := sp + 0x68c0#64 } by cases rbM; simp_all]
  refine forget_ptsTo_at (addr := sp + 0x68c0#64) (bs := List.replicate 2048 0#8) ?_
  rw [List.length_replicate, sp_uninit_split sp 0x68c0 0x200 0x600,
      sp_uninit_split sp 0x6ac0 0x200 0x400, sp_uninit_split sp 0x6cc0 0x200 0x200]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x3250) (n := 8) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x7ae0) (n := 2) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x7b01) (n := 2) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x7b22) (n := 2) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x7b43) (n := 2) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x7cf0) (n := 8) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x7e50) (n := 8) fun _ => ?_)
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x8010) (n := 8) fun _ => ?_)
  dsimp only [uninitSlots, vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine enter_enc_subAtom 5103 0x5734 0x11c e1PrfSetupBytes (hbs := encE1Prf_slice_eq) ?_; ntt768_chunk_steps to 0x11c
  refine exit_enc_subAtom 5103 0x5734 0x11c 0x5850 e1PrfSetupBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine rw_sep_at (coins_pair_sp sp 0x6090 .full hr).symm ?_
  refine forget_zero8_sp sp 0x3250 ?_; refine forget_zero8_sp sp 0x8010 ?_
  refine forget_zero8_sp sp 0x7cf0 ?_; refine forget_zero8_sp sp 0x7e50 ?_
  refine rw_sep_at (coins_msg33_sp sp 0x7ae0 4#8 hr) ?_; refine rw_sep_at (coins_msg33_sp sp 0x7b01 5#8 hr) ?_
  refine rw_sep_at (coins_msg33_sp sp 0x7b22 6#8 hr) ?_; refine rw_sep_at (coins_msg33_sp sp 0x7b43 7#8 hr) ?_
  refine rw_sep_at (slicePair_sp sp 0x70e0 (sp + 0x7ae0#64) (sp + 0x7b01#64) hm4 hm5) ?_
  refine bind_regs_at fun rb1 hrb1 => ?_
  have hsp_1 : rb1.sp = sp := by subst hrb1; rfl
  have hx0_1 : rb1.x0 = sp + 0x70e0#64 := by subst hrb1; rfl
  have hx1_1 : rb1.x1 = sp + 0x8010#64 := by subst hrb1; rfl
  have hx2_1 : rb1.x2 = 128#64 := by subst hrb1; rfl
  have hx3_1 : rb1.x3 = sp + 0x7cf0#64 := by subst hrb1; rfl
  have hx4_1 : rb1.x4 = 128#64 := by subst hrb1; rfl
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
      (StackBelow sp 1136 ∗
        ptsTo (sp + 0x70e0#64) .full (keccakSlicePairBytes (sp + 0x7ae0#64) (r ++ [4#8]).length (sp + 0x7b01#64) (r ++ [5#8]).length) ∗
        ptsTo (sp + 0x7ae0#64) .full (r ++ [4#8]) ∗ ptsTo (sp + 0x7b01#64) .full (r ++ [5#8]) ∗
        ptsToUninit (sp + 0x8010#64) 128 ∗ ptsToUninit (sp + 0x7cf0#64) 128 ∗ _))
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_call26_kyber (cap := 1136)
    (r := { offset := 0x5850, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 })
    (keccak2_136_1fSpec_frameX30 128 .full .full .full (sp + 0x7ae0#64) (sp + 0x7b01#64) (r ++ [4#8]) (r ++ [5#8]))
    (ctx_encNeon pl) (by decide +kernel) (hpl.veneer_encaps 0x5850) (BitVec.add_zero _)
    (kyberCtx_keccak2_136_1f_ok hk 128 .full .full .full (sp + 0x7ae0#64) (sp + 0x7b01#64) (r ++ [4#8]) (r ++ [5#8]))
    (hndef := rfl) (hw0 := encE1Prf_call26_word) (hsp := by rw [hsp_1]; exact hsp_al)
    (hcap := by dsimp [keccak2_136_1fSpec]; decide)
    (hpre := by
      dsimp -zeta only [keccak2_136_1fSpec]; rw [hsp_1, hx0_1, hx1_1, hx2_1, hx3_1, hx4_1]
      have hφ : (128 = 32 ∨ 128 = 128) ∧ (128#64 : BitVec 64) = 128#64 ∧ (128#64 : BitVec 64) = 128#64 ∧
          (r ++ [4#8]).length = (r ++ [5#8]).length ∧ (r ++ [4#8]).length < 2 ^ 32 ∧
          (sp + 0x7ae0#64).toNat + (r ++ [4#8]).length ≤ 2 ^ 64 ∧
          (sp + 0x7b01#64).toNat + (r ++ [5#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm4, hm5], by rw [hm4]; decide,
         by rw [hm4]; exact spF_off_bnd hsp_va 0x7ae0 33, by rw [hm5]; exact spF_off_bnd hsp_va 0x7b01 33⟩
      change _ ⊢ StackBelow sp 1136 ∗ (⌜_⌝ ∗ _) ∗ _
      rw [eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_cancel; exact Entails.refl _)
    (hcont := fun rbK1 hcsK1 => ?_)
  dsimp only [keccak2_136_1fSpec]; rw [hsp_1, hx0_1, hx1_1, hx3_1]
  have hspK1 : rbK1.sp = sp := hcsK1.sp_eq.trans hsp_1
  have hx19K1 : rbK1.x19 = sp + 0x68c0#64 := hcsK1.x19_eq.trans (by subst hrb1; rfl)
  have hx20K1 : rbK1.x20 = rb.x20 := hcsK1.x20_eq.trans (by subst hrb1; exact hx20M)
  have hx21K1 : rbK1.x21 = 33#64 := hcsK1.x21_eq.trans (by subst hrb1; rfl)
  have hx22K1 : rbK1.x22 = sp + 0x7b22#64 := hcsK1.x22_eq.trans (by subst hrb1; rfl)
  have hx23K1 : rbK1.x23 = sp + 0x7b43#64 := hcsK1.x23_eq.trans (by subst hrb1; rfl)
  have hx29K1 : rbK1.x29 = rb.x29 := hcsK1.x29_eq.trans (by subst hrb1; exact hx29M)
  rw [show rbK1 = { rbK1 with sp := sp, x19 := sp + 0x68c0#64, x21 := 33#64, x22 := sp + 0x7b22#64, x23 := sp + 0x7b43#64 } by cases rbK1; simp_all]
  refine forget_ptsTo_at (addr := sp + 0x70e0#64) (bs := keccakSlicePairBytes (sp + 0x7ae0#64) (r ++ [4#8]).length (sp + 0x7b01#64) (r ++ [5#8]).length) ?_
  rw [keccakSlicePairBytes_length, ptsToUninit_eq_uninitSlots sp 0x70e0 8 4 (by decide)]
  dsimp only [uninitSlots, Nat.reduceAdd]; simp only [AtomSep.sepConj_emp]
  refine enter_enc_subAtom 5104 0x5854 0x38 e1K2SetupBytes (hbs := encE1Prf_slice_eq) ?_; ntt768_chunk_steps to 0x38
  refine exit_enc_subAtom 5104 0x5854 0x38 0x588c e1K2SetupBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine rw_sep_at (slicePair_sp sp 0x70e0 (sp + 0x7b22#64) (sp + 0x7b43#64) hm6 hm7) ?_
  refine bind_regs_at fun rb2 hrb2 => ?_
  have hsp_2 : rb2.sp = sp := by subst hrb2; rfl
  have hx0_2 : rb2.x0 = sp + 0x70e0#64 := by subst hrb2; rfl
  have hx1_2 : rb2.x1 = sp + 0x7e50#64 := by subst hrb2; rfl
  have hx2_2 : rb2.x2 = 128#64 := by subst hrb2; rfl
  have hx3_2 : rb2.x3 = sp + 0x3250#64 := by subst hrb2; rfl
  have hx4_2 : rb2.x4 = 128#64 := by subst hrb2; rfl
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb2 ∗
      (StackBelow sp 1136 ∗
        ptsTo (sp + 0x70e0#64) .full (keccakSlicePairBytes (sp + 0x7b22#64) (r ++ [6#8]).length (sp + 0x7b43#64) (r ++ [7#8]).length) ∗
        ptsTo (sp + 0x7b22#64) .full (r ++ [6#8]) ∗ ptsTo (sp + 0x7b43#64) .full (r ++ [7#8]) ∗
        ptsToUninit (sp + 0x7e50#64) 128 ∗ ptsToUninit (sp + 0x3250#64) 128 ∗ _))
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_call26_kyber (cap := 1136)
    (r := { offset := 0x588c, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 })
    (keccak2_136_1fSpec_frameX30 128 .full .full .full (sp + 0x7b22#64) (sp + 0x7b43#64) (r ++ [6#8]) (r ++ [7#8]))
    (ctx_encNeon pl) (by decide +kernel) (hpl.veneer_encaps 0x588c) (BitVec.add_zero _)
    (kyberCtx_keccak2_136_1f_ok hk 128 .full .full .full (sp + 0x7b22#64) (sp + 0x7b43#64) (r ++ [6#8]) (r ++ [7#8]))
    (hndef := rfl) (hw0 := encE1Prf_call26_word) (hsp := by rw [hsp_2]; exact hsp_al)
    (hcap := by dsimp [keccak2_136_1fSpec]; decide)
    (hpre := by
      dsimp -zeta only [keccak2_136_1fSpec]; rw [hsp_2, hx0_2, hx1_2, hx2_2, hx3_2, hx4_2]
      have hφ : (128 = 32 ∨ 128 = 128) ∧ (128#64 : BitVec 64) = 128#64 ∧ (128#64 : BitVec 64) = 128#64 ∧
          (r ++ [6#8]).length = (r ++ [7#8]).length ∧ (r ++ [6#8]).length < 2 ^ 32 ∧
          (sp + 0x7b22#64).toNat + (r ++ [6#8]).length ≤ 2 ^ 64 ∧
          (sp + 0x7b43#64).toNat + (r ++ [7#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm6, hm7], by rw [hm6]; decide,
         by rw [hm6]; exact spF_off_bnd hsp_va 0x7b22 33, by rw [hm7]; exact spF_off_bnd hsp_va 0x7b43 33⟩
      change _ ⊢ StackBelow sp 1136 ∗ (⌜_⌝ ∗ _) ∗ _
      rw [eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_cancel; exact Entails.refl _)
    (hcont := fun rbK2 hcsK2 => ?_)
  dsimp only [keccak2_136_1fSpec]; rw [hsp_2, hx0_2, hx1_2, hx3_2]
  have hspK2 : rbK2.sp = sp := hcsK2.sp_eq.trans hsp_2
  have hx19K2 : rbK2.x19 = sp + 0x68c0#64 := hcsK2.x19_eq.trans (by subst hrb2; rfl)
  have hx20K2 : rbK2.x20 = rb.x20 := hcsK2.x20_eq.trans (by subst hrb2; exact hx20K1)
  have hx21K2 : rbK2.x21 = sp + 0x3250#64 := hcsK2.x21_eq.trans (by subst hrb2; rfl)
  have hx29K2 : rbK2.x29 = rb.x29 := hcsK2.x29_eq.trans (by subst hrb2; exact hx29K1)
  rw [show rbK2 = { rbK2 with sp := sp, x19 := sp + 0x68c0#64, x21 := sp + 0x3250#64 } by cases rbK2; simp_all]
  generalize hp4 : shake256List 128 (r ++ [4#8]) = prf4 at hp4_len ⊢
  generalize hp5 : shake256List 128 (r ++ [5#8]) = prf5 at hp5_len ⊢
  generalize hp6 : shake256List 128 (r ++ [6#8]) = prf6 at hp6_len ⊢
  generalize hp7 : shake256List 128 (r ++ [7#8]) = prf7 at hp7_len ⊢
  refine forget_ptsTo_at (addr := sp + 0x70e0#64) (bs := keccakSlicePairBytes (sp + 0x7b22#64) (r ++ [6#8]).length (sp + 0x7b43#64) (r ++ [7#8]).length) ?_
  rw [keccakSlicePairBytes_length]; refine merge_uninit_sp sp 0x70e0 32 0x1e0 0x7100 0x200 rfl rfl (by decide) ?_
  rw [ptsToUninit_eq_uninitSlots sp 0x70e0 16 32 (by decide)]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x70e0) (n := 32) fun _ => ?_)
  dsimp only [vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  rw [oct_128_ptsTo sp 0x8010 .full hp4_len, oct_128_ptsTo sp 0x7cf0 .full hp5_len,
      oct_128_ptsTo sp 0x7e50 .full hp6_len, oct_128_ptsTo sp 0x3250 .full hp7_len]
  refine enter_enc_subAtom 5105 0x5890 0x10c e1GatherBytes (hbs := encE1Prf_slice_eq) ?_; ntt768_chunk_steps to 0x10c
  refine exit_enc_subAtom 5105 0x5890 0x10c 0x599c e1GatherBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine rw_sep_at (oct_128_ptsTo sp 0x70e0 .full hp4_len).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x7160 .full hp5_len).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x71e0 .full hp6_len).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x7260 .full hp7_len).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x8010 .full hp4_len).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x7cf0 .full hp5_len).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x7e50 .full hp6_len).symm ?_
  refine rw_sep_at (oct_128_ptsTo sp 0x3250 .full hp7_len).symm ?_
  refine forget_ptsTo_at (addr := sp + 0x3250#64) (bs := prf7) ?_
  refine forget_ptsTo_at (addr := sp + 0x7ae0#64) (bs := r ++ [4#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x7b01#64) (bs := r ++ [5#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x7b22#64) (bs := r ++ [6#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x7b43#64) (bs := r ++ [7#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x7cf0#64) (bs := prf5) ?_
  refine forget_ptsTo_at (addr := sp + 0x7e50#64) (bs := prf6) ?_
  refine forget_ptsTo_at (addr := sp + 0x8010#64) (bs := prf4) ?_
  rw [hp7_len, hm4, hm5, hm6, hm7, hp5_len, hp6_len, hp4_len]
  refine merge_uninit_sp sp 0x3250 128 0x180 0x32d0 0x200 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x8010 128 0x50 0x8090 0xd0 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x7ed0 0x140 0xd0 0x8010 0x210 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x7e50 128 0x210 0x7ed0 0x290 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x7d70 0xe0 0x290 0x7e50 0x370 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x7cf0 128 0x370 0x7d70 0x3f0 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x7b64 0x18c 0x3f0 0x7cf0 0x57c rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x7b43 33 0x57c 0x7b64 0x59d rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x7b22 33 0x59d 0x7b43 0x5be rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x7b01 33 0x5be 0x7b22 0x5df rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x7ae0 33 0x5df 0x7b01 0x600 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x72e0 0x800 0x600 0x7ae0 0xe00 rfl rfl (by decide) ?_
  refine bind_regs_at fun rb3 hrb3 => ?_
  exact Reaches.mono_pre (by sep_frame)
    (hcont rb3 prf4 prf5 prf6 prf7 hp4.symm hp5.symm hp6.symm hp7.symm
      (by subst hrb3; rfl) (by subst hrb3; rfl) (by subst hrb3; rfl) (by subst hrb3; rfl)
      (by subst hrb3; exact hx20K2) (by subst hrb3; rfl) (by subst hrb3; exact hx29K2))

private theorem step_enc_e2_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (rb : MachineRegs) {sp : BitVec 64} {r : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0) (hsp_va : sp.toNat + 32992 ≤ 2 ^ 64)
    (hrb_sp : rb.sp = sp) (hr : r.length = 32)
    (hcont : ∀ (rbOut : MachineRegs) (prf8 : List (BitVec 8)),
      prf8 = shake256List 128 (r ++ [8#8]) →
      rbOut.sp = sp → rbOut.x19 = sp + 0x3250#64 → rbOut.x20 = rb.x20 → rbOut.x29 = rb.x29 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x60c0#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow sp 1136 ∗
          ptsToUninit (sp + 0x3250#64) 0x200 ∗ ptsToUninit (sp + 0x6090#64) 0x30 ∗
          ptsTo (sp + 0x70e0#64) .full prf8 ∗ ptsToUninit (sp + 0x7160#64) 0xf80 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x6044#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp 1136 ∗
        ptsToUninit (sp + 0x3250#64) 0x200 ∗ ptsTo (sp + 0x6090#64) .full r ∗
        ptsToUninit (sp + 0x60b0#64) 0x10 ∗ ptsToUninit (sp + 0x70e0#64) 0x1000 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hm8 : (r ++ [8#8]).length = 33 := by simp [hr]
  have hp8_len : (shake256List 128 (r ++ [8#8])).length = 128 := shake256List_length 128 _
  rw [show rb = { rb with sp := sp } by cases rb; simp_all,
      sp_uninit_split sp 0x3250 128 0x180, sp_uninit_split sp 0x60b0 1 15,
      sp_uninit_split sp 0x70e0 128 0xf80, ptsToUninit_eq_uninitSlots sp 0x70e0 16 8 (by decide),
      sp_uninit_split sp 0x7160 0x980 0x600, sp_uninit_split sp 0x7ae0 32 0x5e0,
      ptsToUninit_eq_uninitSlots sp 0x7ae0 8 4 (by decide), coins_pair_sp sp 0x6090 .full hr]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _) (reaches_uninitSlots16_to_vec16N (off := 0x70e0) (n := 8) fun _ => ?_)
  dsimp only [uninitSlots, vec16N, AtomSep.sepConj_emp, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine enter_enc_subAtom 5106 0x6044 0x78 e2PrfSetupBytes ?_; ntt768_chunk_steps to 0x78
  refine exit_enc_subAtom 5106 0x6044 0x78 0x60bc e2PrfSetupBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine forget_zero8_sp sp 0x70e0 ?_
  refine rw_sep_at (coins_msg33_sp sp 0x6090 8#8 hr) ?_
  refine rw_sep_at (slicePair_sp sp 0x7ae0 (sp + 0x6090#64) (sp + 0x6090#64) hm8 hm8) ?_
  refine bind_regs_at fun rb1 hrb1 => ?_
  have hsp_1 : rb1.sp = sp := by subst hrb1; rfl
  have hx0_1 : rb1.x0 = sp + 0x7ae0#64 := by subst hrb1; rfl
  have hx1_1 : rb1.x1 = sp + 0x70e0#64 := by subst hrb1; rfl
  have hx2_1 : rb1.x2 = 128#64 := by subst hrb1; rfl
  have hx3_1 : rb1.x3 = sp + 0x3250#64 := by subst hrb1; rfl
  have hx4_1 : rb1.x4 = 128#64 := by subst hrb1; rfl
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
      (StackBelow sp 1136 ∗
        ptsTo (sp + 0x7ae0#64) .full (keccakSlicePairBytes (sp + 0x6090#64) (r ++ [8#8]).length (sp + 0x6090#64) (r ++ [8#8]).length) ∗
        ptsTo (sp + 0x6090#64) .full (r ++ [8#8]) ∗
        ptsToUninit (sp + 0x70e0#64) 128 ∗ ptsToUninit (sp + 0x3250#64) 128 ∗ _))
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_call26_kyber (cap := 1136)
    (r := { offset := 0x60bc, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 })
    (keccak2_136_1fSingleSpec_frameX30 128 .full .full (sp + 0x6090#64) (r ++ [8#8]))
    (ctx_encNeon pl) (by decide +kernel) (hpl.veneer_encaps 0x60bc) (BitVec.add_zero _)
    (kyberCtx_keccak2_136_1f_single_ok hk 128 .full .full (sp + 0x6090#64) (r ++ [8#8]))
    (hndef := rfl) (hw0 := fast_call26_word) (hsp := by rw [hsp_1]; exact hsp_al)
    (hcap := by dsimp [keccak2_136_1fSingleSpec]; decide)
    (hpre := by
      dsimp -zeta only [keccak2_136_1fSingleSpec]; rw [hsp_1, hx0_1, hx1_1, hx2_1, hx3_1, hx4_1]
      have hφ : (128 = 32 ∨ 128 = 128) ∧ (128#64 : BitVec 64) = 128#64 ∧ (128#64 : BitVec 64) = 128#64 ∧
          (r ++ [8#8]).length < 2 ^ 32 ∧ (sp + 0x6090#64).toNat + (r ++ [8#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm8]; decide, by rw [hm8]; exact spF_off_bnd hsp_va 0x6090 33⟩
      change _ ⊢ StackBelow sp 1136 ∗ (⌜_⌝ ∗ _) ∗ _
      rw [eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_cancel; exact Entails.refl _)
    (hcont := fun rbK hcsK => ?_)
  dsimp only [keccak2_136_1fSingleSpec]; rw [hsp_1, hx0_1, hx1_1, hx3_1]
  have hspK : rbK.sp = sp := hcsK.sp_eq.trans hsp_1
  have hx19K : rbK.x19 = sp + 0x3250#64 := hcsK.x19_eq.trans (by subst hrb1; rfl)
  have hx20K : rbK.x20 = rb.x20 := hcsK.x20_eq.trans (by subst hrb1; rfl)
  have hx29K : rbK.x29 = rb.x29 := hcsK.x29_eq.trans (by subst hrb1; rfl)
  generalize hp8 : shake256List 128 (r ++ [8#8]) = prf8 at hp8_len ⊢
  refine forget_ptsTo_at (addr := sp + 0x3250#64) (bs := prf8) ?_
  refine forget_ptsTo_at (addr := sp + 0x7ae0#64) (bs := keccakSlicePairBytes (sp + 0x6090#64) (r ++ [8#8]).length (sp + 0x6090#64) (r ++ [8#8]).length) ?_
  refine forget_ptsTo_at (addr := sp + 0x6090#64) (bs := r ++ [8#8]) ?_
  rw [hp8_len, keccakSlicePairBytes_length, hm8]
  refine merge_uninit_sp sp 0x3250 128 0x180 0x32d0 0x200 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x6090 33 15 0x60b1 0x30 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x7ae0 32 0x5e0 0x7b00 0x600 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x7160 0x980 0x600 0x7ae0 0xf80 rfl rfl (by decide) ?_
  exact Reaches.mono_pre (by sep_frame) (hcont rbK prf8 hp8.symm hspK hx19K hx20K hx29K)

@[expose] def encUSetupAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5107 }
    align := 4
    bytes := kyber_slice_bytes%
      rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
      0x67f0 0x7c
    relocs := [
      { offset := 0x34, kind := .adrpHi21, target := .atom zetaAtom.id 0, addend := 134 },
      { offset := 0x38, kind := .addLo12, target := .atom zetaAtom.id 0, addend := 134 },
      { offset := 0x48, kind := .adrpHi21, target := .atom cst16_off2720Atom.id 0, addend := 0 },
      { offset := 0x58, kind := .adrpHi21, target := .atom cst16_off2730Atom.id 0, addend := 0 }
    ] }

private theorem encUSetupAtom_ok :
    checkSubCodeAtom kyberEncapsNeonAtom encUSetupAtom 0x67f0 = true := by decide +kernel

private theorem ptsTo_rep2048_split4 (sp : BitVec 64) :
    ptsTo (sp + 0x70e0#64) .full (List.replicate 2048 0#8) =
      (ptsTo (sp + 0x70e0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x72e0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x74e0#64) .full (List.replicate 512 0#8) ∗
       ptsTo (sp + 0x76e0#64) .full (List.replicate 512 0#8)) := by
  have h1 : (2048 : Nat) = 512 + (512 + (512 + 512)) := rfl
  rw [h1, List.replicate_add, List.replicate_add, List.replicate_add,
      ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_replicate, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]

private theorem step_enc_u_setup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl)
    (rb : MachineRegs) {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0) (hsp_va : sp.toNat + 32992 ≤ 2 ^ 64)
    (hrb_sp : rb.sp = sp) (hx0 : rb.x0 = sp + 0x70e0#64) (hx1 : rb.x1 = 0#64)
    (hx2 : rb.x2 = 0x800#64) (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hx21 : rb.x21 = sp + 0x70e0#64) (hx29 : rb.x29 = sp + 0x8120#64)
    (hcont : ∀ rbOut : MachineRegs, EncULoopInitRegs pl sp rbOut →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x686c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow sp 1136 ∗
          ptsToUninit (sp + 0x7d0#64) 0x1d0 ∗
          ptsTo (sp + 0x9a0#64) .full (leBytes64 0x800#64) ∗
          ptsToUninit (sp + 0x9a8#64) 8 ∗
          ptsTo (sp + 0x70e0#64) .full (List.replicate 512 0#8) ∗
          ptsTo (sp + 0x72e0#64) .full (List.replicate 512 0#8) ∗
          ptsTo (sp + 0x74e0#64) .full (List.replicate 512 0#8) ∗
          ptsTo (sp + 0x76e0#64) .full (List.replicate 512 0#8) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x67ec#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp 1136 ∗
        ptsToUninit (sp + 0x7d0#64) 0x80 ∗ encCbd2CstSlots sp ∗
        ptsToUninit (sp + 0x70e0#64) 0x800 ∗ R) post := by
  refine Reaches.bupd_left
    (Entails.trans (by sep_cancel; exact Entails.refl _ : _ ⊢ encCbd2CstSlots sp ∗ _)
      (Entails.trans (sepConj_mono_left _ (encCbd2CstSlots_to_uninit sp)) (AtomSep.bupd_frame_r _ _))) ?_
  have h7d0 : (ptsToUninit (sp + 0x7d0#64) 0x80 ∗ ptsToUninit (sp + 0x850#64) 0x160) =
      (ptsToUninit (sp + 0x7d0#64) 0x1d0 ∗ ptsToUninit (sp + 0x9a0#64) 8 ∗ ptsToUninit (sp + 0x9a8#64) 8) := by
    rw [← sp_uninit_split sp 0x7d0 0x80 0x160, sp_uninit_split sp 0x7d0 0x1d0 16,
        sp_uninit_split sp 0x9a0 8 8]
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
      (StackBelow sp 1136 ∗ ptsToUninit (sp + 0x70e0#64) 2048 ∗
        ((ptsToUninit (sp + 0x7d0#64) 0x80 ∗ ptsToUninit (sp + 0x850#64) 0x160) ∗ R)))
    (by sep_perm) ?_
  rw [h7d0]
  refine step_call26_kyber (cap := 1136)
    (r := { offset := 0x67ec, kind := .call26, target := .sym "memset" false, addend := 0 })
    memsetUninitSpec_frameX30 (ctx_encNeon pl) (by decide +kernel) (hpl.veneer_encaps 0x67ec) rfl
    (kyberCtx_memset_uninit_ok hpl) (hndef := rfl) (hw0 := fast_call26_word)
    (hsp := by rw [hrb_sp]; exact hsp_al) (hcap := by dsimp [memsetUninitSpec]; decide)
    (hpre := by
      dsimp -zeta only [memsetUninitSpec]; rw [hrb_sp, hx0, hx2]
      have hφ : (sp + 0x70e0#64).toNat + 2048 ≤ 2 ^ 64 := spF_off_bnd hsp_va 0x70e0 2048
      change _ ⊢ StackBelow sp 1136 ∗ (⌜(sp + 0x70e0#64).toNat + 2048 ≤ 2 ^ 64⌝ ∗ ptsToUninit (sp + 0x70e0#64) 2048) ∗ _
      rw [eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_cancel; exact Entails.refl _)
    (hcont := fun rbM hcsM => ?_)
  dsimp only [memsetUninitSpec]; rw [hrb_sp, hx0, hx1, hx2]
  refine Reaches.mono_pre
    (P' := ⌜rbM.x0 = sp + 0x70e0#64⌝ ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rbM ∗ StackBelow sp 1136 ∗
        ptsTo (sp + 0x70e0#64) .full (List.replicate 2048 0#8) ∗
        ptsToUninit (sp + 0x7d0#64) 0x1d0 ∗ ptsToUninit (sp + 0x9a0#64) 8 ∗
        ptsToUninit (sp + 0x9a8#64) 8 ∗ R))
    (by sep_perm) (Reaches.pure_left fun _ => ?_)
  have hspM : rbM.sp = sp := hcsM.sp_eq.trans hrb_sp
  have hx20M : rbM.x20 = pl.atomAddr zetaAtom.id := hcsM.x20_eq.trans hx20
  have hx21M : rbM.x21 = sp + 0x70e0#64 := hcsM.x21_eq.trans hx21
  have hx29M : rbM.x29 = sp + 0x8120#64 := hcsM.x29_eq.trans hx29
  rw [ptsTo_rep2048_split4 sp]
  let plSub := shiftAtomPl pl kyberEncapsNeonAtom.id encUSetupAtom.id 0x67f0
  have hpers : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded encUSetupAtom plSub ∗ Kyber1024LoadedCtx pl :=
    AtomSep.extract_pers ((ctx_encNeon pl).trans (codeAtomLoaded_subAtom encUSetupAtom_ok))
  have hpc_in : pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 0x67f0 =
      plSub.atomAddr encUSetupAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded encUSetupAtom plSub ∗ regsOwn rbM ∗ ptsToUninit (sp + 0x9a0#64) 8 ∗
      (Kyber1024LoadedCtx pl ∗ StackBelow sp 1136 ∗ ptsToUninit (sp + 0x7d0#64) 0x1d0 ∗
        ptsToUninit (sp + 0x9a8#64) 8 ∗
        ptsTo (sp + 0x70e0#64) .full (List.replicate 512 0#8) ∗
        ptsTo (sp + 0x72e0#64) .full (List.replicate 512 0#8) ∗
        ptsTo (sp + 0x74e0#64) .full (List.replicate 512 0#8) ∗
        ptsTo (sp + 0x76e0#64) .full (List.replicate 512 0#8) ∗ R))
    (Entails.trans (sepConj_mono_left _ hpers) (by sep_perm)) ?_
  subst hspM
  mlkem_chunk_steps (maxChunks := 4) to 0x7c
  refine bind_regs_code fun rbOut hrbOut => ?_
  have hz_ne : plSub.atomAddr zetaAtom.id = pl.atomAddr zetaAtom.id :=
    shiftAtomPl_atomAddr_ne pl kyberEncapsNeonAtom.id encUSetupAtom.id zetaAtom.id 0x67f0
  have h720_ne : plSub.atomAddr cst16_off2720Atom.id = pl.atomAddr cst16_off2720Atom.id :=
    shiftAtomPl_atomAddr_ne pl kyberEncapsNeonAtom.id encUSetupAtom.id cst16_off2720Atom.id 0x67f0
  have h730_ne : plSub.atomAddr cst16_off2730Atom.id = pl.atomAddr cst16_off2730Atom.id :=
    shiftAtomPl_atomAddr_ne pl kyberEncapsNeonAtom.id encUSetupAtom.id cst16_off2730Atom.id 0x67f0
  have hpc_out : plSub.atomAddr encUSetupAtom.id + 0x7c#64 =
      pl.atomAddr kyberEncapsNeonAtom.id + 0x686c#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]
    exact AtomSep.atomAddr_add_off_add (pl.atomAddr kyberEncapsNeonAtom.id) 0x67f0 0x7c
  rw [hpc_out]
  have hregs : EncULoopInitRegs pl rbM.sp rbOut := by
    rw [hrbOut]
    refine ⟨rfl, ?_, rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx20M, hx21M,
      rfl, rfl, hx21M, rfl, rfl, hx29M, ?_, rfl, ?_, ?_⟩
    · simp [h720_ne]
    · simp [h730_ne]
    · dsimp only; rw [hx21M, BitVec.add_assoc]; rfl
    · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hz_ne]
    · dsimp only; decide
    · dsimp only; decide
  refine Reaches.mono_pre ?_ (hcont rbOut hregs)
  refine Entails.trans (AtomSep.sepConj_elim_right (CodeAtomLoaded encUSetupAtom plSub) _) ?_
  sep_perm

/-! ## 3. Composed Boundary E3 -> Boundary E4 Theorem (`+0x5718 .. +0x686c`) -/

section Compose

attribute [local irreducible]
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
  Kyber1024LoadedCtx encCbd2CstSlots polyVecSlots
  shake256List samplePolyCbd2 neonCbd2Poly16

/-- Steps `kyberEncapsNeonAtom` `+0x5718 .. +0x686c` (`e1[0..3]` PRF + `cbd2`, `e2` PRF + `cbd2` +
    spill, `u[0..3]` accumulator `memset`, and `u`-loop register/stack setup). -/
theorem step_encaps_cbd_e {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (rb : MachineRegs) {spF : BitVec 64} {r : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_va : spF.toNat + 32992 ≤ 2 ^ 64)
    (hrb_sp : rb.sp = spF) (hx20 : rb.x20 = pl.atomAddr zetaAtom.id)
    (hx29 : rb.x29 = spF + 0x8120#64) (hr : r.length = 32)
    (hcont : ∀ (rbOut : MachineRegs) (e1_0 e1_1 e1_2 e1_3 e2 : Poly16),
      EncULoopInitRegs pl spF rbOut →
      PolyBounded16 2 e1_0 ∧ PolyBounded16 2 e1_1 ∧ PolyBounded16 2 e1_2 ∧
        PolyBounded16 2 e1_3 ∧ PolyBounded16 2 e2 →
      PolyRepresents e1_0 (samplePolyCbd2 (shake256List 128 (r ++ [4#8]))) ∧
      PolyRepresents e1_1 (samplePolyCbd2 (shake256List 128 (r ++ [5#8]))) ∧
      PolyRepresents e1_2 (samplePolyCbd2 (shake256List 128 (r ++ [6#8]))) ∧
      PolyRepresents e1_3 (samplePolyCbd2 (shake256List 128 (r ++ [7#8]))) ∧
      PolyRepresents e2 (samplePolyCbd2 (shake256List 128 (r ++ [8#8]))) →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x686c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow spF 1136 ∗
          polyVecSlots (spF + 0x5d0#64) .full e2 ∗
          ptsToUninit (spF + 0x7d0#64) 0x1d0 ∗
          ptsTo (spF + 0x9a0#64) .full (leBytes64 0x800#64) ∗
          ptsToUninit (spF + 0x9a8#64) 8 ∗
          ptsToUninit (spF + 0x3250#64) 0x200 ∗
          ptsToUninit (spF + 0x6090#64) 0x30 ∗
          polyVecSlots (spF + 0x68c0#64) .full e1_0 ∗
          polyVecSlots (spF + 0x6ac0#64) .full e1_1 ∗
          polyVecSlots (spF + 0x6cc0#64) .full e1_2 ∗
          polyVecSlots (spF + 0x6ec0#64) .full e1_3 ∗
          ptsToUninit (spF + 0x70c0#64) 0x20 ∗
          ptsTo (spF + 0x70e0#64) .full (List.replicate 512 0#8) ∗
          ptsTo (spF + 0x72e0#64) .full (List.replicate 512 0#8) ∗
          ptsTo (spF + 0x74e0#64) .full (List.replicate 512 0#8) ∗
          ptsTo (spF + 0x76e0#64) .full (List.replicate 512 0#8) ∗
          ptsToUninit (spF + 0x78e0#64) 0x800 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x5718#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsToUninit (spF + 0x5d0#64) 0x280 ∗ encCbd2CstSlots spF ∗
        ptsToUninit (spF + 0x3250#64) 0x200 ∗
        ptsTo (spF + 0x6090#64) .full r ∗ ptsToUninit (spF + 0x60b0#64) 0x10 ∗
        ptsToUninit (spF + 0x68c0#64) 0x1820 ∗ R) post := by
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_e1_prf hpl hk rb hsp_al hsp_va hrb_sp hr
      fun rb1 prf4 prf5 prf6 prf7 hp4 hp5 hp6 hp7 hsp1 hx8_1 hx9_1 hx19_1 hx20_1 hx21_1 hx29_1 => ?_)
  have hp4_l : prf4.length = 128 := hp4 ▸ shake256List_length 128 _
  have hp5_l : prf5.length = 128 := hp5 ▸ shake256List_length 128 _
  have hp6_l : prf6.length = 128 := hp6 ▸ shake256List_length 128 _
  have hp7_l : prf7.length = 128 := hp7 ▸ shake256List_length 128 _
  have hdup1 : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl ∗ Kyber1024LoadedCtx pl :=
    AtomSep.extract_pers (ctx_encNeon pl)
  rw [sp_uninit_split spF 0x5d0 0xf0 0x190]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hdup1) (by sep_cancel; exact Entails.refl _))
    (step_enc_e1_cbd2_loop rb1 hsp_al hsp1 hx8_1 hx9_1 hx19_1 hx21_1 hp4_l hp5_l hp6_l hp7_l
      fun rb2 hb4 hr4 hb5 hr5 hb6 hr6 hb7 hr7 => ?_)
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (CodeAtomLoaded kyberEncapsNeonAtom pl) _) ?_
  refine forget_ptsTo_at (addr := spF + 0x70e0#64) (bs := prf4) ?_
  refine forget_ptsTo_at (addr := spF + 0x7160#64) (bs := prf5) ?_
  refine forget_ptsTo_at (addr := spF + 0x71e0#64) (bs := prf6) ?_
  refine forget_ptsTo_at (addr := spF + 0x7260#64) (bs := prf7) ?_
  rw [hp4_l, hp5_l, hp6_l, hp7_l]
  refine merge_uninit_sp spF 0x5d0 0xf0 0x190 0x6c0 0x280 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x7260 128 0xe00 0x72e0 0xe80 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x71e0 128 0xe80 0x7260 0xf00 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x7160 128 0xf00 0x71e0 0xf80 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x70e0 128 0xf80 0x7160 0x1000 rfl rfl (by decide) ?_
  let rb2' : MachineRegs := { rb1 with
    x8 := 4#64, x9 := spF + 0x72e0#64, x10 := 4#64, x11 := spF + 0x6ec0#64,
    x12 := spF + 0x72e0#64, x13 := spF + 0x3350#64, x14 := spF + 0x7f0#64,
    pstate := rb2.pstate, fpsr := rb2.fpsr, simd := rb2.simd }
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_e2_prf hpl hk rb2' hsp_al hsp_va hsp1 hr fun rb3 prf8 hp8 hsp3 hx19_3 hx20_3 hx29_3 => ?_)
  have hp8_l : prf8.length = 128 := hp8 ▸ shake256List_length 128 _
  rw [sp_uninit_split spF 0x7160 0xeb0 0xd0]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  rw [sp_uninit_split spF 0x8010 0x80 0x50]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre
    (Entails.trans (sepConj_mono_left _ hdup1) (by sep_cancel; exact Entails.refl _))
    (step_enc_e2_cbd2_and_spill rb3 hsp_al hsp3 hx19_3 hp8_l
      fun rb4 hb8 hr8 hsp4 hx0_4 hx1_4 hx2_4 hx20_4 hx21_4 hx29_4 => ?_)
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (CodeAtomLoaded kyberEncapsNeonAtom pl) _) ?_
  refine forget_ptsTo_at (addr := spF + 0x70e0#64) (bs := prf8) ?_
  refine forget_ptsTo_at (addr := spF + 0x8010#64) (bs := prf8) ?_
  rw [hp8_l]
  refine merge_uninit_sp spF 0x8010 128 0x50 0x8090 0xd0 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x7160 0xeb0 0xd0 0x8010 0xf80 rfl rfl (by decide) ?_
  refine merge_uninit_sp spF 0x70e0 128 0xf80 0x7160 0x1000 rfl rfl (by decide) ?_
  rw [sp_uninit_split spF 0x70e0 0x800 0x800]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.refl _)
    (step_enc_u_setup hpl rb4 hsp_al hsp_va hsp4 hx0_4 hx1_4 hx2_4
      (hx20_4.trans (hx20_3.trans (hx20_1.trans hx20))) hx21_4
      (hx29_4.trans (hx29_3.trans (hx29_1.trans hx29))) fun rbOut hregs => ?_)
  have hr4' : PolyRepresents (neonCbd2Poly16 prf4) (samplePolyCbd2 (shake256List 128 (r ++ [4#8]))) :=
    hp4 ▸ hr4
  have hr5' : PolyRepresents (neonCbd2Poly16 prf5) (samplePolyCbd2 (shake256List 128 (r ++ [5#8]))) :=
    hp5 ▸ hr5
  have hr6' : PolyRepresents (neonCbd2Poly16 prf6) (samplePolyCbd2 (shake256List 128 (r ++ [6#8]))) :=
    hp6 ▸ hr6
  have hr7' : PolyRepresents (neonCbd2Poly16 prf7) (samplePolyCbd2 (shake256List 128 (r ++ [7#8]))) :=
    hp7 ▸ hr7
  have hr8' : PolyRepresents (neonCbd2Poly16 prf8) (samplePolyCbd2 (shake256List 128 (r ++ [8#8]))) :=
    hp8 ▸ hr8
  exact Reaches.mono_pre (by sep_perm)
    (hcont rbOut _ _ _ _ _ hregs ⟨hb4, hb5, hb6, hb7, hb8⟩ ⟨hr4', hr5', hr6', hr7', hr8'⟩)

end Compose

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdE
