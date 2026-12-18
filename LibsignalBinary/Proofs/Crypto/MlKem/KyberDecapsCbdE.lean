/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memset
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768SubReloc
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep

/-!
# `e1` & `e2` PRF + `cbd2` + `u'`-Loop Setup (`+0x9074 .. +0xa1dc`) for `neon::kyber_decapsulate` (`KyberDecapsCbdE`)

Proves `step_decaps_cbd_e` from **Boundary D3 (`+0x9074`)** to **Boundary D4 (`+0xa1dc`)** in
`neon::kyber_decapsulate`:
1. `memset(spF + 0x6f50, 0, 0x800)` + `SHAKE-256_128(r' || [4..7])` + 4-iteration `e1[0..3]` `cbd2`
2. `SHAKE-256_128(r' || [8])` + `e2` `cbd2` + `kyberE2SpillRegion` spill (`[0x640..0x860)`)
3. `memset(spF + 0x7770, 0, 0x800)` + `DecapsULoopInitRegs` setup for `kyber_decaps_dot_u_ok`
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 300000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE

open Arm64 (leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk CalleeSavedPreserved Entails MachineRegs Reaches SepProp StackBelow
  ptsTo ptsTo_append ptsToUninit regsOwn)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement TargetRef relocSiteAt
  step_atom_call26_frameX30)
open CryptoGames.MLKEM (Poly16)
open VerifiedLibraries.MuslRust (memsetUninitSpec memsetUninitSpec_frameX30)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccakSlicePairBytes_length
  keccak2_136_1fSpec keccak2_136_1fSpec_frameX30
  keccak2_136_1fSingleSpec keccak2_136_1fSingleSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len zetaAtom
  uninitSlots ptsToUninit_eq_uninitSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (
  poly16Bytes polyVecSlots ptsTo_poly16Bytes_eq_polyVecSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (vec32ToBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge1 (
  shiftAtomPl shiftAtomPl_atomAddr_self shiftAtomPl_atomAddr_ne
  checkSubCodeAtom codeAtomLoaded_subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (
  sp_uninit_split coins_pair_sp coins_msg33_sp slicePair_sp oct_128_ptsTo
  forget_ptsTo_at forget_zero8_sp k136_1f_target_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  decapsNeonCallOffs Kyber1024Placement Kyber1024LoadedCtx
  kyberCtx_memset_uninit_ok kyberCtx_keccak2_136_1f_ok kyberCtx_keccak2_136_1f_single_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0 (
  kyberCbd2CstSlots kyberE2SpillRegion step_kyber_e1_cbd2_loop step_kyber_e2_cbd2_and_spill)

/-! ## 1. Boundary D4 (`+0xa1dc`) Register Invariant & Sub-Atom / Call Helpers -/

/-- Exact GPR and SIMD state established at `+0xa1dc` (entry to `kyber_decaps_dot_u_ok` iter `0`). -/
@[expose] def DecapsULoopInitRegs (pl : LinkPlacement) (spF : BitVec 64) (rb : MachineRegs) : Prop :=
  rb.sp = spF ∧ rb.x29 = spF + 0x8830#64 ∧
  rb.x0 = 0x4ebf#64 ∧ rb.x1 = 0#64 ∧ rb.x2 = spF + 0x10c0#64 ∧
  rb.x5 = pl.atomAddr zetaAtom.id + 134#64 ∧
  rb.x8 = 0x800#64 ∧ rb.x9 = spF + 0x10c0#64 ∧ rb.x10 = spF + 0x7780#64 ∧
  rb.x11 = spF + 0x6f60#64 ∧ rb.x12 = 1#64 ∧ rb.x13 = 0x10#64 ∧
  rb.x14 = spF + 0x6750#64 ∧ rb.x16 = 0xf301#64 ∧ rb.x17 = 0x0d01#64 ∧
  rb.x18 = spF + 0x38e0#64 ∧ rb.x19 = spF + 0x30c0#64 ∧ rb.x20 = spF + 0x7770#64 ∧
  rb.x25 = 0xfd0a#64 ∧ rb.x26 = 0x7b0a#64 ∧ rb.x27 = 0x05a1#64 ∧ rb.x28 = 0xd8a1#64 ∧
  rb.x30 = spF + 0x7770#64 ∧
  rb.simd.v0 = 0#128 ∧ rb.simd.v11 = dup8x16 1024#16 ∧
  rb.simd.v22 = 0x01000100050405040302030207060706#128 ∧ rb.simd.v23 = dup8x16 0xf2ff#16

theorem spF_off_bnd {spF : BitVec 64} (hsp_bnd : spF.toNat + 34800 ≤ 2 ^ 64)
    (off len : Nat) (h : off + len ≤ 34800 := by decide) (hoff : off < 34800 := by decide) :
    (spF + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hp64 : 2 ^ 64 = 18446744073709551616 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show spF.toNat + off < 2 ^ 64 by omega)]; omega

theorem vec32ToBytes_eq_poly16Bytes (p : Poly16) :
    vec32ToBytes (PolyVec128 p) = poly16Bytes p := by
  have hfr : List.finRange 32 =
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
       16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by decide
  dsimp only [vec32ToBytes, poly16Bytes, Ntt1024InvBase.polyPairBytes]
  rw [hfr]
  dsimp only [List.map, List.flatten, Fin.ofNat, Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod]
  simp only [List.append_eq, List.append_assoc, List.append_nil]; rfl

theorem ptsTo_vec32ToBytes_eq_polyVecSlots (base : BitVec 64) (p : Poly16) :
    ptsTo base .full (vec32ToBytes (PolyVec128 p)) = polyVecSlots base .full p := by
  rw [vec32ToBytes_eq_poly16Bytes, ptsTo_poly16Bytes_eq_polyVecSlots]

private theorem replicate_2048_split4 (spF : BitVec 64) :
    ptsTo (spF + 0x7770#64) .full (List.replicate 2048 0#8) =
      (ptsTo (spF + 0x7770#64) .full (List.replicate 512 0#8) ∗
       ptsTo (spF + 0x7970#64) .full (List.replicate 512 0#8) ∗
       ptsTo (spF + 0x7b70#64) .full (List.replicate 512 0#8) ∗
       ptsTo (spF + 0x7d70#64) .full (List.replicate 512 0#8)) := by
  have hr (a b : Nat) : List.replicate (a + b) (0#8) = List.replicate a 0#8 ++ List.replicate b 0#8 :=
    List.replicate_add a b 0#8
  have h512 : (List.replicate 512 (0#8)).length = 512 := List.length_replicate
  rw [show (2048 : Nat) = 512 + (512 + (512 + 512)) from rfl, hr 512 _, hr 512 _, hr 512 512]
  generalize List.replicate 512 (0#8) = z at h512 ⊢
  rw [ptsTo_append (by simp [h512]), ptsTo_append (by simp [h512]), ptsTo_append (by simp [h512]),
      h512]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bind_regs_head {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = r → Reaches onExit pc (regsOwn rb' ∗ Rest) post) :
    Reaches onExit pc (regsOwn r ∗ Rest) post := h r rfl

private theorem rw_sep_norm {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (heq : A = B) (hcont : Reaches onExit pc (B ∗ R) post)
    (hp : P ⊢ A ∗ R := by dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_frame; exact .rfl) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (hp.trans (by rw [heq]; exact .rfl)) hcont

private theorem ctx_decapsNeon (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl := by
  dsimp only [Kyber1024LoadedCtx]; sep_cancel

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

private def cbdEWin : List (BitVec 8) := slice_atom_bytes% kyberDecapsNeonAtom 0x9074 0x1168
private theorem cbdEWin_eq :
    cbdEWin = (kyberDecapsNeonAtom.bytes.drop 0x9074).take 0x1168 :=
  fast_slice_eq rfl rfl

private theorem cbdE_slice_eq {start sub len : Nat} {bs : List (BitVec 8)}
    (hstart : 0x9074 + sub = start) (hbnd : sub + len ≤ 0x1168)
    (hbs : bs = (cbdEWin.drop sub).take len) :
    bs = (kyberDecapsNeonAtom.bytes.drop start).take len := by
  subst hstart; rw [hbs, cbdEWin_eq, List.drop_take, List.drop_drop, List.take_take,
    Nat.min_eq_left (by omega)]

private theorem cbdE_word32_eq {off : Nat} (hbnd : off - 0x9074 + 4 ≤ 0x1168) (hge : 0x9074 ≤ off) :
    word32OfBytesLE kyberDecapsNeonAtom.bytes off = word32OfBytesLE cbdEWin (off - 0x9074) := by
  have htake := cbdE_slice_eq (start := off) (sub := off - 0x9074) (by omega) hbnd
    (bs := (cbdEWin.drop (off - 0x9074)).take 4) rfl
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      word32OfBytesLE xs k = word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw kyberDecapsNeonAtom.bytes off, ← htake, ← hw cbdEWin (off - 0x9074)]

private theorem enter_cbdE_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len : Nat) (bs : List (BitVec 8)) {P : SepProp} {post : BitVec 64 → SepProp}
    (hsub : Reaches onExit
      ((shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)) ∗ P) post)
    (hctx : P ⊢ Kyber1024LoadedCtx pl ∗ P := by (conv_lhs => rw [AtomSep.pers_dup (Kyber1024LoadedCtx pl)]); sep_perm)
    (hge : 0x9074 ≤ start := by decide) (hbnd : start - 0x9074 + len ≤ 0x1168 := by decide)
    (hbs : bs = (cbdEWin.drop (start - 0x9074)).take len := by exact fast_slice_eq rfl rfl)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (hrel : kyberDecapsNeonAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide +kernel) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start) P post := by
  have htot : start + len ≤ kyberDecapsNeonAtom.bytes.length := by
    rw [kyberDecapsNeonAtom_bytes_len]; omega
  have hsub' : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)) :=
    codeAtomLoaded_subslice_noRelocs (cbdE_slice_eq (by omega) hbnd hbs) hlen4 hstart4
      (by decide) htot hrel
  exact Reaches.mono_pre (hctx.trans (AtomSep.sepConj_mono_left P ((ctx_decapsNeon pl).trans hsub'))) hsub

private theorem exit_cbdE_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len endOff : Nat) (bs : List (BitVec 8)) {R : SepProp} {post : BitVec 64 → SepProp}
    (hend : start + len = endOff := by rfl)
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 endOff) R post) :
    Reaches onExit
      ((shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + BitVec.ofNat 64 len)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)) ∗ R) post := by
  have hpc :
      (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + BitVec.ofNat 64 len =
      pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 endOff := by
    change (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, hend]
  rw [hpc]; exact Reaches.mono_pre (AtomSep.sepConj_elim_right _ _) hcont

private theorem step_cbdE_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl)
    (off : Nat) (tgt : TargetRef) {rb : MachineRegs} {cap : Nat} {spec : AbiSpec}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30) (hsp : rb.sp.toNat % 16 = 0) (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit (pl.targetBase tgt) (Kyber1024LoadedCtx pl) spec)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 (off + 4))
        (Kyber1024LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗ spec.post rb rb' ∗ R) post)
    (hmem : off ∈ decapsNeonCallOffs := by decide +kernel)
    (hrel : relocSiteAt kyberDecapsNeonAtom.relocs off =
      some { offset := off, kind := .call26, target := tgt, addend := 0 } := by decide +kernel)
    (hndef : pl.isUndefWeakTarget tgt = false := by rfl)
    (hge : 0x9074 ≤ off := by decide) (hbnd : off - 0x9074 + 4 ≤ 0x1168 := by decide)
    (hw : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off - 0x9074) cbdEWin) &&& 0xfc000000#32 = 0x94000000#32 := by rfl)
    (hpre : P ⊢ Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R := by sep_frame; exact .rfl) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 off) P post := by
  have hw0 : word32OfBytesLE kyberDecapsNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
    rw [cbdE_word32_eq hbnd hge, ← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
    exact hw
  have hven := hpl.veneer_decaps off hmem
  rw [← LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven] at hok
  refine Reaches.mono_pre hpre (step_atom_call26_frameX30 hx30 (ctx_decapsNeon pl)
    hrel rfl rfl hndef hw0 (by decide) hsp hcap hok fun rb' hcs => ?_)
  rw [show (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 off) + 4#64 =
      pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 (off + 4) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  exact hcont rb' hcs

/-! ## 2. Straight-Line Slices (`+0x9074 .. +0xa1dc`) -/

private def segMemset1Bytes : List (BitVec 8) := slice_atom_bytes% kyberDecapsNeonAtom 0x9074 0x0018
private def segPrf47SetupBytes : List (BitVec 8) := slice_atom_bytes% kyberDecapsNeonAtom 0x9090 0x011c
private def segPrf67SetupBytes : List (BitVec 8) := slice_atom_bytes% kyberDecapsNeonAtom 0x91b0 0x0038
private def segPrf47GatherBytes : List (BitVec 8) := slice_atom_bytes% kyberDecapsNeonAtom 0x91ec 0x010c
private def segPrf8SetupBytes : List (BitVec 8) := slice_atom_bytes% kyberDecapsNeonAtom 0x99a0 0x0088
private def decUSetupAtom : CodeAtom :=
  { id := { unit := "mlkem_kyber1024_seg", idx := 5608 }
    align := 4
    bytes := kyber_slice_bytes% kyberDecapsNeonAtom 0xa15c 0x0080
    relocs := [
      { offset := 0x3c, kind := .adrpHi21, target := .atom zetaAtom.id 0, addend := 134 },
      { offset := 0x40, kind := .addLo12, target := .atom zetaAtom.id 0, addend := 134 }
    ] }

private theorem decUSetupAtom_ok :
    checkSubCodeAtom kyberDecapsNeonAtom decUSetupAtom 0xa15c = true := by decide +kernel

private theorem step_uLoopSetup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {spF : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0)
    (hrb_sp : rb.sp = spF) (hrb_x29 : rb.x29 = spF + 0x8830#64) (hrb_x20 : rb.x20 = spF + 0x7770#64)
    (hcont : ∀ rb1 : MachineRegs, DecapsULoopInitRegs pl spF rb1 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa1dc#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa15c#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗ R) post := by
  let plSub := shiftAtomPl pl kyberDecapsNeonAtom.id decUSetupAtom.id 0xa15c
  have hpers : Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded decUSetupAtom plSub ∗ Kyber1024LoadedCtx pl :=
    AtomSep.extract_pers ((ctx_decapsNeon pl).trans (codeAtomLoaded_subAtom decUSetupAtom_ok))
  have hpc_in : pl.atomAddr kyberDecapsNeonAtom.id + 0xa15c#64 =
      plSub.atomAddr decUSetupAtom.id + 0#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_zero]
  rw [hpc_in]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded decUSetupAtom plSub ∗ regsOwn rb ∗
      ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
      (Kyber1024LoadedCtx pl ∗ R))
    (Entails.trans (AtomSep.sepConj_mono_left _ hpers) (by sep_perm)) ?_
  subst hrb_sp
  mlkem_chunk_steps (maxChunks := 4) to 0x80
  refine bind_regs_code fun rb1 hrb1 => ?_
  have hz_ne : plSub.atomAddr zetaAtom.id = pl.atomAddr zetaAtom.id :=
    shiftAtomPl_atomAddr_ne pl kyberDecapsNeonAtom.id decUSetupAtom.id zetaAtom.id 0xa15c
  have hpc_out : plSub.atomAddr decUSetupAtom.id + 0x80#64 =
      pl.atomAddr kyberDecapsNeonAtom.id + 0xa1dc#64 := by
    dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self]
    exact AtomSep.atomAddr_add_off_add (pl.atomAddr kyberDecapsNeonAtom.id) 0xa15c 0x80
  rw [hpc_out]
  have hinit : DecapsULoopInitRegs pl rb.sp rb1 := by
    rw [hrb1]
    refine ⟨rfl, hrb_x29, rfl, rfl, rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, hrb_x20, rfl, rfl, rfl, rfl, hrb_x20, rfl, ?_, rfl, ?_⟩
    · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hz_ne]
    · rw [hrb_x20, BitVec.add_assoc]; rfl
    · dsimp only; decide
    · dsimp only; decide
  refine Reaches.mono_pre ?_ (hcont rb1 hinit)
  exact Entails.trans (AtomSep.sepConj_elim_right _ _) (by sep_perm)

/-! ## 3.PRF `4..7` Setup + Gather (`+0x9074 .. +0x92f8`) & Composed `step_decaps_cbd_e` (`+0x9074 .. +0xa1dc`) -/

private theorem split_prf47_8170 (sp : BitVec 64) :
    ptsToUninit (sp + 0x8170#64) 0x3f0 =
      (ptsToUninit (sp + 0x8170#64) 16 ∗ ptsToUninit (sp + 0x8180#64) 16 ∗ ptsToUninit (sp + 0x8190#64) 1 ∗
       ptsToUninit (sp + 0x8191#64) 16 ∗ ptsToUninit (sp + 0x81a1#64) 16 ∗ ptsToUninit (sp + 0x81b1#64) 1 ∗
       ptsToUninit (sp + 0x81b2#64) 16 ∗ ptsToUninit (sp + 0x81c2#64) 16 ∗ ptsToUninit (sp + 0x81d2#64) 1 ∗
       ptsToUninit (sp + 0x81d3#64) 16 ∗ ptsToUninit (sp + 0x81e3#64) 16 ∗ ptsToUninit (sp + 0x81f3#64) 1 ∗
       ptsToUninit (sp + 0x81f4#64) 0x18c ∗ uninitSlots sp 0x8380 16 8 ∗
       ptsToUninit (sp + 0x8400#64) 0xe0 ∗ uninitSlots sp 0x84e0 16 8) := by
  rw [sp_uninit_split sp 0x8170 16 0x3e0, sp_uninit_split sp 0x8180 16 0x3d0,
      sp_uninit_split sp 0x8190 1 0x3cf, sp_uninit_split sp 0x8191 16 0x3bf,
      sp_uninit_split sp 0x81a1 16 0x3af, sp_uninit_split sp 0x81b1 1 0x3ae,
      sp_uninit_split sp 0x81b2 16 0x39e, sp_uninit_split sp 0x81c2 16 0x38e,
      sp_uninit_split sp 0x81d2 1 0x38d, sp_uninit_split sp 0x81d3 16 0x37d,
      sp_uninit_split sp 0x81e3 16 0x36d, sp_uninit_split sp 0x81f3 1 0x36c,
      sp_uninit_split sp 0x81f4 0x18c 0x1e0, sp_uninit_split sp 0x8380 128 0x160,
      ptsToUninit_eq_uninitSlots sp 0x8380 16 8 (by decide),
      sp_uninit_split sp 0x8400 0xe0 128,
      ptsToUninit_eq_uninitSlots sp 0x84e0 16 8 (by decide)]

attribute [local irreducible] PolyVec128 Kyber1024LoadedCtx kyberCbd2CstSlots
  kyberE2SpillRegion polyVecSlots neonCbd2Poly16 samplePolyCbd2 shake256List

private theorem step_decaps_e1_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (rb : MachineRegs) {spF : BitVec 64} {r' : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 34800 ≤ 2 ^ 64) (hr' : r'.length = 32)
    (hrb_sp : rb.sp = spF) (hrb_x29 : rb.x29 = spF + 0x8830#64)
    (hcont : ∀ (rb3 : MachineRegs) (prf4 prf5 prf6 prf7 : List (BitVec 8)),
      prf4 = shake256List 128 (r' ++ [4#8]) → prf5 = shake256List 128 (r' ++ [5#8]) →
      prf6 = shake256List 128 (r' ++ [6#8]) → prf7 = shake256List 128 (r' ++ [7#8]) →
      rb3.sp = spF → rb3.x8 = 0#64 → rb3.x9 = spF + 0x7770#64 →
      rb3.x19 = spF + 0x6f50#64 → rb3.x20 = spF + 0x38e0#64 → rb3.x29 = spF + 0x8830#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x92f8#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rb3 ∗ StackBelow spF 1136 ∗
          ptsToUninit (spF + 0x38e0#64) 0x200 ∗ ptsTo (spF + 0x6720#64) .full r' ∗
          ptsToUninit (spF + 0x6f50#64) 0x200 ∗ ptsToUninit (spF + 0x7150#64) 0x200 ∗
          ptsToUninit (spF + 0x7350#64) 0x200 ∗ ptsToUninit (spF + 0x7550#64) 0x200 ∗
          ptsTo (spF + 0x7770#64) .full prf4 ∗ ptsTo (spF + 0x77f0#64) .full prf5 ∗
          ptsTo (spF + 0x7870#64) .full prf6 ∗ ptsTo (spF + 0x78f0#64) .full prf7 ∗
          ptsToUninit (spF + 0x8170#64) 0x3f0 ∗ ptsToUninit (spF + 0x8720#64) 0x80 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9074#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsToUninit (spF + 0x38e0#64) 0x200 ∗ ptsTo (spF + 0x6720#64) .full r' ∗
        ptsToUninit (spF + 0x6f50#64) 0x800 ∗ ptsToUninit (spF + 0x7770#64) 0x200 ∗
        ptsToUninit (spF + 0x8170#64) 0x3f0 ∗ ptsToUninit (spF + 0x8720#64) 0x80 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hp4_len : (shake256List 128 (r' ++ [4#8])).length = 128 := shake256List_length 128 _
  have hp5_len : (shake256List 128 (r' ++ [5#8])).length = 128 := shake256List_length 128 _
  have hp6_len : (shake256List 128 (r' ++ [6#8])).length = 128 := shake256List_length 128 _
  have hp7_len : (shake256List 128 (r' ++ [7#8])).length = 128 := shake256List_length 128 _
  have hm4 : (r' ++ [4#8]).length = 33 := by simp [hr']
  have hm5 : (r' ++ [5#8]).length = 33 := by simp [hr']
  have hm6 : (r' ++ [6#8]).length = 33 := by simp [hr']
  have hm7 : (r' ++ [7#8]).length = 33 := by simp [hr']
  have hb_6f50 := spF_off_bnd hsp_bnd 0x6f50 0x800
  have hb_8170 := spF_off_bnd hsp_bnd 0x8170 33
  have hb_8191 := spF_off_bnd hsp_bnd 0x8191 33
  have hb_81b2 := spF_off_bnd hsp_bnd 0x81b2 33
  have hb_81d3 := spF_off_bnd hsp_bnd 0x81d3 33
  rw [show rb = { rb with sp := spF, x29 := spF + 0x8830#64 } by cases rb; simp_all]
  refine enter_cbdE_subAtom 5603 0x9074 0x0018 segMemset1Bytes ?_
  ntt768_chunk_steps to 0x0018
  refine exit_cbdE_subAtom 5603 0x9074 0x0018 0x908c segMemset1Bytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_head fun rb0 hrb0 => ?_
  have hsp0 : rb0.sp = spF := by subst hrb0; rfl
  have hx0_0 : rb0.x0 = spF + 0x6f50#64 := by subst hrb0; rfl
  have hx1_0 : rb0.x1 = 0#64 := by subst hrb0; rfl
  have hx2_0 : rb0.x2 = 0x800#64 := by subst hrb0; rfl
  refine step_cbdE_call hpl 0x908c (.sym "memset" false) (rb := rb0) (cap := 1136)
    memsetUninitSpec_frameX30 (by rw [hsp0]; exact hsp_al) (by decide)
    (kyberCtx_memset_uninit_ok hpl)
    (fun rbM hcsM => ?_)
    (hpre := by
      dsimp -zeta only [memsetUninitSpec]
      rw [hsp0, hx0_0, show rb0.x2.toNat = 0x800 by rw [hx2_0]; rfl,
          eq_true hb_6f50, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_frame; exact .rfl)
  dsimp -zeta only [memsetUninitSpec]
  rw [hsp0, hx0_0, hx1_0, show rb0.x2.toNat = 0x800 by rw [hx2_0]; rfl]
  refine Reaches.mono_pre (P' := ⌜rbM.x0 = spF + 0x6f50#64⌝ ∗ _) (by sep_frame; exact .rfl) ?_
  refine Reaches.pure_left fun _ => ?_
  have hspM : rbM.sp = spF := hcsM.sp_eq.trans hsp0
  have hx19M : rbM.x19 = spF + 0x6f50#64 := hcsM.x19_eq.trans (by subst hrb0; rfl)
  have hx29M : rbM.x29 = spF + 0x8830#64 := hcsM.x29_eq.trans (by subst hrb0; rfl)
  rw [show rbM = { rbM with sp := spF, x19 := spF + 0x6f50#64, x29 := spF + 0x8830#64 } by
    cases rbM; simp_all]
  refine forget_ptsTo_at (addr := spF + 0x6f50#64) (bs := List.replicate 0x800 0#8) ?_
  rw [List.length_replicate,
      sp_uninit_split spF 0x6f50 0x200 0x600, sp_uninit_split spF 0x7150 0x200 0x400,
      sp_uninit_split spF 0x7350 0x200 0x200,
      sp_uninit_split spF 0x38e0 128 0x180,
      ptsToUninit_eq_uninitSlots spF 0x38e0 16 8 (by decide),
      sp_uninit_split spF 0x7770 32 0x1e0,
      ptsToUninit_eq_uninitSlots spF 0x7770 8 4 (by decide),
      split_prf47_8170 spF,
      ptsToUninit_eq_uninitSlots spF 0x8720 16 8 (by decide),
      coins_pair_sp spF 0x6720 .full hr']
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninitSlots16_to_vec16N (off := 0x38e0) (n := 8) fun f38 =>
      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
        (reaches_uninitSlots16_to_vec16N (off := 0x8720) (n := 8) fun f87 =>
          Reaches.mono_pre (by sep_frame; exact Entails.refl _)
            (reaches_uninitSlots16_to_vec16N (off := 0x8380) (n := 8) fun f83 =>
              Reaches.mono_pre (by sep_frame; exact Entails.refl _)
                (reaches_uninitSlots16_to_vec16N (off := 0x84e0) (n := 8) fun f84 =>
                  Reaches.mono_pre (by sep_frame; exact Entails.refl _)
                    (reaches_uninit16_to_vec (addr := spF + 0x8170#64) fun _ =>
                      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
                        (reaches_uninit16_to_vec (addr := spF + 0x8180#64) fun _ =>
                          Reaches.mono_pre (by sep_frame; exact Entails.refl _)
                            (reaches_uninit16_to_vec (addr := spF + 0x8191#64) fun _ =>
                              Reaches.mono_pre (by sep_frame; exact Entails.refl _)
                                (reaches_uninit16_to_vec (addr := spF + 0x81a1#64) fun _ =>
                                  Reaches.mono_pre (by sep_frame; exact Entails.refl _)
                                    (reaches_uninit16_to_vec (addr := spF + 0x81b2#64) fun _ =>
                                      Reaches.mono_pre (by sep_frame; exact Entails.refl _)
                                        (reaches_uninit16_to_vec (addr := spF + 0x81c2#64) fun _ =>
                                          Reaches.mono_pre (by sep_frame; exact Entails.refl _)
                                            (reaches_uninit16_to_vec (addr := spF + 0x81d3#64) fun _ =>
                                              Reaches.mono_pre (by sep_frame; exact Entails.refl _)
                                                (reaches_uninit16_to_vec (addr := spF + 0x81e3#64) fun _ => ?_))))))))))))
  dsimp only [uninitSlots, vec16N, Nat.reduceAdd, AtomSep.sepConj_emp]
  refine enter_cbdE_subAtom 5604 0x9090 0x011c segPrf47SetupBytes ?_
  ntt768_chunk_steps to 0x011c
  refine exit_cbdE_subAtom 5604 0x9090 0x011c 0x91ac segPrf47SetupBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_head fun rb1 hrb1 => ?_
  refine rw_sep_norm (coins_pair_sp spF 0x6720 .full hr').symm ?_
  refine forget_zero8_sp spF 0x38e0 ?_; refine forget_zero8_sp spF 0x8720 ?_
  refine forget_zero8_sp spF 0x8380 ?_; refine forget_zero8_sp spF 0x84e0 ?_
  refine rw_sep_norm (coins_msg33_sp spF 0x8170 4#8 hr') ?_
  refine rw_sep_norm (coins_msg33_sp spF 0x8191 5#8 hr') ?_
  refine rw_sep_norm (coins_msg33_sp spF 0x81b2 6#8 hr') ?_
  refine rw_sep_norm (coins_msg33_sp spF 0x81d3 7#8 hr') ?_
  refine rw_sep_norm (slicePair_sp spF 0x7770 (spF + 0x8170#64) (spF + 0x8191#64) hm4 hm5) ?_
  have hsp1 : rb1.sp = spF := by subst hrb1; rfl
  have hx2_1 : rb1.x2 = 128#64 := by subst hrb1; rfl
  have hx4_1 : rb1.x4 = 128#64 := by subst hrb1; rfl
  refine step_cbdE_call hpl 0x91ac (.atom keccak2_136_1fAtom.id 0) (rb := rb1) (cap := 1136)
    (keccak2_136_1fSpec_frameX30 128 .full .full .full (spF + 0x8170#64) (spF + 0x8191#64)
      (r' ++ [4#8]) (r' ++ [5#8]))
    (by rw [hsp1]; exact hsp_al) (by dsimp [keccak2_136_1fSpec]; decide)
    (k136_1f_target_eq pl ▸ kyberCtx_keccak2_136_1f_ok hk 128 .full .full .full
      (spF + 0x8170#64) (spF + 0x8191#64) (r' ++ [4#8]) (r' ++ [5#8]))
    (fun rbK1 hcsK1 => ?_)
    (hpre := by
      dsimp only [keccak2_136_1fSpec]
      rw [hsp1, show rb1.x0 = spF + 0x7770#64 by subst hrb1; rfl,
          show rb1.x1 = spF + 0x8720#64 by subst hrb1; rfl,
          show rb1.x3 = spF + 0x8380#64 by subst hrb1; rfl, hx2_1, hx4_1]
      have hp : (128 = 32 ∨ 128 = 128) ∧ (128#64 : BitVec 64) = BitVec.ofNat 64 128 ∧
          (128#64 : BitVec 64) = BitVec.ofNat 64 128 ∧
          (r' ++ [4#8]).length = (r' ++ [5#8]).length ∧ (r' ++ [4#8]).length < 2 ^ 32 ∧
          (spF + 0x8170#64).toNat + (r' ++ [4#8]).length ≤ 2 ^ 64 ∧
          (spF + 0x8191#64).toNat + (r' ++ [5#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm4, hm5], by rw [hm4]; decide,
         by rw [hm4]; exact hb_8170, by rw [hm5]; exact hb_8191⟩
      rw [eq_true hp, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_frame; exact .rfl)
  dsimp only [keccak2_136_1fSpec]
  rw [hsp1, show rb1.x0 = spF + 0x7770#64 by subst hrb1; rfl,
      show rb1.x1 = spF + 0x8720#64 by subst hrb1; rfl,
      show rb1.x3 = spF + 0x8380#64 by subst hrb1; rfl]
  have hspK1 : rbK1.sp = spF := hcsK1.sp_eq.trans hsp1
  have hx19K1 : rbK1.x19 = spF + 0x6f50#64 := hcsK1.x19_eq.trans (by subst hrb1; rfl)
  have hx20K1 : rbK1.x20 = 33#64 := hcsK1.x20_eq.trans (by subst hrb1; rfl)
  have hx21K1 : rbK1.x21 = spF + 0x81b2#64 := hcsK1.x21_eq.trans (by subst hrb1; rfl)
  have hx22K1 : rbK1.x22 = spF + 0x81d3#64 := hcsK1.x22_eq.trans (by subst hrb1; rfl)
  have hx29K1 : rbK1.x29 = spF + 0x8830#64 := hcsK1.x29_eq.trans (by subst hrb1; rfl)
  rw [show rbK1 = { rbK1 with
      sp := spF, x19 := spF + 0x6f50#64, x20 := 33#64,
      x21 := spF + 0x81b2#64, x22 := spF + 0x81d3#64, x29 := spF + 0x8830#64 } by
    cases rbK1; simp_all]
  refine forget_ptsTo_at (addr := spF + 0x7770#64)
    (bs := keccakSlicePairBytes (spF + 0x8170#64) (r' ++ [4#8]).length
      (spF + 0x8191#64) (r' ++ [5#8]).length) ?_
  rw [keccakSlicePairBytes_length, ptsToUninit_eq_uninitSlots spF 0x7770 8 4 (by decide)]
  dsimp only [uninitSlots, Nat.reduceAdd, AtomSep.sepConj_emp]
  refine enter_cbdE_subAtom 5605 0x91b0 0x0038 segPrf67SetupBytes ?_
  ntt768_chunk_steps to 0x0038
  refine exit_cbdE_subAtom 5605 0x91b0 0x0038 0x91e8 segPrf67SetupBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_head fun rb2 hrb2 => ?_
  refine rw_sep_norm (slicePair_sp spF 0x7770 (spF + 0x81b2#64) (spF + 0x81d3#64) hm6 hm7) ?_
  have hsp2 : rb2.sp = spF := by subst hrb2; rfl
  have hx2_2 : rb2.x2 = 128#64 := by subst hrb2; rfl
  have hx4_2 : rb2.x4 = 128#64 := by subst hrb2; rfl
  refine step_cbdE_call hpl 0x91e8 (.atom keccak2_136_1fAtom.id 0) (rb := rb2) (cap := 1136)
    (keccak2_136_1fSpec_frameX30 128 .full .full .full (spF + 0x81b2#64) (spF + 0x81d3#64)
      (r' ++ [6#8]) (r' ++ [7#8]))
    (by rw [hsp2]; exact hsp_al) (by dsimp [keccak2_136_1fSpec]; decide)
    (k136_1f_target_eq pl ▸ kyberCtx_keccak2_136_1f_ok hk 128 .full .full .full
      (spF + 0x81b2#64) (spF + 0x81d3#64) (r' ++ [6#8]) (r' ++ [7#8]))
    (fun rbK2 hcsK2 => ?_)
    (hpre := by
      dsimp only [keccak2_136_1fSpec]
      rw [hsp2, show rb2.x0 = spF + 0x7770#64 by subst hrb2; rfl,
          show rb2.x1 = spF + 0x84e0#64 by subst hrb2; rfl,
          show rb2.x3 = spF + 0x38e0#64 by subst hrb2; rfl, hx2_2, hx4_2]
      have hp : (128 = 32 ∨ 128 = 128) ∧ (128#64 : BitVec 64) = BitVec.ofNat 64 128 ∧
          (128#64 : BitVec 64) = BitVec.ofNat 64 128 ∧
          (r' ++ [6#8]).length = (r' ++ [7#8]).length ∧ (r' ++ [6#8]).length < 2 ^ 32 ∧
          (spF + 0x81b2#64).toNat + (r' ++ [6#8]).length ≤ 2 ^ 64 ∧
          (spF + 0x81d3#64).toNat + (r' ++ [7#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm6, hm7], by rw [hm6]; decide,
         by rw [hm6]; exact hb_81b2, by rw [hm7]; exact hb_81d3⟩
      rw [eq_true hp, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_frame; exact .rfl)
  dsimp only [keccak2_136_1fSpec]
  rw [hsp2, show rb2.x0 = spF + 0x7770#64 by subst hrb2; rfl,
      show rb2.x1 = spF + 0x84e0#64 by subst hrb2; rfl,
      show rb2.x3 = spF + 0x38e0#64 by subst hrb2; rfl]
  have hspK2 : rbK2.sp = spF := hcsK2.sp_eq.trans hsp2
  have hx19K2 : rbK2.x19 = spF + 0x6f50#64 := hcsK2.x19_eq.trans (by subst hrb2; rfl)
  have hx20K2 : rbK2.x20 = spF + 0x38e0#64 := hcsK2.x20_eq.trans (by subst hrb2; rfl)
  have hx29K2 : rbK2.x29 = spF + 0x8830#64 := hcsK2.x29_eq.trans (by subst hrb2; rfl)
  rw [show rbK2 = { rbK2 with
      sp := spF, x19 := spF + 0x6f50#64,
      x20 := spF + 0x38e0#64, x29 := spF + 0x8830#64 } by cases rbK2; simp_all]
  generalize hp4 : shake256List 128 (r' ++ [4#8]) = prf4 at hp4_len ⊢
  generalize hp5 : shake256List 128 (r' ++ [5#8]) = prf5 at hp5_len ⊢
  generalize hp6 : shake256List 128 (r' ++ [6#8]) = prf6 at hp6_len ⊢
  generalize hp7 : shake256List 128 (r' ++ [7#8]) = prf7 at hp7_len ⊢
  refine forget_ptsTo_at (addr := spF + 0x7770#64)
    (bs := keccakSlicePairBytes (spF + 0x81b2#64) (r' ++ [6#8]).length
      (spF + 0x81d3#64) (r' ++ [7#8]).length) ?_
  rw [keccakSlicePairBytes_length]
  refine rw_sep_norm (sp_uninit_split spF 0x7770 32 0x1e0).symm ?_
  rw [ptsToUninit_eq_uninitSlots spF 0x7770 16 32 (by decide),
      oct_128_ptsTo spF 0x8720 .full hp4_len, oct_128_ptsTo spF 0x8380 .full hp5_len,
      oct_128_ptsTo spF 0x84e0 .full hp6_len, oct_128_ptsTo spF 0x38e0 .full hp7_len]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninitSlots16_to_vec16N (off := 0x7770) (n := 32) fun _ => ?_)
  dsimp only [vec16N, Nat.reduceAdd, AtomSep.sepConj_emp]
  refine enter_cbdE_subAtom 5606 0x91ec 0x010c segPrf47GatherBytes ?_
  ntt768_chunk_steps to 0x010c
  refine exit_cbdE_subAtom 5606 0x91ec 0x010c 0x92f8 segPrf47GatherBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_head fun rb3 hrb3 => ?_
  refine rw_sep_norm (oct_128_ptsTo spF 0x7770 .full hp4_len).symm ?_
  refine rw_sep_norm (oct_128_ptsTo spF 0x77f0 .full hp5_len).symm ?_
  refine rw_sep_norm (oct_128_ptsTo spF 0x7870 .full hp6_len).symm ?_
  refine rw_sep_norm (oct_128_ptsTo spF 0x78f0 .full hp7_len).symm ?_
  refine rw_sep_norm (oct_128_ptsTo spF 0x8720 .full hp4_len).symm ?_
  refine rw_sep_norm (oct_128_ptsTo spF 0x8380 .full hp5_len).symm ?_
  refine rw_sep_norm (oct_128_ptsTo spF 0x84e0 .full hp6_len).symm ?_
  refine rw_sep_norm (oct_128_ptsTo spF 0x38e0 .full hp7_len).symm ?_
  refine forget_ptsTo_at (addr := spF + 0x8720#64) (bs := prf4) ?_
  refine forget_ptsTo_at (addr := spF + 0x38e0#64) (bs := prf7) ?_
  refine forget_ptsTo_at (addr := spF + 0x84e0#64) (bs := prf6) ?_
  refine forget_ptsTo_at (addr := spF + 0x8380#64) (bs := prf5) ?_
  refine forget_ptsTo_at (addr := spF + 0x81d3#64) (bs := r' ++ [7#8]) ?_
  refine forget_ptsTo_at (addr := spF + 0x81b2#64) (bs := r' ++ [6#8]) ?_
  refine forget_ptsTo_at (addr := spF + 0x8191#64) (bs := r' ++ [5#8]) ?_
  refine forget_ptsTo_at (addr := spF + 0x8170#64) (bs := r' ++ [4#8]) ?_
  rw [hp4_len, hp5_len, hp6_len, hp7_len, hm4, hm5, hm6, hm7]
  refine rw_sep_norm (sp_uninit_split spF 0x38e0 128 0x180).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x8400 0xe0 128).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x8380 128 0x160).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x81f4 0x18c 0x1e0).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x81d3 33 0x36c).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x81b2 33 0x38d).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x8191 33 0x3ae).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x8170 33 0x3cf).symm ?_
  refine Reaches.mono_pre (by sep_perm)
    (hcont rb3 prf4 prf5 prf6 prf7 hp4.symm hp5.symm hp6.symm hp7.symm
      (by subst hrb3; rfl) (by subst hrb3; rfl) (by subst hrb3; rfl)
      (by subst hrb3; rfl) (by subst hrb3; rfl) (by subst hrb3; rfl))

private theorem step_decaps_e2_and_setup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (rb : MachineRegs) {spF : BitVec 64} {r' : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 34800 ≤ 2 ^ 64) (hr' : r'.length = 32)
    (hrb_sp : rb.sp = spF) (hrb_x29 : rb.x29 = spF + 0x8830#64)
    (hcont : ∀ (rbU : MachineRegs) (e2Poly : Poly16),
      DecapsULoopInitRegs pl spF rbU →
      PolyBounded16 2 e2Poly →
      PolyRepresents e2Poly (samplePolyCbd2 (shake256List 128 (r' ++ [8#8]))) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa1dc#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbU ∗ StackBelow spF 1136 ∗
          ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
          kyberE2SpillRegion spF (PolyVec128 e2Poly) ∗
          ptsToUninit (spF + 0x860#64) 0x1a0 ∗
          ptsToUninit (spF + 0x38e0#64) 0x200 ∗
          ptsToUninit (spF + 0x6720#64) 0x30 ∗
          ptsTo (spF + 0x7770#64) .full (List.replicate 512 0#8) ∗
          ptsTo (spF + 0x7970#64) .full (List.replicate 512 0#8) ∗
          ptsTo (spF + 0x7b70#64) .full (List.replicate 512 0#8) ∗
          ptsTo (spF + 0x7d70#64) .full (List.replicate 512 0#8) ∗
          ptsToUninit (spF + 0x8170#64) 0x3f0 ∗
          ptsToUninit (spF + 0x8720#64) 0x80 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x99a0#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
        ptsToUninit (spF + 0x640#64) 0x260 ∗ kyberCbd2CstSlots spF ∗
        ptsToUninit (spF + 0x38e0#64) 0x200 ∗
        ptsTo (spF + 0x6720#64) .full r' ∗ ptsToUninit (spF + 0x6740#64) 0x10 ∗
        ptsToUninit (spF + 0x7770#64) 0x80 ∗ ptsToUninit (spF + 0x77f0#64) 0x780 ∗
        ptsToUninit (spF + 0x8170#64) 0x3f0 ∗ ptsToUninit (spF + 0x8720#64) 0x80 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hm8 : (r' ++ [8#8]).length = 33 := by simp [hr']
  have hb_6720 := spF_off_bnd hsp_bnd 0x6720 33
  have hb_7770 := spF_off_bnd hsp_bnd 0x7770 0x800
  have hdup1 : Kyber1024LoadedCtx pl ⊢ Kyber1024LoadedCtx pl ∗ CodeAtomLoaded kyberDecapsNeonAtom pl := by
    conv_lhs => rw [AtomSep.pers_dup (Kyber1024LoadedCtx pl)]
    exact AtomSep.sepConj_mono_right _ (ctx_decapsNeon pl)
  rw [ptsToUninit_eq_uninitSlots spF 0x7770 16 8 (by decide),
      sp_uninit_split spF 0x6740 1 15, sp_uninit_split spF 0x8170 32 0x3d0,
      ptsToUninit_eq_uninitSlots spF 0x8170 8 4 (by decide), coins_pair_sp spF 0x6720 .full hr',
      show rb = { rb with sp := spF, x29 := spF + 0x8830#64 } by cases rb; simp_all]
  refine Reaches.mono_pre (by sep_frame; exact Entails.refl _)
    (reaches_uninitSlots16_to_vec16N (off := 0x7770) (n := 8) fun _ => ?_)
  dsimp only [uninitSlots, vec16N, Nat.reduceAdd, AtomSep.sepConj_emp]
  refine enter_cbdE_subAtom 5607 0x99a0 0x0088 segPrf8SetupBytes ?_
  ntt768_chunk_steps to 0x0088
  refine exit_cbdE_subAtom 5607 0x99a0 0x0088 0x9a28 segPrf8SetupBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_head fun rb4 hrb4 => ?_
  refine forget_zero8_sp spF 0x7770 ?_
    (hp := by dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_frame; exact .rfl)
  refine rw_sep_norm (coins_msg33_sp spF 0x6720 8#8 hr') ?_
  refine rw_sep_norm (slicePair_sp spF 0x8170 (spF + 0x6720#64) (spF + 0x6720#64) hm8 hm8) ?_
  rw [sp_uninit_split spF 0x38e0 128 0x180]
  have hsp4 : rb4.sp = spF := by subst hrb4; rfl
  have hx2_4 : rb4.x2 = 128#64 := by subst hrb4; rfl
  have hx4_4 : rb4.x4 = 128#64 := by subst hrb4; rfl
  refine step_cbdE_call hpl 0x9a28 (.atom keccak2_136_1fAtom.id 0) (rb := rb4) (cap := 1136)
    (keccak2_136_1fSingleSpec_frameX30 128 .full .full (spF + 0x6720#64) (r' ++ [8#8]))
    (by rw [hsp4]; exact hsp_al) (by dsimp [keccak2_136_1fSingleSpec]; decide)
    (k136_1f_target_eq pl ▸ kyberCtx_keccak2_136_1f_single_ok hk 128 .full .full
      (spF + 0x6720#64) (r' ++ [8#8]))
    (fun rbK3 hcsK3 => ?_)
    (hpre := by
      dsimp only [keccak2_136_1fSingleSpec]
      rw [hsp4, show rb4.x0 = spF + 0x8170#64 by subst hrb4; rfl,
          show rb4.x1 = spF + 0x7770#64 by subst hrb4; rfl,
          show rb4.x3 = spF + 0x38e0#64 by subst hrb4; rfl, hx2_4, hx4_4]
      have hp : (128 = 32 ∨ 128 = 128) ∧ (128#64 : BitVec 64) = BitVec.ofNat 64 128 ∧
          (128#64 : BitVec 64) = BitVec.ofNat 64 128 ∧
          (r' ++ [8#8]).length < 2 ^ 32 ∧ (spF + 0x6720#64).toNat + (r' ++ [8#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm8]; decide, by rw [hm8]; exact hb_6720⟩
      rw [eq_true hp, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_frame; exact .rfl)
  dsimp only [keccak2_136_1fSingleSpec]
  rw [hsp4, show rb4.x0 = spF + 0x8170#64 by subst hrb4; rfl,
      show rb4.x1 = spF + 0x7770#64 by subst hrb4; rfl,
      show rb4.x3 = spF + 0x38e0#64 by subst hrb4; rfl]
  have hspK3 : rbK3.sp = spF := hcsK3.sp_eq.trans hsp4
  have hx19K3 : rbK3.x19 = spF + 0x38e0#64 := hcsK3.x19_eq.trans (by subst hrb4; rfl)
  have hx29K3 : rbK3.x29 = spF + 0x8830#64 := hcsK3.x29_eq.trans (by subst hrb4; rfl)
  have hp8_len : (shake256List 128 (r' ++ [8#8])).length = 128 := shake256List_length 128 _
  generalize hp8 : shake256List 128 (r' ++ [8#8]) = prf8 at hp8_len ⊢
  refine forget_ptsTo_at (addr := spF + 0x38e0#64) (bs := prf8) ?_
  refine forget_ptsTo_at (addr := spF + 0x8170#64)
    (bs := keccakSlicePairBytes (spF + 0x6720#64) (r' ++ [8#8]).length
      (spF + 0x6720#64) (r' ++ [8#8]).length) ?_
  refine forget_ptsTo_at (addr := spF + 0x6720#64) (bs := r' ++ [8#8]) ?_
  rw [hp8_len, keccakSlicePairBytes_length, hm8]
  refine rw_sep_norm (sp_uninit_split spF 0x38e0 128 0x180).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x8170 32 0x3d0).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x6720 33 15).symm ?_
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ _) (by sep_frame; exact .rfl) ?_
  refine Reaches.mono_pre (Entails.trans (AtomSep.sepConj_mono hdup1 (.refl _)) (by sep_frame; exact .rfl))
    (step_kyber_e2_cbd2_and_spill rbK3 hsp_al hspK3 hx19K3 hp8_len fun rbSp hb8 hr8 => ?_)
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (CodeAtomLoaded kyberDecapsNeonAtom pl) _) ?_
  generalize he2 : neonCbd2Poly16 prf8 = e2Poly at hb8 hr8 ⊢
  refine bind_regs_head fun rbPreM hrbPreM => ?_
  refine rw_sep_norm (sp_uninit_split spF 0x7770 0x80 0x780).symm ?_
  have hspPreM : rbPreM.sp = spF := by subst hrbPreM; exact hspK3
  have hx0PreM : rbPreM.x0 = spF + 0x7770#64 := by subst hrbPreM; rfl
  have hx1PreM : rbPreM.x1 = 0#64 := by subst hrbPreM; rfl
  have hx2PreM : rbPreM.x2 = 0x800#64 := by subst hrbPreM; rfl
  refine step_cbdE_call hpl 0xa158 (.sym "memset" false) (rb := rbPreM) (cap := 1136)
    memsetUninitSpec_frameX30 (by rw [hspPreM]; exact hsp_al) (by decide)
    (kyberCtx_memset_uninit_ok hpl) (fun rbM2 hcsM2 => ?_)
    (hpre := by
      dsimp -zeta only [memsetUninitSpec]
      rw [hspPreM, hx0PreM, show rbPreM.x2.toNat = 0x800 by rw [hx2PreM]; rfl,
          eq_true hb_7770, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_frame; exact .rfl)
  dsimp -zeta only [memsetUninitSpec]
  rw [hspPreM, hx0PreM, hx1PreM, show (0#64 : BitVec 64).truncate 8 = 0#8 from rfl,
      show rbPreM.x2.toNat = 2048 by rw [hx2PreM]; rfl]
  refine Reaches.mono_pre (P' := ⌜rbM2.x0 = spF + 0x7770#64⌝ ∗ _) (by sep_frame; exact .rfl) ?_
  refine Reaches.pure_left fun _ => ?_
  have hspM2 : rbM2.sp = spF := hcsM2.sp_eq.trans hspPreM
  have hx20M2 : rbM2.x20 = spF + 0x7770#64 := hcsM2.x20_eq.trans (by subst hrbPreM; rfl)
  have hx29M2 : rbM2.x29 = spF + 0x8830#64 := hcsM2.x29_eq.trans (by subst hrbPreM; exact hx29K3)
  rw [replicate_2048_split4 spF]
  have hcont' := hcont
  generalize hz512 : List.replicate 512 (0#8) = z512 at hcont' ⊢
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_uLoopSetup rbM2 hsp_al hspM2 hx29M2 hx20M2 fun rbU hinit => ?_)
  subst hp8
  refine Reaches.mono_pre ?_ (hcont' rbU e2Poly hinit hb8 hr8)
  sep_perm

/-- Steps `kyberDecapsNeonAtom` from **Boundary D3 (`+0x9074`)** to **Boundary D4 (`+0xa1dc`)**:
    samples `e1_0..e1_3` (`[0x6f50..0x7750)`) and `e2` (`kyberE2SpillRegion` at `[0x640..0x860)`),
    zeroes the 4 `u'` accumulators (`[0x7770..0x7f70)`), and establishes `DecapsULoopInitRegs`. -/
theorem step_decaps_cbd_e {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (rb : MachineRegs) {spF : BitVec 64} {r' : List (BitVec 8)} {Q : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 34800 ≤ 2 ^ 64) (hr' : r'.length = 32)
    (hrb_sp : rb.sp = spF) (hrb_x29 : rb.x29 = spF + 0x8830#64)
    (hcont : ∀ (rbU : MachineRegs) (e1_0 e1_1 e1_2 e1_3 e2Poly : Poly16),
      DecapsULoopInitRegs pl spF rbU →
      PolyBounded16 2 e1_0 ∧ PolyBounded16 2 e1_1 ∧ PolyBounded16 2 e1_2 ∧
        PolyBounded16 2 e1_3 ∧ PolyBounded16 2 e2Poly →
      PolyRepresents e1_0 (samplePolyCbd2 (shake256List 128 (r' ++ [4#8]))) ∧
      PolyRepresents e1_1 (samplePolyCbd2 (shake256List 128 (r' ++ [5#8]))) ∧
      PolyRepresents e1_2 (samplePolyCbd2 (shake256List 128 (r' ++ [6#8]))) ∧
      PolyRepresents e1_3 (samplePolyCbd2 (shake256List 128 (r' ++ [7#8]))) ∧
      PolyRepresents e2Poly (samplePolyCbd2 (shake256List 128 (r' ++ [8#8]))) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0xa1dc#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbU ∗ StackBelow spF 1136 ∗
          ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
          kyberE2SpillRegion spF (PolyVec128 e2Poly) ∗
          ptsToUninit (spF + 0x860#64) 0x1a0 ∗
          ptsToUninit (spF + 0x38e0#64) 0x200 ∗
          ptsToUninit (spF + 0x6720#64) 0x30 ∗
          polyVecSlots (spF + 0x6f50#64) .full e1_0 ∗
          polyVecSlots (spF + 0x7150#64) .full e1_1 ∗
          polyVecSlots (spF + 0x7350#64) .full e1_2 ∗
          polyVecSlots (spF + 0x7550#64) .full e1_3 ∗
          ptsToUninit (spF + 0x7750#64) 0x20 ∗
          ptsTo (spF + 0x7770#64) .full (List.replicate 512 0#8) ∗
          ptsTo (spF + 0x7970#64) .full (List.replicate 512 0#8) ∗
          ptsTo (spF + 0x7b70#64) .full (List.replicate 512 0#8) ∗
          ptsTo (spF + 0x7d70#64) .full (List.replicate 512 0#8) ∗
          ptsToUninit (spF + 0x8170#64) 0x3f0 ∗
          ptsToUninit (spF + 0x8720#64) 0x80 ∗ Q) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9074#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0xa0#64) .full (leBytes128 0x01000100050405040302030207060706#128) ∗
        ptsToUninit (spF + 0x640#64) 0x260 ∗ kyberCbd2CstSlots spF ∗
        ptsToUninit (spF + 0x38e0#64) 0x200 ∗
        ptsTo (spF + 0x6720#64) .full r' ∗ ptsToUninit (spF + 0x6740#64) 0x10 ∗
        ptsToUninit (spF + 0x6f50#64) 0x1020 ∗
        ptsToUninit (spF + 0x8170#64) 0x3f0 ∗ ptsToUninit (spF + 0x8720#64) 0x80 ∗ Q) post := by
  rw [sp_uninit_split spF 0x6f50 0x800 0x820, sp_uninit_split spF 0x7750 0x20 0x800,
      sp_uninit_split spF 0x7770 0x200 0x600]
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_decaps_e1_prf hpl hk rb hsp_al hsp_bnd hr' hrb_sp hrb_x29
      fun rb3 prf4 prf5 prf6 prf7 hp4 hp5 hp6 hp7 hsp3 hx8_3 hx9_3 hx19_3 hx20_3 hx29_3 => ?_)
  have hp4_len : prf4.length = 128 := hp4 ▸ shake256List_length 128 _
  have hp5_len : prf5.length = 128 := hp5 ▸ shake256List_length 128 _
  have hp6_len : prf6.length = 128 := hp6 ▸ shake256List_length 128 _
  have hp7_len : prf7.length = 128 := hp7 ▸ shake256List_length 128 _
  have hdup1 : Kyber1024LoadedCtx pl ⊢ Kyber1024LoadedCtx pl ∗ CodeAtomLoaded kyberDecapsNeonAtom pl := by
    conv_lhs => rw [AtomSep.pers_dup (Kyber1024LoadedCtx pl)]
    exact AtomSep.sepConj_mono_right _ (ctx_decapsNeon pl)
  rw [sp_uninit_split spF 0x640 0xc0 0x1a0]
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ _) (by sep_frame; exact .rfl) ?_
  refine Reaches.mono_pre (Entails.trans (AtomSep.sepConj_mono hdup1 (.refl _)) (by sep_frame; exact .rfl))
    (step_kyber_e1_cbd2_loop rb3 hsp_al hsp3 hx8_3 hx9_3 hx19_3 hx20_3
      hp4_len hp5_len hp6_len hp7_len fun rbE1 hb4 hr4 hb5 hr5 hb6 hr6 hb7 hr7 => ?_)
  refine Reaches.mono_pre (AtomSep.sepConj_elim_right (CodeAtomLoaded kyberDecapsNeonAtom pl) _) ?_
  refine bind_regs_head fun rbE1' hrbE1' => ?_
  rw [ptsTo_vec32ToBytes_eq_polyVecSlots (spF + 0x6f50#64),
      ptsTo_vec32ToBytes_eq_polyVecSlots (spF + 0x7150#64),
      ptsTo_vec32ToBytes_eq_polyVecSlots (spF + 0x7350#64),
      ptsTo_vec32ToBytes_eq_polyVecSlots (spF + 0x7550#64)]
  generalize he1_0 : neonCbd2Poly16 prf4 = e1_0 at hb4 hr4 ⊢
  generalize he1_1 : neonCbd2Poly16 prf5 = e1_1 at hb5 hr5 ⊢
  generalize he1_2 : neonCbd2Poly16 prf6 = e1_2 at hb6 hr6 ⊢
  generalize he1_3 : neonCbd2Poly16 prf7 = e1_3 at hb7 hr7 ⊢
  refine rw_sep_norm (sp_uninit_split spF 0x640 0xc0 0x1a0).symm ?_
  refine forget_ptsTo_at (addr := spF + 0x78f0#64) (bs := prf7) ?_
  refine forget_ptsTo_at (addr := spF + 0x7870#64) (bs := prf6) ?_
  refine forget_ptsTo_at (addr := spF + 0x77f0#64) (bs := prf5) ?_
  refine forget_ptsTo_at (addr := spF + 0x7770#64) (bs := prf4) ?_
  rw [hp4_len, hp5_len, hp6_len, hp7_len]
  refine rw_sep_norm (sp_uninit_split spF 0x78f0 128 0x600).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x7870 128 0x680).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x77f0 128 0x700).symm ?_
  dsimp only [Nat.reduceAdd]
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_decaps_e2_and_setup hpl hk rbE1' hsp_al hsp_bnd hr'
      (by subst hrbE1'; exact hsp3) (by subst hrbE1'; exact hx29_3)
      fun rbU e2Poly hinit hb8 hr8 => ?_)
  subst hp4 hp5 hp6 hp7
  have hcont' := hcont
  generalize hz512 : List.replicate 512 (0#8) = z512 at hcont' ⊢
  refine Reaches.mono_pre ?_
    (hcont' rbU e1_0 e1_1 e1_2 e1_3 e2Poly
      hinit ⟨hb4, hb5, hb6, hb7, hb8⟩ ⟨hr4, hr5, hr6, hr7, hr8⟩)
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE
