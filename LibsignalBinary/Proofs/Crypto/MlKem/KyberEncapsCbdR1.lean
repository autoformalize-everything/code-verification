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
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# `rHat[0..3]` Unpacked-PK Copy, Buffer Zeroing, & PRF Calls (`+0x3d18 .. +0x3ec8`) (`KyberEncapsCbdR1`)

Verifies `kyberEncapsNeonAtom` `+0x3d18 .. +0x3ec8`:
`step_enc_rhat_prf` (`memcpy` of `0x2820` B unpacked public key from `spF + 0x3250` to `spF + 0xa30`,
`memset` of `ct` and `rHat` buffers, `r` copy `spF + 0xa10 -> spF + 0x6090`, and the two
`keccak2_136_1f` calls computing `SHAKE-256_128(r || [0..3])`) (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Entails MachineRegs Reaches SepProp StackBelow pers_dup ptsTo
  ptsToUninit regsOwn sepConj_mono_left)
open AtomSep.ObjLink (CodeAtomLoaded LinkPlacement)
open VerifiedLibraries.MuslRust (
  memsetUninitSpec memsetUninitSpec_frameX30 memcpyUninitSpec memcpyUninitSpec_frameX30
)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccakSlicePairBytes_length
  keccak2_136_1fSpec keccak2_136_1fSpec_frameX30
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len
  uninitSlots ptsToUninit_eq_uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (KyberEncapsRodataCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (
  sp_uninit_split coins_pair_sp coins_msg33_sp slicePair_sp
  rw_sep_at forget_ptsTo_at forget_zero8_sp
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  Kyber1024Placement Kyber1024LoadedCtx
  kyberCtx_memset_uninit_ok kyberCtx_memcpy_uninit_ok kyberCtx_keccak2_136_1f_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsGlue0 (step_call26_kyber)

/-! ## 1. Context Projections, Stack Bounds, & Sub-Atom Combinators -/

theorem ctx_encNeon (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberEncapsNeonAtom pl := by
  dsimp only [Kyber1024LoadedCtx]; sep_cancel

theorem ctx_rodata (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ KyberEncapsRodataCtx pl := by
  dsimp only [Kyber1024LoadedCtx]; sep_cancel

theorem spF_off_bnd {spF : BitVec 64} (hsp_va : spF.toNat + 32992 ≤ 2 ^ 64)
    (off len : Nat) (h : off + len ≤ 32990 := by decide) :
    (spF + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hp64 : 2 ^ 64 = 18446744073709551616 := rfl
  rw [hp64] at hsp_va ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show off < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show spF.toNat + off < 18446744073709551616 by omega)]; omega

theorem bind_regs_at {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R1 : SepProp} {r : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = r → Reaches onExit pc (regsOwn rb' ∗ R1) post)
    (hp : P ⊢ regsOwn r ∗ R1 := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hp (h r rfl)

theorem merge_uninit_sp {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} (sp : BitVec 64) (m n k mn tot : Nat) {post : BitVec 64 → SepProp}
    (hmn : m + n = mn := by rfl) (htot : n + k = tot := by rfl)
    (hnk : n + k ≤ 2 ^ 64 := by decide)
    (hcont : Reaches onExit pc (ptsToUninit (sp + BitVec.ofNat 64 m) tot ∗ R) post)
    (hp : P ⊢ (ptsToUninit (sp + BitVec.ofNat 64 m) n ∗
      ptsToUninit (sp + BitVec.ofNat 64 mn) k) ∗ R := by sep_cancel; exact Entails.refl _) :
    Reaches onExit pc P post := by
  subst hmn htot
  exact Reaches.mono_pre (hp.trans (by rw [← sp_uninit_split sp m n k hnk]; exact Entails.refl _)) hcont

theorem enter_enc_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len : Nat) (bs : List (BitVec 8)) {P : SepProp} {post : BitVec 64 → SepProp}
    (hsub : Reaches onExit
      ((shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 start)) ∗ P) post)
    (hctx : P ⊢ Kyber1024LoadedCtx pl ∗ P := by
      (conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]); sep_frame)
    (hbs : bs = (kyberEncapsNeonAtom.bytes.drop start).take len := by decide +kernel)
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

theorem exit_enc_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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

/-! ## 2. `memcpy` / `memset` & `rHat` PRF Calls (`+0x3d18 .. +0x3ec8`) -/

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

private def rhatPrfWin : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x3d18 0x1b0

private theorem rhatPrfWin_eq :
    rhatPrfWin = (kyberEncapsNeonAtom.bytes.drop 0x3d18).take 0x1b0 :=
  fast_slice_eq rfl rfl

private theorem rhatPrf_slice_eq {sub : List (BitVec 8)} {start len : Nat}
    (hge : 0x3d18 ≤ start := by decide)
    (hbnd : start - 0x3d18 + len ≤ 0x1b0 := by decide)
    (hlen : AtomSep.Process.fastLenBytes sub = len := by rfl)
    (hm : (AtomSep.Process.fastMatchBytes sub
      (AtomSep.Process.fastDropBytes (start - 0x3d18) rhatPrfWin)).isSome = true := by rfl) :
    sub = (kyberEncapsNeonAtom.bytes.drop start).take len := by
  have hsub := fast_slice_eq (xs := rhatPrfWin) (start := start - 0x3d18) (len := len) hlen hm
  rw [rhatPrfWin_eq, List.drop_take, List.drop_drop, List.take_take,
      Nat.min_eq_left (by omega), show 0x3d18 + (start - 0x3d18) = start by omega] at hsub
  exact hsub

private theorem rhatPrf_call26_word {off : Nat}
    (hge : 0x3d18 ≤ off := by decide)
    (hbnd : off - 0x3d18 + 4 ≤ 0x1b0 := by decide)
    (h : AtomSep.ObjLink.headWord4 (AtomSep.Process.fastDropBytes (off - 0x3d18) rhatPrfWin) &&& 0xfc000000#32 = 0x94000000#32 := by rfl) :
    Arm64.word32OfBytesLE kyberEncapsNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
  have htake := rhatPrf_slice_eq (sub := (rhatPrfWin.drop (off - 0x3d18)).take 4) (start := off) (len := 4)
    hge hbnd
    (by rw [AtomSep.Process.fastLenBytes_eq_length, List.length_take, List.length_drop]
        have : rhatPrfWin.length = 0x1b0 := by
          rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl
        omega)
    (by
      rw [AtomSep.Process.fastDropBytes_eq_drop]
      have hpre := AtomSep.Process.fastMatchBytes_of_prefix
        ((rhatPrfWin.drop (off - 0x3d18)).take 4) ((rhatPrfWin.drop (off - 0x3d18)).drop 4)
      rw [List.take_append_drop] at hpre
      rw [hpre]; rfl)
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      Arm64.word32OfBytesLE xs k = Arm64.word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [Arm64.word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw kyberEncapsNeonAtom.bytes off, ← htake, ← hw rhatPrfWin (off - 0x3d18),
      ← AtomSep.ObjLink.headWord4_drop, ← AtomSep.Process.fastDropBytes_eq_drop]
  exact h

private def rhatMemcpyBytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x3d18 0x18
private def rhatMemsetCtBytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x3d34 0x10
private def rhatCopyRBytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x3d48 0x34
private def rhatPrfSetupBytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x3d80 0x110
private def rhatK2SetupBytes : List (BitVec 8) := kyber_slice_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca14instantiations4neon17kyber_encapsulateKj4_Kj620_KB1t_Kj600_Kj580_Kja0_Kjb_Kj5_Kj160_Kj2_Kj80_KB29_KB2d_EB8Atom 0x3e94 0x30

private theorem split_rhat_68c0 (sp : BitVec 64) :
    ptsToUninit (sp + 0x68c0#64) 0x1820 =
      (ptsToUninit (sp + 0x68c0#64) 16 ∗ ptsToUninit (sp + 0x68d0#64) 16 ∗ ptsToUninit (sp + 0x68e0#64) 1 ∗
       ptsToUninit (sp + 0x68e1#64) 16 ∗ ptsToUninit (sp + 0x68f1#64) 16 ∗ ptsToUninit (sp + 0x6901#64) 1 ∗
       ptsToUninit (sp + 0x6902#64) 16 ∗ ptsToUninit (sp + 0x6912#64) 16 ∗ ptsToUninit (sp + 0x6922#64) 1 ∗
       ptsToUninit (sp + 0x6923#64) 16 ∗ ptsToUninit (sp + 0x6933#64) 16 ∗ ptsToUninit (sp + 0x6943#64) 1 ∗
       ptsToUninit (sp + 0x6944#64) 0x79c ∗
       uninitSlots sp 0x70e0 8 4 ∗ ptsToUninit (sp + 0x7100#64) 0x1e0 ∗
       ptsToUninit (sp + 0x72e0#64) 0x800 ∗
       uninitSlots sp 0x7ae0 16 8 ∗ ptsToUninit (sp + 0x7b60#64) 0x190 ∗
       uninitSlots sp 0x7cf0 16 8 ∗ ptsToUninit (sp + 0x7d70#64) 0xe0 ∗
       uninitSlots sp 0x7e50 16 8 ∗ ptsToUninit (sp + 0x7ed0#64) 0x210) := by
  rw [sp_uninit_split sp 0x68c0 16 0x1810, sp_uninit_split sp 0x68d0 16 0x1800, sp_uninit_split sp 0x68e0 1 0x17ff,
      sp_uninit_split sp 0x68e1 16 0x17ef, sp_uninit_split sp 0x68f1 16 0x17df, sp_uninit_split sp 0x6901 1 0x17de,
      sp_uninit_split sp 0x6902 16 0x17ce, sp_uninit_split sp 0x6912 16 0x17be, sp_uninit_split sp 0x6922 1 0x17bd,
      sp_uninit_split sp 0x6923 16 0x17ad, sp_uninit_split sp 0x6933 16 0x179d, sp_uninit_split sp 0x6943 1 0x179c,
      sp_uninit_split sp 0x6944 0x79c 0x1000,
      sp_uninit_split sp 0x70e0 32 0xfe0, ptsToUninit_eq_uninitSlots sp 0x70e0 8 4 (by decide),
      sp_uninit_split sp 0x7100 0x1e0 0xe00, sp_uninit_split sp 0x72e0 0x800 0x600,
      sp_uninit_split sp 0x7ae0 128 0x580, ptsToUninit_eq_uninitSlots sp 0x7ae0 16 8 (by decide),
      sp_uninit_split sp 0x7b60 0x190 0x3f0,
      sp_uninit_split sp 0x7cf0 128 0x370, ptsToUninit_eq_uninitSlots sp 0x7cf0 16 8 (by decide),
      sp_uninit_split sp 0x7d70 0xe0 0x290,
      sp_uninit_split sp 0x7e50 128 0x210, ptsToUninit_eq_uninitSlots sp 0x7e50 16 8 (by decide)]

theorem step_enc_rhat_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (rb : MachineRegs) {sp : BitVec 64} {r pkUnpackedBs : List (BitVec 8)}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0) (hsp_va : sp.toNat + 32992 ≤ 2 ^ 64)
    (hrb_sp : rb.sp = sp) (hx22 : rb.x22 = sp + 0x68c0#64) (hx29 : rb.x29 = sp + 0x8120#64)
    (hr : r.length = 32) (hpk : pkUnpackedBs.length = 0x2820)
    (hcont : ∀ (rbOut : MachineRegs) (prf0 prf1 prf2 prf3 : List (BitVec 8)),
      prf0 = shake256List 128 (r ++ [0#8]) → prf1 = shake256List 128 (r ++ [1#8]) →
      prf2 = shake256List 128 (r ++ [2#8]) → prf3 = shake256List 128 (r ++ [3#8]) →
      rbOut.sp = sp → rbOut.x19 = sp + 0x3250#64 →
      rbOut.x23 = sp + 0x60c0#64 → rbOut.x29 = sp + 0x8120#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3ec8#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbOut ∗ StackBelow sp 1136 ∗
          ptsToUninit (sp + 0xa10#64) 0x20 ∗
          ptsTo (sp + 0xa30#64) .full pkUnpackedBs ∗
          ptsTo (sp + 0x3250#64) .full prf3 ∗
          ptsToUninit (sp + 0x32d0#64) 0x180 ∗
          ptsToUninit (sp + 0x3450#64) 0x2c40 ∗
          ptsTo (sp + 0x6090#64) .full r ∗ ptsToUninit (sp + 0x60b0#64) 0x10 ∗
          ptsToUninit (sp + 0x60c0#64) 0x800 ∗
          ptsToUninit (sp + 0x68c0#64) 0x820 ∗
          ptsToUninit (sp + 0x70e0#64) 0x200 ∗
          ptsToUninit (sp + 0x72e0#64) 0x800 ∗
          ptsTo (sp + 0x7ae0#64) .full prf2 ∗ ptsToUninit (sp + 0x7b60#64) 0x190 ∗
          ptsTo (sp + 0x7cf0#64) .full prf0 ∗ ptsToUninit (sp + 0x7d70#64) 0xe0 ∗
          ptsTo (sp + 0x7e50#64) .full prf1 ∗ ptsToUninit (sp + 0x7ed0#64) 0x210 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3d18#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp 1136 ∗
        ptsTo (sp + 0xa10#64) .full r ∗
        ptsToUninit (sp + 0xa30#64) 0x2820 ∗
        ptsTo (sp + 0x3250#64) .full pkUnpackedBs ∗
        ptsToUninit (sp + 0x5a70#64) 0x2670 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hm0 : (r ++ [0#8]).length = 33 := by simp [hr]
  have hm1 : (r ++ [1#8]).length = 33 := by simp [hr]
  have hm2 : (r ++ [2#8]).length = 33 := by simp [hr]
  have hm3 : (r ++ [3#8]).length = 33 := by simp [hr]
  rw [show rb = { rb with sp := sp, x22 := sp + 0x68c0#64, x29 := sp + 0x8120#64 } by
        cases rb; simp_all]
  -- 1. `+0x3d18..+0x3d30`: `memcpy(sp + 0xa30, sp + 0x3250, 0x2820)`
  refine enter_enc_subAtom 5110 0x3d18 0x18 rhatMemcpyBytes (hbs := rhatPrf_slice_eq) ?_; ntt768_chunk_steps to 0x18
  refine exit_enc_subAtom 5110 0x3d18 0x18 0x3d30 rhatMemcpyBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine bind_regs_at fun rb0 hrb0 => ?_
  have hsp_0 : rb0.sp = sp := by subst hrb0; rfl
  have hx0_0 : rb0.x0 = sp + 0xa30#64 := by subst hrb0; rfl
  have hx1_0 : rb0.x1 = sp + 0x3250#64 := by subst hrb0; rfl
  have hx2_0 : rb0.x2 = 0x2820#64 := by subst hrb0; rfl
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb0 ∗
      (StackBelow sp 1136 ∗ ptsToUninit (sp + 0xa30#64) 10272 ∗
        ptsTo (sp + 0x3250#64) .full pkUnpackedBs ∗ _))
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_call26_kyber (cap := 1136)
    (r := { offset := 0x3d30, kind := .call26, target := .sym "memcpy" false, addend := 0 })
    (memcpyUninitSpec_frameX30 .full pkUnpackedBs) (ctx_encNeon pl) (by decide +kernel)
    (hpl.veneer_encaps 0x3d30) rfl (kyberCtx_memcpy_uninit_ok hpl .full pkUnpackedBs)
    (hndef := rfl) (hw0 := rhatPrf_call26_word) (hsp := by rw [hsp_0]; exact hsp_al)
    (hcap := by dsimp [memcpyUninitSpec]; decide)
    (hpre := by
      dsimp -zeta only [memcpyUninitSpec]
      rw [hsp_0, hx0_0, hx1_0, hx2_0, show (0x2820#64 : BitVec 64).toNat = 10272 from rfl, hpk]
      have hφ : 10272 = 10272 ∧ (sp + 0xa30#64).toNat + 10272 ≤ 2 ^ 64 ∧
          (sp + 0x3250#64).toNat + 10272 ≤ 2 ^ 64 :=
        ⟨rfl, spF_off_bnd hsp_va 0xa30 10272, spF_off_bnd hsp_va 0x3250 10272⟩
      change _ ⊢ StackBelow sp 1136 ∗ (⌜_⌝ ∗ _) ∗ _
      rw [eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_cancel; exact Entails.refl _)
    (hcont := fun rbM0 hcsM0 => ?_)
  dsimp only [memcpyUninitSpec]; rw [hsp_0, hx0_0, hx1_0]
  refine Reaches.mono_pre
    (P' := ⌜rbM0.x0 = sp + 0xa30#64⌝ ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rbM0 ∗ StackBelow sp 1136 ∗
        ptsTo (sp + 0xa30#64) .full pkUnpackedBs ∗ ptsTo (sp + 0x3250#64) .full pkUnpackedBs ∗ _))
    (by sep_cancel; exact Entails.refl _) (Reaches.pure_left fun _ => ?_)
  have hspM0 : rbM0.sp = sp := hcsM0.sp_eq.trans hsp_0
  have hx19M0 : rbM0.x19 = sp + 0x3250#64 := hcsM0.x19_eq.trans (by subst hrb0; rfl)
  have hx22M0 : rbM0.x22 = sp + 0x68c0#64 := hcsM0.x22_eq.trans (by subst hrb0; rfl)
  have hx29M0 : rbM0.x29 = sp + 0x8120#64 := hcsM0.x29_eq.trans (by subst hrb0; rfl)
  refine forget_ptsTo_at (addr := sp + 0x3250#64) (bs := pkUnpackedBs) ?_
  rw [hpk, sp_uninit_split sp 0x3250 128 0x27a0, ptsToUninit_eq_uninitSlots sp 0x3250 16 8 (by decide),
      sp_uninit_split sp 0x32d0 0x180 0x2620,
      sp_uninit_split sp 0x5a70 0x620 0x2050,
      sp_uninit_split sp 0x6090 16 0x2040, sp_uninit_split sp 0x60a0 16 0x2030,
      sp_uninit_split sp 0x60b0 1 0x202f, sp_uninit_split sp 0x60b1 15 0x2020,
      sp_uninit_split sp 0x60c0 0x800 0x1820, split_rhat_68c0 sp,
      coins_pair_sp sp 0xa10 .full hr]
  dsimp only [uninitSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; simp only [AtomSep.sepConj_emp]
  -- 2. `+0x3d34..+0x3d44`: `memset(sp + 0x5a70, 0, 0x620)`
  rw [show rbM0 = { rbM0 with sp := sp, x19 := sp + 0x3250#64, x22 := sp + 0x68c0#64, x29 := sp + 0x8120#64 } by
        cases rbM0; simp_all]
  refine enter_enc_subAtom 5111 0x3d34 0x10 rhatMemsetCtBytes (hbs := rhatPrf_slice_eq) ?_; ntt768_chunk_steps to 0x10
  refine exit_enc_subAtom 5111 0x3d34 0x10 0x3d44 rhatMemsetCtBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine bind_regs_at fun rb1 hrb1 => ?_
  have hsp_1 : rb1.sp = sp := by subst hrb1; rfl
  have hx0_1 : rb1.x0 = sp + 0x5a70#64 := by subst hrb1; rfl
  have hx1_1 : rb1.x1 = 0#64 := by subst hrb1; rfl
  have hx2_1 : rb1.x2 = 0x620#64 := by subst hrb1; rfl
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb1 ∗
      (StackBelow sp 1136 ∗ ptsToUninit (sp + 0x5a70#64) 1568 ∗ _))
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_call26_kyber (cap := 1136)
    (r := { offset := 0x3d44, kind := .call26, target := .sym "memset" false, addend := 0 })
    memsetUninitSpec_frameX30 (ctx_encNeon pl) (by decide +kernel) (hpl.veneer_encaps 0x3d44) rfl
    (kyberCtx_memset_uninit_ok hpl) (hndef := rfl) (hw0 := rhatPrf_call26_word)
    (hsp := by rw [hsp_1]; exact hsp_al) (hcap := by dsimp [memsetUninitSpec]; decide)
    (hpre := by
      dsimp -zeta only [memsetUninitSpec]
      rw [hsp_1, hx0_1, hx2_1, show (0x620#64 : BitVec 64).toNat = 1568 from rfl]
      have hφ : (sp + 0x5a70#64).toNat + 1568 ≤ 2 ^ 64 := spF_off_bnd hsp_va 0x5a70 1568
      change _ ⊢ StackBelow sp 1136 ∗ (⌜_⌝ ∗ ptsToUninit (sp + 0x5a70#64) 1568) ∗ _
      rw [eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_cancel; exact Entails.refl _)
    (hcont := fun rbM1 hcsM1 => ?_)
  dsimp only [memsetUninitSpec]
  rw [hsp_1, hx0_1, hx1_1, hx2_1, show (0x620#64 : BitVec 64).toNat = 1568 from rfl]
  refine Reaches.mono_pre
    (P' := ⌜rbM1.x0 = sp + 0x5a70#64⌝ ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rbM1 ∗ StackBelow sp 1136 ∗
        ptsTo (sp + 0x5a70#64) .full (List.replicate 1568 0#8) ∗ _))
    (by sep_cancel; exact Entails.refl _) (Reaches.pure_left fun _ => ?_)
  have hspM1 : rbM1.sp = sp := hcsM1.sp_eq.trans hsp_1
  have hx19M1 : rbM1.x19 = sp + 0x3250#64 := hcsM1.x19_eq.trans (by subst hrb1; rfl)
  have hx22M1 : rbM1.x22 = sp + 0x68c0#64 := hcsM1.x22_eq.trans (by subst hrb1; rfl)
  have hx29M1 : rbM1.x29 = sp + 0x8120#64 := hcsM1.x29_eq.trans (by subst hrb1; rfl)
  refine forget_ptsTo_at (addr := sp + 0x5a70#64) (bs := List.replicate 1568 0#8) ?_
  rw [List.length_replicate]
  refine merge_uninit_sp sp 0x3450 0x2620 1568 0x5a70 0x2c40 rfl rfl (by decide) ?_
  -- 3. `+0x3d48..+0x3d7c`: copy `r` to `0x6090` + `memset(sp + 0x60c0, 0, 0x800)`
  rw [show rbM1 = { rbM1 with sp := sp, x19 := sp + 0x3250#64, x22 := sp + 0x68c0#64, x29 := sp + 0x8120#64 } by
        cases rbM1; simp_all]
  refine enter_enc_subAtom 5112 0x3d48 0x34 rhatCopyRBytes (hbs := rhatPrf_slice_eq) ?_; ntt768_chunk_steps to 0x34
  refine exit_enc_subAtom 5112 0x3d48 0x34 0x3d7c rhatCopyRBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine rw_sep_at (coins_pair_sp sp 0xa10 .full hr).symm ?_
  refine forget_ptsTo_at (addr := sp + 0xa10#64) (bs := r) ?_
  refine forget_ptsTo_at (addr := sp + 0x60b0#64) (bs := [0#8]) ?_
  rw [hr, List.length_singleton]
  refine merge_uninit_sp sp 0x60b0 1 15 0x60b1 0x10 rfl rfl (by decide) ?_
  refine bind_regs_at fun rb2 hrb2 => ?_
  have hsp_2 : rb2.sp = sp := by subst hrb2; rfl
  have hx0_2 : rb2.x0 = sp + 0x60c0#64 := by subst hrb2; rfl
  have hx1_2 : rb2.x1 = 0#64 := by subst hrb2; rfl
  have hx2_2 : rb2.x2 = 0x800#64 := by subst hrb2; rfl
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb2 ∗
      (StackBelow sp 1136 ∗ ptsToUninit (sp + 0x60c0#64) 2048 ∗ _))
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_call26_kyber (cap := 1136)
    (r := { offset := 0x3d7c, kind := .call26, target := .sym "memset" false, addend := 0 })
    memsetUninitSpec_frameX30 (ctx_encNeon pl) (by decide +kernel) (hpl.veneer_encaps 0x3d7c) rfl
    (kyberCtx_memset_uninit_ok hpl) (hndef := rfl) (hw0 := rhatPrf_call26_word)
    (hsp := by rw [hsp_2]; exact hsp_al) (hcap := by dsimp [memsetUninitSpec]; decide)
    (hpre := by
      dsimp -zeta only [memsetUninitSpec]
      rw [hsp_2, hx0_2, hx2_2, show (0x800#64 : BitVec 64).toNat = 2048 from rfl]
      have hφ : (sp + 0x60c0#64).toNat + 2048 ≤ 2 ^ 64 := spF_off_bnd hsp_va 0x60c0 2048
      change _ ⊢ StackBelow sp 1136 ∗ (⌜_⌝ ∗ ptsToUninit (sp + 0x60c0#64) 2048) ∗ _
      rw [eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_cancel; exact Entails.refl _)
    (hcont := fun rbM2 hcsM2 => ?_)
  dsimp only [memsetUninitSpec]
  rw [hsp_2, hx0_2, hx1_2, hx2_2, show (0x800#64 : BitVec 64).toNat = 2048 from rfl]
  refine Reaches.mono_pre
    (P' := ⌜rbM2.x0 = sp + 0x60c0#64⌝ ∗
      (Kyber1024LoadedCtx pl ∗ regsOwn rbM2 ∗ StackBelow sp 1136 ∗
        ptsTo (sp + 0x60c0#64) .full (List.replicate 2048 0#8) ∗ _))
    (by sep_cancel; exact Entails.refl _) (Reaches.pure_left fun _ => ?_)
  have hspM2 : rbM2.sp = sp := hcsM2.sp_eq.trans hsp_2
  have hx19M2 : rbM2.x19 = sp + 0x3250#64 := hcsM2.x19_eq.trans (by subst hrb2; rfl)
  have hx22M2 : rbM2.x22 = sp + 0x68c0#64 := hcsM2.x22_eq.trans (by subst hrb2; rfl)
  have hx23M2 : rbM2.x23 = sp + 0x60c0#64 := hcsM2.x23_eq.trans (by subst hrb2; rfl)
  have hx29M2 : rbM2.x29 = sp + 0x8120#64 := hcsM2.x29_eq.trans (by subst hrb2; rfl)
  refine forget_ptsTo_at (addr := sp + 0x60c0#64) (bs := List.replicate 2048 0#8) ?_
  rw [List.length_replicate]
  -- 4. `+0x3d80..+0x3e90`: `keccak2_136_1f` for `prf0` (`0x7cf0`) & `prf1` (`0x7e50`)
  rw [show rbM2 = { rbM2 with sp := sp, x19 := sp + 0x3250#64, x22 := sp + 0x68c0#64, x23 := sp + 0x60c0#64, x29 := sp + 0x8120#64 } by
        cases rbM2; simp_all]
  refine enter_enc_subAtom 5113 0x3d80 0x110 rhatPrfSetupBytes (hbs := rhatPrf_slice_eq) ?_; ntt768_chunk_steps to 0x110
  refine exit_enc_subAtom 5113 0x3d80 0x110 0x3e90 rhatPrfSetupBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine rw_sep_at (coins_pair_sp sp 0x6090 .full hr).symm ?_
  refine forget_zero8_sp sp 0x3250 ?_; refine forget_zero8_sp sp 0x7cf0 ?_
  refine forget_zero8_sp sp 0x7e50 ?_; refine forget_zero8_sp sp 0x7ae0 ?_
  refine rw_sep_at (coins_msg33_sp sp 0x68c0 0#8 hr) ?_; refine rw_sep_at (coins_msg33_sp sp 0x68e1 1#8 hr) ?_
  refine rw_sep_at (coins_msg33_sp sp 0x6902 2#8 hr) ?_; refine rw_sep_at (coins_msg33_sp sp 0x6923 3#8 hr) ?_
  refine rw_sep_at (slicePair_sp sp 0x70e0 (sp + 0x68c0#64) (sp + 0x68e1#64) hm0 hm1) ?_
  refine bind_regs_at fun rb3 hrb3 => ?_
  have hsp_3 : rb3.sp = sp := by subst hrb3; rfl
  have hx0_3 : rb3.x0 = sp + 0x70e0#64 := by subst hrb3; rfl
  have hx1_3 : rb3.x1 = sp + 0x7cf0#64 := by subst hrb3; rfl
  have hx2_3 : rb3.x2 = 128#64 := by subst hrb3; rfl
  have hx3_3 : rb3.x3 = sp + 0x7e50#64 := by subst hrb3; rfl
  have hx4_3 : rb3.x4 = 128#64 := by subst hrb3; rfl
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb3 ∗
      (StackBelow sp 1136 ∗ ptsToUninit (sp + 0x7cf0#64) 128 ∗ ptsToUninit (sp + 0x7e50#64) 128 ∗
        ptsTo (sp + 0x70e0#64) .full (keccakSlicePairBytes (sp + 0x68c0#64) (r ++ [0#8]).length (sp + 0x68e1#64) (r ++ [1#8]).length) ∗
        ptsTo (sp + 0x68c0#64) .full (r ++ [0#8]) ∗ ptsTo (sp + 0x68e1#64) .full (r ++ [1#8]) ∗ _))
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_call26_kyber (cap := 1136)
    (r := { offset := 0x3e90, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 })
    (keccak2_136_1fSpec_frameX30 128 .full .full .full (sp + 0x68c0#64) (sp + 0x68e1#64) (r ++ [0#8]) (r ++ [1#8]))
    (ctx_encNeon pl) (by decide +kernel) (hpl.veneer_encaps 0x3e90) (BitVec.add_zero _)
    (kyberCtx_keccak2_136_1f_ok hk 128 .full .full .full (sp + 0x68c0#64) (sp + 0x68e1#64) (r ++ [0#8]) (r ++ [1#8]))
    (hndef := rfl) (hw0 := rhatPrf_call26_word) (hsp := by rw [hsp_3]; exact hsp_al)
    (hcap := by dsimp [keccak2_136_1fSpec]; decide)
    (hpre := by
      dsimp -zeta only [keccak2_136_1fSpec]; rw [hsp_3, hx0_3, hx1_3, hx2_3, hx3_3, hx4_3]
      have hφ : (128 = 32 ∨ 128 = 128) ∧ (128#64 : BitVec 64) = 128#64 ∧ (128#64 : BitVec 64) = 128#64 ∧
          (r ++ [0#8]).length = (r ++ [1#8]).length ∧ (r ++ [0#8]).length < 2 ^ 32 ∧
          (sp + 0x68c0#64).toNat + (r ++ [0#8]).length ≤ 2 ^ 64 ∧
          (sp + 0x68e1#64).toNat + (r ++ [1#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm0, hm1], by rw [hm0]; decide,
         by rw [hm0]; exact spF_off_bnd hsp_va 0x68c0 33, by rw [hm1]; exact spF_off_bnd hsp_va 0x68e1 33⟩
      change _ ⊢ StackBelow sp 1136 ∗ (⌜_⌝ ∗ _) ∗ _
      rw [eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_cancel; exact Entails.refl _)
    (hcont := fun rbK1 hcsK1 => ?_)
  dsimp only [keccak2_136_1fSpec]; rw [hsp_3, hx0_3, hx1_3, hx3_3]
  have hspK1 : rbK1.sp = sp := hcsK1.sp_eq.trans hsp_3
  have hx19K1 : rbK1.x19 = sp + 0x3250#64 := hcsK1.x19_eq.trans (by subst hrb3; rfl)
  have hx20K1 : rbK1.x20 = 33#64 := hcsK1.x20_eq.trans (by subst hrb3; rfl)
  have hx21K1 : rbK1.x21 = sp + 0x6902#64 := hcsK1.x21_eq.trans (by subst hrb3; rfl)
  have hx22K1 : rbK1.x22 = sp + 0x6923#64 := hcsK1.x22_eq.trans (by subst hrb3; rfl)
  have hx23K1 : rbK1.x23 = sp + 0x60c0#64 := hcsK1.x23_eq.trans (by subst hrb3; rfl)
  have hx29K1 : rbK1.x29 = sp + 0x8120#64 := hcsK1.x29_eq.trans (by subst hrb3; rfl)
  refine forget_ptsTo_at (addr := sp + 0x70e0#64) (bs := keccakSlicePairBytes (sp + 0x68c0#64) (r ++ [0#8]).length (sp + 0x68e1#64) (r ++ [1#8]).length) ?_
  rw [keccakSlicePairBytes_length, ptsToUninit_eq_uninitSlots sp 0x70e0 8 4 (by decide)]
  dsimp only [uninitSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; simp only [AtomSep.sepConj_emp]
  -- 5. `+0x3e94..+0x3ec4`: `keccak2_136_1f` for `prf2` (`0x7ae0`) & `prf3` (`0x3250`)
  rw [show rbK1 = { rbK1 with
        sp := sp, x19 := sp + 0x3250#64, x20 := 33#64, x21 := sp + 0x6902#64,
        x22 := sp + 0x6923#64, x23 := sp + 0x60c0#64, x29 := sp + 0x8120#64 }
      by cases rbK1; simp_all]
  refine enter_enc_subAtom 5114 0x3e94 0x30 rhatK2SetupBytes (hbs := rhatPrf_slice_eq) ?_; ntt768_chunk_steps to 0x30
  refine exit_enc_subAtom 5114 0x3e94 0x30 0x3ec4 rhatK2SetupBytes rfl ?_; simp only [hadd_norm, BitVec.add_assoc]
  refine rw_sep_at (slicePair_sp sp 0x70e0 (sp + 0x6902#64) (sp + 0x6923#64) hm2 hm3) ?_
  refine bind_regs_at fun rb4 hrb4 => ?_
  have hsp_4 : rb4.sp = sp := by subst hrb4; rfl
  have hx0_4 : rb4.x0 = sp + 0x70e0#64 := by subst hrb4; rfl
  have hx1_4 : rb4.x1 = sp + 0x7ae0#64 := by subst hrb4; rfl
  have hx2_4 : rb4.x2 = 128#64 := by subst hrb4; rfl
  have hx3_4 : rb4.x3 = sp + 0x3250#64 := by subst hrb4; rfl
  have hx4_4 : rb4.x4 = 128#64 := by subst hrb4; rfl
  refine Reaches.mono_pre
    (P' := Kyber1024LoadedCtx pl ∗ regsOwn rb4 ∗
      (StackBelow sp 1136 ∗ ptsToUninit (sp + 0x7ae0#64) 128 ∗ ptsToUninit (sp + 0x3250#64) 128 ∗
        ptsTo (sp + 0x70e0#64) .full (keccakSlicePairBytes (sp + 0x6902#64) (r ++ [2#8]).length (sp + 0x6923#64) (r ++ [3#8]).length) ∗
        ptsTo (sp + 0x6902#64) .full (r ++ [2#8]) ∗ ptsTo (sp + 0x6923#64) .full (r ++ [3#8]) ∗ _))
    (by sep_cancel; exact Entails.refl _) ?_
  refine step_call26_kyber (cap := 1136)
    (r := { offset := 0x3ec4, kind := .call26, target := .atom keccak2_136_1fAtom.id 0, addend := 0 })
    (keccak2_136_1fSpec_frameX30 128 .full .full .full (sp + 0x6902#64) (sp + 0x6923#64) (r ++ [2#8]) (r ++ [3#8]))
    (ctx_encNeon pl) (by decide +kernel) (hpl.veneer_encaps 0x3ec4) (BitVec.add_zero _)
    (kyberCtx_keccak2_136_1f_ok hk 128 .full .full .full (sp + 0x6902#64) (sp + 0x6923#64) (r ++ [2#8]) (r ++ [3#8]))
    (hndef := rfl) (hw0 := rhatPrf_call26_word) (hsp := by rw [hsp_4]; exact hsp_al)
    (hcap := by dsimp [keccak2_136_1fSpec]; decide)
    (hpre := by
      dsimp -zeta only [keccak2_136_1fSpec]; rw [hsp_4, hx0_4, hx1_4, hx2_4, hx3_4, hx4_4]
      have hφ : (128 = 32 ∨ 128 = 128) ∧ (128#64 : BitVec 64) = 128#64 ∧ (128#64 : BitVec 64) = 128#64 ∧
          (r ++ [2#8]).length = (r ++ [3#8]).length ∧ (r ++ [2#8]).length < 2 ^ 32 ∧
          (sp + 0x6902#64).toNat + (r ++ [2#8]).length ≤ 2 ^ 64 ∧
          (sp + 0x6923#64).toNat + (r ++ [3#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm2, hm3], by rw [hm2]; decide,
         by rw [hm2]; exact spF_off_bnd hsp_va 0x6902 33, by rw [hm3]; exact spF_off_bnd hsp_va 0x6923 33⟩
      change _ ⊢ StackBelow sp 1136 ∗ (⌜_⌝ ∗ _) ∗ _
      rw [eq_true hφ, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_cancel; exact Entails.refl _)
    (hcont := fun rbK2 hcsK2 => ?_)
  dsimp only [keccak2_136_1fSpec]; rw [hsp_4, hx0_4, hx1_4, hx3_4]
  have hspK2 : rbK2.sp = sp := hcsK2.sp_eq.trans hsp_4
  have hx19K2 : rbK2.x19 = sp + 0x3250#64 := hcsK2.x19_eq.trans (by subst hrb4; rfl)
  have hx23K2 : rbK2.x23 = sp + 0x60c0#64 := hcsK2.x23_eq.trans (by subst hrb4; rfl)
  have hx29K2 : rbK2.x29 = sp + 0x8120#64 := hcsK2.x29_eq.trans (by subst hrb4; rfl)
  generalize hp0 : shake256List 128 (r ++ [0#8]) = prf0
  generalize hp1 : shake256List 128 (r ++ [1#8]) = prf1
  generalize hp2 : shake256List 128 (r ++ [2#8]) = prf2
  generalize hp3 : shake256List 128 (r ++ [3#8]) = prf3
  refine forget_ptsTo_at (addr := sp + 0x70e0#64) (bs := keccakSlicePairBytes (sp + 0x6902#64) (r ++ [2#8]).length (sp + 0x6923#64) (r ++ [3#8]).length) ?_
  refine forget_ptsTo_at (addr := sp + 0x68c0#64) (bs := r ++ [0#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x68e1#64) (bs := r ++ [1#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x6902#64) (bs := r ++ [2#8]) ?_
  refine forget_ptsTo_at (addr := sp + 0x6923#64) (bs := r ++ [3#8]) ?_
  rw [keccakSlicePairBytes_length, hm0, hm1, hm2, hm3]
  refine merge_uninit_sp sp 0x70e0 32 0x1e0 0x7100 0x200 rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x6923 33 0x79c 0x6944 0x7bd rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x6902 33 0x7bd 0x6923 0x7de rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x68e1 33 0x7de 0x6902 0x7ff rfl rfl (by decide) ?_
  refine merge_uninit_sp sp 0x68c0 33 0x7ff 0x68e1 0x820 rfl rfl (by decide) ?_
  exact Reaches.mono_pre (by sep_frame)
    (hcont rbK2 prf0 prf1 prf2 prf3 hp0.symm hp1.symm hp2.symm hp3.symm hspK2 hx19K2 hx23K2 hx29K2)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCbdR1
