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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0 -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memset
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdR0
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep

/-!
# `rHat` PRF + `cbd2` + Forward Binomial NTT (`+0x7688 .. +0x9074`) for `neon::kyber_decapsulate` (`KyberDecapsCbdR`)

Proves `step_decaps_cbd_r` from **Boundary D2 (`+0x7688`)** to **Boundary D3 (`+0x9074`)** in
`neon::kyber_decapsulate`:
1. `memcpy(spF + 0x10c0, spF + 0x38e0, 0x2820)` + `memset(spF + 0x6100, 0, 0x620)` +
   `r'` copy (`0xa60` -> `0x6720`) + `memset(spF + 0x6750, 0, 0x800)`
2. `SHAKE-256_128(r' || [0..3])` + `step_decaps_rhat_gather` (`+0x783c .. +0x7ab0`)
3. 4-iteration `step_kyber_rhat_cbd2` + `kyber_decaps_fwd_binom_ok` (`+0x7ab0 .. +0x9074`)
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 300000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdR

open Arm64 (leBytes128 word32OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk CalleeSavedPreserved Entails MachineRegs Reaches SepProp StackBelow
  pers_dup ptsTo ptsTo_append ptsToUninit regsOwn sepConj_assoc sepConj_elim_right
  sepConj_mono sepConj_mono_left sepConj_mono_right subPState)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement RODataAtomLoaded TargetRef relocSiteAt
  step_atom_call26_frameX30)
open CryptoGames.MLKEM (bytesToPoly16)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX30 memsetUninitSpec memsetUninitSpec_frameX30)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem (polyNtt samplePolyCbd2)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccak2_136_1fAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (
  KeccakNeonContracts keccakSlicePairBytes keccakSlicePairBytes_length keccak2_136_1fSpec keccak2_136_1fSpec_frameX30)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberDecapsNeonAtom kyberDecapsNeonAtom_bytes_len zetaAtom uninitSlots ptsToUninit_eq_uninitSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (KyberDecapsRodataCtx)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (poly32Bytes poly32Bytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBinom (DecBinomConsts DecFwdBinomPost kyber_decaps_fwd_binom_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (SubLink reaches_dupl_br_subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (
  sp_uninit_split coins_pair_sp coins_msg33_sp slicePair_sp forget_ptsTo_at forget_zero8_sp k136_1f_target_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsCtx (
  decapsNeonCallOffs Kyber1024Placement Kyber1024LoadedCtx
  kyberCtx_memcpy_uninit_ok kyberCtx_memset_uninit_ok kyberCtx_keccak2_136_1f_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdE0 (kyberCbd2CstSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdR0 (
  bytesToPoly16_poly32Bytes_polyVec128 step_decaps_rhat_gather step_kyber_rhat_cbd2)

/-! ## 1. Sub-Atom, Call, & Stack-Partition Helpers -/

private theorem spF_off_bnd {spF : BitVec 64} (hsp_bnd : spF.toNat + 34800 ≤ 2 ^ 64)
    (off len : Nat) (h : off + len ≤ 34800 := by decide) (hoff : off < 34800 := by decide) :
    (spF + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hp64 : 2 ^ 64 = 18446744073709551616 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show spF.toNat + off < 2 ^ 64 by omega)]; omega

private theorem bind_regs_head {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = r → Reaches onExit pc (regsOwn rb' ∗ Rest) post) :
    Reaches onExit pc (regsOwn r ∗ Rest) post := h r rfl

private theorem rw_sep_norm {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A B R : SepProp} {post : BitVec 64 → SepProp}
    (heq : A = B) (hcont : Reaches onExit pc (B ∗ R) post)
    (hp : P ⊢ A ∗ R := by try dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_frame; exact .rfl) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (hp.trans (by rw [heq]; exact .rfl)) hcont

private theorem ctx_decapsNeon (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ CodeAtomLoaded kyberDecapsNeonAtom pl := by
  dsimp only [Kyber1024LoadedCtx]; sep_cancel

private theorem ctx_zeta (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢ RODataAtomLoaded zetaAtom pl := by
  have h1 : Kyber1024LoadedCtx pl ⊢ KyberDecapsRodataCtx pl := by
    dsimp only [Kyber1024LoadedCtx]; sep_cancel
  have h2 : KyberDecapsRodataCtx pl ⊢ RODataAtomLoaded zetaAtom pl := by
    dsimp only [KyberDecapsRodataCtx]; sep_cancel
  exact h1.trans h2

private theorem ctx_code_and_zeta (pl : LinkPlacement) :
    Kyber1024LoadedCtx pl ⊢
      Kyber1024LoadedCtx pl ∗ CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl := by
  conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
  refine sepConj_mono_right _ ?_
  conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]
  exact sepConj_mono (ctx_decapsNeon pl) (ctx_zeta pl)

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

private def cbdRWin : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0x7688 0x01b4
private theorem cbdRWin_eq :
    cbdRWin = (kyberDecapsNeonAtom.bytes.drop 0x7688).take 0x01b4 :=
  fast_slice_eq rfl rfl

private theorem cbdR_slice_eq {start sub len : Nat} {bs : List (BitVec 8)}
    (hstart : 0x7688 + sub = start) (hbnd : sub + len ≤ 0x01b4)
    (hbs : bs = (cbdRWin.drop sub).take len) :
    bs = (kyberDecapsNeonAtom.bytes.drop start).take len := by
  subst hstart; rw [hbs, cbdRWin_eq, List.drop_take, List.drop_drop, List.take_take,
    Nat.min_eq_left (by omega)]

private theorem cbdR_word32_eq {off : Nat} (hbnd : off - 0x7688 + 4 ≤ 0x01b4) (hge : 0x7688 ≤ off) :
    word32OfBytesLE kyberDecapsNeonAtom.bytes off = word32OfBytesLE cbdRWin (off - 0x7688) := by
  have htake := cbdR_slice_eq (start := off) (sub := off - 0x7688) (by omega) hbnd
    (bs := (cbdRWin.drop (off - 0x7688)).take 4) rfl
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      word32OfBytesLE xs k = word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw kyberDecapsNeonAtom.bytes off, ← htake, ← hw cbdRWin (off - 0x7688)]

private theorem enter_cbdR_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (idx start len : Nat) (bs : List (BitVec 8)) {P : SepProp} {post : BitVec 64 → SepProp}
    (hsub : Reaches onExit
      ((shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)).atomAddr (subAtom idx bs).id)
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)) ∗ P) post)
    (hctx : P ⊢ Kyber1024LoadedCtx pl ∗ P := by (conv_lhs => rw [pers_dup (Kyber1024LoadedCtx pl)]); sep_perm)
    (hge : 0x7688 ≤ start := by decide) (hbnd : start - 0x7688 + len ≤ 0x01b4 := by decide)
    (hbs : bs = (cbdRWin.drop (start - 0x7688)).take len := by decide +kernel)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (hrel : kyberDecapsNeonAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide +kernel) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start) P post := by
  have htot : start + len ≤ kyberDecapsNeonAtom.bytes.length := by
    rw [kyberDecapsNeonAtom_bytes_len]; omega
  have hsub' : CodeAtomLoaded kyberDecapsNeonAtom pl ⊢
      CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 start)) :=
    codeAtomLoaded_subslice_noRelocs (cbdR_slice_eq (by omega) hbnd hbs) hlen4 hstart4
      (by decide) htot hrel
  exact Reaches.mono_pre (hctx.trans (sepConj_mono ((ctx_decapsNeon pl).trans hsub') (.refl P))) hsub

private theorem exit_cbdR_subAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
  rw [hpc]; exact Reaches.mono_pre (sepConj_elim_right _ _) hcont

private theorem step_cbdR_call {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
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
    (hge : 0x7688 ≤ off := by decide) (hbnd : off - 0x7688 + 4 ≤ 0x01b4 := by decide)
    (hw : word32OfBytesLE cbdRWin (off - 0x7688) &&& 0xfc000000#32 = 0x94000000#32 := by decide +kernel)
    (hpre : P ⊢ Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb ∗ R := by sep_frame; exact .rfl) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 off) P post := by
  have hw0 : word32OfBytesLE kyberDecapsNeonAtom.bytes off &&& 0xfc000000#32 = 0x94000000#32 := by
    rw [cbdR_word32_eq hbnd hge]; exact hw
  have hven := hpl.veneer_decaps off hmem
  rw [← LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven] at hok
  refine Reaches.mono_pre hpre (step_atom_call26_frameX30 hx30 (ctx_decapsNeon pl)
    hrel rfl rfl hndef hw0 (by decide) hsp hcap hok fun rb' hcs => ?_)
  rw [show (pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 off) + 4#64 =
      pl.atomAddr kyberDecapsNeonAtom.id + BitVec.ofNat 64 (off + 4) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
  exact hcont rb' hcs

/-! ## 2. Straight-Line Slices (`+0x7688 .. +0x783c`) & Backedge (`+0x9070`) -/

private def segCopyPkBytes : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0x7688 0x001c
private def segZeroCtBytes : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0x76a8 0x0010
private def segCopyRBytes : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0x76bc 0x0034
private def segPrf03SetupBytes : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0x76f4 0x0110
private def segPrf23SetupBytes : List (BitVec 8) := kyber_slice_bytes% kyberDecapsNeonAtom 0x7808 0x0030
private def decRhatBrAtom : CodeAtom := Ntt1024Base.subAtom 5616 (kyber_slice_bytes% kyberDecapsNeonAtom 0x9070 4)

private theorem rhat_backedge {onExit : ProcessOutcome → Prop}
    {pl plBr : LinkPlacement} {kNext : BitVec 64} {rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp}
    (hlink : SubLink kyberDecapsNeonAtom pl 0x9070 plBr)
    (hpst : rb.pstate = subPState kNext 4#64)
    (hne : kNext = 1#64 ∨ kNext = 2#64 ∨ kNext = 3#64)
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x7ab0#64)
      (CodeAtomLoaded decRhatBrAtom plBr ∗ regsOwn rb ∗ P) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9070#64)
      (CodeAtomLoaded decRhatBrAtom plBr ∗ regsOwn rb ∗ P) post := by
  rw [hlink.pc_zero decRhatBrAtom]
  have hstep := hlink.pc_sub decRhatBrAtom (back := 0x15c0#64) (target := 0x7ab0#64)
  cases rb; rename_i simd; cases simd
  dsimp only at hpst ⊢; subst hpst
  rcases hne with rfl | rfl | rfl <;> (mlkem_step; rw [hstep]; exact hcont)

private theorem rhat_fallthrough {onExit : ProcessOutcome → Prop}
    {pl plBr : LinkPlacement} {rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp}
    (hlink : SubLink kyberDecapsNeonAtom pl 0x9070 plBr)
    (hpst : rb.pstate = subPState 4#64 4#64)
    (hcont : Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9074#64)
      (regsOwn rb ∗ P) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9070#64)
      (CodeAtomLoaded decRhatBrAtom plBr ∗ regsOwn rb ∗ P) post := by
  rw [hlink.pc_zero decRhatBrAtom]
  have hstep := hlink.pc_step decRhatBrAtom (delta := 4#64) (target := 0x9074#64)
  cases rb; rename_i simd; cases simd
  dsimp only at hpst ⊢; subst hpst
  mlkem_step; rw [hstep]
  exact Reaches.mono_pre (sepConj_elim_right _ _) hcont

private theorem split_prf03_6f50 (sp : BitVec 64) :
    ptsToUninit (sp + 0x6f50#64) 0x820 =
      (ptsToUninit (sp + 0x6f50#64) 16 ∗ ptsToUninit (sp + 0x6f60#64) 16 ∗ ptsToUninit (sp + 0x6f70#64) 1 ∗
       ptsToUninit (sp + 0x6f71#64) 16 ∗ ptsToUninit (sp + 0x6f81#64) 16 ∗ ptsToUninit (sp + 0x6f91#64) 1 ∗
       ptsToUninit (sp + 0x6f92#64) 16 ∗ ptsToUninit (sp + 0x6fa2#64) 16 ∗ ptsToUninit (sp + 0x6fb2#64) 1 ∗
       ptsToUninit (sp + 0x6fb3#64) 16 ∗ ptsToUninit (sp + 0x6fc3#64) 16 ∗ ptsToUninit (sp + 0x6fd3#64) 1 ∗
       ptsToUninit (sp + 0x6fd4#64) 0x79c) := by
  rw [sp_uninit_split sp 0x6f50 16 0x810, sp_uninit_split sp 0x6f60 16 0x800,
      sp_uninit_split sp 0x6f70 1 0x7ff, sp_uninit_split sp 0x6f71 16 0x7ef,
      sp_uninit_split sp 0x6f81 16 0x7df, sp_uninit_split sp 0x6f91 1 0x7de,
      sp_uninit_split sp 0x6f92 16 0x7ce, sp_uninit_split sp 0x6fa2 16 0x7be,
      sp_uninit_split sp 0x6fb2 1 0x7bd, sp_uninit_split sp 0x6fb3 16 0x7ad,
      sp_uninit_split sp 0x6fc3 16 0x79d, sp_uninit_split sp 0x6fd3 1 0x79c]

/-! ## 3. Single `cbd2 + kyber_decaps_fwd_binom_ok` Iteration (`+0x7ab0 .. +0x9070`) -/

attribute [local irreducible] PolyVec128 Kyber1024LoadedCtx kyberCbd2CstSlots
  neonCbd2Poly16 samplePolyCbd2 polyNtt shake256List

private theorem decBinomConsts_of_post {rb rb' : MachineRegs} {x1' x8' x17' : BitVec 64}
    (hcst : DecBinomConsts rb) (hp : DecFwdBinomPost rb x1' x8' x17' rb') : DecBinomConsts rb' := by
  unfold DecBinomConsts DecFwdBinomPost at *
  rcases hcst with ⟨c3, c4, c5, c6, c7, c10, c11, c12, c13, c14, c15, c16, c20, c21, c22, c24, c25, c26, c27, c28, c30⟩
  rcases hp with ⟨_, q3, q4, q5, q6, q7, _, q10, q11, q12, q13, q14, q15, q16, _, _, _, q20, q21, q22, _, q24, q25, q26, q27, q28, _, q30, _⟩
  exact ⟨q3 ▸ c3, q4 ▸ c4, q5 ▸ c5, q6 ▸ c6, q7 ▸ c7, q10 ▸ c10, q11 ▸ c11, q12 ▸ c12, q13 ▸ c13, q14 ▸ c14,
    q15 ▸ c15, q16 ▸ c16, q20 ▸ c20, q21 ▸ c21, q22 ▸ c22, q24 ▸ c24, q25 ▸ c25, q26 ▸ c26, q27 ▸ c27, q28 ▸ c28, q30 ▸ c30⟩

private theorem step_rhat_iter_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {spF inPtr outPtr : BitVec 64} {k : Nat}
    {bs : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hk : k < 4) (hbs : bs.length = 128)
    (hcst : DecBinomConsts rb)
    (hrsp : rb.sp = spF) (hx1 : rb.x1 = inPtr) (hx8 : rb.x8 = outPtr + 0x10#64)
    (hx17 : rb.x17 = BitVec.ofNat 64 k) (hx19 : rb.x19 = spF + 0x38e0#64)
    (hx23 : rb.x23 = pl.atomAddr zetaAtom.id) (hx29 : rb.x29 = spF + 0x8830#64)
    (hout : (spF + 0x6750#64) + (BitVec.ofNat 64 k <<< 9) = outPtr)
    (hcont : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      DecBinomConsts rb' →
      rb'.sp = spF → rb'.x1 = inPtr + 0x80#64 → rb'.x8 = outPtr + 0x210#64 →
      rb'.x17 = BitVec.ofNat 64 (k + 1) → rb'.x19 = spF + 0x38e0#64 →
      rb'.x23 = pl.atomAddr zetaAtom.id → rb'.x29 = spF + 0x8830#64 →
      rb'.pstate = subPState (BitVec.ofNat 64 (k + 1)) 4#64 →
      outBs.length = 512 →
      PolyBounded16 1664 (bytesToPoly16 outBs) →
      PolyRepresents (bytesToPoly16 outBs) (polyNtt (samplePolyCbd2 bs)) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9070#64)
        (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
          ptsTo (spF + 0x180#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
          ptsTo (spF + 0x190#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
          kyberCbd2CstSlots spF ∗ ptsToUninit (spF + 0x700#64) 0x1a0 ∗
          ptsToUninit (spF + 0x38e0#64) 0x200 ∗ ptsTo inPtr .full bs ∗
          ptsTo outPtr .full outBs ∗ ptsToUninit (spF + 0x87e8#64) 8 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x7ab0#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
        ptsTo (spF + 0x180#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
        ptsTo (spF + 0x190#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
        kyberCbd2CstSlots spF ∗ ptsToUninit (spF + 0x700#64) 0x1a0 ∗
        ptsToUninit (spF + 0x38e0#64) 0x200 ∗ ptsTo inPtr .full bs ∗
        ptsToUninit outPtr 512 ∗ ptsToUninit (spF + 0x87e8#64) 8 ∗ R) post := by
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_kyber_rhat_cbd2 rb hsp_al hrsp hx29 hx19 hx1 hbs fun rbS hbnd3 hrep hsz => ?_)
  refine bind_regs_code fun rbMid hrbMid => ?_
  have hcstM : DecBinomConsts rbMid := hrbMid ▸ hcst
  have hspM : rbMid.sp = spF := by rw [hrbMid]; exact hrsp
  have hx1M : rbMid.x1 = inPtr := by rw [hrbMid]; exact hx1
  have hx8M : rbMid.x8 = outPtr + 0x10#64 := by rw [hrbMid]; exact hx8
  have hk1 : rbMid.x18 = BitVec.ofNat 64 (k + 1) := by
    rw [hrbMid]; dsimp only; rw [hx17]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hx23M : rbMid.x23 = pl.atomAddr zetaAtom.id := by rw [hrbMid]; exact hx23
  have houtM : (rbMid.sp + 0x6750#64) + (rbMid.x17 <<< 9) = outPtr := by
    rw [hspM, show rbMid.x17 = BitVec.ofNat 64 k by rw [hrbMid]; exact hx17]; exact hout
  have hpoly_eq : bytesToPoly16 (poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) = neonCbd2Poly16 bs :=
    bytesToPoly16_poly32Bytes_polyVec128 hrep.1
  rw [sp_uninit_split spF 0x700 0x80 288]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  rw [← hspM]
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (kyber_decaps_fwd_binom_ok (rb := rbMid) (x1Init := inPtr) (outPtr := outPtr)
      (iNext := BitVec.ofNat 64 (k + 1))
      (inBs := poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) (f := samplePolyCbd2 bs)
      (hspM ▸ hsp_al) hcstM hx1M hx8M hk1 hx23M houtM
      (poly32Bytes_length _) hsz (hpoly_eq.symm ▸ hbnd3) (hpoly_eq.symm ▸ hrep)
      fun rb4 outBs hpost4 hpst4 hout_len _ _ hbnd_out hrep_out => ?_)
  have hcst4 : DecBinomConsts rb4 := decBinomConsts_of_post hcstM hpost4
  have hsp4 : rb4.sp = spF := hpost4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hspM
  have hx1_4 : rb4.x1 = inPtr + 0x80#64 := hpost4.1
  have hx8_4 : rb4.x8 = outPtr + 0x210#64 := hpost4.2.2.2.2.2.2.1
  have hx17_4 : rb4.x17 = BitVec.ofNat 64 (k + 1) := hpost4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hx19_4 : rb4.x19 = spF + 0x38e0#64 :=
    hpost4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [hrbMid]; exact hx19)
  have hx23_4 : rb4.x23 = pl.atomAddr zetaAtom.id :=
    hpost4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hx23M
  have hx29_4 : rb4.x29 = spF + 0x8830#64 :=
    hpost4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by rw [hrbMid]; exact hx29)
  rw [hspM, hsp4]
  refine forget_ptsTo_at (addr := spF + 0x38e0#64)
    (bs := poly32Bytes (PolyVec128 (neonCbd2Poly16 bs))) ?_
  rw [poly32Bytes_length]
  refine rw_sep_norm (sp_uninit_split spF 0x700 0x80 288).symm ?_
  refine Reaches.mono_pre (by sep_perm)
    (hcont rb4 outBs hcst4 hsp4 hx1_4 hx8_4 hx17_4 hx19_4 hx23_4 hx29_4
      hpst4 hout_len hbnd_out hrep_out)

/-! ## 4. Setup + PRF `0..3` (`+0x7688 .. +0x783c`) & Composed `step_decaps_cbd_r` (`+0x7688 .. +0x9074`) -/

private theorem step_decaps_rhat_prf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (rb : MachineRegs) {spF : BitVec 64}
    {pkUnpackedBs tail32 r' : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 34800 ≤ 2 ^ 64)
    (hpkU : pkUnpackedBs.length = 0x2800) (htail : tail32.length = 32) (hr' : r'.length = 32)
    (hrb_sp : rb.sp = spF) (hrb_x26 : rb.x26 = spF + 0x6f50#64)
    (hrb_x29 : rb.x29 = spF + 0x8830#64)
    (hcont : ∀ (rbP : MachineRegs) (prf0 prf1 prf2 prf3 : List (BitVec 8)),
      prf0 = shake256List 128 (r' ++ [0#8]) → prf1 = shake256List 128 (r' ++ [1#8]) →
      prf2 = shake256List 128 (r' ++ [2#8]) → prf3 = shake256List 128 (r' ++ [3#8]) →
      rbP.sp = spF → rbP.x19 = spF + 0x38e0#64 →
      rbP.x23 = spF + 0x6750#64 → rbP.x29 = spF + 0x8830#64 →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x783c#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbP ∗ StackBelow spF 1136 ∗
          ptsToUninit (spF + 0xa60#64) 0x20 ∗
          ptsTo (spF + 0x10c0#64) .full pkUnpackedBs ∗ ptsToUninit (spF + 0x38c0#64) 0x20 ∗
          ptsTo (spF + 0x38e0#64) .full prf3 ∗ ptsToUninit (spF + 0x3960#64) 0x180 ∗
          ptsToUninit (spF + 0x3ae0#64) 0x2620 ∗
          ptsToUninit (spF + 0x6100#64) 0x620 ∗
          ptsTo (spF + 0x6720#64) .full r' ∗ ptsToUninit (spF + 0x6740#64) 0x10 ∗
          ptsToUninit (spF + 0x6750#64) 0x200 ∗ ptsToUninit (spF + 0x6950#64) 0x200 ∗
          ptsToUninit (spF + 0x6b50#64) 0x200 ∗ ptsToUninit (spF + 0x6d50#64) 0x200 ∗
          ptsToUninit (spF + 0x6f50#64) 0x820 ∗ ptsToUninit (spF + 0x7770#64) 0x200 ∗
          ptsTo (spF + 0x8170#64) .full prf2 ∗ ptsToUninit (spF + 0x81f0#64) 0x190 ∗
          ptsTo (spF + 0x8380#64) .full prf0 ∗ ptsToUninit (spF + 0x8400#64) 0xe0 ∗
          ptsTo (spF + 0x84e0#64) .full prf1 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x7688#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0xa60#64) .full r' ∗
        ptsToUninit (spF + 0x10c0#64) 0x2820 ∗
        ptsTo (spF + 0x38e0#64) .full pkUnpackedBs ∗ ptsTo (spF + 0x60e0#64) .full tail32 ∗
        ptsToUninit (spF + 0x6100#64) 0x1870 ∗
        ptsToUninit (spF + 0x8170#64) 0x3f0 ∗ R) post := by
  have hadd_norm : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hpkAll_len : (pkUnpackedBs ++ tail32).length = 0x2820 := by simp [hpkU, htail]
  have hp0_len : (shake256List 128 (r' ++ [0#8])).length = 128 := shake256List_length 128 _
  have hp1_len : (shake256List 128 (r' ++ [1#8])).length = 128 := shake256List_length 128 _
  have hp2_len : (shake256List 128 (r' ++ [2#8])).length = 128 := shake256List_length 128 _
  have hp3_len : (shake256List 128 (r' ++ [3#8])).length = 128 := shake256List_length 128 _
  have hm0 : (r' ++ [0#8]).length = 33 := by simp [hr']
  have hm1 : (r' ++ [1#8]).length = 33 := by simp [hr']
  have hm2 : (r' ++ [2#8]).length = 33 := by simp [hr']
  have hm3 : (r' ++ [3#8]).length = 33 := by simp [hr']
  have hb_10c0 := spF_off_bnd hsp_bnd 0x10c0 0x2820; have hb_38e0 := spF_off_bnd hsp_bnd 0x38e0 0x2820
  have hb_6100 := spF_off_bnd hsp_bnd 0x6100 0x620; have hb_6750 := spF_off_bnd hsp_bnd 0x6750 0x800
  have hb_6f50 := spF_off_bnd hsp_bnd 0x6f50 33; have hb_6f71 := spF_off_bnd hsp_bnd 0x6f71 33
  have hb_6f92 := spF_off_bnd hsp_bnd 0x6f92 33; have hb_6fb3 := spF_off_bnd hsp_bnd 0x6fb3 33
  have hmerge_38e0 :
      (ptsTo (spF + 0x38e0#64) .full pkUnpackedBs ∗ ptsTo (spF + 0x60e0#64) .full tail32) =
        ptsTo (spF + 0x38e0#64) .full (pkUnpackedBs ++ tail32) := by
    have h := (ptsTo_append (addr := spF + 0x38e0#64) (dq := .full) (bs1 := pkUnpackedBs) (bs2 := tail32) (by omega)).symm
    have had : (spF + 0x38e0#64) + BitVec.ofNat 64 pkUnpackedBs.length = spF + 0x60e0#64 := by rw [hpkU, BitVec.add_assoc]; rfl
    simpa [had] using h
  have hsplit_10c0 :
      ptsTo (spF + 0x10c0#64) .full (pkUnpackedBs ++ tail32) =
        (ptsTo (spF + 0x10c0#64) .full pkUnpackedBs ∗ ptsTo (spF + 0x38c0#64) .full tail32) := by
    have h := ptsTo_append (addr := spF + 0x10c0#64) (dq := .full) (bs1 := pkUnpackedBs) (bs2 := tail32) (by omega)
    have had : (spF + 0x10c0#64) + BitVec.ofNat 64 pkUnpackedBs.length = spF + 0x38c0#64 := by rw [hpkU, BitVec.add_assoc]; rfl
    simpa [had] using h
  rw [← sepConj_assoc (ptsTo (spF + 0x38e0#64) .full pkUnpackedBs), hmerge_38e0]
  rw [show rb = { rb with sp := spF, x26 := spF + 0x6f50#64, x29 := spF + 0x8830#64 } by cases rb; simp_all]
  refine enter_cbdR_subAtom 5611 0x7688 0x001c segCopyPkBytes ?_
  ntt768_chunk_steps to 0x001c
  refine exit_cbdR_subAtom 5611 0x7688 0x001c 0x76a4 segCopyPkBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_head fun rb0 hrb0 => ?_
  have hsp0 : rb0.sp = spF := by subst hrb0; rfl
  have hx0_0 : rb0.x0 = spF + 0x10c0#64 := by subst hrb0; rfl
  have hx1_0 : rb0.x1 = spF + 0x38e0#64 := by subst hrb0; rfl
  have hx2_0 : rb0.x2 = 0x2820#64 := by subst hrb0; rfl
  refine step_cbdR_call hpl 0x76a4 (.sym "memcpy" false) (rb := rb0) (cap := 1136)
    (memcpyUninitSpec_frameX30 .full (pkUnpackedBs ++ tail32))
    (by rw [hsp0]; exact hsp_al) (by dsimp [memcpyUninitSpec]; decide)
    (kyberCtx_memcpy_uninit_ok hpl .full (pkUnpackedBs ++ tail32)) (fun rbC hcsC => ?_)
    (hpre := by
      dsimp -zeta only [memcpyUninitSpec]
      rw [hsp0, hx0_0, hx1_0, show rb0.x2.toNat = 0x2820 by rw [hx2_0]; rfl, hpkAll_len]
      have hp : 0x2820 = 0x2820 ∧ (spF + 0x10c0#64).toNat + 0x2820 ≤ 2 ^ 64 ∧
          (spF + 0x38e0#64).toNat + 0x2820 ≤ 2 ^ 64 := ⟨rfl, hb_10c0, hb_38e0⟩
      rw [eq_true hp, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_frame; exact .rfl)
  dsimp -zeta only [memcpyUninitSpec]; rw [hsp0, hx0_0, hx1_0, hsplit_10c0]
  refine Reaches.mono_pre (P' := ⌜rbC.x0 = spF + 0x10c0#64⌝ ∗ _) (by sep_frame; exact .rfl) (Reaches.pure_left fun _ => ?_)
  have hspC : rbC.sp = spF := hcsC.sp_eq.trans hsp0
  have hx19C : rbC.x19 = spF + 0x38e0#64 := hcsC.x19_eq.trans (by subst hrb0; rfl)
  have hx26C : rbC.x26 = spF + 0x6f50#64 := hcsC.x26_eq.trans (by subst hrb0; rfl)
  have hx29C : rbC.x29 = spF + 0x8830#64 := hcsC.x29_eq.trans (by subst hrb0; rfl)
  rw [show rbC = { rbC with sp := spF, x19 := spF + 0x38e0#64, x26 := spF + 0x6f50#64, x29 := spF + 0x8830#64 } by cases rbC; simp_all]
  refine forget_ptsTo_at (addr := spF + 0x38c0#64) (bs := tail32) ?_
  refine forget_ptsTo_at (addr := spF + 0x38e0#64) (bs := pkUnpackedBs ++ tail32) ?_
  rw [htail, hpkAll_len, sp_uninit_split spF 0x38e0 0x200 0x2620, sp_uninit_split spF 0x6100 0x620 0x1250,
      sp_uninit_split spF 0x6720 0x30 0x1220, sp_uninit_split spF 0x6750 0x800 0xa20, sp_uninit_split spF 0x6f50 0x820 0x200]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine enter_cbdR_subAtom 5612 0x76a8 0x0010 segZeroCtBytes ?_
  ntt768_chunk_steps to 0x0010
  refine exit_cbdR_subAtom 5612 0x76a8 0x0010 0x76b8 segZeroCtBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_head fun rb1 hrb1 => ?_
  have hsp1 : rb1.sp = spF := by subst hrb1; rfl
  have hx0_1 : rb1.x0 = spF + 0x6100#64 := by subst hrb1; rfl
  have hx1_1 : rb1.x1 = 0#64 := by subst hrb1; rfl
  have hx2_1 : rb1.x2 = 0x620#64 := by subst hrb1; rfl
  refine step_cbdR_call hpl 0x76b8 (.sym "memset" false) (rb := rb1) (cap := 1136)
    memsetUninitSpec_frameX30 (by rw [hsp1]; exact hsp_al) (by decide)
    (kyberCtx_memset_uninit_ok hpl) (fun rbM1 hcsM1 => ?_)
    (hpre := by
      dsimp -zeta only [memsetUninitSpec]
      rw [hsp1, hx0_1, show rb1.x2.toNat = 0x620 by rw [hx2_1]; rfl, eq_true hb_6100, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_frame; exact .rfl)
  dsimp -zeta only [memsetUninitSpec]; rw [hsp1, hx0_1, hx1_1, show rb1.x2.toNat = 0x620 by rw [hx2_1]; rfl]
  refine Reaches.mono_pre (P' := ⌜rbM1.x0 = spF + 0x6100#64⌝ ∗ _) (by sep_frame; exact .rfl) (Reaches.pure_left fun _ => ?_)
  have hspM1 : rbM1.sp = spF := hcsM1.sp_eq.trans hsp1
  have hx19M1 : rbM1.x19 = spF + 0x38e0#64 := hcsM1.x19_eq.trans (by subst hrb1; rfl)
  have hx26M1 : rbM1.x26 = spF + 0x6f50#64 := hcsM1.x26_eq.trans (by subst hrb1; rfl)
  have hx29M1 : rbM1.x29 = spF + 0x8830#64 := hcsM1.x29_eq.trans (by subst hrb1; rfl)
  rw [show rbM1 = { rbM1 with sp := spF, x19 := spF + 0x38e0#64, x26 := spF + 0x6f50#64, x29 := spF + 0x8830#64 } by cases rbM1; simp_all]
  refine forget_ptsTo_at (addr := spF + 0x6100#64) (bs := List.replicate 0x620 0#8) ?_
  rw [List.length_replicate, coins_pair_sp spF 0xa60 .full hr',
      sp_uninit_split spF 0x6720 16 32, sp_uninit_split spF 0x6730 16 16, sp_uninit_split spF 0x6740 1 15]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine enter_cbdR_subAtom 5613 0x76bc 0x0034 segCopyRBytes ?_
  ntt768_chunk_steps to 0x0034
  refine exit_cbdR_subAtom 5613 0x76bc 0x0034 0x76f0 segCopyRBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_head fun rb2 hrb2 => ?_
  refine rw_sep_norm (coins_pair_sp spF 0xa60 .full hr').symm ?_; refine rw_sep_norm (coins_pair_sp spF 0x6720 .full hr').symm ?_
  refine forget_ptsTo_at (addr := spF + 0xa60#64) (bs := r') ?_; refine forget_ptsTo_at (addr := spF + 0x6740#64) (bs := [0#8]) ?_
  rw [hr', List.length_singleton]
  refine rw_sep_norm (sp_uninit_split spF 0x6740 1 15).symm ?_
  have hsp2 : rb2.sp = spF := by subst hrb2; rfl
  have hx0_2 : rb2.x0 = spF + 0x6750#64 := by subst hrb2; rfl
  have hx1_2 : rb2.x1 = 0#64 := by subst hrb2; rfl
  have hx2_2 : rb2.x2 = 0x800#64 := by subst hrb2; rfl
  refine step_cbdR_call hpl 0x76f0 (.sym "memset" false) (rb := rb2) (cap := 1136)
    memsetUninitSpec_frameX30 (by rw [hsp2]; exact hsp_al) (by decide)
    (kyberCtx_memset_uninit_ok hpl) (fun rbM2 hcsM2 => ?_)
    (hpre := by
      dsimp -zeta only [memsetUninitSpec]
      rw [hsp2, hx0_2, show rb2.x2.toNat = 0x800 by rw [hx2_2]; rfl, eq_true hb_6750, AtomSep.pure_true, AtomSep.emp_sepConj]
      sep_frame; exact .rfl)
  dsimp -zeta only [memsetUninitSpec]; rw [hsp2, hx0_2, hx1_2, show rb2.x2.toNat = 0x800 by rw [hx2_2]; rfl]
  refine Reaches.mono_pre (P' := ⌜rbM2.x0 = spF + 0x6750#64⌝ ∗ _) (by sep_frame; exact .rfl) (Reaches.pure_left fun _ => ?_)
  have hspM2 : rbM2.sp = spF := hcsM2.sp_eq.trans hsp2
  have hx19M2 : rbM2.x19 = spF + 0x38e0#64 := hcsM2.x19_eq.trans (by subst hrb2; rfl)
  have hx23M2 : rbM2.x23 = spF + 0x6750#64 := hcsM2.x23_eq.trans (by subst hrb2; rfl)
  have hx26M2 : rbM2.x26 = spF + 0x6f50#64 := hcsM2.x26_eq.trans (by subst hrb2; rfl)
  have hx29M2 : rbM2.x29 = spF + 0x8830#64 := hcsM2.x29_eq.trans (by subst hrb2; rfl)
  rw [show rbM2 = { rbM2 with
      sp := spF, x19 := spF + 0x38e0#64, x23 := spF + 0x6750#64,
      x26 := spF + 0x6f50#64, x29 := spF + 0x8830#64 } by cases rbM2; simp_all]
  refine forget_ptsTo_at (addr := spF + 0x6750#64) (bs := List.replicate 0x800 0#8) ?_
  rw [List.length_replicate, sp_uninit_split spF 0x6750 0x200 0x600,
      sp_uninit_split spF 0x6950 0x200 0x400, sp_uninit_split spF 0x6b50 0x200 0x200,
      split_prf03_6f50 spF, sp_uninit_split spF 0x38e0 128 0x180,
      ptsToUninit_eq_uninitSlots spF 0x38e0 16 8 (by decide),
      sp_uninit_split spF 0x7770 32 0x1e0, ptsToUninit_eq_uninitSlots spF 0x7770 8 4 (by decide),
      sp_uninit_split spF 0x8170 128 0x370, ptsToUninit_eq_uninitSlots spF 0x8170 16 8 (by decide),
      sp_uninit_split spF 0x81f0 0x190 0x1e0, sp_uninit_split spF 0x8380 128 0x160,
      ptsToUninit_eq_uninitSlots spF 0x8380 16 8 (by decide), sp_uninit_split spF 0x8400 0xe0 128,
      ptsToUninit_eq_uninitSlots spF 0x84e0 16 8 (by decide), coins_pair_sp spF 0x6720 .full hr']
  dsimp only [uninitSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat, AtomSep.sepConj_emp]
  refine enter_cbdR_subAtom 5614 0x76f4 0x0110 segPrf03SetupBytes ?_
  ntt768_chunk_steps to 0x0110
  refine exit_cbdR_subAtom 5614 0x76f4 0x0110 0x7804 segPrf03SetupBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_head fun rb3 hrb3 => ?_
  refine rw_sep_norm (coins_pair_sp spF 0x6720 .full hr').symm ?_
  refine forget_zero8_sp spF 0x38e0 ?_ (hp := by dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_frame; exact .rfl)
  refine forget_zero8_sp spF 0x8380 ?_ (hp := by dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_frame; exact .rfl)
  refine forget_zero8_sp spF 0x84e0 ?_ (hp := by dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_frame; exact .rfl)
  refine forget_zero8_sp spF 0x8170 ?_ (hp := by dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]; sep_frame; exact .rfl)
  refine rw_sep_norm (coins_msg33_sp spF 0x6f50 0#8 hr') ?_; refine rw_sep_norm (coins_msg33_sp spF 0x6f71 1#8 hr') ?_
  refine rw_sep_norm (coins_msg33_sp spF 0x6f92 2#8 hr') ?_; refine rw_sep_norm (coins_msg33_sp spF 0x6fb3 3#8 hr') ?_
  refine rw_sep_norm (slicePair_sp spF 0x7770 (spF + 0x6f50#64) (spF + 0x6f71#64) hm0 hm1) ?_
  have hsp3 : rb3.sp = spF := by subst hrb3; rfl
  have hx2_3 : rb3.x2 = 128#64 := by subst hrb3; rfl
  have hx4_3 : rb3.x4 = 128#64 := by subst hrb3; rfl
  refine step_cbdR_call hpl 0x7804 (.atom keccak2_136_1fAtom.id 0) (rb := rb3) (cap := 1136)
    (keccak2_136_1fSpec_frameX30 128 .full .full .full (spF + 0x6f50#64) (spF + 0x6f71#64) (r' ++ [0#8]) (r' ++ [1#8]))
    (by rw [hsp3]; exact hsp_al) (by dsimp [keccak2_136_1fSpec]; decide)
    (k136_1f_target_eq pl ▸ kyberCtx_keccak2_136_1f_ok hk 128 .full .full .full (spF + 0x6f50#64) (spF + 0x6f71#64) (r' ++ [0#8]) (r' ++ [1#8]))
    (fun rbK1 hcsK1 => ?_)
    (hpre := by
      dsimp only [keccak2_136_1fSpec]
      rw [hsp3, show rb3.x0 = spF + 0x7770#64 by subst hrb3; rfl,
          show rb3.x1 = spF + 0x8380#64 by subst hrb3; rfl, show rb3.x3 = spF + 0x84e0#64 by subst hrb3; rfl, hx2_3, hx4_3]
      have hp : (128 = 32 ∨ 128 = 128) ∧ (128#64 : BitVec 64) = BitVec.ofNat 64 128 ∧
          (128#64 : BitVec 64) = BitVec.ofNat 64 128 ∧
          (r' ++ [0#8]).length = (r' ++ [1#8]).length ∧ (r' ++ [0#8]).length < 2 ^ 32 ∧
          (spF + 0x6f50#64).toNat + (r' ++ [0#8]).length ≤ 2 ^ 64 ∧ (spF + 0x6f71#64).toNat + (r' ++ [1#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm0, hm1], by rw [hm0]; decide, by rw [hm0]; exact hb_6f50, by rw [hm1]; exact hb_6f71⟩
      rw [eq_true hp, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_frame; exact .rfl)
  dsimp only [keccak2_136_1fSpec]
  rw [hsp3, show rb3.x0 = spF + 0x7770#64 by subst hrb3; rfl,
      show rb3.x1 = spF + 0x8380#64 by subst hrb3; rfl, show rb3.x3 = spF + 0x84e0#64 by subst hrb3; rfl]
  have hspK1 : rbK1.sp = spF := hcsK1.sp_eq.trans hsp3
  have hx19K1 : rbK1.x19 = spF + 0x38e0#64 := hcsK1.x19_eq.trans (by subst hrb3; rfl)
  have hx20K1 : rbK1.x20 = 33#64 := hcsK1.x20_eq.trans (by subst hrb3; rfl)
  have hx21K1 : rbK1.x21 = spF + 0x6f92#64 := hcsK1.x21_eq.trans (by subst hrb3; rfl)
  have hx22K1 : rbK1.x22 = spF + 0x6fb3#64 := hcsK1.x22_eq.trans (by subst hrb3; rfl)
  have hx23K1 : rbK1.x23 = spF + 0x6750#64 := hcsK1.x23_eq.trans (by subst hrb3; rfl)
  have hx29K1 : rbK1.x29 = spF + 0x8830#64 := hcsK1.x29_eq.trans (by subst hrb3; rfl)
  rw [show rbK1 = { rbK1 with
      sp := spF, x19 := spF + 0x38e0#64, x20 := 33#64, x21 := spF + 0x6f92#64,
      x22 := spF + 0x6fb3#64, x23 := spF + 0x6750#64, x29 := spF + 0x8830#64 } by cases rbK1; simp_all]
  refine forget_ptsTo_at (addr := spF + 0x7770#64)
    (bs := keccakSlicePairBytes (spF + 0x6f50#64) (r' ++ [0#8]).length (spF + 0x6f71#64) (r' ++ [1#8]).length) ?_
  rw [keccakSlicePairBytes_length, ptsToUninit_eq_uninitSlots spF 0x7770 8 4 (by decide)]
  dsimp only [uninitSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat, AtomSep.sepConj_emp]
  refine enter_cbdR_subAtom 5615 0x7808 0x0030 segPrf23SetupBytes ?_
  ntt768_chunk_steps to 0x0030
  refine exit_cbdR_subAtom 5615 0x7808 0x0030 0x7838 segPrf23SetupBytes rfl ?_
  simp only [hadd_norm, BitVec.add_assoc, BitVec.reduceAdd]
  refine bind_regs_head fun rb4 hrb4 => ?_
  refine rw_sep_norm (slicePair_sp spF 0x7770 (spF + 0x6f92#64) (spF + 0x6fb3#64) hm2 hm3) ?_
  have hsp4 : rb4.sp = spF := by subst hrb4; rfl
  have hx2_4 : rb4.x2 = 128#64 := by subst hrb4; rfl
  have hx4_4 : rb4.x4 = 128#64 := by subst hrb4; rfl
  refine step_cbdR_call hpl 0x7838 (.atom keccak2_136_1fAtom.id 0) (rb := rb4) (cap := 1136)
    (keccak2_136_1fSpec_frameX30 128 .full .full .full (spF + 0x6f92#64) (spF + 0x6fb3#64)
      (r' ++ [2#8]) (r' ++ [3#8]))
    (by rw [hsp4]; exact hsp_al) (by dsimp [keccak2_136_1fSpec]; decide)
    (k136_1f_target_eq pl ▸ kyberCtx_keccak2_136_1f_ok hk 128 .full .full .full
      (spF + 0x6f92#64) (spF + 0x6fb3#64) (r' ++ [2#8]) (r' ++ [3#8]))
    (fun rbK2 hcsK2 => ?_)
    (hpre := by
      dsimp only [keccak2_136_1fSpec]
      rw [hsp4, show rb4.x0 = spF + 0x7770#64 by subst hrb4; rfl,
          show rb4.x1 = spF + 0x8170#64 by subst hrb4; rfl,
          show rb4.x3 = spF + 0x38e0#64 by subst hrb4; rfl, hx2_4, hx4_4]
      have hp : (128 = 32 ∨ 128 = 128) ∧ (128#64 : BitVec 64) = BitVec.ofNat 64 128 ∧
          (128#64 : BitVec 64) = BitVec.ofNat 64 128 ∧
          (r' ++ [2#8]).length = (r' ++ [3#8]).length ∧ (r' ++ [2#8]).length < 2 ^ 32 ∧
          (spF + 0x6f92#64).toNat + (r' ++ [2#8]).length ≤ 2 ^ 64 ∧
          (spF + 0x6fb3#64).toNat + (r' ++ [3#8]).length ≤ 2 ^ 64 :=
        ⟨Or.inr rfl, rfl, rfl, by rw [hm2, hm3], by rw [hm2]; decide,
         by rw [hm2]; exact hb_6f92, by rw [hm3]; exact hb_6fb3⟩
      rw [eq_true hp, AtomSep.pure_true, AtomSep.emp_sepConj]; sep_frame; exact .rfl)
  dsimp only [keccak2_136_1fSpec]
  rw [hsp4, show rb4.x0 = spF + 0x7770#64 by subst hrb4; rfl,
      show rb4.x1 = spF + 0x8170#64 by subst hrb4; rfl,
      show rb4.x3 = spF + 0x38e0#64 by subst hrb4; rfl]
  have hspK2 : rbK2.sp = spF := hcsK2.sp_eq.trans hsp4
  have hx19K2 : rbK2.x19 = spF + 0x38e0#64 := hcsK2.x19_eq.trans (by subst hrb4; rfl)
  have hx23K2 : rbK2.x23 = spF + 0x6750#64 := hcsK2.x23_eq.trans (by subst hrb4; rfl)
  have hx29K2 : rbK2.x29 = spF + 0x8830#64 := hcsK2.x29_eq.trans (by subst hrb4; rfl)
  generalize hp0 : shake256List 128 (r' ++ [0#8]) = prf0 at hp0_len ⊢
  generalize hp1 : shake256List 128 (r' ++ [1#8]) = prf1 at hp1_len ⊢
  generalize hp2 : shake256List 128 (r' ++ [2#8]) = prf2 at hp2_len ⊢
  generalize hp3 : shake256List 128 (r' ++ [3#8]) = prf3 at hp3_len ⊢
  refine forget_ptsTo_at (addr := spF + 0x7770#64)
    (bs := keccakSlicePairBytes (spF + 0x6f92#64) (r' ++ [2#8]).length
      (spF + 0x6fb3#64) (r' ++ [3#8]).length) ?_
  refine forget_ptsTo_at (addr := spF + 0x6fb3#64) (bs := r' ++ [3#8]) ?_
  refine forget_ptsTo_at (addr := spF + 0x6f92#64) (bs := r' ++ [2#8]) ?_
  refine forget_ptsTo_at (addr := spF + 0x6f71#64) (bs := r' ++ [1#8]) ?_
  refine forget_ptsTo_at (addr := spF + 0x6f50#64) (bs := r' ++ [0#8]) ?_
  rw [keccakSlicePairBytes_length, hm0, hm1, hm2, hm3]
  refine rw_sep_norm (sp_uninit_split spF 0x7770 32 0x1e0).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x6fb3 33 0x79c).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x6f92 33 0x7bd).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x6f71 33 0x7de).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x6f50 33 0x7ff).symm ?_
  refine Reaches.mono_pre (by sep_perm)
    (hcont rbK2 prf0 prf1 prf2 prf3 hp0.symm hp1.symm hp2.symm hp3.symm
      hspK2 hx19K2 hx23K2 hx29K2)

attribute [local irreducible] leBytes128

private theorem step_decaps_rhat_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rbG0 : MachineRegs) {spF : BitVec 64} {prf0 prf1 prf2 prf3 : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0)
    (hp0_len : prf0.length = 128) (hp1_len : prf1.length = 128)
    (hp2_len : prf2.length = 128) (hp3_len : prf3.length = 128)
    (hcst0 : DecBinomConsts rbG0) (hsp0 : rbG0.sp = spF)
    (hx1_0 : rbG0.x1 = spF + 0x7770#64) (hx8_0 : rbG0.x8 = spF + 0x6760#64)
    (hx17_0 : rbG0.x17 = 0#64) (hx19_0 : rbG0.x19 = spF + 0x38e0#64)
    (hx23_0 : rbG0.x23 = pl.atomAddr zetaAtom.id) (hx29_0 : rbG0.x29 = spF + 0x8830#64)
    (hcont : ∀ (rbG4 : MachineRegs) (rHat0Bs rHat1Bs rHat2Bs rHat3Bs : List (BitVec 8)),
      rbG4.sp = spF → rbG4.x29 = spF + 0x8830#64 →
      rHat0Bs.length = 512 ∧ rHat1Bs.length = 512 ∧ rHat2Bs.length = 512 ∧ rHat3Bs.length = 512 →
      PolyBounded16 1664 (bytesToPoly16 rHat0Bs) ∧ PolyBounded16 1664 (bytesToPoly16 rHat1Bs) ∧
        PolyBounded16 1664 (bytesToPoly16 rHat2Bs) ∧ PolyBounded16 1664 (bytesToPoly16 rHat3Bs) →
      PolyRepresents (bytesToPoly16 rHat0Bs) (polyNtt (samplePolyCbd2 prf0)) ∧
      PolyRepresents (bytesToPoly16 rHat1Bs) (polyNtt (samplePolyCbd2 prf1)) ∧
      PolyRepresents (bytesToPoly16 rHat2Bs) (polyNtt (samplePolyCbd2 prf2)) ∧
      PolyRepresents (bytesToPoly16 rHat3Bs) (polyNtt (samplePolyCbd2 prf3)) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9074#64)
        (regsOwn rbG4 ∗ ptsToUninit (spF + 0x180#64) 0x20 ∗
          kyberCbd2CstSlots spF ∗ ptsToUninit (spF + 0x700#64) 0x1a0 ∗
          ptsToUninit (spF + 0x38e0#64) 0x200 ∗
          ptsTo (spF + 0x6750#64) .full rHat0Bs ∗ ptsTo (spF + 0x6950#64) .full rHat1Bs ∗
          ptsTo (spF + 0x6b50#64) .full rHat2Bs ∗ ptsTo (spF + 0x6d50#64) .full rHat3Bs ∗
          ptsToUninit (spF + 0x7770#64) 0x200 ∗ ptsToUninit (spF + 0x87e8#64) 8 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x7ab0#64)
      (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rbG0 ∗
        ptsTo (spF + 0x180#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
        ptsTo (spF + 0x190#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
        kyberCbd2CstSlots spF ∗ ptsToUninit (spF + 0x700#64) 0x1a0 ∗
        ptsToUninit (spF + 0x38e0#64) 0x200 ∗
        ptsToUninit (spF + 0x6750#64) 512 ∗ ptsToUninit (spF + 0x6950#64) 512 ∗
        ptsToUninit (spF + 0x6b50#64) 512 ∗ ptsToUninit (spF + 0x6d50#64) 512 ∗
        ptsTo (spF + 0x7770#64) .full prf0 ∗ ptsTo (spF + 0x77f0#64) .full prf1 ∗
        ptsTo (spF + 0x7870#64) .full prf2 ∗ ptsTo (spF + 0x78f0#64) .full prf3 ∗
        ptsToUninit (spF + 0x87e8#64) 8 ∗ R) post := by
  refine reaches_dupl_br_subAtom decRhatBrAtom rfl (brOff := 0x9070)
    kyberDecapsNeonAtom_bytes_len (fast_slice_eq rfl rfl) fun plBr hlinkBr => ?_
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_rhat_iter_ok rbG0 (inPtr := spF + 0x7770#64) (outPtr := spF + 0x6750#64) (k := 0)
      hsp_al (by decide) hp0_len hcst0 hsp0 hx1_0 (hx8_0.trans (by rw [BitVec.add_assoc]; rfl))
      hx17_0 hx19_0 hx23_0 hx29_0 (BitVec.add_zero _)
      fun rbG1 rHat0Bs hcst1 hsp1 hx1_1 hx8_1 hx17_1 hx19_1 hx23_1 hx29_1 hpst1 hl0 hb0 hr0 => ?_)
  refine Reaches.mono_pre (by sep_frame; exact .rfl) (rhat_backedge hlinkBr hpst1 (Or.inl rfl) ?_)
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_rhat_iter_ok rbG1 (inPtr := spF + 0x77f0#64) (outPtr := spF + 0x6950#64) (k := 1)
      hsp_al (by decide) hp1_len hcst1 hsp1 (hx1_1.trans (by rw [BitVec.add_assoc]; rfl))
      (hx8_1.trans (by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl)) hx17_1 hx19_1 hx23_1 hx29_1 (by rw [BitVec.add_assoc]; rfl)
      fun rbG2 rHat1Bs hcst2 hsp2 hx1_2 hx8_2 hx17_2 hx19_2 hx23_2 hx29_2 hpst2 hl1 hb1 hr1 => ?_)
  refine Reaches.mono_pre (by sep_frame; exact .rfl) (rhat_backedge hlinkBr hpst2 (Or.inr (Or.inl rfl)) ?_)
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_rhat_iter_ok rbG2 (inPtr := spF + 0x7870#64) (outPtr := spF + 0x6b50#64) (k := 2)
      hsp_al (by decide) hp2_len hcst2 hsp2 (hx1_2.trans (by rw [BitVec.add_assoc]; rfl))
      (hx8_2.trans (by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl)) hx17_2 hx19_2 hx23_2 hx29_2 (by rw [BitVec.add_assoc]; rfl)
      fun rbG3 rHat2Bs hcst3 hsp3 hx1_3 hx8_3 hx17_3 hx19_3 hx23_3 hx29_3 hpst3 hl2 hb2 hr2 => ?_)
  refine Reaches.mono_pre (by sep_frame; exact .rfl) (rhat_backedge hlinkBr hpst3 (Or.inr (Or.inr rfl)) ?_)
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_rhat_iter_ok rbG3 (inPtr := spF + 0x78f0#64) (outPtr := spF + 0x6d50#64) (k := 3)
      hsp_al (by decide) hp3_len hcst3 hsp3 (hx1_3.trans (by rw [BitVec.add_assoc]; rfl))
      (hx8_3.trans (by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl)) hx17_3 hx19_3 hx23_3 hx29_3 (by rw [BitVec.add_assoc]; rfl)
      fun rbG4 rHat3Bs _hcst4 hsp4 _hx1_4 _hx8_4 _hx17_4 _hx19_4 _hx23_4 hx29_4 hpst4 hl3 hb3 hr3 => ?_)
  refine Reaches.mono_pre (by sep_frame; exact .rfl) (rhat_fallthrough hlinkBr hpst4 ?_)
  refine Reaches.mono_pre (P' := (CodeAtomLoaded kyberDecapsNeonAtom pl ∗ RODataAtomLoaded zetaAtom pl) ∗ _)
    (by sep_frame; exact .rfl) (Reaches.mono_pre (sepConj_elim_right _ _) ?_)
  refine forget_ptsTo_at (addr := spF + 0x180#64) (bs := leBytes128 0x07060706030203020504050401000100#128) ?_
  refine forget_ptsTo_at (addr := spF + 0x190#64) (bs := leBytes128 0x03020302030203020100010001000100#128) ?_
  refine forget_ptsTo_at (addr := spF + 0x78f0#64) (bs := prf3) ?_
  refine forget_ptsTo_at (addr := spF + 0x7870#64) (bs := prf2) ?_
  refine forget_ptsTo_at (addr := spF + 0x77f0#64) (bs := prf1) ?_
  refine forget_ptsTo_at (addr := spF + 0x7770#64) (bs := prf0) ?_
  rw [AtomSep.Pure.leBytes128_length, AtomSep.Pure.leBytes128_length, hp0_len, hp1_len, hp2_len, hp3_len]
  refine rw_sep_norm (sp_uninit_split spF 0x180 16 16).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x7870 128 128).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x77f0 128 256).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x7770 128 384).symm ?_
  exact Reaches.mono_pre (by sep_perm) (hcont rbG4 rHat0Bs rHat1Bs rHat2Bs rHat3Bs hsp4 hx29_4
    ⟨hl0, hl1, hl2, hl3⟩ ⟨hb0, hb1, hb2, hb3⟩ ⟨hr0, hr1, hr2, hr3⟩)

/-- Steps `kyberDecapsNeonAtom` from **Boundary D2 (`+0x7688`)** to **Boundary D3 (`+0x9074`)**. -/
theorem step_decaps_cbd_r {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Kyber1024Placement pl) (hk : KeccakNeonContracts pl)
    (rb : MachineRegs) {spF : BitVec 64}
    {pkUnpackedBs tail32 r' : List (BitVec 8)} {Q : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 34800 ≤ 2 ^ 64)
    (hpkU : pkUnpackedBs.length = 0x2800) (htail : tail32.length = 32) (hr' : r'.length = 32)
    (hrb_sp : rb.sp = spF) (hrb_x26 : rb.x26 = spF + 0x6f50#64)
    (hrb_x29 : rb.x29 = spF + 0x8830#64)
    (hcont : ∀ (rbE : MachineRegs) (rHat0Bs rHat1Bs rHat2Bs rHat3Bs : List (BitVec 8)),
      rbE.sp = spF → rbE.x29 = spF + 0x8830#64 →
      rHat0Bs.length = 512 ∧ rHat1Bs.length = 512 ∧ rHat2Bs.length = 512 ∧ rHat3Bs.length = 512 →
      PolyBounded16 1664 (bytesToPoly16 rHat0Bs) ∧ PolyBounded16 1664 (bytesToPoly16 rHat1Bs) ∧
        PolyBounded16 1664 (bytesToPoly16 rHat2Bs) ∧ PolyBounded16 1664 (bytesToPoly16 rHat3Bs) →
      PolyRepresents (bytesToPoly16 rHat0Bs) (polyNtt (samplePolyCbd2 (shake256List 128 (r' ++ [0#8])))) ∧
      PolyRepresents (bytesToPoly16 rHat1Bs) (polyNtt (samplePolyCbd2 (shake256List 128 (r' ++ [1#8])))) ∧
      PolyRepresents (bytesToPoly16 rHat2Bs) (polyNtt (samplePolyCbd2 (shake256List 128 (r' ++ [2#8])))) ∧
      PolyRepresents (bytesToPoly16 rHat3Bs) (polyNtt (samplePolyCbd2 (shake256List 128 (r' ++ [3#8])))) →
      Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x9074#64)
        (Kyber1024LoadedCtx pl ∗ regsOwn rbE ∗ StackBelow spF 1136 ∗
          ptsToUninit (spF + 0x180#64) 0x20 ∗
          ptsToUninit (spF + 0x700#64) 0x1a0 ∗ kyberCbd2CstSlots spF ∗
          ptsToUninit (spF + 0xa60#64) 0x20 ∗
          ptsTo (spF + 0x10c0#64) .full pkUnpackedBs ∗ ptsToUninit (spF + 0x38c0#64) 0x20 ∗
          ptsToUninit (spF + 0x38e0#64) 0x200 ∗ ptsToUninit (spF + 0x3ae0#64) 0x2620 ∗
          ptsToUninit (spF + 0x6100#64) 0x620 ∗
          ptsTo (spF + 0x6720#64) .full r' ∗ ptsToUninit (spF + 0x6740#64) 0x10 ∗
          ptsTo (spF + 0x6750#64) .full rHat0Bs ∗ ptsTo (spF + 0x6950#64) .full rHat1Bs ∗
          ptsTo (spF + 0x6b50#64) .full rHat2Bs ∗ ptsTo (spF + 0x6d50#64) .full rHat3Bs ∗
          ptsToUninit (spF + 0x6f50#64) 0xa20 ∗
          ptsToUninit (spF + 0x8170#64) 0x3f0 ∗
          ptsToUninit (spF + 0x87e8#64) 8 ∗ Q) post) :
    Reaches onExit (pl.atomAddr kyberDecapsNeonAtom.id + 0x7688#64)
      (Kyber1024LoadedCtx pl ∗ regsOwn rb ∗ StackBelow spF 1136 ∗
        ptsTo (spF + 0x180#64) .full (leBytes128 0x07060706030203020504050401000100#128) ∗
        ptsTo (spF + 0x190#64) .full (leBytes128 0x03020302030203020100010001000100#128) ∗
        ptsToUninit (spF + 0x700#64) 0x300 ∗
        ptsTo (spF + 0xa60#64) .full r' ∗
        ptsToUninit (spF + 0x10c0#64) 0x2820 ∗
        ptsTo (spF + 0x38e0#64) .full pkUnpackedBs ∗ ptsTo (spF + 0x60e0#64) .full tail32 ∗
        ptsToUninit (spF + 0x6100#64) 0x1870 ∗
        ptsToUninit (spF + 0x8170#64) 0x3f0 ∗
        ptsToUninit (spF + 0x87e8#64) 8 ∗ Q) post := by
  rw [sp_uninit_split spF 0x700 0x1a0 0x160]
  dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_decaps_rhat_prf hpl hk rb hsp_al hsp_bnd hpkU htail hr' hrb_sp hrb_x26 hrb_x29
      fun rbP prf0 prf1 prf2 prf3 hp0 hp1 hp2 hp3 hspP hx19P hx23P hx29P => ?_)
  have hp0_len : prf0.length = 128 := hp0 ▸ shake256List_length 128 _
  have hp1_len : prf1.length = 128 := hp1 ▸ shake256List_length 128 _
  have hp2_len : prf2.length = 128 := hp2 ▸ shake256List_length 128 _
  have hp3_len : prf3.length = 128 := hp3 ▸ shake256List_length 128 _
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_decaps_rhat_gather rbP hsp_al hspP hx19P hx23P hx29P hp0_len hp1_len hp2_len hp3_len
      fun rbG0 hcst0 hsp0 hx1_0 hx8_0 hx17_0 hx19_0 hx23_0 hx29_0 => ?_)
  refine rw_sep_norm (sp_uninit_split spF 0x38e0 0x80 0x180).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x8400 0xe0 0x80).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x8380 0x80 0x160).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x81f0 0x190 0x1e0).symm ?_
  refine rw_sep_norm (sp_uninit_split spF 0x8170 0x80 0x370).symm ?_
  refine Reaches.mono_pre (P' := Kyber1024LoadedCtx pl ∗ _) (by sep_frame; exact .rfl) ?_
  refine Reaches.mono_pre (Entails.trans (sepConj_mono (ctx_code_and_zeta pl) (.refl _))
    (by sep_frame; exact .rfl)) ?_
  refine Reaches.mono_pre (by sep_frame; exact .rfl)
    (step_decaps_rhat_loop rbG0 hsp_al hp0_len hp1_len hp2_len hp3_len
      hcst0 hsp0 hx1_0 hx8_0 hx17_0 hx19_0 hx23_0 hx29_0
      fun rbG4 rHat0Bs rHat1Bs rHat2Bs rHat3Bs hsp4 hx29_4 hl hb hr => ?_)
  refine rw_sep_norm (sp_uninit_split spF 0x6f50 0x820 0x200).symm ?_
  subst hp0 hp1 hp2 hp3
  exact Reaches.mono_pre (by sep_perm) (hcont rbG4 rHat0Bs rHat1Bs rHat2Bs rHat3Bs hsp4 hx29_4 hl hb hr)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecapsCbdR
