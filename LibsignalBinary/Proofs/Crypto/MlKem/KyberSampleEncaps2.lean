/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2a -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2a

/-!
# Kyber-1024 Encaps `SampleNTT` Extra-Block Squeeze Iteration & WF Loop (`KyberSampleEncaps2`)

Proves one iteration (`+0x29bc -> +0x3780 | +0x29bc`) and the well-founded termination loop
(`+0x29bc -> +0x3780`) of the extra-block `SHAKE-128` squeeze / reject / counter-clamp body in
`kyberEncapsNeonAtom`, yielding `RowClampedInv rho i extra 256 256 256 256` at `+0x3780` under
`Shake128MatrixTerminates rho 4` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2

open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent MachineRegs Reaches
  regsOwn ptsToUninit
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.MLKEM (Shake128MatrixTerminates)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  KeccakState keccakF1600 keccakAbsorb keccakPermuteN
  parseRej12Candidates shake128FirstBlocks
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  shake128BlockAt_length parseRej12Candidates_shake128FirstBlocks_succ
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (lane64_dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom lane64_simdZip1_2d lane64_simdZip2_2d
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4 slots4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 (rejWrap_enc2_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp (
  rejClampEnc2Atom_sub
  clamp2ReadEnc clamp2WriteUninitEnc clamp2WrittenEnc rejClampEnc2_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (
  sp_off_no_wrap ptsToUninit_eq_uninit8Range
  rate21LanesAt fold_rate21LanesAt
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (
  rej_extra1_clamped RowClampedInv
  row_extra_budget_exists row_extra_lt_budget
  enter_seg_block step_keccak_block exit_keccak_block
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (
  shake128Seed shake128BlockAt_of_permute_succ
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakEnc (
  encK6Atom_sub encK6ExitMem encK6_ok
  encK7Atom_sub encK7ExitMem encK7_ok
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a (
  EncapsSampleCtx encRowScratchUninit
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0b (spDual spU16)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2a (
  EncPostSqueezeRegsLocal encExtraHdrVStateLocal encExtraLoopSpills
  ps_of_k6Keep ps_of_k7Keep ps_of_wrapKeep ps_of_clampKeep lane64_zext64_fin0
  encPreK6Atom encPreK6Atom_len encPreK6Atom_norel encPreK6Atom_align encPreK6Atom_sub
  encK6ToK7Atom encK6ToK7Atom_len encK6ToK7Atom_norel encK6ToK7Atom_align encK6ToK7Atom_sub
  encExtraSqzAtom encExtraSqzAtom_len encExtraSqzAtom_norel encExtraSqzAtom_align encExtraSqzAtom_sub
  rejWrapEnc2Atom_sub enter_sub3_block exit_wrap2_block exit_clamp2_done exit_clamp2_more
  fold_sqz4_168 bupd_sqz4_168_to_uninit cnts4_60c0_eq slots4_0a30_eq
)

attribute [local irreducible] keccakF1600 keccakAbsorb

/-! ## 1. One Extra-Block Squeeze, Reject, & Clamp Iteration (`+0x29bc -> +0x3780 | +0x29bc`) -/

private def encUnusedScratch62 (sp : BitVec 64) : SepProp :=
  spU16 sp 0x0f0 ∗ spU16 sp 0x100 ∗ spU16 sp 0x160 ∗ spU16 sp 0x170 ∗ spU16 sp 0x180 ∗ spU16 sp 0x190 ∗
  spU16 sp 0x1a0 ∗ spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗ spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗ spU16 sp 0x1f0 ∗
  spU16 sp 0x200 ∗ spU16 sp 0x210 ∗ spU16 sp 0x220 ∗ spU16 sp 0x230 ∗ spU16 sp 0x240 ∗ spU16 sp 0x250 ∗
  spU16 sp 0x260 ∗ spU16 sp 0x270 ∗ spU16 sp 0x280 ∗ spU16 sp 0x290 ∗ spU16 sp 0x2a0 ∗ spU16 sp 0x2b0 ∗
  spU16 sp 0x2c0 ∗ spU16 sp 0x2d0 ∗ spU16 sp 0x2e0 ∗ spU16 sp 0x2f0 ∗ spU16 sp 0x300 ∗ spU16 sp 0x310 ∗
  spU16 sp 0x320 ∗ spU16 sp 0x330 ∗ spU16 sp 0x340 ∗ spU16 sp 0x350 ∗ spU16 sp 0x360 ∗ spU16 sp 0x370 ∗
  spU16 sp 0x380 ∗ spU16 sp 0x390 ∗ spU16 sp 0x3a0 ∗ spU16 sp 0x3b0 ∗ spU16 sp 0x3c0 ∗ spU16 sp 0x3d0 ∗
  spU16 sp 0x3e0 ∗ spU16 sp 0x3f0 ∗ spU16 sp 0x400 ∗ spU16 sp 0x410 ∗ spU16 sp 0x420 ∗ spU16 sp 0x430 ∗
  spU16 sp 0x440 ∗ spU16 sp 0x450 ∗
  spU16 sp 0x500 ∗ spU16 sp 0x510 ∗ spU16 sp 0x520 ∗ spU16 sp 0x530 ∗ spU16 sp 0x540 ∗ spU16 sp 0x550 ∗
  spU16 sp 0x560 ∗ spU16 sp 0x570 ∗ spU16 sp 0x580 ∗ spU16 sp 0x590 ∗ spU16 sp 0x5a0 ∗ spU16 sp 0x5b0

private def encActiveLoopSpills (sp : BitVec 64) (p01_0 p01_1 p23_0 p23_1 : KeccakState) : SepProp :=
  spDual sp 0x470 p01_0 p01_1 20 ∗ spDual sp 0x480 p01_0 p01_1 0 ∗ spDual sp 0x490 p01_0 p01_1 16 ∗
  spDual sp 0x4a0 p23_0 p23_1 0 ∗ spDual sp 0x4b0 p01_0 p01_1 10 ∗ spDual sp 0x4c0 p01_0 p01_1 11 ∗
  spDual sp 0x4d0 p01_0 p01_1 8 ∗ spDual sp 0x4f0 p01_0 p01_1 21 ∗ spDual sp 0x6d0 p23_0 p23_1 22 ∗
  spDual sp 0x6e0 p01_0 p01_1 5 ∗ spDual sp 0x6f0 p23_0 p23_1 17 ∗ spDual sp 0x710 p23_0 p23_1 18 ∗
  spDual sp 0x720 p01_0 p01_1 17 ∗ spDual sp 0x730 p01_0 p01_1 6 ∗ spDual sp 0x740 p01_0 p01_1 12 ∗
  spDual sp 0x750 p01_0 p01_1 18 ∗ spDual sp 0x760 p01_0 p01_1 14 ∗ spDual sp 0x790 p23_0 p23_1 15 ∗
  spDual sp 0x7a0 p23_0 p23_1 16 ∗ spDual sp 0x7b0 p23_0 p23_1 7 ∗ spDual sp 0x7c0 p23_0 p23_1 8 ∗
  spDual sp 0x7f0 p23_0 p23_1 11 ∗ spDual sp 0x810 p23_0 p23_1 23 ∗ spDual sp 0x820 p01_0 p01_1 23 ∗
  spDual sp 0x840 p23_0 p23_1 2 ∗ spDual sp 0x850 p01_0 p01_1 15 ∗ spDual sp 0x860 p01_0 p01_1 1 ∗
  spDual sp 0x870 p23_0 p23_1 10 ∗ spDual sp 0x880 p23_0 p23_1 1 ∗ spDual sp 0x890 p01_0 p01_1 19 ∗
  spDual sp 0x8a0 p01_0 p01_1 7 ∗ spDual sp 0x8b0 p01_0 p01_1 13 ∗ spDual sp 0x8c0 p01_0 p01_1 22 ∗
  spDual sp 0x8d0 p23_0 p23_1 3 ∗ spDual sp 0x8e0 p23_0 p23_1 5 ∗ spDual sp 0x930 p01_0 p01_1 9 ∗
  spDual sp 0x940 p23_0 p23_1 24 ∗ spDual sp 0x950 p01_0 p01_1 3 ∗ spDual sp 0x960 p01_0 p01_1 24 ∗
  spDual sp 0x970 p23_0 p23_1 9 ∗ spDual sp 0x980 p23_0 p23_1 4 ∗ spDual sp 0x990 p01_0 p01_1 2 ∗
  spDual sp 0x9a0 p01_0 p01_1 4 ∗
  spU16 sp 0x460 ∗ spU16 sp 0x4e0 ∗
  spU16 sp 0x5c0 ∗ spU16 sp 0x5d0 ∗ spU16 sp 0x5e0 ∗ spU16 sp 0x5f0 ∗ spU16 sp 0x600 ∗ spU16 sp 0x610 ∗
  spU16 sp 0x620 ∗ spU16 sp 0x630 ∗ spU16 sp 0x640 ∗ spU16 sp 0x650 ∗ spU16 sp 0x660 ∗ spU16 sp 0x670 ∗
  spU16 sp 0x680 ∗ spU16 sp 0x690 ∗ spU16 sp 0x6a0 ∗ spU16 sp 0x6b0 ∗ spU16 sp 0x6c0 ∗
  spU16 sp 0x700 ∗ spU16 sp 0x770 ∗ spU16 sp 0x780 ∗ spU16 sp 0x7d0 ∗
  spU16 sp 0x830 ∗ spU16 sp 0x8f0 ∗ spU16 sp 0x900 ∗ spU16 sp 0x910 ∗ spU16 sp 0x920

private def encActiveScratchUninit (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x460#64) 16 ∗ ptsToUninit (sp + 0x470#64) 16 ∗ ptsToUninit (sp + 0x480#64) 16 ∗
  ptsToUninit (sp + 0x490#64) 16 ∗ ptsToUninit (sp + 0x4a0#64) 16 ∗ ptsToUninit (sp + 0x4b0#64) 16 ∗
  ptsToUninit (sp + 0x4c0#64) 16 ∗ ptsToUninit (sp + 0x4d0#64) 16 ∗ ptsToUninit (sp + 0x4e0#64) 16 ∗
  ptsToUninit (sp + 0x4f0#64) 16 ∗
  ptsToUninit (sp + 0x5c0#64) 16 ∗ ptsToUninit (sp + 0x5d0#64) 16 ∗ ptsToUninit (sp + 0x5e0#64) 16 ∗
  ptsToUninit (sp + 0x5f0#64) 16 ∗ ptsToUninit (sp + 0x600#64) 16 ∗ ptsToUninit (sp + 0x610#64) 16 ∗
  ptsToUninit (sp + 0x620#64) 16 ∗ ptsToUninit (sp + 0x630#64) 16 ∗ ptsToUninit (sp + 0x640#64) 16 ∗
  ptsToUninit (sp + 0x650#64) 16 ∗ ptsToUninit (sp + 0x660#64) 16 ∗ ptsToUninit (sp + 0x670#64) 16 ∗
  ptsToUninit (sp + 0x680#64) 16 ∗ ptsToUninit (sp + 0x690#64) 16 ∗ ptsToUninit (sp + 0x6a0#64) 16 ∗
  ptsToUninit (sp + 0x6b0#64) 16 ∗ ptsToUninit (sp + 0x6c0#64) 16 ∗ ptsToUninit (sp + 0x6d0#64) 16 ∗
  ptsToUninit (sp + 0x6e0#64) 16 ∗ ptsToUninit (sp + 0x6f0#64) 16 ∗ ptsToUninit (sp + 0x700#64) 16 ∗
  ptsToUninit (sp + 0x710#64) 16 ∗ ptsToUninit (sp + 0x720#64) 16 ∗ ptsToUninit (sp + 0x730#64) 16 ∗
  ptsToUninit (sp + 0x740#64) 16 ∗ ptsToUninit (sp + 0x750#64) 16 ∗ ptsToUninit (sp + 0x760#64) 16 ∗
  ptsToUninit (sp + 0x770#64) 16 ∗ ptsToUninit (sp + 0x780#64) 16 ∗ ptsToUninit (sp + 0x790#64) 16 ∗
  ptsToUninit (sp + 0x7a0#64) 16 ∗ ptsToUninit (sp + 0x7b0#64) 16 ∗ ptsToUninit (sp + 0x7c0#64) 16 ∗
  ptsToUninit (sp + 0x7d0#64) 16 ∗ ptsToUninit (sp + 0x7f0#64) 16 ∗ ptsToUninit (sp + 0x810#64) 16 ∗
  ptsToUninit (sp + 0x820#64) 16 ∗ ptsToUninit (sp + 0x830#64) 16 ∗ ptsToUninit (sp + 0x840#64) 16 ∗
  ptsToUninit (sp + 0x850#64) 16 ∗ ptsToUninit (sp + 0x860#64) 16 ∗ ptsToUninit (sp + 0x870#64) 16 ∗
  ptsToUninit (sp + 0x880#64) 16 ∗ ptsToUninit (sp + 0x890#64) 16 ∗ ptsToUninit (sp + 0x8a0#64) 16 ∗
  ptsToUninit (sp + 0x8b0#64) 16 ∗ ptsToUninit (sp + 0x8c0#64) 16 ∗ ptsToUninit (sp + 0x8d0#64) 16 ∗
  ptsToUninit (sp + 0x8e0#64) 16 ∗ ptsToUninit (sp + 0x8f0#64) 16 ∗ ptsToUninit (sp + 0x900#64) 16 ∗
  ptsToUninit (sp + 0x910#64) 16 ∗ ptsToUninit (sp + 0x920#64) 16 ∗ ptsToUninit (sp + 0x930#64) 16 ∗
  ptsToUninit (sp + 0x940#64) 16 ∗ ptsToUninit (sp + 0x950#64) 16 ∗ ptsToUninit (sp + 0x960#64) 16 ∗
  ptsToUninit (sp + 0x970#64) 16 ∗ ptsToUninit (sp + 0x980#64) 16 ∗ ptsToUninit (sp + 0x990#64) 16 ∗
  ptsToUninit (sp + 0x9a0#64) 16

private theorem encExtraLoopSpills_eq_active (sp : BitVec 64)
    (p01_0 p01_1 p23_0 p23_1 : KeccakState) :
    encExtraLoopSpills sp p01_0 p01_1 p23_0 p23_1 =
      (encActiveLoopSpills sp p01_0 p01_1 p23_0 p23_1 ∗ encUnusedScratch62 sp) := by
  apply AtomSep.Entails.antisymm <;> (unfold encExtraLoopSpills encActiveLoopSpills encUnusedScratch62; sep_perm)

private theorem encRowScratchUninit_eq_active (sp : BitVec 64) :
    encRowScratchUninit sp = (encActiveScratchUninit sp ∗ encUnusedScratch62 sp) := by
  apply AtomSep.Entails.antisymm <;>
    (unfold encRowScratchUninit encActiveScratchUninit encUnusedScratch62 spU16; sep_perm)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
/-- Single iteration of the extra-block `SHAKE-128` loop (`+0x29bc -> +0x3780 | +0x29bc`). -/
theorem enc_extra_iter_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {rho : List (BitVec 8)} {i b d0 d1 d2 d3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0))
    (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2))
    (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3))
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hps : EncPostSqueezeRegsLocal pl sp fp i rb)
    (hv : encExtraHdrVStateLocal rb
      (keccakPermuteN (b + 2) s0_0) (keccakPermuteN (b + 2) s1_0)
      (keccakPermuteN (b + 2) s2_0) (keccakPermuteN (b + 2) s3_0))
    (hinv : RowClampedInv rho i b d0 d1 d2 d3 h0 h1 h2 h3)
    (hcontDone : ∀ (rb' : MachineRegs) (h0' h1' h2' h3' : List (BitVec 16)),
      EncPostSqueezeRegsLocal pl sp fp i rb' →
      RowClampedInv rho i (b + 1) 256 256 256 256 h0' h1' h2' h3' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3780#64)
        (ctx ∗ (regsOwn rb' ∗
          (encRowScratchUninit sp ∗
           cnts4 (sp + 0x60c0#64) 256 256 256 256 ∗
           slots4 (sp + 0x0a30#64) h0' h1' h2' h3' ∗
           ptsToUninit (sp + 0x68c0#64) 672 ∗ R))) post)
    (hcontMore : ∀ (rb' : MachineRegs) (d0' d1' d2' d3' : Nat) (h0' h1' h2' h3' : List (BitVec 16)),
      EncPostSqueezeRegsLocal pl sp fp i rb' →
      encExtraHdrVStateLocal rb'
        (keccakPermuteN (b + 3) s0_0) (keccakPermuteN (b + 3) s1_0)
        (keccakPermuteN (b + 3) s2_0) (keccakPermuteN (b + 3) s3_0) →
      (d0' < 256 ∨ d1' < 256 ∨ d2' < 256 ∨ d3' < 256) →
      RowClampedInv rho i (b + 1) d0' d1' d2' d3' h0' h1' h2' h3' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64)
        (ctx ∗ (regsOwn rb' ∗
          (encExtraLoopSpills sp
             (keccakPermuteN (b + 3) s0_0) (keccakPermuteN (b + 3) s1_0)
             (keccakPermuteN (b + 3) s2_0) (keccakPermuteN (b + 3) s3_0) ∗
           cnts4 (sp + 0x60c0#64) d0' d1' d2' d3' ∗
           slots4 (sp + 0x0a30#64) h0' h1' h2' h3' ∗
           ptsToUninit (sp + 0x68c0#64) 672 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64)
      (ctx ∗ (regsOwn rb ∗
        (encExtraLoopSpills sp
           (keccakPermuteN (b + 2) s0_0) (keccakPermuteN (b + 2) s1_0)
           (keccakPermuteN (b + 2) s2_0) (keccakPermuteN (b + 2) s3_0) ∗
         cnts4 (sp + 0x60c0#64) d0 d1 d2 d3 ∗
         slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗
         ptsToUninit (sp + 0x68c0#64) 672 ∗ R))) post := by
  have hsp9b0 : sp.toNat + 0x9b0 ≤ 2 ^ 64 := by omega
  have hsp990 : sp.toNat + 0x990 ≤ 2 ^ 64 := by omega
  set p0 := keccakPermuteN (b + 2) s0_0
  set p1 := keccakPermuteN (b + 2) s1_0
  set p2 := keccakPermuteN (b + 2) s2_0
  set p3 := keccakPermuteN (b + 2) s3_0
  obtain ⟨hp0_succ, hblk0⟩ := shake128BlockAt_of_permute_succ (n := b + 2) (s := p0)
    (congrArg (keccakPermuteN (b + 2)) hs0)
  obtain ⟨hp1_succ, hblk1⟩ := shake128BlockAt_of_permute_succ (n := b + 2) (s := p1)
    (congrArg (keccakPermuteN (b + 2)) hs1)
  obtain ⟨hp2_succ, hblk2⟩ := shake128BlockAt_of_permute_succ (n := b + 2) (s := p2)
    (congrArg (keccakPermuteN (b + 2)) hs2)
  obtain ⟨hp3_succ, hblk3⟩ := shake128BlockAt_of_permute_succ (n := b + 2) (s := p3)
    (congrArg (keccakPermuteN (b + 2)) hs3)
  rw [← hs0] at hp0_succ; rw [← hs1] at hp1_succ; rw [← hs2] at hp2_succ; rw [← hs3] at hp3_succ
  -- 1. Step `encPreK6Atom` (`+0x29bc -> +0x2a08`):
  have hps0 := hps
  rcases hps with ⟨hsp, hx1, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  rcases hv with ⟨hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv11, hv13, hv14, hv15,
    hv16, hv17, hv18, hv20, hv21, hv22, hv23, hv25, hv26, hv28, hv29, hv30, hv31⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hsp hx1 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29
  dsimp only at hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9 hv11 hv13 hv14 hv15
  dsimp only at hv16 hv17 hv18 hv20 hv21 hv22 hv23 hv25 hv26 hv28 hv29 hv30 hv31
  cases hsp.symm
  subst hv0 hv1 hv2 hv3 hv4 hv5 hv6 hv7 hv8 hv9 hv11 hv13 hv14 hv15
  subst hv16 hv17 hv18 hv20 hv21 hv22 hv23 hv25 hv26 hv28 hv29 hv30 hv31
  rw [encExtraLoopSpills_eq_active]
  unfold encActiveLoopSpills spDual spU16
  flat_sp
  refine enter_seg_block 0x29bc hctx.code (encPreK6Atom_sub pl) ?_
  sym_sample_seg encPreK6Atom encPreK6Atom_len encPreK6Atom_norel encPreK6Atom_align hsp16 to 0x4c
  refine bind_regs_code fun rbK6 hrbK6 => ?_
  exit_seg 0x29bc 0x4c
  flat_sp
  -- 2. Step `encK6_ok` (`+0x2a08 -> +0x2d40`):
  prep_sp16 sp [0x850] [0x830, 0x860, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x930, 0x950, 0x960, 0x990, 0x9a0]
  refine step_keccak_block 0x2a08 hctx.code hctx.keccakRc (encK6Atom_sub pl) rfl (by decide)
    fun plSub6 hplSub6 hrcSub6 => ?_
  refine encK6_ok hsp16 hsp9b0 p0 p1
    (by rw [hrbK6]) (by rw [hrbK6, hrcSub6]; exact hx21) (by rw [hrbK6])
    (by rw [hrbK6]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rbA6 hk6 _ hvA6 => ?_
  refine exit_keccak_block 0x2a08 0x338 hplSub6 ?_
  have hpsK6 : EncPostSqueezeRegsLocal pl sp fp i rbK6 := by
    rw [hrbK6]; exact hps0
  have hpsA6 : EncPostSqueezeRegsLocal pl sp fp i rbA6 := ps_of_k6Keep hpsK6 hk6
  have hpsA6_cp := hpsA6
  rcases hpsA6 with ⟨hspA6, hx1A6, hx19A6, hx20A6, hx21A6, hx22A6, hx23A6, hx24A6, hx25A6, hx26A6, hx27A6, hx29A6⟩
  rcases hvA6 with ⟨w6_0, w6_1, w6_2, w6_3, w6_4, w6_5, w6_6, w6_7, w6_8, w6_9, w6_10, w6_11,
    w6_12, w6_13, w6_14, w6_15, w6_16, w6_17, w6_18, w6_19, w6_20, w6_21, w6_22, w6_23⟩
  rcases rbA6 with ⟨bx0, bx1, bx2, bx3, bx4, bx5, bx6, bx7, bx8, bx9, bx10, bx11, bx12, bx13, bx14, bx15,
    bx16, bx17, bx18, bx19, bx20, bx21, bx22, bx23, bx24, bx25, bx26, bx27, bx28, bx29, bx30, brsp, bpst, bfpsr, bsv⟩
  rcases bsv with ⟨bv0, bv1, bv2, bv3, bv4, bv5, bv6, bv7, bv8, bv9, bv10, bv11, bv12, bv13, bv14, bv15,
    bv16, bv17, bv18, bv19, bv20, bv21, bv22, bv23, bv24, bv25, bv26, bv27, bv28, bv29, bv30, bv31⟩
  dsimp only at hspA6 hx21A6
  dsimp only at w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 w6_9 w6_10 w6_11
  dsimp only at w6_12 w6_13 w6_14 w6_15 w6_16 w6_17 w6_18 w6_19 w6_20 w6_21 w6_22 w6_23
  cases hspA6.symm
  subst w6_0 w6_1 w6_2 w6_3 w6_4 w6_5 w6_6 w6_7 w6_8 w6_9 w6_10 w6_11
  subst w6_12 w6_13 w6_14 w6_15 w6_16 w6_17 w6_18 w6_19 w6_20 w6_21 w6_22 w6_23
  -- 3. Step `encK6ToK7Atom` (`+0x2d40 -> +0x2e8c`):
  unfold encK6ExitMem
  flat_sp
  refine enter_seg_block 0x2d40 hctx.code (encK6ToK7Atom_sub pl) ?_
  sym_sample_seg encK6ToK7Atom encK6ToK7Atom_len encK6ToK7Atom_norel encK6ToK7Atom_align hsp16 to 0x14c
  refine bind_regs_code fun rbK7 hrbK7 => ?_
  exit_seg 0x2d40 0x14c
  flat_sp
  -- 4. Step `encK7_ok` (`+0x2e8c -> +0x31c8`):
  prep_sp16 sp [0x840, 0x870, 0x880, 0x8d0, 0x8e0, 0x970, 0x980] [0x830, 0x8f0, 0x900, 0x910, 0x920, 0x940]
  refine step_keccak_block 0x2e8c hctx.code hctx.keccakRc (encK7Atom_sub pl) rfl (by decide)
    fun plSub7 hplSub7 hrcSub7 => ?_
  refine encK7_ok hsp16 hsp990 p2 p3
    (by rw [hrbK7]) (by rw [hrbK7, hrcSub7]; exact hx21A6) (by rw [hrbK7])
    (by rw [hrbK7]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    fun rbA7 hk7 _ hvA7 => ?_
  refine exit_keccak_block 0x2e8c 0x33c hplSub7 ?_
  have hpsK7 : EncPostSqueezeRegsLocal pl sp fp i rbK7 := by
    rw [hrbK7]; exact hpsA6_cp
  obtain ⟨hpsA7, hx8A7, hx9A7⟩ := ps_of_k7Keep hpsK7 hk7
  rw [hrbK7] at hx8A7 hx9A7
  rcases hpsA7 with ⟨hspA7, hx1A7, hx19A7, hx20A7, hx21A7, hx22A7, hx23A7, hx24A7, hx25A7, hx26A7, hx27A7, hx29A7⟩
  rcases hvA7 with ⟨w7_0, w7_1, w7_2, w7_3, w7_4, w7_5, w7_6, w7_7, w7_8, w7_9, w7_10, w7_11,
    w7_12, w7_13, w7_14, w7_15, w7_16, w7_17⟩
  rcases rbA7 with ⟨cx0, cx1, cx2, cx3, cx4, cx5, cx6, cx7, cx8, cx9, cx10, cx11, cx12, cx13, cx14, cx15,
    cx16, cx17, cx18, cx19, cx20, cx21, cx22, cx23, cx24, cx25, cx26, cx27, cx28, cx29, cx30, crsp, cpst, cfpsr, csv⟩
  rcases csv with ⟨cv0, cv1, cv2, cv3, cv4, cv5, cv6, cv7, cv8, cv9, cv10, cv11, cv12, cv13, cv14, cv15,
    cv16, cv17, cv18, cv19, cv20, cv21, cv22, cv23, cv24, cv25, cv26, cv27, cv28, cv29, cv30, cv31⟩
  dsimp only at hspA7 hx1A7 hx19A7 hx20A7 hx21A7 hx22A7 hx23A7 hx24A7 hx25A7 hx26A7 hx27A7 hx29A7 hx8A7 hx9A7
  dsimp only at w7_0 w7_1 w7_2 w7_3 w7_4 w7_5 w7_6 w7_7 w7_8 w7_9 w7_10 w7_11 w7_12 w7_13 w7_14 w7_15 w7_16 w7_17
  cases hspA7.symm
  subst hx8A7 hx9A7 hx22A7 hx23A7 hx24A7
  subst w7_0 w7_1 w7_2 w7_3 w7_4 w7_5 w7_6 w7_7 w7_8 w7_9 w7_10 w7_11 w7_12 w7_13 w7_14 w7_15 w7_16 w7_17
  -- 5. Step `encExtraSqzAtom` (`+0x31c8 -> +0x3370`, 4 × 168-B rate-21 extraction to `sp + 0x68c0`):
  have hu84 : ptsToUninit (sp + 0x68c0#64) 672 =
      KyberSampleStep0.uninit8Range sp 0x68c0 84 :=
    ptsToUninit_eq_uninit8Range (sp := sp) 0x68c0 84 (by decide)
  simp only [KyberSampleStep0.uninit8Range, Nat.reduceAdd] at hu84
  rw [hu84]; clear hu84
  unfold encK7ExitMem KyberSampleKeccakEnc.encK7Mem
  flat_sp
  refine enter_seg_block 0x31c8 hctx.code (encExtraSqzAtom_sub pl) ?_
  sym_sqz_seg encExtraSqzAtom encExtraSqzAtom_len encExtraSqzAtom_norel encExtraSqzAtom_align hsp16 to 0x1a8
  refine bind_regs_code fun rbSqz hrbSqz => ?_
  exit_seg 0x31c8 0x1a8
  flat_sp
  dsimp +zetaDelta only
  simp only [
    lane64_simdZip1_2d, lane64_simdZip2_2d,
    lane64_dualLane, lane64_zext64_fin0,
    Fin.val_zero, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte]
  pull_sp8_group sp 0x68c0 21
  change Reaches onExit _ (ctx ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x68c0 (keccakF1600 p0) ∗ _))) post
  rw [fold_rate21LanesAt, hblk0]
  pull_sp8_group sp 0x6968 21
  change Reaches onExit _ (ctx ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x6968 (keccakF1600 p1) ∗ _))) post
  rw [fold_rate21LanesAt, hblk1]
  pull_sp8_group sp 0x6a10 21
  change Reaches onExit _ (ctx ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x6a10 (keccakF1600 p2) ∗ _))) post
  rw [fold_rate21LanesAt, hblk2]
  pull_sp8_group sp 0x6ab8 21
  change Reaches onExit _ (ctx ∗ (regsOwn rbSqz ∗ (rate21LanesAt sp 0x6ab8 (keccakF1600 p3) ∗ _))) post
  rw [fold_rate21LanesAt, hblk3]
  have hps_sqz : EncPostSqueezeRegsLocal pl sp fp i rbSqz := by
    rw [hrbSqz]
    exact ⟨rfl, hx1A7, hx19A7, hx20A7, hx21A7, rfl, by dsimp only; bv_omega, rfl,
           hx25A7, hx26A7, hx27A7, hx29A7⟩
  -- 6. Step `rejWrap_enc2_ok` (`+0x3370 -> +0x36a4`):
  rw [cnts4_60c0_eq sp d0 d1 d2 d3, slots4_0a30_eq sp h0 h1 h2 h3]
  flat_sp
  pull_sp_group sp [0x0a30, 0x0c50, 0x0e70, 0x1090]
  rw [← slots4_0a30_eq sp h0 h1 h2 h3]
  pull_sp_group sp [0x68c0, 0x6968, 0x6a10, 0x6ab8]
  rw [fold_sqz4_168]
  pull_sp_group sp [0x60c0, 0x60c8, 0x60d0, 0x60d8]
  rw [← cnts4_60c0_eq sp d0 d1 d2 d3]
  refine enter_sub3_block 0x3370 hctx.code (rejWrapEnc2Atom_sub pl) ?_
  refine rejWrap_enc2_ok
    (sp_off_no_wrap hspBnd (by decide)) (sp_off_no_wrap hspBnd (by decide))
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
    hinv.1.1 hinv.2.1.1 hinv.2.2.1.1 hinv.2.2.2.1
    (by rw [hrbSqz]) (by rw [hrbSqz]; dsimp only; bv_omega) (by rw [hrbSqz]; exact hx26A7)
    (by rw [hrbSqz]; exact hx19A7) (by rw [hrbSqz]; exact hx27A7)
    fun rbW hkW hr0 hr1 hr2 hr3 => ?_
  refine exit_wrap2_block 0x3370 0x334 ?_
  refine bupd_sqz4_168_to_uninit
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _)
    (shake128BlockAt_length _ _) (shake128BlockAt_length _ _) ?_
  have hpsW : EncPostSqueezeRegsLocal pl sp fp i rbW := ps_of_wrapKeep hps_sqz hkW
  have hsimdW : rbW.simd = rbSqz.simd := hkW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  -- 7. Step `rejClampEnc2_ok` (`+0x36a4 -> +0x3780 | +0x29bc`):
  rw [cnts4_60c0_eq sp]
  flat_sp
  pull_sp_group sp [0x470, 0x480, 0x490, 0x4b0, 0x4c0, 0x4d0, 0x4f0, 0x6d0, 0x720, 0x740, 0x750, 0x820, 0x860, 0x8a0, 0x8b0, 0x8c0, 0x930, 0x960, 0x990, 0x9a0]
  change Reaches onExit _ (ctx ∗ (regsOwn rbW ∗ (clamp2ReadEnc sp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ∗ _))) post
  prep_sp16 sp [] [0x4a0, 0x710, 0x790, 0x7a0, 0x7c0, 0x7f0, 0x810, 0x940]
  change Reaches onExit _ (ctx ∗ (regsOwn rbW ∗ (clamp2WriteUninitEnc sp ∗ _))) post
  pull_sp_group sp [0x60c0, 0x60c8, 0x60d0, 0x60d8]
  rw [← cnts4_60c0_eq sp]
  refine enter_sub3_block 0x36a4 hctx.code (rejClampEnc2Atom_sub pl) ?_
  refine rejClampEnc2_ok hsp16 hr0 hr1 hr2 hr3 hpsW.1 hpsW.2.2.2.2.2.2.2.2.1
    (fun rbD hkD _ hc0 hc1 hc2 hc3 => ?_)
    (fun rbM hkM hsimdM hltM _ _ _ _ => ?_)
  · -- `hcontDone` (`+0x3780`, all 4 lanes reached 256):
    refine exit_clamp2_done 0x36a4 0xdc ?_
    rw [← parseRej12Candidates_shake128FirstBlocks_succ] at hc0 hc1 hc2 hc3
    unfold clamp2WrittenEnc clamp2ReadEnc
    flat_sp
    prep_sp16 sp [] [0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7d0, 0x7f0, 0x810, 0x820, 0x830, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x940, 0x950, 0x960, 0x970, 0x980, 0x990, 0x9a0]
    change Reaches onExit _ (ctx ∗ (regsOwn rbD ∗ (encActiveScratchUninit sp ∗ _))) post
    have hDone := hcontDone rbD _ _ _ _ (ps_of_clampKeep hpsW hkD) ⟨hc0, hc1, hc2, hc3⟩
    rw [encRowScratchUninit_eq_active] at hDone
    refine AtomSep.Reaches.mono_pre ?_ hDone
    sep_perm
  · -- `hcontMore` (`+0x29bc`, next extra-block iteration `b + 1`):
    refine exit_clamp2_more 0x36a4 0xce8 (by decide) ?_
    have hvM : encExtraHdrVStateLocal rbM
        (keccakPermuteN (b + 3) s0_0) (keccakPermuteN (b + 3) s1_0)
        (keccakPermuteN (b + 3) s2_0) (keccakPermuteN (b + 3) s3_0) := by
      rw [← hp0_succ, ← hp1_succ, ← hp2_succ, ← hp3_succ]
      unfold encExtraHdrVStateLocal
      rw [hsimdM, hsimdW, hrbSqz]
      dsimp +zetaDelta only [KyberSampleClamp.clamp2Simd]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold clamp2WrittenEnc clamp2ReadEnc
    rw [hsimdW, hrbSqz]
    dsimp +zetaDelta only
    rw [hp0_succ, hp1_succ, hp2_succ, hp3_succ]
    flat_sp
    prep_sp16 sp [0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4f0, 0x6d0, 0x6e0, 0x6f0, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7f0, 0x810, 0x820, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x930, 0x940, 0x950, 0x960, 0x970, 0x980, 0x990, 0x9a0] [0x460, 0x4e0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x700, 0x770, 0x780, 0x7d0, 0x830, 0x8f0, 0x900, 0x910, 0x920]
    change Reaches onExit _ (ctx ∗ (regsOwn rbM ∗
      (encActiveLoopSpills sp
        (keccakPermuteN (b + 3) s0_0) (keccakPermuteN (b + 3) s1_0)
        (keccakPermuteN (b + 3) s2_0) (keccakPermuteN (b + 3) s3_0) ∗ _))) post
    have hMore := hcontMore rbM _ _ _ _ _ _ _ _ (ps_of_clampKeep hpsW hkM) hvM hltM
        ⟨rej_extra1_clamped i 0 b hinv.1 rfl,
         rej_extra1_clamped i 1 b hinv.2.1 rfl,
         rej_extra1_clamped i 2 b hinv.2.2.1 rfl,
         rej_extra1_clamped i 3 b hinv.2.2.2 rfl⟩
    rw [encExtraLoopSpills_eq_active] at hMore
    refine AtomSep.Reaches.mono_pre ?_ hMore
    sep_perm

/-! ## 2. Well-Founded Extra-Block `while` Loop (`+0x29bc -> +0x3780`) -/

private theorem enc_extra_loop_from {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {rho : List (BitVec 8)} {i W : Nat}
    (hW : ∀ j < 4,
      256 ≤ (parseRej12Candidates
        (shake128FirstBlocks (shake128Seed rho i j) (W + 3))).length)
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0))
    (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2))
    (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3))
    {post : BitVec 64 → SepProp}
    (hcont : ∀ (rb' : MachineRegs) (extra : Nat) (h0' h1' h2' h3' : List (BitVec 16)),
      EncPostSqueezeRegsLocal pl sp fp i rb' →
      RowClampedInv rho i extra 256 256 256 256 h0' h1' h2' h3' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3780#64)
        (ctx ∗ (regsOwn rb' ∗
          (encRowScratchUninit sp ∗
           cnts4 (sp + 0x60c0#64) 256 256 256 256 ∗
           slots4 (sp + 0x0a30#64) h0' h1' h2' h3' ∗
           ptsToUninit (sp + 0x68c0#64) 672 ∗ R))) post) :
    ∀ (fuel b d0 d1 d2 d3 : Nat) (h0 h1 h2 h3 : List (BitVec 16)) (rb : MachineRegs),
      W - b ≤ fuel →
      EncPostSqueezeRegsLocal pl sp fp i rb →
      encExtraHdrVStateLocal rb
        (keccakPermuteN (b + 2) s0_0) (keccakPermuteN (b + 2) s1_0)
        (keccakPermuteN (b + 2) s2_0) (keccakPermuteN (b + 2) s3_0) →
      (d0 < 256 ∨ d1 < 256 ∨ d2 < 256 ∨ d3 < 256) →
      RowClampedInv rho i b d0 d1 d2 d3 h0 h1 h2 h3 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64)
        (ctx ∗ (regsOwn rb ∗
          (encExtraLoopSpills sp
             (keccakPermuteN (b + 2) s0_0) (keccakPermuteN (b + 2) s1_0)
             (keccakPermuteN (b + 2) s2_0) (keccakPermuteN (b + 2) s3_0) ∗
           cnts4 (sp + 0x60c0#64) d0 d1 d2 d3 ∗
           slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗
           ptsToUninit (sp + 0x68c0#64) 672 ∗ R))) post := by
  intro fuel
  induction fuel with
  | zero =>
    intro b d0 d1 d2 d3 h0 h1 h2 h3 rb hfuel _ _ hlt hinv
    have hb_lt : b < W := row_extra_lt_budget hW hinv (by omega)
    omega
  | succ fuel' ih =>
    intro b d0 d1 d2 d3 h0 h1 h2 h3 rb hfuel hps hv hlt hinv
    have hb_lt : b < W := row_extra_lt_budget hW hinv (by omega)
    exact enc_extra_iter_ok hctx hsp16 hspBnd hs0 hs1 hs2 hs3 hps hv hinv
      (fun rb' h0' h1' h2' h3' hps' hinv' => hcont rb' (b + 1) h0' h1' h2' h3' hps' hinv')
      (fun rb' d0' d1' d2' d3' h0' h1' h2' h3' hps' hv' hlt' hinv' =>
        ih (b + 1) d0' d1' d2' d3' h0' h1' h2' h3' rb' (by omega) hps' hv' hlt' hinv')

/-- Full well-founded extra-block `while` loop (`+0x29bc -> +0x3780`) under
    `Shake128MatrixTerminates rho 4`. -/
theorem enc_extra_loop_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {rho : List (BitVec 8)} (hmat : Shake128MatrixTerminates rho 4) (hrho : rho.length = 32)
    {i : Nat} (hi : i < 4)
    {d0 d1 d2 d3 : Nat} {h0 h1 h2 h3 : List (BitVec 16)}
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0))
    (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2))
    (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3))
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hps : EncPostSqueezeRegsLocal pl sp fp i rb)
    (hv : encExtraHdrVStateLocal rb
      (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
      (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0))
    (hlt : d0 < 256 ∨ d1 < 256 ∨ d2 < 256 ∨ d3 < 256)
    (hinv : RowClampedInv rho i 0 d0 d1 d2 d3 h0 h1 h2 h3)
    (hcont : ∀ (rb' : MachineRegs) (extra : Nat) (h0' h1' h2' h3' : List (BitVec 16)),
      EncPostSqueezeRegsLocal pl sp fp i rb' →
      RowClampedInv rho i extra 256 256 256 256 h0' h1' h2' h3' →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3780#64)
        (ctx ∗ (regsOwn rb' ∗
          (encRowScratchUninit sp ∗
           cnts4 (sp + 0x60c0#64) 256 256 256 256 ∗
           slots4 (sp + 0x0a30#64) h0' h1' h2' h3' ∗
           ptsToUninit (sp + 0x68c0#64) 672 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64)
      (ctx ∗ (regsOwn rb ∗
        (encExtraLoopSpills sp
           (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0)
           (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) ∗
         cnts4 (sp + 0x60c0#64) d0 d1 d2 d3 ∗
         slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗
         ptsToUninit (sp + 0x68c0#64) 672 ∗ R))) post := by
  obtain ⟨W, hW⟩ := row_extra_budget_exists hmat hrho hi
  exact enc_extra_loop_from hctx hsp16 hspBnd hW hs0 hs1 hs2 hs3 hcont
    W 0 d0 d1 d2 d3 h0 h1 h2 h3 rb (by omega) hps hv hlt hinv

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps2
