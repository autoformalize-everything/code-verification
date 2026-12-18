/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0 -- proof-setup: allow-public-import
import ProofLib.Process.FastElfCore
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0
meta import Lean
meta import ProofLib
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Deser12Base
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleDecaps1a

/-!
# Kyber-1024 Encaps `SampleNTT` Initial 3-Block Squeeze, Reject, & Clamp (`KyberSampleEncaps1`)

Steps `kyberEncapsNeonAtom` from `+0x1e90` (`SQUEEZE3` entry) through the 12-block (`2016`-B)
dual-lane rate-21 extraction (`+0x1e90..+0x25d0`), the 4-lane `21`-chunk `rejWrap_enc1_ok`
(`+0x25d0..+0x2904`), and `rejClampEnc1_ok` (`+0x2904 -> +0x3780 | +0x29bc`), establishing
`RowClampedInv rho i 0` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps1

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac MachineRegs Reaches regsOwn ptsTo ptsToUninit)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (KeccakState keccakF1600 keccakAbsorb keccakPermuteN shake128FirstBlocks)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (rejSlotClampedInv_init shake128FirstBlocks_length)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane lane64_dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len subAtom shiftPl codeAtomLoaded_subslice_noRelocs lane64_simdZip1_2d lane64_simdZip2_2d)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej0 (bind_regs_code)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (rejWrapEnc1Atom rejClampEnc1Atom cnts4 slots4 sqz4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 (RejWrapKeep rejWrap_enc1_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleClamp (rejClampEnc1Atom_sub ClampKeepGpr clamp1SpillsEnc rejClampEnc1_ok)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleStep0 (sp_off_no_wrap rate21LanesAt fold_rate21LanesAt fold_rate21_three)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (bupd_uninit_at_tail replicate_2176_eq_four_slots544 rej_init3_clamped RowClampedInv enter_seg_block exit_seg_block)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (shake128Seed lane64_zext64_0 shake128FirstBlocks_three_of_absorb)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccakEnc (encK5VState)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0a (EncapsSampleCtx encRowConsts encRowScratchUninit)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0b (spDual spU16 EncMidRegs)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps0 (encAfterK5Spills)

/-! ## 1. Post-Squeeze GPR Invariant, Extra-Loop Header State, & Framing Bridges -/

/-- GPR invariant maintained from `+0x25d0` through `+0x3780` (with `x1 = i + 1`). -/
@[expose] def EncPostSqueezeRegs (pl : LinkPlacement) (sp fp : BitVec 64) (i : Nat)
    (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x1 = BitVec.ofNat 64 (i + 1) ∧ rb.x19 = sp + 0x0a30#64 ∧
  rb.x20 = BitVec.ofNat 64 i ∧ rb.x21 = pl.atomAddr keccakRcAtom.id ∧
  rb.x22 = sp + 0x68c0#64 ∧ rb.x23 = (sp + 0x68c0#64) + 11#64 ∧
  rb.x24 = sp + 0x69c8#64 ∧ rb.x25 = 256#64 ∧ rb.x26 = sp + 0x60c0#64 ∧
  rb.x27 = 544#64 ∧ rb.x29 = fp

theorem EncPostSqueezeRegs.of_wrapKeep {pl : LinkPlacement} {sp fp : BitVec 64} {i : Nat}
    {rb rb' : MachineRegs} (h : EncPostSqueezeRegs pl sp fp i rb) (hk : RejWrapKeep rb rb') :
    EncPostSqueezeRegs pl sp fp i rb' := by
  rcases h with ⟨hsp, h1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h29⟩
  rcases hk with ⟨e1, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, _, e29, _, esp, _, _⟩
  exact ⟨esp.trans hsp, e1.trans h1, e19.trans h19, e20.trans h20, e21.trans h21, e22.trans h22,
         e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26, e27.trans h27, e29.trans h29⟩

theorem EncPostSqueezeRegs.of_clampKeep {pl : LinkPlacement} {sp fp : BitVec 64} {i : Nat}
    {rb rb' : MachineRegs} (h : EncPostSqueezeRegs pl sp fp i rb) (hk : ClampKeepGpr rb rb') :
    EncPostSqueezeRegs pl sp fp i rb' := by
  rcases h with ⟨hsp, h1, h19, h20, h21, h22, h23, h24, h25, h26, h27, h29⟩
  rcases hk with ⟨e1, _, _, _, _, _, _, e19, e20, e21, e22, e23, e24, e25, e26, e27, _, e29, _, esp, _⟩
  exact ⟨esp.trans hsp, e1.trans h1, e19.trans h19, e20.trans h20, e21.trans h21, e22.trans h22,
         e23.trans h23, e24.trans h24, e25.trans h25, e26.trans h26, e27.trans h27, e29.trans h29⟩

@[simp] theorem lane64_zext64_fin0 (w : BitVec 64) : lane64 (w.zeroExtend 128) 0 = w := lane64_zext64_0 w

/-- Enter an outer 4-lane `rejWrap` sub-atom at `startOff`. -/
theorem enter_wrap_block {onExit : ProcessOutcome → Prop} {ctx c4 q4 s4 rAfter : SepProp} [SepPersistent ctx]
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff : Nat) {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded parent pl)
    (hsub : CodeAtomLoaded parent pl ⊢ CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)))
    (hstep : Reaches onExit ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗ regsOwn rb ∗ c4 ∗ q4 ∗ s4 ∗ (rAfter ∗ ctx)) post) :
    Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 startOff) (ctx ∗ (regsOwn rb ∗ (c4 ∗ (q4 ∗ (s4 ∗ rAfter))))) post := by
  refine enter_seg_block startOff hcode hsub ?_; rw [BitVec.add_zero]; exact AtomSep.Reaches.mono_pre (by sep_perm) hstep

/-- Exit an outer 4-lane `rejWrap` sub-atom at `startOff + relOff`, placing `q4` at the head. -/
theorem exit_wrap_block {onExit : ProcessOutcome → Prop} {ctx c4' q4 s4' rAfter : SepProp}
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff relOff : Nat) {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 (startOff + relOff)) (ctx ∗ (regsOwn rb' ∗ (q4 ∗ (c4' ∗ (s4' ∗ rAfter))))) post) :
    Reaches onExit ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id + BitVec.ofNat 64 relOff)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗ regsOwn rb' ∗ c4' ∗ q4 ∗ s4' ∗ (rAfter ∗ ctx)) post :=
  AtomSep.Reaches.mono_pre (by sep_perm) (exit_seg_block (ctx := ctx) (parent := parent) (seg := seg) startOff relOff hcont)

/-- Enter a 2-arg `rejClamp1` sub-atom at `startOff`. -/
theorem enter_clamp1_block {onExit : ProcessOutcome → Prop} {ctx c4 spills rAfter : SepProp} [SepPersistent ctx]
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff : Nat) {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded parent pl)
    (hsub : CodeAtomLoaded parent pl ⊢ CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)))
    (hstep : Reaches onExit ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗ regsOwn rb ∗ c4 ∗ spills ∗ (rAfter ∗ ctx)) post) :
    Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 startOff) (ctx ∗ (regsOwn rb ∗ (c4 ∗ (spills ∗ rAfter)))) post := by
  refine enter_seg_block startOff hcode hsub ?_; rw [BitVec.add_zero]; exact AtomSep.Reaches.mono_pre (by sep_perm) hstep

/-- Exit a 2-arg `rejClamp1` sub-atom at `startOff + relOff`. -/
theorem exit_clamp1_block {onExit : ProcessOutcome → Prop} {ctx c4' spills rAfter : SepProp}
    {parent seg : CodeAtom} {pl : LinkPlacement} (startOff relOff : Nat) {rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit (pl.atomAddr parent.id + BitVec.ofNat 64 (startOff + relOff)) (ctx ∗ (regsOwn rb' ∗ (c4' ∗ (spills ∗ rAfter)))) post) :
    Reaches onExit ((shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)).atomAddr seg.id + BitVec.ofNat 64 relOff)
      (CodeAtomLoaded seg (shiftPl pl (pl.atomAddr parent.id + BitVec.ofNat 64 startOff)) ∗ regsOwn rb' ∗ c4' ∗ spills ∗ (rAfter ∗ ctx)) post :=
  AtomSep.Reaches.mono_pre (by sep_perm) (exit_seg_block (ctx := ctx) (parent := parent) (seg := seg) startOff relOff hcont)

@[expose] def encExtraHdrVState (rb : MachineRegs) (p01_0 p01_1 p23_0 p23_1 : KeccakState) : Prop :=
  rb.simd.v0 = dualLane p01_0 p01_1 22 ∧ rb.simd.v1 = dualLane p01_0 p01_1 0 ∧
  rb.simd.v2 = dualLane p23_0 p23_1 12 ∧ rb.simd.v3 = dualLane p01_0 p01_1 4 ∧
  rb.simd.v4 = dualLane p01_0 p01_1 10 ∧ rb.simd.v5 = dualLane p01_0 p01_1 20 ∧
  rb.simd.v6 = dualLane p01_0 p01_1 23 ∧ rb.simd.v7 = dualLane p01_0 p01_1 9 ∧
  rb.simd.v8 = dualLane p01_0 p01_1 1 ∧ rb.simd.v9 = dualLane p01_0 p01_1 8 ∧
  rb.simd.v11 = dualLane p23_0 p23_1 14 ∧ rb.simd.v13 = dualLane p01_0 p01_1 24 ∧
  rb.simd.v14 = dualLane p01_0 p01_1 13 ∧ rb.simd.v15 = dualLane p01_0 p01_1 2 ∧
  rb.simd.v16 = dualLane p01_0 p01_1 17 ∧ rb.simd.v17 = dualLane p01_0 p01_1 16 ∧
  rb.simd.v18 = dualLane p23_0 p23_1 20 ∧ rb.simd.v20 = dualLane p23_0 p23_1 13 ∧
  rb.simd.v21 = dualLane p23_0 p23_1 19 ∧ rb.simd.v22 = dualLane p01_0 p01_1 7 ∧
  rb.simd.v23 = dualLane p23_0 p23_1 22 ∧ rb.simd.v25 = dualLane p01_0 p01_1 11 ∧
  rb.simd.v26 = dualLane p01_0 p01_1 12 ∧ rb.simd.v28 = dualLane p01_0 p01_1 18 ∧
  rb.simd.v29 = dualLane p01_0 p01_1 21 ∧ rb.simd.v30 = dualLane p23_0 p23_1 6 ∧
  rb.simd.v31 = dualLane p23_0 p23_1 21

@[expose] def encExtraHdrSpills (sp : BitVec 64) (p01_0 p01_1 p23_0 p23_1 : KeccakState) : SepProp :=
  spDual sp 0x460 p23_0 p23_1 20 ∗ spDual sp 0x470 p01_0 p01_1 20 ∗ spDual sp 0x480 p01_0 p01_1 0 ∗ spDual sp 0x490 p01_0 p01_1 16 ∗ spDual sp 0x4a0 p23_0 p23_1 0 ∗
  spDual sp 0x4b0 p01_0 p01_1 10 ∗ spDual sp 0x4c0 p01_0 p01_1 11 ∗ spDual sp 0x4d0 p01_0 p01_1 8 ∗ spDual sp 0x4e0 p23_0 p23_1 21 ∗ spDual sp 0x4f0 p01_0 p01_1 21 ∗
  spDual sp 0x6d0 p23_0 p23_1 22 ∗ spDual sp 0x6e0 p01_0 p01_1 5 ∗ spDual sp 0x6f0 p23_0 p23_1 17 ∗ spDual sp 0x700 p23_0 p23_1 12 ∗ spDual sp 0x710 p23_0 p23_1 18 ∗
  spDual sp 0x720 p01_0 p01_1 17 ∗ spDual sp 0x730 p01_0 p01_1 6 ∗ spDual sp 0x740 p01_0 p01_1 12 ∗ spDual sp 0x750 p01_0 p01_1 18 ∗ spDual sp 0x760 p01_0 p01_1 14 ∗
  spDual sp 0x790 p23_0 p23_1 15 ∗ spDual sp 0x7a0 p23_0 p23_1 16 ∗ spDual sp 0x7b0 p23_0 p23_1 7 ∗ spDual sp 0x7c0 p23_0 p23_1 8 ∗ spDual sp 0x7f0 p23_0 p23_1 11 ∗
  spDual sp 0x810 p23_0 p23_1 23 ∗ spDual sp 0x820 p01_0 p01_1 23 ∗ spDual sp 0x840 p23_0 p23_1 2 ∗ spDual sp 0x850 p01_0 p01_1 15 ∗ spDual sp 0x860 p01_0 p01_1 1 ∗
  spDual sp 0x870 p23_0 p23_1 10 ∗ spDual sp 0x880 p23_0 p23_1 1 ∗ spDual sp 0x890 p01_0 p01_1 19 ∗ spDual sp 0x8a0 p01_0 p01_1 7 ∗ spDual sp 0x8b0 p01_0 p01_1 13 ∗
  spDual sp 0x8c0 p01_0 p01_1 22 ∗ spDual sp 0x8d0 p23_0 p23_1 3 ∗ spDual sp 0x8e0 p23_0 p23_1 5 ∗ spDual sp 0x930 p01_0 p01_1 9 ∗ spDual sp 0x940 p23_0 p23_1 24 ∗
  spDual sp 0x950 p01_0 p01_1 3 ∗ spDual sp 0x960 p01_0 p01_1 24 ∗ spDual sp 0x970 p23_0 p23_1 9 ∗ spDual sp 0x980 p23_0 p23_1 4 ∗ spDual sp 0x990 p01_0 p01_1 2 ∗
  spDual sp 0x9a0 p01_0 p01_1 4 ∗ spU16 sp 0x0f0 ∗ spU16 sp 0x100 ∗ spU16 sp 0x160 ∗ spU16 sp 0x170 ∗ spU16 sp 0x180 ∗ spU16 sp 0x190 ∗ spU16 sp 0x1a0 ∗
  spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗ spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗ spU16 sp 0x1f0 ∗ spU16 sp 0x200 ∗ spU16 sp 0x210 ∗ spU16 sp 0x220 ∗ spU16 sp 0x230 ∗
  spU16 sp 0x240 ∗ spU16 sp 0x250 ∗ spU16 sp 0x260 ∗ spU16 sp 0x270 ∗ spU16 sp 0x280 ∗ spU16 sp 0x290 ∗ spU16 sp 0x2a0 ∗ spU16 sp 0x2b0 ∗ spU16 sp 0x2c0 ∗
  spU16 sp 0x2d0 ∗ spU16 sp 0x2e0 ∗ spU16 sp 0x2f0 ∗ spU16 sp 0x300 ∗ spU16 sp 0x310 ∗ spU16 sp 0x320 ∗ spU16 sp 0x330 ∗ spU16 sp 0x340 ∗ spU16 sp 0x350 ∗
  spU16 sp 0x360 ∗ spU16 sp 0x370 ∗ spU16 sp 0x380 ∗ spU16 sp 0x390 ∗ spU16 sp 0x3a0 ∗ spU16 sp 0x3b0 ∗ spU16 sp 0x3c0 ∗ spU16 sp 0x3d0 ∗ spU16 sp 0x3e0 ∗
  spU16 sp 0x3f0 ∗ spU16 sp 0x400 ∗ spU16 sp 0x410 ∗ spU16 sp 0x420 ∗ spU16 sp 0x430 ∗ spU16 sp 0x440 ∗ spU16 sp 0x450 ∗ spU16 sp 0x500 ∗ spU16 sp 0x510 ∗
  spU16 sp 0x520 ∗ spU16 sp 0x530 ∗ spU16 sp 0x540 ∗ spU16 sp 0x550 ∗ spU16 sp 0x560 ∗ spU16 sp 0x570 ∗ spU16 sp 0x580 ∗ spU16 sp 0x590 ∗ spU16 sp 0x5a0 ∗
  spU16 sp 0x5b0 ∗ spU16 sp 0x5c0 ∗ spU16 sp 0x5d0 ∗ spU16 sp 0x5e0 ∗ spU16 sp 0x5f0 ∗ spU16 sp 0x600 ∗ spU16 sp 0x610 ∗ spU16 sp 0x620 ∗ spU16 sp 0x630 ∗
  spU16 sp 0x640 ∗ spU16 sp 0x650 ∗ spU16 sp 0x660 ∗ spU16 sp 0x670 ∗ spU16 sp 0x680 ∗ spU16 sp 0x690 ∗ spU16 sp 0x6a0 ∗ spU16 sp 0x6b0 ∗ spU16 sp 0x6c0 ∗
  spU16 sp 0x770 ∗ spU16 sp 0x780 ∗ spU16 sp 0x7d0 ∗ spU16 sp 0x830 ∗ spU16 sp 0x8f0 ∗ spU16 sp 0x900 ∗ spU16 sp 0x910 ∗ spU16 sp 0x920

private def encSqzWrapRegBytes : List (BitVec 8) := kyber_slice_bytes% kyberEncapsNeonAtom 0x1e90 0xa74
private theorem encSqzWrapReg_eq : (kyberEncapsNeonAtom.bytes.drop 0x1e90).take 0xa74 = encSqzWrapRegBytes := by
  rw [← FastElfCore.fastDropBytes_eq_drop, ← FastElfCore.fastTake_eq_take]
  exact FastElfCore.fastBytesEq_sound (by exact_refl_true)
private theorem take_drop_of_reg {bs reg : List (BitVec 8)} {base rel len regLen : Nat}
    (hreg : (bs.drop base).take regLen = reg) (hfit : rel + len ≤ regLen) :
    (bs.drop (base + rel)).take len = (reg.drop rel).take len := by
  rw [← hreg, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
private theorem enc_sub_of_reg {id start rel len : Nat} {sub : CodeAtom} (pl : LinkPlacement)
    (hdef : sub = subAtom id sub.bytes) (hstart : 0x1e90 + rel = start) (hfit : rel + len ≤ 0xa74)
    (heq : FastElfCore.fastBytesEq (FastElfCore.fastTake len (FastElfCore.fastDropBytes rel encSqzWrapRegBytes)) sub.bytes = true)
    (hlen4 : len % 4 = 0) (hal : start % 4 = 0) (hbnd : start + len ≤ 44356)
    (hrel : (kyberEncapsNeonAtom.relocs.all fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true) :
    CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded sub (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + BitVec.ofNat 64 start)) := by
  rw [hdef]; subst hstart
  refine codeAtomLoaded_subslice_noRelocs (start := 0x1e90 + rel) (len := len) kyberEncapsNeonAtom_bytes_len ?_ hlen4 hal rfl hbnd hrel
  rw [take_drop_of_reg encSqzWrapReg_eq hfit, ← FastElfCore.fastDropBytes_eq_drop, ← FastElfCore.fastTake_eq_take]
  exact (FastElfCore.fastBytesEq_sound heq).symm

@[expose] def encSqueeze3Atom : CodeAtom := subAtom 1109 (kyber_slice_bytes% kyberEncapsNeonAtom 0x1e90 0x740)
theorem encSqueeze3Atom_len : encSqueeze3Atom.bytes.length = 0x740 := by rw [← FastElfCore.fastLenBytes_eq_length]; rfl
theorem encSqueeze3Atom_norel : encSqueeze3Atom.relocs = [] := rfl
theorem encSqueeze3Atom_align : Nat.max encSqueeze3Atom.align 4 % 4 = 0 := rfl
theorem encSqueeze3Atom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encSqueeze3Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x1e90#64)) :=
  enc_sub_of_reg (rel := 0) (len := 0x740) pl rfl rfl (by decide) (by exact_refl_true) rfl rfl (by decide) rfl
@[expose] def encSqz3AAtom : CodeAtom := subAtom 1160 (kyber_slice_bytes% kyberEncapsNeonAtom 0x1e90 0x1d0)
theorem encSqz3AAtom_len : encSqz3AAtom.bytes.length = 0x1d0 := by rw [← FastElfCore.fastLenBytes_eq_length]; rfl
theorem encSqz3AAtom_norel : encSqz3AAtom.relocs = [] := rfl
theorem encSqz3AAtom_align : Nat.max encSqz3AAtom.align 4 % 4 = 0 := rfl
theorem encSqz3AAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encSqz3AAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x1e90#64)) :=
  enc_sub_of_reg (rel := 0) (len := 0x1d0) pl rfl rfl (by decide) (by exact_refl_true) rfl rfl (by decide) rfl
@[expose] def encSqz3BAtom : CodeAtom := subAtom 1161 (kyber_slice_bytes% kyberEncapsNeonAtom 0x2060 0x1d0)
theorem encSqz3BAtom_len : encSqz3BAtom.bytes.length = 0x1d0 := by rw [← FastElfCore.fastLenBytes_eq_length]; rfl
theorem encSqz3BAtom_norel : encSqz3BAtom.relocs = [] := rfl
theorem encSqz3BAtom_align : Nat.max encSqz3BAtom.align 4 % 4 = 0 := rfl
theorem encSqz3BAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encSqz3BAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x2060#64)) :=
  enc_sub_of_reg (rel := 0x1d0) (len := 0x1d0) pl rfl rfl (by decide) (by exact_refl_true) rfl rfl (by decide) rfl
@[expose] def encSqz3CAtom : CodeAtom := subAtom 1162 (kyber_slice_bytes% kyberEncapsNeonAtom 0x2230 0x1d0)
theorem encSqz3CAtom_len : encSqz3CAtom.bytes.length = 0x1d0 := by rw [← FastElfCore.fastLenBytes_eq_length]; rfl
theorem encSqz3CAtom_norel : encSqz3CAtom.relocs = [] := rfl
theorem encSqz3CAtom_align : Nat.max encSqz3CAtom.align 4 % 4 = 0 := rfl
theorem encSqz3CAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encSqz3CAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x2230#64)) :=
  enc_sub_of_reg (rel := 0x3a0) (len := 0x1d0) pl rfl rfl (by decide) (by exact_refl_true) rfl rfl (by decide) rfl
@[expose] def encSqz3DAtom : CodeAtom := subAtom 1163 (kyber_slice_bytes% kyberEncapsNeonAtom 0x2400 0x1d0)
theorem encSqz3DAtom_len : encSqz3DAtom.bytes.length = 0x1d0 := by rw [← FastElfCore.fastLenBytes_eq_length]; rfl
theorem encSqz3DAtom_norel : encSqz3DAtom.relocs = [] := rfl
theorem encSqz3DAtom_align : Nat.max encSqz3DAtom.align 4 % 4 = 0 := rfl
theorem encSqz3DAtom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded encSqz3DAtom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x2400#64)) :=
  enc_sub_of_reg (rel := 0x570) (len := 0x1d0) pl rfl rfl (by decide) (by exact_refl_true) rfl rfl (by decide) rfl
theorem rejWrapEnc1Atom_sub (pl : LinkPlacement) : CodeAtomLoaded kyberEncapsNeonAtom pl ⊢ CodeAtomLoaded rejWrapEnc1Atom (shiftPl pl (pl.atomAddr kyberEncapsNeonAtom.id + 0x25d0#64)) :=
  enc_sub_of_reg (rel := 0x740) (len := 0x334) pl rfl rfl (by decide) (by exact_refl_true) rfl rfl (by decide) rfl

private theorem bupd_sqz4_504_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64} {b0 b1 b2 b3 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hb0 : b0.length = 504) (hb1 : b1.length = 504) (hb2 : b2.length = 504) (hb3 : b3.length = 504)
    (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ (ptsToUninit (sp + 0x70e0#64) 2016 ∗ rAfter))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (sqz4 (sp + 0x70e0#64) 504 .full b0 b1 b2 b3 ∗ rAfter))) post := by
  unfold sqz4
  rw [show (sp + 0x70e0#64) + BitVec.ofNat 64 504 = sp + 0x72d8#64 by bv_omega,
      show (sp + 0x70e0#64) + BitVec.ofNat 64 (2 * 504) = sp + 0x74d0#64 by bv_omega,
      show (sp + 0x70e0#64) + BitVec.ofNat 64 (3 * 504) = sp + 0x76c8#64 by bv_omega]
  simp only [AtomSep.sepConj_assoc]
  refine bupd_uninit_at_tail hb0 rfl ?_; pull_sp sp [0x72d8]
  refine bupd_uninit_at_tail hb1 rfl ?_; pull_sp sp [0x74d0]
  refine bupd_uninit_at_tail hb2 rfl ?_; pull_sp sp [0x76c8]
  refine bupd_uninit_at_tail hb3 rfl ?_; pull_sp_group sp [0x70e0, 0x72d8, 0x74d0, 0x76c8]
  have hmerge : (ptsToUninit (sp + 0x70e0#64) 504 ∗ (ptsToUninit (sp + 0x72d8#64) 504 ∗
      (ptsToUninit (sp + 0x74d0#64) 504 ∗ ptsToUninit (sp + 0x76c8#64) 504))) = ptsToUninit (sp + 0x70e0#64) 2016 := by
    symm; rw [show (2016 : Nat) = 504 + (504 + (504 + 504)) from rfl,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x70e0 504,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x72d8 504,
      AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add sp 0x74d0 504]
  rw [hmerge]; exact hcont

private theorem fold_sqz4_504 (sp : BitVec 64) (b0 b1 b2 b3 : List (BitVec 8)) :
    (ptsTo (sp + 0x70e0#64) .full b0 ∗ (ptsTo (sp + 0x72d8#64) .full b1 ∗
      (ptsTo (sp + 0x74d0#64) .full b2 ∗ ptsTo (sp + 0x76c8#64) .full b3))) = sqz4 (sp + 0x70e0#64) 504 .full b0 b1 b2 b3 := by
  unfold sqz4
  rw [show (sp + 0x70e0#64) + BitVec.ofNat 64 504 = sp + 0x72d8#64 by bv_omega,
      show (sp + 0x70e0#64) + BitVec.ofNat 64 (2 * 504) = sp + 0x74d0#64 by bv_omega,
      show (sp + 0x70e0#64) + BitVec.ofNat 64 (3 * 504) = sp + 0x76c8#64 by bv_omega]

private theorem bupd_encExtraHdr_to_scratch {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64} {p01_0 p01_1 p23_0 p23_1 : KeccakState} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ (encRowScratchUninit sp ∗ rAfter))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (encExtraHdrSpills sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter))) post := by
  unfold encExtraHdrSpills spDual spU16; flat_sp
  prep_sp16 sp [] [0x0f0, 0x100, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x770, 0x780, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7d0, 0x7f0, 0x810, 0x820, 0x830, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x8f0, 0x900, 0x910, 0x920, 0x930, 0x940, 0x950, 0x960, 0x970, 0x980, 0x990, 0x9a0]
  change Reaches onExit pc (ctx ∗ (regsAtom ∗ (encRowScratchUninit sp ∗ _))) post
  exact AtomSep.Reaches.mono_pre (by sep_perm) hcont

/-! ## 2. Fast Balanced-Tree Stepper (`sqz_bal_mem`, `sym_sqz_fast`, `bupd_forget_sp16`) -/

private theorem sqz_ite_true {α : Sort _} {c : Prop} [inst : Decidable c] (hc : c) (t e : α) :
    (if c then t else e) = t := by cases inst with | isTrue _ => rfl | isFalse h => exact absurd hc h
private theorem sqz_ite_false {α : Sort _} {c : Prop} [inst : Decidable c] (hc : ¬c) (t e : α) :
    (if c then t else e) = e := by cases inst with | isTrue h => exact absurd h hc | isFalse _ => rfl
private theorem sqz_guard_false {u M V M' V' : BitVec 32} (hu : u &&& M = V)
    (hd : ((V &&& M') == (V' &&& M)) = false) : ¬(((u &&& M') == V') = true) := by
  intro heq; have h1 := eq_of_beq heq
  have h2 : V &&& M' = V' &&& M := by
    calc V &&& M' = (u &&& M) &&& M' := by rw [hu]
      _ = u &&& (M &&& M') := BitVec.and_assoc _ _ _
      _ = u &&& (M' &&& M) := by rw [BitVec.and_comm M M']
      _ = (u &&& M') &&& M := (BitVec.and_assoc _ _ _).symm
      _ = V' &&& M := by rw [h1]
  rw [h2, beq_self_eq_true] at hd; cases hd
private theorem sqz_ite_gf {α : Sort _} {u M V M' V' : BitVec 32} {t e : α}
    (hu : u &&& M = V) (hd : ((V &&& M') == (V' &&& M)) = false := by rfl) :
    (if ((u &&& M') == V') = true then t else e) = e := sqz_ite_false (sqz_guard_false hu hd) t e
private theorem sqz_ite_geqf {α : Sort _} {u M V C : BitVec 32} {t e : α}
    (hu : u &&& M = V) (hd : ((C &&& M) == V) = false := by rfl) :
    (if (u == C) = true then t else e) = e :=
  sqz_ite_false (fun h => by rw [← eq_of_beq h, hu, beq_self_eq_true] at hd; cases hd) t e
private theorem sqz_ite_gaf {α : Sort _} {u M V M' V' : BitVec 32} {b : Bool} {t e : α}
    (hu : u &&& M = V) (hd : ((V &&& M') == (V' &&& M)) = false := by rfl) :
    (if (((u &&& M') == V') && b) = true then t else e) = e :=
  sqz_ite_false (fun h => sqz_guard_false hu hd (Bool.and_eq_true _ _ |>.mp h).1) t e
private theorem sqz_ite_gof {α : Sort _} {u M V M1 V1 M2 V2 : BitVec 32} {t e : α}
    (hu : u &&& M = V) (hd1 : ((V &&& M1) == (V1 &&& M)) = false := by rfl)
    (hd2 : ((V &&& M2) == (V2 &&& M)) = false := by rfl) :
    (if (((u &&& M1) == V1) || ((u &&& M2) == V2)) = true then t else e) = e :=
  sqz_ite_false (fun h => (Bool.or_eq_true _ _ |>.mp h).elim (sqz_guard_false hu hd1) (sqz_guard_false hu hd2)) t e
private theorem sqz_ite_gt {α : Sort _} {u M V M' V' : BitVec 32} {t e : α} (hu : u &&& M = V)
    (hs : (M &&& M' == M') = true := by rfl) (hv : (V &&& M' == V') = true := by rfl) :
    (if ((u &&& M') == V') = true then t else e) = t :=
  sqz_ite_true (by
    have : u &&& M' = V' := by
      calc u &&& M' = u &&& (M &&& M') := by rw [eq_of_beq hs]
        _ = (u &&& M) &&& M' := (BitVec.and_assoc _ _ _).symm
        _ = V &&& M' := by rw [hu]
        _ = V' := eq_of_beq hv
    rw [this, beq_self_eq_true]) t e
local macro "sqz_dec_false " hu:ident : tactic =>
  `(tactic| first | rw [sqz_ite_gf $hu] | rw [sqz_ite_geqf $hu] | rw [sqz_ite_gaf $hu] | rw [sqz_ite_gof $hu])
private theorem decode_simdPermute_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0xbf208c00#32 = 0x0e000800#32)
    (hf : some (.simdPermute (u.getLsbD 30) (u.extractLsb' 22 2) (u.extractLsb' 16 5)
        (u.extractLsb' 12 3) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst := by
  refine Eq.trans ?_ hf
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat sqz_dec_false hu
  rw [sqz_ite_gt hu]

private theorem evalSimdPermuteVal_zip1_eq (vn vm : BitVec 128) :
    AtomSep.evalSimdPermuteVal true 3#2 3#3 vn vm = Ntt1024Base.simdZip1_2d vn vm := by
  rw [AtomSep.evalSimdPermuteVal_zip1_2d]
  unfold AtomSep.Pure.simdZip1_64 AtomSep.Pure.ofFn64 AtomSep.Pure.lane64
    Ntt1024Base.simdZip1_2d LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 lane64
  bv_solve
private theorem evalSimdPermuteVal_zip2_eq (vn vm : BitVec 128) :
    AtomSep.evalSimdPermuteVal true 3#2 7#3 vn vm = Ntt1024Base.simdZip2_2d vn vm := by
  rw [AtomSep.evalSimdPermuteVal_zip2_2d]
  unfold AtomSep.Pure.simdZip2_64 AtomSep.Pure.ofFn64 AtomSep.Pure.lane64
    Ntt1024Base.simdZip2_2d LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 lane64
  bv_solve
private theorem evalPure_zip1_2d (pc : BitVec 64) (rm rn rd : Arm64.VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 3#2 rm 3#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (Ntt1024Base.simdZip1_2d (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  change some (_, rb.writeVReg128 rd (AtomSep.evalSimdPermuteVal true 3#2 3#3 _ _)) = _; rw [evalSimdPermuteVal_zip1_eq]
private theorem evalPure_zip2_2d (pc : BitVec 64) (rm rn rd : Arm64.VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdPermute true 3#2 rm 7#3 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (Ntt1024Base.simdZip2_2d (rb.readVReg128 rn) (rb.readVReg128 rm))) := by
  change some (_, rb.writeVReg128 rd (AtomSep.evalSimdPermuteVal true 3#2 7#3 _ _)) = _; rw [evalSimdPermuteVal_zip2_eq]
private theorem evalPure_mov_v16b (pc : BitVec 64) (rn rd : Arm64.VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdThreeSame true false 2#2 rn 3#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd (rb.readVReg128 rn)) := by
  change some (_, rb.writeVReg128 rd (rb.readVReg128 rn ||| rb.readVReg128 rn)) = _; rw [BitVec.or_self]
private theorem evalSimdDupScalar_24_eq (vn : BitVec 128) :
    AsmCore.evalSimdDupScalar 24#5 vn = (lane64 vn ⟨1, by decide⟩).zeroExtend 128 := by
  unfold AsmCore.evalSimdDupScalar AsmCore.getSimdLane lane64; bv_solve
private theorem evalPure_dup_d1 (pc : BitVec 64) (rn rd : Arm64.VReg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.simdDupScalar 24#5 rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd ((lane64 (rb.readVReg128 rn) ⟨1, by decide⟩).zeroExtend 128)) := by
  change some (_, rb.writeVReg128 rd (AsmCore.evalSimdDupScalar 24#5 _)) = _; rw [evalSimdDupScalar_24_eq]
private theorem evalPure_mov_xzr (pc : BitVec 64) (rd : Arm64.Reg) (rb : MachineRegs) :
    AtomSep.evalPureInstr? pc (.logicalShift .W64 .ORR rd .xzr .xzr .LSL 0) rb =
      some (pc + 4#64, rb.writeReg64 rd 0#64) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure,
    AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.readReg64, AtomSep.MachineRegs.writeReg]; rfl

attribute [local irreducible]
  keccakF1600 keccakAbsorb Arm64.leBytes64 Arm64.leBytes128 dualLane
  Ntt1024Base.simdZip1_2d Ntt1024Base.simdZip2_2d
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.keccakExtractRate
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.shake128FirstBlocks

private def HasTwoU128 (a1 : BitVec 64) (v1 : BitVec 128) (a2 : BitVec 64) (v2 : BitVec 128) (M : SepProp) : Prop :=
  ∃ Rest, M = AtomSep.ptsToU128 a1 .full v1 ∗ (AtomSep.ptsToU128 a2 .full v2 ∗ Rest)
private theorem hasTwoU128_left {a1 a2 : BitVec 64} {v1 v2 : BitVec 128} {L R : SepProp} (h : HasTwoU128 a1 v1 a2 v2 L) :
    HasTwoU128 a1 v1 a2 v2 (L ∗ R) := by rcases h with ⟨Rest, rfl⟩; exact ⟨Rest ∗ R, by rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]⟩
private theorem hasTwoU128_right {a1 a2 : BitVec 64} {v1 v2 : BitVec 128} {L R : SepProp} (h : HasTwoU128 a1 v1 a2 v2 R) :
    HasTwoU128 a1 v1 a2 v2 (L ∗ R) := by rcases h with ⟨Rest, rfl⟩; exact ⟨L ∗ Rest, AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)⟩
private theorem hasTwoU128_lr {a1 a2 : BitVec 64} {v1 v2 : BitVec 128} {L R : SepProp}
    (h1 : Ntt1024InvV0.HasU128 a1 v1 L) (h2 : Ntt1024InvV0.HasU128 a2 v2 R) : HasTwoU128 a1 v1 a2 v2 (L ∗ R) := by
  rcases h1 with ⟨RL, rfl⟩; rcases h2 with ⟨RR, rfl⟩; exact ⟨RL ∗ RR, AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)⟩
private theorem hasTwoU128_rl {a1 a2 : BitVec 64} {v1 v2 : BitVec 128} {L R : SepProp}
    (h1 : Ntt1024InvV0.HasU128 a2 v2 L) (h2 : Ntt1024InvV0.HasU128 a1 v1 R) : HasTwoU128 a1 v1 a2 v2 (L ∗ R) := by
  rcases h1 with ⟨RL, rfl⟩; rcases h2 with ⟨RR, rfl⟩; exact ⟨RL ∗ RR, AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)⟩

private def SetUninit16 (a : BitVec 64) (v : BitVec 128) (M M' : SepProp) : Prop :=
  ∃ Rest, M = ptsToUninit a 16 ∗ Rest ∧ M' = AtomSep.ptsToU128 a .full v ∗ Rest
private theorem setUninit16_here (a : BitVec 64) (v : BitVec 128) : SetUninit16 a v (ptsToUninit a 16) (AtomSep.ptsToU128 a .full v) :=
  ⟨AtomSep.emp, (AtomSep.sepConj_emp _).symm, (AtomSep.sepConj_emp _).symm⟩
private theorem setUninit16_left {a : BitVec 64} {v : BitVec 128} {L L' R : SepProp} (h : SetUninit16 a v L L') :
    SetUninit16 a v (L ∗ R) (L' ∗ R) := by rcases h with ⟨Rest, rfl, rfl⟩; exact ⟨Rest ∗ R, AtomSep.sepConj_assoc _ _ _, AtomSep.sepConj_assoc _ _ _⟩
private theorem setUninit16_right {a : BitVec 64} {v : BitVec 128} {L R R' : SepProp} (h : SetUninit16 a v R R') :
    SetUninit16 a v (L ∗ R) (L ∗ R') := by rcases h with ⟨Rest, rfl, rfl⟩; exact ⟨L ∗ Rest, (AtomSep.sepConj_left_comm _ _ _).symm, (AtomSep.sepConj_left_comm _ _ _).symm⟩

private def SetTwoUninit16 (a1 : BitVec 64) (v1 : BitVec 128) (a2 : BitVec 64) (v2 : BitVec 128) (M M' : SepProp) : Prop :=
  ∃ Rest, M = ptsToUninit a1 16 ∗ (ptsToUninit a2 16 ∗ Rest) ∧ M' = AtomSep.ptsToU128 a1 .full v1 ∗ (AtomSep.ptsToU128 a2 .full v2 ∗ Rest)
private theorem setTwoUninit16_left {a1 a2 : BitVec 64} {v1 v2 : BitVec 128} {L L' R : SepProp} (h : SetTwoUninit16 a1 v1 a2 v2 L L') :
    SetTwoUninit16 a1 v1 a2 v2 (L ∗ R) (L' ∗ R) := by
  rcases h with ⟨Rest, rfl, rfl⟩; exact ⟨Rest ∗ R, by rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc], by rw [AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]⟩
private theorem setTwoUninit16_right {a1 a2 : BitVec 64} {v1 v2 : BitVec 128} {L R R' : SepProp} (h : SetTwoUninit16 a1 v1 a2 v2 R R') :
    SetTwoUninit16 a1 v1 a2 v2 (L ∗ R) (L ∗ R') := by
  rcases h with ⟨Rest, rfl, rfl⟩; refine ⟨L ∗ Rest, ?_, ?_⟩ <;> (apply AtomSep.Entails.antisymm <;> sep_perm)
private theorem setTwoUninit16_lr {a1 a2 : BitVec 64} {v1 v2 : BitVec 128} {L L' R R' : SepProp}
    (h1 : SetUninit16 a1 v1 L L') (h2 : SetUninit16 a2 v2 R R') : SetTwoUninit16 a1 v1 a2 v2 (L ∗ R) (L' ∗ R') := by
  rcases h1 with ⟨RL, rfl, rfl⟩; rcases h2 with ⟨RR, rfl, rfl⟩; refine ⟨RL ∗ RR, ?_, ?_⟩ <;> (apply AtomSep.Entails.antisymm <;> sep_perm)
private theorem setTwoUninit16_rl {a1 a2 : BitVec 64} {v1 v2 : BitVec 128} {L L' R R' : SepProp}
    (h1 : SetUninit16 a2 v2 L L') (h2 : SetUninit16 a1 v1 R R') : SetTwoUninit16 a1 v1 a2 v2 (L ∗ R) (L' ∗ R') := by
  rcases h1 with ⟨RL, rfl, rfl⟩; rcases h2 with ⟨RR, rfl, rfl⟩; refine ⟨RL ∗ RR, ?_, ?_⟩ <;> (apply AtomSep.Entails.antisymm <;> sep_perm)

private def HasU64 (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) (M : SepProp) : Prop := ∃ Rest, M = ptsTo a dq (Arm64.leBytes64 v) ∗ Rest
private theorem hasU64_here (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) : HasU64 a dq v (ptsTo a dq (Arm64.leBytes64 v)) := ⟨AtomSep.emp, (AtomSep.sepConj_emp _).symm⟩
private theorem hasU64_left {a : BitVec 64} {dq : Dfrac} {v : BitVec 64} {L R : SepProp} (h : HasU64 a dq v L) :
    HasU64 a dq v (L ∗ R) := by rcases h with ⟨Rest, rfl⟩; exact ⟨Rest ∗ R, AtomSep.sepConj_assoc _ _ _⟩
private theorem hasU64_right {a : BitVec 64} {dq : Dfrac} {v : BitVec 64} {L R : SepProp} (h : HasU64 a dq v R) :
    HasU64 a dq v (L ∗ R) := by rcases h with ⟨Rest, rfl⟩; exact ⟨L ∗ Rest, (AtomSep.sepConj_left_comm _ _ _).symm⟩

private def SetUninit8 (a : BitVec 64) (v : BitVec 64) (M M' : SepProp) : Prop :=
  ∃ Rest, M = ptsToUninit a 8 ∗ Rest ∧ M' = ptsTo a .full (Arm64.leBytes64 v) ∗ Rest
private theorem setUninit8_here (a : BitVec 64) (v : BitVec 64) : SetUninit8 a v (ptsToUninit a 8) (ptsTo a .full (Arm64.leBytes64 v)) :=
  ⟨AtomSep.emp, (AtomSep.sepConj_emp _).symm, (AtomSep.sepConj_emp _).symm⟩
private theorem setUninit8_left {a : BitVec 64} {v : BitVec 64} {L L' R : SepProp} (h : SetUninit8 a v L L') :
    SetUninit8 a v (L ∗ R) (L' ∗ R) := by rcases h with ⟨Rest, rfl, rfl⟩; exact ⟨Rest ∗ R, AtomSep.sepConj_assoc _ _ _, AtomSep.sepConj_assoc _ _ _⟩
private theorem setUninit8_right {a : BitVec 64} {v : BitVec 64} {L R R' : SepProp} (h : SetUninit8 a v R R') :
    SetUninit8 a v (L ∗ R) (L ∗ R') := by rcases h with ⟨Rest, rfl, rfl⟩; exact ⟨L ∗ Rest, (AtomSep.sepConj_left_comm _ _ _).symm, (AtomSep.sepConj_left_comm _ _ _).symm⟩

private theorem ptsToUninit16_eq_two8 (sp off0 off8 : BitVec 64) (h8 : off0 + 8#64 = off8) :
    ptsToUninit (sp + off0) 16 = (ptsToUninit (sp + off0) 8 ∗ ptsToUninit (sp + off8) 8) := by
  rw [show (16 : Nat) = 8 + 8 from rfl, AtomSep.ptsToUninit_add (by decide), BitVec.add_assoc, show BitVec.ofNat 64 8 = 8#64 from rfl, h8]
private theorem ptsToU128_eq_two64 (sp off0 off8 : BitVec 64) (v : BitVec 128) (h8 : off0 + 8#64 = off8) :
    AtomSep.ptsToU128 (sp + off0) .full v =
      (ptsTo (sp + off0) .full (Arm64.leBytes64 (lane64 v ⟨0, by decide⟩)) ∗
        ptsTo (sp + off8) .full (Arm64.leBytes64 (lane64 v ⟨1, by decide⟩))) := by
  unfold AtomSep.ptsToU128
  rw [KyberSampleStep0.leBytes128_eq_lanes64, AtomSep.ptsTo_append (by rw [AtomSep.length_leBytes64, AtomSep.length_leBytes64]; decide),
      AtomSep.length_leBytes64, BitVec.add_assoc, show BitVec.ofNat 64 8 = 8#64 from rfl, h8]

private theorem step_sqz_ldp128_sp {onExit : ProcessOutcome → Prop} {M R : SepProp} {atom : CodeAtom} {pl : LinkPlacement}
    {len off off4 : Nat} {w : BitVec 32} {vt1 vt2 : Arm64.VReg} {sp imm imm16 : BitVec 64} {v1 v2 : BitVec 128} {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = []) (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4) (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.ldpSimd .Q128 vt1 vt2 (.Offset .sp imm))) (hsp_eq : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (himm16 : imm + 16#64 = imm16) (hrb' : (rb.writeVReg128 vt1 v1).writeVReg128 vt2 v2 = rb') (hhas : HasTwoU128 (sp + imm) v1 (sp + imm16) v2 M)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4) (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ M ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M ∗ R) post := by
  subst hsp_eq; rcases hhas with ⟨Rest, hM⟩
  have hM' : M = ptsTo (rb.sp + imm) .full (Arm64.leBytes128 v1) ∗ (ptsTo (rb.sp + imm16) .full (Arm64.leBytes128 v2) ∗ Rest) := hM
  refine KyberSampleStep0.step_seg_ldp128_sp hlen hnorel hal_atom hoff_al hoff_bnd hoff4 hw hdec hsp16 himm16 hrb' (dq := .full) (RAfter := Rest ∗ R) (by rw [hM', AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]) ?_
  rw [← AtomSep.sepConj_assoc (ptsTo (rb.sp + imm16) _ _) Rest R, ← AtomSep.sepConj_assoc (ptsTo (rb.sp + imm) _ _) _ R, ← hM']; exact hcont
private theorem step_sqz_ldr64_sp {onExit : ProcessOutcome → Prop} {M R : SepProp} {atom : CodeAtom} {pl : LinkPlacement}
    {len off off4 : Nat} {w : BitVec 32} {rt : Arm64.Reg} {sp imm : BitVec 64} {dq : Dfrac} {val : BitVec 64} {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = []) (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4) (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.ldr .W64 .X64 false rt (.Offset .sp imm))) (hsp_eq : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hrb' : rb.writeReg .W64 rt val = rb') (hhas : HasU64 (sp + imm) dq val M)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4) (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ M ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M ∗ R) post := by
  subst hsp_eq; rcases hhas with ⟨Rest, hM⟩
  refine KyberSampleStep0.step_seg_ldrx_sp hlen hnorel hal_atom hoff_al hoff_bnd hoff4 hw hdec hsp16 hrb' (dq := dq) (RAfter := Rest ∗ R) (by rw [hM, AtomSep.sepConj_assoc]) ?_
  rw [← AtomSep.sepConj_assoc (ptsTo _ _ _) Rest R, ← hM]; exact hcont
private theorem step_sqz_str64_sp {onExit : ProcessOutcome → Prop} {M M' R : SepProp} {atom : CodeAtom} {pl : LinkPlacement}
    {len off off4 : Nat} {w : BitVec 32} {vt : Arm64.VReg} {sp imm : BitVec 64} {val : BitVec 128} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = []) (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4) (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.strSimd .D64 vt (.Offset .sp imm))) (hsp_eq : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hval : rb.readVReg128 vt = val) (hset : SetUninit8 (sp + imm) (lane64 val ⟨0, by decide⟩) M M')
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M' ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M ∗ R) post := by
  subst hsp_eq; rcases hset with ⟨Rest, hM, hM'⟩
  refine KyberSampleStep0.step_seg_strd_uninit8_sp hlen hnorel hal_atom hoff_al hoff_bnd hoff4 hw hdec hsp16 hval (RAfter := Rest ∗ R) (by rw [hM, AtomSep.sepConj_assoc]) ?_
  rw [← AtomSep.sepConj_assoc (ptsTo _ _ _) Rest R, ← hM']; exact hcont
private theorem step_sqz_str128_addr {onExit : ProcessOutcome → Prop} {M M' R : SepProp} {atom : CodeAtom} {pl : LinkPlacement}
    {len off off4 : Nat} {w : BitVec 32} {vt : Arm64.VReg} {addr : Arm64.AddrMode} {sp off0 : BitVec 64} {val : BitVec 128} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = []) (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4) (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.strSimd .Q128 vt addr)) (hsp_eq : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hea : AtomSep.evalAddrModePure rb addr = (sp + off0, none)) (hval : rb.readVReg128 vt = val) (hset : SetUninit16 (sp + off0) val M M')
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M' ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M ∗ R) post := by
  subst hsp_eq; rcases hset with ⟨Rest, hM, hM'⟩
  refine KyberSampleStep0.step_seg_strq_uninit8_addr hlen hnorel hal_atom hoff_al hoff_bnd hoff4 hw hdec hsp16 hea (off8 := off0 + 8#64) rfl hval (RAfter := Rest ∗ R)
    (by rw [hM, ptsToUninit16_eq_two8 rb.sp off0 (off0 + 8#64) rfl]; apply AtomSep.Entails.antisymm <;> sep_perm) ?_
  have hEq : (ptsTo (rb.sp + off0) .full (Arm64.leBytes64 (lane64 val ⟨0, by decide⟩)) ∗ ptsTo (rb.sp + (off0 + 8#64)) .full (Arm64.leBytes64 (lane64 val ⟨1, by decide⟩)) ∗ (Rest ∗ R)) = (M' ∗ R) := by
    rw [hM', ptsToU128_eq_two64 rb.sp off0 (off0 + 8#64) val rfl]; apply AtomSep.Entails.antisymm <;> sep_perm
  rw [hEq]; exact hcont
private theorem step_sqz_stp128_addr {onExit : ProcessOutcome → Prop} {M M' R : SepProp} {atom : CodeAtom} {pl : LinkPlacement}
    {len off off4 : Nat} {w : BitVec 32} {vt1 vt2 : Arm64.VReg} {addr : Arm64.AddrMode} {sp off0 off16 : BitVec 64} {val1 val2 : BitVec 128} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = []) (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4) (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.stpSimd .Q128 vt1 vt2 addr)) (hsp_eq : rb.sp = sp) (hsp16 : sp.toNat % 16 = 0)
    (hea : AtomSep.evalAddrModePure rb addr = (sp + off0, none)) (hoff16 : off0 + 16#64 = off16)
    (hv1 : rb.readVReg128 vt1 = val1) (hv2 : rb.readVReg128 vt2 = val2) (hset : SetTwoUninit16 (sp + off0) val1 (sp + off16) val2 M M')
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M' ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M ∗ R) post := by
  subst hsp_eq; rcases hset with ⟨Rest, hM, hM'⟩
  have h24 : off0 + 24#64 = off16 + 8#64 := by rw [← hoff16, BitVec.add_assoc]; rfl
  refine KyberSampleStep0.step_seg_stpq_uninit8_addr hlen hnorel hal_atom hoff_al hoff_bnd hoff4 hw hdec hsp16 hea (off8 := off0 + 8#64) rfl hoff16 (off24 := off16 + 8#64) h24 hv1 hv2 (RAfter := Rest ∗ R)
    (by rw [hM, ptsToUninit16_eq_two8 rb.sp off0 (off0 + 8#64) rfl, ptsToUninit16_eq_two8 rb.sp off16 (off16 + 8#64) rfl]; apply AtomSep.Entails.antisymm <;> sep_perm) ?_
  have hEq : (ptsTo (rb.sp + off0) .full (Arm64.leBytes64 (lane64 val1 ⟨0, by decide⟩)) ∗ ptsTo (rb.sp + (off0 + 8#64)) .full (Arm64.leBytes64 (lane64 val1 ⟨1, by decide⟩)) ∗
      ptsTo (rb.sp + off16) .full (Arm64.leBytes64 (lane64 val2 ⟨0, by decide⟩)) ∗ ptsTo (rb.sp + (off16 + 8#64)) .full (Arm64.leBytes64 (lane64 val2 ⟨1, by decide⟩)) ∗ (Rest ∗ R)) = (M' ∗ R) := by
    rw [hM', ptsToU128_eq_two64 rb.sp off0 (off0 + 8#64) val1 rfl, ptsToU128_eq_two64 rb.sp off16 (off16 + 8#64) val2 rfl]; apply AtomSep.Entails.antisymm <;> sep_perm
  rw [hEq]; exact hcont
private theorem step_sqz_pure {onExit : ProcessOutcome → Prop} {M R : SepProp} {atom : CodeAtom} {pl : LinkPlacement}
    {len off off4 : Nat} {w : BitVec 32} {inst : Arm64.Instr} {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = []) (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4) (hw : Arm64.word32OfBytesLE atom.bytes off = w) (hdec : Arm64.decode w = some inst)
    (hev : AtomSep.evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64, rb'))
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4) (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ M ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M ∗ R) post := by
  have hrel_none : AtomSep.ObjLink.relocSiteAt atom.relocs off = none := by rw [hnorel]; rfl
  refine AtomSep.step_atom_pure_noReloc (AtomSep.Entails.refl _) hoff_al (by omega) hrel_none hal_atom (by rw [hw]; exact hdec) hev ?_
  rw [AtomSep.atomAddr_add_off_add4, hoff4]; exact hcont
private theorem evalAddr_gpr_spOff {rb : MachineRegs} {rn : BitVec 5} {sp baseOff imm effOff : BitVec 64} (hrn : rb.readReg64 (.gpr rn) = sp + baseOff) (hadd : baseOff + imm = effOff) :
    AtomSep.evalAddrModePure rb (.Offset (.gpr rn) imm) = (sp + effOff, none) := by dsimp only [AtomSep.evalAddrModePure]; rw [hrn, BitVec.add_assoc, hadd]
private theorem evalAddr_gpr_spOff_unscaled {rb : MachineRegs} {rn : BitVec 5} {sp baseOff imm effOff : BitVec 64} (hrn : rb.readReg64 (.gpr rn) = sp + baseOff) (hadd : baseOff + imm = effOff) :
    AtomSep.evalAddrModePure rb (.UnscaledOffset (.gpr rn) imm) = (sp + effOff, none) := by dsimp only [AtomSep.evalAddrModePure]; rw [hrn, BitVec.add_assoc, hadd]
private theorem evalAddr_sp_imm {rb : MachineRegs} {sp imm : BitVec 64} (hsp : rb.sp = sp) : AtomSep.evalAddrModePure rb (.Offset .sp imm) = (sp + imm, none) := by subst hsp; rfl
private theorem enter_seg_block_bal {onExit : ProcessOutcome → Prop} {atom sub : CodeAtom} {pl : LinkPlacement} {ctx M R : SepProp} [SepPersistent ctx] {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (startOff : Nat) (hcode : ctx ⊢ CodeAtomLoaded atom pl) (hsub : CodeAtomLoaded atom pl ⊢ CodeAtomLoaded sub (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)))
    (hcont : Reaches onExit ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)).atomAddr sub.id + 0#64) (CodeAtomLoaded sub (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)) ∗ (regsOwn rb ∗ (M ∗ (R ∗ ctx)))) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 startOff) (ctx ∗ (regsOwn rb ∗ (M ∗ R))) post := by refine enter_seg_block startOff hcode hsub ?_; rw [AtomSep.sepConj_assoc M R ctx]; exact hcont
private theorem exit_seg_block_bal {onExit : ProcessOutcome → Prop} {atom sub : CodeAtom} {pl : LinkPlacement} {ctx M R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp} (startOff lenOff : Nat)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (startOff + lenOff)) (ctx ∗ (regsOwn rb ∗ (M ∗ R))) post) :
    Reaches onExit ((shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)).atomAddr sub.id + BitVec.ofNat 64 lenOff) (CodeAtomLoaded sub (shiftPl pl (pl.atomAddr atom.id + BitVec.ofNat 64 startOff)) ∗ (regsOwn rb ∗ (M ∗ (R ∗ ctx)))) post := by
  rw [← AtomSep.sepConj_assoc M R ctx]; exact exit_seg_block startOff lenOff hcont

private def block11Uninit (sp : BitVec 64) (off : Nat) : SepProp :=
  (((ptsToUninit (sp + BitVec.ofNat 64 off) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 16)) 16) ∗
    (ptsToUninit (sp + BitVec.ofNat 64 (off + 32)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 48)) 16)) ∗
   ((ptsToUninit (sp + BitVec.ofNat 64 (off + 64)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 80)) 16) ∗
    (ptsToUninit (sp + BitVec.ofNat 64 (off + 96)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 112)) 16))) ∗
  ((ptsToUninit (sp + BitVec.ofNat 64 (off + 128)) 16 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 144)) 16) ∗
   ptsToUninit (sp + BitVec.ofNat 64 (off + 160)) 8)
private theorem ptsToUninit_168_eq_block11Uninit (sp : BitVec 64) (off : Nat) :
    ptsToUninit (sp + BitVec.ofNat 64 off) 168 = block11Uninit sp off := by
  have h1 : ptsToUninit (sp + BitVec.ofNat 64 off) 168 = (ptsToUninit (sp + BitVec.ofNat 64 off) 160 ∗ ptsToUninit (sp + BitVec.ofNat 64 (off + 160)) 8) := by
    rw [show (168 : Nat) = 160 + 8 from rfl, AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]
  rw [h1, KyberSampleStep0.ptsToUninit_eq_uninit16Range (sp := sp) off 10 (by decide)]
  dsimp only [KyberSampleStep0.uninit16Range, block11Uninit, Nat.reduceAdd]; simp only [Nat.add_assoc]; apply AtomSep.Entails.antisymm <;> sep_perm
private theorem ptsToUninit_504_eq_3blocks (sp : BitVec 64) (off : Nat) :
    ptsToUninit (sp + BitVec.ofNat 64 off) 504 = (block11Uninit sp off ∗ (block11Uninit sp (off + 168) ∗ block11Uninit sp (off + 336))) := by
  rw [show (504 : Nat) = 168 + 336 from rfl, AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add,
      show (336 : Nat) = 168 + 168 from rfl, AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add, Nat.add_assoc,
      ptsToUninit_168_eq_block11Uninit, ptsToUninit_168_eq_block11Uninit, ptsToUninit_168_eq_block11Uninit]
private theorem ptsToUninit_2016_eq_12blocks (sp : BitVec 64) (base : Nat) :
    ptsToUninit (sp + BitVec.ofNat 64 base) 2016 =
      (((block11Uninit sp base ∗ (block11Uninit sp (base + 168) ∗ block11Uninit sp (base + 336))) ∗
        (block11Uninit sp (base + 504) ∗ (block11Uninit sp (base + 672) ∗ block11Uninit sp (base + 840)))) ∗
       ((block11Uninit sp (base + 1008) ∗ (block11Uninit sp (base + 1176) ∗ block11Uninit sp (base + 1344))) ∗
        (block11Uninit sp (base + 1512) ∗ (block11Uninit sp (base + 1680) ∗ block11Uninit sp (base + 1848))))) := by
  have hs1 : ptsToUninit (sp + BitVec.ofNat 64 base) 2016 = (ptsToUninit (sp + BitVec.ofNat 64 base) 1008 ∗ ptsToUninit (sp + BitVec.ofNat 64 (base + 1008)) 1008) := by
    rw [show (2016 : Nat) = 1008 + 1008 from rfl, AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]
  have hs2 : ∀ o, ptsToUninit (sp + BitVec.ofNat 64 o) 1008 = (ptsToUninit (sp + BitVec.ofNat 64 o) 504 ∗ ptsToUninit (sp + BitVec.ofNat 64 (o + 504)) 504) := fun o => by
    rw [show (1008 : Nat) = 504 + 504 from rfl, AtomSep.ptsToUninit_add (by decide), AtomSep.atomAddr_add_off_add]
  rw [hs1, hs2 base, hs2 (base + 1008), ptsToUninit_504_eq_3blocks, ptsToUninit_504_eq_3blocks, ptsToUninit_504_eq_3blocks, ptsToUninit_504_eq_3blocks]

private theorem fold_block11_rate21 (sp : BitVec 64) (off : Nat) (s : KeccakState)
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : BitVec 128} {d20 : BitVec 64}
    (h0 : lane64 v0 ⟨0, by decide⟩ = s.getD 0 0#64) (h1 : lane64 v0 ⟨1, by decide⟩ = s.getD 1 0#64)
    (h2 : lane64 v1 ⟨0, by decide⟩ = s.getD 2 0#64) (h3 : lane64 v1 ⟨1, by decide⟩ = s.getD 3 0#64)
    (h4 : lane64 v2 ⟨0, by decide⟩ = s.getD 4 0#64) (h5 : lane64 v2 ⟨1, by decide⟩ = s.getD 5 0#64)
    (h6 : lane64 v3 ⟨0, by decide⟩ = s.getD 6 0#64) (h7 : lane64 v3 ⟨1, by decide⟩ = s.getD 7 0#64)
    (h8 : lane64 v4 ⟨0, by decide⟩ = s.getD 8 0#64) (h9 : lane64 v4 ⟨1, by decide⟩ = s.getD 9 0#64)
    (h10 : lane64 v5 ⟨0, by decide⟩ = s.getD 10 0#64) (h11 : lane64 v5 ⟨1, by decide⟩ = s.getD 11 0#64)
    (h12 : lane64 v6 ⟨0, by decide⟩ = s.getD 12 0#64) (h13 : lane64 v6 ⟨1, by decide⟩ = s.getD 13 0#64)
    (h14 : lane64 v7 ⟨0, by decide⟩ = s.getD 14 0#64) (h15 : lane64 v7 ⟨1, by decide⟩ = s.getD 15 0#64)
    (h16 : lane64 v8 ⟨0, by decide⟩ = s.getD 16 0#64) (h17 : lane64 v8 ⟨1, by decide⟩ = s.getD 17 0#64)
    (h18 : lane64 v9 ⟨0, by decide⟩ = s.getD 18 0#64) (h19 : lane64 v9 ⟨1, by decide⟩ = s.getD 19 0#64)
    (h20 : d20 = s.getD 20 0#64) :
    ((((AtomSep.ptsToU128 (sp + BitVec.ofNat 64 off) .full v0 ∗ AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 16)) .full v1) ∗
       (AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 32)) .full v2 ∗ AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 48)) .full v3)) ∗
      ((AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 64)) .full v4 ∗ AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 80)) .full v5) ∗
       (AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 96)) .full v6 ∗ AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 112)) .full v7))) ∗
     ((AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 128)) .full v8 ∗ AtomSep.ptsToU128 (sp + BitVec.ofNat 64 (off + 144)) .full v9) ∗
      ptsTo (sp + BitVec.ofNat 64 (off + 160)) .full (Arm64.leBytes64 d20))) =
    ptsTo (sp + BitVec.ofNat 64 off) .full (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak.keccakExtractRate 21 s) := by
  have hs : ∀ (k : Nat) (v : BitVec 128), AtomSep.ptsToU128 (sp + BitVec.ofNat 64 k) .full v =
      (ptsTo (sp + BitVec.ofNat 64 k) .full (Arm64.leBytes64 (lane64 v ⟨0, by decide⟩)) ∗
       ptsTo (sp + BitVec.ofNat 64 (k + 8)) .full (Arm64.leBytes64 (lane64 v ⟨1, by decide⟩))) := fun k v =>
    ptsToU128_eq_two64 sp (BitVec.ofNat 64 k) (BitVec.ofNat 64 (k + 8)) v (by rw [BitVec.ofNat_add])
  rw [← fold_rate21LanesAt]; dsimp only [rate21LanesAt, KyberSampleStep0.rate21LanesFrom]
  rw [hs off v0, hs (off + 16) v1, hs (off + 32) v2, hs (off + 48) v3, hs (off + 64) v4,
      hs (off + 80) v5, hs (off + 96) v6, hs (off + 112) v7, hs (off + 128) v8, hs (off + 144) v9,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
  simp only [Nat.add_assoc]; apply AtomSep.Entails.antisymm <;> sep_perm

private def BupdTree (M M' : SepProp) : Prop := M ⊢ |==> M'
private theorem bupdTree_refl (M : SepProp) : BupdTree M M := AtomSep.bupd_intro M
private theorem bupdTree_u128_uninit (a : BitVec 64) (v : BitVec 128) : BupdTree (AtomSep.ptsToU128 a .full v) (ptsToUninit a 16) :=
  AtomSep.spatial_ptsTo_bupd_uninit_0 (AtomSep.Entails.refl _) (AtomSep.length_leBytes128 v) rfl
private theorem bupdTree_sep {L L' R R' : SepProp} (hL : BupdTree L L') (hR : BupdTree R R') : BupdTree (L ∗ R) (L' ∗ R') :=
  AtomSep.Entails.trans (AtomSep.sepConj_mono hL hR) (AtomSep.bupd_sepConj _ _)
private theorem reaches_bupd_spills {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom M M' S R : SepProp} {post : BitVec 64 → SepProp} (hb : BupdTree M M')
    (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ ((M' ∗ S) ∗ R))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ ((M ∗ S) ∗ R))) post :=
  AtomSep.Reaches.bupd_left (bupdTree_sep (bupdTree_refl ctx) (bupdTree_sep (bupdTree_refl regsAtom) (bupdTree_sep (bupdTree_sep hb (bupdTree_refl S)) (bupdTree_refl R)))) hcont
private theorem reaches_repack_spills {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom M1 M2 S R : SepProp} {post : BitVec 64 → SepProp} (heq : M1 = M2)
    (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ ((M2 ∗ S) ∗ R))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ ((M1 ∗ S) ∗ R))) post := by rw [heq]; exact hcont
private theorem reaches_fold_sqz {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom M S1 S2 R : SepProp} {post : BitVec 64 → SepProp} (heq : S1 = S2)
    (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ ((M ∗ S2) ∗ R))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ ((M ∗ S1) ∗ R))) post := by rw [heq]; exact hcont

section SqzMeta
open Lean Meta Elab Tactic
private meta def evalNatLit? (e : Expr) : Option Nat :=
  let ec := e.cleanupAnnotations
  if let some n := ec.rawNatLit? then some n
  else if ec.isAppOfArity ``OfNat.ofNat 3 then (ec.getArg! 1).rawNatLit? else none
private meta def evalBvLit? (e : Expr) : Option (Nat × Nat) :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``BitVec.ofNat 2 then
    match evalNatLit? (ec.getArg! 0), evalNatLit? (ec.getArg! 1) with | some w, some v => some (w, v % (1 <<< w)) | _, _ => none
  else if ec.isAppOfArity ``OfNat.ofNat 3 then
    let ty := (ec.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 then
      match evalNatLit? (ty.getArg! 0), evalNatLit? (ec.getArg! 1) with | some w, some v => some (w, v % (1 <<< w)) | _, _ => none
    else none
  else none
private meta def mkRawBv64 (n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit (n % (1 <<< 64)))
private meta def mkRawBv32 (n : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 32) (mkRawNatLit (n % (1 <<< 32)))
private meta def extractSpAddOff? (spExpr addr : Expr) : Option Nat :=
  let ac := addr.cleanupAnnotations
  if ac == spExpr then some 0
  else if ac.isAppOfArity ``HAdd.hAdd 6 && ac.getArg! 4 == spExpr then
    match evalBvLit? (ac.getArg! 5) with | some (64, off) => some off | _ => none
  else none
private meta partial def buildBalSep (xs : Array Expr) (lo hi : Nat) : Expr :=
  if hi - lo ≤ 1 then xs[lo]!
  else let mid := (lo + hi) / 2; mkApp2 (mkConst ``AtomSep.sepConj) (buildBalSep xs lo mid) (buildBalSep xs mid hi)
private meta def mkWord32FromTreeProof (atomExpr treeConst treeOkConst : Expr) (nWords off : Nat) (wExpr : Expr) : MetaM Expr := do
  let offE := mkRawNatLit off; let bv32 := mkApp (mkConst ``BitVec) (mkRawNatLit 32)
  let someW := mkApp2 (mkConst ``Option.some [Level.zero]) bv32 wExpr
  let hoffAl ← mkExpectedTypeHint (← mkEqRefl (mkRawNatLit 0)) (← mkEq (← mkAppM ``HMod.hMod #[offE, mkRawNatLit 4]) (mkRawNatLit 0))
  let hLookup ← mkExpectedTypeHint (← mkEqRefl someW) (← mkEq (mkApp2 (mkConst ``AtomSep.ObjLink.CodeWordTree.lookupRaw) treeConst (← mkAppM ``HDiv.hDiv #[offE, mkRawNatLit 4])) someW)
  pure <| mkAppN (mkConst ``AtomSep.ObjLink.CodeWordTree.word32OfBytesLE_of_lookupRaw) #[atomExpr, treeConst, mkRawNatLit nWords, offE, wExpr, treeOkConst, hoffAl, hLookup]
private meta def mkFastDecodeProof (wU32 : UInt32) (wLit instExpr : Expr) : MetaM Expr := do
  let someInst := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr
  let tryMask (lemNm : Name) (mask val : UInt32) : MetaM (Option Expr) := do
    if (wU32 &&& mask) == val then
      let hu ← mkExpectedTypeHint (← mkEqRefl (mkRawBv32 val.toNat)) (← mkEq (← mkAppM ``HAnd.hAnd #[wLit, mkRawBv32 mask.toNat]) (mkRawBv32 val.toNat))
      let prf ← mkAppOptM lemNm #[some wLit, some instExpr, some hu]
      let hf ← mkExpectedTypeHint (← mkEqRefl someInst) (← inferType prf).bindingDomain!
      return some (mkApp prf hf)
    return none
  if let some p ← tryMask ``Ntt1024InvV0.decode_simdLdstUnsigned_eq 0x3f000000 0x3d000000 then return p
  if let some p ← tryMask ``decode_simdPermute_eq 0xbf208c00 0x0e000800 then return p
  if let some p ← tryMask ``Ntt1024InvV0.decode_simdThreeSame_eq 0x9f200400 0x0e200400 then return p
  mkExpectedTypeHint (← mkEqRefl someInst) (← mkEq (mkApp (mkConst ``Arm64.decode) wLit) someInst)
private meta partial def findHasU128Clean? (spExpr targetAddr : Expr) (immNat : Nat) (M : Expr) : Option (Expr × Expr) := do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.ptsToU128 3 then
    if extractSpAddOff? spExpr (mC.getArg! 0) == some immNat && (mC.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full then
      let val := mC.getArg! 2; return (val, mkApp2 (mkConst ``Ntt1024InvV0.hasU128_here) targetAddr val)
    failure
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0; let r := mC.getArg! 1
    if let some (val, hL) := findHasU128Clean? spExpr targetAddr immNat l then return (val, mkApp5 (mkConst ``Ntt1024InvV0.hasU128_left) targetAddr val l r hL)
    if let some (val, hR) := findHasU128Clean? spExpr targetAddr immNat r then return (val, mkApp5 (mkConst ``Ntt1024InvV0.hasU128_right) targetAddr val l r hR)
  failure
private meta partial def findHasTwoU128? (spExpr a1 a2 : Expr) (o1 o2 : Nat) (M : Expr) : Option (Expr × Expr × Expr) := do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0; let r := mC.getArg! 1
    if let some (v1, v2, hL) := findHasTwoU128? spExpr a1 a2 o1 o2 l then return (v1, v2, mkAppN (mkConst ``hasTwoU128_left) #[a1, a2, v1, v2, l, r, hL])
    if let some (v1, v2, hR) := findHasTwoU128? spExpr a1 a2 o1 o2 r then return (v1, v2, mkAppN (mkConst ``hasTwoU128_right) #[a1, a2, v1, v2, l, r, hR])
    if let some (v1, h1) := findHasU128Clean? spExpr a1 o1 l then
      if let some (v2, h2) := findHasU128Clean? spExpr a2 o2 r then return (v1, v2, mkAppN (mkConst ``hasTwoU128_lr) #[a1, a2, v1, v2, l, r, h1, h2])
    if let some (v2, h1) := findHasU128Clean? spExpr a2 o2 l then
      if let some (v1, h2) := findHasU128Clean? spExpr a1 o1 r then return (v1, v2, mkAppN (mkConst ``hasTwoU128_rl) #[a1, a2, v1, v2, l, r, h1, h2])
  failure
private meta partial def findSetU128? (spExpr targetAddr newVal : Expr) (immNat : Nat) (M : Expr) : Option (Expr × Expr) := do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.ptsToU128 3 then
    if extractSpAddOff? spExpr (mC.getArg! 0) == some immNat && (mC.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full then
      return (mkApp3 (mkConst ``AtomSep.ptsToU128) targetAddr (mkConst ``AtomSep.Dfrac.full) newVal, mkApp3 (mkConst ``Ntt1024InvV0.setU128_here) targetAddr (mC.getArg! 2) newVal)
    failure
  if mC.isAppOfArity ``AtomSep.ptsToUninit 2 then
    if extractSpAddOff? spExpr (mC.getArg! 0) == some immNat && evalNatLit? (mC.getArg! 1) == some 16 then
      return (mkApp3 (mkConst ``AtomSep.ptsToU128) targetAddr (mkConst ``AtomSep.Dfrac.full) newVal, mkApp2 (mkConst ``Ntt1024InvV0.setU128_uninit) targetAddr newVal)
    failure
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0; let r := mC.getArg! 1
    if let some (l', hL) := findSetU128? spExpr targetAddr newVal immNat l then return (mkApp2 (mkConst ``AtomSep.sepConj) l' r, mkApp6 (mkConst ``Ntt1024InvV0.setU128_left) targetAddr newVal l l' r hL)
    if let some (r', hR) := findSetU128? spExpr targetAddr newVal immNat r then return (mkApp2 (mkConst ``AtomSep.sepConj) l r', mkApp6 (mkConst ``Ntt1024InvV0.setU128_right) targetAddr newVal l r r' hR)
  failure
private meta partial def findSetUninit16? (spExpr targetAddr newVal : Expr) (immNat : Nat) (M : Expr) : Option (Expr × Expr) := do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.ptsToUninit 2 then
    if extractSpAddOff? spExpr (mC.getArg! 0) == some immNat && evalNatLit? (mC.getArg! 1) == some 16 then
      return (mkApp3 (mkConst ``AtomSep.ptsToU128) targetAddr (mkConst ``AtomSep.Dfrac.full) newVal, mkApp2 (mkConst ``setUninit16_here) targetAddr newVal)
    failure
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0; let r := mC.getArg! 1
    if let some (l', hL) := findSetUninit16? spExpr targetAddr newVal immNat l then return (mkApp2 (mkConst ``AtomSep.sepConj) l' r, mkApp6 (mkConst ``setUninit16_left) targetAddr newVal l l' r hL)
    if let some (r', hR) := findSetUninit16? spExpr targetAddr newVal immNat r then return (mkApp2 (mkConst ``AtomSep.sepConj) l r', mkApp6 (mkConst ``setUninit16_right) targetAddr newVal l r r' hR)
  failure
private meta partial def findSetTwoUninit16? (spExpr a1 v1 a2 v2 : Expr) (o1 o2 : Nat) (M : Expr) : Option (Expr × Expr) := do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0; let r := mC.getArg! 1
    if let some (l', hL) := findSetTwoUninit16? spExpr a1 v1 a2 v2 o1 o2 l then return (mkApp2 (mkConst ``AtomSep.sepConj) l' r, mkAppN (mkConst ``setTwoUninit16_left) #[a1, a2, v1, v2, l, l', r, hL])
    if let some (r', hR) := findSetTwoUninit16? spExpr a1 v1 a2 v2 o1 o2 r then return (mkApp2 (mkConst ``AtomSep.sepConj) l r', mkAppN (mkConst ``setTwoUninit16_right) #[a1, a2, v1, v2, l, r, r', hR])
    if let some (l', h1) := findSetUninit16? spExpr a1 v1 o1 l then
      if let some (r', h2) := findSetUninit16? spExpr a2 v2 o2 r then return (mkApp2 (mkConst ``AtomSep.sepConj) l' r', mkAppN (mkConst ``setTwoUninit16_lr) #[a1, a2, v1, v2, l, l', r, r', h1, h2])
    if let some (l', h1) := findSetUninit16? spExpr a2 v2 o2 l then
      if let some (r', h2) := findSetUninit16? spExpr a1 v1 o1 r then return (mkApp2 (mkConst ``AtomSep.sepConj) l' r', mkAppN (mkConst ``setTwoUninit16_rl) #[a1, a2, v1, v2, l, l', r, r', h1, h2])
  failure
private meta partial def findHasU64? (spExpr targetAddr : Expr) (immNat : Nat) (M : Expr) : Option (Expr × Expr × Expr) := do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.ptsTo 3 then
    if extractSpAddOff? spExpr (mC.getArg! 0) == some immNat then
      let bsC := (mC.getArg! 2).cleanupAnnotations
      if bsC.isAppOfArity ``Arm64.leBytes64 1 then return (mC.getArg! 1, bsC.getArg! 0, mkApp3 (mkConst ``hasU64_here) targetAddr (mC.getArg! 1) (bsC.getArg! 0))
    failure
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0; let r := mC.getArg! 1
    if let some (dq, val, hL) := findHasU64? spExpr targetAddr immNat l then return (dq, val, mkApp6 (mkConst ``hasU64_left) targetAddr dq val l r hL)
    if let some (dq, val, hR) := findHasU64? spExpr targetAddr immNat r then return (dq, val, mkApp6 (mkConst ``hasU64_right) targetAddr dq val l r hR)
  failure
private meta partial def findSetUninit8? (spExpr targetAddr newVal : Expr) (immNat : Nat) (M : Expr) : Option (Expr × Expr) := do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.ptsToUninit 2 then
    if extractSpAddOff? spExpr (mC.getArg! 0) == some immNat && evalNatLit? (mC.getArg! 1) == some 8 then
      return (mkApp3 (mkConst ``AtomSep.ptsTo) targetAddr (mkConst ``AtomSep.Dfrac.full) (mkApp (mkConst ``Arm64.leBytes64) newVal), mkApp2 (mkConst ``setUninit8_here) targetAddr newVal)
    failure
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0; let r := mC.getArg! 1
    if let some (l', hL) := findSetUninit8? spExpr targetAddr newVal immNat l then return (mkApp2 (mkConst ``AtomSep.sepConj) l' r, mkApp6 (mkConst ``setUninit8_left) targetAddr newVal l l' r hL)
    if let some (r', hR) := findSetUninit8? spExpr targetAddr newVal immNat r then return (mkApp2 (mkConst ``AtomSep.sepConj) l r', mkApp6 (mkConst ``setUninit8_right) targetAddr newVal l r r' hR)
  failure
private meta def mkGprRegExpr (idx : Nat) : Expr := mkApp (mkConst ``Arm64.Reg.gpr) (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 5) (mkRawNatLit idx))
private meta def mkVRegExpr (idx : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 5) (mkRawNatLit idx)
private meta def mkRegsWithGpr (f34 sv32 : Array Expr) (rd : Nat) (val : Expr) : Array Expr × Expr :=
  let f34' := if rd < 31 then f34.set! rd val else f34
  (f34', mkAppN (mkConst ``AtomSep.MachineRegs.mk) (f34'.push (mkAppN (mkConst ``AtomSep.SimdRegs.mk) sv32)))
private meta def mkRegsWithVReg (f34 sv32 : Array Expr) (rd : Nat) (val : Expr) : Array Expr × Expr :=
  let sv32' := sv32.set! rd val
  (sv32', mkAppN (mkConst ``AtomSep.MachineRegs.mk) (f34.push (mkAppN (mkConst ``AtomSep.SimdRegs.mk) sv32')))
private meta def mkRegExpr : Arm64.Reg → Expr
  | .sp => mkConst ``Arm64.Reg.sp | .xzr => mkConst ``Arm64.Reg.xzr | .gpr r => mkGprRegExpr r.toNat
private meta def mkAddrOffsetExpr (base : Arm64.Reg) (imm : BitVec 64) : Expr := mkApp2 (mkConst ``Arm64.AddrMode.Offset) (mkRegExpr base) (mkRawBv64 imm.toNat)
private meta def mkAddrUnscaledExpr (base : Arm64.Reg) (imm : BitVec 64) : Expr := mkApp2 (mkConst ``Arm64.AddrMode.UnscaledOffset) (mkRegExpr base) (mkRawBv64 imm.toNat)
private meta def mkBvExpr (w v : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit w) (mkRawNatLit (v % (1 <<< w)))
private meta def mkInstrExpr? : Arm64.Instr → Option Expr
  | .ldrSimd .Q128 vt (.Offset rn imm) => some <| mkApp3 (mkConst ``Arm64.Instr.ldrSimd) (mkConst ``Arm64.SimdMemSize.Q128) (mkVRegExpr vt.toNat) (mkAddrOffsetExpr rn imm)
  | .strSimd .Q128 vt (.Offset rn imm) => some <| mkApp3 (mkConst ``Arm64.Instr.strSimd) (mkConst ``Arm64.SimdMemSize.Q128) (mkVRegExpr vt.toNat) (mkAddrOffsetExpr rn imm)
  | .strSimd .Q128 vt (.UnscaledOffset rn imm) => some <| mkApp3 (mkConst ``Arm64.Instr.strSimd) (mkConst ``Arm64.SimdMemSize.Q128) (mkVRegExpr vt.toNat) (mkAddrUnscaledExpr rn imm)
  | .strSimd .D64 vt (.Offset rn imm) => some <| mkApp3 (mkConst ``Arm64.Instr.strSimd) (mkConst ``Arm64.SimdMemSize.D64) (mkVRegExpr vt.toNat) (mkAddrOffsetExpr rn imm)
  | .ldpSimd .Q128 vt1 vt2 (.Offset rn imm) => some <| mkApp4 (mkConst ``Arm64.Instr.ldpSimd) (mkConst ``Arm64.SimdMemSize.Q128) (mkVRegExpr vt1.toNat) (mkVRegExpr vt2.toNat) (mkAddrOffsetExpr rn imm)
  | .stpSimd .Q128 vt1 vt2 (.Offset rn imm) => some <| mkApp4 (mkConst ``Arm64.Instr.stpSimd) (mkConst ``Arm64.SimdMemSize.Q128) (mkVRegExpr vt1.toNat) (mkVRegExpr vt2.toNat) (mkAddrOffsetExpr rn imm)
  | .ldr .W64 .X64 false rt (.Offset rn imm) => some <| mkApp5 (mkConst ``Arm64.Instr.ldr) (mkConst ``AsmCore.RegWidth.W64) (mkConst ``AsmCore.MemWidth.X64) (mkConst ``Bool.false) (mkRegExpr rt) (mkAddrOffsetExpr rn imm)
  | .simdPermute q sz rm op rn rd => some <| mkApp6 (mkConst ``Arm64.Instr.simdPermute) (mkConst (if q then ``Bool.true else ``Bool.false)) (mkBvExpr 2 sz.toNat) (mkVRegExpr rm.toNat) (mkBvExpr 3 op.toNat) (mkVRegExpr rn.toNat) (mkVRegExpr rd.toNat)
  | .simdThreeSame q u sz rm op rn rd => some <| mkAppN (mkConst ``Arm64.Instr.simdThreeSame) #[mkConst (if q then ``Bool.true else ``Bool.false), mkConst (if u then ``Bool.true else ``Bool.false), mkBvExpr 2 sz.toNat, mkVRegExpr rm.toNat, mkBvExpr 5 op.toNat, mkVRegExpr rn.toNat, mkVRegExpr rd.toNat]
  | .simdDupScalar imm5 rn rd => some <| mkApp3 (mkConst ``Arm64.Instr.simdDupScalar) (mkBvExpr 5 imm5.toNat) (mkVRegExpr rn.toNat) (mkVRegExpr rd.toNat)
  | .logicalShift .W64 .ORR rd rn rm .LSL 0 => some <| mkAppN (mkConst ``Arm64.Instr.logicalShift) #[mkConst ``AsmCore.RegWidth.W64, mkConst ``Arm64.LogicalOp.ORR, mkRegExpr rd, mkRegExpr rn, mkRegExpr rm, mkConst ``Arm64.ShiftType.LSL, mkRawNatLit 0]
  | .addSubImm .W64 .ADD rd rn imm12 sh => some <| mkApp (mkApp5 (mkConst ``Arm64.Instr.addSubImm) (mkConst ``AsmCore.RegWidth.W64) (mkConst ``Arm64.AddSubOp.ADD) (mkRegExpr rd) (mkRegExpr rn) (mkBvExpr 12 imm12.toNat)) (mkConst (if sh then ``Bool.true else ``Bool.false))
  | _ => none
private meta partial def buildBupdForget (spExpr : Expr) (offs : Std.HashSet Nat) (nat16 : Expr) (M : Expr) : Expr × Expr := Id.run do
  let mC := M.cleanupAnnotations
  if mC.isAppOfArity ``AtomSep.ptsToU128 3 then
    if (mC.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full then
      if let some off := extractSpAddOff? spExpr (mC.getArg! 0) then
        if offs.contains off then return (mkApp2 (mkConst ``AtomSep.ptsToUninit) (mC.getArg! 0) nat16, mkApp2 (mkConst ``bupdTree_u128_uninit) (mC.getArg! 0) (mC.getArg! 2))
  if mC.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mC.getArg! 0; let r := mC.getArg! 1
    let (l', hL) := buildBupdForget spExpr offs nat16 l; let (r', hR) := buildBupdForget spExpr offs nat16 r
    return (mkApp2 (mkConst ``AtomSep.sepConj) l' r', mkApp6 (mkConst ``bupdTree_sep) l l' r r' hL hR)
  return (M, mkApp (mkConst ``bupdTree_refl) M)
end SqzMeta

open Lean Meta Elab Tactic in
local elab "sqz_bal_mem" : tactic => do
  let g0 ← getMainGoal
  let gNext ← g0.withContext do
    let goalTy := (← instantiateMVars (← g0.getType)).cleanupAnnotations
    let onExit := goalTy.getArg! 0; let pc := goalTy.getArg! 1; let P := goalTy.getArg! 2; let post := goalTy.getArg! 3
    let cExpr := P.getArg! 0; let bExpr := P.getArg! 1
    let regsAtom := bExpr.getArg! 0; let restExpr := bExpr.getArg! 1
    let spExpr := (regsAtom.getArg! 0).cleanupAnnotations.getArg! 31
    let bv64Ty := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
    let addInst ← synthInstance (mkApp3 (mkConst ``HAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty)
    let nat16 := mkNatLit 16
    let flat ← AtomSep.flattenSepConj restExpr
    let mut origSpill : Array Expr := #[]; let mut canonSpill : Array Expr := #[]
    let mut sqzAtom? : Option Expr := none; let mut frameAtoms : Array Expr := #[]
    for a in flat.atoms do
      let ac := a.cleanupAnnotations
      if ac.isAppOfArity ``AtomSep.ptsTo 3 && (ac.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full && (ac.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.leBytes128 1 then
        if let some off := extractSpAddOff? spExpr (ac.getArg! 0) then
          origSpill := origSpill.push a
          let addrC := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst spExpr (mkRawBv64 off)
          canonSpill := canonSpill.push (mkApp3 (mkConst ``AtomSep.ptsToU128) addrC (mkConst ``AtomSep.Dfrac.full) ((ac.getArg! 2).cleanupAnnotations.getArg! 0)); continue
      if ac.isAppOfArity ``AtomSep.ptsToUninit 2 && evalNatLit? (ac.getArg! 1) == some 16 then
        if let some off := extractSpAddOff? spExpr (ac.getArg! 0) then
          origSpill := origSpill.push a
          let addrC := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst spExpr (mkRawBv64 off)
          canonSpill := canonSpill.push (mkApp2 (mkConst ``AtomSep.ptsToUninit) addrC nat16); continue
      if ac.isAppOfArity ``AtomSep.ptsToUninit 2 && (evalNatLit? (ac.getArg! 1) == some 2016 || evalNatLit? (ac.getArg! 1) == some 672) then
        sqzAtom? := some a; continue
      if ac.isAppOfArity ``AtomSep.ptsTo 3 && (ac.getArg! 2).cleanupAnnotations.isAppOfArity ``Arm64.leBytes64 1 then
        if let some off := extractSpAddOff? spExpr (ac.getArg! 0) then
          origSpill := origSpill.push a
          let addrC := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst spExpr (mkRawBv64 off)
          canonSpill := canonSpill.push (mkApp3 (mkConst ``AtomSep.ptsTo) addrC (ac.getArg! 1) (ac.getArg! 2)); continue
      frameAtoms := frameAtoms.push a
    let some sqzAtom := sqzAtom? | throwError "sqz_bal_mem: ptsToUninit 2016/672 not found"
    let p (a b : Expr) := mkApp2 (mkConst ``AtomSep.sepConj) a b
    let (rFrame, _) := AtomSep.unflattenSepBig frameAtoms
    let bOrig := p regsAtom (p (p (buildBalSep origSpill 0 origSpill.size) sqzAtom) rFrame)
    let bCanon := p regsAtom (p (p (buildBalSep canonSpill 0 canonSpill.size) sqzAtom) rFrame)
    let some hPerm ← AtomSep.SepTacImpl.proveSepPermEq bExpr bOrig | throwError "sqz_bal_mem: entry perm failed"
    let hEq ← mkEqTrans hPerm (← mkExpectedTypeHint (← mkEqRefl bCanon) (← mkEq bOrig bCanon))
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit pc (p cExpr bCanon) post) (← g0.getTag)
    g0.assign (mkAppN (mkConst ``Ntt1024InvV0.reaches_eq_body_after_code) #[onExit, pc, cExpr, bExpr, bCanon, post, hEq, nextMVar])
    return nextMVar.mvarId!
  replaceMainGoal [gNext]

open Lean Meta Elab Tactic in
local elab "sym_sqz_fast" ppSpace atomId:ident ppSpace hlenId:ident ppSpace hnorelId:ident
    ppSpace halId:ident ppSpace hsp16Id:ident ppSpace "to" ppSpace stopStx:num : tactic => do
  let g0 ← getMainGoal
  let gFin ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
    let atomNm ← resolveGlobalConstNoOverload atomId; let atomConst := mkConst atomNm
    let hlenPrf := mkConst (← resolveGlobalConstNoOverload hlenId)
    let hnorelPrf := mkConst (← resolveGlobalConstNoOverload hnorelId)
    let halPrf := mkConst (← resolveGlobalConstNoOverload halId)
    let stopOff := stopStx.getNat
    let some segLen := evalNatLit? ((← inferType hlenPrf).cleanupAnnotations.getArg! 2) | throwError "sym_sqz_fast: len"
    let rawBytes ← AtomSep.ObjLink.SliceAtomBytesImpl.extractByteSlice (← AtomSep.ObjLink.SliceAtomBytesImpl.resolveSliceSourceBytes atomConst) 0 segLen
    let segLenExpr := mkRawNatLit segLen
    let (treeConst, treeOkConst, nWords) ← Lean.withExporting (isExporting := false) do
      let some (wtAtomNm, _, tExpr, nWords) ← AtomSep.SymExecImpl.getAtomWordTreeData? atomConst | throwError "sym_sqz_fast: tree"
      let (defNm, okNm) ← AtomSep.SymExecImpl.ensureAtomWordTreeDecl wtAtomNm atomConst tExpr nWords
      pure (mkConst defNm, mkConst okNm, nWords)
    let decCacheRef ← IO.mkRef ({} : Std.HashMap UInt32 (Option (Expr × Expr)))
    let bv64Ty := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
    let addInst ← g0.withContext do synthInstance (mkApp3 (mkConst ``HAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty)
    let mut curGoal := g0
    while true do
      let (done, nextGoal) ← curGoal.withContext do
        let some hsp16Decl := (← getLCtx).findFromUserName? hsp16Id.getId | throwError "sym_sqz_fast: hsp16"
        let hsp16Prf := hsp16Decl.toExpr
        let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
        let onExit := goalTy.getArg! 0; let pc := goalTy.getArg! 1; let P := goalTy.getArg! 2; let post := goalTy.getArg! 3
        let pcC := pc.cleanupAnnotations
        let some (64, curOff) := evalBvLit? (pcC.getArg! 5) | throwError "sym_sqz_fast: PC"
        if curOff == stopOff then return (true, curGoal)
        if curOff > stopOff || curOff + 4 > segLen then throwError "sym_sqz_fast: +{curOff} past +{stopOff}"
        let baseExpr := pcC.getArg! 4; let cExpr := P.getArg! 0; let plExpr := cExpr.cleanupAnnotations.getArg! 1
        let regsAtom := (P.getArg! 1).getArg! 0; let body := (P.getArg! 1).getArg! 1
        let mExpr := body.getArg! 0; let rExpr := body.getArg! 1
        let rbC := (regsAtom.getArg! 0).cleanupAnnotations
        let f34 := rbC.getAppArgs.extract 0 34; let sv32 := (rbC.getArg! 34).cleanupAnnotations.getAppArgs
        let spExpr := f34[31]!
        let wU32 : UInt32 := (rawBytes.get! curOff).toUInt32 ||| ((rawBytes.get! (curOff + 1)).toUInt32 <<< 8) |||
          ((rawBytes.get! (curOff + 2)).toUInt32 <<< 16) ||| ((rawBytes.get! (curOff + 3)).toUInt32 <<< 24)
        let wLit := mkRawBv32 wU32.toNat
        let some inst := Arm64.decode (BitVec.ofNat 32 wU32.toNat) | throwError "sym_sqz_fast: decode +{curOff}"
        let (instExpr, hdec) ← do
          match (← decCacheRef.get).get? wU32 with
          | some (some pair) => pure pair
          | _ =>
            let some iE := mkInstrExpr? inst | throwError "sym_sqz_fast: unsupported `{repr inst}` at +{curOff}"
            let dP ← mkFastDecodeProof wU32 wLit iE; decCacheRef.modify fun m => m.insert wU32 (some (iE, dP)); pure (iE, dP)
        let offE := mkRawNatLit curOff; let off4 := curOff + 4; let off4E := mkRawNatLit off4
        let pcNext := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst baseExpr (mkRawBv64 off4)
        let hw ← mkWord32FromTreeProof atomConst treeConst treeOkConst nWords curOff wLit
        let hoffAl ← mkExpectedTypeHint (← mkEqRefl (mkRawNatLit 0)) (← mkEq (← mkAppM ``HMod.hMod #[offE, mkRawNatLit 4]) (mkRawNatLit 0))
        let hoffBnd ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offE, mkRawNatLit 4], segLenExpr])
        let hoff4 ← mkExpectedTypeHint (← mkEqRefl off4E) (← mkEq (← mkAppM ``HAdd.hAdd #[offE, mkRawNatLit 4]) off4E)
        let hspEq ← mkEqRefl spExpr
        let mkSpAddr (off : Nat) : Expr := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst spExpr (mkRawBv64 off)
        let mkNext (rbNew mNew : Expr) : MetaM Expr := do
          mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit pcNext
            (mkApp2 (mkConst ``AtomSep.sepConj) cExpr (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``AtomSep.regsOwn) rbNew)
              (mkApp2 (mkConst ``AtomSep.sepConj) mNew rExpr))) post) (← curGoal.getTag)
        let emitPure (rbNew hev : Expr) : MetaM (Bool × MVarId) := do
          let nextMVar ← mkNext rbNew mExpr
          curGoal.assign (mkAppN (mkConst ``step_sqz_pure) #[onExit, mExpr, rExpr, atomConst, plExpr, segLenExpr,
            offE, off4E, wLit, instExpr, rbC, rbNew, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hev, nextMVar])
          return (false, nextMVar.mvarId!)
        match inst with
        | .ldrSimd .Q128 vt (.Offset .sp imm) =>
          let o := imm.toNat
          let some (valE, hHas) := findHasU128Clean? spExpr (mkSpAddr o) o mExpr | throwError "HasU128 sp+{o}"
          let (_, rbNew) := mkRegsWithVReg f34 sv32 vt.toNat valE; let nextMVar ← mkNext rbNew mExpr
          let hrb' ← mkExpectedTypeHint (← mkEqRefl rbNew) (← mkEq (mkApp3 (mkConst ``AtomSep.MachineRegs.writeVReg128) rbC (mkVRegExpr vt.toNat) valE) rbNew)
          curGoal.assign (mkAppN (mkConst ``Ntt1024InvV0.step_inv_ldr128_sp) #[onExit, mExpr, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkVRegExpr vt.toNat, spExpr, mkRawBv64 o, valE, rbC, rbNew, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, hrb', hHas, nextMVar])
          return (false, nextMVar.mvarId!)
        | .strSimd .Q128 vt (.Offset .sp imm) =>
          let o := imm.toNat; let aE := mkSpAddr o; let v := sv32[vt.toNat]!
          let hval ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbC (mkVRegExpr vt.toNat)) v)
          if let some (mNew, hSet) := findSetU128? spExpr aE v o mExpr then
            let nextMVar ← mkNext rbC mNew
            curGoal.assign (mkAppN (mkConst ``Ntt1024InvV0.step_inv_str128_sp) #[onExit, mExpr, mNew, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkVRegExpr vt.toNat, spExpr, mkRawBv64 o, v, rbC, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, hval, hSet, nextMVar])
            return (false, nextMVar.mvarId!)
          else if let some (mNew, hSet) := findSetUninit16? spExpr aE v o mExpr then
            let nextMVar ← mkNext rbC mNew; let hea := mkAppN (mkConst ``evalAddr_sp_imm) #[rbC, spExpr, mkRawBv64 o, hspEq]
            curGoal.assign (mkAppN (mkConst ``step_sqz_str128_addr) #[onExit, mExpr, mNew, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkVRegExpr vt.toNat, mkAddrOffsetExpr .sp imm, spExpr, mkRawBv64 o, v, rbC, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, hea, hval, hSet, nextMVar])
            return (false, nextMVar.mvarId!)
          else throwError "SetU128/Uninit16 sp+{o}"
        | .strSimd .Q128 vt (.Offset (.gpr rn) imm) | .strSimd .Q128 vt (.UnscaledOffset (.gpr rn) imm) =>
          let isU := match inst with | .strSimd _ _ (.UnscaledOffset _ _) => true | _ => false
          let rnVal := f34[rn.toNat]!
          let some baseOff := extractSpAddOff? spExpr rnVal | throwError "base x{rn.toNat}"
          let effOff := (baseOff + imm.toNat) % (1 <<< 64); let v := sv32[vt.toNat]!
          let some (mNew, hSet) := findSetUninit16? spExpr (mkSpAddr effOff) v effOff mExpr | throwError "SetUninit16 sp+{effOff}"
          let nextMVar ← mkNext rbC mNew
          let hrn ← mkExpectedTypeHint (← mkEqRefl rnVal) (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbC (mkGprRegExpr rn.toNat)) rnVal)
          let hadd ← mkExpectedTypeHint (← mkEqRefl (mkRawBv64 effOff)) (← mkEq (← mkAppM ``HAdd.hAdd #[mkRawBv64 baseOff, mkRawBv64 imm.toNat]) (mkRawBv64 effOff))
          let hea := mkAppN (mkConst (if isU then ``evalAddr_gpr_spOff_unscaled else ``evalAddr_gpr_spOff)) #[rbC, mkVRegExpr rn.toNat, spExpr, mkRawBv64 baseOff, mkRawBv64 imm.toNat, mkRawBv64 effOff, hrn, hadd]
          let hval ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbC (mkVRegExpr vt.toNat)) v)
          curGoal.assign (mkAppN (mkConst ``step_sqz_str128_addr) #[onExit, mExpr, mNew, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkVRegExpr vt.toNat, if isU then mkAddrUnscaledExpr (.gpr rn) imm else mkAddrOffsetExpr (.gpr rn) imm, spExpr, mkRawBv64 effOff, v, rbC, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, hea, hval, hSet, nextMVar])
          return (false, nextMVar.mvarId!)
        | .stpSimd .Q128 vt1 vt2 (.Offset (.gpr rn) imm) =>
          let rnVal := f34[rn.toNat]!
          let some baseOff := extractSpAddOff? spExpr rnVal | throwError "stp base"
          let eff0 := (baseOff + imm.toNat) % (1 <<< 64); let eff16 := (eff0 + 16) % (1 <<< 64); let v1 := sv32[vt1.toNat]!; let v2 := sv32[vt2.toNat]!
          let some (mNew, hSet) := findSetTwoUninit16? spExpr (mkSpAddr eff0) v1 (mkSpAddr eff16) v2 eff0 eff16 mExpr | throwError "SetTwoUninit16"
          let nextMVar ← mkNext rbC mNew
          let hrn ← mkExpectedTypeHint (← mkEqRefl rnVal) (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbC (mkGprRegExpr rn.toNat)) rnVal)
          let hadd ← mkExpectedTypeHint (← mkEqRefl (mkRawBv64 eff0)) (← mkEq (← mkAppM ``HAdd.hAdd #[mkRawBv64 baseOff, mkRawBv64 imm.toNat]) (mkRawBv64 eff0))
          let hea := mkAppN (mkConst ``evalAddr_gpr_spOff) #[rbC, mkVRegExpr rn.toNat, spExpr, mkRawBv64 baseOff, mkRawBv64 imm.toNat, mkRawBv64 eff0, hrn, hadd]
          let hoff16 ← mkExpectedTypeHint (← mkEqRefl (mkRawBv64 eff16)) (← mkEq (← mkAppM ``HAdd.hAdd #[mkRawBv64 eff0, mkRawBv64 16]) (mkRawBv64 eff16))
          let hv1 ← mkExpectedTypeHint (← mkEqRefl v1) (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbC (mkVRegExpr vt1.toNat)) v1)
          let hv2 ← mkExpectedTypeHint (← mkEqRefl v2) (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbC (mkVRegExpr vt2.toNat)) v2)
          curGoal.assign (mkAppN (mkConst ``step_sqz_stp128_addr) #[onExit, mExpr, mNew, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkVRegExpr vt1.toNat, mkVRegExpr vt2.toNat, mkAddrOffsetExpr (.gpr rn) imm, spExpr, mkRawBv64 eff0, mkRawBv64 eff16, v1, v2, rbC, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, hea, hoff16, hv1, hv2, hSet, nextMVar])
          return (false, nextMVar.mvarId!)
        | .ldpSimd .Q128 vt1 vt2 (.Offset .sp imm) =>
          let o1 := imm.toNat; let o2 := (o1 + 16) % (1 <<< 64)
          let some (v1, v2, hHas) := findHasTwoU128? spExpr (mkSpAddr o1) (mkSpAddr o2) o1 o2 mExpr | throwError "HasTwoU128"
          let (sv1, _) := mkRegsWithVReg f34 sv32 vt1.toNat v1; let (_, rbNew) := mkRegsWithVReg f34 sv1 vt2.toNat v2; let nextMVar ← mkNext rbNew mExpr
          let himm16 ← mkExpectedTypeHint (← mkEqRefl (mkRawBv64 o2)) (← mkEq (← mkAppM ``HAdd.hAdd #[mkRawBv64 o1, mkRawBv64 16]) (mkRawBv64 o2))
          let hrb' ← mkExpectedTypeHint (← mkEqRefl rbNew) (← mkEq (mkApp3 (mkConst ``AtomSep.MachineRegs.writeVReg128) (mkApp3 (mkConst ``AtomSep.MachineRegs.writeVReg128) rbC (mkVRegExpr vt1.toNat) v1) (mkVRegExpr vt2.toNat) v2) rbNew)
          curGoal.assign (mkAppN (mkConst ``step_sqz_ldp128_sp) #[onExit, mExpr, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkVRegExpr vt1.toNat, mkVRegExpr vt2.toNat, spExpr, mkRawBv64 o1, mkRawBv64 o2, v1, v2, rbC, rbNew, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, himm16, hrb', hHas, nextMVar])
          return (false, nextMVar.mvarId!)
        | .strSimd .D64 vt (.Offset .sp imm) =>
          let o := imm.toNat; let v := sv32[vt.toNat]!
          let fin0 := mkApp3 (mkConst ``Fin.mk) (mkRawNatLit 2) (mkRawNatLit 0) (← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit 0, mkRawNatLit 2]))
          let l0 := mkApp2 (mkConst ``LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64) v fin0
          let some (mNew, hSet) := findSetUninit8? spExpr (mkSpAddr o) l0 o mExpr | throwError "SetUninit8 sp+{o}"
          let nextMVar ← mkNext rbC mNew
          let hval ← mkExpectedTypeHint (← mkEqRefl v) (← mkEq (mkApp2 (mkConst ``AtomSep.MachineRegs.readVReg128) rbC (mkVRegExpr vt.toNat)) v)
          curGoal.assign (mkAppN (mkConst ``step_sqz_str64_sp) #[onExit, mExpr, mNew, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkVRegExpr vt.toNat, spExpr, mkRawBv64 o, v, rbC, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, hval, hSet, nextMVar])
          return (false, nextMVar.mvarId!)
        | .ldr .W64 .X64 false (.gpr rt) (.Offset .sp imm) =>
          let o := imm.toNat
          let some (dq, val, hHas) := findHasU64? spExpr (mkSpAddr o) o mExpr | throwError "HasU64 sp+{o}"
          let (_, rbNew) := mkRegsWithGpr f34 sv32 rt.toNat val; let nextMVar ← mkNext rbNew mExpr
          let hrb' ← mkExpectedTypeHint (← mkEqRefl rbNew) (← mkEq (mkApp4 (mkConst ``AtomSep.MachineRegs.writeReg) rbC (mkConst ``AsmCore.RegWidth.W64) (mkGprRegExpr rt.toNat) val) rbNew)
          curGoal.assign (mkAppN (mkConst ``step_sqz_ldr64_sp) #[onExit, mExpr, rExpr, atomConst, plExpr, segLenExpr, offE, off4E, wLit, mkGprRegExpr rt.toNat, spExpr, mkRawBv64 o, dq, val, rbC, rbNew, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4, hw, hdec, hspEq, hsp16Prf, hrb', hHas, nextMVar])
          return (false, nextMVar.mvarId!)
        | .simdPermute true 3#2 rm op rn rd =>
          let (opC, evC) := if op == 3#3 then (``Ntt1024Base.simdZip1_2d, ``evalPure_zip1_2d) else (``Ntt1024Base.simdZip2_2d, ``evalPure_zip2_2d)
          emitPure (mkRegsWithVReg f34 sv32 rd.toNat (mkApp2 (mkConst opC) sv32[rn.toNat]! sv32[rm.toNat]!)).2 (mkAppN (mkConst evC) #[pc, mkVRegExpr rm.toNat, mkVRegExpr rn.toNat, mkVRegExpr rd.toNat, rbC])
        | .simdThreeSame true false 2#2 rm 3#5 rn rd =>
          if rm != rn then throwError "sym_sqz_fast: simdThreeSame"
          emitPure (mkRegsWithVReg f34 sv32 rd.toNat sv32[rn.toNat]!).2 (mkAppN (mkConst ``evalPure_mov_v16b) #[pc, mkVRegExpr rn.toNat, mkVRegExpr rd.toNat, rbC])
        | .simdDupScalar 24#5 rn rd =>
          let fin1 := mkApp3 (mkConst ``Fin.mk) (mkRawNatLit 2) (mkRawNatLit 1) (← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit 1, mkRawNatLit 2]))
          let resV := mkApp3 (mkConst ``BitVec.zeroExtend) (mkRawNatLit 64) (mkRawNatLit 128) (mkApp2 (mkConst ``LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64) sv32[rn.toNat]! fin1)
          emitPure (mkRegsWithVReg f34 sv32 rd.toNat resV).2 (mkAppN (mkConst ``evalPure_dup_d1) #[pc, mkVRegExpr rn.toNat, mkVRegExpr rd.toNat, rbC])
        | .logicalShift .W64 .ORR (.gpr rd) .xzr .xzr .LSL 0 =>
          emitPure (mkRegsWithGpr f34 sv32 rd.toNat (mkRawBv64 0)).2 (mkAppN (mkConst ``evalPure_mov_xzr) #[pc, mkGprRegExpr rd.toNat, rbC])
        | .addSubImm .W64 .ADD (.gpr rd) rn imm12 sh =>
          let immVal := if sh then imm12.toNat <<< 12 else imm12.toNat
          let imm12E := mkBvExpr 12 imm12.toNat; let shE := mkConst (if sh then ``Bool.true else ``Bool.false)
          let rnE := mkRegExpr rn; let rnVal := match rn with | .sp => spExpr | .gpr r => f34[r.toNat]! | .xzr => mkRawBv64 0
          let zextImm := mkApp3 (mkConst ``BitVec.zeroExtend) (mkRawNatLit 12) (mkRawNatLit 64) imm12E
          let rhsImm ← if sh then mkAppM ``HShiftLeft.hShiftLeft #[zextImm, mkRawNatLit 12] else pure zextImm
          let (resE, hres) ← match extractSpAddOff? spExpr rnVal with
            | some 0 =>
              let res := mkSpAddr immVal
              pure (res, ← mkExpectedTypeHint (← mkEqRefl res) (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbC rnE, rhsImm]) res))
            | some baseOff =>
              let eff := (baseOff + immVal) % (1 <<< 64); let res := mkSpAddr eff
              let hadd ← mkExpectedTypeHint (← mkEqRefl (mkRawBv64 eff)) (← mkEq (← mkAppM ``HAdd.hAdd #[mkRawBv64 baseOff, mkRawBv64 immVal]) (mkRawBv64 eff))
              pure (res, mkAppN (mkConst ``Ntt1024InvV0.bv64_add_assoc_lit) #[spExpr, mkRawBv64 baseOff, mkRawBv64 immVal, mkRawBv64 eff, hadd])
            | none =>
              let res := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst rnVal (mkRawBv64 immVal)
              pure (res, ← mkExpectedTypeHint (← mkEqRefl res) (← mkEq (← mkAppM ``HAdd.hAdd #[mkApp2 (mkConst ``AtomSep.MachineRegs.readReg64) rbC rnE, rhsImm]) res))
          emitPure (mkRegsWithGpr f34 sv32 rd.toNat resE).2 (mkAppN (mkConst ``Ntt1024InvV0.evalPure_add_imm64_lit) #[pc, mkGprRegExpr rd.toNat, rnE, imm12E, shE, rbC, resE, hres])
        | _ => throwError "sym_sqz_fast: unsupported `{repr inst}` at +{curOff}"
      if done then break
      curGoal := nextGoal
    return curGoal
  replaceMainGoal [gFin]

open Lean Meta Elab Tactic in
local elab "bupd_forget_sp16 " spStx:term:max ppSpace "[" offsStx:num,* "]" : tactic => do
  let g0 ← getMainGoal
  let gNext ← g0.withContext do
    let spExpr ← Lean.Elab.Term.elabTerm spStx none
    let mut offs : Std.HashSet Nat := {}
    for o in offsStx.getElems do offs := offs.insert o.getNat
    let goalTy := (← instantiateMVars (← g0.getType)).cleanupAnnotations
    let onExit := goalTy.getArg! 0; let pc := goalTy.getArg! 1; let P := goalTy.getArg! 2; let post := goalTy.getArg! 3
    let cExpr := P.getArg! 0; let regsAtom := (P.getArg! 1).getArg! 0; let body := (P.getArg! 1).getArg! 1
    let mAll := body.getArg! 0; let rExpr := body.getArg! 1
    let mSpills := mAll.getArg! 0; let mSqz := mAll.getArg! 1
    let (mSpills', hBupd) := buildBupdForget spExpr offs (mkNatLit 16) mSpills
    let p (a b : Expr) := mkApp2 (mkConst ``AtomSep.sepConj) a b
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit pc (p cExpr (p regsAtom (p (p mSpills' mSqz) rExpr))) post) (← g0.getTag)
    g0.assign (mkAppN (mkConst ``reaches_bupd_spills) #[onExit, pc, cExpr, regsAtom, mSpills, mSpills', mSqz, rExpr, post, hBupd, nextMVar])
    return nextMVar.mvarId!
  replaceMainGoal [gNext]

private theorem lane64_zext64_mk0 (w : BitVec 64) (h : 0 < 2) : lane64 (BitVec.zeroExtend 128 w) ⟨0, h⟩ = w := lane64_zext64_fin0 w
local macro "sqz_lane" : tactic =>
  `(tactic| simp only [lane64_simdZip1_2d, lane64_simdZip2_2d, lane64_dualLane, lane64_zext64_fin0, lane64_zext64_mk0, Fin.val_zero, Fin.val_one, Nat.reduceEqDiff, ↓reduceIte])
local macro "fold_blk " sp:term:max ppSpace off:num ppSpace st:term : tactic =>
  `(tactic| rw [fold_block11_rate21 $sp $off $st (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane) (by sqz_lane)])

/-! ## 3. Initial 3-Block Squeeze, Reject, & Clamp (`+0x1e90 -> +0x3780 | +0x29bc`) -/

private def encSqzExitVState (rb : MachineRegs) (p01_0 p01_1 p23_0 p23_1 : KeccakState) : Prop :=
  rb.simd.v0 = dualLane p01_0 p01_1 22 ∧ rb.simd.v1 = dualLane p01_0 p01_1 0 ∧
  rb.simd.v2 = dualLane p23_0 p23_1 12 ∧ rb.simd.v5 = dualLane p01_0 p01_1 20 ∧
  rb.simd.v8 = dualLane p01_0 p01_1 1 ∧ rb.simd.v15 = dualLane p01_0 p01_1 2 ∧
  rb.simd.v16 = dualLane p01_0 p01_1 17 ∧ rb.simd.v17 = dualLane p01_0 p01_1 16 ∧
  rb.simd.v18 = dualLane p23_0 p23_1 20 ∧ rb.simd.v20 = dualLane p23_0 p23_1 13 ∧
  rb.simd.v21 = dualLane p23_0 p23_1 19 ∧ rb.simd.v26 = dualLane p01_0 p01_1 12 ∧
  rb.simd.v28 = dualLane p01_0 p01_1 18 ∧ rb.simd.v30 = dualLane p23_0 p23_1 6

private def encPostSqzRest (sp : BitVec 64) (p01_0 p01_1 p23_0 p23_1 : KeccakState) : SepProp :=
  spDual sp 0x460 p23_0 p23_1 20 ∗ spDual sp 0x470 p01_0 p01_1 20 ∗ spDual sp 0x480 p01_0 p01_1 0 ∗ spDual sp 0x490 p01_0 p01_1 16 ∗ spDual sp 0x4a0 p23_0 p23_1 0 ∗
  spDual sp 0x6e0 p01_0 p01_1 5 ∗ spDual sp 0x6f0 p23_0 p23_1 17 ∗ spDual sp 0x700 p23_0 p23_1 12 ∗ spDual sp 0x710 p23_0 p23_1 18 ∗ spDual sp 0x720 p01_0 p01_1 17 ∗
  spDual sp 0x730 p01_0 p01_1 6 ∗ spDual sp 0x740 p01_0 p01_1 12 ∗ spDual sp 0x750 p01_0 p01_1 18 ∗ spDual sp 0x760 p01_0 p01_1 14 ∗ spDual sp 0x790 p23_0 p23_1 15 ∗
  spDual sp 0x7a0 p23_0 p23_1 16 ∗ spDual sp 0x7b0 p23_0 p23_1 7 ∗ spDual sp 0x7c0 p23_0 p23_1 8 ∗ spDual sp 0x7f0 p23_0 p23_1 11 ∗ spDual sp 0x810 p23_0 p23_1 23 ∗
  spDual sp 0x840 p23_0 p23_1 2 ∗ spDual sp 0x850 p01_0 p01_1 15 ∗ spDual sp 0x860 p01_0 p01_1 1 ∗ spDual sp 0x870 p23_0 p23_1 10 ∗ spDual sp 0x880 p23_0 p23_1 1 ∗
  spDual sp 0x890 p01_0 p01_1 19 ∗ spDual sp 0x8c0 p01_0 p01_1 22 ∗ spDual sp 0x8d0 p23_0 p23_1 3 ∗ spDual sp 0x8e0 p23_0 p23_1 5 ∗ spDual sp 0x940 p23_0 p23_1 24 ∗
  spDual sp 0x950 p01_0 p01_1 3 ∗ spDual sp 0x970 p23_0 p23_1 9 ∗ spDual sp 0x980 p23_0 p23_1 4 ∗ spDual sp 0x990 p01_0 p01_1 2 ∗ spU16 sp 0x0f0 ∗ spU16 sp 0x100 ∗
  spU16 sp 0x160 ∗ spU16 sp 0x170 ∗ spU16 sp 0x180 ∗ spU16 sp 0x190 ∗ spU16 sp 0x1a0 ∗ spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗ spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗
  spU16 sp 0x1f0 ∗ spU16 sp 0x200 ∗ spU16 sp 0x210 ∗ spU16 sp 0x220 ∗ spU16 sp 0x230 ∗ spU16 sp 0x240 ∗ spU16 sp 0x250 ∗ spU16 sp 0x260 ∗ spU16 sp 0x270 ∗
  spU16 sp 0x280 ∗ spU16 sp 0x290 ∗ spU16 sp 0x2a0 ∗ spU16 sp 0x2b0 ∗ spU16 sp 0x2c0 ∗ spU16 sp 0x2d0 ∗ spU16 sp 0x2e0 ∗ spU16 sp 0x2f0 ∗ spU16 sp 0x300 ∗
  spU16 sp 0x310 ∗ spU16 sp 0x320 ∗ spU16 sp 0x330 ∗ spU16 sp 0x340 ∗ spU16 sp 0x350 ∗ spU16 sp 0x360 ∗ spU16 sp 0x370 ∗ spU16 sp 0x380 ∗ spU16 sp 0x390 ∗
  spU16 sp 0x3a0 ∗ spU16 sp 0x3b0 ∗ spU16 sp 0x3c0 ∗ spU16 sp 0x3d0 ∗ spU16 sp 0x3e0 ∗ spU16 sp 0x3f0 ∗ spU16 sp 0x400 ∗ spU16 sp 0x410 ∗ spU16 sp 0x420 ∗
  spU16 sp 0x430 ∗ spU16 sp 0x440 ∗ spU16 sp 0x450 ∗ spU16 sp 0x500 ∗ spU16 sp 0x510 ∗ spU16 sp 0x520 ∗ spU16 sp 0x530 ∗ spU16 sp 0x540 ∗ spU16 sp 0x550 ∗
  spU16 sp 0x560 ∗ spU16 sp 0x570 ∗ spU16 sp 0x580 ∗ spU16 sp 0x590 ∗ spU16 sp 0x5a0 ∗ spU16 sp 0x5b0 ∗ spU16 sp 0x5c0 ∗ spU16 sp 0x5d0 ∗ spU16 sp 0x5e0 ∗
  spU16 sp 0x5f0 ∗ spU16 sp 0x600 ∗ spU16 sp 0x610 ∗ spU16 sp 0x620 ∗ spU16 sp 0x630 ∗ spU16 sp 0x640 ∗ spU16 sp 0x650 ∗ spU16 sp 0x660 ∗ spU16 sp 0x670 ∗
  spU16 sp 0x680 ∗ spU16 sp 0x690 ∗ spU16 sp 0x6a0 ∗ spU16 sp 0x6b0 ∗ spU16 sp 0x6c0 ∗ spU16 sp 0x770 ∗ spU16 sp 0x780 ∗ spU16 sp 0x7d0 ∗ spU16 sp 0x830 ∗
  spU16 sp 0x8f0 ∗ spU16 sp 0x900 ∗ spU16 sp 0x910

private theorem bupd_clamp1_postSqz_to_extraHdr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regsAtom rAfter : SepProp} {sp : BitVec 64} {p01_0 p01_1 p23_0 p23_1 : KeccakState} {w11 : BitVec 128} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ctx ∗ (regsAtom ∗ (encExtraHdrSpills sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (clamp1SpillsEnc sp
      (dualLane p01_0 p01_1 4) (dualLane p01_0 p01_1 10) (dualLane p01_0 p01_1 23) (dualLane p01_0 p01_1 9) (dualLane p01_0 p01_1 8) w11
      (dualLane p01_0 p01_1 24) (dualLane p01_0 p01_1 13) (dualLane p01_0 p01_1 7) (dualLane p23_0 p23_1 22) (dualLane p01_0 p01_1 11)
      (dualLane p01_0 p01_1 21) (dualLane p23_0 p23_1 21) ∗ (encPostSqzRest sp p01_0 p01_1 p23_0 p23_1 ∗ rAfter)))) post := by
  unfold clamp1SpillsEnc encPostSqzRest spDual spU16; flat_sp
  prep_sp16 sp [0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x4f0, 0x6d0, 0x6e0, 0x6f0, 0x700, 0x710, 0x720, 0x730, 0x740, 0x750, 0x760, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7f0, 0x810, 0x820, 0x840, 0x850, 0x860, 0x870, 0x880, 0x890, 0x8a0, 0x8b0, 0x8c0, 0x8d0, 0x8e0, 0x930, 0x940, 0x950, 0x960, 0x970, 0x980, 0x990, 0x9a0] [0x0f0, 0x100, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x770, 0x780, 0x7d0, 0x830, 0x8f0, 0x900, 0x910, 0x920]
  change Reaches onExit pc (ctx ∗ (regsAtom ∗ (encExtraHdrSpills sp p01_0 p01_1 p23_0 p23_1 ∗ _))) post
  exact AtomSep.Reaches.mono_pre (by sep_perm) hcont

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4000 in
private theorem enc_squeeze3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) {dqE8 : Dfrac} {rho : List (BitVec 8)} {i : Nat}
    {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0))
    (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2))
    (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3))
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (hmid : EncMidRegs pl sp fp i rb)
    (hv5 : encK5VState rb (keccakF1600 (keccakF1600 s2_0)) (keccakF1600 (keccakF1600 s3_0)))
    (hcont : ∀ (rbSqz : MachineRegs) (w920 : BitVec 128),
      let p01_0 := keccakPermuteN 2 s0_0; let p01_1 := keccakPermuteN 2 s1_0
      let p23_0 := keccakPermuteN 2 s2_0; let p23_1 := keccakPermuteN 2 s3_0
      EncPostSqueezeRegs pl sp fp i rbSqz → rbSqz.x8 = 0#64 → rbSqz.x9 = (sp + 0x70e0#64) + 11#64 →
      encSqzExitVState rbSqz p01_0 p01_1 p23_0 p23_1 → w920 = dualLane p23_0 p23_1 14 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x25d0#64)
        (ctx ∗ (regsOwn rbSqz ∗ (encRowConsts sp dqE8 rho ∗
          (sqz4 (sp + 0x70e0#64) 504 .full
             (shake128FirstBlocks (shake128Seed rho i 0) 3) (shake128FirstBlocks (shake128Seed rho i 1) 3)
             (shake128FirstBlocks (shake128Seed rho i 2) 3) (shake128FirstBlocks (shake128Seed rho i 3) 3) ∗
           (clamp1SpillsEnc sp
              (dualLane p01_0 p01_1 4) (dualLane p01_0 p01_1 10) (dualLane p01_0 p01_1 23)
              (dualLane p01_0 p01_1 9) (dualLane p01_0 p01_1 8) w920
              (dualLane p01_0 p01_1 24) (dualLane p01_0 p01_1 13) (dualLane p01_0 p01_1 7)
              (dualLane p23_0 p23_1 22) (dualLane p01_0 p01_1 11) (dualLane p01_0 p01_1 21) (dualLane p23_0 p23_1 21) ∗
            (encPostSqzRest sp p01_0 p01_1 p23_0 p23_1 ∗ R)))))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x1e90#64)
      (ctx ∗ (regsOwn rb ∗ (encRowConsts sp dqE8 rho ∗
        (encAfterK5Spills sp s0_0 s1_0 s2_0 s3_0 ∗ (ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))))) post := by
  rcases hmid with ⟨hsp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  rcases hv5 with ⟨w5_0, w5_1, w5_2, w5_3, w5_4, w5_5, w5_6, w5_7, w5_8, w5_9, w5_10, w5_11, w5_12, w5_13, w5_14, w5_15, w5_16⟩
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pstate, fpsr, sv⟩
  rcases sv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
    v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩
  dsimp only at hsp hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx29
  dsimp only at w5_0 w5_1 w5_2 w5_3 w5_4 w5_5 w5_6 w5_7 w5_8 w5_9 w5_10 w5_11 w5_12 w5_13 w5_14 w5_15 w5_16
  cases hsp.symm; subst hx20 w5_0 w5_1 w5_2 w5_3 w5_4 w5_5 w5_6 w5_7 w5_8 w5_9 w5_10 w5_11 w5_12 w5_13 w5_14 w5_15 w5_16
  unfold encRowConsts encAfterK5Spills spDual spU16; dsimp only
  sqz_bal_mem
  rw [ptsToUninit_2016_eq_12blocks sp 0x70e0]; dsimp only [block11Uninit, Nat.reduceAdd]
  refine enter_seg_block_bal 0x1e90 hctx.code (encSqz3AAtom_sub pl) ?_
  sym_sqz_fast encSqz3AAtom encSqz3AAtom_len encSqz3AAtom_norel encSqz3AAtom_align hsp16 to 0x1d0
  refine bind_regs_code fun rbS1 hrbS1 => exit_seg_block_bal 0x1e90 0x1d0 ?_; rw [hrbS1]
  refine enter_seg_block_bal 0x2060 hctx.code (encSqz3BAtom_sub pl) ?_
  sym_sqz_fast encSqz3BAtom encSqz3BAtom_len encSqz3BAtom_norel encSqz3BAtom_align hsp16 to 0x1d0
  refine bind_regs_code fun rbS2 hrbS2 => exit_seg_block_bal 0x2060 0x1d0 ?_; rw [hrbS2]
  refine enter_seg_block_bal 0x2230 hctx.code (encSqz3CAtom_sub pl) ?_
  sym_sqz_fast encSqz3CAtom encSqz3CAtom_len encSqz3CAtom_norel encSqz3CAtom_align hsp16 to 0x1d0
  refine bind_regs_code fun rbS3 hrbS3 => exit_seg_block_bal 0x2230 0x1d0 ?_; rw [hrbS3]
  refine enter_seg_block_bal 0x2400 hctx.code (encSqz3DAtom_sub pl) ?_
  sym_sqz_fast encSqz3DAtom encSqz3DAtom_len encSqz3DAtom_norel encSqz3DAtom_align hsp16 to 0x1d0
  refine bind_regs_code fun rbSqz hrbSqz => exit_seg_block_bal 0x2400 0x1d0 ?_
  refine reaches_fold_sqz (S2 := sqz4 (sp + 0x70e0#64) 504 .full
      (shake128FirstBlocks (shake128Seed rho i 0) 3) (shake128FirstBlocks (shake128Seed rho i 1) 3)
      (shake128FirstBlocks (shake128Seed rho i 2) 3) (shake128FirstBlocks (shake128Seed rho i 3) 3)) ?_ ?_
  · fold_blk sp 0x70e0 s0_0; fold_blk sp 0x7188 (keccakF1600 s0_0); fold_blk sp 0x7230 (keccakF1600 (keccakF1600 s0_0))
    fold_blk sp 0x72d8 s1_0; fold_blk sp 0x7380 (keccakF1600 s1_0); fold_blk sp 0x7428 (keccakF1600 (keccakF1600 s1_0))
    fold_blk sp 0x74d0 s2_0; fold_blk sp 0x7578 (keccakF1600 s2_0); fold_blk sp 0x7620 (keccakF1600 (keccakF1600 s2_0))
    fold_blk sp 0x76c8 s3_0; fold_blk sp 0x7770 (keccakF1600 s3_0); fold_blk sp 0x7818 (keccakF1600 (keccakF1600 s3_0))
    rw [fold_rate21_three (sp := sp) (startOff := 0x70e0), shake128FirstBlocks_three_of_absorb hs0,
        fold_rate21_three (sp := sp) (startOff := 0x72d8), shake128FirstBlocks_three_of_absorb hs1,
        fold_rate21_three (sp := sp) (startOff := 0x74d0), shake128FirstBlocks_three_of_absorb hs2,
        fold_rate21_three (sp := sp) (startOff := 0x76c8), shake128FirstBlocks_three_of_absorb hs3, ← fold_sqz4_504]
    apply AtomSep.Entails.antisymm <;> sep_perm
  bupd_forget_sp16 sp [0x0f0, 0x100, 0x160, 0x170, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x560, 0x570, 0x580, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x6a0, 0x6b0, 0x6c0, 0x770, 0x780, 0x7d0, 0x830, 0x8f0, 0x900, 0x910]
  refine reaches_repack_spills (M2 := encRowConsts sp dqE8 rho ∗
      (clamp1SpillsEnc sp (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 4)
         (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 10) (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 23)
         (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 9) (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 8)
         (dualLane (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) 14) (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 24)
         (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 13) (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 7)
         (dualLane (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) 22) (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 11)
         (dualLane (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) 21) (dualLane (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) 21) ∗
       encPostSqzRest sp (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0)))
    (by dsimp only [encRowConsts, clamp1SpillsEnc, encPostSqzRest, spDual, spU16, AtomSep.ptsToU128, keccakPermuteN]; sep_perm) ?_
  have hps_sqz : EncPostSqueezeRegs pl sp fp i rbSqz := by
    rw [hrbSqz]; exact ⟨rfl, by dsimp only; rw [← BitVec.ofNat_add], hx19, rfl, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx29⟩
  have hv_sqz : encSqzExitVState rbSqz (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) := by
    unfold encSqzExitVState; rw [hrbSqz]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact AtomSep.Reaches.mono_pre (by sep_perm) (hcont rbSqz _ hps_sqz (by rw [hrbSqz]) (by rw [hrbSqz]) hv_sqz rfl)

private theorem perm_to_wrap {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx regsAtom rc sq cl ps cn sl r : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (cn ∗ (sq ∗ (sl ∗ (cl ∗ (ps ∗ (rc ∗ r)))))))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (rc ∗ (sq ∗ (cl ∗ (ps ∗ (cn ∗ (sl ∗ r)))))))) post := AtomSep.Reaches.mono_pre (by sep_perm) h
private theorem perm_to_clamp {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx regsAtom u7 cn sl cl ps rc r : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (cn ∗ (cl ∗ (ps ∗ (rc ∗ (sl ∗ (u7 ∗ r)))))))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (u7 ∗ (cn ∗ (sl ∗ (cl ∗ (ps ∗ (rc ∗ r)))))))) post := AtomSep.Reaches.mono_pre (by sep_perm) h
private theorem swap_head_pair {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {ctx regsAtom a b c r : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (ctx ∗ (regsAtom ∗ (b ∗ (c ∗ (a ∗ r))))) post) :
    Reaches onExit pc (ctx ∗ (regsAtom ∗ (a ∗ (b ∗ (c ∗ r))))) post := AtomSep.Reaches.mono_pre (by sep_perm) h

set_option maxHeartbeats 400000 in
theorem enc_init3_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx] (hctx : EncapsSampleCtx pl ctx)
    {sp fp : BitVec 64} (hsp16 : sp.toNat % 16 = 0) (hspBnd : sp.toNat + 0x8000 ≤ 2 ^ 64)
    {dqE8 : Dfrac} {rho : List (BitVec 8)} {i : Nat} {s0_0 s1_0 s2_0 s3_0 : KeccakState}
    (hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 0))
    (hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 1))
    (hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 2))
    (hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho i 3))
    {rb : MachineRegs} {post : BitVec 64 → SepProp} (hmid : EncMidRegs pl sp fp i rb)
    (hv5 : encK5VState rb (keccakF1600 (keccakF1600 s2_0)) (keccakF1600 (keccakF1600 s3_0)))
    (hcontDone : ∀ (rb' : MachineRegs) (h0 h1 h2 h3 : List (BitVec 16)),
      EncPostSqueezeRegs pl sp fp i rb' → RowClampedInv rho i 0 256 256 256 256 h0 h1 h2 h3 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x3780#64)
        (ctx ∗ (regsOwn rb' ∗ (encRowConsts sp dqE8 rho ∗ encRowScratchUninit sp ∗
          cnts4 (sp + 0x60c0#64) 256 256 256 256 ∗ slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗
          ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))) post)
    (hcontMore : ∀ (rb' : MachineRegs) (d0 d1 d2 d3 : Nat) (h0 h1 h2 h3 : List (BitVec 16)),
      EncPostSqueezeRegs pl sp fp i rb' →
      encExtraHdrVState rb' (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) →
      (d0 < 256 ∨ d1 < 256 ∨ d2 < 256 ∨ d3 < 256) → RowClampedInv rho i 0 d0 d1 d2 d3 h0 h1 h2 h3 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x29bc#64)
        (ctx ∗ (regsOwn rb' ∗ (encRowConsts sp dqE8 rho ∗
          encExtraHdrSpills sp (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) ∗
          cnts4 (sp + 0x60c0#64) d0 d1 d2 d3 ∗ slots4 (sp + 0x0a30#64) h0 h1 h2 h3 ∗
          ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x1e90#64)
      (ctx ∗ (regsOwn rb ∗ (encRowConsts sp dqE8 rho ∗ encAfterK5Spills sp s0_0 s1_0 s2_0 s3_0 ∗
        cnts4 (sp + 0x60c0#64) 0 0 0 0 ∗ ptsTo (sp + 0x0a30#64) .full (List.replicate 2176 0#8) ∗
        ptsToUninit (sp + 0x70e0#64) 2016 ∗ R))) post := by
  let z272 := List.replicate 272 0#16
  have hslots_eq : ptsTo (sp + 0x0a30#64) .full (List.replicate 2176 0#8) = slots4 (sp + 0x0a30#64) z272 z272 z272 z272 := by
    rw [replicate_2176_eq_four_slots544 sp 0x0a30]; unfold slots4
    rw [show (sp + 0x0a30#64) + 544#64 = sp + BitVec.ofNat 64 (0x0a30 + 0x220) by bv_omega,
        show (sp + 0x0a30#64) + 1088#64 = sp + BitVec.ofNat 64 (0x0a30 + 0x440) by bv_omega,
        show (sp + 0x0a30#64) + 1632#64 = sp + BitVec.ofNat 64 (0x0a30 + 0x660) by bv_omega]
  rw [hslots_eq]
  refine AtomSep.Reaches.mono_pre (by sep_perm)
    (enc_squeeze3_ok (R := cnts4 (sp + 0x60c0#64) 0 0 0 0 ∗ (slots4 (sp + 0x0a30#64) z272 z272 z272 z272 ∗ R))
      (dqE8 := dqE8) hctx hsp16 hs0 hs1 hs2 hs3 hmid hv5 fun rbSqz _ hps_sqz hx8 hx9 hv_sqz hv11 => ?_)
  refine perm_to_wrap (enter_wrap_block 0x25d0 hctx.code (rejWrapEnc1Atom_sub pl) ?_)
  refine rejWrap_enc1_ok (sp_off_no_wrap hspBnd (by decide)) (sp_off_no_wrap hspBnd (by decide))
    (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3)
    rejSlotClampedInv_init.1 rejSlotClampedInv_init.1 rejSlotClampedInv_init.1 rejSlotClampedInv_init.1
    hx8 hx9 hps_sqz.2.2.2.2.2.2.2.2.2.1 hps_sqz.2.2.1 hps_sqz.2.2.2.2.2.2.2.2.2.2.1
    fun rbW hkW hr0 hr1 hr2 hr3 => exit_wrap_block 0x25d0 0x334 ?_
  refine bupd_sqz4_504_to_uninit (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3)
    (shake128FirstBlocks_length _ 3) (shake128FirstBlocks_length _ 3) ?_
  have hpsW : EncPostSqueezeRegs pl sp fp i rbW := hps_sqz.of_wrapKeep hkW
  have hsimdW : rbW.simd = rbSqz.simd := hkW.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine perm_to_clamp (enter_clamp1_block 0x2904 hctx.code (rejClampEnc1Atom_sub pl) ?_)
  refine rejClampEnc1_ok hsp16 hr0 hr1 hr2 hr3 hpsW.1 hpsW.2.2.2.2.2.2.2.2.1
    (fun rbD hkD _ hc0 hc1 hc2 hc3 => ?_) (fun rbM hkM hsimdM hltM _ _ _ _ => ?_)
  · refine exit_clamp1_block 0x2904 0xe7c (swap_head_pair (bupd_clamp1_postSqz_to_extraHdr (bupd_encExtraHdr_to_scratch ?_)))
    rw [List.nil_append] at hc0 hc1 hc2 hc3
    exact AtomSep.Reaches.mono_pre (by sep_perm) (hcontDone rbD _ _ _ _ (hpsW.of_clampKeep hkD) ⟨hc0, hc1, hc2, hc3⟩)
  · refine exit_clamp1_block 0x2904 0xb8 (swap_head_pair (bupd_clamp1_postSqz_to_extraHdr ?_))
    rcases hv_sqz with ⟨ev0, ev1, ev2, ev5, ev8, ev15, ev16, ev17, ev18, ev20, ev21, ev26, ev28, ev30⟩
    have hvM : encExtraHdrVState rbM (keccakPermuteN 2 s0_0) (keccakPermuteN 2 s1_0) (keccakPermuteN 2 s2_0) (keccakPermuteN 2 s3_0) := by
      unfold encExtraHdrVState; rw [hsimdM, hsimdW]; dsimp +zetaDelta only [KyberSampleClamp.clamp1Simd]
      exact ⟨ev0, ev1, ev2, rfl, rfl, ev5, rfl, rfl, ev8, rfl, hv11, rfl, rfl,
             ev15, ev16, ev17, ev18, ev20, ev21, rfl, rfl, rfl, ev26, ev28, rfl, ev30, rfl⟩
    exact AtomSep.Reaches.mono_pre (by sep_perm)
      (hcontMore rbM _ _ _ _ _ _ _ _ (hpsW.of_clampKeep hkM) hvM hltM
        ⟨rej_init3_clamped i 0 rfl, rej_init3_clamped i 1 rfl, rej_init3_clamped i 2 rfl, rej_init3_clamped i 3 rfl⟩)

end LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleEncaps1
