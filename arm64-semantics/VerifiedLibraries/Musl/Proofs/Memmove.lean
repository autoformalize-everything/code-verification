/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.Memmove
public import VerifiedLibraries.Musl.Proofs.MemmoveAtoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
import ProofLib.ABI.FrameAuto
import ProofLib.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.MemmoveUninit
import VerifiedLibraries.Musl.Proofs.MemmoveInBuf

/-!
# ProofLib V4 Shallow `memmove` (`compiler_rt.memmove.memmoveFast`) Proofs (`VerifiedLibraries.Musl.Proofs.Memmove`)

Canonical zero-relocation ProofLib V4 (`NoTpidr`, `ProofLib.V4.Shallow`) proofs for stock Zig/musl
`compiler_rt.memmove.memmoveFast` (`95` instructions, `380` B, `stackNeed := 144`, `0` relocations)
backed by the out-of-source generated V4 certificate `VerifiedLibraries.Musl.Generated.MemmoveV4`:
1. `zigMemmoveUninitSpec`: disjoint copy from `ptsTo src dq srcBytes` into `ptsToUninit dst n`
   (`Origins` + `WorldState UninitBuf` + `RegionLiftTerm`),
2. `zigMemmoveSpec`: disjoint copy from `ptsTo src dq srcBytes` overwriting `ptsTo dst .full oldDst`,
3. `zigMemmoveInBufSpec`: overlapping or non-overlapping shift within a single buffer
   `ptsTo buf .full bufBytes` (`Origins` ↔ `FlatFallback` `FlatSlab` + `RegionLiftTerm`).

Each contract exports arbitrary-`CodeAtom` (`*_codeAtom_ok`, `*_codeAtom_sym_ok`), `AtomId`-parametric
(`*_atom_ok`), and canonical `u_zigMemmoveAtom` / `ZigMemmovePlacement` (`*_sym_ok`) theorems.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4
open VerifiedLibraries.Musl.Pure VerifiedLibraries.Musl.Proofs

private theorem matches_zigMemmoveAtomOf (id : AtomId) :
    matchesNoRelocAtom u_zigMemmoveAtom (zigMemmoveAtomOf id) = true := by
  simp only [matchesNoRelocAtom, zigMemmoveAtomOf, beq_self_eq_true, Bool.true_and]
  decide

/-! ## 1. Exported `AbiSpec` Contracts -/

public section

/-- Disjoint `memmove(dst, src, n)` into uninitialized `ptsToUninit dst n` (`stackNeed := 144`). -/
@[expose] def zigMemmoveUninitSpec (dq : Dfrac) (srcBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜srcBytes.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 rb.x2.toNat ∗
    ptsTo rb.x1 dq srcBytes
  post := fun rb rb' =>
    ptsTo rb.x0 .full srcBytes ∗
    ptsTo rb.x1 dq srcBytes ∗
    ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames zigMemmoveUninitSpec

/-- Disjoint `memmove(dst, src, n)` overwriting initialized `ptsTo dst .full oldDst`
    (`stackNeed := 144`, matching `memcpySpec` up to stack headroom). -/
@[expose] def zigMemmoveSpec (dq : Dfrac) (oldDst srcBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜oldDst.length = rb.x2.toNat ∧
      srcBytes.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
    ptsTo rb.x0 .full oldDst ∗
    ptsTo rb.x1 dq srcBytes
  post := fun rb rb' =>
    ptsTo rb.x0 .full srcBytes ∗
    ptsTo rb.x1 dq srcBytes ∗
    ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames zigMemmoveSpec

/-- Single-buffer `memmove(buf + dstOff, buf + srcOff, n)` (`stackNeed := 144`) for arbitrary
    overlapping or non-overlapping offsets `dstOff, srcOff` within `ptsTo buf .full bufBytes`. -/
@[expose] def zigMemmoveInBufSpec (buf : BitVec 64) (bufBytes : List (BitVec 8))
    (dstOff srcOff : Nat) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜rb.x0 = buf + BitVec.ofNat 64 dstOff ∧
      rb.x1 = buf + BitVec.ofNat 64 srcOff ∧
      dstOff + rb.x2.toNat ≤ bufBytes.length ∧
      srcOff + rb.x2.toNat ≤ bufBytes.length ∧
      buf.toNat + bufBytes.length ≤ 2 ^ 64⌝ ∗
    ptsTo buf .full bufBytes
  post := fun rb rb' =>
    ptsTo buf .full
      (AtomSep.Pure.writeSlice bufBytes dstOff
        (AtomSep.Pure.readSlice bufBytes srcOff rb.x2.toNat)) ∗
    ⌜rb'.x0 = rb.x0⌝

#derive_abi_frames zigMemmoveInBufSpec

end

private theorem zigMemmoveUninitV4Spec_toAbiSpec (dq : Dfrac) (srcBytes : List (BitVec 8)) :
    V4CallSpec.toAbiSpec tplCc3_1 144 (zigMemmoveUninitV4Spec dq srcBytes) =
      zigMemmoveUninitSpec dq srcBytes := rfl

private theorem zigMemmoveInBufV4Spec_toAbiSpec (buf : BitVec 64) (bufBytes : List (BitVec 8))
    (dstOff srcOff : Nat) :
    V4CallSpec.toAbiSpec tplCc3_1 144 (zigMemmoveInBufV4Spec buf bufBytes dstOff srcOff) =
      zigMemmoveInBufSpec buf bufBytes dstOff srcOff := rfl

/-! ## 2. Disjoint Uninitialized & Overwriting `memmove` Theorems -/

public section

/-- Arbitrary-`CodeAtom` V4 proof for disjoint uninitialized `memmove` (`0` relocs, `NoTpidr`). -/
theorem zigMemmove_uninit_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dq : Dfrac) (srcBytes : List (BitVec 8))
    (hMatch : matchesNoRelocAtom u_zigMemmoveAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (zigMemmoveUninitSpec dq srcBytes) := by
  rw [← zigMemmoveUninitV4Spec_toAbiSpec dq srcBytes]
  exact zigMemmove_uninit_v4_ok onExit atom pl dq srcBytes hMatch

/-- `AtomId`-parametric V4 proof for disjoint uninitialized `memmove` over `zigMemmoveAtomOf id`. -/
theorem zigMemmove_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dq : Dfrac) (srcBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (zigMemmoveAtomOf id) pl) (zigMemmoveUninitSpec dq srcBytes) :=
  zigMemmove_uninit_codeAtom_ok onExit (zigMemmoveAtomOf id) pl dq srcBytes
    (matches_zigMemmoveAtomOf id)

/-- Symbol-address V4 proof for disjoint uninitialized `memmove` over any matching `CodeAtom`. -/
theorem zigMemmove_uninit_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "memmove" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dq : Dfrac) (srcBytes : List (BitVec 8))
    (hMatch : matchesNoRelocAtom u_zigMemmoveAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (zigMemmoveUninitSpec dq srcBytes) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (zigMemmove_uninit_codeAtom_ok onExit atom pl dq srcBytes hMatch)

/-- Symbol-address V4 proof for disjoint uninitialized `memmove` over `u_zigMemmoveAtom`. -/
theorem zigMemmove_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigMemmovePlacement pl) (hcode : ctx ⊢ ZigMemmoveCtx pl)
    (dq : Dfrac) (srcBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (zigMemmoveUninitSpec dq srcBytes) :=
  zigMemmove_uninit_codeAtom_sym_ok hpl.sym_memmove hcode dq srcBytes
    (matches_zigMemmoveAtomOf u_zigMemmoveAtomId)

/-- Arbitrary-`CodeAtom` V4 proof for disjoint overwriting `memmove` (`0` relocs, `NoTpidr`). -/
theorem zigMemmove_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dq : Dfrac) (oldDst srcBytes : List (BitVec 8))
    (hMatch : matchesNoRelocAtom u_zigMemmoveAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (zigMemmoveSpec dq oldDst srcBytes) := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [zigMemmoveSpec] at hcap ⊢
  refine Reaches.assert_pure
    (φ := oldDst.length = rb.x2.toNat ∧ srcBytes.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (by sep_cancel) fun ⟨hold, hsrc, hdst, hsrc_b⟩ => ?_
  have hBase := (AbiCallOk.def_iff.mp
    (zigMemmove_uninit_codeAtom_ok onExit atom pl dq srcBytes hMatch)) rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.bupd_elim hBase)
  dsimp only [zigMemmoveUninitSpec]
  have hu : ptsTo rb.x0 .full oldDst ⊢ |==> ptsToUninit rb.x0 rb.x2.toNat := by
    simpa [hold] using ptsTo_uninit_of_full rb.x0 oldDst
  refine Entails.trans
    (Q := (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗
      ptsTo rb.x0 .full oldDst ∗ ptsTo rb.x1 dq srcBytes)
    (by sep_cancel) ?_
  refine Entails.trans (bupd_frame_mid hu) (bupd_mono ?_)
  have hp : srcBytes.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64 := ⟨hsrc, hdst, hsrc_b⟩
  exact Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)

/-- `AtomId`-parametric V4 proof for disjoint overwriting `memmove` over `zigMemmoveAtomOf id`. -/
theorem zigMemmove_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dq : Dfrac) (oldDst srcBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (zigMemmoveAtomOf id) pl) (zigMemmoveSpec dq oldDst srcBytes) :=
  zigMemmove_codeAtom_ok onExit (zigMemmoveAtomOf id) pl dq oldDst srcBytes
    (matches_zigMemmoveAtomOf id)

/-- Symbol-address V4 proof for disjoint overwriting `memmove` over any matching `CodeAtom`. -/
theorem zigMemmove_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "memmove" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dq : Dfrac) (oldDst srcBytes : List (BitVec 8))
    (hMatch : matchesNoRelocAtom u_zigMemmoveAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (zigMemmoveSpec dq oldDst srcBytes) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (zigMemmove_codeAtom_ok onExit atom pl dq oldDst srcBytes hMatch)

/-- Symbol-address V4 proof for disjoint overwriting `memmove` over `u_zigMemmoveAtom`. -/
theorem zigMemmove_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigMemmovePlacement pl) (hcode : ctx ⊢ ZigMemmoveCtx pl)
    (dq : Dfrac) (oldDst srcBytes : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (zigMemmoveSpec dq oldDst srcBytes) :=
  zigMemmove_codeAtom_sym_ok hpl.sym_memmove hcode dq oldDst srcBytes
    (matches_zigMemmoveAtomOf u_zigMemmoveAtomId)

/-! ## 3. Single-Buffer Overlapping `memmove` Theorems -/

/-- Arbitrary-`CodeAtom` V4 proof for overlapping single-buffer `memmove` (`0` relocs, `NoTpidr`). -/
theorem zigMemmove_inbuf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (buf : BitVec 64) (bufBytes : List (BitVec 8))
    (dstOff srcOff : Nat)
    (hMatch : matchesNoRelocAtom u_zigMemmoveAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (zigMemmoveInBufSpec buf bufBytes dstOff srcOff) := by
  rw [← zigMemmoveInBufV4Spec_toAbiSpec buf bufBytes dstOff srcOff]
  exact zigMemmove_inbuf_v4_ok onExit atom pl buf bufBytes dstOff srcOff hMatch

/-- `AtomId`-parametric V4 proof for overlapping single-buffer `memmove` over `zigMemmoveAtomOf id`. -/
theorem zigMemmove_inbuf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (buf : BitVec 64) (bufBytes : List (BitVec 8)) (dstOff srcOff : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (zigMemmoveAtomOf id) pl) (zigMemmoveInBufSpec buf bufBytes dstOff srcOff) :=
  zigMemmove_inbuf_codeAtom_ok onExit (zigMemmoveAtomOf id) pl buf bufBytes dstOff srcOff
    (matches_zigMemmoveAtomOf id)

/-- Symbol-address V4 proof for overlapping single-buffer `memmove` over any matching `CodeAtom`. -/
theorem zigMemmove_inbuf_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "memmove" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (buf : BitVec 64) (bufBytes : List (BitVec 8)) (dstOff srcOff : Nat)
    (hMatch : matchesNoRelocAtom u_zigMemmoveAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (zigMemmoveInBufSpec buf bufBytes dstOff srcOff) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (zigMemmove_inbuf_codeAtom_ok onExit atom pl buf bufBytes dstOff srcOff hMatch)

/-- Symbol-address V4 proof for overlapping single-buffer `memmove` over `u_zigMemmoveAtom`. -/
theorem zigMemmove_inbuf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : ZigMemmovePlacement pl) (hcode : ctx ⊢ ZigMemmoveCtx pl)
    (buf : BitVec 64) (bufBytes : List (BitVec 8)) (dstOff srcOff : Nat) :
    AbiCallOk onExit (pl.symAddr "memmove") ctx (zigMemmoveInBufSpec buf bufBytes dstOff srcOff) :=
  zigMemmove_inbuf_codeAtom_sym_ok hpl.sym_memmove hcode buf bufBytes dstOff srcOff
    (matches_zigMemmoveAtomOf u_zigMemmoveAtomId)

end

end VerifiedLibraries.Musl
