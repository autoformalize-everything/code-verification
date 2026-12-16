/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.Sep.Tactics

/-!
# Musl `_Exit` Proof (`VerifiedLibraries.Musl.Proofs.UnderExit`)

Verifies `exit_exitAtom` (`_Exit`: `sxtw x9, w0; mov w8, #94; mov x0, x9; svc #0`) directly via
`sym_steps` + `step_atom_svc_exit_group_noReloc`, providing both `under_exit_reaches` for arbitrary
continuations `post` and the non-returning `@[fn_spec "_Exit"]` contract `under_exit_sym_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

private theorem sxtw_mask_eq_signExtend (x : BitVec 64) :
    x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if x.getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      (x.truncate 32).signExtend 64 := by
  have hMask : BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = 0x00000000ffffffff#64 := rfl
  rw [hMask]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hMaskBit : ∀ j, j < 64 → (0x00000000ffffffff#64).getLsbD j = decide (j < 32) := by
    decide
  have hAllOnes : ∀ j, j < 64 → (0xffffffffffffffff#64).getLsbD j = true := by decide
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_signExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
    BitVec.msb_eq_getLsbD_last, hMaskBit i hi, hi, decide_true, Bool.true_and]
  by_cases hlt : i < 32
  · simp [hlt]
  · cases h31 : x.getLsbD 31 <;> simp [hlt, hAllOnes i hi]

public section

/-- Non-returning AAPCS64 contract for `_Exit(status)`: consumes the process output streams and
    filesystem state together with the pure `onExit` obligation for `(rb.x0.truncate 32).signExtend 64`,
    establishing `post := fun _ _ => ⌜False⌝`. -/
@[expose] def underExitSpec (onExit : ProcessOutcome → Prop)
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs }⌝ ∗
    stdoutStream outBytes ∗
    stderrStream errBytes ∗
    fsEntries dq entries
  post := fun _ _ => ⌜False⌝

#derive_abi_frames underExitSpec

/-- `exit_exitAtom` (`_Exit`) terminates the process via `SYS_exit_group` with exit code
    `(rb.x0.truncate 32).signExtend 64`, establishing `Reaches` for any `post`. -/
theorem under_exit_reaches {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded exit_exitAtom pl)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs }) :
    Reaches onExit (pl.atomAddr exit_exitAtom.id)
      (ctx ∗ regsOwn rb ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗
        fsEntries dq entries ∗ R)
      post := by
  sym_steps
  exact step_atom_svc_exit_group_noReloc (off := 0x0c) hctx (hnr := rfl) (hexit := fun fs hfs => by
    dsimp only []
    rw [sxtw_mask_eq_signExtend]
    exact hexit fs hfs)

/-- `exit_exitAtom` satisfies the non-returning `underExitSpec`. -/
theorem under_exit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.atomAddr exit_exitAtom.id)
      (CodeAtomLoaded exit_exitAtom pl)
      (underExitSpec onExit outBytes errBytes dq entries) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [underExitSpec]
  refine Reaches.mono_pre (P' :=
    ⌜∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs }⌝ ∗
    (CodeAtomLoaded exit_exitAtom pl ∗ regsOwn rb ∗ stdoutStream outBytes ∗
      stderrStream errBytes ∗ fsEntries dq entries ∗ StackBelow rb.sp 0)) (by sep_perm) ?_
  refine Reaches.pure_left fun hexit => ?_
  exact under_exit_reaches (Entails.refl _) hexit

@[fn_spec "_Exit"]
theorem under_exit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry)
    (hsym : pl.symAddr "_Exit" = pl.atomAddr exit_exitAtom.id) :
    AbiCallOk onExit (pl.symAddr "_Exit")
      (CodeAtomLoaded exit_exitAtom pl)
      (underExitSpec onExit outBytes errBytes dq entries) := by
  rw [hsym]
  exact under_exit_atom_ok onExit pl outBytes errBytes dq entries

end

end VerifiedLibraries.Musl
