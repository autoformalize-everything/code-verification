/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
import ProofLib
import ProofLib.Effects.Hoare
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.MuslRust.Proofs.V4.ShallowHelpers
import VerifiedLibraries.MuslRust.Generated.ExitDecomp

/-!
# MuslRust `_Exit` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.UnderExit`)

Verifies GCC-compiled `exitAtom` (`_Exit`: `sxtw x1, w0; mov x8, #94; mov x0, x1; svc #0`) via
generated ProofLib V4 (`ExitDecomp.exit_lowerSound`) and `SYS_exit_group` (`94`), providing both
a direct `Reaches` theorem (`under_exit_reaches`, without requiring 16-byte stack alignment) for
arbitrary continuations `post` and a non-returning `@[fn_spec "_Exit"]` `AbiCallOk` contract
(`under_exit_sym_ok`) with `post := fun _ _ => ⌜False⌝`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4
open ProofLib.V4.Tactics
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust.V4
open VerifiedLibraries.MuslRust.Generated.ExitDecomp

private theorem sxtw_shl32_ashr32 (x : BitVec 64) :
    BitVec.sshiftRight (x <<< ((32#64).toNat % 64)) ((32#64).toNat % 64) =
      (x.truncate 32).signExtend 64 := by
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, BitVec.truncate_eq_setWidth]
  ext i hi
  simp only [BitVec.getElem_sshiftRight, BitVec.getElem_signExtend]
  by_cases h : i < 32
  · have h1 : 32 + i < 64 := by omega
    have h2 : ¬ (32 + i < 32) := by omega
    simp only [h, h1, h2, ↓reduceDIte, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
    have h3 : 32 + i - 32 = i := by omega
    simp [h3, BitVec.getLsbD_eq_getElem hi]
  · have h1 : ¬ (32 + i < 64) := by omega
    have hmsb : (x <<< 32).msb = x[31] := by
      simp [BitVec.msb_eq_getLsbD_last]
    have hmsb32 : (BitVec.setWidth 32 x).msb = x[31] := by
      simp [BitVec.msb_eq_getLsbD_last]
    simp [h, h1, hmsb, hmsb32]

private theorem sxtw_sbfm31 (dst x : BitVec 64) :
    AsmCore.evalBitfield .W64 .SBFM dst x 0 31 = (x.truncate 32).signExtend 64 := by
  simpa [BitVec.truncate_eq_setWidth] using
    AtomSep.BV.evalBitfield_W64_SBFM_sbfx_zero dst x 31 32 (by omega) rfl

private theorem exit_l2_wp {onExit : ProcessOutcome → Prop}
    {envCtx : Arm64EnvCtx} {tp : BitVec 64} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {x0 x1 x2 x3 x4 x5 : BitVec 64}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (x0.truncate 32).signExtend 64 &&& 0xff#64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs }) :
    (stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } exit_l2 ab
        post tailPost (fun out _ => onExit out)
        [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4, .int .w64 x5] := by
  wp_erased_enter
  wp_erased_steps
  simp only [wpOps, wpOp, envGet, envGetList, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, List.map_cons, List.map_nil, Option.getD_some,
    Val.as64, arm64V4Arch_emitLeak_erased]
  change _ ⊢ (emp ∗ arm64V4Arch.wpSyscall .erased { tlsBase := tp }
    (fun out _ => onExit out) 94#64 _ _)
  refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono (Entails.refl emp) ?_)
  refine arm64V4Arch_wpSyscall_of_execAtEff rfl rfl ?_
  intro pc rb dqTp tr hAlign hMatch
  have hNr : rb.x8 = SYS_EXIT_GROUP := hMatch.1
  have hX0 : rb.x0 = (x0.truncate 32).signExtend 64 := by
    have hx := hMatch.2.1 _ rfl
    dsimp only [Val.as64] at hx
    rw [hx]
    exact sxtw_shl32_ashr32 x0
  have hExec := ExecAtEff.step_sys_exit_obs
    (onExit := fun out _ => onExit out) (pc := pc) (rb := rb)
    (outBytes := outBytes) (errBytes := errBytes) (dq := dq) (entries := entries)
    hAlign (Or.inr hNr) EffExitObs.emp
    (fun _ fs _ hfs => by rw [hX0]; exact hexit fs hfs)
  refine Entails.trans ?_ hExec
  unfold arm64SyscallSite
  simp only [arm64SyscallLeakRes_erased]
  have hDrop : tpidrOwn dqTp tp ⊢ emp := affine_elim _
  refine Entails.trans
    (Q := (codeAt pc (leBytes32 svc0InstrWord) ∗ emp ∗ regsOwn rb ∗
      stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dq entries) ∗ tpidrOwn dqTp tp)
    (by sep_perm) ?_
  exact Entails.trans (sepConj_mono_right _ hDrop) (by sep_perm)

private def underExitV4Spec (onExit : ProcessOutcome → Prop)
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    ∃ₛ x0 : BitVec 64, ∃ₛ x1 : BitVec 64, ∃ₛ x2 : BitVec 64,
    ∃ₛ x3 : BitVec 64, ∃ₛ x4 : BitVec 64, ∃ₛ x5 : BitVec 64,
      ⌜args = [.int .w64 x0, .int .w64 x1, .int .w64 x2,
               .int .w64 x3, .int .w64 x4, .int .w64 x5] ∧
       ∀ fs : FsState, fs.entries = entries →
        onExit { exitCode := (x0.truncate 32).signExtend 64 &&& 0xff#64,
                 signal := none,
                 stdout := outBytes,
                 stderr := errBytes,
                 fs := fs }⌝ ∗
      stdoutStream outBytes ∗
      stderrStream errBytes ∗
      fsEntries dq entries
  post := fun _ _ => ⌜False⌝

private instance underExitV4Spec_pre_noTpidr (onExit : ProcessOutcome → Prop)
    (outBytes errBytes : List (BitVec 8)) (dq : Dfrac) (entries : FsPath → Option FsEntry)
    (args : List Val) :
    SepNoTpidr ((underExitV4Spec onExit outBytes errBytes dq entries).pre args) := by
  dsimp only [underExitV4Spec]; infer_instance

private instance underExitV4Spec_post_noTpidr (onExit : ProcessOutcome → Prop)
    (outBytes errBytes : List (BitVec 8)) (dq : Dfrac) (entries : FsPath → Option FsEntry)
    (args rets : List Val) :
    SepNoTpidr ((underExitV4Spec onExit outBytes errBytes dq entries).post args rets) := by
  dsimp only [underExitV4Spec]; infer_instance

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

/-- `exitAtom` (`_Exit`) terminates the process via `SYS_exit_group` with exit code
    `(rb.x0.truncate 32).signExtend 64`, establishing `Reaches` for any `post`. -/
theorem under_exit_reaches {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)}
    {dq : Dfrac} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded exitAtom pl)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := (rb.x0.truncate 32).signExtend 64 &&& 0xff#64,
               signal := none,
               stdout := outBytes,
               stderr := errBytes,
               fs := fs }) :
    Reaches onExit (pl.atomAddr exitAtom.id)
      (ctx ∗ regsOwn rb ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗
        fsEntries dq entries ∗ R)
      post := by
  have hpc0 : pl.atomAddr exitAtom.id = pl.atomAddr exitAtom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc0]
  -- Step 1 (+0x00): `sxtw x1, w0`
  let x1' := (rb.x0.truncate 32).signExtend 64
  let rb1 : MachineRegs := { rb with x1 := x1' }
  have hpc4 : pl.atomAddr exitAtom.id + BitVec.ofNat 64 0 + 4#64 =
      pl.atomAddr exitAtom.id + BitVec.ofNat 64 4 := by bv_omega
  refine step_atom_pure_noReloc (atom := exitAtom) (pl := pl) (off := 0)
    hctx (by decide) (by decide) (by decide) (by decide)
    (by decide : Arm64.decode (word32OfBytesLE exitAtom.bytes 0) =
      some (.bitfield .W64 .SBFM (.gpr 1#5) (.gpr 0#5) 0 31))
    (by
      change some (pl.atomAddr exitAtom.id + BitVec.ofNat 64 0 + 4#64,
        rb.writeReg64 (.gpr 1#5)
          (AsmCore.evalBitfield .W64 .SBFM (rb.readReg64 (.gpr 1#5)) (rb.readReg64 (.gpr 0#5)) 0 31)) =
        some (pl.atomAddr exitAtom.id + BitVec.ofNat 64 4, rb1)
      rw [hpc4]
      have hbf : AsmCore.evalBitfield .W64 .SBFM (rb.readReg64 (.gpr 1#5)) (rb.readReg64 (.gpr 0#5)) 0 31 = x1' :=
        sxtw_sbfm31 rb.x1 rb.x0
      rw [hbf]; rfl) ?_
  -- Step 2 (+0x04): `mov x8, #94`
  let rb2 : MachineRegs := { rb1 with x8 := 94#64 }
  have hpc8 : pl.atomAddr exitAtom.id + BitVec.ofNat 64 4 + 4#64 =
      pl.atomAddr exitAtom.id + BitVec.ofNat 64 8 := by bv_omega
  refine step_atom_pure_noReloc (atom := exitAtom) (pl := pl) (off := 4)
    hctx (by decide) (by decide) (by decide) (by decide)
    (by decide : Arm64.decode (word32OfBytesLE exitAtom.bytes 4) =
      some (.moveWide .W64 .MOVZ (.gpr 8#5) 94#16 0))
    (by
      change some (pl.atomAddr exitAtom.id + BitVec.ofNat 64 4 + 4#64,
        rb1.writeReg64 (.gpr 8#5) (BitVec.zeroExtend 64 94#16)) =
        some (pl.atomAddr exitAtom.id + BitVec.ofNat 64 8, rb2)
      rw [hpc8]; rfl) ?_
  -- Step 3 (+0x08): `mov x0, x1`
  let rb3 : MachineRegs := { rb2 with x0 := x1' }
  have hpc12 : pl.atomAddr exitAtom.id + BitVec.ofNat 64 8 + 4#64 =
      pl.atomAddr exitAtom.id + BitVec.ofNat 64 12 := by bv_omega
  refine step_atom_pure_noReloc (atom := exitAtom) (pl := pl) (off := 8)
    (nextPc := pl.atomAddr exitAtom.id + BitVec.ofNat 64 12) (rb' := rb3)
    hctx (by decide) (by decide) (by decide) (by decide)
    (by decide : Arm64.decode (word32OfBytesLE exitAtom.bytes 8) =
      some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 1#5) .LSL 0))
    (by
      dsimp only [evalPureInstr?, evalLogicalShiftPure, Arm64.shiftVal, evalLogicalPure,
        applyOptPState, MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.writeReg,
        MachineRegs.writeReg64]
      rw [hpc12]
      have hShift : x1' <<< 0 = x1' := by bv_omega
      have hOr : 0#64 ||| x1' = x1' := by simp
      change some (pl.atomAddr exitAtom.id + 12#64, { rb2 with x0 := 0#64 ||| (x1' <<< 0) }) =
        some (pl.atomAddr exitAtom.id + 12#64, rb3)
      rw [hShift, hOr]) ?_
  -- Step 4 (+0x0c): `svc #0` (`SYS_exit_group`)
  have hw3 := codeAtomLoaded_word_noReloc (atom := exitAtom) (pl := pl) (off := 12)
    (by decide) (by decide) (by decide) (by decide)
  have hsvcWord : word32OfBytesLE exitAtom.bytes 12 = svc0InstrWord := by decide
  rw [hsvcWord] at hw3
  refine Reaches.assert_pure
    (Entails.trans (sepConj_elim_left _ _) (Entails.trans hctx (Entails.trans hw3 (sepConj_elim_left _ _))))
    fun hAl3 => ?_
  have hStep := Reaches.step_sys_exit (onExit := onExit)
    (pc := pl.atomAddr exitAtom.id + BitVec.ofNat 64 12) (rb := rb3)
    (outBytes := outBytes) (errBytes := errBytes) (dq := dq) (entries := entries)
    post hAl3 (Or.inr rfl) hexit
  have hFramed := Reaches.frame (R := R) hStep
  refine Reaches.conseq ?_ (fun _ => sepConj_elim_left _ _) hFramed
  refine Entails.trans (sepConj_mono_left _ (Entails.trans hctx (Entails.trans hw3 (sepConj_elim_right _ _)))) ?_
  sep_perm

/-- `exitAtom` satisfies the non-returning `underExitSpec`. -/
theorem under_exit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.atomAddr exitAtom.id)
      (CodeAtomLoaded exitAtom pl)
      (underExitSpec onExit outBytes errBytes dq entries) := by
  let envCtx := Arm64EnvCtx.empty (fun _ => 0#64)
  have hVen : CodeAtomLoaded exitAtom pl ⊢ AtomVeneersLoaded exitAtom pl :=
    Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl)
  refine abiCallOk_of_v4_tpidr
    (envCtx := envCtx) (cc := exit_cc) (stackNeed := 0) (fn := exit_l2)
    (v4Spec := underExitV4Spec onExit outBytes errBytes dq entries)
    (Nat.le_refl 0)
    (fun rb => by
      dsimp only [underExitSpec, underExitV4Spec]
      refine pure_sepConj_elim_left fun hexit => ?_
      refine Entails.trans ?_ (sepExists_intro _ rb.x0)
      refine Entails.trans ?_ (sepExists_intro _ rb.x1)
      refine Entails.trans ?_ (sepExists_intro _ rb.x2)
      refine Entails.trans ?_ (sepExists_intro _ rb.x3)
      refine Entails.trans ?_ (sepExists_intro _ rb.x4)
      refine Entails.trans ?_ (sepExists_intro _ rb.x5)
      exact pure_sepConj_intro_left ⟨rfl, hexit⟩ (Entails.refl _))
    (fun _ _ => Entails.refl _)
    (exit_lowerSound onExit pl (CodeAtomLoaded exitAtom pl) envCtx Entails.rfl hVen) ?_
  intro tp args ab
  dsimp only [underExitV4Spec, allocaRes]
  have hAlloc : exit_l2.allocas = [] := by
    rw [exit_l2, (ProofLib.V4.L2.raiseFn_meta _ _ _).2.2]; rfl
  rw [hAlloc]
  dsimp only [allocaResAux]
  refine Entails.trans (by sep_perm : (_ ∗ emp) ⊢ _) ?_
  refine sepExists_elim fun x0 => sepExists_elim fun x1 => sepExists_elim fun x2 =>
    sepExists_elim fun x3 => sepExists_elim fun x4 => sepExists_elim fun x5 => ?_
  refine pure_sepConj_elim_left fun ⟨hArgs, hexit⟩ => ?_
  subst hArgs
  exact exit_l2_wp hexit

@[fn_spec "_Exit"]
theorem under_exit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (outBytes errBytes : List (BitVec 8))
    (dq : Dfrac) (entries : FsPath → Option FsEntry)
    (hsym : pl.symAddr "_Exit" = pl.atomAddr exitAtom.id) :
    AbiCallOk onExit (pl.symAddr "_Exit")
      (CodeAtomLoaded exitAtom pl)
      (underExitSpec onExit outBytes errBytes dq entries) := by
  rw [hsym]
  exact under_exit_atom_ok onExit pl outBytes errBytes dq entries

end -- public section

end VerifiedLibraries.MuslRust
