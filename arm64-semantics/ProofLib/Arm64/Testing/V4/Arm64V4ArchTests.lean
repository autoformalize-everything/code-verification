/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Core.V4.Core.IR
import ProofLib.Core.V4.Core.CallConv
import ProofLib.Core.V4.WP.Refinement
import ProofLib.Arm64.V4.Arm64Loc
import ProofLib.Arm64.V4.Arm64CallConv
import ProofLib.Arm64.V4.Arm64Raw
import ProofLib.Arm64.V4.Arm64Syscall
import ProofLib.Arm64.V4.Arm64V4Arch
import ProofLib.IPM.Arm64
import ProofLib.Effects.Hoare
import ProofLib.Logic.Core
import Arm64.Trusted.ISA.Syntax
import Arm64.Trusted.Linux.Effects
import Arm64.Trusted.Syscalls.Fs.ReadWrite
import Arm64.Trusted.Syscalls.Kernel.Exit

/-!
# Regression Tests for AArch64 ProofLib V4 Backend (`ProofLib.Arm64.Testing.V4.Arm64V4ArchTests`)

- **Layer / Role**: Untrusted regression test suite (`Role::Proof`, `0` TCB edits).
- **Coverage**:
  1. `Arm64Loc` projections, roundtrips, exploded NZCV `bool` flags, `MachineRegs` coherence,
     and island-eligibility filtering.
  2. `arm64V4Arch` WP semantics in both `LeakModel.erased` and `LeakModel.traced` modes across
     non-division pure ops, division ops, `.ditSafe`/`.leakInputs`/`.varTime` raw islands,
     `.load`/`.store` credit discharge, `.storeExcl` `exclFuel`, `FnRefines.refl`/`of_ops_equiv`,
     `V4Fn.wf`, and disallowed/returning/exiting `wpSyscall`.
  3. `FEAT_DIT` `IsaIslandSpec` laws on `AESE`, `UMULH`, `SQADD`, `FDIV`, and `FSQRT`.
  4. `Arm64CallConv` table well-formedness/lookups and multi-SP-adjust `PrologueShape` scanning
     (both valid 16-byte-aligned and invalid unaligned frames).
-/

set_option autoImplicit false

open _root_.Arm64

namespace ProofLib.Arm64.Testing.V4

open ProofLib.V4
open ProofLib.Arm64.V4
open AtomSep
open AtomSep.IPM

/-! ## 1. `Arm64Loc` Projections, Roundtrips, & Exploded Flags -/

private theorem test_allTracked_length : Arm64Loc.allTracked.length = 68 :=
  Arm64Loc.allTracked_length

private theorem test_aapcs64Preserved_length : Arm64Loc.aapcs64Preserved.length = 20 :=
  Arm64Loc.aapcs64Preserved_length

private theorem test_readLoc_writeLoc_same_gpr (s : _root_.Arm64.State) (v : BitVec 64) :
    Arm64Loc.readLoc (Arm64Loc.writeLoc s Arm64Loc.x0 (.int .w64 v)) Arm64Loc.x0 =
      .int .w64 v :=
  Arm64Loc.readLoc_writeLoc_same s Arm64Loc.x0 (.int .w64 v) rfl

private theorem test_readLoc_writeLoc_same_vreg (s : _root_.Arm64.State) (v : BitVec 128) :
    Arm64Loc.readLoc (Arm64Loc.writeLoc s Arm64Loc.v3 (.v128 v)) Arm64Loc.v3 =
      .v128 v :=
  Arm64Loc.readLoc_writeLoc_same s Arm64Loc.v3 (.v128 v) rfl

private theorem test_readLoc_writeLoc_other_gpr (s : _root_.Arm64.State) (v : BitVec 64) :
    Arm64Loc.readLoc (Arm64Loc.writeLoc s Arm64Loc.x0 (.int .w64 v)) Arm64Loc.x1 =
      Arm64Loc.readLoc s Arm64Loc.x1 :=
  Arm64Loc.readLoc_writeLoc_other s (by intro h; cases h) (.int .w64 v)

private theorem test_readMachineRegs_ofState (s : _root_.Arm64.State) (loc : Arm64Loc) :
    Arm64Loc.readMachineRegs (AtomSep.MachineRegs.ofState s) loc = Arm64Loc.readLoc s loc :=
  Arm64Loc.readMachineRegs_ofState s loc

private theorem test_exploded_flags_ty :
    Arm64Loc.flagN.ty = .bool ∧
    Arm64Loc.flagZ.ty = .bool ∧
    Arm64Loc.flagC.ty = .bool ∧
    Arm64Loc.flagV.ty = .bool :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem test_exploded_flags_independent (s : _root_.Arm64.State) (b : Bool) :
    let s' := Arm64Loc.writeLoc s .flagZ (.bool b)
    Arm64Loc.readLoc s' .flagZ = .bool b ∧
    Arm64Loc.readLoc s' .flagN = Arm64Loc.readLoc s .flagN ∧
    Arm64Loc.readLoc s' .flagC = Arm64Loc.readLoc s .flagC ∧
    Arm64Loc.readLoc s' .flagV = Arm64Loc.readLoc s .flagV := by
  refine ⟨Arm64Loc.readLoc_writeLoc_same s .flagZ (.bool b) rfl, ?_, ?_, ?_⟩
  · exact Arm64Loc.readLoc_writeLoc_other s (by intro h; cases h) (.bool b)
  · exact Arm64Loc.readLoc_writeLoc_other s (by intro h; cases h) (.bool b)
  · exact Arm64Loc.readLoc_writeLoc_other s (by intro h; cases h) (.bool b)

private theorem test_isEligibleIslandLoc_sp_false :
    Arm64Loc.isEligibleIslandLoc .sp = false ∧
    Arm64Loc.isEligibleIslandLoc Arm64Loc.x0 = true ∧
    Arm64Loc.isEligibleIslandLoc Arm64Loc.v0 = true ∧
    Arm64Loc.isEligibleIslandLoc .flagZ = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. `Arm64V4Arch` in `.erased` and `.traced` Modes -/

private theorem test_wpOp_pure_nonDiv_both_modes (lm : LeakModel) (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (a b : BitVec 64) (k : List Val → AtomSep.SepProp) :
    wpOp arm64V4Arch lm envCtx cfg ab onExit
      (.pure (.bin .add .w64) [0, 1]) [.int .w64 a, .int .w64 b] k =
      k (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
          (.bin .add .w64) [.int .w64 a, .int .w64 b] :: [.int .w64 a, .int .w64 b]) :=
  wpOp_pure_nonDiv_eq arm64V4Arch lm envCtx cfg ab onExit (.bin .add .w64) [0, 1]
    [.int .w64 a, .int .w64 b] k rfl

private theorem test_wpOp_pure_div_erased_zero_overhead (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (a b : BitVec 64) (k : List Val → AtomSep.SepProp) :
    wpOp arm64V4Arch .erased envCtx cfg ab onExit
      (.pure (.bin .udiv .w64) [0, 1]) [.int .w64 a, .int .w64 b] k =
      k (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
          (.bin .udiv .w64) [.int .w64 a, .int .w64 b] :: [.int .w64 a, .int .w64 b]) :=
  wpOp_pure_erased_eq arm64V4Arch envCtx cfg ab onExit (.bin .udiv .w64) [0, 1]
    [.int .w64 a, .int .w64 b] k

private theorem test_wpOp_pure_div_traced_emits_dit (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (a b : BitVec 64) (k : List Val → AtomSep.SepProp) :
    wpOp arm64V4Arch .traced envCtx cfg ab onExit
      (.pure (.bin .udiv .w64) [0, 1]) [.int .w64 a, .int .w64 b] k =
      (AtomSep.ditOwn .discarded true ∗
        k (evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
            (.bin .udiv .w64) [.int .w64 a, .int .w64 b] :: [.int .w64 a, .int .w64 b])) := by
  simp only [wpOp, BinOp.isDiv, ↓reduceIte, arm64V4Arch, arm64EmitLeak, envGetList, envGet,
    List.map, List.getD]
  rfl

private theorem test_wpOp_isaRaw_aese_ditSafe_emp_both_modes (lm : LeakModel)
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (v0 v1 : BitVec 128) (k : List Val → AtomSep.SepProp) :
    wpOp arm64V4Arch lm envCtx cfg ab onExit
      (.isaRaw Arm64RawId.aese.toRawId [0, 1]) [.v128 v0, .v128 v1] k =
      (∀ₛ outs : List Val,
        ⌜arm64RawRel cfg Arm64RawId.aese.toRawId [.v128 v0, .v128 v1] outs ∧ outs.length = 1⌝ -∗
          k (outs.reverse ++ [.v128 v0, .v128 v1])) := by
  simp only [wpOp, arm64V4Arch_rawTable, arm64V4Arch_rawRel, arm64RawTable, Arm64RawId.toRawId,
    Arm64RawId.ofRawId?, envGetList, envGet, List.map, List.getD, List.length_cons,
    List.length_nil]
  exact AtomSep.emp_sepConj _

private theorem test_wpOp_isaRaw_sqadd_erased_vs_traced (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (v0 v1 v2 : BitVec 128) (k : List Val → AtomSep.SepProp) :
    (wpOp arm64V4Arch .erased envCtx cfg ab onExit
        (.isaRaw Arm64RawId.simdSqadd16B.toRawId [0, 1, 2]) [.v128 v0, .v128 v1, .v128 v2] k =
      (∀ₛ outs : List Val,
        ⌜arm64RawRel cfg Arm64RawId.simdSqadd16B.toRawId [.v128 v0, .v128 v1, .v128 v2] outs ∧
          outs.length = 1⌝ -∗
          k (outs.reverse ++ [.v128 v0, .v128 v1, .v128 v2]))) ∧
    (wpOp arm64V4Arch .traced envCtx cfg ab onExit
        (.isaRaw Arm64RawId.simdSqadd16B.toRawId [0, 1, 2]) [.v128 v0, .v128 v1, .v128 v2] k =
      (AtomSep.ditOwn .discarded true ∗
        (∀ₛ outs : List Val,
          ⌜arm64RawRel cfg Arm64RawId.simdSqadd16B.toRawId [.v128 v0, .v128 v1, .v128 v2] outs ∧
            outs.length = 1⌝ -∗
            k (outs.reverse ++ [.v128 v0, .v128 v1, .v128 v2])))) := by
  constructor
  · simp only [wpOp, arm64V4Arch_rawTable, arm64V4Arch_rawRel, arm64RawTable, Arm64RawId.toRawId,
      Arm64RawId.ofRawId?, arm64V4Arch_emitLeak_erased, envGetList, envGet, List.map, List.getD,
      List.length_cons, List.length_nil]
    exact AtomSep.emp_sepConj _
  · simp only [wpOp, arm64V4Arch_rawTable, arm64V4Arch_rawRel, arm64RawTable, Arm64RawId.toRawId,
      Arm64RawId.ofRawId?, envGetList, envGet, List.map, List.getD, List.length_cons,
      List.length_nil]
    rfl

private theorem test_wpOp_isaRaw_fdiv_erased_ok_traced_fails_closed (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (v0 v1 : BitVec 128) (k : List Val → AtomSep.SepProp) :
    (wpOp arm64V4Arch .erased envCtx cfg ab onExit
        (.isaRaw Arm64RawId.fdivF64.toRawId [0, 1]) [.v128 v0, .v128 v1] k =
      (∀ₛ outs : List Val,
        ⌜arm64RawRel cfg Arm64RawId.fdivF64.toRawId [.v128 v0, .v128 v1] outs ∧
          outs.length = 1⌝ -∗
          k (outs.reverse ++ [.v128 v0, .v128 v1]))) ∧
    (wpOp arm64V4Arch .traced envCtx cfg ab onExit
        (.isaRaw Arm64RawId.fdivF64.toRawId [0, 1]) [.v128 v0, .v128 v1] k ⊢
      AtomSep.pure False) := by
  constructor
  · simp only [wpOp, arm64V4Arch_rawTable, arm64V4Arch_rawRel, arm64RawTable, Arm64RawId.toRawId,
      Arm64RawId.ofRawId?, arm64V4Arch_emitLeak_erased, envGetList, envGet, List.map, List.getD,
      List.length_cons, List.length_nil]
    exact AtomSep.emp_sepConj _
  · simp only [wpOp, arm64V4Arch_rawTable, arm64RawTable, Arm64RawId.toRawId, Arm64RawId.ofRawId?,
      arm64V4Arch_emitLeak_traced_rawVarTime]
    exact AtomSep.sepConj_elim_left _ _

private theorem test_wpOp_load_traced_finite_and_unbounded (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (ct : List _root_.Arm64.Effect) (st : List AsmCore.SyscallEvent) (rest : Nat)
    (addr : BitVec 64) (dq : AtomSep.Dfrac) (bs : List (BitVec 8)) (hlen : bs.length = 8)
    (k : List Val → AtomSep.SepProp) :
    let loadOp := Op.load .w64 0
    let env := [Val.int .w64 addr]
    (((arm64TracedEffects ct st (8 + rest) ∗ AtomSep.ptsTo addr dq bs) ∗
        (arm64TracedEffects ct st rest -∗ AtomSep.ptsTo addr dq bs -∗
          k (Val.decodeLE .w64 bs :: env))) ⊢
      wpOp arm64V4Arch .traced envCtx cfg ab onExit loadOp env k) ∧
    (((arm64TracedEffectsUnbounded ct st ∗ AtomSep.ptsTo addr dq bs) ∗
        (arm64TracedEffectsUnbounded ct st -∗ AtomSep.ptsTo addr dq bs -∗
          k (Val.decodeLE .w64 bs :: env))) ⊢
      wpOp arm64V4Arch .traced envCtx cfg ab onExit loadOp env k) := by
  intro loadOp env
  have hTail : ∀ (E : AtomSep.SepProp),
      ((arm64EmitLeak .traced (.memRead addr .w64) ∗ E) ∗ AtomSep.ptsTo addr dq bs ∗
          (E -∗ AtomSep.ptsTo addr dq bs -∗ k (Val.decodeLE .w64 bs :: env))) ⊢
        wpOp arm64V4Arch .traced envCtx cfg ab onExit loadOp env k := by
    intro E
    dsimp only [wpOp, loadOp, env, envGet, List.getD_cons_zero, Val.as64,
      arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep, MemW.bytes]
    rw [AtomSep.sepConj_assoc]
    refine AtomSep.sepConj_mono_right _ ?_
    refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_left _ _)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ dq)
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ bs)
    refine AtomSep.pure_sepConj_intro_left hlen ?_
    rw [AtomSep.sepConj_comm E _, AtomSep.sepConj_assoc]
    refine AtomSep.sepConj_mono_right _ ?_
    refine AtomSep.sepImp_intro ?_
    exact AtomSep.Entails.trans
      (AtomSep.sepConj_mono_left _ (AtomSep.sepImp_elim (AtomSep.Entails.refl _)))
      (AtomSep.sepImp_elim (AtomSep.Entails.refl _))
  constructor
  · have hSplit := arm64TracedEffects_split_memRead ct st addr .w64 rest
    refine AtomSep.Entails.trans ?_ (hTail (arm64TracedEffects ct st rest))
    rw [AtomSep.sepConj_assoc]
    exact AtomSep.sepConj_mono_left _ hSplit
  · have hMint := arm64TracedEffectsUnbounded_mint_emitLeak ct st (.memRead addr .w64)
      (LeakEvent.preservesCT_memRead addr .w64)
    refine AtomSep.Entails.trans ?_ (hTail (arm64TracedEffectsUnbounded ct st))
    rw [AtomSep.sepConj_assoc]
    refine AtomSep.sepConj_mono_left _ ?_
    refine AtomSep.Entails.trans hMint ?_
    exact AtomSep.Entails.of_eq (AtomSep.sepConj_comm _ _)

private theorem test_wpOp_store_traced_finite_and_unbounded (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (ct : List _root_.Arm64.Effect) (st : List AsmCore.SyscallEvent) (rest : Nat)
    (addr v : BitVec 64) (k : List Val → AtomSep.SepProp) :
    let storeOp := Op.store .w64 0 1
    let env := [Val.int .w64 addr, Val.int .w64 v]
    (((arm64TracedEffects ct st (8 + rest) ∗ AtomSep.ptsToUninit addr 8) ∗
        (arm64TracedEffects ct st rest -∗
          AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗ k env)) ⊢
      wpOp arm64V4Arch .traced envCtx cfg ab onExit storeOp env k) ∧
    (((arm64TracedEffectsUnbounded ct st ∗ AtomSep.ptsToUninit addr 8) ∗
        (arm64TracedEffectsUnbounded ct st -∗
          AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗ k env)) ⊢
      wpOp arm64V4Arch .traced envCtx cfg ab onExit storeOp env k) := by
  intro storeOp env
  have hTail : ∀ (E : AtomSep.SepProp),
      ((arm64EmitLeak .traced (.memWrite addr .w64) ∗ E) ∗ AtomSep.ptsToUninit addr 8 ∗
          (E -∗ AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗ k env)) ⊢
        wpOp arm64V4Arch .traced envCtx cfg ab onExit storeOp env k := by
    intro E
    change ((arm64EmitLeak .traced (.memWrite addr .w64) ∗ E) ∗ AtomSep.ptsToUninit addr 8 ∗
        (E -∗ AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗ k env)) ⊢
      (arm64EmitLeak .traced (.memWrite addr .w64) ∗
        |==> ((AtomSep.ptsToUninit addr 8 ∨ₛ
          ∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = 8⌝ ∗ AtomSep.ptsTo addr .full oldBs) ∗
        (AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗ k env)))
    rw [AtomSep.sepConj_assoc]
    refine AtomSep.sepConj_mono_right _ (AtomSep.Entails.trans ?_ (AtomSep.bupd_intro _))
    rw [AtomSep.sepConj_comm E _, AtomSep.sepConj_assoc]
    refine AtomSep.sepConj_mono (AtomSep.sepOr_intro_left _ _) ?_
    refine AtomSep.sepImp_intro ?_
    exact AtomSep.Entails.trans
      (AtomSep.sepConj_mono_left _ (AtomSep.sepImp_elim (AtomSep.Entails.refl _)))
      (AtomSep.sepImp_elim (AtomSep.Entails.refl _))
  constructor
  · have hSplit := arm64TracedEffects_split_memWrite ct st addr .w64 rest
    refine AtomSep.Entails.trans ?_ (hTail (arm64TracedEffects ct st rest))
    rw [AtomSep.sepConj_assoc]
    exact AtomSep.sepConj_mono_left _ hSplit
  · have hMint := arm64TracedEffectsUnbounded_mint_emitLeak ct st (.memWrite addr .w64)
      (LeakEvent.preservesCT_memWrite addr .w64)
    refine AtomSep.Entails.trans ?_ (hTail (arm64TracedEffectsUnbounded ct st))
    rw [AtomSep.sepConj_assoc]
    refine AtomSep.sepConj_mono_left _ ?_
    refine AtomSep.Entails.trans hMint ?_
    exact AtomSep.Entails.of_eq (AtomSep.sepConj_comm _ _)

private theorem test_wpOp_storeExcl_uses_exclFuel (envCtx : Arm64EnvCtx)
    (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (addr v : BitVec 64) (fuel : Nat) (k : List Val → AtomSep.SepProp) :
    let env := [Val.int .w64 addr, Val.int .w64 v]
    arm64V4Arch.exclFuel fuel = AtomSep.exclFuel fuel ∧
    ((AtomSep.exclFuel fuel ∗ AtomSep.ptsToUninit addr 8 ∗
        ((AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗ k (.bool true :: env)) ∧ₛ
         (⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsToUninit addr 8 -∗
           k (.bool false :: env)))) ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.storeExcl .w64 .release 0 1) env k) ∧
    ((AtomSep.exclFuel 0 ∗ AtomSep.ptsToUninit addr 8 ∗
        (AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗ k (.bool true :: env))) ⊢
      wpOp arm64V4Arch .erased envCtx cfg ab onExit (.storeExcl .w64 .release 0 1) env k) := by
  refine ⟨arm64V4Arch_exclFuel fuel, ?_, ?_⟩
  · change (AtomSep.exclFuel fuel ∗ AtomSep.ptsToUninit addr 8 ∗
        ((AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗
            k (.bool true :: [Val.int .w64 addr, Val.int .w64 v])) ∧ₛ
         (⌜0 < fuel⌝ -∗ AtomSep.exclFuel (fuel - 1) -∗ AtomSep.ptsToUninit addr 8 -∗
            k (.bool false :: [Val.int .w64 addr, Val.int .w64 v])))) ⊢
      ∃ₛ kFuel : Nat,
        AtomSep.exclFuel kFuel ∗ AtomSep.emp ∗
        ((AtomSep.ptsToUninit addr 8 ∗
          ∀ₛ succeeded : Bool,
            if succeeded then
              AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗
                k (.bool true :: [Val.int .w64 addr, Val.int .w64 v])
            else
              ⌜0 < kFuel⌝ -∗ AtomSep.exclFuel (kFuel - 1) -∗ AtomSep.ptsToUninit addr 8 -∗
                k (.bool false :: [Val.int .w64 addr, Val.int .w64 v])) ∨ₛ
         ∃ₛ oldBs : List (BitVec 8),
           ⌜oldBs.length = 8⌝ ∗ AtomSep.ptsTo addr .full oldBs ∗
             ∀ₛ succeeded : Bool,
               if succeeded then
                 AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗
                   k (.bool true :: [Val.int .w64 addr, Val.int .w64 v])
               else
                 ⌜0 < kFuel⌝ -∗ AtomSep.exclFuel (kFuel - 1) -∗ AtomSep.ptsTo addr .full oldBs -∗
                   k (.bool false :: [Val.int .w64 addr, Val.int .w64 v]))
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ fuel)
    rw [AtomSep.emp_sepConj]
    refine AtomSep.sepConj_mono_right _ ?_
    refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_left _ _)
    refine AtomSep.sepConj_mono_right _ ?_
    refine AtomSep.sepForall_intro fun succeeded => ?_
    cases succeeded with
    | true => exact AtomSep.sepAnd_elim_left _ _
    | false => exact AtomSep.sepAnd_elim_right _ _
  · change (AtomSep.exclFuel 0 ∗ AtomSep.ptsToUninit addr 8 ∗
        (AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗
          k (.bool true :: [Val.int .w64 addr, Val.int .w64 v]))) ⊢
      ∃ₛ kFuel : Nat,
        AtomSep.exclFuel kFuel ∗ AtomSep.emp ∗
        ((AtomSep.ptsToUninit addr 8 ∗
          ∀ₛ succeeded : Bool,
            if succeeded then
              AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗
                k (.bool true :: [Val.int .w64 addr, Val.int .w64 v])
            else
              ⌜0 < kFuel⌝ -∗ AtomSep.exclFuel (kFuel - 1) -∗ AtomSep.ptsToUninit addr 8 -∗
                k (.bool false :: [Val.int .w64 addr, Val.int .w64 v])) ∨ₛ
         ∃ₛ oldBs : List (BitVec 8),
           ⌜oldBs.length = 8⌝ ∗ AtomSep.ptsTo addr .full oldBs ∗
             ∀ₛ succeeded : Bool,
               if succeeded then
                 AtomSep.ptsTo addr .full (Val.encodeLE .w64 (.int .w64 v)) -∗
                   k (.bool true :: [Val.int .w64 addr, Val.int .w64 v])
               else
                 ⌜0 < kFuel⌝ -∗ AtomSep.exclFuel (kFuel - 1) -∗ AtomSep.ptsTo addr .full oldBs -∗
                   k (.bool false :: [Val.int .w64 addr, Val.int .w64 v]))
    refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ 0)
    rw [AtomSep.emp_sepConj]
    refine AtomSep.sepConj_mono_right _ ?_
    refine AtomSep.Entails.trans ?_ (AtomSep.sepOr_intro_left _ _)
    refine AtomSep.sepConj_mono_right _ ?_
    refine AtomSep.sepForall_intro fun succeeded => ?_
    cases succeeded with
    | true => exact AtomSep.Entails.refl _
    | false =>
        refine AtomSep.sepImp_intro ?_
        rw [AtomSep.sepConj_comm]
        exact AtomSep.pure_sepConj_elim_left fun h => False.elim (Nat.not_lt_zero 0 h)

/-- Simple well-formed 2-argument addition `V4Fn` (`x0 + x1`). -/
private def fnAddHi : V4Fn where
  cc := ccIdOutlineAtomic2
  entry := 0
  allocas := []
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops := [.pure (.bin .add .w64) [0, 1]]
        term := .ret [0] } ]

/-- Equivalent `V4Fn` with commuted addition operands (`x1 + x0`). -/
private def fnAddLo : V4Fn where
  cc := ccIdOutlineAtomic2
  entry := 0
  allocas := []
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops := [.pure (.bin .add .w64) [1, 0]]
        term := .ret [0] } ]

private theorem test_fnAdd_wf :
    V4Fn.wf arm64V4Arch.rawTable arm64DefaultCallConvTable.sigOf fnAddHi = true ∧
    V4Fn.wf arm64V4Arch.rawTable arm64DefaultCallConvTable.sigOf fnAddLo = true := by
  rw [arm64V4Arch_rawTable]
  constructor <;> decide

private theorem test_fnRefines_refl_both_modes (lm : LeakModel) :
    FnRefines arm64V4Arch lm (arm64V4Arch.ditInv lm) (arm64V4Arch.ditInv_pers lm) fnAddHi fnAddHi :=
  FnRefines.refl arm64V4Arch lm (arm64V4Arch.ditInv lm) (arm64V4Arch.ditInv_pers lm) fnAddHi

private theorem test_fnRefines_of_ops_equiv_both_modes (lm : LeakModel) :
    FnRefines arm64V4Arch lm (arm64V4Arch.ditInv lm) (arm64V4Arch.ditInv_pers lm) fnAddHi fnAddLo := by
  refine FnRefines.of_ops_equiv arm64V4Arch lm (arm64V4Arch.ditInv lm)
    (arm64V4Arch.ditInv_pers lm) rfl ?_ ?_
  · intro blkId hNone
    cases blkId with
    | zero => simp [fnAddHi] at hNone
    | succ n => simp [fnAddLo]
  · intro blkId bHi hSome
    cases blkId with
    | zero =>
        simp only [fnAddHi, List.getElem?_cons_zero, Option.some.injEq] at hSome
        subst hSome
        refine ⟨fnAddLo.blocks[0], by rfl, rfl, ?_⟩
        intro envCtx cfg ab onExit args k
        simp only [wpOps, fnAddLo, List.getElem_cons_zero]
        rw [wpOp_pure_nonDiv_eq _ _ _ _ _ _ _ _ _ _ rfl,
            wpOp_pure_nonDiv_eq _ _ _ _ _ _ _ _ _ _ rfl]
        have hAdd :
            evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
              (.bin .add .w64) (envGetList args.reverse [0, 1]) =
            evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
              (.bin .add .w64) (envGetList args.reverse [1, 0]) := by
          simp only [evalCorePureOp, evalBinOp, envGetList, List.map, argAt, List.getD,
            List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          rw [BitVec.add_comm]
        rw [hAdd]
        exact AtomSep.Entails.refl _
    | succ n =>
        simp [fnAddHi] at hSome

private theorem test_wpSyscall_clone_disallowed (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (args : List Val) (k : Val → AtomSep.SepProp) :
    arm64V4Arch.wpSyscall lm cfg onExit 220#64 args k = AtomSep.pure False :=
  arm64V4Arch_wpSyscall_disallowed lm cfg onExit 220#64 args k arm64SyscallWhitelist_clone_none

private theorem test_wpSyscall_write_reachesEffAt (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (args : List Val) (k : Val → AtomSep.SepProp) (P : AtomSep.SepProp)
    (hReach : ∀ (onExit' : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop),
      (∀ o tr, onExit o tr → onExit' o tr) →
      ∀ (pc : BitVec 64) (rb : AtomSep.MachineRegs) (dq : AtomSep.Dfrac)
        (tr : List (AsmCore.Effect RegWidth)),
        pc.toNat % 4 = 0 → arm64SyscallRegsMatch 64#64 args rb →
        ∃ (retVal : BitVec 64) (tr' : List (AsmCore.Effect RegWidth)),
          AtomSep.Effects.ReachesEffAt onExit' pc
            (P ∗ arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr)
            (pc + 4#64)
            (arm64DitInv lm ∗ AtomSep.tpidrOwn dq cfg.tlsBase ∗
              arm64SyscallLeakRes lm tr' ∗
              AtomSep.regsOwn { rb with x0 := retVal } ∗ k (.int .w64 retVal))) :
    P ⊢ arm64V4Arch.wpSyscall lm cfg onExit 64#64 args k :=
  arm64V4Arch_wpSyscall_of_reachesEffAt (sc := .write) (by decide) rfl hReach

private theorem test_wpSyscall_write_elim_wpAtEff (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (args : List Val) (k : Val → AtomSep.SepProp)
    (pc : BitVec 64) (rb : AtomSep.MachineRegs) (dq : AtomSep.Dfrac)
    (tr : List (AsmCore.Effect RegWidth))
    (hAlign : pc.toNat % 4 = 0) (hMatch : arm64SyscallRegsMatch 64#64 args rb) :
    (arm64V4Arch.wpSyscall lm cfg onExit 64#64 args k ∗
      arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr) ⊢
      AtomSep.Effects.WpAtEff onExit pc (fun pc' =>
        ⌜pc' = pc + 4#64⌝ ∗
        arm64DitInv lm ∗
        AtomSep.tpidrOwn dq cfg.tlsBase ∗
        ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          arm64SyscallLeakRes lm tr' ∗
          AtomSep.regsOwn { rb with x0 := r } ∗
          k (.int .w64 r)) :=
  arm64V4Arch_wpSyscall_elim_wpAtEff (sc := .write) (by decide) rfl hAlign hMatch

private theorem test_wpSyscall_write_erased_zero_overhead (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (args : List Val) (k : Val → AtomSep.SepProp)
    (pc : BitVec 64) (rb : AtomSep.MachineRegs) (dq : AtomSep.Dfrac)
    (hAlign : pc.toNat % 4 = 0) (hMatch : arm64SyscallRegsMatch 64#64 args rb) :
    (arm64V4Arch.wpSyscall .erased cfg onExit 64#64 args k ∗
      arm64SyscallSite pc rb dq cfg.tlsBase) ⊢
      AtomSep.Effects.WpAtEff onExit pc (fun pc' =>
        ⌜pc' = pc + 4#64⌝ ∗
        AtomSep.tpidrOwn dq cfg.tlsBase ∗
        ∃ₛ r : BitVec 64, ∃ₛ _tr' : List (AsmCore.Effect RegWidth),
          AtomSep.regsOwn { rb with x0 := r } ∗
          k (.int .w64 r)) := by
  have hElim := arm64V4Arch_wpSyscall_elim_wpAtEff (lm := .erased) (cfg := cfg)
    (onExit := onExit) (nr := 64#64) (sc := .write) (args := args) (k := k)
    (pc := pc) (rb := rb) (dq := dq) (tr := []) (by decide) rfl hAlign hMatch
  simpa [arm64SyscallLeakRes_erased, arm64DitInv, AtomSep.sepConj_emp, AtomSep.emp_sepConj]
    using hElim

private theorem test_wpSyscall_write_traced_threads_ctTrace (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (args : List Val) (k : Val → AtomSep.SepProp) (P : AtomSep.SepProp)
    (hReach : ∀ (onExit' : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop),
      (∀ o tr, onExit o tr → onExit' o tr) →
      ∀ (pc : BitVec 64) (rb : AtomSep.MachineRegs) (dq : AtomSep.Dfrac)
        (tr : List (AsmCore.Effect RegWidth)),
        pc.toNat % 4 = 0 → arm64SyscallRegsMatch 64#64 args rb →
        ∃ (retVal : BitVec 64) (tr' : List (AsmCore.Effect RegWidth)),
          AtomSep.Effects.ReachesEffAt onExit' pc
            (P ∗ arm64SyscallSite pc rb dq cfg.tlsBase ∗
              (AtomSep.ctTraceOwn tr ∗ ⌜AsmCore.ctTrace? tr = some tr⌝))
            (pc + 4#64)
            (AtomSep.ditOwn .discarded true ∗ AtomSep.tpidrOwn dq cfg.tlsBase ∗
              (AtomSep.ctTraceOwn tr' ∗ ⌜AsmCore.ctTrace? tr' = some tr'⌝) ∗
              AtomSep.regsOwn { rb with x0 := retVal } ∗ k (.int .w64 retVal))) :
    P ⊢ arm64V4Arch.wpSyscall .traced cfg onExit 64#64 args k :=
  arm64V4Arch_wpSyscall_of_reachesEffAt (lm := .traced) (sc := .write) (by decide) rfl hReach

private theorem test_wpSyscall_write_traced_elim_ctTrace (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (args : List Val) (k : Val → AtomSep.SepProp)
    (pc : BitVec 64) (rb : AtomSep.MachineRegs) (dq : AtomSep.Dfrac)
    (tr : List (AsmCore.Effect RegWidth))
    (hAlign : pc.toNat % 4 = 0) (hMatch : arm64SyscallRegsMatch 64#64 args rb) :
    (arm64V4Arch.wpSyscall .traced cfg onExit 64#64 args k ∗
      arm64SyscallSite pc rb dq cfg.tlsBase ∗
      (AtomSep.ctTraceOwn tr ∗ ⌜AsmCore.ctTrace? tr = some tr⌝)) ⊢
      AtomSep.Effects.WpAtEff onExit pc (fun pc' =>
        ⌜pc' = pc + 4#64⌝ ∗
        AtomSep.ditOwn .discarded true ∗
        AtomSep.tpidrOwn dq cfg.tlsBase ∗
        ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          (AtomSep.ctTraceOwn tr' ∗ ⌜AsmCore.ctTrace? tr' = some tr'⌝) ∗
          AtomSep.regsOwn { rb with x0 := r } ∗
          k (.int .w64 r)) :=
  arm64V4Arch_wpSyscall_elim_wpAtEff (lm := .traced) (sc := .write) (by decide) rfl hAlign hMatch

private theorem test_syscallRegsMatch_prefix1 (addr : BitVec 64) (rb : AtomSep.MachineRegs)
    (hx8 : rb.x8 = 214#64) (hx0 : rb.x0 = addr) :
    arm64SyscallRegsMatch 214#64 [.int .w64 addr] rb := by
  refine ⟨hx8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv; cases hv; exact hx0
  all_goals (intro v hv; cases hv)

private theorem test_wpSyscall_frame_forall_onExit (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (R : AtomSep.SepProp) (nr : BitVec 64) (args : List Val) (k : Val → AtomSep.SepProp) :
    (R ∗ arm64V4Arch.wpSyscall lm cfg onExit nr args k) ⊢
      arm64V4Arch.wpSyscall lm cfg onExit nr args (fun r => R ∗ k r) := by
  dsimp only [arm64V4Arch, arm64WpSyscall]
  cases arm64SyscallContract.whitelist nr with
  | none =>
      dsimp only
      ipm enter as [_, pure hF]
      exact False.elim hF
  | some sc =>
      dsimp only
      cases sc.isExiting with
      | true =>
          simp only [↓reduceIte]
          ipm enter as [hR, hW]
          ipm intro pc, rb, dq, tr, hPure, hSite
          ipm have hRes from hyp hW with [val pc, val rb, val dq, val tr, hyp hPure, hyp hSite]
          ipm goal exact hRes
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          ipm enter as [hR, hW]
          ipm intro pc, rb, dq, tr, hPure, hSite, onExit', hSub
          ipm have hWp from hyp hW with
            [val pc, val rb, val dq, val tr, hyp hPure, hyp hSite, val onExit', hyp hSub]
          ipm have hF consuming [hWp, hR] by AtomSep.Effects.wpAtEff_frame R
          have hPostMono : ∀ pc' : BitVec 64,
              ((⌜pc' = pc + 4#64⌝ ∗ arm64DitInv lm ∗ AtomSep.tpidrOwn dq cfg.tlsBase ∗
                ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                  arm64SyscallLeakRes lm tr' ∗ AtomSep.regsOwn { rb with x0 := r } ∗
                  k (.int .w64 r)) ∗ R) ⊢
              (⌜pc' = pc + 4#64⌝ ∗ arm64DitInv lm ∗ AtomSep.tpidrOwn dq cfg.tlsBase ∗
                ∃ₛ r : BitVec 64, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
                  arm64SyscallLeakRes lm tr' ∗ AtomSep.regsOwn { rb with x0 := r } ∗
                  (R ∗ k (.int .w64 r))) := by
            intro pc'
            ipm enter as [[pure hPc, [hDit, [hTp, ⟨r, ⟨tr', [hLk, [hRegs, hK]]⟩⟩]]], hR0]
            ipm goal split
            · ipm goal pure; exact hPc
            · ipm goal split left [hDit]
              · ipm goal exact hDit
              · ipm goal split left [hTp]
                · ipm goal exact hTp
                · ipm goal exists r, tr'
                  ipm frame!
          ipm have hF2 consuming hF by AtomSep.Effects.wpAtEff_mono hPostMono
          ipm goal exact hF2

private theorem test_wpSyscall_exitGroup_execAtEff (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (args : List Val) (k : Val → AtomSep.SepProp) (P : AtomSep.SepProp)
    (hExec : ∀ (pc : BitVec 64) (rb : AtomSep.MachineRegs) (dq : AtomSep.Dfrac)
      (tr : List (AsmCore.Effect RegWidth)),
      pc.toNat % 4 = 0 → arm64SyscallRegsMatch 94#64 args rb →
      (P ∗ arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr) ⊢
        AtomSep.ExecAtEff onExit pc) :
    P ⊢ arm64V4Arch.wpSyscall lm cfg onExit 94#64 args k :=
  arm64V4Arch_wpSyscall_of_execAtEff (sc := .exitGroup) (by decide) rfl hExec

private theorem test_wpSyscall_exitGroup_elim_execAtEff (lm : LeakModel) (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (args : List Val) (k : Val → AtomSep.SepProp)
    (pc : BitVec 64) (rb : AtomSep.MachineRegs) (dq : AtomSep.Dfrac)
    (tr : List (AsmCore.Effect RegWidth))
    (hAlign : pc.toNat % 4 = 0) (hMatch : arm64SyscallRegsMatch 94#64 args rb) :
    (arm64V4Arch.wpSyscall lm cfg onExit 94#64 args k ∗
      arm64SyscallSite pc rb dq cfg.tlsBase ∗ arm64SyscallLeakRes lm tr) ⊢
      AtomSep.ExecAtEff onExit pc :=
  arm64V4Arch_wpSyscall_elim_execAtEff (sc := .exitGroup) (by decide) rfl hAlign hMatch

private theorem test_wpSyscall_exitGroup_erased_zero_overhead (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (args : List Val) (k : Val → AtomSep.SepProp)
    (pc : BitVec 64) (rb : AtomSep.MachineRegs) (dq : AtomSep.Dfrac)
    (hAlign : pc.toNat % 4 = 0) (hMatch : arm64SyscallRegsMatch 94#64 args rb) :
    (arm64V4Arch.wpSyscall .erased cfg onExit 94#64 args k ∗
      arm64SyscallSite pc rb dq cfg.tlsBase) ⊢
      AtomSep.ExecAtEff onExit pc := by
  have hElim := arm64V4Arch_wpSyscall_elim_execAtEff (lm := .erased) (cfg := cfg)
    (onExit := onExit) (nr := 94#64) (sc := .exitGroup) (args := args) (k := k)
    (pc := pc) (rb := rb) (dq := dq) (tr := []) (by decide) rfl hAlign hMatch
  simpa [arm64SyscallLeakRes_erased, AtomSep.sepConj_emp] using hElim

private theorem test_wpSyscall_exitGroup_traced_receives_ctTrace (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (args : List Val) (k : Val → AtomSep.SepProp) (P : AtomSep.SepProp)
    (hExec : ∀ (pc : BitVec 64) (rb : AtomSep.MachineRegs) (dq : AtomSep.Dfrac)
      (tr : List (AsmCore.Effect RegWidth)),
      pc.toNat % 4 = 0 → arm64SyscallRegsMatch 94#64 args rb →
      (P ∗ arm64SyscallSite pc rb dq cfg.tlsBase ∗
        (AtomSep.ctTraceOwn tr ∗ ⌜AsmCore.ctTrace? tr = some tr⌝)) ⊢
        AtomSep.ExecAtEff onExit pc) :
    P ⊢ arm64V4Arch.wpSyscall .traced cfg onExit 94#64 args k :=
  arm64V4Arch_wpSyscall_of_execAtEff (lm := .traced) (sc := .exitGroup) (by decide) rfl hExec

private theorem test_wpSyscall_exitGroup_traced_elim_ctTrace (cfg : Arm64CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (args : List Val) (k : Val → AtomSep.SepProp)
    (pc : BitVec 64) (rb : AtomSep.MachineRegs) (dq : AtomSep.Dfrac)
    (tr : List (AsmCore.Effect RegWidth))
    (hAlign : pc.toNat % 4 = 0) (hMatch : arm64SyscallRegsMatch 94#64 args rb) :
    (arm64V4Arch.wpSyscall .traced cfg onExit 94#64 args k ∗
      arm64SyscallSite pc rb dq cfg.tlsBase ∗
      (AtomSep.ctTraceOwn tr ∗ ⌜AsmCore.ctTrace? tr = some tr⌝)) ⊢
      AtomSep.ExecAtEff onExit pc :=
  arm64V4Arch_wpSyscall_elim_execAtEff (lm := .traced) (sc := .exitGroup) (by decide) rfl hAlign hMatch

/-! ## 3. `FEAT_DIT` `IsaIslandSpec` Laws -/

private theorem test_island_ditSafe_ctTrace?_aese {cfg : Arm64CallCfg} {s s' : _root_.Arm64.State}
    {effs : List (AsmCore.Effect RegWidth)}
    (hStep : arm64IslandSpec.step cfg (.aes .AESE 0#5 1#5) s s' effs) :
    AsmCore.ctTrace? effs = some effs :=
  arm64IslandSpec.ditSafe_ctTrace?
    (r := Arm64RawId.aese.toRawId)
    (inLocs := [Arm64Loc.ofVReg 0#5, Arm64Loc.ofVReg 1#5])
    (outLocs := [Arm64Loc.ofVReg 0#5])
    (by simp [arm64IslandSpec_classify, arm64RawClassify, arm64RawClassifyLegacy])
    hStep
    (by simp [arm64IslandSpec_table, rawTiming?_aese])

private theorem test_island_ditSafe_ctTrace?_umulh {cfg : Arm64CallCfg} {s s' : _root_.Arm64.State}
    {effs : List (AsmCore.Effect RegWidth)}
    (hStep : arm64IslandSpec.step cfg
      (.dataProc3 .W64 .UMULH (.gpr 0#5) (.gpr 1#5) (.gpr 2#5) .xzr) s s' effs) :
    AsmCore.ctTrace? effs = some effs :=
  arm64IslandSpec.ditSafe_ctTrace?
    (r := Arm64RawId.umulh.toRawId)
    (inLocs := [Arm64Loc.x1, Arm64Loc.x2])
    (outLocs := [Arm64Loc.x0])
    (by simp [arm64IslandSpec_classify, arm64RawClassify, arm64RawClassifyLegacy])
    hStep
    (by simp [arm64IslandSpec_table, rawTiming?_umulh])

private theorem test_island_ditSafe_preserves_fpsr_aese (s : _root_.Arm64.State) :
    arm64ExecFpsr (.aes .AESE 0#5 1#5) s = s.fpsr :=
  arm64RawStep_ditSafe_preserves_fpsr s
    (r := Arm64RawId.aese.toRawId)
    (inLocs := [Arm64Loc.ofVReg 0#5, Arm64Loc.ofVReg 1#5])
    (outLocs := [Arm64Loc.ofVReg 0#5])
    rfl
    rawTiming?_aese

private theorem test_island_sqadd_leakInputs_nonDit {cfg : Arm64CallCfg}
    {rm rn rd : VReg} {s s' : _root_.Arm64.State} {effs : List (AsmCore.Effect RegWidth)}
    (hStep : arm64RawStep cfg (.simdThreeSame true false 0b00#2 rm 0b00001#5 rn rd) s s' effs) :
    rawTiming? arm64RawTable Arm64RawId.simdSqadd16B.toRawId = some .leakInputs ∧
    ∃ vals, AsmCore.Effect.nonDit vals ∈ effs :=
  ⟨rawTiming?_simdSqadd16B, arm64RawStep_simdSqadd16B_nonDit hStep⟩

private theorem test_island_sqadd_classify_3_inputs (rm rn rd : VReg) :
    arm64RawClassify (.simdThreeSame true false 0b00#2 rm 0b00001#5 rn rd) =
      some (Arm64RawId.simdSqadd16B.toRawId,
        [Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm, Arm64Loc.ofVReg rd],
        [Arm64Loc.ofVReg rd]) := rfl

private theorem test_island_sqadd_leakInputs_effs {cfg : Arm64CallCfg}
    {rm rn rd : VReg} {s s' : _root_.Arm64.State} {effs : List (AsmCore.Effect RegWidth)}
    (hStep : arm64RawStep cfg (.simdThreeSame true false 0b00#2 rm 0b00001#5 rn rd) s s' effs) :
    effs = [.pc s.pc, .nonDit (([Arm64Loc.ofVReg rn, Arm64Loc.ofVReg rm, Arm64Loc.ofVReg rd].map
      (Arm64Loc.readLoc s)).flatMap fun
      | .int _ v => [v.zeroExtend 64]
      | .v128 v => [v.truncate 64, (v >>> 64).truncate 64]
      | .bool b => [if b then 1#64 else 0#64])] :=
  arm64RawStep_leakInputs_effs
    (test_island_sqadd_classify_3_inputs rm rn rd)
    rawTiming?_simdSqadd16B
    hStep

private theorem test_island_aese_ditSafe_effs {cfg : Arm64CallCfg}
    {rd rn : VReg} {s s' : _root_.Arm64.State} {effs : List (AsmCore.Effect RegWidth)}
    (hStep : arm64RawStep cfg (.aes .AESE rd rn) s s' effs) :
    effs = [.pc s.pc] :=
  arm64RawStep_ditSafe_effs rfl rawTiming?_aese hStep

private theorem test_island_bridge_outTys_and_relTys (cfg1 cfg2 : Arm64CallCfg)
    (v0 v1 v2 : BitVec 128) (outs : List Val)
    (hRel : arm64RawRel cfg1 Arm64RawId.simdSqadd16B.toRawId [.v128 v0, .v128 v1, .v128 v2] outs) :
    [Arm64Loc.ofVReg 2#5].map Arm64Loc.ty = [.v128] ∧
    outs.map Val.ty = [.v128] ∧
    arm64RawRel cfg2 Arm64RawId.simdSqadd16B.toRawId [.v128 v0, .v128 v1, .v128 v2] outs :=
  ⟨arm64RawClassify_outTys
      (.simdThreeSame true false 0b00#2 1#5 0b00001#5 0#5 2#5)
      Arm64RawId.simdSqadd16B.toRawId
      [Arm64Loc.ofVReg 0#5, Arm64Loc.ofVReg 1#5, Arm64Loc.ofVReg 2#5]
      [Arm64Loc.ofVReg 2#5]
      .pureDet .leakInputs [.v128] rfl rfl,
   arm64RawRel_tys cfg1 Arm64RawId.simdSqadd16B.toRawId
      [.v128 v0, .v128 v1, .v128 v2] outs .pureDet .leakInputs [.v128] rfl hRel,
   arm64RawRel_cfg_irrel cfg1 cfg2 _ _ _ hRel⟩

private theorem test_island_bridge_env_and_determinism (cfg : Arm64CallCfg)
    (s₁ s₂ : _root_.Arm64.State) (fpsr : BitVec 32)
    (hRun₁ : s₁.status = .Running) (hRun₂ : s₂.status = .Running)
    (hDit₁ : s₁.dit = true) (hCfg : cfg.ditEnabled = true)
    (hDitEq : s₁.dit = s₂.dit)
    (hRegs : AtomSep.MachineRegs.ofState s₁ = AtomSep.MachineRegs.ofState s₂)
    (hLoc : ∀ l, Arm64Loc.readLoc s₁ l = Arm64Loc.readLoc s₂ l) :
    let insn := Instr.simdThreeSame true false 0b00#2 1#5 0b00001#5 0#5 2#5
    (execInstPure insn s₁).pc = s₁.pc + 4#64 ∧
    AtomSep.MachineRegs.ofState (execInstPure insn s₁) =
      AtomSep.MachineRegs.ofState (execInstPure insn s₂) ∧
    instEffects s₁ (execInstPure insn s₁) insn =
      instEffects s₂ (execInstPure insn s₂) insn ∧
    AtomSep.MachineRegs.ofState (execInstPure insn { s₁ with fpsr := fpsr }) =
      { AtomSep.MachineRegs.ofState (execInstPure insn s₁) with
        fpsr := (execInstPure insn { s₁ with fpsr := fpsr }).fpsr } ∧
    (arm64RawStep cfg insn s₁
      { execInstPure insn s₁ with pc := s₁.pc, fpsr := s₁.fpsr }
      (.pc s₁.pc :: instEffects s₁ (execInstPure insn s₁) insn)) := by
  intro insn
  have hCls : arm64RawClassify insn =
      some (Arm64RawId.simdSqadd16B.toRawId,
        [Arm64Loc.ofVReg 0#5, Arm64Loc.ofVReg 1#5, Arm64Loc.ofVReg 2#5],
        [Arm64Loc.ofVReg 2#5]) := rfl
  refine ⟨(arm64RawClassify_execInstPure_env s₁ hCls hRun₁).2.1,
    arm64RawClassify_machineRegs_eq hCls hRun₁ hRun₂ hRegs,
    arm64RawClassify_instEffects_eq hCls hRun₁ hRun₂ hDitEq hLoc,
    arm64RawClassify_execInstPure_setFpsr s₁ fpsr hCls,
    (arm64RawStep_iff cfg insn s₁ _ _).mpr ⟨hRun₁, hDit₁, hCfg, rfl, rfl⟩⟩

private theorem test_island_fdiv_fsqrt_varTime {cfg : Arm64CallCfg}
    {rm rn rd : VReg} {s1 s1' s2 s2' : _root_.Arm64.State}
    {effs1 effs2 : List (AsmCore.Effect RegWidth)}
    (hDiv : arm64RawStep cfg (.fpDataProc2 0b01#2 rm 0b0001#4 rn rd) s1 s1' effs1)
    (hSqrt : arm64RawStep cfg (.fpDataProc1 0b01#2 0b000011#6 rn rd) s2 s2' effs2) :
    rawTiming? arm64RawTable Arm64RawId.fdivF64.toRawId = some .varTime ∧
    rawTiming? arm64RawTable Arm64RawId.fsqrtF64.toRawId = some .varTime ∧
    AsmCore.Effect.varTime ∈ effs1 ∧
    AsmCore.Effect.varTime ∈ effs2 :=
  ⟨rawTiming?_fdivF64, rawTiming?_fsqrtF64,
    arm64RawStep_fdivF64_varTime hDiv, arm64RawStep_fsqrtF64_varTime hSqrt⟩

/-! ## 4. `Arm64CallConv` & Multi-SP-Adjust `PrologueShape` Tests -/

private theorem test_defaultCallConvTable_wf : arm64DefaultCallConvTable.wf :=
  arm64DefaultCallConvTable_wf

private theorem test_defaultCallConvTable_lookups :
    arm64DefaultCallConvTable.lookup ccIdAapcs64Default = some aapcs64Default ∧
    arm64DefaultCallConvTable.lookup ccIdAapcs64Sret = some (aapcs64Sret 2) ∧
    arm64DefaultCallConvTable.lookup ccIdOutlineAtomic1 = some (outlineAtomicCallConv 1) ∧
    arm64DefaultCallConvTable.lookup ccIdOutlineAtomic2 = some (outlineAtomicCallConv 2) ∧
    arm64DefaultCallConvTable.lookup ccIdOutlineAtomic3 = some (outlineAtomicCallConv 3) ∧
    arm64DefaultCallConvTable.lookup ccIdCustomKernel2Ptr = some customKernel2PtrCallConv ∧
    arm64DefaultCallConvTable.lookup ccIdCustomKernel3Ptr = some customKernel3PtrCallConv ∧
    arm64DefaultCallConvTable.lookup ccIdCustomSimd3Ptr = some customSimd3PtrCallConv ∧
    arm64DefaultCallConvTable.lookup ccIdCustomSimdCore = some customSimdCoreCallConv :=
  ⟨arm64DefaultCallConvTable_lookup_default,
    arm64DefaultCallConvTable_lookup_sret,
    rfl,
    arm64DefaultCallConvTable_lookup_outlineAtomic2,
    arm64DefaultCallConvTable_lookup_outlineAtomic3,
    arm64DefaultCallConvTable_lookup_customKernel2Ptr,
    rfl,
    rfl,
    arm64DefaultCallConvTable_lookup_customSimdCore⟩

private def multiSpPrologueSample : List Instr :=
  [ Instr.stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp (-16#64)),
    Instr.stp .W64 (.gpr 19#5) (.gpr 20#5) (.PreIndex .sp (-16#64)),
    Instr.addSubImm .W64 .SUB .sp .sp 32#12 false ]

private theorem test_multiSpPrologue_valid :
    let shape := scanMultiSpPrologue multiSpPrologueSample
    shape.spAdjusts.length = 3 ∧
    shape.totalFrameBytes = 64 ∧
    shape.netDelta = -64 ∧
    shape.isValidArm64 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

private def unalignedPrologueSample : List Instr :=
  [ Instr.addSubImm .W64 .SUB .sp .sp 24#12 false ]

private theorem test_unalignedPrologue_invalid :
    let shape := scanMultiSpPrologue unalignedPrologueSample
    shape.totalFrameBytes = 24 ∧
    shape.isValidArm64 = false :=
  ⟨rfl, rfl⟩

private theorem test_prologue_rejects_w32_and_narrow_str :
    scanMultiSpPrologue [Instr.addSubImm .W32 .SUB .sp .sp 16#12 false] =
      { spAdjusts := [], totalFrameBytes := 0 } ∧
    scanMultiSpPrologue [Instr.stp .W32 (.gpr 19#5) (.gpr 20#5) (.PreIndex .sp (-16#64))] =
      { spAdjusts := [], totalFrameBytes := 0 } ∧
    scanMultiSpSavedLocs [Instr.str .W32 (.gpr 19#5) (.PreIndex .sp (-16#64))] = [] :=
  ⟨rfl, rfl, rfl⟩

end ProofLib.Arm64.Testing.V4
