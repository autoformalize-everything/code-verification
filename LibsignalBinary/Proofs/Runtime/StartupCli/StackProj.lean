/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Runtime.StartupCli.Defs
import LibsignalBinary.Proofs.Runtime.StartupCli.StackGeom

/-!
# `TransparentExecveStackLayout` Persistent Projections (`StartupCli.StackProj`)

Delegates persistent initial-stack projections (`valid_and_sp`, `argc_ptsTo`, `argv_ptr_ptsTo`,
`envp_ptr_ptsTo`, `envp_null_ptsTo`, `auxv_entry_ptsTo`, `auxv_null_ptsTo`, `info_ptsTo`,
`random_ptsTo`, `argv0_cstr_ptsTo`) to `AtomSep.Process.ExecveStackLayout` for
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.StartupCli.StackProj

open Arm64 ProofLib
open Arm64.Process (ProcessInputs)
open AtomSep (Dfrac Entails ptsTo ptsToU32 ptsToU64 ptsTo_append
  sepConj_elim_left sepConj_elim_right)
open AtomSep.Process (ExecveStackLayout execveArgvPtr execveEnvpPtr execveAuxvPtr
  packCStringList_eq platformCStringBytes)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  cstrFlatBytes transparentRandomAddr transparentArgvStrBase
  transparentArgvAddrs transparentEnvpAddrs transparentAuxvEntries
  transparentInitialSp transparentTableWords transparentInfoBytes
  TransparentExecveStackLayout)
open LibsignalBinary.Proofs.Runtime.StartupCli.StackGeom (
  length_transparentArgvAddrs length_transparentEnvpAddrs)

theorem ptsTo_mid (base : BitVec 64) (dq : Dfrac) {bs pre mid post : List (BitVec 8)}
    (hbs : bs = pre ++ mid ++ post) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢ ptsTo (base + BitVec.ofNat 64 pre.length) dq mid := by
  have hlen' : pre.length + (mid.length + post.length) ≤ 2 ^ 64 := by
    rw [hbs] at hlen; simp only [List.length_append] at hlen; omega
  rw [hbs, List.append_assoc, ptsTo_append (by simp only [List.length_append]; omega)]
  refine Entails.trans (sepConj_elim_right _ _) ?_
  rw [ptsTo_append (by omega)]
  exact sepConj_elim_left _ _

theorem valid_and_sp {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ⌜inputs.Valid ∧ sp = transparentInitialSp inputs ∧ sp.toNat % 16 = 0⌝ :=
  ExecveStackLayout.valid_and_sp

theorem table_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo sp .discarded ((transparentTableWords inputs phdrAddr phent phnum entryAddr).flatMap (Obj.bytesLE 8)) :=
  ExecveStackLayout.table_ptsTo

theorem info_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (transparentRandomAddr inputs) .discarded (transparentInfoBytes inputs) :=
  ExecveStackLayout.info_ptsTo

theorem argc_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 sp .discarded (BitVec.ofNat 64 inputs.argv.length) :=
  ExecveStackLayout.argc_ptsTo

theorem argc_ptsToU32 {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU32 sp .discarded (BitVec.ofNat 32 inputs.argv.length) :=
  ExecveStackLayout.argc_ptsToU32

theorem argv_ptr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {i : Nat} (hi : i < inputs.argv.length) :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveArgvPtr sp + BitVec.ofNat 64 (8 * i)) .discarded
        ((transparentArgvAddrs inputs)[i]'(by rw [length_transparentArgvAddrs]; exact hi)) :=
  ExecveStackLayout.argv_ptr_ptsTo hi

theorem argv0_ptr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveArgvPtr sp) .discarded (transparentArgvStrBase inputs) :=
  ExecveStackLayout.argv0_ptr_ptsTo

theorem envp_ptr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {j : Nat} (hj : j < inputs.envp.length) :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * j)) .discarded
        ((transparentEnvpAddrs inputs)[j]'(by rw [length_transparentEnvpAddrs]; exact hj)) :=
  ExecveStackLayout.envp_ptr_ptsTo hj

theorem envp_null_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveEnvpPtr sp inputs + BitVec.ofNat 64 (8 * inputs.envp.length)) .discarded 0#64 :=
  ExecveStackLayout.envp_null_ptsTo

theorem auxv_entry_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64}
    {k : Nat} (hk : k < (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr).length) :
    let e := (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr)[k]'hk
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k)) .discarded e.1 ∗
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * k + 8)) .discarded e.2 :=
  ExecveStackLayout.auxv_entry_ptsTo hk

theorem auxv_null_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    let n := (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr).length
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * n)) .discarded 0#64 ∗
      ptsToU64 (execveAuxvPtr sp inputs + BitVec.ofNat 64 (16 * n + 8)) .discarded 0#64 :=
  ExecveStackLayout.auxv_null_ptsTo

theorem transparentInfoBytes_eq (inputs : ProcessInputs) :
    let padBelow := ElfInitCore.execveInfoPadBelowFor Arm64.Process.arm64ElfCfg inputs
    let padAbove := ElfInitCore.execveInfoPadAboveFor Arm64.Process.arm64ElfCfg inputs
    transparentInfoBytes inputs =
      inputs.init.auxv.randomBytes ++ List.replicate padBelow 0#8 ++
        platformCStringBytes ++ List.replicate padAbove 0#8 ++
        cstrFlatBytes inputs.argv ++ cstrFlatBytes inputs.envp ++
        (inputs.execfn ++ [0#8]) ++ List.replicate 8 0#8 := by
  dsimp only [transparentInfoBytes, AtomSep.Process.execveInfoBytes,
    ElfInitCore.execveInfoBytesFor, platformCStringBytes]
  rw [packCStringList_eq, packCStringList_eq]

theorem random_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ptsTo (transparentRandomAddr inputs) .discarded inputs.init.auxv.randomBytes :=
  ExecveStackLayout.random_ptsTo

theorem argv0_cstr_ptsTo {sp : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phent phnum : Nat} {entryAddr : BitVec 64} :
    TransparentExecveStackLayout sp inputs phdrAddr phent phnum entryAddr ⊢
      ∃ₛ s0, ⌜inputs.argv.head? = some s0 ∧ 0#8 ∉ s0 ∧ transparentArgvStrBase inputs ≠ 0#64⌝ ∗
        ptsTo (transparentArgvStrBase inputs) .discarded (s0 ++ [0#8]) :=
  ExecveStackLayout.argv0_cstr_ptsTo

end LibsignalBinary.Proofs.Runtime.StartupCli.StackProj
