/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Runtime.StartupCli.Defs

/-!
# Transparent `execve(2)` Stack Geometry & `scanAuxvPairs` (`StartupCli.StackGeom`)

Delegates transparent initial-stack bounds, non-null address facts, and `scanAuxvPairs`
projections to `AtomSep.Process` (`ProofLib.Process.ElfInit`) for
[LibsignalBinary](../../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Runtime.StartupCli.StackGeom

open Arm64 ProofLib
open Arm64.Process (ProcessInputs AuxvValid STACK_BASE_MIN TASK_SIZE)
open AtomSep.Process (execveStackBaseNat execveStackBase execveTableBytesLen
  packCStringList_eq cstrFlatBytes_split_getElem scanAuxvPairs
  length_execveArgvAddrs length_execveEnvpAddrs length_execveAuxvEntries length_execveInfoBytes
  execve_nat_bounds execveEnvpAddr_ne_zero execveAuxvEntries_tag_ne_zero
  scanAuxvPairs_execveAuxvEntries)
open LibsignalBinary.Proofs.Runtime.StartupCli.Defs (
  transparentInfoLen transparentInfoBaseNat transparentRandomAddr
  transparentArgvAddrs transparentEnvpAddrs transparentAuxvEntries
  transparentInitialSpNat transparentInitialSp transparentInfoBytes)

theorem length_transparentArgvAddrs (inputs : ProcessInputs) :
    (transparentArgvAddrs inputs).length = inputs.argv.length :=
  length_execveArgvAddrs inputs

theorem length_transparentEnvpAddrs (inputs : ProcessInputs) :
    (transparentEnvpAddrs inputs).length = inputs.envp.length :=
  length_execveEnvpAddrs inputs

theorem length_transparentAuxvEntries (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64) :
    (transparentAuxvEntries inputs phdrAddr phent phnum entryAddr).length =
      18 + inputs.init.auxv.extra.length :=
  length_execveAuxvEntries inputs phdrAddr phent phnum entryAddr

theorem length_transparentInfoBytes {inputs : ProcessInputs}
    (hrand : inputs.init.auxv.randomBytes.length = 16) :
    (transparentInfoBytes inputs).length = transparentInfoLen inputs :=
  length_execveInfoBytes hrand

theorem transparent_nat_bounds {inputs : ProcessInputs} (hv : inputs.Valid) :
    STACK_BASE_MIN ≤ execveStackBaseNat inputs ∧
    execveStackBaseNat inputs + inputs.init.stackSize = inputs.init.stackTop.toNat ∧
    inputs.init.stackTop.toNat ≤ TASK_SIZE ∧
    execveStackBaseNat inputs + 0x5fe000 ≤ transparentInitialSpNat inputs ∧
    transparentInitialSpNat inputs + execveTableBytesLen inputs = transparentInfoBaseNat inputs ∧
    transparentInfoBaseNat inputs + transparentInfoLen inputs = inputs.init.stackTop.toNat ∧
    (transparentInitialSp inputs).toNat = transparentInitialSpNat inputs ∧
    (execveStackBase inputs).toNat = execveStackBaseNat inputs ∧
    (transparentRandomAddr inputs).toNat = transparentInfoBaseNat inputs :=
  execve_nat_bounds hv

theorem transparentEnvpAddr_ne_zero {inputs : ProcessInputs} (hv : inputs.Valid)
    {j : Nat} (hj : j < inputs.envp.length) :
    (transparentEnvpAddrs inputs)[j]'(by rw [length_transparentEnvpAddrs]; exact hj) ≠ 0#64 :=
  execveEnvpAddr_ne_zero hv hj

theorem transparentAuxvEntries_tag_ne_zero {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValid inputs.init.auxv) :
    ∀ p ∈ transparentAuxvEntries inputs phdrAddr phent phnum entryAddr, p.1 ≠ 0#64 :=
  execveAuxvEntries_tag_ne_zero phdrAddr phent phnum entryAddr hauxv

theorem scanAuxvPairs_transparentAuxvEntries {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phent phnum : Nat) (entryAddr : BitVec 64)
    (hauxv : AuxvValid inputs.init.auxv) :
    let pairs := transparentAuxvEntries inputs phdrAddr phent phnum entryAddr
    scanAuxvPairs pairs Arm64.Process.AuxvTag.null     = 0#64 ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.phdr     = phdrAddr ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.phent    = BitVec.ofNat 64 phent ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.phnum    = BitVec.ofNat 64 phnum ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.pagesz   = 4096#64 ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.uid      = inputs.init.auxv.uid ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.euid     = inputs.init.auxv.euid ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.gid      = inputs.init.auxv.gid ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.egid     = inputs.init.auxv.egid ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.hwcap    = inputs.init.auxv.hwcap ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.secure   = 0#64 ∧
    scanAuxvPairs pairs Arm64.Process.AuxvTag.random   = transparentRandomAddr inputs ∧
    scanAuxvPairs pairs 33#64                          = 0#64 ∧
    inputs.init.auxv.uid = inputs.init.auxv.euid ∧
    inputs.init.auxv.gid = inputs.init.auxv.egid := by
  obtain ⟨hnull, hphdr, hphent, hphnum, hpagesz, _, _, _, huid, heuid, hgid, hegid, _, hhwcap,
    _, hsec, hrand, _, _, h33, hsuid, hsgid, _⟩ :=
    scanAuxvPairs_execveAuxvEntries phdrAddr phent phnum entryAddr hauxv
  exact ⟨hnull, hphdr, hphent, hphnum, hpagesz, huid, heuid, hgid, hegid, hhwcap, hsec, hrand,
    h33, hsuid, hsgid⟩

end LibsignalBinary.Proofs.Runtime.StartupCli.StackGeom
