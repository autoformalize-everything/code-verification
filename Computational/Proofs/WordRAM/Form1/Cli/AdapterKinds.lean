/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ElfNative
public import Computational.Proofs.IntermediateSpecs.LibsignalCli.HeadlineRAM
public import Computational.Proofs.ReductionDsl.OpQueryE2EBij -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Compile.LenGuard -- proof-setup: allow-public-import transitive signature types
public import Computational.Proofs.WordRAM.Form1.Cli.AdapterBhBij -- proof-setup: allow-public-import transitive signature types

/-!
# Faulting Length Guard & Canonical CLI Adapter Base (`AdapterKinds`)

Exports `faultLenGuardBlk` (5-instruction self-jumping guard block with zero `.halt` instructions)
and `adapterBaseMP` (canonical `ModelPrimArgs ℓ X25519Pt` at which the CLI adapter is compiled).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds

open OracleComp OracleSpec
open MainSecurity (RAMProgram)
open _root_.ReductionDsl (Iface atomicSig)
open CryptoGames.RFC7748 (X25519Pt)
open CryptoVerification.SignalSession (realPEParams)
open CryptoVerification.E2E (e2eBhAdapterIface modelPrims realUnreachedPrims)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs cliPrims)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (adapterIface)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs)

/-- `LenGuard.lenGuardBlk` with `.jump (o + 4)` in place of `.halt d d` at `o + 4`. -/
@[expose] def faultLenGuardBlk (o B : Nat) (qlen outLen d k : Fin numRegs) : RAMProgram numRegs :=
  [.bin .sub d outLen qlen, .const k B, .branch (.lt k d) (o + 4), .jump (o + 5), .jump (o + 4)]

/-- Canonical concrete base `ModelPrimArgs ℓ X25519Pt` at which the CLI adapter is compiled. -/
@[expose] noncomputable def adapterBaseMP (ℓ : ℕ) : ModelPrimArgs ℓ X25519Pt :=
  cliPrims ℓ (modelPrims (realUnreachedPrims (fun _ => ([], []))) realPEParams)

/-- Lifted compile interface of the CLI adapter over `unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)`. -/
noncomputable abbrev adapterCompileIface (S : SignalPqxdh.Setup) (ℓ : ℕ) :
    Iface (atomicSig ℓ X25519Pt) (unifSpec + (MPrimG ℓ X25519Pt + BhG S ℓ)) :=
  adapterIface ℓ X25519Pt (BhG S ℓ) (adapterBaseMP ℓ) (e2eBhAdapterIface S ℓ X25519Pt)

end Computational.Proofs.WordRAM.Form1.Cli.AdapterKinds
