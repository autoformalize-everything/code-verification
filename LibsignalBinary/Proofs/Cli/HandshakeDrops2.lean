/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HandshakeBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.RflKernel
import LibsignalBinary.Proofs.Cli.AutoCliTransfer
import LibsignalBinary.Proofs.Cli.RatchetDefs
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetDrop3

/-!
# `libsignal_cli_handshake` `drop_glue<Chain>` Contract (`Cli.HandshakeDrops2`)

Transfers the `0-sorry` `AbiCallOk` contract for `handshakeDropGlueChainAtom` (`0x258568`, `63i`)
from the byte-identical `RatchetDefs.dropChainAtom` via `AutoCliTransfer` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.HandshakeDrops2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk SepProp SepPersistent Entails ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open scoped LibsignalBinary.Proofs.Common.RflKernel
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (ProtoChainData ProtoChainOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmPlacement)
open LibsignalBinary.Proofs.Cli.HandshakeBase (handshakeDropGlueChainAtom)
open LibsignalBinary.Proofs.Cli.AutoCliTransfer (
  PlRemap checkTwinCodeAtom ctx_codeAtomLoaded_of_checkTwin abiCallOk_of_twin_entry
)
open LibsignalBinary.Proofs.Cli.RatchetDefs (dropChainAtom)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (dealloc_no_refund_in_rt_ctx)
open LibsignalBinary.Proofs.Cli.RatchetDrop3 (drop_glue_chain_code_ok)

theorem ofNat64_add_one_ne_zero {n : Nat} (h : n < 2 ^ 63) :
    (BitVec.ofNat 64 n + 1#64 == 0#64) = false :=
  RatchetDrop1.ofNat64_add_one_ne_zero h

@[expose] def dropGlueChainSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (selfPtr : BitVec 64) (ch : ProtoChainData) (physAvail slotsAvail freeStackNeed : Nat) : AbiSpec where
  stackNeed := 48 + freeStackNeed
  pre := fun rb => ⌜rb.x0 = selfPtr⌝ ∗ ProtoChainOwn block selfPtr .full ch ∗ heap physAvail slotsAvail
  post := fun _ _ => ptsToUninit selfPtr 104 ∗ heap physAvail slotsAvail

#derive_abi_frames dropGlueChainSpec

private def dropChainRemap : PlRemap :=
  { atoms := [(dropChainAtom.id, .atom handshakeDropGlueChainAtom.id 0)] }

private theorem dropChain_twin_ok :
    checkTwinCodeAtom dropChainRemap handshakeDropGlueChainAtom dropChainAtom = true := by
  rfl_kernel

theorem handshake_drop_glue_chain_of_code {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (selfPtr : BitVec 64) (ch : ProtoChainData)
    (pa sa : Nat)
    (hpl : CliHrmPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded handshakeDropGlueChainAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr handshakeDropGlueChainAtom.id) ctx
      (dropGlueChainSpec m.Heap m.Block selfPtr ch pa sa m.freeStackNeed) := by
  have hok := drop_glue_chain_code_ok (dropChainRemap.liftMallocng m) selfPtr ch pa sa
    ⟨dropChainRemap.apply_no_veneers hpl.no_veneers,
     fun ptr req pa' sa' => dealloc_no_refund_in_rt_ctx m ptr req pa' sa' hpl.runtime hrt hm⟩
    (ctx_codeAtomLoaded_of_checkTwin hcode dropChain_twin_ok)
  exact abiCallOk_of_twin_entry (m := dropChainRemap)
    (aSrc := handshakeDropGlueChainAtom) (aDst := dropChainAtom) (by decide) hok

end LibsignalBinary.Proofs.Cli.HandshakeDrops2
