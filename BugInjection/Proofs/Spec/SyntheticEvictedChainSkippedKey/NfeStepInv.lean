/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeTrace
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.EncMsgRepKit

/-!
# Decrypt Unpacking Re-Exports (`NfeStepInv.lean`)

Re-exports decrypt/visibility helpers from `EncMsgRepKit` for `SyntheticEvictedChainSkippedKey`.
-/

@[expose] public section

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeStepInv

open Symbolic.BugInjection.Proofs.SyntheticRecvCommon

abbrev not_decryptSkipped_of_find_none := @EncMsgRepKit.not_decryptSkipped_of_find_none
abbrev DecryptRatchetWitness := EncMsgRepKit.DecryptRatchetWitness
abbrev decrypt_ratchet_inv := @EncMsgRepKit.decrypt_ratchet_inv
abbrev exposures_kind_leak := @EncMsgRepKit.exposures_kind_leak
abbrev split_vis_recv_rng := @EncMsgRepKit.split_vis_recv_rng

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeStepInv
