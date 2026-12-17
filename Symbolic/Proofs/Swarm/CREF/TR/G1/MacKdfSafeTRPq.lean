/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.G1.MacKdfSafeTR -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase
import Symbolic.Proofs.Swarm.CREF.Prelude
import DyLeanLemmas.DY.Bytes.AttackerKnowledge

/-!
# MAC and KDF Safety Invariant with SPQR Send-Message Witness

Strengthens the `Trunc.trunc8` branch of `MacKdfSafeTR` (`MacKdfSafeTRPq`) to record that honest
`messageEncrypt` MACs carry a `Spqr.SendMsg` payload, via `SafeCoreBase`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR.G1

cref_open
open DY DY.Comparse DY.DiffieHellman
open DY.Libsignal.TripleRatchet (hmac trMsgKeys trHonestWireMsg)
open Symbolic.Proofs.Swarm.CREF.TR.G1.SafeCoreBase

attribute [local instance 2000]
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecTrace

@[expose] def TruncInputValidTRPq (T : ExecTrace) (inp : DY.Bytes) : Prop :=
  inp.AttackerKnows T ∨
  ∃ pqSalt seed myIk peerIk a ns pn m st coins,
    inp = hmac (trMsgKeys pqSalt seed).macKey
      (Concat.concat myIk (Concat.concat peerIk (trHonestWireMsg (dhPk a) ns pn
        (SymEnc.symEnc (trMsgKeys pqSalt seed).cipherKey (trMsgKeys pqSalt seed).iv m)
        ({ st := st, coins := coins } : DY.Spqr.SendMsg.SubF DY.Bytes).pack)))

theorem TruncInputValidTRPq.mono {T T' : ExecTrace} (hle : T ≤ T') {inp : DY.Bytes}
    (h : TruncInputValidTRPq T inp) : TruncInputValidTRPq T' inp :=
  h.imp (DY.Bytes.AttackerKnows_le inp T T' hle) id

abbrev macKdfSafeTRPqSpec : SafeSpec where
  PKdf := KdfInputValidTR
  PTrunc := TruncInputValidTRPq
  kdf_mono hle h := h.mono hle
  trunc_mono hle h := h.mono hle
  kdf_ak hs hi := .inl ⟨hs, hi⟩
  trunc_ak hm := .inl hm

abbrev MacKdfSafeTRPq : ExecTrace → DY.Bytes → Prop := SafeTerm macKdfSafeTRPqSpec

theorem macKdfSafeTRPq_trunc8_iff {T : ExecTrace} (inp : DY.Bytes) :
    MacKdfSafeTRPq T (Trunc.trunc8 inp) ↔ TruncInputValidTRPq T inp :=
  safeTerm_trunc8_iff inp

theorem MacKdfSafeTRPq.mono {T T' : ExecTrace} (hle : T ≤ T') {b : DY.Bytes}
    (h : MacKdfSafeTRPq T b) : MacKdfSafeTRPq T' b :=
  SafeTerm.mono h hle

private theorem macKdfPqReachSpec : SafeReachSpec macKdfSafeTRPqSpec :=
  kdfInputValidTR_reachSpec macKdfSafeTRPqSpec rfl rfl rfl fun _ _ _ _ _ _ _ hwire hmac _ => by
    rw [hmac, hwire]; exact .trunc8 (.inr ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩)

theorem macKdfSafeTRPq_of_attackerKnows_reachable {T : ExecTrace}
    (hT : T.Reachable DY.Libsignal.Composed.reachability)
    {b : DY.Bytes} (hAK : b.AttackerKnows T) : MacKdfSafeTRPq T b :=
  safeTerm_of_attackerKnows_reachable macKdfPqReachSpec hT hAK

end Symbolic.Swarm.CREF.TR.G1
