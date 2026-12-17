/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.CBadG2.Frame -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure

/-!
# Ghost Invariance of MAC Tag Forgery and Collision Predicates

Proves that `MacTagForgeryOrCollision` on `whisperTrials` is invariant across ghosts satisfying
`CBadGammaAgree` and `CBadStamps` whenever the message or wire term is stamped below `n`.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.TripleRatchet (TRSignalMsg parseTrSignalMsg trMsgKeys computeMac)
open Symbolic.Swarm.CREF.TR.FreshSigma (StampsLt TRSignalMsgStampsLt stampsLt_parseTrSignalMsg
  stampsLt_trMsgKeys stampsLt_computeMac stampsLt_trunc_pack stampsLt_kdf_pack stampsLt_concat_pack)

theorem stampsLt_wire_of_computeMac {interpretation : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {n : Nat} {mk sik rik w : DY.Bytes}
    (h : StampsLt interpretation S g n (computeMac mk sik rik w)) :
    StampsLt interpretation S g n w :=
  ((stampsLt_concat_pack interpretation S g n ⟨rik, w⟩).mp
    ((stampsLt_concat_pack interpretation S g n ⟨sik, _⟩).mp
      ((stampsLt_kdf_pack interpretation S g n ⟨mk, _⟩).mp
        ((stampsLt_trunc_pack interpretation S g n ⟨_⟩).mp h)).2).2).2

/-- `MacTagForgeryOrCollision` on `whisperTrials` is invariant across `CBadGammaAgree` and
`CBadStamps` for any `msg` stamped below `n`. -/
theorem cbadG2_ownSaltMacCollision_iff_of_msg {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g g₁ : Ghost} {ms : List Move} {n : Nat}
    {msg : TRSignalMsg} (hga : CBadGammaAgree interpretation S g g₁ n)
    (hst : CBadStamps interpretation r S g ms n)
    (hmsg : TRSignalMsgStampsLt interpretation S g n msg) :
    MacTagForgeryOrCollision interpretation S g₁ (fun u => u.AttackerKnows (runTraceMoves r ms))
        (honestSalts r ms) msg (whisperTrials interpretation r S g₁ (runTraceMoves r ms) msg) ↔
      MacTagForgeryOrCollision interpretation S g (fun u => u.AttackerKnows (runTraceMoves r ms))
        (honestSalts r ms) msg (whisperTrials interpretation r S g (runTraceMoves r ms) msg) := by
  rw [cbadG2_whisperTrials_eq_of_msg hga hst hmsg]
  have hdir : ∀ {ga gb : Ghost},
      (∀ u, StampsLt interpretation S g n u →
        gamma interpretation S ga u = gamma interpretation S gb u) →
      MacTagForgeryOrCollision interpretation S ga (fun u => u.AttackerKnows (runTraceMoves r ms))
        (honestSalts r ms) msg (whisperTrials interpretation r S g (runTraceMoves r ms) msg) →
      MacTagForgeryOrCollision interpretation S gb (fun u => u.AttackerKnows (runTraceMoves r ms))
        (honestSalts r ms) msg (whisperTrials interpretation r S g (runTraceMoves r ms) msg) :=
    fun hγ => Symbolic.Swarm.Stage1Trials.MacTagForgeryOrCollision.congr_gamma
      (hγ _ hmsg.2.1) (hγ _ hmsg.1)
      (fun ctx hctx seed hseed => hγ _ ((hst.trials msg hmsg ctx hctx).2.2.2.2 seed hseed))
      (fun ctx hctx seed hseed s hs =>
        have htr := hst.trials msg hmsg ctx hctx
        have hs_lt := (List.mem_append.mp hs).elim (htr.2.2.2.1 s) (hst.salts s)
        let ⟨hc, hm, hi⟩ := stampsLt_trMsgKeys hs_lt (htr.2.2.2.2 seed hseed)
        ⟨hγ _ hc, hγ _ hm, hγ _ hi, hγ _ (stampsLt_computeMac hm htr.1 htr.2.1 hmsg.1)⟩)
      (fun _ _ _ _ w hterm => hγ _ (stampsLt_wire_of_computeMac (hterm ▸ hmsg.2.1)))
  exact ⟨hdir (fun _ hu => cbadG2_gamma_eq hga hu), hdir (fun _ hu => (cbadG2_gamma_eq hga hu).symm)⟩

theorem cbadG2_ownSaltMacCollision_iff {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g g₁ : Ghost} {ms : List Move} {n : Nat} {t : DY.Bytes}
    {msg : TRSignalMsg} (hga : CBadGammaAgree interpretation S g g₁ n)
    (hst : CBadStamps interpretation r S g ms n) (ht : StampsLt interpretation S g n t)
    (hp : parseTrSignalMsg t = some msg) :
    MacTagForgeryOrCollision interpretation S g₁ (fun u => u.AttackerKnows (runTraceMoves r ms))
        (honestSalts r ms) msg (whisperTrials interpretation r S g₁ (runTraceMoves r ms) msg) ↔
      MacTagForgeryOrCollision interpretation S g (fun u => u.AttackerKnows (runTraceMoves r ms))
        (honestSalts r ms) msg (whisperTrials interpretation r S g (runTraceMoves r ms) msg) :=
  cbadG2_ownSaltMacCollision_iff_of_msg hga hst (stampsLt_parseTrSignalMsg ht hp)

end Symbolic.Swarm.CREF
