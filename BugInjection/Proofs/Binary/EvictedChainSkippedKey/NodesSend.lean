/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.NodesCerts
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsReal
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtNoCollisionReal
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunParse

/-!
# `.send` Non-Collision Lift for `EvictedChainSkippedKey` (`keygen` Migration)

Lifts `PtNoCollisionReal.not_memoCollisionOn_send_evicted_real` onto all 12 `.send` events
of `EvictedChainSkippedKeyCli.traceKg` via
`ShiftLift.not_nextEventCollidesKeygen_send_of_legacy`.
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesSend

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome filesOf)
open DY.Libsignal.Composed.Refinement (ProtocolSetup Ghost Step VisEntry)
open DY.Libsignal.Composed.Refinement.Keygen
  (ExplainsKeygen ExternContractsHoldKeygen KeygenBoot NextEventCollidesKeygen
   RealPrimsMatchKg realOpaqueSem)
open Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Files
  (evKgFilesA evKgFilesB)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesCerts
  (evKg evKg_send_facts ev_events_compat_take ev_keygenCompat sendCallIndices)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal
  (evictedCompFitsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse (ev)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
  (trace0_eq_cliTrace trace0_getElem?_eq_ev)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (not_nextEventCollidesKeygen_send_of_legacy)

export Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtNoCollisionReal
  (not_memoCollisionOn_send_evicted_real)

/-- `CliSetupMatchesRealPinned setup` directly implies `evictedCompFitsReal`. -/
theorem evictedCompFitsReal_of_pinned
    {iw : Symbolic.BugInjection.cliCompShape.Interp} {r : ProtocolSetup}
    (h : CliSetupMatchesRealPinned setup iw r) :
    evictedCompFitsReal iw r :=
  ⟨h.1, h.2.2.1, h.2.2.2, h.2.1.1, h.2.1.2.1, h.2.1.2.2⟩

private theorem trace_split_at {k : Nat} (hk : k < 25) :
    trace = trace.take k ++ .run (ev k) :: trace.drop (k + 1) := by
  have hget : (trace)[k]? = some (.run (ev k)) := by
    change Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse.cliTrace[k]? = _
    rw [← trace0_eq_cliTrace]
    exact trace0_getElem?_eq_ev hk
  have hdrop : trace.drop k = .run (ev k) :: trace.drop (k + 1) := by
    cases hd : trace.drop k with
    | nil =>
      have h0 : (trace.drop k)[0]? = none := by rw [hd]; rfl
      rw [List.getElem?_drop, Nat.add_zero, hget] at h0
      cases h0
    | cons x xs =>
      have h0 : (trace.drop k)[0]? = some x := by rw [hd]; rfl
      rw [List.getElem?_drop, Nat.add_zero, hget, Option.some.injEq] at h0
      subst h0
      have htl : xs = trace.drop (k + 1) := by
        have hdrop1 := congrArg (List.drop 1) hd
        simpa [List.drop_drop] using hdrop1.symm
      rw [htl]
  rw [← hdrop, List.take_append_drop]

/-- Keygen `NextEventCollidesKeygen` refutation for any `.send` call `k ∈ sendCallIndices`. -/
theorem not_nextEventCollidesKeygen_send_evicted {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kb : KeygenBoot Rel keygenSetup}
    {gN : Ghost} {ssN : List Step} {visN : List VisEntry} {k : Nat}
    (hc : ExternContractsHoldKeygen interp)
    (hreal : RealPrimsMatchKg interp)
    (hrawA : kb.rawDirA = filesOf evKgFilesA)
    (hrawB : kb.rawDirB = filesOf evKgFilesB)
    (hk : k ∈ sendCallIndices)
    (hexp : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb
      (realOpaqueSem interp) gN ssN visN (traceKg.take k)) :
    ¬ NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb
      (realOpaqueSem interp) gN ssN visN (traceKg.take k) (evKg k) := by
  have hk25 : k < 25 := by
    simp only [sendCallIndices, List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  obtain ⟨⟨peer, hcmdKg, hcmd0⟩, hin_eq, hlen32, hlen64⟩ := evKg_send_facts hk
  refine not_nextEventCollidesKeygen_send_of_legacy hc hreal
    (hrawA ▸ hrawB ▸ ev_keygenCompat) (ev_events_compat_take (k := k) (by omega))
    hcmdKg hlen32 hlen64 hexp ?_
  intro interp' r0 S g0 ss0 vis0 hpin _ hex0 hsig
  exact not_memoCollisionOn_send_evicted_real r0 S g0 ss0 vis0
    (trace.take k) (ev k) (trace.drop (k + 1))
    (evictedCompFitsReal_of_pinned hpin) (trace_split_at hk25) hex0 ⟨peer, hcmd0⟩
    (hsig.trans hin_eq)

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesSend
