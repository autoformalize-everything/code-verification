/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug15.Witness
public import BugInjection.Proofs.Binary.SkippedKeyReplay.Files
import BugInjection.Proofs.Binary.NodesSkrClean3Kit
import BugInjection.Proofs.Binary.NodesSpecKit
import BugInjection.Proofs.Binary.SkippedKeyReplay.NodesHelper
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealNoFullExplains
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2
import DyLeanLemmas.DY.Trace.Basic

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`SkippedKeyReplayCli` witness `traceKg` under `synthetic-skipped-key-replay`. The companion
direct-ELF implementation half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.Composed.Refinement
  (Explains GhostAndSemMatchSetup availableStates honestSaltsOf plaintextTerms runTrace
   storedSecrets storedStates)
open DY.Libsignal.Composed.Refinement.Keygen
  (CliEventKg CoinsFreshKeygen ExplainsKeygen RecvCollisionOnKeygen honestSaltsOfKeygen
   realOpaqueSem runTraceN)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli
  (keygenSetup setup traceKg)
open Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Files (skrKgFilesA skrKgFilesB)
open Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.NodesHelper
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay hiding setup
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore (shiftGhost shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace (shiftStep shiftVisEntry)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
open BugInjection.Proofs.Binary.NodesSpecKit
open BugInjection.Proofs.Binary.NodesSkrClean3Kit

private def ev0Kg : RunEvent := getRunEv traceKg 0
private def ev1Kg : RunEvent := getRunEv traceKg 1
private def ev2Kg : RunEvent := getRunEv traceKg 2
private def ev3Kg : RunEvent := getRunEv traceKg 3
private def ev4Kg : RunEvent := getRunEv traceKg 4
private def ev5Kg : RunEvent := getRunEv traceKg 5

private theorem traceKg_eq :
    traceKg = [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg, .run ev5Kg] := rfl

set_option maxRecDepth 200000 in
/-- Dual-list coin freshness for `SkippedKeyReplayCli.keygenSetup` and `traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by decide +kernel

set_option maxRecDepth 400000 in
private theorem skr_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf skrKgFilesA) (filesOf skrKgFilesB) = true := by
  rfl_kernel

private def ev0FastEv : RunEvent := { ev0 with input := ev0InFast, coins := ev0CoinsLit }
private def ev1FastEv : RunEvent := { ev1 with exit := some (0, c1Fast) }
private def ev2FastEv : RunEvent := { ev2 with exit := some (0, c2Fast) }
private def ev3FastEv : RunEvent := { ev3 with input := c2Fast }
private def ev4FastEv : RunEvent := { ev4 with input := c1Fast }
private def ev5FastEv : RunEvent := { ev5 with input := c1Fast }

set_option maxRecDepth 400000 in
private theorem skr_events_compat_full_fast :
    checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg, .run ev5Kg]
      [.run ev0FastEv, .run ev1FastEv, .run ev2FastEv, .run ev3FastEv, .run ev4FastEv,
       .run ev5FastEv] = true := by rfl_kernel

private theorem skr_events_compat_full :
    checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg, .run ev5Kg]
      [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4, .run ev5] = true := by
  have h0 : ev0 = ev0FastEv := by unfold ev0FastEv; rw [← ev0_input_eq_fast, ← ev0_coins_eq_lit]
  have h1 : ev1 = ev1FastEv := by unfold ev1FastEv; rw [← ev1_exit_eq_fast]
  have h2 : ev2 = ev2FastEv := by unfold ev2FastEv; rw [← ev2_exit_eq_fast]
  have h3 : ev3 = ev3FastEv := by unfold ev3FastEv; rw [← ev3_input_eq_fast]
  have h4 : ev4 = ev4FastEv := by unfold ev4FastEv; rw [← ev4_input_eq_fast]
  have h5 : ev5 = ev5FastEv := by
    unfold ev5FastEv; rw [← ev4_input_eq_fast, ev4_input_eq_ev5_input]
  rw [h0, h1, h2, h3, h4, h5]; exact skr_events_compat_full_fast

private theorem ev4Kg_inp_cons : ev4Kg.input = wirePrekeyTag :: ev4Kg.input.tail := by rfl_kernel
private theorem ev5Kg_inp_eq_ev4Kg : ev5Kg.input = ev4Kg.input := by rfl_kernel
private theorem skr_fresh3 :
    checkPreKeyFresh keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg] ev3Kg.input c2Fast = true := by
  rfl_kernel
private theorem skr_prom4 :
    checkPromotedPreKey keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg]
      ev4Kg.input c1Fast = true := by rfl_kernel
private theorem skr_prom5 :
    checkPromotedPreKey keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg]
      ev4Kg.input c1Fast = true := by rfl_kernel
private theorem skr_bobBk_3 :
    checkBobBaseKeyConsistent keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg] = true := by rfl_kernel
private theorem skr_bobBk_4 :
    checkBobBaseKeyConsistent keygenSetup [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg] = true := by
  rfl_kernel
private theorem skr_bobBk_5 :
    checkBobBaseKeyConsistent keygenSetup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg] = true := by rfl_kernel

private theorem ev2Kg_inp_eq : ev2Kg.input = ev2.input := by decide +kernel
private theorem ev2Kg_len32 : ev2Kg.input.length ≠ 32 := by decide +kernel
private theorem ev2Kg_len64 : ev2Kg.input.length ≠ 64 := by decide +kernel

private theorem skr_split5_eq {evs₁ evs₂ : List CliEventKg} {ev : RunEvent} {n : Nat}
    (hevs : evs₁ ++ .run ev :: evs₂ = [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg])
    (hcnt : (evs₁.filter isExitZeroRunKg).length = n) :
    (n = 3 → ev = ev3Kg) ∧ (n = 4 → evs₁ = [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg]) := by
  rcases evs₁ with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _⟩⟩⟩⟩⟩
  · exact ⟨fun h => (by rw [h] at hcnt; cases hcnt), fun h => (by rw [h] at hcnt; cases hcnt)⟩
  · simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, _⟩
    exact ⟨fun h => (by rw [h] at hcnt; cases hcnt), fun h => (by rw [h] at hcnt; cases hcnt)⟩
  · simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, rfl, _⟩
    exact ⟨fun h => (by rw [h] at hcnt; cases hcnt), fun h => (by rw [h] at hcnt; cases hcnt)⟩
  · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEventKg.run.injEq] at hevs
    rcases hevs with ⟨rfl, rfl, rfl, rfl, _⟩
    exact ⟨fun _ => rfl, fun h => (by rw [h] at hcnt; cases hcnt)⟩
  · simp only [List.cons_append, List.cons.injEq] at hevs
    rcases hevs with ⟨rfl, rfl, rfl, rfl, _⟩
    exact ⟨fun h => (by rw [h] at hcnt; cases hcnt), fun _ => rfl⟩
  · simp only [List.cons_append, List.cons.injEq] at hevs
    exact absurd (List.append_eq_nil_iff.mp hevs.2.2.2.2.2).2 (List.cons_ne_nil _ _)

/-! ## `spec_half_keygen` -/

/-- `SkippedKeyReplayCli.traceKg` admits no valid symbolic explanation or collision excuse under
`cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf skrKgFilesA) (filesOf skrKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf skrKgFilesA) (filesOf skrKgFilesB) elf)
      traceKg := by
  refine specHalfKeygen_of_compat_and_noCol (keygenCompatLegacy_of_check skr_compat)
    (by rw [traceKg_eq, trace_eq]; exact skr_events_compat_full)
    (fun _ _ S hfit0 _ g0 ss0 vis0 hex0 =>
      not_explains_trace_real hfit0.2.2.1 hfit0.2.2.2 S g0 ss0 vis0 hex0)
    fun interp {_} kb hKwf hc hreal hcompat hNoFull0 => ?_
  let interp' := patchedInterp interp setup keygenSetup
  let r0' := patchedRec interp setup keygenSetup
  let S0 := bridgeSem interp keygenSetup
  have hfit0 := cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
  have hp0 := fitsPins_of_realPinned hfit0
  have hSpqr0 := realSpqrMatch_bridgeSem interp keygenSetup
  have hc0 := hfit0.1.2.1; have hReal0 := hfit0.1.2.2
  have hNoFull : ∀ g' ss' vis',
      ¬ ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair keygenSetup kb (realOpaqueSem interp)
          g' ss' vis' ([.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg] ++ [.run ev5Kg]) :=
    fun g' ss' vis' hex' => hNoFull0 g' ss' vis' (by rwa [traceKg_eq])
  have hEc5 : checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg]
      [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] = true :=
    checkEventsCompat_prefix_noClear (ys := [.run ev5Kg]) (ys0 := [.run ev5]) rfl rfl skr_events_compat_full
  have hEc4 : checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg] [.run ev0, .run ev1, .run ev2, .run ev3] = true :=
    checkEventsCompat_prefix_noClear (ys := [.run ev4Kg]) (ys0 := [.run ev4]) rfl rfl hEc5
  have hEc3 : checkEventsCompat keygenSetup setup
      [.run ev0Kg, .run ev1Kg, .run ev2Kg] [.run ev0, .run ev1, .run ev2] = true :=
    checkEventsCompat_prefix_noClear (ys := [.run ev3Kg]) (ys0 := [.run ev3]) rfl rfl hEc4
  have hEc2 : checkEventsCompat keygenSetup setup [.run ev0Kg, .run ev1Kg] [.run ev0, .run ev1] = true :=
    checkEventsCompat_prefix_noClear (ys := [.run ev2Kg]) (ys0 := [.run ev2]) rfl rfl hEc3
  have hClean3 := stepsClean_of_bool (ss := ss3Clean 64 64) (by decide)
  have hClean4 := stepsClean_of_bool (ss := ss4Clean 64 64) (by decide)
  have hClean5 := stepsClean_of_bool (ss := ss5Clean 64 64) (by decide)
  have hNet3 := stepsNetSafe_of_noNetBool (ss := ss3Clean 64 64) rfl
  have hNet4 := stepsNetSafe_of_noNetBool (ss := ss4Clean 64 64) rfl
  have hNet5 := stepsNetSafe_of_noNetBool (ss := ss5Clean 64 64) rfl
  have mkNoRecvC1 : ∀ {g0 ss0 vis0 evs0 tr0},
      Explains interp' r0' S0 (gClean g0) ss0 vis0 evs0 →
      (∀ s ∈ ss0, IsCleanShiftStep s) → StepsNetSafe ss0 →
      runTrace r0' ss0 = tr0 →
      honestSaltsOf r0' ss0 = [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] →
      (∀ i, 22 ≤ i → tr0.getLocalStateAt DY.Libsignal.PQXDH.PQXDHState i = none) →
      plaintextTerms vis0 = cleanPts →
      (vis0.filter (·.kind == .send)).flatMap (·.terms) =
        [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64] →
      (∀ ls ∈ storedStates r0 tr0,
        ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨ ls = ⟨"alice", stA2Clean 64 64⟩ ∨
        ls = ⟨"bob", stB3Clean 64 64⟩ ∨ ls = ⟨"bob", stB4Clean 64 64⟩) →
      storedSecrets tr0 = storedSecrets (tr3Clean 64 64) →
      (∀ st ∈ availableStates r0 tr0,
        st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨ st = stB3Clean 64 64 ∨ st = stB4Clean 64 64) →
      (∀ i, i < tr0.length → ∀ s pk n seed rIdx srcIdx,
        tr0.getEventAt DY.Libsignal.TripleRatchet.TREvent i = some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
        pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧ seed = (DY.Libsignal.TripleRatchet.kdfCk stA0Clean.cks).2) →
      GhostAndSemMatchSetup interp' r0' S0 g0 →
      ¬ RecvCollisionOnKeygen interp keygenSetup (realOpaqueSem interp)
          (shiftGhost keygenSetup 22 12 (gClean g0))
          (runTraceN keygenSetup (ss0.map (shiftStep 22 12)))
          (vis0.map (shiftVisEntry 22 12))
          (honestSaltsOfKeygen keygenSetup (ss0.map (shiftStep 22 12)))
          (shiftTerm 22 12 (m1Clean 64)) := by
    intro g0 ss0 vis0 evs0 tr0 hex0 hClean hNet htr hsalts hNoPost hpts hsends hst hsec hav hsk hsetup
    obtain ⟨hr, hts, hsaltsEq, hsaltsOk, hpref0, hprefN⟩ := shift_context_of_explains hcompat hClean hNet hex0
    have hst' : ∀ ls ∈ storedStates r0' (runTrace r0' ss0),
        ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨ ls = ⟨"alice", stA2Clean 64 64⟩ ∨
        ls = ⟨"bob", stB3Clean 64 64⟩ ∨ ls = ⟨"bob", stB4Clean 64 64⟩ := fun ls hls => by
      rw [htr, storedStates_eq_of_parties hp0.ha hp0.hb hp0.hopk] at hls; exact hst ls hls
    have hNoP : ∀ i, 22 ≤ i → (runTrace r0' ss0).getLocalStateAt DY.Libsignal.PQXDH.PQXDHState i = none :=
      fun i hi => by rw [htr]; exact hNoPost i hi
    have hOkNew := shiftTermOk_newTerms_c1 hc0 hReal0 hSpqr0 hp0 hsetup hav hsk
    rw [← htr, ← hsalts] at hOkNew
    have hDk5New := dhFlipKeysOk5_newTerms_c1 hc0 hReal0 hSpqr0 hp0 hsetup hav hsk
    rw [← htr, ← hsalts] at hDk5New
    have hOkSends := shiftTermOk_sends_clean
    rw [← hsends] at hOkSends
    have hOkSts := fun ls hls => shiftTermOk_proxyRoots_all (hst' ls hls)
    have hOkPts : ∀ u ∈ plaintextTerms vis0, ShiftTermOk u := by rw [hpts]; exact shiftTermOk_pts_clean
    have hNoC1 := not_recvCollisionOn_c1_of_clean_real hc0 hReal0 hSpqr0 hp0 hsetup hpts hsends hst hsec hav hsk
    rw [← htr, ← hsalts] at hNoC1
    have hExD := extraLeavesDisjoint_c1_real hc0 hReal0 hSpqr0 hp0 hsetup hpts hsends hst hsec hav hsk
    rw [← htr, ← hsalts] at hExD
    have hRes := Classical.byCases (p := dhsBClean ≤ stA0Clean.dhs)
      (fun hle => not_recvCollisionOnKeygen_of_shift_noOrd hc hcompat hex0.1 hpref0 hprefN hr hts
        hNoP hsaltsOk (parse_m1Clean 64) (macLenOk_computeMac _ _ _ _)
        hOkNew (fun u hu => dhFlipKeysOk6_of_5 (hDk5New u hu))
        hOkSends (fun u hu => by rw [hsends] at hu; exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_sends_clean u hu))
        hOkSts (fun ls hls => dhFlipKeysOk6_proxyRoots_all (hst' ls hls))
        hOkPts (fun u hu => by rw [hpts] at hu; exact dhFlipKeysOk6_of_5 (dhFlipKeysOk5_pts_clean u hu))
        hNoC1 hExD
        (by rw [htr, hsalts]; exact dhKeysDisjoint_c1_real_of_le hc0 hReal0 hSpqr0 hp0 hsetup hle hpts hsends hst hsec hav hsk))
      (fun hle => not_recvCollisionOnKeygen_of_shift_noOrd hc hcompat hex0.1 hpref0 hprefN hr hts
        hNoP hsaltsOk (parse_m1Clean 64) (macLenOk_computeMac _ _ _ _)
        hOkNew hDk5New hOkSends (by rw [hsends]; exact dhFlipKeysOk5_sends_clean)
        hOkSts (fun ls hls => dhFlipKeysOk5_proxyRoots_all_of_not_le hle (hst' ls hls))
        hOkPts (by rw [hpts]; exact dhFlipKeysOk5_pts_clean)
        hNoC1 hExD
        (by rw [htr, hsalts]; exact dhKeysDisjoint_c1_real_of_not_le hc0 hReal0 hSpqr0 hp0 hsetup hpts hsends hst hsec hav hsk))
    rwa [← hsaltsEq] at hRes
  have hst4 : ∀ ls ∈ storedStates r0 (tr4Clean 64 64),
      ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨ ls = ⟨"alice", stA2Clean 64 64⟩ ∨
      ls = ⟨"bob", stB3Clean 64 64⟩ ∨ ls = ⟨"bob", stB4Clean 64 64⟩ := by
    intro ls hls; rw [storedStates_tr4Clean_eq] at hls
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
      exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))]
  have hst5 : ∀ ls ∈ storedStates r0 (tr5Clean 64 64),
      ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨ ls = ⟨"alice", stA2Clean 64 64⟩ ∨
      ls = ⟨"bob", stB3Clean 64 64⟩ ∨ ls = ⟨"bob", stB4Clean 64 64⟩ := fun ls hls => by
    rw [storedStates_tr5Clean_eq] at hls; simpa only [List.mem_cons, List.not_mem_nil, or_false] using hls
  obtain ⟨hhead3, p_c2Kg, hAlign3, hnotAct3⟩ :=
    preKeyFresh_of_check (ev3_input_eq_fast ▸ parsePreKeyWire_ev3) skr_fresh3
  obtain ⟨p_c1Kg, hp_c1Kg, hp_c1Msg, hAct4⟩ :=
    promotedPreKey_of_check (ev4_input_eq_fast ▸ parsePreKeyWire_ev4) skr_prom4
  obtain ⟨p_c1Kg', hp_c1Kg', _, hAct5⟩ :=
    promotedPreKey_of_check (ev4_input_eq_fast ▸ parsePreKeyWire_ev4) skr_prom5
  have hpc1_eq : p_c1Kg' = p_c1Kg := Option.some.inj (hp_c1Kg'.symm.trans hp_c1Kg); subst hpc1_eq
  rw [traceKg_eq]
  -- Call 0 (`ev0Kg`, `.init`)
  refine noCollisionFromKg_init rfl ?_
  -- Call 1 (`ev1Kg`, `.send` `"first"`, 5B)
  refine noCollisionFromKg_run (fun _ _ _ hex =>
    not_nextEventCollidesKeygen_send_lt32_of_noPriorSendRecv hc hreal hKwf rfl (Or.inl rfl)
      (evs₁Kg := [.run ev0Kg]) (ev := ev1Kg) (by decide) rfl (by decide) hex) ?_
  -- Call 2 (`ev2Kg`, `.send` `"second"`, 6B)
  refine noCollisionFromKg_send_of_legacy hc hreal hcompat hEc2 rfl ev2Kg_len32 ev2Kg_len64
    (fun _ _ _ _ _ _ hfit' _ hex0 hσ => not_memoCollisionOn_ev2_real hfit' hex0 (hσ.trans ev2Kg_inp_eq)) ?_
  -- Call 3 (`ev3Kg`, fresh PreKey `c2`, `bobStart`)
  refine noCollisionFromKg_run (fun _ _ _ hex =>
    noCol_c2_bobStart_skr hc hreal hKwf hcompat rfl rfl hp0 hEc3 skr_bobBk_3 rfl hhead3 hAlign3 hnotAct3 hex) ?_
  -- Call 4 (`ev4Kg`, accepting promoted PreKey `c1`)
  refine noCollisionFromKg_run (fun _ _ _ hex => ?_) ?_
  · obtain ⟨_, hp_proj4⟩ := explainsKeygen_to_legacy hc hreal hcompat hEc4 hex
    obtain ⟨_, _, hex0_3⟩ := explains_prefix_real
      (evs₁ := [.run ev0, .run ev1, .run ev2]) (evs₂ := [.run ev3]) hp_proj4.hExp0
    have hexClean3 := (explains_clean_ev012_real hc0 hReal0 hSpqr0 hp0 hex0_3).1
    have hexClean4 := explains_clean_ev0123_real hc0 hReal0 hSpqr0 hp0 hex0_3
    have hexClean5 := explains_clean_ev01234_real hc0 hReal0 hSpqr0 hp0 hex0_3
    obtain ⟨hr3, _⟩ := shift_context_of_explains hcompat hClean3 hNet3 hexClean3
    obtain ⟨hr4, hts4, _⟩ := shift_context_of_explains hcompat hClean4 hNet4 hexClean4
    have hexKg4 := explainsKeygen_of_shift hc hreal hKwf hex.1 hcompat hEc4 skr_bobBk_4 hNet4 hexClean4
    have hNoKyber3 := not_kyberMismatchOnKeygen_of_shift hc hreal hex.1 hcompat hexClean3.1
      hAlign3.2.2.2.2.2.2.2.2.1 hAlign3.2.2.1 shiftTermOk_ct.1 shiftTermOk_ct.2.2.1
      (fun h => not_bobSessionStartCollides_c2_real hc0 hReal0 hSpqr0 hp0 hex0_3.1 (Or.inl h))
    have hNoRead4 := not_readCollisionKeygen_of_recvSplit_singleton
      (ss0 := ss4Clean 64 64) (target := ev3Kg)
      (evsKg := [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg]) rfl rfl fun _ =>
      not_stepReadsCollision_bobStart_of_shift hr3 hAlign3.1
        (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.1)
        (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.2.1)
        (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.2.2) hNoKyber3
    have hrepKg4 := recvRep_mem_of_shift hc hexClean4.1 hr4 shiftTermOk_m1.2.2.1
      (fun m hm => by rw [parse_m1Clean] at hm; injection hm with hm; subst hm; exact macLenOk_computeMac _ _ _ _)
      (by rw [runTrace_ss4Clean hp0]
          exact m1Clean_mem_recvReps_of_ak_real hc0 hReal0 hSpqr0 hp0 hex0_3.1 (attackerKnows_c1_tr4Clean 64 64))
    rw [← hp_c1Msg] at hrepKg4
    have hAcc4 := modelAccepts_of_step_shift hc hreal hKwf hex.1 hcompat
      (evs₁Kg := [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg])
      (evs₁0 := [.run ev0, .run ev1, .run ev2, .run ev3]) (evKg := ev4Kg) (ev0 := ev4)
      (ss0 := ss4Clean 64 64) (m := s4Clean) (msgIdx := 37) (t0 := m1Clean 64)
      hEc5 skr_bobBk_5 hNet5 rfl rfl (fun _ _ => rfl)
      (by rw [runTrace_ss4Clean hp0, DY.Trace.getMessageSentAt_eq_1, hat37_tr4Clean]) hexClean5
    have hNoRecv4 := mkNoRecvC1 hexClean4 hClean4 hNet4 (runTrace_ss4Clean hp0 64 64)
      (honestSaltsOf_ss4Clean hp0 64 64) noPostPqSt_tr4Clean (plaintextTerms_vis4Clean 64 64)
      (sendTerms_vis4Clean 64 64) hst4 (storedSecrets_tr4Clean_eq 64 64)
      (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64) hex0_3.1
    refine not_nextEventCollidesKeygen_prekey_promoted_of_accepts rfl ev4Kg_inp_cons (by decide)
      (ev4Kg_inp_cons ▸ hp_c1Kg) hAct4 hexKg4 hNoRead4 hrepKg4 hAcc4 hNoRecv4 ?_
    exact not_reselectCollisionOnKeygen_of_shift_rk_inj hc hcompat hexClean4.1 hr4 hts4
      shiftTermOk_m1.1 shiftTermOk_m1.2.2.1 (parse_m1Clean 64) (macLenOk_computeMac _ _ _ _)
      (by rw [runTrace_ss4Clean hp0]
          exact rk_inj_c1_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
            (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64))
  -- Call 5 (`ev5Kg`, final failing replayed promoted PreKey `c1`)
  refine noCollisionFromKg_run (fun _ _ _ hex => ?_) noCollisionFromKg_nil
  obtain ⟨_, hp_proj5⟩ := explainsKeygen_to_legacy hc hreal hcompat hEc5 hex
  obtain ⟨_, _, hex0_3⟩ := explains_prefix_real
    (evs₁ := [.run ev0, .run ev1, .run ev2]) (evs₂ := [.run ev3, .run ev4]) hp_proj5.hExp0
  have hexClean3 := (explains_clean_ev012_real hc0 hReal0 hSpqr0 hp0 hex0_3).1
  have hexClean4 := explains_clean_ev0123_real hc0 hReal0 hSpqr0 hp0 hex0_3
  have hexClean5 := explains_clean_ev01234_real hc0 hReal0 hSpqr0 hp0 hex0_3
  obtain ⟨hr3, _⟩ := shift_context_of_explains hcompat hClean3 hNet3 hexClean3
  obtain ⟨hr4, _⟩ := shift_context_of_explains hcompat hClean4 hNet4 hexClean4
  obtain ⟨hr5, hts5, _⟩ := shift_context_of_explains hcompat hClean5 hNet5 hexClean5
  have hexKg4 := explainsKeygen_of_shift hc hreal hKwf hex.1 hcompat hEc4 skr_bobBk_4 hNet4 hexClean4
  have hexKg5 := explainsKeygen_of_shift hc hreal hKwf hex.1 hcompat hEc5 skr_bobBk_5 hNet5 hexClean5
  have hNoKyber3 := not_kyberMismatchOnKeygen_of_shift hc hreal hex.1 hcompat hexClean3.1
    hAlign3.2.2.2.2.2.2.2.2.1 hAlign3.2.2.1 shiftTermOk_ct.1 shiftTermOk_ct.2.2.1
    (fun h => not_bobSessionStartCollides_c2_real hc0 hReal0 hSpqr0 hp0 hex0_3.1 (Or.inl h))
  have hNoRecv4 := mkNoRecvC1 hexClean4 hClean4 hNet4 (runTrace_ss4Clean hp0 64 64)
    (honestSaltsOf_ss4Clean hp0 64 64) noPostPqSt_tr4Clean (plaintextTerms_vis4Clean 64 64)
    (sendTerms_vis4Clean 64 64) hst4 (storedSecrets_tr4Clean_eq 64 64)
    (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64) hex0_3.1
  have hNoRead5 := not_readCollisionKeygen_of_recvSplits
    (ss0 := ss5Clean 64 64) (evsKg := [.run ev0Kg, .run ev1Kg, .run ev2Kg, .run ev3Kg, .run ev4Kg])
    fun p hp evs₁ ev evs₂ _ _ hevs _ _ hcnt hmatch => by
      have hp_cases : p = (ss3Clean 64 64, s3Clean, [s4Clean]) ∨ p = (ss4Clean 64 64, s4Clean, []) := by
        rw [show recvSplits (ss5Clean 64 64) =
          [(ss3Clean 64 64, s3Clean, [s4Clean]), (ss4Clean 64 64, s4Clean, [])] from rfl] at hp
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using hp
      rcases hp_cases with rfl | rfl
      · have hev_eq := (skr_split5_eq hevs.symm hcnt.symm).1 rfl; subst hev_eq
        exact not_stepReadsCollision_bobStart_of_shift hr3 hAlign3.1
          (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.1)
          (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.2.1)
          (by rw [runTrace_ss3Clean hp0]; exact tr3Clean_net_25_26_44.2.2) hNoKyber3
      · have hevs1_eq := (skr_split5_eq hevs.symm hcnt.symm).2 rfl; subst hevs1_eq
        have hvis_eq := matchesEventsKeygen_vis_unique hmatch hexKg4.2.2.2.2; subst hvis_eq
        exact not_stepReadsCollision_decryptSkipped_of_shift hr4
          (by rw [runTrace_ss4Clean hp0, DY.Trace.getMessageSentAt_eq_1, hat37_tr4Clean]) hNoRecv4
  have hrepKg5 := recvRep_mem_of_shift hc hexClean5.1 hr5 shiftTermOk_m1.2.2.1
    (fun m hm => by rw [parse_m1Clean] at hm; injection hm with hm; subst hm; exact macLenOk_computeMac _ _ _ _)
    (by rw [runTrace_ss5Clean hp0]
        exact m1Clean_mem_recvReps_of_ak_real hc0 hReal0 hSpqr0 hp0 hex0_3.1 (attackerKnows_c1_tr5Clean 64 64))
  rw [← hp_c1Msg] at hrepKg5
  have hNoRecv5 := mkNoRecvC1 hexClean5 hClean5 hNet5 (runTrace_ss5Clean hp0 64 64)
    (honestSaltsOf_ss5Clean hp0 64 64) noPostPqSt_tr5Clean (plaintextTerms_vis5Clean 64 64)
    (sendTerms_vis5Clean 64 64) hst5 (storedSecrets_tr5Clean_eq 64 64)
    (availableStates_tr5Clean_mem 64 64) (skippedKeyStored_tr5Clean_only 64 64) hex0_3.1
  refine not_nextEventCollidesKeygen_prekey_promoted_of_noFullExplains rfl
    (ev5Kg_inp_eq_ev4Kg.trans ev4Kg_inp_cons) (by decide) (ev4Kg_inp_cons ▸ hp_c1Kg) hAct5
    hexKg5 hNoRead5 hrepKg5 hNoFull hNoRecv5 ?_
  exact not_reselectCollisionOnKeygen_of_shift_rk_inj hc hcompat hexClean5.1 hr5 hts5
    shiftTermOk_m1.1 shiftTermOk_m1.2.2.1 (parse_m1Clean 64) (macLenOk_computeMac _ _ _ _)
    (by rw [runTrace_ss5Clean hp0]
        exact rk_inj_c1_real hc0 hReal0 hSpqr0 hp0 hex0_3.1
          (availableStates_tr5Clean_mem 64 64) (skippedKeyStored_tr5Clean_only 64 64))

end Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Nodes
