/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug04.Witness
public import BugInjection.Proofs.Binary.KeepOpk.Files
import BugInjection.Proofs.Binary.KeepOpk.NodesHelper
import BugInjection.Proofs.Binary.Nodes7003Common
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
import BugInjection.Proofs.Spec.SyntheticKeepOpk.NoFullExplains
import BugInjection.Proofs.Spec.SyntheticKeepOpk.RealSetup
import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanGhost
import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanPrefix
import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanTrace
import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanVis
import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.WitnessParse

/-!
Machine-free directory-opaque `keygen` specification premise (`spec_half_keygen`, `(S)`) and coin
freshness (`coinsFresh_keygen`) of the direct-ELF `SignalSessionSecure` disproof for the
`KeepOpkCli` witness `traceKg` under `synthetic-keep-opk`. The companion direct-ELF implementation
half lives in `NodesPlaced`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Nodes

open scoped LibsignalBinary.Proofs.Common.RflKernel
open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire)
open DY.Libsignal.Composed.Refinement (setupTrace)
open DY.Libsignal.Composed.Refinement.Cli (realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg CliEventKg CoinsFreshKeygen activeBobBaseKeyKg keygenLrKyberSeed
   realOpaqueSem)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Files (koKgFilesA koKgFilesB)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.NoFullExplains (not_explains_full_real)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse
  (w0 trace0 trace_eq_evs ev ev0InF ev0CoinsF ev0OutF ev1InF ev1CoinsF ev1OutF ev2InF ev2CoinsF
   ev2OutF ev3InF ev3CoinsF ev3OutF ev4InF ev4CoinsF ev4OutF ev5InF ev5CoinsF ev5OutF
   ev0In_eq ev0Coins_eq ev0Out_exit_eq ev1In_eq ev1Coins_eq ev1Out_exit_eq ev2In_eq ev2Coins_eq
   ev2Out_exit_eq ev3In_eq ev3Coins_eq ev3Out_exit_eq ev4In_eq ev4Coins_eq ev4Out_exit_eq
   ev5In_eq ev5Coins_eq ev5Out_exit_eq p2 p5 parse_ev2 parse_ev5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace
  (cleanCallSteps s0Clean s1Clean s2Clean s3Clean s4Clean ssClean trClean2 cleanPreKeyRep
   runTrace_ssClean_eqs)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanGhost
  (r_facts_of_fit gClean not_kyberMismatchOn_2)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanPrefix
  (extract_clean_2 extract_clean_5)
open BugInjection.Proofs.Binary.Nodes7003Common (evKgAt)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (bridgeSem patchInterpForKeygen checkEventsCompat checkKeygenCompatLegacy
   keygenCompatLegacy_of_check cliSetupMatchesRealPinned_of_keygen realSpqrMatch_bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (explainsKeygen_to_legacy not_explainsKeygen_of_legacy)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore (shiftGhost)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (shiftStep shiftTraceRel_setup)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftStep (sim_steps)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
  (checkBobBaseKeyConsistent checkBobBaseKeyConsistent_prefix explainsKeygen_of_shift
   preKeyRep_mem_of_shift stepsShiftOk_of_matchesEventsAt)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (shift_context_of_explains not_kyberMismatchOnKeygen_of_shift
   not_readCollisionKeygen_of_no_recv_steps not_readCollisionKeygen_of_recvSplits
   not_stepReadsCollision_bobStart_of_shift)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
  (noCollisionFromKg_clear noCollisionFromKg_init noCollisionFromKg_nil noCollisionFromKg_run
   noCollisionFromKg_send_of_legacy not_nextEventCollidesKeygen_prekey_start
   specHalfKeygen_of_noFull_and_noCol)
open Symbolic.BugInjection.Disproofs.Impl.KeepOpk.NodesHelper
  (not_memoCollisionOn_send_real stepsNetSafe_ssClean ssClean_clean_bool trClean2_mhOpk_at
   strictShiftSafe_and_macLenOk_cleanPreKeyRep_2 strictShiftSafe_and_macLenOk_cleanPreKeyRep_5
   not_bobStartCollidesKeygen_2 not_bobStartCollidesKeygen_5)

/-! ## 1. Coin Freshness & Fast-Trace Compatibility Certificates -/

/-- Dual-list coin freshness for `KeepOpkCli.keygenSetup` and `KeepOpkCli.traceKg`. -/
theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg := by
  decide +kernel

private theorem ko_compat :
    checkKeygenCompatLegacy keygenSetup setup (filesOf koKgFilesA) (filesOf koKgFilesB) = true := by
  rfl_kernel

private abbrev kg0 : RunEvent := evKgAt traceKg 0
private abbrev kg1 : RunEvent := evKgAt traceKg 1
private abbrev kg2 : RunEvent := evKgAt traceKg 2
private abbrev kg3 : RunEvent := evKgAt traceKg 4
private abbrev kg4 : RunEvent := evKgAt traceKg 5
private abbrev kg5 : RunEvent := evKgAt traceKg 6

private theorem traceKg_eq :
    traceKg = [.run kg0, .run kg1, .run kg2, .clear "alice", .run kg3, .run kg4, .run kg5] :=
  rfl

private def traceFast : List CliEvent :=
  let a := ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩
  let b := ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩
  [.run ⟨"alice", .init a "bundle", ev0InF, ev0CoinsF, some (0, ev0OutF)⟩,
   .run ⟨"alice", .send a, ev1InF, ev1CoinsF, some (0, ev1OutF)⟩,
   .run ⟨"bob", .recv b, ev2InF, ev2CoinsF, some (0, ev2OutF)⟩,
   .run ⟨"alice", .init a "bundle", ev3InF, ev3CoinsF, some (0, ev3OutF)⟩,
   .run ⟨"alice", .send a, ev4InF, ev4CoinsF, some (0, ev4OutF)⟩,
   .run ⟨"bob", .recv b, ev5InF, ev5CoinsF, some (0, ev5OutF)⟩]

private theorem runEvent_eq_mk {e : RunEvent} {p c i cs ex}
    (hp : e.party = p) (hc : e.cmd = c) (hi : e.input = i) (hcs : e.coins = cs) (hex : e.exit = ex) :
    e = ⟨p, c, i, cs, ex⟩ := by
  cases e; dsimp only at *; subst hp hc hi hcs hex; rfl

private theorem trace_eq_traceFast : trace = traceFast := by
  change trace0 = traceFast; rw [trace_eq_evs]
  rw [runEvent_eq_mk (e := ev 0) rfl rfl ev0In_eq ev0Coins_eq ev0Out_exit_eq,
      runEvent_eq_mk (e := ev 1) rfl rfl ev1In_eq ev1Coins_eq ev1Out_exit_eq,
      runEvent_eq_mk (e := ev 2) rfl rfl ev2In_eq ev2Coins_eq ev2Out_exit_eq,
      runEvent_eq_mk (e := ev 3) rfl rfl ev3In_eq ev3Coins_eq ev3Out_exit_eq,
      runEvent_eq_mk (e := ev 4) rfl rfl ev4In_eq ev4Coins_eq ev4Out_exit_eq,
      runEvent_eq_mk (e := ev 5) rfl rfl ev5In_eq ev5Coins_eq ev5Out_exit_eq]
  rfl

private theorem ko_events_compat_all_fast :
    (checkEventsCompat keygenSetup setup traceKg traceFast &&
     checkEventsCompat keygenSetup setup (traceKg.take 1) (traceFast.take 1) &&
     checkEventsCompat keygenSetup setup (traceKg.take 2) (traceFast.take 2) &&
     checkEventsCompat keygenSetup setup (traceKg.take 5) (traceFast.take 4) &&
     checkEventsCompat keygenSetup setup (traceKg.take 6) (traceFast.take 5)) = true := by
  rfl_kernel

private theorem ko_events_compat_all :
    checkEventsCompat keygenSetup setup traceKg trace = true ∧
    checkEventsCompat keygenSetup setup (traceKg.take 1) (trace.take 1) = true ∧
    checkEventsCompat keygenSetup setup (traceKg.take 2) (trace.take 2) = true ∧
    checkEventsCompat keygenSetup setup (traceKg.take 5) (trace.take 4) = true ∧
    checkEventsCompat keygenSetup setup (traceKg.take 6) (trace.take 5) = true := by
  have h := ko_events_compat_all_fast
  rw [← trace_eq_traceFast] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

private theorem ko_bobBk_full :
    checkBobBaseKeyConsistent keygenSetup traceKg = true := by rfl_kernel

/-! ## 2. Concrete Wire & Input Certificates for `kg1`, `kg2`, `kg4`, `kg5` -/

private theorem kg1_in_eq : kg1.input = (ev 1).input := by rw [ev1In_eq]; rfl_kernel
private theorem kg4_in_eq : kg4.input = (ev 4).input := by rw [ev4In_eq]; rfl_kernel

private theorem kg_send_lens :
    kg1.input.length ≠ 32 ∧ kg1.input.length ≠ 64 ∧
    kg4.input.length ≠ 32 ∧ kg4.input.length ≠ 64 := by decide +kernel

private theorem kg2_input_cons : kg2.input = 0x03#8 :: kg2.input.tail := by rfl_kernel
private theorem kg5_input_cons : kg5.input = 0x03#8 :: kg5.input.tail := by rfl_kernel

private theorem parse_kg2_isSome : (parsePreKeyWire kg2.input).isSome = true := by rfl_kernel
private def pKg2 : PreKeyFields := (parsePreKeyWire kg2.input).get parse_kg2_isSome
private theorem parse_kg2 : parsePreKeyWire kg2.input = some pKg2 :=
  (Option.some_get parse_kg2_isSome).symm

private theorem parse_kg5_isSome : (parsePreKeyWire kg5.input).isSome = true := by rfl_kernel
private def pKg5 : PreKeyFields := (parsePreKeyWire kg5.input).get parse_kg5_isSome
private theorem parse_kg5 : parsePreKeyWire kg5.input = some pKg5 :=
  (Option.some_get parse_kg5_isSome).symm

private def koPkAlignBool (pKg p0 : PreKeyFields) : Bool :=
  (pKg.baseKey == p0.baseKey) && (pKg.kyberCiphertext == p0.kyberCiphertext) &&
  (pKg.message == p0.message) && (pKg.version == p0.version) &&
  (pKg.identityKey == p0.identityKey) && (pKg.inner == p0.inner) &&
  (pKg.signedPreKeyId == 1#32) && (pKg.kyberPreKeyId == some 1#32) &&
  (pKg.preKeyId == some 1#32) && (p0.preKeyId == some w0.opkId)

private structure KoPkAligned (pKg p0 : PreKeyFields) : Prop where
  bk : pKg.baseKey = p0.baseKey
  ct : pKg.kyberCiphertext = p0.kyberCiphertext
  msg : pKg.message = p0.message
  ver : pKg.version = p0.version
  ik : pKg.identityKey = p0.identityKey
  inn : pKg.inner = p0.inner
  spk : pKg.signedPreKeyId = 1#32
  kpk : pKg.kyberPreKeyId = some 1#32
  opkKg : pKg.preKeyId = some 1#32
  opk0 : p0.preKeyId = some w0.opkId

private theorem koPkAligned_of_bool {pKg p0 : PreKeyFields} (h : koPkAlignBool pKg p0 = true) :
    KoPkAligned pKg p0 := by
  unfold koPkAlignBool at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

private theorem ko_pk_and_act_cert :
    (koPkAlignBool pKg2 p2 && koPkAlignBool pKg5 p5 &&
     (activeBobBaseKeyKg keygenSetup (traceKg.take 2) == some (pKg2.baseKey.take 33)).not &&
     (activeBobBaseKeyKg keygenSetup (traceKg.take 6) == some (pKg5.baseKey.take 33)).not) = true := by
  rfl_kernel

private theorem not_active_of_beq_false {k : Nat} {pKg : PreKeyFields}
    (h : (activeBobBaseKeyKg keygenSetup (traceKg.take k) == some (pKg.baseKey.take 33)).not = true) :
    ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg keygenSetup (traceKg.take k)) pKg := by
  rintro ⟨heq, _⟩; rw [heq, beq_self_eq_true] at h; cases h

private theorem traceKg_take6_recv_eq {evs₁ evs₂ : List CliEventKg} {e : RunEvent}
    (hsplit : traceKg.take 6 = evs₁ ++ .run e :: evs₂) (hcmd : ∃ peer, e.cmd = .recv peer) :
    e = kg2 := by
  have hlen : evs₁.length < 6 := by
    have h := congrArg List.length hsplit
    simp only [traceKg_eq, List.take, List.length_cons, List.length_nil, List.length_append] at h
    omega
  have hget : (traceKg.take 6)[evs₁.length]? = some (.run e) := by
    rw [hsplit, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  obtain ⟨_, hpeer⟩ := hcmd
  match hm : evs₁.length with
  | 0 | 1 | 4 | 5 =>
    rw [hm, traceKg_eq] at hget; injection hget with hrun; injection hrun with he
    subst he; cases hpeer
  | 3 => rw [hm, traceKg_eq] at hget; cases hget
  | 2 =>
    rw [hm, traceKg_eq] at hget; injection hget with hrun; injection hrun with he; exact he.symm
  | _ + 6 => omega

/-! ## 3. Top-Level `spec_half_keygen` Theorem -/

attribute [local irreducible] koKgFilesA koKgFilesB

/-- `KeepOpkCli.traceKg` admits no valid symbolic explanation or collision excuse under
`cliCompShapeKeygen` for any ELF image `elf`, interpretation, and record state permitted by
`KeygenFitsPinned keygenSetup (filesOf koKgFilesA) (filesOf koKgFilesB) elf`. -/
theorem spec_half_keygen (elf : ElfImage) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned keygenSetup (filesOf koKgFilesA) (filesOf koKgFilesB) elf)
      traceKg := by
  obtain ⟨hEcFull, hEc1, hEc2, hEc5, hEc6⟩ := ko_events_compat_all
  have hcert := ko_pk_and_act_cert; simp only [Bool.and_eq_true] at hcert
  have hA2 := koPkAligned_of_bool hcert.1.1.1
  have hA5 := koPkAligned_of_bool hcert.1.1.2
  have hNA2 := not_active_of_beq_false hcert.1.2
  have hNA5 := not_active_of_beq_false hcert.2
  refine specHalfKeygen_of_noFull_and_noCol (fun _ _ hf => hf.1) ?_ ?_
  · intro interp ⟨ks, kb⟩ ⟨_, hks, hdirA, hdirB, hc, hreal⟩
    dsimp only at hks hdirA hdirB; subst hks
    exact not_explainsKeygen_of_legacy hc hreal (hdirA ▸ hdirB ▸ keygenCompatLegacy_of_check ko_compat)
      hEcFull fun _ _ _ g ss vis hfit0 _ => not_explains_full_real hfit0.1 g ss vis
  · intro interp ⟨ks, kb⟩ ⟨hKwf, hks, hdirA, hdirB, hc, hreal⟩
    dsimp only at hKwf hks hdirA hdirB; subst hks
    have hcompat := hdirA ▸ hdirB ▸ keygenCompatLegacy_of_check ko_compat
    set interp' := patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)
    let r0 := compRecordsReal interp' w0
    let S0 := bridgeSem interp keygenSetup
    have hfit0 := cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
    have hSpqr0 := realSpqrMatch_bridgeSem interp keygenSetup
    have hf := r_facts_of_fit hfit0
    have hNe : r0.alice ≠ r0.bob := by rw [hf.alice_eq, hf.bob_eq]; decide
    have hBobBk : ∀ n, checkBobBaseKeyConsistent keygenSetup (traceKg.take n) = true := fun n =>
      checkBobBaseKeyConsistent_prefix (evs₂ := traceKg.drop n) (by simpa using ko_bobBk_full)
    rw [traceKg_eq]
    -- Event 0 (`kg0`: Alice `.init`)
    refine noCollisionFromKg_init rfl ?_
    -- Event 1 (`kg1`: Alice `.send`, `"m1"`)
    refine noCollisionFromKg_send_of_legacy (evs₁0 := trace.take 1) hc hreal hcompat hEc1 rfl
      kg_send_lens.1 kg_send_lens.2.1
      (fun interp₁ r₁ S₁ g₁ ss₁ vis₁ hfit₁ hSpqr₁ hex₁ hσ₁ =>
        not_memoCollisionOn_send_real (evs₁ := trace.take 1) (ev := ev 1) (evs₂ := trace.drop 2)
          rfl ⟨_, rfl⟩ interp₁ r₁ S₁ g₁ ss₁ vis₁ hfit₁ hSpqr₁ hex₁ (hσ₁.trans kg1_in_eq)) ?_
    -- Event 2 (`kg2`: Bob fresh PreKey `.recv`)
    refine noCollisionFromKg_run (fun g ss vis hex => ?_) ?_
    · obtain ⟨_, hp⟩ := explainsKeygen_to_legacy hc hreal hcompat hEc2 hex
      obtain ⟨cls, hv, hexClean2, hrep0_2, hm0⟩ := extract_clean_2 hfit0 hSpqr0 hp.hExp0
      have hexKg2 := explainsKeygen_of_shift hc hreal hKwf hex.1 hcompat hEc2
        (hBobBk 2) (stepsNetSafe_ssClean cls 2) hexClean2
      obtain ⟨hr2, _, _, _, _, _⟩ :=
        shift_context_of_explains hcompat (ssClean_clean_bool cls 2) (stepsNetSafe_ssClean cls 2) hexClean2
      have hstr2 := strictShiftSafe_and_macLenOk_cleanPreKeyRep_2 cls
      have hNoRead2 := not_readCollisionKeygen_of_no_recv_steps
        (interp := interp) (kemKeyGen := CryptoGames.MLKEM.kyber1024KeyPair) (ks := keygenSetup)
        (S := realOpaqueSem interp) (g := shiftGhost keygenSetup 26 18 (gClean r0 cls))
        (L₀ := 26) (Δ := 18) (ss0 := ssClean cls 2) (evsKg := traceKg.take 2)
        (fun _ hs => by
          simp only [ssClean, cleanCallSteps, List.take, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl <;> rfl)
      have hRepKg2 := preKeyRep_mem_of_shift hc hcompat hexClean2.1 hr2
        hstr2.2.1 hstr2.2.2.1 hstr2.2.2.2.1 hstr2.2.2.2.2
        (fun p0 hp0 _ => by
          rw [parse_ev2] at hp0; injection hp0 with h; subst h
          exact ⟨pKg2, parse_kg2, hA2.bk, hA2.ct, hA2.msg, hA2.ver, hA2.ik, hA2.inn, hA2.spk,
            hA2.kpk, Or.inr ⟨rfl, hA2.opkKg, hA2.opk0⟩⟩) hrep0_2
      rw [kg2_input_cons] at hRepKg2
      exact not_nextEventCollidesKeygen_prekey_start rfl kg2_input_cons (by decide)
        (kg2_input_cons ▸ parse_kg2) hNA2 hexKg2 hNoRead2 hRepKg2
        (not_bobStartCollidesKeygen_2 hc hreal hex.1 hcompat hv hexClean2 hm0
          hA2.kpk hA2.opkKg (congrArg (List.take 33) hA2.bk) hA2.ct hA2.inn)
    -- Events 3–4 (`.clear "alice"`, `kg3`: Alice `.init`)
    refine noCollisionFromKg_clear (noCollisionFromKg_init rfl ?_)
    -- Event 5 (`kg4`: Alice `.send`, `"m2"`)
    refine noCollisionFromKg_send_of_legacy (evs₁0 := trace.take 4) hc hreal hcompat hEc5 rfl
      kg_send_lens.2.2.1 kg_send_lens.2.2.2
      (fun interp₁ r₁ S₁ g₁ ss₁ vis₁ hfit₁ hSpqr₁ hex₁ hσ₁ =>
        not_memoCollisionOn_send_real (evs₁ := trace.take 4) (ev := ev 4) (evs₂ := trace.drop 5)
          rfl ⟨_, rfl⟩ interp₁ r₁ S₁ g₁ ss₁ vis₁ hfit₁ hSpqr₁ hex₁ (hσ₁.trans kg4_in_eq)) ?_
    -- Event 6 (`kg5`: Bob fresh PreKey `.recv`)
    refine noCollisionFromKg_run (fun g ss vis hex => ?_) noCollisionFromKg_nil
    obtain ⟨_, hp⟩ := explainsKeygen_to_legacy hc hreal hcompat hEc6 hex
    obtain ⟨cls, hv, hexClean5, hrep0_5, hm0, hm1⟩ := extract_clean_5 hfit0 hSpqr0 hp.hExp0
    have hexKg6 := explainsKeygen_of_shift hc hreal hKwf hex.1 hcompat hEc6
      (hBobBk 6) (stepsNetSafe_ssClean cls 5) hexClean5
    obtain ⟨hr5, _, _, _, _, _⟩ :=
      shift_context_of_explains hcompat (ssClean_clean_bool cls 5) (stepsNetSafe_ssClean cls 5) hexClean5
    have hstr2 := strictShiftSafe_and_macLenOk_cleanPreKeyRep_2 cls
    have hstr5 := strictShiftSafe_and_macLenOk_cleanPreKeyRep_5 cls
    have hNoRead5 :
        ¬ DY.Libsignal.Composed.Refinement.Keygen.ReadCollisionKeygen interp
            CryptoGames.MLKEM.kyber1024KeyPair keygenSetup (realOpaqueSem interp)
            (shiftGhost keygenSetup 26 18 (gClean r0 cls))
            ((ssClean cls 5).map (shiftStep 26 18)) (traceKg.take 6) := by
      refine not_readCollisionKeygen_of_recvSplits fun p hp _ ev' _ _ _ hevs hcmd _ _ _ => ?_
      have hp_eq : p = (ssClean cls 2, s2Clean, [s3Clean, s4Clean cls]) :=
        List.mem_singleton.mp (show p ∈ [([s0Clean, s1Clean cls], s2Clean, [s3Clean, s4Clean cls])] from hp)
      subst hp_eq
      rw [traceKg_take6_recv_eq hevs hcmd]
      have hwf5 := hexClean5.2.2.1.2.2.1
      have hsh5 := stepsShiftOk_of_matchesEventsAt hexClean5.2.2.2
      have hr2 := (sim_steps (ssClean cls 2)
        (shiftTraceRel_setup keygenSetup r0 hcompat.1 hcompat.2.1 hNe
          hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1)
        ⟨hwf5.1, hwf5.2.1, hwf5.2.2.1, hwf5.2.2.2.1, trivial⟩
        ⟨hsh5.1, hsh5.2.1, hsh5.2.2.1, hsh5.2.2.2.1, trivial⟩).2
      have htr2_eq := (runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.1
      obtain ⟨hmk_ek, hmk_ct, hmk_msg⟩ := trClean2_mhOpk_at cls
      exact not_stepReadsCollision_bobStart_of_shift hr2 parse_kg2
        (by change (DY.Libsignal.Composed.Refinement.runTrace r0 _).getMessageSentAt _ = _; rw [htr2_eq]; exact hmk_ek)
        (by change (DY.Libsignal.Composed.Refinement.runTrace r0 _).getMessageSentAt _ = _; rw [htr2_eq]; exact hmk_ct)
        (by change (DY.Libsignal.Composed.Refinement.runTrace r0 _).getMessageSentAt _ = _; rw [htr2_eq]; exact hmk_msg)
        (not_kyberMismatchOnKeygen_of_shift hc hreal hex.1 hcompat hexClean5.1
          hA2.kpk hA2.ct hstr2.1 hstr2.2.2.1 (not_kyberMismatchOn_2 p2 hfit0))
    have hRepKg5 := preKeyRep_mem_of_shift hc hcompat hexClean5.1 hr5
      hstr5.2.1 hstr5.2.2.1 hstr5.2.2.2.1 hstr5.2.2.2.2
      (fun p0 hp0 _ => by
        rw [parse_ev5] at hp0; injection hp0 with h; subst h
        exact ⟨pKg5, parse_kg5, hA5.bk, hA5.ct, hA5.msg, hA5.ver, hA5.ik, hA5.inn, hA5.spk,
          hA5.kpk, Or.inr ⟨rfl, hA5.opkKg, hA5.opk0⟩⟩) hrep0_5
    rw [kg5_input_cons] at hRepKg5
    exact not_nextEventCollidesKeygen_prekey_start rfl kg5_input_cons (by decide)
      (kg5_input_cons ▸ parse_kg5) hNA5 hexKg6 hNoRead5 hRepKg5
      (not_bobStartCollidesKeygen_5 hc hreal hex.1 hcompat hv hexClean5 hm0 hm1
        hA5.kpk hA5.opkKg (congrArg (List.take 33) hA5.bk) hA5.ct hA5.inn)

end Symbolic.BugInjection.Disproofs.Impl.KeepOpk.Nodes
