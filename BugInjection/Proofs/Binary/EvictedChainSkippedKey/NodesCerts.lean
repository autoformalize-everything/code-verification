/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Lean
meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Framework.KeygenShape
public import BugInjection.Mutants.Synthetic.Bug08.Witness
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Files
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeParse
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagData
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealData
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
import BugInjection.Mutants.Synthetic.Bug08.NonVacuity
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoStateSafe
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag

/-!
# Ground Kernel Certificates for `EvictedChainSkippedKey` (`keygen` Migration)
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesCerts

open scoped LibsignalBinary.Proofs.Common.RflKernel
open CryptoVerification.SignalSession (filesOf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire wirePrekeyTag)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg CliEventKg CoinsFreshKeygen KeygenSetup KeygenSetupWF
   activeBobBaseKeyKg keygenLrKyberSeed keygenSpkSec)
open Symbolic.BugInjection (hexBytes)
open Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli
  (keygenSetup setup trace traceKg)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Files (evKgFilesA evKgFilesB)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse
  (ev hexBytes_ofList hexDigit trace_eq_evs)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData (dagOp dagSize)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData (dagBytesReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoStateSafe (endsWith0100)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (suffix_drop_eq)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy checkEventsCompat checkEventsCompatAt checkEventsCompatAt_split
   checkKeygenCompatLegacy keygenCompatLegacy_of_check)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
  (checkBobBaseKeyConsistent checkBobBaseKeyConsistent_prefix)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo (shiftExtraLeavesKg)

/-! ## 1. Witness Non-Vacuity & Setup Compatibility -/

theorem keygenSetupWF_ev : KeygenSetupWF keygenSetup :=
  BugInjection.Mutants.Synthetic.Bug08.NonVacuity.nonvacuous.1

theorem coinsFresh_keygen : CoinsFreshKeygen keygenSetup traceKg :=
  BugInjection.Mutants.Synthetic.Bug08.NonVacuity.nonvacuous.2.1

private theorem ev_compat_check :
    checkKeygenCompatLegacy keygenSetup setup (filesOf evKgFilesA) (filesOf evKgFilesB) = true := by
  rfl_kernel

theorem ev_keygenCompat :
    KeygenCompatLegacy keygenSetup setup (filesOf evKgFilesA) (filesOf evKgFilesB) :=
  keygenCompatLegacy_of_check ev_compat_check

/-! ## 2. Indexed `evKg` Accessors & Fast Legacy `trace` Rewrite -/

@[expose] def evKg (k : Nat) : RunEvent :=
  match traceKg[k]? with
  | some (.run e) => e
  | _ => { party := "", cmd := .init ⟨"", 0⟩ "", input := [], coins := [], exit := none }

theorem traceKg_eq_evKg :
    traceKg = [
      .run (evKg 0), .run (evKg 1), .run (evKg 2), .run (evKg 3), .run (evKg 4),
      .run (evKg 5), .run (evKg 6), .run (evKg 7), .run (evKg 8), .run (evKg 9),
      .run (evKg 10), .run (evKg 11), .run (evKg 12), .run (evKg 13), .run (evKg 14),
      .run (evKg 15), .run (evKg 16), .run (evKg 17), .run (evKg 18), .run (evKg 19),
      .run (evKg 20), .run (evKg 21), .run (evKg 22), .run (evKg 23), .run (evKg 24)
    ] := rfl

theorem traceKg_length : traceKg.length = 25 := rfl

theorem traceKg_getElem?_eq_evKg {k : Nat} (hk : k < 25) :
    traceKg[k]? = some (.run (evKg k)) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12
  | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 => rfl
  | n + 25 => omega

theorem traceKg_take_succ {k : Nat} (hk : k < 25) :
    traceKg.take (k + 1) = traceKg.take k ++ [.run (evKg k)] := by
  rw [List.take_add_one, traceKg_getElem?_eq_evKg hk]; rfl

theorem traceKg_take_25 : traceKg.take 25 = traceKg :=
  List.take_of_length_le (by rw [traceKg_length])

theorem traceKg_split_idx {δ evs₂ : List CliEventKg} {evCur : RunEvent}
    (h : traceKg = δ ++ .run evCur :: evs₂) :
    δ.length < 25 ∧ δ = traceKg.take δ.length ∧ evCur = evKg δ.length := by
  have hlen : δ.length < 25 := by
    have := congrArg List.length h
    rw [traceKg_length, List.length_append, List.length_cons] at this; omega
  have htake : δ = traceKg.take δ.length := by
    have ht := congrArg (List.take δ.length) h; rw [List.take_left] at ht; exact ht.symm
  have hget : traceKg[δ.length]? = some (.run evCur) := by
    rw [h, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  rw [traceKg_getElem?_eq_evKg hlen] at hget
  injection hget with hrun; injection hrun with hev
  exact ⟨hlen, htake, hev.symm⟩

section FastHexTrace
attribute [local irreducible] Symbolic.BugInjection.hexBytes

local elab "ev_exit_str" k:term : term => do
  let e ← Lean.Elab.Term.elabTerm (← `(RunEvent.exit (ev $k))) none
  let someVal ← Lean.Meta.whnf e
  let prodVal ← Lean.Meta.whnf someVal.getAppArgs[1]!
  let sndVal ← Lean.Meta.whnf prodVal.getAppArgs[3]!
  Lean.Meta.whnf sndVal.getAppArgs[0]!

local elab "ev_exit_chars" k:term : term => do
  let e ← Lean.Elab.Term.elabTerm (← `(RunEvent.exit (ev $k))) none
  let someVal ← Lean.Meta.whnf e
  let prodVal ← Lean.Meta.whnf someVal.getAppArgs[1]!
  let sndVal ← Lean.Meta.whnf prodVal.getAppArgs[3]!
  let sLit ← Lean.Meta.whnf sndVal.getAppArgs[0]!
  match sLit with
  | .lit (.strVal s) => return Lean.toExpr s.toList
  | _ => throwError "not strVal: {sLit}"

local macro "mk_ev_fast" k:term : term =>
  `({ party := (ev $k).party, cmd := (ev $k).cmd
      input := hexBytes.go hexDigit (nfe_chars_of_hex (ev $k).input)
      coins := hexBytes.go hexDigit (nfe_chars_of_hex (ev $k).coins)
      exit := some (0, hexBytes.go hexDigit (ev_exit_chars $k)) : RunEvent })

local macro "prove_ev_fast" k:term : tactic =>
  `(tactic| (
    change ev $k = mk_ev_fast $k
    have hin : (ev $k).input = hexBytes.go hexDigit (nfe_chars_of_hex (ev $k).input) :=
      (show (ev $k).input = hexBytes (String.ofList (nfe_chars_of_hex (ev $k).input)) from rfl).trans
        (hexBytes_ofList _)
    have hco : (ev $k).coins = hexBytes.go hexDigit (nfe_chars_of_hex (ev $k).coins) :=
      (show (ev $k).coins = hexBytes (String.ofList (nfe_chars_of_hex (ev $k).coins)) from rfl).trans
        (hexBytes_ofList _)
    have hex : (ev $k).exit = some (0, hexBytes.go hexDigit (ev_exit_chars $k)) := by
      have h1 : (ev $k).exit = some (0, hexBytes (ev_exit_str $k)) := rfl
      have h2 : (ev_exit_str $k) = String.ofList (ev_exit_chars $k) := rfl
      rw [h1, h2, hexBytes_ofList]
    cases h : ev $k with
    | mk p c inp co ex =>
      rw [h] at hin hco hex; dsimp only at hin hco hex; rw [hin, hco, hex]))

local macro "def_ev_fast" d:ident t:ident k:num : command => `(
  private def $d : RunEvent := mk_ev_fast $k
  private theorem $t : ev $k = $d := by unfold $d; prove_ev_fast $k)

def_ev_fast evFast0  ev0_eq_fast  0
def_ev_fast evFast1  ev1_eq_fast  1
def_ev_fast evFast2  ev2_eq_fast  2
def_ev_fast evFast3  ev3_eq_fast  3
def_ev_fast evFast4  ev4_eq_fast  4
def_ev_fast evFast5  ev5_eq_fast  5
def_ev_fast evFast6  ev6_eq_fast  6
def_ev_fast evFast7  ev7_eq_fast  7
def_ev_fast evFast8  ev8_eq_fast  8
def_ev_fast evFast9  ev9_eq_fast  9
def_ev_fast evFast10 ev10_eq_fast 10
def_ev_fast evFast11 ev11_eq_fast 11
def_ev_fast evFast12 ev12_eq_fast 12
def_ev_fast evFast13 ev13_eq_fast 13
def_ev_fast evFast14 ev14_eq_fast 14
def_ev_fast evFast15 ev15_eq_fast 15
def_ev_fast evFast16 ev16_eq_fast 16
def_ev_fast evFast17 ev17_eq_fast 17
def_ev_fast evFast18 ev18_eq_fast 18
def_ev_fast evFast19 ev19_eq_fast 19
def_ev_fast evFast20 ev20_eq_fast 20
def_ev_fast evFast21 ev21_eq_fast 21
def_ev_fast evFast22 ev22_eq_fast 22
def_ev_fast evFast23 ev23_eq_fast 23
def_ev_fast evFast24 ev24_eq_fast 24

private def evFast : Nat → RunEvent
  | 0 => evFast0 | 1 => evFast1 | 2 => evFast2 | 3 => evFast3 | 4 => evFast4
  | 5 => evFast5 | 6 => evFast6 | 7 => evFast7 | 8 => evFast8 | 9 => evFast9
  | 10 => evFast10 | 11 => evFast11 | 12 => evFast12 | 13 => evFast13 | 14 => evFast14
  | 15 => evFast15 | 16 => evFast16 | 17 => evFast17 | 18 => evFast18 | 19 => evFast19
  | 20 => evFast20 | 21 => evFast21 | 22 => evFast22 | 23 => evFast23 | 24 => evFast24
  | _ => { party := "", cmd := .init ⟨"", 0⟩ "", input := [], coins := [], exit := none }

private theorem ev_eq_evFast {k : Nat} (hk : k < 25) : ev k = evFast k := by
  match k with
  | 0 => exact ev0_eq_fast   | 1 => exact ev1_eq_fast   | 2 => exact ev2_eq_fast
  | 3 => exact ev3_eq_fast   | 4 => exact ev4_eq_fast   | 5 => exact ev5_eq_fast
  | 6 => exact ev6_eq_fast   | 7 => exact ev7_eq_fast   | 8 => exact ev8_eq_fast
  | 9 => exact ev9_eq_fast   | 10 => exact ev10_eq_fast | 11 => exact ev11_eq_fast
  | 12 => exact ev12_eq_fast | 13 => exact ev13_eq_fast | 14 => exact ev14_eq_fast
  | 15 => exact ev15_eq_fast | 16 => exact ev16_eq_fast | 17 => exact ev17_eq_fast
  | 18 => exact ev18_eq_fast | 19 => exact ev19_eq_fast | 20 => exact ev20_eq_fast
  | 21 => exact ev21_eq_fast | 22 => exact ev22_eq_fast | 23 => exact ev23_eq_fast
  | 24 => exact ev24_eq_fast | _ + 25 => omega

private def traceFast : List CliEvent := (List.range 25).map fun k => .run (evFast k)

private theorem trace_eq_traceFast : trace = traceFast := by
  change Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse.cliTrace = traceFast
  rw [trace_eq_evs]
  change (List.range 25).map (fun k => CliEvent.run (ev k)) =
    (List.range 25).map (fun k => CliEvent.run (evFast k))
  exact List.map_congr_left fun k hk => congrArg CliEvent.run (ev_eq_evFast (List.mem_range.mp hk))

private theorem ev_events_compat_fast :
    checkEventsCompat keygenSetup setup traceKg traceFast = true := by
  rfl_kernel

theorem ev_events_compat :
    checkEventsCompat keygenSetup setup traceKg trace = true := by
  rw [trace_eq_traceFast]; exact ev_events_compat_fast

private theorem ev_bobBk_consistent_check :
    checkBobBaseKeyConsistent keygenSetup traceKg = true := by
  rfl_kernel

theorem ev_bobBk_take (k : Nat) :
    checkBobBaseKeyConsistent keygenSetup (traceKg.take k) = true := by
  have h := ev_bobBk_consistent_check
  rw [← List.take_append_drop k traceKg] at h
  exact checkBobBaseKeyConsistent_prefix h

private theorem checkEventsCompatAt_len_eq_of_no_clear (ks : KeygenSetup) :
    ∀ {idsKg ids0} {evsKg : List CliEventKg} {evs0 : List CliEvent},
      (∀ e ∈ evsKg, ∀ p, e ≠ .clear p) →
      checkEventsCompatAt ks setup idsKg ids0 evsKg evs0 = true →
      evsKg.length = evs0.length
  | _, _, [], [], _, _ => rfl
  | _, _, .clear p :: _, _, hnc, _ => absurd rfl (hnc (.clear p) List.mem_cons_self p)
  | _, _, .env _ :: restKg, .env _ :: rest0, hnc, h
  | _, _, .run _ :: restKg, .run _ :: rest0, hnc, h => by
    simp only [checkEventsCompatAt, Bool.and_eq_true] at h
    exact congrArg Nat.succ (checkEventsCompatAt_len_eq_of_no_clear ks
      (fun e he => hnc e (List.mem_cons_of_mem _ he)) h.2)
  | _, _, [], _ :: _, _, h | _, _, .env _ :: _, [], _, h | _, _, .env _ :: _, .run _ :: _, _, h
  | _, _, .run _ :: _, [], _, h | _, _, .run _ :: _, .env _ :: _, _, h => by
    simp [checkEventsCompatAt] at h

private theorem traceKg_no_clear : ∀ e ∈ traceKg, ∀ p, e ≠ .clear p := by
  intro e he p
  have hmem : e ∈ (List.range 25).map (fun k => CliEventKg.run (evKg k)) := he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem
  intro h; cases h

theorem ev_events_compat_take {k : Nat} (hk : k ≤ 25) :
    checkEventsCompat keygenSetup setup (traceKg.take k) (trace.take k) = true := by
  have hfull := ev_events_compat
  rw [← List.take_append_drop k traceKg] at hfull
  obtain ⟨evs₁0, tail0, _, _, hsplit, hpre, _⟩ :=
    checkEventsCompatAt_split keygenSetup setup (traceKg.take k) (traceKg.drop k) trace none none hfull
  have hlen : (traceKg.take k).length = evs₁0.length :=
    checkEventsCompatAt_len_eq_of_no_clear keygenSetup
      (fun e he => traceKg_no_clear e (List.mem_of_mem_take he)) hpre
  have hk_eq : evs₁0.length = k := by rw [← hlen, List.length_take, traceKg_length]; omega
  rwa [show evs₁0 = trace.take k by rw [hsplit, ← hk_eq, List.take_left]] at hpre

/-! ## 3. Per-Call `evKg` Wire, Command, PreKey, and Whisper Facts -/

private theorem head?_eq_some_cons {α : Type} {xs : List α} {a : α} (h : xs.head? = some a) :
    ∃ tl, xs = a :: tl := by
  cases xs with
  | nil => cases h
  | cons x tl => simp only [List.head?_cons, Option.some.injEq] at h; exact ⟨tl, h ▸ rfl⟩

private theorem evKg3_prekey_check :
    (match parsePreKeyWire (evKg 3).input, parsePreKeyWire (evFast 3).input with
     | some pKg, some p0 =>
       ((evKg 3).input.head? == some wirePrekeyTag) && (pKg.baseKey == p0.baseKey) &&
       (pKg.kyberCiphertext == p0.kyberCiphertext) && (pKg.message == p0.message) &&
       (pKg.version == p0.version) && (pKg.version == 4) && (pKg.identityKey == p0.identityKey) &&
       (pKg.inner == p0.inner) && (pKg.signedPreKeyId == 1#32) &&
       (pKg.kyberPreKeyId == some 1#32) && (pKg.preKeyId == none) && (p0.preKeyId == none) &&
       (activeBobBaseKeyKg keygenSetup (traceKg.take 3) == none)
     | _, _ => false) = true := by
  rfl_kernel

theorem evKg3_prekey_facts :
    (evKg 3).cmd = .recv keygenSetup.aliceAddr ∧
    ∃ body pKg p0,
      (evKg 3).input = wirePrekeyTag :: body ∧ parsePreKeyWire (evKg 3).input = some pKg ∧
      parsePreKeyWire (ev 3).input = some p0 ∧ pKg.baseKey = p0.baseKey ∧
      pKg.kyberCiphertext = p0.kyberCiphertext ∧ pKg.message = p0.message ∧
      pKg.version = p0.version ∧ pKg.version = 4 ∧ pKg.identityKey = p0.identityKey ∧
      pKg.inner = p0.inner ∧ pKg.signedPreKeyId = 1#32 ∧ pKg.kyberPreKeyId = some 1#32 ∧
      pKg.preKeyId = none ∧ p0.preKeyId = none ∧
      ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg keygenSetup (traceKg.take 3)) pKg := by
  have h := evKg3_prekey_check
  cases hpKg : parsePreKeyWire (evKg 3).input with
  | none => rw [hpKg] at h; cases h
  | some pKg =>
    cases hp0 : parsePreKeyWire (evFast 3).input with
    | none => rw [hpKg, hp0] at h; cases h
    | some p0 =>
      rw [hpKg, hp0] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhead, hbk⟩, hct⟩, hmsg⟩, hver⟩, hv4⟩, hik⟩, hinner⟩, hspk⟩, hkpk⟩,
        hpkKg⟩, hpk0⟩, hact⟩ := h
      obtain ⟨body, hin⟩ := head?_eq_some_cons hhead
      exact ⟨rfl, body, pKg, p0, hin, rfl, (ev_eq_evFast (k := 3) (by decide)).symm ▸ hp0,
        hbk, hct, hmsg, hver, hv4, hik, hinner, hspk, hkpk, hpkKg, hpk0,
        fun hAct => by rw [hact] at hAct; cases hAct.1⟩

private theorem evKg24_prekey_check :
    (match parsePreKeyWire (evKg 24).input, parsePreKeyWire (evFast 24).input with
     | some pKg, some p0 =>
       ((evKg 24).input.head? == some wirePrekeyTag) && (pKg.message == p0.message) &&
       (pKg.version == 4) &&
       (activeBobBaseKeyKg keygenSetup (traceKg.take 24) == some (pKg.baseKey.take 33))
     | _, _ => false) = true := by
  rfl_kernel

theorem evKg24_prekey_facts :
    (evKg 24).cmd = .recv keygenSetup.aliceAddr ∧
    ∃ body pKg p0,
      (evKg 24).input = wirePrekeyTag :: body ∧ parsePreKeyWire (evKg 24).input = some pKg ∧
      parsePreKeyWire (ev 24).input = some p0 ∧ pKg.message = p0.message ∧
      ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg keygenSetup (traceKg.take 24)) pKg := by
  have h := evKg24_prekey_check
  cases hpKg : parsePreKeyWire (evKg 24).input with
  | none => rw [hpKg] at h; cases h
  | some pKg =>
    cases hp0 : parsePreKeyWire (evFast 24).input with
    | none => rw [hpKg, hp0] at h; cases h
    | some p0 =>
      rw [hpKg, hp0] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨hhead, hmsg⟩, hv4⟩, hact⟩ := h
      obtain ⟨body, hin⟩ := head?_eq_some_cons hhead
      exact ⟨rfl, body, pKg, p0, hin, rfl, (ev_eq_evFast (k := 24) (by decide)).symm ▸ hp0, hmsg, hact, hv4⟩

private theorem evKg_whisper_inputs_check :
    ((List.range 10).all fun h =>
      let k := 5 + 2 * h
      (match (evKg k).cmd with | .recv _ => true | _ => false) &&
      ((evKg k).input == (evFast k).input) &&
      ((evKg k).input.head? == some wireWhisperTag)) = true := by
  rfl_kernel

theorem evKg_whisper_facts {h : Nat} (hh : h < 10) :
    (∃ peer, (evKg (5 + 2 * h)).cmd = .recv peer) ∧
    (evKg (5 + 2 * h)).input = (ev (5 + 2 * h)).input ∧
    ∃ body,
      (evKg (5 + 2 * h)).input = wireWhisperTag :: body ∧
      parsePreKeyWire (wireWhisperTag :: body) = none := by
  have hc := List.all_eq_true.mp evKg_whisper_inputs_check h (List.mem_range.mpr hh)
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hcmd_b, hin⟩, hhead⟩ := hc
  have hcmd : ∃ peer, (evKg (5 + 2 * h)).cmd = .recv peer := by
    cases hco : (evKg (5 + 2 * h)).cmd with
    | recv peer => exact ⟨peer, rfl⟩
    | _ => rw [hco] at hcmd_b; cases hcmd_b
  obtain ⟨body, hcons⟩ := head?_eq_some_cons hhead
  have hne : wireWhisperTag ≠ wirePrekeyTag := by decide
  exact ⟨hcmd, hin.trans (congrArg RunEvent.input (ev_eq_evFast (by omega))).symm,
    body, hcons, by unfold parsePreKeyWire; simp [hne]⟩

@[expose] def sendCallIndices : List Nat := [1, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22]

private theorem evKg_send_inputs_check :
    (sendCallIndices.all fun k =>
      decide (k < 25) &&
      (match (evKg k).cmd, (evFast k).cmd with
       | .send p1, .send p2 => p1.name == p2.name && p1.device == p2.device
       | _, _ => false) &&
      ((evKg k).input == (evFast k).input) &&
      ((evKg k).input.length != 32) &&
      ((evKg k).input.length != 64)) = true := by
  rfl_kernel

theorem evKg_send_facts {k : Nat} (hk : k ∈ sendCallIndices) :
    (∃ peer, (evKg k).cmd = .send peer ∧ (ev k).cmd = .send peer) ∧
    (evKg k).input = (ev k).input ∧
    (evKg k).input.length ≠ 32 ∧ (evKg k).input.length ≠ 64 := by
  have hc := List.all_eq_true.mp evKg_send_inputs_check k hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨⟨hlt, hcmd_b⟩, hin⟩, h32⟩, h64⟩ := hc
  have hev := ev_eq_evFast hlt
  have hcmd : ∃ peer, (evKg k).cmd = .send peer ∧ (ev k).cmd = .send peer := by
    cases hc1 : (evKg k).cmd with
    | send p1 =>
      cases hc2 : (evFast k).cmd with
      | send p2 =>
        rw [hc1, hc2] at hcmd_b; rcases p1 with ⟨u1, d1⟩; rcases p2 with ⟨u2, d2⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hcmd_b
        rcases hcmd_b with ⟨rfl, rfl⟩
        exact ⟨⟨u1, d1⟩, rfl, (congrArg RunEvent.cmd hev).trans hc2⟩
      | _ => rw [hc1, hc2] at hcmd_b; cases hcmd_b
    | _ => rw [hc1] at hcmd_b; cases hcmd_b
  exact ⟨hcmd, hin.trans (congrArg RunEvent.input hev).symm, h32, h64⟩

theorem evKg0_init : ∃ peer dir, (evKg 0).cmd = .init peer dir := ⟨_, _, rfl⟩

end FastHexTrace

/-! ## 4. Extra-Setup Leaf vs 6720-Node DAG Disjointness Certificates -/

@[expose] def isSuffixBool (sfx xs : HwBytes) : Bool :=
  decide (sfx.length ≤ xs.length) && (xs.drop (xs.length - sfx.length) == sfx)

private theorem not_isSuffix_of_bool_false {sfx xs : HwBytes} (h : isSuffixBool sfx xs = false) :
    ¬ List.IsSuffix sfx xs := fun hsub => by
  obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
  unfold isSuffixBool at h
  rw [decide_eq_true hlen, Bool.true_and, beq_eq_false_iff_ne] at h
  exact h hdrop

private def withForcedExtraLeaves {α : Type} (f : List (Nat × Nat × HwBytes) → α) : α :=
  forceListBV8 keygenSetup.coinsA fun cA => forceListBV8 keygenSetup.coinsB fun cB =>
  forceListBV8 (keygenLrKyberSeed cB) fun l0 => forceListBV8 (keygenSpkSec cA) fun l1 =>
  forceListBV8 (keygenLrKyberSeed cA) fun l2 => f [(16, 64, l0), (22, 32, l1), (28, 64, l2)]

private theorem withForcedExtraLeaves_eq {α : Type} (f : List (Nat × Nat × HwBytes) → α) :
    withForcedExtraLeaves f = f (shiftExtraLeavesKg keygenSetup false) := by
  unfold withForcedExtraLeaves shiftExtraLeavesKg
  simp only [forceListBV8_eq, Bool.false_eq_true, ↓reduceIte]

private def checkExtraSelf (ex : List (Nat × Nat × HwBytes)) : Bool :=
  (ex.all fun e => decide (8 ≤ e.2.2.length) && !endsWith0100 e.2.2) &&
  (ex.all fun e₁ => ex.all fun e₂ =>
    (decide (e₁.1 = e₂.1) && decide (e₁.2.1 = e₂.2.1) && (e₁.2.2 == e₂.2.2)) ||
      !isSuffixBool e₂.2.2 e₁.2.2)

private theorem ev_extra_self_check : withForcedExtraLeaves checkExtraSelf = true := by rfl_kernel

private theorem not_suffix_0100_of_endsWith0100_false {bs : HwBytes}
    (h : endsWith0100 bs = false) : ¬ ([0x01#8, 0x00#8] <:+ bs) := by
  rintro ⟨pfx, heq⟩
  have h2 : 2 ≤ bs.length := by rw [← heq, List.length_append]; simp
  have hd : bs.drop (bs.length - 2) = [0x01#8, 0x00#8] := by
    rw [← heq, show (pfx ++ [0x01#8, 0x00#8]).length - 2 = pfx.length by rw [List.length_append]; simp,
      List.drop_append, List.drop_eq_nil_of_le (Nat.le_refl _), List.nil_append, Nat.sub_self, List.drop_zero]
  unfold endsWith0100 at h; simp [h2, hd] at h

theorem ev_extraLeaves_self_ok :
    (∀ e ∈ shiftExtraLeavesKg keygenSetup false,
      8 ≤ e.2.2.length ∧ ¬ ([0x01#8, 0x00#8] <:+ e.2.2)) ∧
    (∀ e₁ ∈ shiftExtraLeavesKg keygenSetup false,
     ∀ e₂ ∈ shiftExtraLeavesKg keygenSetup false,
      List.IsSuffix e₂.2.2 e₁.2.2 → e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1 ∧ e₁.2.2 = e₂.2.2) := by
  have h := ev_extra_self_check; rw [withForcedExtraLeaves_eq] at h
  unfold checkExtraSelf at h; simp only [Bool.and_eq_true] at h
  refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hsuf => ?_⟩
  · have h1 := List.all_eq_true.mp h.1 e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
    exact ⟨h1.1, not_suffix_0100_of_endsWith0100_false h1.2⟩
  · have h2 := List.all_eq_true.mp (List.all_eq_true.mp h.2 e₁ he₁) e₂ he₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at h2
    rcases h2 with ⟨⟨h1, h2⟩, h3⟩ | hns
    · exact ⟨h1, h2, h3⟩
    · exact absurd hsuf (not_isSuffix_of_bool_false hns)

private def checkDagExtraSlice (start count : Nat) (ex : List (Nat × Nat × HwBytes)) : Bool :=
  (List.range count).all fun i =>
    let id := start + i
    ex.all fun e => (e.2.2 != dagBytesReal id) && (!(dagOp id).isAI || !isSuffixBool e.2.2 (dagBytesReal id))

private theorem ev_dag_extra_0 : withForcedExtraLeaves (checkDagExtraSlice 0 1680) = true := by rfl_kernel
private theorem ev_dag_extra_1 : withForcedExtraLeaves (checkDagExtraSlice 1680 1680) = true := by rfl_kernel
private theorem ev_dag_extra_2 : withForcedExtraLeaves (checkDagExtraSlice 3360 1680) = true := by rfl_kernel
private theorem ev_dag_extra_3 : withForcedExtraLeaves (checkDagExtraSlice 5040 1680) = true := by rfl_kernel

private theorem dag_slice_at {start count id : Nat}
    (hchk : withForcedExtraLeaves (checkDagExtraSlice start count) = true)
    (hlo : start ≤ id) (hhi : id < start + count) :
    (shiftExtraLeavesKg keygenSetup false).all (fun e =>
      (e.2.2 != dagBytesReal id) &&
        (!(dagOp id).isAI || !isSuffixBool e.2.2 (dagBytesReal id))) = true := by
  rw [withForcedExtraLeaves_eq] at hchk
  have h := List.all_eq_true.mp hchk (id - start) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le hlo] using h

theorem ev_extraLeaves_dag_disjoint {id : Nat} (hid : id < dagSize) :
    ∀ e ∈ shiftExtraLeavesKg keygenSetup false,
      e.2.2 ≠ dagBytesReal id ∧
      ((dagOp id).isAI = true → ¬ List.IsSuffix e.2.2 (dagBytesReal id)) := by
  have hsz : dagSize = 6720 := rfl
  have hall :=
    if c1 : id < 1680 then dag_slice_at ev_dag_extra_0 (Nat.zero_le _) c1
    else if c2 : id < 3360 then dag_slice_at ev_dag_extra_1 (by omega) c2
    else if c3 : id < 5040 then dag_slice_at ev_dag_extra_2 (by omega) c3
    else dag_slice_at ev_dag_extra_3 (by omega) (by omega)
  intro e he
  have hchk := List.all_eq_true.mp hall e he
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, Bool.not_eq_true'] at hchk
  exact ⟨hchk.1, fun hai => hchk.2.elim (fun hna => by rw [hai] at hna; cases hna) not_isSuffix_of_bool_false⟩

/-! ## 5. DH Ratchet Timestamps List -/

/-- All 16 DH private-key timestamps appearing in handshake + 10 ping-pong half-rounds. -/
@[expose] def allDhTs : List Nat :=
  [0, 5, 10, 22, 24, 45, 62, 76, 90, 104, 118, 132, 146, 160, 174, 188]

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesCerts
