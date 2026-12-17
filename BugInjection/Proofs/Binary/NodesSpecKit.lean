/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Binary.NodesCommon
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag

/-!
# Shared `Nodes.lean` Specification-Half Combinators (`NodesSpecKit.lean`)

Factors repeated `spec_half_keygen` glue across `BugInjection/Proofs/Binary/*/Nodes.lean`:
`specHalfKeygen_of_compat_and_noCol`, computable PreKey alignment/freshness/promotion checkers,
step/read-collision helpers, single-ghost send memo helper, and `ShiftLiftNoOrd` wrappers.
-/

public section

set_option autoImplicit false

namespace BugInjection.Proofs.Binary.NodesSpecKit

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Address Inputs Outcome)
open DY (Bytes)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire wirePrekeyTag)
open DY.Libsignal.TripleRatchet (TRSignalMsg parseTrSignalMsg)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn Explains Ghost MemoCollisionOn OpaqueSymbolSemantics
   PreKeyRep ProtocolSetup RecvCollisionOn Step VisEntry assumedInjective bobTrials gamma gamma'
   honestSaltsOf node plaintextTerms prefixTerms randTerm runTrace storedRatchetKeys storedStates
   trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg CliEventKg ExplainsKeygen ExternContractsHoldKeygen KeygenBoot
   KeygenPublicMatches KeygenSetup KeygenSetupWF NextEventCollidesKeygen ReadCollisionKeygen
   RealPrimsMatchKg StepReadsCollisionOnKeygen activeBobBaseKeyKg honestSaltsOfKeygen
   keygenLrKyberSeed realOpaqueSem runTraceN)
open Symbolic.BugInjection
  (KeygenFitsPinned KeygenWitnessRec PQXDHSpqrSetup cliCompShapeKeygen)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned compRecordsReal)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma'_randTerm_nz)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (trStateProxyRoots)
open BugInjection.Proofs.Binary.NodesCommon (checkEventsCompatAt_prefix_noClear)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore (shiftGhost shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace (shiftStep shiftVisEntry)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (IsCleanShiftStep MacLenOk StepsNetSafe)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftExplain
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint shiftExtraLeavesKg)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd

noncomputable abbrev patchedInterp (interp : ExternInterpretation) (w : PQXDHSpqrSetup)
    (ks : KeygenSetup) : ExternInterpretation :=
  patchInterpForKeygen interp w (keygenLrKyberSeed ks.coinsB)

noncomputable abbrev patchedRec (interp : ExternInterpretation) (w : PQXDHSpqrSetup)
    (ks : KeygenSetup) : ProtocolSetup :=
  compRecordsReal (patchedInterp interp w ks) w

theorem eq_cons_tail_of_head? {α : Type} {xs : List α} {a : α}
    (h : xs.head? = some a) : xs = a :: xs.tail := by
  cases xs with
  | nil => cases h
  | cons x tl => injection h with hx; subst hx; rfl

theorem runEvent_eta (e : RunEvent) :
    e = RunEvent.mk e.party e.cmd e.input e.coins e.exit := rfl

@[expose] def getRunEv (evs : List CliEventKg) (i : Nat) : RunEvent :=
  match evs[i]? with
  | some (.run e) => e
  | _ => { party := "", cmd := .recv ⟨"", 0⟩, input := [], coins := [], exit := none }

theorem stepsNetSafe_of_noNetBool {ss : List Step}
    (h : ss.all (fun | .network _ => false | _ => true) = true) :
    StepsNetSafe ss := by
  intro s hs msg hm
  have h1 := List.all_eq_true.mp h s hs
  rw [hm] at h1
  cases h1

theorem noRecvSteps_of_bool {ss : List Step}
    (h : ss.all (fun s => !isRecvReadStep s) = true) :
    ∀ s ∈ ss, isRecvReadStep s = false := by
  intro s hs
  have h1 := List.all_eq_true.mp h s hs
  cases h2 : isRecvReadStep s <;> simp [h2] at h1 ⊢

theorem not_readCollisionKeygen_of_noRecvBool
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {L₀ Δ : Nat} {ss0 : List Step} {evsKg : List CliEventKg}
    (h : ss0.all (fun s => !isRecvReadStep s) = true) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g (ss0.map (shiftStep L₀ Δ)) evsKg :=
  not_readCollisionKeygen_of_no_recv_steps (noRecvSteps_of_bool h)

@[expose] def isRecvEvKg : CliEventKg → Bool
  | .run r => match r.cmd with | .recv _ => true | _ => false
  | _ => false

theorem not_readCollisionKeygen_of_recvSplit_singleton
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {L₀ Δ : Nat} {ss0 ss₁0 ss₂0 : List Step} {m0 : Step}
    {evsKg : List CliEventKg} {target : RunEvent}
    (hsplit : recvSplits ss0 = [(ss₁0, m0, ss₂0)])
    (hfilt : evsKg.filter isRecvEvKg = [.run target])
    (hstep : ∀ vis₁N,
      ¬ StepReadsCollisionOnKeygen interp kemKeyGen ks S g
          (runTraceN ks (ss₁0.map (shiftStep L₀ Δ))) vis₁N
          (honestSaltsOfKeygen ks (ss₁0.map (shiftStep L₀ Δ)))
          target.input (shiftStep L₀ Δ m0)) :
    ¬ ReadCollisionKeygen interp kemKeyGen ks S g (ss0.map (shiftStep L₀ Δ)) evsKg :=
  not_readCollisionKeygen_of_recvSplits fun p hp _ ev _ vis₁N _ hevs hcmd _ _ _ => by
    rw [hsplit, List.mem_singleton] at hp
    subst hp
    have hmem : CliEventKg.run ev ∈ evsKg.filter isRecvEvKg := by
      rw [List.mem_filter]
      refine ⟨hevs ▸ List.mem_append_right _ (List.mem_cons_self ..), ?_⟩
      obtain ⟨peer, hpeer⟩ := hcmd
      simp [isRecvEvKg, hpeer]
    rw [hfilt, List.mem_singleton] at hmem
    cases CliEventKg.run.inj hmem
    exact hstep vis₁N

theorem specHalfKeygen_of_compat_and_noCol {elf : ElfImage}
    {ks : KeygenSetup} {w : PQXDHSpqrSetup} {dirA dirB : DirectorySnapshot}
    {evsKg : List CliEventKg} {evs0 : List CliEvent}
    (hcompat0 : KeygenCompatLegacy ks w dirA dirB)
    (hevCompat : checkEventsCompat ks w evsKg evs0 = true)
    (hNoFull0 : ∀ interp' r0 S,
      CliSetupMatchesRealPinned w (interp', realCliHooks) r0 →
      RealSpqrSemantics S →
      ∀ g0 ss0 vis0, ¬ Explains interp' r0 S g0 ss0 vis0 evs0)
    (hNoCol : ∀ interp {Rel : Inputs → Option Outcome → Prop} (kb : KeygenBoot Rel ks),
      KeygenSetupWF ks → ExternContractsHoldKeygen interp → RealPrimsMatchKg interp →
      KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB →
      (∀ g ss vis, ¬ ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
        (realOpaqueSem interp) g ss vis evsKg) →
      NoCollisionFromKg interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
        (realOpaqueSem interp) [] evsKg) :
    (cliCompShapeKeygen elf).SpecHalf (KeygenFitsPinned ks dirA dirB elf) evsKg := by
  have hFull : ∀ interp (r : KeygenWitnessRec elf),
      KeygenFitsPinned ks dirA dirB elf interp r →
      ∀ g ss vis, ¬ ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair r.ks r.kb
        (realOpaqueSem interp) g ss vis evsKg := by
    intro interp ⟨ks', kb⟩ ⟨_, hks, hdirA, hdirB, hc, hreal⟩
    dsimp only at hks hdirA hdirB
    subst hks
    exact not_explainsKeygen_of_legacy hc hreal (hdirA ▸ hdirB ▸ hcompat0) hevCompat
      (fun interp' r0 S g0 ss0 vis0 hf hSpqr hex0 =>
        hNoFull0 interp' r0 S hf hSpqr g0 ss0 vis0 hex0)
  refine specHalfKeygen_of_noFull_and_noCol (fun _ _ hfit => hfit.1) hFull fun interp r hfit => ?_
  have hFullR := hFull interp r hfit
  rcases r with ⟨ks', kb⟩
  obtain ⟨hKwf, hks, hdirA, hdirB, hc, hreal⟩ := hfit
  dsimp only at hKwf hks hdirA hdirB hFullR
  subst hks
  exact hNoCol interp kb hKwf hc hreal (hdirA ▸ hdirB ▸ hcompat0) hFullR

theorem checkEventsCompat_prefix_noClear {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {xs ys : List CliEventKg} {xs0 ys0 : List CliEvent}
    (hnc : xs.all (fun | .clear _ => false | _ => true) = true)
    (hlen : xs.length = xs0.length)
    (h : checkEventsCompat ks w (xs ++ ys) (xs0 ++ ys0) = true) :
    checkEventsCompat ks w xs xs0 = true :=
  checkEventsCompatAt_prefix_noClear ks w xs ys xs0 ys0 none none
    (fun e he _ hcl => by
      have h1 := List.all_eq_true.mp hnc e he
      rw [hcl] at h1
      cases h1)
    hlen h

@[expose] def PreKeyAligned (bKg : HwBytes) (pKg p0 : PreKeyFields) : Prop :=
  parsePreKeyWire bKg = some pKg ∧
  pKg.baseKey = p0.baseKey ∧ pKg.kyberCiphertext = p0.kyberCiphertext ∧
  pKg.message = p0.message ∧ pKg.version = p0.version ∧
  pKg.identityKey = p0.identityKey ∧ pKg.inner = p0.inner ∧
  pKg.signedPreKeyId = 1#32 ∧ pKg.kyberPreKeyId = some 1#32 ∧
  pKg.preKeyId = none ∧ p0.preKeyId = none

@[expose] def checkPreKeyAligned (bKg b0 : HwBytes) : Bool :=
  match parsePreKeyWire bKg, parsePreKeyWire b0 with
  | some pKg, some p0 =>
    (pKg.baseKey == p0.baseKey) && (pKg.kyberCiphertext == p0.kyberCiphertext) &&
    (pKg.message == p0.message) && (pKg.version == p0.version) &&
    (pKg.identityKey == p0.identityKey) && (pKg.inner == p0.inner) &&
    (pKg.signedPreKeyId == 1#32) && (pKg.kyberPreKeyId == some 1#32) &&
    (pKg.preKeyId == none) && (p0.preKeyId == none)
  | _, _ => false

theorem preKeyAligned_exists_of_check {bKg b0 : HwBytes}
    (hc : checkPreKeyAligned bKg b0 = true) :
    ∃ pKg p0, parsePreKeyWire b0 = some p0 ∧ PreKeyAligned bKg pKg p0 := by
  unfold checkPreKeyAligned at hc
  cases hp0 : parsePreKeyWire b0 with
  | none =>
    rw [hp0] at hc
    cases hKg : parsePreKeyWire bKg <;> simp [hKg] at hc
  | some p0 =>
    rw [hp0] at hc
    cases hKg : parsePreKeyWire bKg with
    | none => rw [hKg] at hc; cases hc
    | some pKg =>
      rw [hKg] at hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨pKg, p0, rfl, hKg,
        hc.1.1.1.1.1.1.1.1.1, hc.1.1.1.1.1.1.1.1.2, hc.1.1.1.1.1.1.1.2,
        hc.1.1.1.1.1.1.2, hc.1.1.1.1.1.2, hc.1.1.1.1.2,
        hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩

@[expose] def checkPromotedPreKey (ks : KeygenSetup) (evsKg : List CliEventKg)
    (bKg b0 : HwBytes) : Bool :=
  match parsePreKeyWire bKg, parsePreKeyWire b0 with
  | some pKg, some p0 =>
    (pKg.message == p0.message) && (pKg.version == 4) &&
    (activeBobBaseKeyKg ks evsKg == some (pKg.baseKey.take 33))
  | _, _ => false

theorem promotedPreKey_of_check {ks : KeygenSetup} {evsKg : List CliEventKg}
    {bKg b0 : HwBytes} {p0 : PreKeyFields}
    (hp0 : parsePreKeyWire b0 = some p0)
    (hc : checkPromotedPreKey ks evsKg bKg b0 = true) :
    ∃ pKg, parsePreKeyWire bKg = some pKg ∧
      pKg.message = p0.message ∧
      ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evsKg) pKg := by
  unfold checkPromotedPreKey at hc
  rw [hp0] at hc
  cases hKg : parsePreKeyWire bKg with
  | none => rw [hKg] at hc; cases hc
  | some pKg =>
    rw [hKg] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨pKg, rfl, hc.1.1, ⟨hc.2, hc.1.2⟩⟩

@[expose] def checkPreKeyFresh (ks : KeygenSetup) (evsKg : List CliEventKg)
    (bKg b0 : HwBytes) : Bool :=
  (bKg.head? != some wireWhisperTag) && checkPreKeyAligned bKg b0 &&
  match parsePreKeyWire bKg with
  | some pKg => !(activeBobBaseKeyKg ks evsKg == some (pKg.baseKey.take 33))
  | none => false

theorem preKeyFresh_of_check {ks : KeygenSetup} {evsKg : List CliEventKg}
    {bKg b0 : HwBytes} {p0 : PreKeyFields}
    (hp0 : parsePreKeyWire b0 = some p0)
    (hc : checkPreKeyFresh ks evsKg bKg b0 = true) :
    bKg.head? ≠ some wireWhisperTag ∧
    ∃ pKg, PreKeyAligned bKg pKg p0 ∧
      ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evsKg) pKg := by
  unfold checkPreKeyFresh at hc
  simp only [Bool.and_eq_true, bne_iff_ne] at hc
  obtain ⟨⟨hhead, hal⟩, hna⟩ := hc
  obtain ⟨pKg, p0', hp0', hal'⟩ := preKeyAligned_exists_of_check hal
  cases Option.some.inj (hp0'.symm.trans hp0)
  rw [hal'.1, Bool.not_eq_true'] at hna
  exact ⟨hhead, pKg, hal', fun ⟨heq, _⟩ => by rw [heq, beq_self_eq_true] at hna; cases hna⟩

theorem parsePreKeyWire_whisper_none (body : HwBytes) :
    parsePreKeyWire (wireWhisperTag :: body) = none := by
  have hne : wireWhisperTag ≠ wirePrekeyTag := by decide
  simp [parsePreKeyWire, hne]

theorem not_memoCollisionOn_send_of_prefixLenNe
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {n : Nat}
    (hσ_len : (g.σ (runTrace r ss).length 32).length = n)
    (hpfx : ∀ t ∈ prefixTerms r (runTrace r ss) vis,
      ∀ x ∈ (gamma' interp S g t).memo,
        assumedInjective x.1 = true → x.1 ∉ plaintextTerms vis → x.2.2.length ≠ n) :
    ¬ MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTrace r ss))
        (runTrace r ss) vis [randTerm (runTrace r ss).length 32]
        [randTerm (runTrace r ss).length 32] := by
  set tr := runTrace r ss
  have hrand := gamma'_randTerm_nz interp S g (ts := tr.length) (sz := 32) (by decide)
  rintro ⟨x₁, hx₁, x₂, hx₂, hsh_ne, _, hpts₁, _, hbytes_eq⟩
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hrand, node,
    List.mem_singleton] at hx₁
  subst hx₁
  have hx₁_pts : randTerm tr.length 32 ∈ plaintextTerms vis ++ [randTerm tr.length 32] :=
    List.mem_append_right _ (List.mem_singleton.mpr rfl)
  obtain ⟨hnot_pts₂, hinj₂, _⟩ := hpts₁ hx₁_pts
  rcases List.mem_append.mp hx₂ with hx₂_pfx | hx₂_new
  · obtain ⟨t, ht_mem, hx₂_mem⟩ := List.mem_flatMap.mp hx₂_pfx
    exact hpfx t ht_mem x₂ hx₂_mem hinj₂ (fun h => hnot_pts₂ (List.mem_append_left _ h))
      (hbytes_eq ▸ hσ_len)
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hrand, node,
      List.mem_singleton] at hx₂_new
    subst hx₂_new
    exact hsh_ne rfl

theorem noCol_prekey_start_shift_noOrd {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {g0 : Ghost} {ss0 : List Step} {vis0 : List VisEntry}
    {evs₁Kg : List CliEventKg} {evs₁0 : List CliEvent} {ev : RunEvent} {peer : Address}
    {pKg p0 : PreKeyFields} {x0 : PreKeyRep} {msg0 : TRSignalMsg} {dhKeys : List Bytes}
    {b0 : HwBytes} {g : Ghost} {ss : List Step} {vis : List VisEntry} :
    let interp' := patchedInterp interp w ks
    let r0 := patchedRec interp w ks
    let S0 := bridgeSem interp ks
    let tr0 := runTrace r0 ss0
    let salts0 := honestSaltsOf r0 ss0
    let newT := [x0.ek, x0.ct, x0.msg] ++
      (bobTrials r0 tr0 p0 x0 msg0).flatMap (trialTerms salts0 msg0)
    ExternContractsHoldKeygen interp → RealPrimsMatchKg interp → KeygenSetupWF ks →
    KeygenPublicMatches interp ks (realOpaqueSem interp) kb →
    KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB →
    checkEventsCompat ks w evs₁Kg evs₁0 = true →
    checkBobBaseKeyConsistent ks evs₁Kg = true →
    (∀ s ∈ ss0, IsCleanShiftStep s) → StepsNetSafe ss0 →
    ev.cmd = .recv peer → ev.input.head? ≠ some wireWhisperTag →
    PreKeyAligned ev.input pKg p0 →
    ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁Kg) pKg →
    Explains interp' r0 S0 g0 ss0 vis0 evs₁0 →
    ¬ ReadCollisionKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks (realOpaqueSem interp)
        (shiftGhost ks (baseLen w.withOpk) (extraDelta w.withOpk) g0)
        (ss0.map (shiftStep (baseLen w.withOpk) (extraDelta w.withOpk))) evs₁Kg →
    (ShiftTermOk x0.ek ∧ ShiftTermOk x0.ct ∧ ShiftTermOk x0.msg) →
    parsePreKeyWire b0 = some p0 →
    x0 ∈ DY.Libsignal.Composed.Refinement.preKeyRepresentationsOn interp' r0 S0 g0 tr0 b0 →
    (∀ i, baseLen w.withOpk ≤ i → tr0.getLocalStateAt PQXDHState i = none) →
    parseTrSignalMsg x0.msg = some msg0 → MacLenOk msg0.mac →
    (∀ u ∈ newT, ShiftTermOk u) → (∀ u ∈ newT, DhFlipKeysOk (· ∈ dhKeys) u) →
    (∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), ShiftTermOk u) →
    (∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), DhFlipKeysOk (· ∈ dhKeys) u) →
    (∀ ls ∈ storedStates r0 tr0, ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r) →
    (∀ ls ∈ storedStates r0 tr0, ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeys) r) →
    (∀ u ∈ plaintextTerms vis0, ShiftTermOk u) →
    (∀ u ∈ plaintextTerms vis0, DhFlipKeysOk (· ∈ dhKeys) u) →
    ¬ BobSessionStartCollidesOrImplicitRejectsOn interp' r0 S0 g0 tr0 vis0 salts0 p0 x0 →
    ExtraLeavesDisjoint interp' r0 S0 g0 tr0 vis0 newT (shiftExtraLeavesKg ks w.withOpk) →
    DhKeysDisjoint interp' r0 S0 g0 tr0 vis0 newT (shiftExtraLeavesKg ks w.withOpk) dhKeys →
    ¬ NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
        (realOpaqueSem interp) g ss vis evs₁Kg ev := by
  intro interp' r0 S0 tr0 salts0 newT hc hreal hKwf hPub hcompat hevCompat hBobBk hClean hNet
    hcmd hhead hAlign hnotAct hex0 hNoRead hx_ok hb0 hRep0 hNoPost hparse hmac
    hOkNew hDkNew hOkSends hDkSends hOkSts hDkSts hOkPts hDkPts hNoBob0 hExDisj hDhDisj
  obtain ⟨hpKg, hbk, hct, hmsg, hver, hik, hinner, hspkId, hkpkId, hopkKg, hopk0⟩ := hAlign
  rcases hinp : ev.input with _ | ⟨tag, body⟩
  · rw [hinp] at hpKg; cases hpKg
  have htag : tag ≠ wireWhisperTag := fun h => hhead (by rw [hinp, h]; rfl)
  obtain ⟨hr, _, hsalts, hsalts_ok, hpref0, hprefN⟩ :=
    shift_context_of_explains hcompat hClean hNet hex0
  have hexKg := explainsKeygen_of_shift hc hreal hKwf hPub hcompat hevCompat hBobBk hNet hex0
  have hRepKg := preKeyRep_mem_of_shift hc hcompat hex0.1 hr
    hx_ok.1.2.2.1 hx_ok.2.1.2.2.1 hx_ok.2.2.2.2.1
    (fun m hm => by rw [hparse] at hm; injection hm with hm; subst hm; exact hmac)
    (fun p0' hp0' _ => by
      rw [hb0] at hp0'
      injection hp0' with heq
      subst heq
      exact ⟨pKg, hinp ▸ hpKg, hbk, hct, hmsg, hver, hik, hinner, hspkId, hkpkId,
        Or.inl ⟨hopkKg, hopk0⟩⟩)
    hRep0
  have hNoBob := not_bobStartCollidesOrImplicitRejectsOnKeygen_of_shift_noOrd
    hc hreal hPub hcompat hex0.1 hpref0 hprefN hr hNoPost hkpkId (Or.inl ⟨hopkKg, hopk0⟩)
    (congrArg (List.take 33) hbk) hct hinner hsalts_ok hparse hmac
    hOkNew hDkNew hOkSends hDkSends hOkSts hDkSts hOkPts hDkPts hNoBob0 hExDisj hDhDisj
  rw [← hsalts] at hNoBob
  exact not_nextEventCollidesKeygen_prekey_start hcmd hinp htag (hinp ▸ hpKg) hnotAct
    hexKg hNoRead hRepKg hNoBob

theorem shift_recv_bundle_noOrd {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {g0 : Ghost} {ss0 : List Step} {vis0 : List VisEntry}
    {evs₁Kg : List CliEventKg} {evs₁0 : List CliEvent}
    {t0 : Bytes} {msg0 : TRSignalMsg} {body : HwBytes} {dhKeys : List Bytes} :
    let interp' := patchedInterp interp w ks
    let r0 := patchedRec interp w ks
    let S0 := bridgeSem interp ks
    let tr0 := runTrace r0 ss0
    let salts0 := honestSaltsOf r0 ss0
    let newT := t0 :: (whisperTrials interp' r0 S0 g0 tr0 msg0).flatMap (trialTerms salts0 msg0)
    let L₀ := baseLen w.withOpk
    let Δ := extraDelta w.withOpk
    let gN := shiftGhost ks L₀ Δ g0
    let ssN := ss0.map (shiftStep L₀ Δ)
    let visN := vis0.map (shiftVisEntry L₀ Δ)
    let tN := shiftTerm L₀ Δ t0
    ExternContractsHoldKeygen interp → RealPrimsMatchKg interp → KeygenSetupWF ks →
    KeygenPublicMatches interp ks (realOpaqueSem interp) kb →
    KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB →
    checkEventsCompat ks w evs₁Kg evs₁0 = true →
    checkBobBaseKeyConsistent ks evs₁Kg = true →
    (∀ s ∈ ss0, IsCleanShiftStep s) → StepsNetSafe ss0 →
    Explains interp' r0 S0 g0 ss0 vis0 evs₁0 →
    ShiftTermOk t0 → parseTrSignalMsg t0 = some msg0 → MacLenOk msg0.mac →
    t0 ∈ DY.Libsignal.Composed.Refinement.recvRepresentationsOn interp' S0 g0 tr0 body →
    (∀ i, L₀ ≤ i → tr0.getLocalStateAt PQXDHState i = none) →
    (∀ u ∈ newT, ShiftTermOk u) → (∀ u ∈ newT, DhFlipKeysOk (· ∈ dhKeys) u) →
    (∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), ShiftTermOk u) →
    (∀ u ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), DhFlipKeysOk (· ∈ dhKeys) u) →
    (∀ ls ∈ storedStates r0 tr0, ∀ r ∈ trStateProxyRoots ls, ShiftTermOk r) →
    (∀ ls ∈ storedStates r0 tr0, ∀ r ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeys) r) →
    (∀ u ∈ plaintextTerms vis0, ShiftTermOk u) →
    (∀ u ∈ plaintextTerms vis0, DhFlipKeysOk (· ∈ dhKeys) u) →
    ¬ RecvCollisionOn interp' r0 S0 g0 tr0 vis0 salts0 t0 →
    ExtraLeavesDisjoint interp' r0 S0 g0 tr0 vis0 newT (shiftExtraLeavesKg ks w.withOpk) →
    DhKeysDisjoint interp' r0 S0 g0 tr0 vis0 newT (shiftExtraLeavesKg ks w.withOpk) dhKeys →
    (∀ rk ∈ storedRatchetKeys r0 tr0 msg0,
      gamma interp' S0 g0 rk = gamma interp' S0 g0 msg0.ratchetKey → rk = msg0.ratchetKey) →
    ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
      (realOpaqueSem interp) gN ssN visN evs₁Kg ∧
    tN ∈ DY.Libsignal.Composed.Refinement.Keygen.recvRepresentationsOnKg
      interp (realOpaqueSem interp) gN (runTraceN ks ssN) body ∧
    ¬ DY.Libsignal.Composed.Refinement.Keygen.RecvCollisionOnKeygen
      interp ks (realOpaqueSem interp) gN (runTraceN ks ssN) visN
      (honestSaltsOfKeygen ks ssN) tN ∧
    ¬ DY.Libsignal.Composed.Refinement.Keygen.ReselectCollisionOnKeygen
      interp ks (realOpaqueSem interp) gN (runTraceN ks ssN) visN
      (honestSaltsOfKeygen ks ssN) tN := by
  intro interp' r0 S0 tr0 salts0 newT L₀ Δ gN ssN visN tN
    hc hreal hKwf hPub hcompat hevCompat hBobBk hClean hNet hex0 ht0_ok hparse hmac hRep0 hNoPost
    hOkNew hDkNew hOkSends hDkSends hOkSts hDkSts hOkPts hDkPts hNoRecv0 hExDisj hDhDisj hrk_inj
  obtain ⟨hr, hts, hsalts, hsalts_ok, hpref0, hprefN⟩ :=
    shift_context_of_explains hcompat hClean hNet hex0
  have hexKg := explainsKeygen_of_shift hc hreal hKwf hPub hcompat hevCompat hBobBk hNet hex0
  have hRepKg := recvRep_mem_of_shift hc hex0.1 hr ht0_ok.2.2.1
    (fun m hm => by rw [hparse] at hm; injection hm with hm; subst hm; exact hmac) hRep0
  have hNoRecv := not_recvCollisionOnKeygen_of_shift_noOrd hc hcompat hex0.1
    hpref0 hprefN hr hts hNoPost hsalts_ok hparse hmac
    hOkNew hDkNew hOkSends hDkSends hOkSts hDkSts hOkPts hDkPts hNoRecv0 hExDisj hDhDisj
  have hNoResel := not_reselectCollisionOnKeygen_of_shift_rk_inj
    (visN := visN) (saltsN := honestSaltsOfKeygen ks ssN)
    hc hcompat hex0.1 hr hts ht0_ok.1 ht0_ok.2.2.1 hparse hmac hrk_inj
  rw [← hsalts] at hNoRecv
  exact ⟨hexKg, hRepKg, hNoRecv, hNoResel⟩

end BugInjection.Proofs.Binary.NodesSpecKit
