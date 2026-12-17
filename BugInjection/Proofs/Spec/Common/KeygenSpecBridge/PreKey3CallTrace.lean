/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
public import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice
public import BugInjection.Proofs.Spec.Common443.CompPrefixInvEnc
public import BugInjection.Proofs.Spec.RealPrims.PreKey3CallSpec
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit
import BugInjection.Proofs.Spec.Common443.CompPrefixInvFresh
import BugInjection.Proofs.Spec.Common443.CompRNoBSC
import Symbolic.Proofs.Keygen.MultiKeySetup
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.Shared.Composed.Runs
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Trace.Basic

/-!
# Canonical 2-Step Clean Symbolic Trace (`PreKey3CallTrace`)

Purely symbolic (zero crypto `decide +kernel`) characterization of the canonical 2-step clean
`keygen` prefix `ssClean38 = [step0Clean38, step1Clean38]` on `setupTraceN ks` (`nA = nB = 0`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace

open scoped DY.Libsignal.Composed
open DY (ExecTrace ExecTraceTypes Participant)
open DY.Libsignal.PQXDH (BundleHandles PQXDHState PQXDHEvent encodeEC encodeKEM)
open DY.Libsignal.TripleRatchet (TREvent TRState u32Max)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement
  (Step VisEntry aliceDraws aliceVis encSendEntry encryptAbortAfterSpqrIdx
   encryptOwnSpqrKeyIdx eventIdx exposures isAliceDone kyberCoinEntries
   newIndices newRandoms pendingPreKey randTerm received rngEntry stepView)
open DY.Libsignal.Composed.Refinement.Keygen
  (KeygenSetup KeygenSetupWF ModelRunWFN honestKeysOfKg honestSaltsOfKeygen
   runTraceN setupTraceN storedStatesN)
open Symbolic.BugInjection.Proofs.RealPrims.PreKey3CallSpec
  (canonicalOut canonicalStA)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
  (at?_append_other_eq iniAliceStartTr netMsgAt_ct_iniAliceStartTr
   netMsgAt_ek_iniAliceStartTr newRandoms_iniAliceStartTr)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
  (encNextTr encOut encPreSaltTr encSalt encSt lastSent_encNextTr
   netMsgAt_encOut_encNextTr)
open Symbolic.BugInjection.Proofs.Common443.CompRNoBSC
  (encNextTr_getMessageSentAt_salt spqrSend_spqrInit_key)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (getEventAt_eq_at? getMessageSentAt_eq_at? length_append_entry_eq)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (Runs)
open Symbolic.Swarm.CREF.TR
  (EvE NetE RndE StE at?_append_eq at?_append_of_lt setupTr1 setupTr2 setupTr3
   setupTr4)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (appendGenPq appendGenSpk setupTr4_length setupTraceN_eq_explicit)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit
  (TRStE append6_le appendGenPq_le appendGenPq_len appendGenSpk_le appendGenSpk_len
   at?_appendGenPq_other at?_appendGenSpk_other at?_le_some at?_of_ge
   at?_setupTr4_none stepIn_next_eq stepIn_ok_eq)

/-- Bundle handles pointing to Bob's SPK (`14, 15`) and LR-Kyber (`20, 21`) in `setupTraceN ks`. -/
@[expose] def hbClean38 : BundleHandles where
  spk := 14
  spkSig := 15
  pqpk := 20
  pqpkSig := 21
  opk := none

/-- Step 0 of the canonical 2-step clean `keygen` prefix: Alice starts a session with Bob using
`hbClean38` on `setupTraceN ks` (length 34 → 43, storing `canonicalStA tr₁` at index `42`). -/
@[expose] def step0Clean38 : Step :=
  .aliceStart "alice" "bob" 4 6 hbClean38

/-- Step 1 of the canonical 2-step clean `keygen` prefix: Alice encrypts with 64-byte SPQR coins
reading her own SPQR key at index `45` (length 43 → 50). -/
@[expose] def step1Clean38 : Step :=
  .messageEncrypt "alice" 42 64 45

/-- Canonical 2-step clean `keygen` prefix step list (`[step0Clean38, step1Clean38]`). -/
@[expose] def ssClean38 : List Step :=
  [step0Clean38, step1Clean38]

/-- Canonical visible entry list for `ssClean38` on `tr₁ := setupTraceN ks`. -/
@[expose] def visClean38 (tr₁ : ExecTrace) : List VisEntry :=
  stepView step0Clean38 tr₁ false ++ stepView step1Clean38 (step0Clean38.next tr₁) true

theorem setupTraceN_eq_explicit0 {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    setupTraceN ks =
      appendGenPq (appendGenSpk (setupTr4 "alice" "bob") "alice" (randTerm 0 32))
        "alice" (randTerm 0 32) := by
  have hNe : ks.alice ≠ ks.bob := by rw [hA, hB]; decide
  have h := setupTraceN_eq_explicit ks (withOpk := false) hNe hnA (by simpa using hnB)
  rw [h, hA, hB]; rfl

theorem setupTraceN_length_34 {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    (setupTraceN ks).length = 34 := by
  rw [setupTraceN_eq_explicit0 hA hB hnA hnB, appendGenPq_len, appendGenSpk_len,
    setupTr4_length]

private theorem at?_append_of_some {E1 E2 : Type}
    [ExecTraceTypes.Has E1] [ExecTraceTypes.Has E2]
    {tr : ExecTrace} (e1 : E1) {i : Nat} {e2 : E2}
    (h : (tr.at? i : Option E2) = some e2) :
    ((tr.append e1).at? i : Option E2) = some e2 :=
  at?_le_some (DY.Trace.append_le tr e1) h

private theorem setupTraceN_at?_entries {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    tr₁.at? 4 = some (StE "alice" { kind := .identity, sk := randTerm 0 32 }) ∧
    tr₁.at? 6 = some (EvE (.IdentityRegistered "bob"
      (DY.DiffieHellman.dhPk (randTerm 5 32)) (DY.Signature.vk (randTerm 5 32)) true)) ∧
    tr₁.at? 14 = some (NetE (DY.DiffieHellman.dhPk (randTerm 10 32))) ∧
    tr₁.at? 15 = some (NetE (DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
      (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))))) ∧
    tr₁.at? 20 = some (NetE (DY.PQKem.kemPk (randTerm 16 64))) ∧
    tr₁.at? 21 = some (NetE (DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
      (encodeKEM (DY.PQKem.kemPk (randTerm 16 64))))) := by
  intro tr₁
  have hle : setupTr4 "alice" "bob" ≤ tr₁ := by
    rw [show tr₁ = _ from setupTraceN_eq_explicit0 hA hB hnA hnB]
    exact DY.Trace.le_trans _ _ _ (appendGenSpk_le _ _ _) (appendGenPq_le _ _ _)
  have hlen3 : (setupTr3 "alice" "bob").length = 16 := by
    simp [setupTr3, Symbolic.Swarm.CREF.TR.setupTr2_length,
      DY.Trace.append_eq_1, DY.Trace.length_eq_2]
  have h4_1 : (setupTr1 "alice").at? 4 =
      some (StE "alice" { kind := .identity, sk := randTerm 0 32 }) := by
    unfold setupTr1
    exact at?_append_eq _ _ (by simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])
  have h6_2 : (setupTr2 "alice" "bob").at? 6 = some (EvE (.IdentityRegistered "bob"
      (DY.DiffieHellman.dhPk (randTerm 5 32)) (DY.Signature.vk (randTerm 5 32)) true)) := by
    unfold setupTr2
    refine at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _ ?_))
    exact at?_append_eq _ _ (by simp [setupTr1, DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])
  have h14_3 : (setupTr3 "alice" "bob").at? 14 =
      some (NetE (DY.DiffieHellman.dhPk (randTerm 10 32))) := by
    unfold setupTr3; refine at?_append_of_some _ ?_
    exact at?_append_eq _ _ (by simp [Symbolic.Swarm.CREF.TR.setupTr2_length, DY.Trace.append_eq_1, DY.Trace.length_eq_2])
  have h15_3 : (setupTr3 "alice" "bob").at? 15 = some (NetE (DY.Signature.sign (randTerm 5 32)
      (randTerm 11 64) (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32))))) := by
    unfold setupTr3
    exact at?_append_eq _ _ (by simp [Symbolic.Swarm.CREF.TR.setupTr2_length, DY.Trace.append_eq_1, DY.Trace.length_eq_2])
  have h20_4 : (setupTr4 "alice" "bob").at? 20 =
      some (NetE (DY.PQKem.kemPk (randTerm 16 64))) := by
    unfold setupTr4; refine at?_append_of_some _ ?_
    exact at?_append_eq _ _ (by simp [hlen3, DY.Trace.append_eq_1, DY.Trace.length_eq_2])
  have h21_4 : (setupTr4 "alice" "bob").at? 21 = some (NetE (DY.Signature.sign (randTerm 5 32)
      (randTerm 17 64) (encodeKEM (DY.PQKem.kemPk (randTerm 16 64))))) := by
    unfold setupTr4
    exact at?_append_eq _ _ (by simp [hlen3, DY.Trace.append_eq_1, DY.Trace.length_eq_2])
  have lift34 : ∀ {E : Type} [ExecTraceTypes.Has E] {i : Nat} {e : E},
      ((setupTr3 "alice" "bob").at? i : Option E) = some e →
      ((setupTr4 "alice" "bob").at? i : Option E) = some e := fun h =>
    at?_le_some (append6_le _ _ _ _ _ _ _) h
  have lift23 : ∀ {E : Type} [ExecTraceTypes.Has E] {i : Nat} {e : E},
      ((setupTr2 "alice" "bob").at? i : Option E) = some e →
      ((setupTr3 "alice" "bob").at? i : Option E) = some e := fun h =>
    at?_le_some (append6_le _ _ _ _ _ _ _) h
  have lift12 : ∀ {E : Type} [ExecTraceTypes.Has E] {i : Nat} {e : E},
      ((setupTr1 "alice").at? i : Option E) = some e →
      ((setupTr2 "alice" "bob").at? i : Option E) = some e := fun h => by
    unfold setupTr2
    exact at?_append_of_some _ (at?_append_of_some _ (at?_append_of_some _
      (at?_append_of_some _ (at?_append_of_some _ h))))
  exact ⟨at?_le_some hle (lift34 (lift23 (lift12 h4_1))),
    at?_le_some hle (lift34 (lift23 h6_2)),
    at?_le_some hle (lift34 h14_3),
    at?_le_some hle (lift34 h15_3),
    at?_le_some hle h20_4,
    at?_le_some hle h21_4⟩

private theorem x25519LowOrder_dhPk_clean (sk : DY.Bytes) :
    DY.Libsignal.PQXDH.x25519LowOrder (DY.DiffieHellman.dhPk sk) = false := by
  have hv : (DY.DiffieHellman.dhPk sk).view? DY.X25519.Variant.SubF = none :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none
      (F₁ := DY.DiffieHellman.DhPk.SubF) (F₂ := DY.X25519.Variant.SubF)
      ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes) (by decide)
  have hl0 : (DY.DiffieHellman.dhPk sk).view? DY.Literal.Literal.SubF = none :=
    Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.view_pack_none
      (F₁ := DY.DiffieHellman.DhPk.SubF) (F₂ := DY.Literal.Literal.SubF)
      ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes) (by decide)
  have hl : DY.Literal.bytesToLiteral (DY.DiffieHellman.dhPk sk) = none := by
    dsimp only [DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral]; rw [hl0]
  unfold DY.Libsignal.PQXDH.x25519LowOrder DY.X25519.normalizeX25519Key
  rw [hv, hl]

theorem step0Clean38_ok_and_next {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    step0Clean38.ok tr₁ = true ∧
    step0Clean38.next tr₁ = iniAliceStartTr tr₁ "alice" "bob" (canonicalOut tr₁) := by
  intro tr₁
  obtain ⟨h4, h6, h14, h15, h20, h21⟩ := setupTraceN_at?_entries hA hB hnA hnB
  have hrun := Runs.aliceStart (h := hbClean38) h4 h6 h14 h15 h20 h21
    (DY.Signature.verify_sign _ _ _) (DY.Signature.verify_sign _ _ _) rfl
    (x25519LowOrder_dhPk_clean _)
  refine ⟨?_, ?_⟩
  · unfold Step.ok Step.toInput step0Clean38
    rw [stepIn_ok_eq DY.Libsignal.Composed.aliceStart.reachability
      (("alice", "bob", 4, 6, hbClean38) :
        DY.Libsignal.Composed.aliceStart.reachability.Input) tr₁]
    dsimp only [DY.Libsignal.Composed.aliceStart.reachability]
    rw [hrun.1]; rfl
  · unfold Step.next Step.toInput step0Clean38
    rw [stepIn_next_eq DY.Libsignal.Composed.aliceStart.reachability
      (("alice", "bob", 4, 6, hbClean38) :
        DY.Libsignal.Composed.aliceStart.reachability.Input) tr₁]
    dsimp only [DY.Libsignal.Composed.aliceStart.reachability]
    exact hrun.2

private theorem runs_cast_t {α : Type} {a : DY.Traceful α}
    {tr tr1 tr2 : ExecTrace} {x y : α}
    (h : Runs a tr x tr1) (hx : x = y) (ht : tr1 = tr2) : Runs a tr y tr2 :=
  hx ▸ ht ▸ h

private theorem runs_messageEncrypt_64 {tr : ExecTrace} {me : Participant}
    {stH pqH : Nat} {st : TRState} {pq : DY.Bytes}
    (hst : tr.at? stH = some (TRStE me st)) (hns : st.ns ≠ u32Max)
    (hpq : (((tr.append (RndE 32)).append (RndE 64)).append
      (NetE (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) 64)).2.1)).at? pqH =
      some (NetE pq)) :
    Runs (DY.Libsignal.TripleRatchet.messageEncrypt me stH 64 pqH) tr
      (tr.length + 6) (encNextTr tr me stH st 64 pqH) := by
  have hsalt : encSalt tr st 64 pqH = pq := by
    unfold encSalt encPreSaltTr
    rw [getMessageSentAt_eq_at?, hpq]; rfl
  have hpq' :
      (((tr.append (RndE 32)).append (RndE 64)).append
        (NetE (DY.Spqr.spqrSend st.spqr
          (Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd
            (tr.append (RndE 32)).length 64)).2.1)).at? pqH = some (NetE pq) := by
    rw [length_append_entry_eq]; exact hpq
  unfold DY.Libsignal.TripleRatchet.messageEncrypt
  refine Runs.bind (Runs.getLocalState hst)
    (Runs.bind (Runs.guard _ hns)
      (Runs.bind (Runs.genRand _ _)
        (Runs.bind (Runs.genRand _ _)
          (Runs.bind (Runs.sendMessage _ _)
            (Runs.bind (Runs.receiveMessage hpq')
              (Runs.bind (Runs.logEvent _ _)
                (Runs.bind (Runs.logMessageKeyAndStore _ _ _ _ _ _ _ _ _ _)
                  (runs_cast_t (Runs.sendMessage _ _)
                    (by simp only [length_append_entry_eq, Nat.add_assoc])
                    (by
                      simp only [encNextTr, encPreSaltTr, encOut,
                        Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc.encWire,
                        Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc.encMac,
                        encSt, hsalt, length_append_entry_eq, randTerm]
                      rfl)))))))))

theorem step1Clean38_ok_and_next {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    tr₂.length = 43 ∧
    step1Clean38.ok tr₂ = true ∧
    step1Clean38.next tr₂ = encNextTr tr₂ "alice" 42 (canonicalStA tr₁) 64 45 := by
  intro tr₁ tr₂
  have hlen1 : tr₁.length = 34 := setupTraceN_length_34 hA hB hnA hnB
  have htr₂ : tr₂ = iniAliceStartTr tr₁ "alice" "bob" (canonicalOut tr₁) :=
    (step0Clean38_ok_and_next hA hB hnA hnB).2
  have hlen2 : tr₂.length = 43 := by
    rw [htr₂]; simp [iniAliceStartTr, length_append_entry_eq, hlen1]
  have hst42 : tr₂.at? 42 = some (TRStE "alice" (canonicalStA tr₁)) := by
    rw [htr₂]; unfold iniAliceStartTr
    exact at?_append_eq _ _ (by simp [length_append_entry_eq, hlen1])
  have hpq45 : (((tr₂.append (RndE 32)).append (RndE 64)).append
      (NetE (DY.Spqr.spqrSend (canonicalStA tr₁).spqr
        (randTerm (tr₂.length + 1) 64)).2.1)).at? 45 =
      some (NetE (DY.Spqr.spqrSend (canonicalStA tr₁).spqr
        (randTerm (tr₂.length + 1) 64)).2.1) :=
    at?_append_eq _ _ (by simp [length_append_entry_eq, hlen2])
  have hrun := runs_messageEncrypt_64 hst42 (show (0 : UInt32) ≠ u32Max by decide) hpq45
  refine ⟨hlen2, ?_, ?_⟩
  · unfold Step.ok Step.toInput step1Clean38
    rw [stepIn_ok_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      (("alice", 42, 64, 45) :
        DY.Libsignal.TripleRatchet.messageEncrypt.reachability.Input) tr₂]
    dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability]
    rw [hrun.1]; rfl
  · unfold Step.next Step.toInput step1Clean38
    rw [stepIn_next_eq DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      (("alice", 42, 64, 45) :
        DY.Libsignal.TripleRatchet.messageEncrypt.reachability.Input) tr₂]
    dsimp only [DY.Libsignal.TripleRatchet.messageEncrypt.reachability]
    exact hrun.2

theorem modelRunWFN_clean38 {ks : KeygenSetup}
    (hwf : KeygenSetupWF ks)
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    ModelRunWFN ks ssClean38 := by
  have hlen1 := setupTraceN_length_34 hA hB hnA hnB
  have htr₂ := (step0Clean38_ok_and_next hA hB hnA hnB).2
  have hlen2 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  refine ⟨Symbolic.Proofs.Keygen.MultiKeySetup.setupRandomsN_length ks hwf,
    Symbolic.Proofs.Keygen.MultiKeySetup.setupTraceN_reachable ks hwf, ?_, ?_⟩
  · refine ⟨trivial, trivial, ?_, ⟨Or.inr (Or.inr rfl), Or.inl (by unfold encryptOwnSpqrKeyIdx; omega)⟩, trivial⟩
    let inst : DY.ReachabilityConfig.HasStep
        DY.Libsignal.TripleRatchet.messageEncrypt.reachability
        DY.Libsignal.Composed.reachability := inferInstance
    refine (inst.pf_pre ("alice", 42, 64, 45) (step0Clean38.next (setupTraceN ks))).mp ?_
    change DY.Libsignal.TripleRatchet.isCurrentSnapshot (step0Clean38.next (setupTraceN ks)) 42 = true
    unfold DY.Libsignal.TripleRatchet.isCurrentSnapshot
      DY.Libsignal.TripleRatchet.getStoredLocalStateAt?
    have h42 : (step0Clean38.next (setupTraceN ks)).at? 42 =
        some (TRStE "alice" (canonicalStA (setupTraceN ks))) := by
      rw [htr₂]; unfold iniAliceStartTr
      exact at?_append_eq _ _ (by simp [length_append_entry_eq, hlen1])
    rw [h42, hlen2]; rfl
  · intro i j si sj p k b hij hsi hsj hload1 _ _
    rcases i with _ | _ | _
    · injection hsi with hsi'; subst hsi'; cases hload1
    · rcases j with _ | _ | _
      · omega
      · omega
      · simp [ssClean38] at hsj
    · simp [ssClean38] at hsi

private theorem exposures_step0Clean38 {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    exposures (setupTraceN ks) (step0Clean38.next (setupTraceN ks)) = [] := by
  have hlen1 := setupTraceN_length_34 hA hB hnA hnB
  have htr₂ := (step0Clean38_ok_and_next hA hB hnA hnB).2
  have hlen2 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  unfold exposures newIndices
  rw [hlen1, hlen2, htr₂, List.append_eq_nil_iff]
  constructor <;> rw [List.filterMap_eq_nil_iff] <;> intro i hi <;>
    (simp only [List.mem_range'] at hi)
  · unfold DY.Libsignal.Composed.Refinement.pqExposureAt
    rw [getEventAt_eq_at?]; unfold iniAliceStartTr
    repeat rw [at?_append_other_eq _ _ rfl]
    by_cases h39 : i = 39
    · subst h39; rw [at?_append_eq _ _ (by simp [length_append_entry_eq, hlen1])]
    · by_cases hlt : i < 39
      · rw [at?_append_of_lt _ _ (by simp [length_append_entry_eq, hlen1]; omega)]
        repeat rw [at?_append_other_eq _ _ rfl]
        rw [at?_of_ge (by omega)]
      · rw [at?_of_ge (by simp [length_append_entry_eq, hlen1]; omega)]
  · unfold DY.Libsignal.Composed.Refinement.trExposureAt
    rw [getEventAt_eq_at?]; unfold iniAliceStartTr
    repeat rw [at?_append_other_eq _ _ rfl]
    by_cases h40 : i = 40
    · subst h40; rw [at?_append_eq _ _ (by simp [length_append_entry_eq, hlen1])]
    · by_cases hlt : i < 40
      · rw [at?_append_of_lt _ _ (by simp [length_append_entry_eq, hlen1]; omega)]
        repeat rw [at?_append_other_eq _ _ rfl]
        rw [at?_of_ge (by omega)]
      · rw [at?_of_ge (by simp [length_append_entry_eq, hlen1]; omega)]

private theorem received_hbClean38 {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    received (setupTraceN ks) [14, 15, 20, 21] =
      [ DY.DiffieHellman.dhPk (randTerm 10 32)
      , DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
          (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)))
      , DY.PQKem.kemPk (randTerm 16 64)
      , DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
          (encodeKEM (DY.PQKem.kemPk (randTerm 16 64))) ] := by
  obtain ⟨_, _, h14, h15, h20, h21⟩ := setupTraceN_at?_entries hA hB hnA hnB
  unfold received
  simp only [List.filterMap_cons, List.filterMap_nil, getMessageSentAt_eq_at?,
    h14, h15, h20, h21]

theorem stepView_step0Clean38 {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    stepView step0Clean38 tr₁ false =
      ⟨.recv,
        [ DY.DiffieHellman.dhPk (randTerm 10 32)
        , DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
            (encodeEC (DY.DiffieHellman.dhPk (randTerm 10 32)))
        , DY.PQKem.kemPk (randTerm 16 64)
        , DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
            (encodeKEM (DY.PQKem.kemPk (randTerm 16 64))) ],
        .bundle, none⟩ ::
      (rngEntry (randTerm 34 32) :: kyberCoinEntries (randTerm 35 32) ++
        [{ rngEntry (randTerm 36 32) with
           anchor := eventIdx isAliceDone tr₁ (step0Clean38.next tr₁) }]) := by
  dsimp only
  have hlen1 := setupTraceN_length_34 hA hB hnA hnB
  obtain ⟨hok, htr₂⟩ := step0Clean38_ok_and_next hA hB hnA hnB
  have hnr : newRandoms (setupTraceN ks)
      ((Step.aliceStart "alice" "bob" 4 6 hbClean38).next (setupTraceN ks)) =
      [(randTerm 34 32, 32), (randTerm 35 32, 32), (randTerm 36 32, 32)] := by
    change newRandoms (setupTraceN ks) (step0Clean38.next (setupTraceN ks)) = _
    rw [htr₂, newRandoms_iniAliceStartTr, hlen1]
  have hok' : (Step.aliceStart "alice" "bob" 4 6 hbClean38).ok (setupTraceN ks) = true := hok
  have hexp0 : exposures (setupTraceN ks)
      ((Step.aliceStart "alice" "bob" 4 6 hbClean38).next (setupTraceN ks)) = [] :=
    exposures_step0Clean38 hA hB hnA hnB
  change stepView (Step.aliceStart "alice" "bob" 4 6 hbClean38) (setupTraceN ks) true = _
  unfold stepView; dsimp only
  simp only [hok', ↓reduceIte, hexp0, List.append_nil]
  unfold aliceVis; rw [hnr]; unfold hbClean38
  simp only [Option.toList_none, List.append_nil, received_hbClean38 hA hB hnA hnB,
    List.map_cons, List.map_nil, aliceDraws]
  rfl

private theorem exposures_step1Clean38 {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₂ := step0Clean38.next (setupTraceN ks)
    exposures tr₂ (step1Clean38.next tr₂) = [] := by
  dsimp only
  obtain ⟨hlen2, _, htr₃⟩ := step1Clean38_ok_and_next hA hB hnA hnB
  have hlen3 : (step1Clean38.next (step0Clean38.next (setupTraceN ks))).length = 50 := by
    rw [htr₃]; simp [encNextTr, encPreSaltTr, length_append_entry_eq, hlen2]
  unfold exposures newIndices
  rw [hlen2, hlen3, htr₃, List.append_eq_nil_iff]
  constructor <;> rw [List.filterMap_eq_nil_iff] <;> intro i hi <;>
    (simp only [List.mem_range'] at hi)
  · unfold DY.Libsignal.Composed.Refinement.pqExposureAt
    rw [getEventAt_eq_at?]; unfold encNextTr encPreSaltTr
    repeat rw [at?_append_other_eq _ _ rfl]
    rw [at?_of_ge (by omega)]
  · unfold DY.Libsignal.Composed.Refinement.trExposureAt
    rw [getEventAt_eq_at?]; unfold encNextTr encPreSaltTr
    repeat rw [at?_append_other_eq _ _ rfl]
    by_cases h47 : i = 47
    · subst h47; rw [at?_append_eq _ _ (by simp [length_append_entry_eq, hlen2])]
    · by_cases hlt47 : i < 47
      · rw [at?_append_of_lt _ _ (by simp [length_append_entry_eq, hlen2]; omega)]
        by_cases h46 : i = 46
        · subst h46; rw [at?_append_eq _ _ (by simp [length_append_entry_eq, hlen2])]
        · rw [at?_append_of_lt _ _ (by simp [length_append_entry_eq, hlen2]; omega)]
          repeat rw [at?_append_other_eq _ _ rfl]
          rw [at?_of_ge (by omega)]
      · rw [at?_of_ge (by simp [length_append_entry_eq, hlen2]; omega)]

private theorem at?_setupTraceN_none {E : Type} [ExecTraceTypes.Has E]
    (hnet : ∀ m : DY.Bytes,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (NetE m) : ExecTrace.Entry) : Option E) = none)
    (hrnd : ∀ n : Nat,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (RndE n) : ExecTrace.Entry) : Option E) = none)
    (hev : ∀ e : PQXDHEvent,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (EvE e) : ExecTrace.Entry) : Option E) = none)
    (hst : ∀ p s,
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj (StE p s) : ExecTrace.Entry) : Option E) = none)
    {ks : KeygenSetup} (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) (j : Nat) :
    ((setupTraceN ks).at? j : Option E) = none := by
  rw [setupTraceN_eq_explicit0 hA hB hnA hnB,
    at?_appendGenPq_other hnet hrnd hev hst,
    at?_appendGenSpk_other hnet hrnd hev hst,
    at?_setupTr4_none hnet hrnd hev hst]

private theorem pendingPreKey_clean38 {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    pendingPreKey tr₂ 42 = some ((canonicalOut tr₁).ek, (canonicalOut tr₁).ct) := by
  dsimp only
  have hlen1 := setupTraceN_length_34 hA hB hnA hnB
  have htr₂ := (step0Clean38_ok_and_next hA hB hnA hnB).2
  have hlen2 := (step1Clean38_ok_and_next hA hB hnA hnB).1
  have hst42 : (step0Clean38.next (setupTraceN ks)).getLocalStateAt TRState 42 =
      some ⟨"alice", canonicalStA (setupTraceN ks)⟩ := by
    unfold DY.ExecTrace.getLocalStateAt
    rw [htr₂]; unfold iniAliceStartTr
    rw [at?_append_eq _ _ (by simp [length_append_entry_eq, hlen1])]; rfl
  have hnoDec : DY.Libsignal.Composed.Refinement.sessionHasDecrypted
      (step0Clean38.next (setupTraceN ks))
      ((canonicalStA (setupTraceN ks)).sessionInfo "alice") 42 = false := by
    unfold DY.Libsignal.Composed.Refinement.sessionHasDecrypted
    rw [List.any_eq_false]; intro j hj
    rw [getEventAt_eq_at?, htr₂]; unfold iniAliceStartTr
    repeat rw [at?_append_other_eq _ _ rfl]
    by_cases hj40 : j = 40
    · subst hj40; rw [at?_append_eq _ _ (by simp [length_append_entry_eq, hlen1])]; simp
    · by_cases hjlt40 : j < 40
      · rw [at?_append_of_lt _ _ (by simp [length_append_entry_eq, hlen1]; omega)]
        repeat rw [at?_append_other_eq _ _ rfl]
        rw [at?_setupTraceN_none (E := DY.ProtocolEvent.ExecEntryT TREvent)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) hA hB hnA hnB j]
        simp
      · rw [at?_of_ge (by simp [length_append_entry_eq, hlen1]; omega)]; simp
  have hhs : DY.Libsignal.Composed.Refinement.sessionHandshakeEvents
      (step0Clean38.next (setupTraceN ks))
      ((canonicalStA (setupTraceN ks)).sessionInfo "alice") =
      [.AliceDone "alice" "bob" (canonicalOut (setupTraceN ks)).ikA
        (canonicalOut (setupTraceN ks)).ikB (canonicalOut (setupTraceN ks)).spk
        (canonicalOut (setupTraceN ks)).pqpk (canonicalOut (setupTraceN ks)).opk
        (canonicalOut (setupTraceN ks)).ek (canonicalOut (setupTraceN ks)).ct
        (canonicalOut (setupTraceN ks)).keys] := by
    have hcAt : ∀ j : Nat,
        (step0Clean38.next (setupTraceN ks)).getEventAt ComposedEvent j =
          if j = 41 then
            some (.HandshakeSession ((canonicalStA (setupTraceN ks)).sessionInfo "alice") 39)
          else none := by
      intro j; rw [getEventAt_eq_at?, htr₂]; unfold iniAliceStartTr
      rw [at?_append_other_eq _ _ rfl]
      by_cases hj41 : j = 41
      · subst hj41; simp only [↓reduceIte]
        rw [at?_append_eq _ _ (by simp [length_append_entry_eq, hlen1])]
        have h39 : (setupTraceN ks).length + 5 = 39 := by omega
        rw [h39]; rfl
      · simp only [hj41, ↓reduceIte]
        by_cases hlt : j < 41
        · rw [at?_append_of_lt _ _ (by simp [length_append_entry_eq, hlen1]; omega)]
          repeat rw [at?_append_other_eq _ _ rfl]
          rw [at?_setupTraceN_none (E := DY.ProtocolEvent.ExecEntryT ComposedEvent)
            (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) hA hB hnA hnB j]
        · rw [at?_of_ge (by simp [length_append_entry_eq, hlen1]; omega)]
    have hpq39 : (step0Clean38.next (setupTraceN ks)).getEventAt PQXDHEvent 39 =
        some (.AliceDone "alice" "bob" (canonicalOut (setupTraceN ks)).ikA
          (canonicalOut (setupTraceN ks)).ikB (canonicalOut (setupTraceN ks)).spk
          (canonicalOut (setupTraceN ks)).pqpk (canonicalOut (setupTraceN ks)).opk
          (canonicalOut (setupTraceN ks)).ek (canonicalOut (setupTraceN ks)).ct
          (canonicalOut (setupTraceN ks)).keys) := by
      rw [getEventAt_eq_at?, htr₂]; unfold iniAliceStartTr
      repeat rw [at?_append_other_eq _ _ rfl]
      rw [at?_append_eq _ _ (by simp [length_append_entry_eq, hlen1])]
    unfold DY.Libsignal.Composed.Refinement.sessionHandshakeEvents
    rw [hlen2, show List.range 43 = List.range 41 ++ [41, 42] by decide,
      List.filterMap_append]
    have hpre : (List.range 41).filterMap (fun i =>
        match (step0Clean38.next (setupTraceN ks)).getEventAt ComposedEvent i with
        | some (.HandshakeSession s d) =>
          if s = (canonicalStA (setupTraceN ks)).sessionInfo "alice" then
            (step0Clean38.next (setupTraceN ks)).getEventAt PQXDHEvent d else none
        | none => none) = [] := by
      rw [List.filterMap_eq_nil_iff]; intro i hi
      have hilt := List.mem_range.mp hi
      rw [hcAt i]; simp [show i ≠ 41 by omega]
    change (List.range 41).filterMap (fun i =>
        match (step0Clean38.next (setupTraceN ks)).getEventAt ComposedEvent i with
        | some (.HandshakeSession s d) =>
          if s = (canonicalStA (setupTraceN ks)).sessionInfo "alice" then
            (step0Clean38.next (setupTraceN ks)).getEventAt PQXDHEvent d else none
        | none => none) ++ _ = _
    rw [hpre, List.nil_append]
    simp only [List.filterMap_cons, List.filterMap_nil, hcAt 41, hcAt 42,
      ↓reduceIte, show (42 : Nat) ≠ 41 by decide, hpq39]
  unfold pendingPreKey; rw [hst42]; dsimp only; rw [hnoDec, hhs]; rfl

theorem stepView_step1Clean38 {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    stepView step1Clean38 tr₂ true =
      [ ⟨.pt, [randTerm 43 32], .single, none⟩
      , rngEntry (randTerm 44 64)
      , ⟨.send, [(canonicalOut tr₁).ek, (canonicalOut tr₁).ct,
          encOut tr₂ (canonicalStA tr₁) 64 45], .preKeySend, none⟩ ] := by
  dsimp only
  obtain ⟨hlen2, hok, htr₃⟩ := step1Clean38_ok_and_next hA hB hnA hnB
  have hnr : newRandoms (step0Clean38.next (setupTraceN ks))
      ((Step.messageEncrypt "alice" 42 64 45).next (step0Clean38.next (setupTraceN ks))) =
      [(randTerm 43 32, 32), (randTerm 44 64, 64)] := by
    change newRandoms _ (step1Clean38.next _) = _
    rw [htr₃, Symbolic.BugInjection.Proofs.Common443.CompPrefixInvFresh.newRandoms_encNextTr, hlen2]
  have hok' : (Step.messageEncrypt "alice" 42 64 45).ok (step0Clean38.next (setupTraceN ks)) = true := hok
  have hexp1 : exposures (step0Clean38.next (setupTraceN ks))
      ((Step.messageEncrypt "alice" 42 64 45).next (step0Clean38.next (setupTraceN ks))) = [] :=
    exposures_step1Clean38 hA hB hnA hnB
  change stepView (Step.messageEncrypt "alice" 42 64 45) (step0Clean38.next (setupTraceN ks)) true = _
  unfold stepView; dsimp only
  simp only [hok', ↓reduceIte, hexp1, List.append_nil, hnr]
  unfold encSendEntry
  have htr₃' : (Step.messageEncrypt "alice" 42 64 45).next (step0Clean38.next (setupTraceN ks)) =
      encNextTr (step0Clean38.next (setupTraceN ks)) "alice" 42 (canonicalStA (setupTraceN ks)) 64 45 :=
    htr₃
  rw [htr₃', lastSent_encNextTr, pendingPreKey_clean38 hA hB hnA hnB]; rfl

theorem storedStatesN_clean38 {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    storedStatesN ks (runTraceN ks ssClean38) =
      [⟨"alice", canonicalStA tr₁⟩, ⟨"alice", encSt tr₂ (canonicalStA tr₁) 64⟩] := by
  dsimp only
  have hlen1 := setupTraceN_length_34 hA hB hnA hnB
  have htr₂ := (step0Clean38_ok_and_next hA hB hnA hnB).2
  obtain ⟨hlen2, _, htr₃⟩ := step1Clean38_ok_and_next hA hB hnA hnB
  have hrun : runTraceN ks ssClean38 = step1Clean38.next (step0Clean38.next (setupTraceN ks)) := rfl
  have hlen3 : (step1Clean38.next (step0Clean38.next (setupTraceN ks))).length = 50 := by
    rw [htr₃]; simp [encNextTr, encPreSaltTr, length_append_entry_eq, hlen2]
  have hget : ∀ i : Nat, 34 ≤ i →
      (step1Clean38.next (step0Clean38.next (setupTraceN ks))).getLocalStateAt TRState i =
        if i = 42 then some ⟨"alice", canonicalStA (setupTraceN ks)⟩
        else if i = 48 then
          some ⟨"alice", encSt (step0Clean38.next (setupTraceN ks)) (canonicalStA (setupTraceN ks)) 64⟩
        else none := by
    intro i hi1
    unfold DY.ExecTrace.getLocalStateAt
    rw [htr₃]; unfold encNextTr encPreSaltTr
    rw [at?_append_other_eq _ _ rfl]
    by_cases h48 : i = 48
    · subst h48; simp only [show (48 : Nat) ≠ 42 by decide, ↓reduceIte]
      rw [at?_append_eq _ _ (by simp [length_append_entry_eq, hlen2])]; rfl
    · simp only [h48, ↓reduceIte]
      by_cases hlt48 : i < 48
      · rw [at?_append_of_lt _ _ (by simp [length_append_entry_eq, hlen2]; omega)]
        repeat rw [at?_append_other_eq _ _ rfl]
        rw [htr₂]; unfold iniAliceStartTr
        by_cases h42 : i = 42
        · subst h42; simp only [↓reduceIte]
          rw [at?_append_eq _ _ (by simp [length_append_entry_eq, hlen1])]; rfl
        · simp only [h42, ↓reduceIte]
          by_cases hlt42 : i < 42
          · rw [at?_append_of_lt _ _ (by simp [length_append_entry_eq, hlen1]; omega)]
            repeat rw [at?_append_other_eq _ _ rfl]
            rw [at?_of_ge (by omega)]; rfl
          · rw [at?_of_ge (by simp [length_append_entry_eq, hlen1]; omega)]; rfl
      · rw [at?_of_ge (by simp [length_append_entry_eq, hlen2]; omega)]
        simp [show i ≠ 42 by omega]
  unfold storedStatesN newIndices
  rw [hrun, hlen1, hlen3,
    show List.range' 34 (50 - 34) =
      List.range' 34 8 ++ [42] ++ List.range' 43 5 ++ [48, 49] by decide]
  have hnil : ∀ a n, 34 ≤ a → (∀ i, a ≤ i → i < a + n → i ≠ 42 ∧ i ≠ 48) →
      (List.range' a n).filterMap
        ((step1Clean38.next (step0Clean38.next (setupTraceN ks))).getLocalStateAt TRState) = [] := by
    intro a n ha hne; rw [List.filterMap_eq_nil_iff]; intro i hi
    obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hi
    obtain ⟨h1, h2⟩ := hne (a + k) (by omega) (by omega)
    rw [hget _ (by omega)]; simp only [Nat.one_mul, h1, h2, ↓reduceIte]
  simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
    hnil 34 8 (by omega) (by intro i _ _; omega),
    hnil 43 5 (by omega) (by intro i _ _; omega),
    hget 42 (by omega), hget 48 (by omega), hget 49 (by omega)]
  rfl

theorem honestSaltsOfKeygen_clean38 {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    honestSaltsOfKeygen ks ssClean38 =
      [ DY.Spqr.zeroKey
      , DY.Spqr.spqrChainKey (canonicalOut tr₁).keys.pqr
          DY.Libsignal.TripleRatchet.spqrA2B (DY.Spqr.spqrIdx 1) ] := by
  dsimp only
  obtain ⟨hlen2, _, htr₃⟩ := step1Clean38_ok_and_next hA hB hnA hnB
  unfold honestSaltsOfKeygen ssClean38
  simp only [honestKeysOfKg, Step.publishedSpqrKey?, step0Clean38, step1Clean38,
    Option.toList_none, List.nil_append, List.append_nil]
  have habort : encryptAbortAfterSpqrIdx (step0Clean38.next (setupTraceN ks)) = 46 := by
    unfold encryptAbortAfterSpqrIdx; omega
  have hown : encryptOwnSpqrKeyIdx (step0Clean38.next (setupTraceN ks)) = 45 := by
    unfold encryptOwnSpqrKeyIdx; omega
  change DY.Spqr.zeroKey ::
      ((if (45 : Nat) = encryptAbortAfterSpqrIdx (step0Clean38.next (setupTraceN ks)) then
          none
        else (step1Clean38.next (step0Clean38.next (setupTraceN ks))).getMessageSentAt
          (encryptOwnSpqrKeyIdx (step0Clean38.next (setupTraceN ks)))).toList) = _
  rw [habort, hown]
  simp only [show (45 : Nat) ≠ 46 by decide, ↓reduceIte, htr₃]
  have h45 := encNextTr_getMessageSentAt_salt (step0Clean38.next (setupTraceN ks)) "alice" 42
    (canonicalStA (setupTraceN ks)) 64 45
  rw [hlen2] at h45; rw [h45]
  exact congrArg (DY.Spqr.zeroKey :: · :: []) (spqrSend_spqrInit_key _ _ _)

theorem pqxdhState_clean38_cases {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0)
    (i : Nat) (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (hget : (runTraceN ks ssClean38).getLocalStateAt PQXDHState i = some ls) :
    ls = ⟨"alice", { kind := .identity, sk := randTerm 0 32 }⟩ ∨
    ls = ⟨"bob", { kind := .identity, sk := randTerm 5 32 }⟩ ∨
    ls = ⟨"bob", { kind := .signedPrekey, sk := randTerm 10 32 }⟩ ∨
    ls = ⟨"bob", { kind := .pqPrekey, sk := randTerm 16 64 }⟩ ∨
    ls = ⟨"alice", { kind := .signedPrekey, sk := randTerm 22 32 }⟩ ∨
    ls = ⟨"alice", { kind := .pqPrekey, sk := randTerm 28 64 }⟩ := by
  have htr₂ := (step0Clean38_ok_and_next hA hB hnA hnB).2
  have htr₃ := (step1Clean38_ok_and_next hA hB hnA hnB).2.2
  have hrun : runTraceN ks ssClean38 = step1Clean38.next (step0Clean38.next (setupTraceN ks)) := rfl
  unfold DY.ExecTrace.getLocalStateAt at hget
  rw [hrun, htr₃] at hget; unfold encNextTr encPreSaltTr at hget
  repeat rw [at?_append_other_eq _ _ rfl] at hget
  rw [htr₂] at hget; unfold iniAliceStartTr at hget
  repeat rw [at?_append_other_eq _ _ rfl] at hget
  rw [setupTraceN_eq_explicit0 hA hB hnA hnB] at hget
  unfold appendGenPq appendGenSpk setupTr4 setupTr3 setupTr2 setupTr1 at hget
  have hpeel : ∀ (tr : ExecTrace) (p : Participant) (st : PQXDHState),
      (((tr.append (StE p st)).at? i :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState PQXDHState))).map (·.st)) = some ls →
      ls = ⟨p, st⟩ ∨
      ((tr.at? i :
        Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState PQXDHState))).map (·.st)) = some ls := by
    intro tr p st h
    by_cases heq : i = tr.length
    · rw [at?_append_eq _ _ heq] at h
      simp only [Option.map_some, Option.some.injEq] at h
      exact Or.inl h.symm
    · by_cases hlt : i < tr.length
      · rw [at?_append_of_lt _ _ hlt] at h; exact Or.inr h
      · rw [at?_of_ge (by rw [length_append_entry_eq]; omega)] at h; cases h
  repeat rw [at?_append_other_eq _ _ rfl] at hget
  rcases hpeel _ _ _ hget with rfl | hget
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])))))
  repeat rw [at?_append_other_eq _ _ rfl] at hget
  rcases hpeel _ _ _ hget with rfl | hget
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      simp [DY.Trace.append_eq_1, DY.Trace.length_eq_1, DY.Trace.length_eq_2])))))
  repeat rw [at?_append_other_eq _ _ rfl] at hget
  rcases hpeel _ _ _ hget with rfl | hget
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  repeat rw [at?_append_other_eq _ _ rfl] at hget
  rcases hpeel _ _ _ hget with rfl | hget
  · exact Or.inr (Or.inr (Or.inl rfl))
  repeat rw [at?_append_other_eq _ _ rfl] at hget
  rcases hpeel _ _ _ hget with rfl | hget
  · exact Or.inr (Or.inl rfl)
  repeat rw [at?_append_other_eq _ _ rfl] at hget
  rcases hpeel _ _ _ hget with rfl | hget
  · exact Or.inl rfl
  repeat rw [at?_append_other_eq _ _ rfl] at hget
  rw [at?_of_ge (by simp [DY.Trace.length_eq_1])] at hget; cases hget

theorem attackerKnows_clean38 {ks : KeygenSetup}
    (hA : ks.alice = "alice") (hB : ks.bob = "bob")
    (hnA : ks.nA = 0) (hnB : ks.nB = 0) :
    let tr₁ := setupTraceN ks
    let tr₂ := step0Clean38.next tr₁
    let tr₃ := runTraceN ks ssClean38
    (canonicalOut tr₁).ek.AttackerKnows tr₃ ∧
    (canonicalOut tr₁).ct.AttackerKnows tr₃ ∧
    (encOut tr₂ (canonicalStA tr₁) 64 45).AttackerKnows tr₃ := by
  dsimp only
  have htr₂ := (step0Clean38_ok_and_next hA hB hnA hnB).2
  obtain ⟨_, _, htr₃⟩ := step1Clean38_ok_and_next hA hB hnA hnB
  have hrun : runTraceN ks ssClean38 =
      encNextTr (step0Clean38.next (setupTraceN ks)) "alice" 42
        (canonicalStA (setupTraceN ks)) 64 45 := htr₃
  have hlift : ∀ {i : Nat} {m : DY.Bytes},
      ((step0Clean38.next (setupTraceN ks)).at? i : Option DY.Network.ExecEntryT) = some (NetE m) →
      ((runTraceN ks ssClean38).at? i : Option DY.Network.ExecEntryT) = some (NetE m) := fun h => by
    rw [hrun]; unfold encNextTr encPreSaltTr
    exact at?_append_of_some _ (at?_le_some (append6_le _ _ _ _ _ _ _) h)
  refine ⟨DY.Trace.MessageSentAt_implies_AttackerKnows _ _ _
      ((DY.Trace.MessageSentAt_eq_1 _ _ _).mpr (hlift (by rw [htr₂]; exact netMsgAt_ek_iniAliceStartTr _ _ _ _))),
    DY.Trace.MessageSentAt_implies_AttackerKnows _ _ _
      ((DY.Trace.MessageSentAt_eq_1 _ _ _).mpr (hlift (by rw [htr₂]; exact netMsgAt_ct_iniAliceStartTr _ _ _ _))),
    DY.Trace.MessageSentAt_implies_AttackerKnows _ _ _
      ((DY.Trace.MessageSentAt_eq_1 _ _ _).mpr (by rw [hrun]; exact netMsgAt_encOut_encNextTr _ _ _ _ _ _))⟩

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.PreKey3CallTrace
