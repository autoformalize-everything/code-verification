/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Mutants.Synthetic.Bug10.Witness
public import BugInjection.Proofs.Spec.SyntheticPqxdhKemSsOmitted.ImplTrace
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import BugInjection.Proofs.Spec.Common.CoinsFresh
import BugInjection.Proofs.Spec.Common.ImplTraceRealKit
import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.CliBridge
import BugInjection.Proofs.Spec.Cheval26SmallSubgroupHighBitComp443.ImplTrace
import BugInjection.Proofs.Spec.Common443.CliCoinSplitClose
import BugInjection.Proofs.Spec.Common443.CompRX0SS38
import BugInjection.Proofs.Spec.NaturalRealCommon.InitSend23209Real

/-!
# Real-Primitive Spec Half and Direct-ELF `ImplHalf` for `synthetic-pqxdh-kem-ss-omitted`

Delegates the 2-call `[init, send]` real-primitive `Explains` refutation and Calls 0–1 trace
prefix to `NaturalRealCommon.InitSend23209Real`, keeping `ImplTrace.lean` untouched.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.RealDisproof

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs CliHooks PqParty cliRunElf filesOf)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF Step VisEntry parsePreKeyWire
   sentBody)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed CliTraces CoinsFresh FilesBounded InputsFor NextEventCollides RealSpqrMatch
   ValidCall aliceUuid bobUuid bobPreKeyFiles commonFiles runEventOf runInput scrub)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.BugInjection (cliCompShapeReal cliCompShapeSpqr)
open Symbolic.BugInjection.Synthetic
open Symbolic.BugInjection.Proofs.Common.CoinsFresh (coinsFresh_of_compFits)
open Symbolic.BugInjection.Proofs.Common.ImplTraceRealKit (nat_repr_one)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (ValidRealCall0Files bobFiles_real_eq compRecordsReal compRecordsReal_wf_of_plausible
   realBobBaseFiles_eq_ssBobBaseFiles realPubKeysMatchTable_hb)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
  (not_collisionAfterExplainedPrefix_init_send_lt32_real)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge
  (evInit nil_eq_hexBytes)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (canonicalPreKey_head_ne_whisper canonicalPreKey_of_check checkCanonicalPreKey
   checkRecvStdinBounded invertsGuarded_of_noInverts mkInp mkTurn scrubList ssBobBaseFiles
   ssC1Coins ssC2Coins ssCall2 ssInp0 ssInp2 stdinBounded_recv_of_check)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0)
open Symbolic.BugInjection.Proofs.Common443.CompRX0SS38 (bunBytes_eq_hex)
open Symbolic.BugInjection.Proofs.NaturalRealCommon.InitSend23209Real
  (candMatchesInnerMsgGen hbSetup impl_half_real_pinned_init_send_prefix2
   not_explains_init_send_23209_real_pt)
open Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.ImplTrace
  (ValidPqCall0Files pqC1Out pqC1Pt pqC1Pt_eq_hex pqC2Msg pqC2Out pqCall0 pqCall1 pqCall2
   pqEv0 pqEv1 pqEv1Out pqEv1Out_eq_pqC1Out pqEv2 pqInp0 pqInp1 pqInp2 pqOut0 pqOut1 pqOut2)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath bobPreKeyFiles_bounded bobPreKeyFiles_cliFilePath commonFiles_bob_bounded
   commonFiles_bob_cliFilePath filesBounded_of_cliFilePaths inputsFor_of_cliFilePaths)

/-- Re-export of `RealPrimsImplHalf.CliSetupMatchesRealPinned`. -/
abbrev CliSetupMatchesRealPinned :=
  Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf.CliSetupMatchesRealPinned

/-- Coin freshness for `PqxdhKemSsOmittedCli` under `CliSetupMatchesRealPinned`. -/
theorem coinsFresh_real_pqxdhKemSsOmittedCli :
    ∀ iw r, CliSetupMatchesRealPinned Witnesses.PqxdhKemSsOmittedCli.setup iw r →
      CoinsFresh r Witnesses.PqxdhKemSsOmittedCli.trace :=
  fun _ _ hf => coinsFresh_of_compFits hf.1.1 (by decide +kernel)

attribute [local irreducible] Symbolic.BugInjection.hexBytes in
private theorem pqEv0_eq_evInit : pqEv0 = evInit := by
  unfold pqEv0 Witnesses.PqxdhKemSsOmittedCli.trace evInit cliCoins0
  dsimp only
  rw [bunBytes_eq_hex, nil_eq_hexBytes]

private theorem pqEv1_exit : pqEv1.exit = some (0, pqC1Out) := by
  change some (0, pqEv1Out) = some (0, pqC1Out)
  rw [pqEv1Out_eq_pqC1Out]

private theorem pqC1Out_head_ne : pqC1Out.head? ≠ some wireWhisperTag := by decide +kernel
private theorem pqC1Out_lt : pqC1Out.length < 2 ^ 63 := by decide +kernel
private theorem pqC1Out_parse : (parsePreKeyWire pqC1Out).isSome = true := by decide +kernel

private theorem pq_candMatches_alice_false :
    candMatchesInnerMsgGen hbSetup.bobId hbSetup.spk pqC1Pt none hbSetup.aliceId
      (((parsePreKeyWire pqC1Out).map (·.message)).getD []) = false := by
  decide +kernel

private theorem pq_candMatches_bob_false :
    candMatchesInnerMsgGen hbSetup.bobId hbSetup.spk pqC1Pt none hbSetup.bobId
      (((parsePreKeyWire pqC1Out).map (·.message)).getD []) = false := by
  decide +kernel

/-- Refutes `Explains` on `.run pqEv0 :: .run pqEv1 :: tail` under `CliSetupMatchesRealPinned` and
`RealSpqrMatch`. -/
theorem not_explains_prefix2_real
    {interp : ExternInterpretation} {W : CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {tail : List CliEvent}
    (hfit : CliSetupMatchesRealPinned Witnesses.PqxdhKemSsOmittedCli.setup (interp, W) r)
    (hSpqr : RealSpqrMatch S)
    (hex : Explains interp r S g ss vis (.run pqEv0 :: .run pqEv1 :: tail)) :
    False :=
  not_explains_init_send_23209_real_pt (w := Witnesses.PqxdhKemSsOmittedCli.setup)
    rfl pqEv0_eq_evInit rfl rfl pqC1Pt_eq_hex.symm pqEv1_exit
    pqC1Out_head_ne pqC1Out_lt pqC1Out_parse pq_candMatches_alice_false pq_candMatches_bob_false
    hfit hSpqr hex

private theorem trace_eq_three :
    Witnesses.PqxdhKemSsOmittedCli.trace = [.run pqEv0, .run pqEv1, .run pqEv2] := rfl

private theorem pqEv1_input_lt32 : pqEv1.input.length < 32 := by
  have h : pqEv1.input = pqC1Pt := pqC1Pt_eq_hex.symm
  rw [h]; decide +kernel

/-- Real-primitive spec-half disproof (`cliCompShapeSpqr.SpecHalf`) on `PqxdhKemSsOmittedCli.trace`. -/
theorem spec_half_real :
    cliCompShapeSpqr.SpecHalf
      (CliSetupMatchesRealPinned Witnesses.PqxdhKemSsOmittedCli.setup)
      Witnesses.PqxdhKemSsOmittedCli.trace := by
  intro ⟨interp, W⟩ r hfit
  have hwf : ProtocolSetupWF r := hfit.1.1.1
  refine ⟨hwf, fun S hSpqr hor => ?_⟩
  rcases hor with ⟨g, ss, vis, hex⟩ | ⟨evs₁, ev, evs₂, g, ss, vis, hsplit, hex, hcol⟩
  · rw [trace_eq_three] at hex
    exact not_explains_prefix2_real hfit hSpqr hex
  · have hsp := trace_eq_three.symm.trans hsplit
    rcases evs₁ with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
    · simp only [List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsp
      rcases hsp with ⟨rfl, _⟩
      have hcmd0 : pqEv0.cmd = .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle" := rfl
      unfold NextEventCollides at hcol; rw [hcmd0] at hcol; exact hcol
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hsp
      rcases hsp with ⟨rfl, rfl, _⟩
      exact not_collisionAfterExplainedPrefix_init_send_lt32_real hfit.1.2.1 hfit.1.2.2 hwf
        pqEv0_eq_evInit rfl pqEv1_input_lt32 ⟨[.run pqEv0], pqEv1, [], g, ss, vis, rfl, hex, hcol⟩
    · rcases rest with _ | ⟨x2, rest'⟩
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsp
        rcases hsp with ⟨rfl, rfl, _⟩
        exact not_explains_prefix2_real hfit hSpqr hex
      · have hlen := congrArg List.length hsp; simp at hlen

private theorem validRealCall0Files_of_validPqCall0Files
    {st₀ : PqParty} {files0 : List (String × HwBytes)}
    (h : ValidPqCall0Files st₀ files0 = true) :
    ValidRealCall0Files files0 = true := by
  unfold ValidPqCall0Files at h; unfold ValidRealCall0Files
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2⟩, h.1.1.1.1.1.2⟩

private theorem pqInp1_eq_mkInp (files0 : List (String × HwBytes)) :
    pqInp1 files0 = mkInp pqCall1 (scrubList files0) := by
  simp [pqInp1, mkInp, pqCall1, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, bobUuid, nat_repr_one]

private theorem pqInp2_eq_mkInp :
    pqInp2 = mkInp pqCall2 (ssBobBaseFiles Witnesses.PqxdhKemSsOmittedCli.setup) := by
  simp [pqInp2, ssInp2, mkInp, pqCall2, ssCall2, CryptoVerification.SignalSession.Cmd.argv,
    CryptoVerification.SignalSession.Address.text, aliceUuid, nat_repr_one]

private theorem pqPqRatchet_ok :
    (match sentBody pqC1Out, parsePreKeyWire pqC2Msg with
     | some b0, some q =>
       match CryptoGames.LibsignalSession.SignalMessage.tryFrom
               CryptoVerification.LibsignalProtoCodec.protoSignalCodec b0,
             CryptoGames.LibsignalSession.SignalMessage.tryFrom
               CryptoVerification.LibsignalProtoCodec.protoSignalCodec q.message with
       | .ok m0, .ok m1 => decide (m0.pqRatchet = m1.pqRatchet)
       | _, _ => false
     | _, _ => false) = true := by
  decide +kernel

private theorem pq_pqFromHonest :
    ∀ q, parsePreKeyWire pqC2Msg = some q →
      DY.Libsignal.Composed.Refinement.PqFromHonest (sentBody pqC1Out).toList q.message := by
  intro q hq
  have hok := pqPqRatchet_ok; rw [hq] at hok
  cases hsb : sentBody pqC1Out with
  | none => rw [hsb] at hok; nomatch hok
  | some b0 =>
    rw [hsb] at hok; dsimp only at hok
    cases hm0 : CryptoGames.LibsignalSession.SignalMessage.tryFrom
        CryptoVerification.LibsignalProtoCodec.protoSignalCodec b0 with
    | error _ => rw [hm0] at hok; nomatch hok
    | ok m0 =>
      rw [hm0] at hok
      cases hm1 : CryptoGames.LibsignalSession.SignalMessage.tryFrom
          CryptoVerification.LibsignalProtoCodec.protoSignalCodec q.message with
      | error _ => rw [hm1] at hok; nomatch hok
      | ok m1 =>
        rw [hm1] at hok
        have hpq : m0.pqRatchet = m1.pqRatchet := of_decide_eq_true hok
        intro m hm; rw [hm1] at hm; injection hm with hm_eq; subst hm_eq
        exact ⟨b0, List.mem_singleton_self b0, m0, hm0, hpq⟩

private theorem pq_ev1_eq : runEventOf pqCall1 (some (0, pqC1Out)) = pqEv1 := by
  unfold runEventOf runInput pqCall1; dsimp only
  rw [pqC1Pt_eq_hex, ← pqEv1Out_eq_pqC1Out]; rfl

private theorem pq_ev2_eq : runEventOf pqCall2 (some (0, pqC2Out)) = pqEv2 := by
  unfold runEventOf runInput pqCall2 ssCall2 pqC2Msg pqC2Out; dsimp only
  rw [pqC1Pt_eq_hex, ← pqEv1Out_eq_pqC1Out]; rfl

/-- Direct-ELF real-primitive `ImplHalf` for `PqxdhKemSsOmittedCli` from three concrete CLI runs
with zero `RealHooksAgreeOnInput` obligations. -/
theorem impl_half_real_of_three_calls_elf
    (H : ElfImage) (addrs : CliElfAddrs)
    (st₀ : PqParty)
    (files0 files1 files2 : List (String × HwBytes))
    (hValid0 : ValidPqCall0Files st₀ files0 = true)
    (hRun0 : cliRunElf H addrs pqInp0 = some (pqOut0 files0))
    (hRun1 : cliRunElf H addrs (pqInp1 files0) = some (pqOut1 files1))
    (hRun2 : cliRunElf H addrs pqInp2 = some (pqOut2 files2)) :
    (cliCompShapeReal addrs).ImplHalf
      (CliSetupMatchesRealPinned Witnesses.PqxdhKemSsOmittedCli.setup)
      H Witnesses.PqxdhKemSsOmittedCli.trace := by
  have hPlaus : hbSetup.Plausible := by decide +kernel
  refine impl_half_real_pinned_init_send_prefix2
    (w := Witnesses.PqxdhKemSsOmittedCli.setup) (c1Call := pqCall1) (c1Inp := pqInp1 files0)
    (c1Out := pqC1Out) (tailEvs := [.run pqEv2])
    rfl trace_eq_three pqEv0_eq_evInit rfl rfl rfl
    (by decide +kernel) (by decide +kernel) pq_ev1_eq
    H addrs files0 files1 (pqInp1_eq_mkInp files0)
    (validRealCall0Files_of_validPqCall0Files hValid0) hRun0 hRun1
    (fun interp hc hReal => ?_)
    (fun _ => trace_eq_three ▸ invertsGuarded_of_noInverts rfl)
  let r := compRecordsReal interp hbSetup
  have hwf := compRecordsReal_wf_of_plausible interp hbSetup hPlaus
  have hBobEq : commonFiles interp r "bob" ++ bobPreKeyFiles interp r = ssBobBaseFiles hbSetup :=
    (bobFiles_real_eq hPlaus hReal rfl rfl rfl).trans
      (realBobBaseFiles_eq_ssBobBaseFiles realPubKeysMatchTable_hb)
  have hBobFp : ∀ x ∈ ssBobBaseFiles hbSetup, CliFilePath x.1 := by
    rw [← hBobEq]; intro x hx
    exact (List.mem_append.mp hx).elim (commonFiles_bob_cliFilePath hwf.1 x)
      (bobPreKeyFiles_cliFilePath rfl rfl rfl x)
  have hBobBdList : ∀ x ∈ ssBobBaseFiles hbSetup, x.2.length < 2 ^ 31 := by
    rw [← hBobEq]; intro x hx
    exact (List.mem_append.mp hx).elim (commonFiles_bob_bounded hc.1 hwf x)
      (bobPreKeyFiles_bounded hc.1 hwf rfl x)
  have hBobBd : FilesBounded (filesOf (ssBobBaseFiles hbSetup)) :=
    filesBounded_of_cliFilePaths hBobFp hBobBdList
  have hCanon : checkCanonicalPreKey pqC2Msg = true := by decide +kernel
  have hStdin2 : checkRecvStdinBounded pqC2Msg = true := by decide +kernel
  have hba : ("bob" : String) ≠ "alice" := by decide
  let t2 := mkTurn (scrub (filesOf files1)) (filesOf (ssBobBaseFiles hbSetup))
    (sentBody pqC1Out).toList false
  have hVal2 : ValidCall interp r t2 pqCall2 := by
    have hc2Len : ssC2Coins.length = 32 := by decide +kernel
    have hHeadNe := canonicalPreKey_head_ne_whisper (canonicalPreKey_of_check hCanon)
    dsimp only [ValidCall, BobCallAllowed, pqCall2, ssCall2, t2]
    exact ⟨hc2Len, stdinBounded_recv_of_check hStdin2,
      by simpa [mkTurn, hba] using hBobBd, (fun h => nomatch h),
      Or.inr rfl, rfl, rfl, Or.inr ⟨rfl, Or.inl hHeadNe, pq_pqFromHonest⟩⟩
  have hInp2 : InputsFor pqCall2 (t2.dirs "bob") pqInp2 := by
    dsimp only [t2, mkTurn]; simp only [hba, ↓reduceIte]; rw [pqInp2_eq_mkInp]
    exact inputsFor_of_cliFilePaths pqCall2 (ssBobBaseFiles hbSetup) hBobFp
      (fun _ h => nomatch h) hBobBdList (fun _ h => nomatch h)
      (by change ssC2Coins.length < 2 ^ 31; decide +kernel)
  rw [← pq_ev2_eq]
  exact CliTraces.step (leaks := []) (fun _ h => nomatch h) hVal2 hInp2 hRun2 (CliTraces.done _)

end Symbolic.BugInjection.Proofs.SyntheticPqxdhKemSsOmitted.RealDisproof
