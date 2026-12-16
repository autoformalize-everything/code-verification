/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
public import BugInjection.Proofs.Spec.SyntheticAddrKeyLeak.NoFullExplains
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
# Direct Directory-Opaque `keygen` `SpecHalf` Refutation for Invalid-`addresses` PreKey Sends

Proves `not_explainsKeygen_init_send_invalidAddr` and `specHalfKeygen_init_send_invalidAddr`
for any 2-call `[.run ev₀, .run ev₁]` directory-opaque `keygen` trace where `ev₀` exits `0`
and `ev₁` is an exit-`0` `.send` whose `0x03`-framed `PreKeySignalMessage` stdout `out₁`
satisfies `invalidPreKeySendAddr out₁ = true` and `checkCollisionFreeTraceKg` succeeds.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.InvalidAddrLift

open Arm64.Process (ElfImage)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Address Inputs Outcome)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Spqr (spqrSend)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.Refinement (canonicalVariation)
open DY.Libsignal.TripleRatchet (messageVersion trMsgKeys computeMac kdfCk)
open scoped DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
  (OpaqueSymbolSemantics Ghost Step VisEntry StepsWF decodePreKey stepView encSendEntry
   pendingPreKey gamma trWireBytes_canonical gamma_trWireMsg)
open DY.Libsignal.Composed.Refinement.Cli (DirectorySnapshot aliceUuid bobUuid)
open DY.Libsignal.Composed.Refinement.Keygen
  (BundlePreKeyIdsKg BytesMatchEntryKeygen CliEventKg ExplainsKeygen FitsCmdKg KeygenBoot
   KeygenSetup MatchesEventsAtKeygen OutputsMatchKeygen RunMatchesKeygen RunRejectedKg
   SendMatchesKeygen nextBobBaseKeyKg nextBundleIdsKg runWrappedKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Proofs.SyntheticAddrKeyLeak.NoFullExplains
  (decodePreKey_preKeyWire_msg expectedAddrFast_ne_nil expectedAddrField extractPreMacSuffix
   extractPreMacSuffix_eq gamma_computeMac_length invalidPreKeySendAddr
   kind_ne_send_of_mem_encDraws kind_ne_send_of_mem_exposures lastSent_messageEncrypt_of_ok
   serializeAddresses_alice_bob_eq stepsWF_append_right)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (rnd encMsg encSig parse_encMsg)
open Symbolic.Swarm.CREF.TR (gamma_concat)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendLift
  (checkCollisionFreeTraceKg not_collisionAfterExplainedPrefixKeygen_of_check)

private theorem matchesEventsAtKeygen_run_peel {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {initIds : Option BundlePreKeyIdsKg}
    {bobBk : Option HwBytes} {tr : ExecTrace} {ss : List Step} {ev : RunEvent}
    {evs : List CliEventKg} {vis visAll : List VisEntry}
    (hnotRej : ¬ RunRejectedKg ev) (hwf : StepsWF ss tr)
    (hm : MatchesEventsAtKeygen interp kemKeyGen ks S g initIds bobBk tr ss (.run ev :: evs) vis)
    (hsub : ∀ w ∈ vis, w ∈ visAll) :
    ∃ tr' s ss' v vs,
      s.LocalOk tr' ∧ StepsWF ss' (s.next tr') ∧
      RunMatchesKeygen interp kemKeyGen ks S g tr' s ev v initIds bobBk ∧
      (∀ w ∈ v, w ∈ visAll) ∧ (∀ w ∈ vs, w ∈ visAll) ∧
      MatchesEventsAtKeygen interp kemKeyGen ks S g (nextBundleIdsKg initIds ev)
        (nextBobBaseKeyKg ks bobBk (.run ev)) (s.next tr') ss' evs vs := by
  cases hm with
  | run0 _ hrej _ => exact False.elim (hnotRej hrej)
  | run1 _ hrm hrest =>
    obtain ⟨_, hlok, hwf_tail⟩ := stepsWF_append_right _ hwf
    exact ⟨_, _, _, _, _, hlok, hwf_tail, hrm,
      fun w hw => hsub w (List.mem_append_left _ hw),
      fun w hw => hsub w (List.mem_append_right _ hw), hrest⟩

private theorem stepView_send_preKeySend_kg {s : Step} {tr : ExecTrace} {v : VisEntry}
    {peer : Address} (hfits : FitsCmdKg s (.send peer)) (hlok : s.LocalOk tr)
    (hok : s.ok tr = true) (hv : v ∈ stepView s tr true) (hkind : v.kind = .send) :
    ∃ ek ct st coins pq m,
      v = ⟨.send, [ek, ct, encMsg st coins pq m], .preKeySend, none⟩ := by
  cases s with
  | messageEncryptAbort me stH =>
    unfold stepView at hv
    simp only [List.mem_append] at hv
    rcases hv with hv_own | hv_exp
    · by_cases hok' : (Step.messageEncryptAbort me stH).ok tr = true
      · simp only [hok', ↓reduceIte] at hv_own
        exact False.elim (kind_ne_send_of_mem_encDraws hv_own hkind)
      · simp only [hok', Bool.false_eq_true, ↓reduceIte, List.mem_filter] at hv_own
        exact False.elim (kind_ne_send_of_mem_encDraws hv_own.1 hkind)
    · exact False.elim (kind_ne_send_of_mem_exposures hv_exp hkind)
  | messageEncrypt _ stH cl _ =>
    obtain ⟨st, pq, hlast⟩ := lastSent_messageEncrypt_of_ok hlok hok
    unfold stepView at hv
    simp only [hok, ↓reduceIte, List.mem_append] at hv
    rcases hv with (hv_draws | hv_send) | hv_exp
    · exact False.elim (kind_ne_send_of_mem_encDraws hv_draws hkind)
    · unfold encSendEntry at hv_send
      rw [hlast] at hv_send
      rcases hppk : pendingPreKey tr stH with _ | ⟨ek, ct⟩
      · simp [hppk] at hv_send
      · simp only [hppk, List.mem_singleton] at hv_send
        exact ⟨ek, ct, st, rnd (tr.length + 1) cl, pq, rnd tr.length 32, hv_send⟩
    · exact False.elim (kind_ne_send_of_mem_exposures hv_exp hkind)
  | _ => cases hfits

/-- Parametric refutation of `ExplainsKeygen` on any 2-call `[.run ev₀, .run ev₁]` trace where
`ks.aliceAddr = ⟨aliceUuid, 1⟩`, `ks.bobAddr = ⟨bobUuid, 1⟩`, `ev₀` exits `0`, and `ev₁` is an
exit-`0` `.send` call whose stdout `out₁` satisfies `invalidPreKeySendAddr out₁ = true`. -/
theorem not_explainsKeygen_init_send_invalidAddr {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {ev₀ ev₁ : RunEvent} {peer₁ : Address} {out₀ out₁ : HwBytes}
    (halice : ks.aliceAddr = ⟨aliceUuid, 1⟩) (hbob : ks.bobAddr = ⟨bobUuid, 1⟩)
    (hexit₀ : ev₀.exit = some (0, out₀)) (hcmd₁ : ev₁.cmd = .send peer₁)
    (hexit₁ : ev₁.exit = some (0, out₁)) (hbad₁ : invalidPreKeySendAddr out₁ = true) :
    ¬ (∃ g ss vis, ExplainsKeygen interp kemKeyGen ks kb S g ss vis [.run ev₀, .run ev₁]) := by
  unfold invalidPreKeySendAddr at hbad₁
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbad₁
  obtain ⟨⟨hhead₁, hlen_wire⟩, hp_bad⟩ := hbad₁
  rcases hdec : (decodePreKey (out₁.drop 2)).bind (·.message) with _ | pMsg
  · rw [hdec] at hp_bad; cases hp_bad
  · rw [hdec, decide_eq_true_eq] at hp_bad
    rintro ⟨g, ss, vis, _, _, hgwf, ⟨_, _, hswf0, _⟩, hm0⟩
    have hnotRej0 : ¬ RunRejectedKg ev₀ := fun h => h out₀ hexit₀
    have hnotRej1 : ¬ RunRejectedKg ev₁ := fun h => h out₁ hexit₁
    obtain ⟨_, _, _, _, _, _, hswf1, _, _, hsub1, hm1⟩ :=
      matchesEventsAtKeygen_run_peel hnotRej0 hswf0 hm0 (fun _ hw => hw)
    obtain ⟨tr1, s1, _, v1, _, hlok1, _, hrm1, hsub_v1, _, _⟩ :=
      matchesEventsAtKeygen_run_peel hnotRej1 hswf1 hm1 hsub1
    obtain ⟨_, _, hfits1, _, hok1, _, hvis1, inp, drs, outs, hv1_split, _, _, hout1, _, _⟩ := hrm1
    have hwrap1 : runWrappedKg ev₁ = true := by
      unfold runWrappedKg; rw [hcmd₁, hexit₁]; exact hhead₁
    rw [hwrap1] at hvis1
    rw [hcmd₁] at hfits1
    unfold OutputsMatchKeygen at hout1
    rw [hexit₁, hcmd₁] at hout1
    obtain ⟨v, rfl, hbme⟩ := hout1
    have hv_in_v1 : v ∈ v1 := by
      rw [hv1_split]
      exact List.mem_cons_of_mem inp (List.mem_append_right drs (List.mem_singleton.mpr rfl))
    have hv_in_vis : v ∈ vis := hsub_v1 v hv_in_v1
    obtain ⟨ek, ct, st, coins, pq, m, hv_eq⟩ :=
      stepView_send_preKeySend_kg hfits1 hlok1 hok1 (hvis1 ▸ hv_in_v1) hbme.1.symm
    subst hv_eq
    have haddr :
        g.addr (encSig st coins pq m).wire =
          DY.Libsignal.Composed.Refinement.Cli.serializeAddresses ks.aliceAddr ks.bobAddr :=
      (hgwf.2.2 _ hv_in_vis rfl).1 rfl ek ct (encMsg st coins pq m) (encSig st coins pq m) rfl
        (parse_encMsg st coins pq m)
    rw [halice, hbob, serializeAddresses_alice_bob_eq] at haddr
    dsimp only [BytesMatchEntryKeygen, SendMatchesKeygen] at hbme
    obtain ⟨_, _, _, _, _, hwire⟩ := hbme
    have hp_msg : pMsg = gamma interp S g (encMsg st coins pq m) := by
      have hdec' := decodePreKey_preKeyWire_msg hwire hlen_wire
      rw [hdec] at hdec'; injection hdec'
    let keys := trMsgKeys pq (kdfCk st.cks).2
    let wire := (encSig st coins pq m).wire
    let mac := computeMac keys.macKey st.myIk st.peerIk wire
    have henc_eq : encMsg st coins pq m = DY.Concat.concat wire mac := rfl
    have hwire_def :
        wire = DY.TrWire.trWireMsg messageVersion (dhPk st.dhs) st.ns st.pn
          (DY.SymEnc.symEnc keys.cipherKey keys.iv m) (spqrSend st.spqr coins).2.2
          canonicalVariation := rfl
    have ⟨preBytes, hgw⟩ : ∃ preBytes, gamma interp S g wire = preBytes ++ expectedAddrField := by
      rw [hwire_def, gamma_trWireMsg, ← hwire_def, haddr, trWireBytes_canonical]
      simp only [expectedAddrFast_ne_nil, ↓reduceIte]
      exact ⟨_, rfl⟩
    have hmac_len := gamma_computeMac_length interp S g keys.macKey st.myIk st.peerIk wire
    have hp_msg_split : pMsg = (preBytes ++ expectedAddrField) ++ gamma interp S g mac := by
      rw [hp_msg, henc_eq, gamma_concat, hgw]
    exact hp_bad (hp_msg_split ▸ extractPreMacSuffix_eq preBytes expectedAddrField _ hmac_len)

/-- Turnkey directory-opaque `keygen` `SpecHalf` refutation (independent of `rawDirA`/`rawDirB`)
for any 2-call `[.run ev₀, .run ev₁]` trace whose Call-1 `PreKeySignalMessage` send fails
`invalidPreKeySendAddr` and whose trace passes `checkCollisionFreeTraceKg`. -/
theorem specHalfKeygen_init_send_invalidAddr
    {ks : KeygenSetup} {ev₀ ev₁ : RunEvent} {peer₁ : Address} {out₀ out₁ : HwBytes}
    (halice : ks.aliceAddr = ⟨aliceUuid, 1⟩) (hbob : ks.bobAddr = ⟨bobUuid, 1⟩)
    (hnA : ks.nA = 0) (hnB : ks.nB = 0 ∨ ks.nB = 1)
    (hexit₀ : ev₀.exit = some (0, out₀)) (hcmd₁ : ev₁.cmd = .send peer₁)
    (hexit₁ : ev₁.exit = some (0, out₁)) (hbad₁ : invalidPreKeySendAddr out₁ = true)
    (hcolFree : checkCollisionFreeTraceKg [.run ev₀, .run ev₁] = true)
    (elf : ElfImage) (rawDirA rawDirB : DirectorySnapshot) :
    (cliCompShapeKeygen elf).SpecHalf
      (KeygenFitsPinned ks rawDirA rawDirB elf)
      [.run ev₀, .run ev₁] := by
  intro interp r hfit
  obtain ⟨hwf, hks, _, _, hc, hreal⟩ := hfit
  refine ⟨hwf, fun _ _ hexpOrCol => ?_⟩
  rcases r with ⟨ks', kb⟩
  dsimp only at hwf hks hexpOrCol
  subst hks
  rcases hexpOrCol with hexp | hcol
  · exact not_explainsKeygen_init_send_invalidAddr halice hbob hexit₀ hcmd₁ hexit₁ hbad₁ hexp
  · exact not_collisionAfterExplainedPrefixKeygen_of_check hc hreal hwf hnA hnB hcolFree hcol

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.InvalidAddrLift
