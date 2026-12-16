/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Proofs.Computational.NatTail.SharedInitWitness
public import BugInjection.Proofs.Computational.NatTail.Bug35Witness
public import BugInjection.Proofs.Computational.Tier1b.WitnessCommon

/-!
# Image-Free Computational Witness for `Natural/Bug37` (`NatTail.Bug37Witness`)

Constructs a domain-valid `PqParty` state `nat37StA2` obtained by applying one valid
`ReachablePqxdhSession.recv` step (`nat35MsgBytes`, counter `0#32`, `MessageType.whisper`)
to Alice's post-`init` state `natStA1`. Replaying `nat35MsgBytes` (`counter = 0 < chain_index = 1`)
under `Natural/Bug37` triggers a checked-underflow `SIGABRT` whose banner is outside
`cliAbortStderrBanners`, refuting `CliPqxdhBinaryCorrect`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.NatTail.Bug37Witness

open Arm64.Process (ElfImage ProcessOutcome)
open CryptoGames.LibsignalSession (
  GhostState IdentityKey ProtoSignalMessage SessionState SignalMessage currentVersion
)
open CryptoVerification.E2E (
  Bytes ReachablePqxdhSession pqxdhSessionParams pqxdhSpqrSession wireWhisper
)
open CryptoVerification.SignalSession (
  CliReachesSampleNttStuck Inputs Outcome OutcomeMatchesProcess PqParty
  PqxdhPartyInSpecDomain cliAbortStderrBanners cliRun pqRecvInputs realPEParams rustPanicBanner
)
open BugInjection.Computational (BinaryRefinementRefuted)
open BugInjection.Proofs.Computational.Tier1b.WitnessCommon (pqParty_in_domain_of_reachable)
open BugInjection.Proofs.Computational.NatTail.SharedInitWitness (
  natBundleB natGA natMeA natStA1 natXA nat_init_spec nat_stA1_in_domain
)
open BugInjection.Proofs.Computational.NatTail.Bug35Witness (
  nat35Ck0 nat35Ct nat35IdA nat35IdB nat35InnerSm nat35Mk nat35MsgBytes nat35MsgBytes_len
  nat35Plaintext nat35Proto nat35_init_spec nat35_tryFrom_ok
  natWhisperContent natWhisperMac natWhisper_tryDecryptFromRecord_ok
)

/-! ## 1. Unmatched-Abort `recv` Whisper Refutation Carrier -/

theorem binaryRefinementRefuted_of_recv_whisper_unmatched {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (c : List (BitVec 8)) (hcLen : c.length < 2 ^ 32) (rc : BitVec 256)
    (hNone : cliRun elf (pqRecvInputs realPEParams st (wireWhisper :: c) rc) = none)
    (hNoStuck : ¬ CliReachesSampleNttStuck elf
      (pqRecvInputs realPEParams st (wireWhisper :: c) rc)) :
    BinaryRefinementRefuted bytes :=
  BugInjection.Proofs.Computational.Tier1b.WitnessCommon.binaryRefinementRefuted_of_recv_whisper_unmatched
    hParse st hDom c hcLen rc hNone hNoStuck

/-! ## 2. Step-1 Whisper Receive (`nat37GA2` / `nat37StA2`) -/

@[expose] noncomputable def nat37Ck0 : BitVec 256 := nat35Ck0
@[expose] noncomputable def nat37IdA : IdentityKey := nat35IdA
@[expose] noncomputable def nat37IdB : IdentityKey := nat35IdB
@[expose] noncomputable def nat37Mk : CryptoGames.LibsignalSession.MessageKeys := nat35Mk
@[expose] noncomputable def nat37Ct : List (BitVec 8) := nat35Ct
@[expose] noncomputable def nat37Proto : ProtoSignalMessage := nat35Proto
@[expose] noncomputable def nat37Content : List (BitVec 8) := natWhisperContent 0x44#8
@[expose] noncomputable def nat37Mac : List (BitVec 8) := natWhisperMac 0x44#8
@[expose] noncomputable def nat37MsgBytes : List (BitVec 8) := nat35MsgBytes
@[expose] noncomputable def nat37InnerSm : SignalMessage := nat35InnerSm

theorem nat37MsgBytes_len : 9 ≤ nat37MsgBytes.length ∧ nat37MsgBytes.length ≤ 300 :=
  nat35MsgBytes_len

theorem nat37_tryFrom_ok :
    SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec nat37MsgBytes =
      .ok nat37InnerSm :=
  nat35_tryFrom_ok

/-- Step-1 whisper decryption of `nat37InnerSm` on `natGA.session` succeeds and advances
the receiver chain for `⟨natBundleB.spkPub⟩` to `index = 1#32` with empty skipped keys. -/
theorem nat37_step1_whisper_ok :
    ∃ s' ck1,
      SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
        nat37InnerSm .whisper 0#256 natGA.session = (.ok nat35Plaintext, s') ∧
      s'.version = currentVersion.zeroExtend 32 ∧
      s'.receiverChains =
        [{ senderRatchetKey := ⟨natBundleB.spkPub⟩
           chainKey := some { key := ck1, index := 1#32 }
           messageKeys := [] }] := by
  obtain ⟨s', ck1, h, hv, _, hrc⟩ := natWhisper_tryDecryptFromRecord_ok 0x44#8 .whisper
  exact ⟨s', ck1, h, hv, hrc⟩

/-- Step-1 post-receive session state (`chainKey.index = 1#32` on `⟨natBundleB.spkPub⟩`). -/
@[expose] noncomputable def nat37Sess2 : SessionState Bytes :=
  Classical.choose nat37_step1_whisper_ok

theorem nat37Sess2_spec :
    ∃ ck1,
      SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
        nat37InnerSm .whisper 0#256 natGA.session = (.ok nat35Plaintext, nat37Sess2) ∧
      nat37Sess2.version = currentVersion.zeroExtend 32 ∧
      nat37Sess2.receiverChains =
        [{ senderRatchetKey := ⟨natBundleB.spkPub⟩
           chainKey := some { key := ck1, index := 1#32 }
           messageKeys := [] }] :=
  Classical.choose_spec nat37_step1_whisper_ok

/-- Step-1 post-receive ghost state (`nat37GA2`). -/
@[expose] noncomputable def nat37GA2 : GhostState Bytes :=
  { natGA with
    session := nat37Sess2
    chainEpochs := natGA.chainEpochs.drop (natGA.chainEpochs.length - 1) }

theorem nat37_params_receive_ok :
    ∃ r, (pqxdhSessionParams realPEParams).receive natGA nat37MsgBytes 0#256 =
      some (nat37GA2, r) := by
  obtain ⟨_, _, _, _, hsess⟩ := nat35_init_spec
  obtain ⟨_, htry, _, hrcs⟩ := nat37Sess2_spec
  unfold CryptoGames.LibsignalSession.Params.receive
  change ∃ r, (match SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec
      nat37MsgBytes with | .error _ => none | .ok msg => _) = some (nat37GA2, r)
  rw [nat37_tryFrom_ok]; dsimp only
  rw [show (pqxdhSessionParams realPEParams).C = realPEParams.C from rfl,
      show (pqxdhSessionParams realPEParams).spqr = pqxdhSpqrSession realPEParams from rfl, htry]
  dsimp only
  have hrc_nz : ¬ (CryptoGames.LibsignalSession.maxReceiverChains = 0) := by decide
  have hidx : natGA.session.receiverChains.findIdx?
      (·.senderRatchetKey == nat37InnerSm.senderRatchetKey) = some 0 := by
    rw [hsess]; dsimp only [nat37InnerSm, nat35InnerSm,
      BugInjection.Proofs.Computational.NatTail.Bug35Witness.natWhisperInnerSm,
      SessionState.new, SessionState.addReceiverChain,
      SessionState.setSenderChain, SessionState.setUnacknowledgedPreKeyMessage]
    simp [List.findIdx?, List.findIdx?.go, hrc_nz]
  rw [hidx, show nat37Sess2.receiverChains.length = 1 by rw [hrcs]; rfl]
  exact ⟨_, rfl⟩

/-- `nat37GA2` is reachable under `ReachablePqxdhSession realPEParams`. -/
theorem nat37_reach : ReachablePqxdhSession realPEParams natMeA natXA nat37GA2 := by
  obtain ⟨hsessA1, _, _⟩ := nat_stA1_in_domain
  obtain ⟨_, _, hlen_lt⟩ := hsessA1 natXA natGA rfl
  obtain ⟨_, _, _, _, hinitEq, _, _, _⟩ := nat_init_spec
  obtain ⟨_, hrec⟩ := nat37_params_receive_ok
  exact ReachablePqxdhSession.recv
    (ReachablePqxdhSession.initiate _ .A natMeA natBundleB _ natXA natGA hinitEq) hlen_lt hrec

/-- Alice's post-receive `PqParty` state for `Natural/Bug37`. -/
@[expose] noncomputable def nat37StA2 : PqParty :=
  { natStA1 with session := some (natXA, nat37GA2) }

/-- `nat37StA2` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem nat37_stA2_in_domain : PqxdhPartyInSpecDomain realPEParams nat37StA2 := by
  obtain ⟨_, _, _, hparty, _⟩ := nat35_init_spec
  exact pqParty_in_domain_of_reachable .A natMeA ⟨⟨natBundleB.idPub⟩⟩ natXA nat37GA2
    nat37_reach hparty

/-- Concrete `recv` CLI input for `Natural/Bug37` (replaying `2 || nat37MsgBytes` on `nat37StA2`). -/
@[expose] noncomputable def nat37RecvInp : Inputs :=
  pqRecvInputs realPEParams nat37StA2 (wireWhisper :: nat37MsgBytes) 0#256

theorem nat37MsgBytes_lt_pow32 : nat37MsgBytes.length < 2 ^ 32 := by
  have := nat37MsgBytes_len.2; omega

/-! ## 3. Exact `Bug37` Panic Banner & Unmatched-Outcome Separation -/

/-- Exact stderr banner emitted by `Natural/Bug37`'s checked-underflow panic at
`vendor/libsignal/rust/protocol/src/double_ratchet.rs:213:20`. -/
@[expose] def nat37PanicBanner : List (BitVec 8) :=
  rustPanicBanner "vendor/libsignal/rust/protocol/src/double_ratchet.rs:213:20"
    "attempt to subtract with overflow"

private theorem rustPanicBanner_ne_of_loc {loc1 msg1 loc2 msg2 : String} (k : Nat)
    (hk1 : k < loc1.toList.length) (hk2 : k < loc2.toList.length)
    (h : ((loc1.toList.drop k).head?.map fun c => BitVec.ofNat 8 c.toNat) ≠
         ((loc2.toList.drop k).head?.map fun c => BitVec.ofNat 8 c.toNat)) :
    rustPanicBanner loc1 msg1 ≠ rustPanicBanner loc2 msg2 := by
  intro heq
  unfold rustPanicBanner at heq
  simp only [Arm64.Process.bytesOfString, String.toList_append, List.map_append,
    List.append_assoc] at heq
  have hdrop := congrArg (fun l => (l.drop k).head?) (List.append_cancel_left heq)
  rw [List.drop_append_of_le_length (by simp; omega),
      List.drop_append_of_le_length (by simp; omega),
      ← List.map_drop, ← List.map_drop,
      List.head?_append_of_ne_nil _ (by simp [List.drop_eq_nil_iff]; omega),
      List.head?_append_of_ne_nil _ (by simp [List.drop_eq_nil_iff]; omega),
      List.head?_map, List.head?_map] at hdrop
  exact h hdrop

/-- `nat37PanicBanner` is not in the trusted allowlist `cliAbortStderrBanners`. -/
theorem nat37PanicBanner_not_mem : nat37PanicBanner ∉ cliAbortStderrBanners := by
  intro h
  simp only [nat37PanicBanner, cliAbortStderrBanners, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  · exact rustPanicBanner_ne_of_loc 53 (by decide) (by decide) (by decide) h
  · exact rustPanicBanner_ne_of_loc 53 (by decide) (by decide) (by decide) h
  · exact rustPanicBanner_ne_of_loc 35 (by decide) (by decide) (by decide) h
  · exact rustPanicBanner_ne_of_loc 0 (by decide) (by decide) (by decide) h
  · exact rustPanicBanner_ne_of_loc 0 (by decide) (by decide) (by decide) h
  · exact rustPanicBanner_ne_of_loc 0 (by decide) (by decide) (by decide) h
  · exact rustPanicBanner_ne_of_loc 0 (by decide) (by decide) (by decide) h
  · exact rustPanicBanner_ne_of_loc 0 (by decide) (by decide) (by decide) h

/-- A `SIGABRT` process outcome with stderr `nat37PanicBanner` matches NO `Outcome`. -/
theorem nat37_unmatched_outcome (o : Outcome) (out : ProcessOutcome)
    (hsig : out.signal = some 6) (herr : out.stderr = nat37PanicBanner) :
    ¬ OutcomeMatchesProcess o out := by
  cases o with
  | exited code stdout files =>
    intro h; simp only [OutcomeMatchesProcess] at h; rw [hsig] at h; cases h.1
  | aborted =>
    intro h; simp only [OutcomeMatchesProcess] at h; rw [herr] at h
    exact nat37PanicBanner_not_mem h.2.2.2

end BugInjection.Proofs.Computational.NatTail.Bug37Witness
