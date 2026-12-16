/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import BugInjection.Proofs.Computational.Tier1a.FsEquiv

/-!
# Tier 1a (`BinaryRefinementRefuted`) Reusable Computational Disproof Bridge

Pure `LibsignalBinary`-only bridge lifting concrete `cliRun` execution witnesses
on a mutant `libsignal-cli` ELF directly into `BinaryRefinementRefuted`:
1. `dummyUnreached`: trivial inhabitant of `UnreachedPqxdhPrimitives`.
2. Direct single-call refutation lemmas (`refute_direct_send`,
   `refute_direct_recvWhisper`, `refute_direct_recvPrekey`,
   `refute_direct_recvPrekey_accept_vs_reject`, `refute_direct_recvPrekey_noMatch`).
3. `pqRecvPrekeyModel_none_of_highbit_baseKey`: clean-spec rejection of
   non-canonical high-bit `baseKey` pre-key messages.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.RefinementBridge

open Arm64.Process (ElfImage)
open BugInjection.Computational (
  BinaryRefinementRefuted binaryRefinementRefuted_of_not_correct
)
open CryptoGames.LibsignalSession (GhostState SignalMessage)
open CryptoVerification.E2E (
  Bytes PEParams PreKeyMessageFields RecordExtras UnreachedPqxdhPrimitives
  acceptInput blockLevelPrims modelPrims recvPrekeyState vecU8 wirePrekey wireWhisper
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  CliRun Inputs Outcome OutcomeMatchesModelExceptPath OutcomeOrExcusedAbort
  PqParty PqSessionMatches PqxdhPartyInSpecDomain cliRun maxPlaintextBytes
  partyAddress pqRecvInputs pqRecvPrekeyModel pqRecvWhisperModel pqSendInputs
  pqSendModel pqxdhExpectedOutcome preKeysNamedBy realPEParams sessionFile stdinCapBytes
)

/-! ## 1. Core Tier 1a Elimination -/

/-- Trivial inhabitant of `UnreachedPqxdhPrimitives` (sufficient to instantiate
the universally quantified `X` in `CliPqxdhElfCorrect`). -/
def dummyUnreached : UnreachedPqxdhPrimitives where
  sigPkGen := fun _ => []
  sigSign := fun _ _ _ => []
  scalarMul := fun _ _ => []
  scalarAdd := fun _ _ => []
  kemKeyGen := fun _ => ([], [])
  pow8 := fun _ => []
  isValidDhTriple := fun _ _ _ => false

private theorem outcomeOrExcusedAbort_of_some {exc : Inputs → Prop} {run : CliRun}
    {i : Inputs} {P : Outcome → Prop} {o : Outcome}
    (h : OutcomeOrExcusedAbort exc run i P) (hrun : run i = some o) : P o := by
  rcases h with ⟨o', hrun', hp⟩ | ⟨hnone, _⟩
  · exact Option.some.inj (hrun'.symm.trans hrun) ▸ hp
  · rw [hrun] at hnone; cases hnone

/-! ## 2. Direct Single-Call Refutation Lemmas -/

/-- Single-call Tier 1a refutation via `send` (`m.length ≤ maxPlaintextBytes`). -/
theorem refute_direct_send {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64)
    (hlen : m.length ≤ maxPlaintextBytes) {o : Outcome}
    (hrun : cliRun elf (pqSendInputs realPEParams st m r) = some o)
    (hne : o ≠ pqxdhExpectedOutcome realPEParams
      (pqSendInputs realPEParams st m r) (pqSendModel realPEParams st m r.toList)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse fun hCorr => ?_
  have hlt : m.length < 2 ^ 32 := by unfold maxPlaintextBytes at hlen; omega
  have hns : ¬ (m.length > stdinCapBytes) := by
    unfold maxPlaintextBytes stdinCapBytes at *; omega
  have hnm : ¬ (m.length > maxPlaintextBytes) := Nat.not_lt.mpr hlen
  have ho := outcomeOrExcusedAbort_of_some
    (((hCorr dummyUnreached).1 st hdom).2.1 m r hlt) hrun
  simp only [hns, hnm, ↓reduceIte] at ho; exact hne ho

/-- Single-call Tier 1a refutation via whisper `recv` (`2 ‖ c`). -/
theorem refute_direct_recvWhisper {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (c : List (BitVec 8)) (rc : BitVec 256)
    (hlen : (wireWhisper :: c).length ≤ stdinCapBytes) {o : Outcome}
    (hrun : cliRun elf (pqRecvInputs realPEParams st (wireWhisper :: c) rc) = some o)
    (hne : o ≠ pqxdhExpectedOutcome realPEParams
      (pqRecvInputs realPEParams st (wireWhisper :: c) rc)
      (pqRecvWhisperModel realPEParams st c rc)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse fun hCorr => ?_
  have hlt : c.length < 2 ^ 32 := by
    simp only [List.length_cons, stdinCapBytes] at hlen; omega
  have hns : ¬ ((wireWhisper :: c).length > stdinCapBytes) := Nat.not_lt.mpr hlen
  have ho := outcomeOrExcusedAbort_of_some
    (((hCorr dummyUnreached).1 st hdom).2.2.1 c rc hlt) hrun
  simp only [hns, ↓reduceIte] at ho; exact hne ho

/-- Single-call Tier 1a refutation via pre-key `recv` (`3 ‖ m.bytes`, no session
or matching session). -/
theorem refute_direct_recvPrekey {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (X : UnreachedPqxdhPrimitives) (st : PqParty)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (m : PreKeyMessageFields) (rc : BitVec 256)
    (hinner : m.inner.length + 2048 < 2 ^ 32)
    (hcap : (wirePrekey :: m.bytes).length ≤ stdinCapBytes)
    (hmatch : ∀ x g, st.session = some (x, g) → PqSessionMatches x g m) {o : Outcome}
    (hrun : cliRun elf (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc) = some o)
    (hne : o ≠ pqxdhExpectedOutcome realPEParams
      (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc)
      (pqRecvPrekeyModel X realPEParams st m rc)) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse fun hCorr => ?_
  have hns : ¬ ((wirePrekey :: m.bytes).length > stdinCapBytes) := Nat.not_lt.mpr hcap
  have ho := outcomeOrExcusedAbort_of_some
    (((hCorr X).1 st hdom).2.2.2.1 m rc hinner hmatch) hrun
  simp only [hns, ↓reduceIte] at ho; exact hne ho

/-- Single-call Tier 1a refutation when mutant accepts (`exit 0`) a pre-key
message that clean `pqRecvPrekeyModel` rejects (`some none`, i.e. `exit 1`). -/
theorem refute_direct_recvPrekey_accept_vs_reject
    {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (X : UnreachedPqxdhPrimitives) (st : PqParty)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    (m : PreKeyMessageFields) (rc : BitVec 256)
    (hinner : m.inner.length + 2048 < 2 ^ 32)
    (hcap : (wirePrekey :: m.bytes).length ≤ stdinCapBytes)
    (hmatch : ∀ x g, st.session = some (x, g) → PqSessionMatches x g m)
    (hrej : pqRecvPrekeyModel X realPEParams st m rc = some none)
    {out : List (BitVec 8)} {fs : String → Option (List (BitVec 8))}
    (hrun : cliRun elf (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc) =
      some (.exited 0 out fs)) :
    BinaryRefinementRefuted bytes := by
  refine refute_direct_recvPrekey hParse X st hdom m rc hinner hcap hmatch hrun ?_
  rw [hrej]; intro heq; cases heq

/-- Single-call Tier 1a refutation via non-matching pre-key `recv`
(`CliSpecPqxdhNoMatchOrExcusedAbort`). -/
theorem refute_direct_recvPrekey_noMatch {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (X : UnreachedPqxdhPrimitives) (st : PqParty)
    (hdom : PqxdhPartyInSpecDomain realPEParams st)
    {x : RecordExtras} {g : GhostState Bytes} (hsess : st.session = some (x, g))
    (m : PreKeyMessageFields) (rc : BitVec 256)
    (hinner : m.inner.length + 2048 < 2 ^ 32)
    (hcap : (wirePrekey :: m.bytes).length ≤ stdinCapBytes)
    (hnomatch : ¬ PqSessionMatches x g m) {o : Outcome}
    (hrun : cliRun elf (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc) = some o)
    (hbad : ¬ OutcomeMatchesModelExceptPath realPEParams
      (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc)
      (sessionFile (partyAddress st.party.other))
      (pqRecvPrekeyModel X realPEParams { st with session := none } m rc) o) :
    BinaryRefinementRefuted bytes := by
  refine binaryRefinementRefuted_of_not_correct hParse fun hCorr => ?_
  have hns : ¬ ((wirePrekey :: m.bytes).length > stdinCapBytes) := Nat.not_lt.mpr hcap
  have ho := outcomeOrExcusedAbort_of_some
    ((hCorr X).2.1 st hdom x g hsess m rc hinner hnomatch) hrun
  simp only [hns, ↓reduceIte] at ho; exact hbad ho

/-! ## 3. Clean-Spec High-Bit `baseKey` Rejection -/

private theorem acceptKeys_none_of_isCanonical_false
    (P : SignalPqxdh.Primitives) (inp : SignalPqxdh.AcceptKeysInput)
    (hcf : P.isCanonical inp.hdr.ekAPk = false) :
    SignalPqxdh.Model.acceptKeys P inp = none := by
  unfold SignalPqxdh.Model.acceptKeys
  cases inp.trustedPeer <;> cases inp.replayOk <;>
    cases (inp.hdr.ikAPk.length == 32) <;> cases (inp.hdr.ekAPk.length == 32) <;> try rfl
  simp only [guard, pure, Option.bind_eq_bind, Option.bind_some, hcf,
    Bool.false_eq_true, ↓reduceIte, Alternative.failure, Option.bind_none]

/-- Any pre-key message whose `baseKey` has bit 7 of byte 31 set (`& 0x80 ≠ 0`)
is unconditionally rejected (`some none`) by clean `pqRecvPrekeyModel` when
`st.session = none` — catching both `Historical/SmallSubgroup` and `Natural/Bug03`. -/
theorem pqRecvPrekeyModel_none_of_highbit_baseKey
    (X : UnreachedPqxdhPrimitives) (W : PEParams) (st : PqParty)
    (hsess : st.session = none) (m : PreKeyMessageFields) (rc : BitVec 256)
    (hbit : (m.baseKey.toList.getD 31 0#8 &&& 0x80#8) ≠ 0#8) :
    pqRecvPrekeyModel X W st m rc = some none := by
  unfold pqRecvPrekeyModel
  cases SignalMessage.tryFrom protoSignalCodec m.inner with
  | error _ => rfl
  | ok inner =>
    dsimp only; split
    · rfl
    · rw [hsess]
      cases preKeysNamedBy st m with
      | none => rfl
      | some k =>
        dsimp only
        have hget : ((vecU8 m.baseKey).getD 31 0 &&& 0x80) ≠ 0 := by
          unfold vecU8 CryptoVerification.E2E.toU8
          have hlen : 31 < m.baseKey.toList.length := by simp
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen] at hbit
          simp only [Option.getD_some, List.getElem_map] at hbit ⊢
          intro heq; exact hbit (by simpa using congrArg UInt8.toBitVec heq)
        have hcan : (modelPrims X W).isCanonical (acceptInput W st.me k m).hdr.ekAPk = false := by
          let B := blockLevelPrims X W
          let B1 : SignalPqxdh.Primitives := { B with sha512 := SignalPqxdh.sha512Ref B }
          change SignalPqxdh.isCanonicalRef B1 (vecU8 m.baseKey) = false
          unfold SignalPqxdh.isCanonicalRef
          simp only [beq_false_of_ne hget, Bool.and_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte]
        have hacc := acceptKeys_none_of_isCanonical_false (modelPrims X W)
          (acceptInput W st.me k m) hcan
        have hrec : recvPrekeyState X W st.party st.me k m rc = some none := by
          unfold recvPrekeyState
          cases SignalMessage.tryFrom protoSignalCodec m.inner with
          | error _ => rfl
          | ok _ => dsimp only; split <;> [rfl; rw [hacc]]
        rw [hrec]

end BugInjection.Proofs.Computational.Tier1a.RefinementBridge
