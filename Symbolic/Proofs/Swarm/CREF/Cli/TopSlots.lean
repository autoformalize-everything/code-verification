/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateDir -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.InitiateDirAux
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
import Symbolic.Proofs.Swarm.CREF.Prelude

/-!
# Alice Directory-Invariant Bridges for CLI Slots

Defines `Slots.AliceInitPartyInv`, relates `PqPartyInv` and `PqDirInv` to `Slots.AliceInitPartyInv`
and `Slots.AliceDirState` for Alice's `init` calls, and proves injectivity of `HMAC.keyToBytes32`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.Cli
open Symbolic.Swarm.CREF.CliPure

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E
open CryptoVerification.SignalSession
open CryptoGames.HMAC (keyToBytes32)

namespace Slots

theorem bytesToVec_32_eq_vec32 {bs : HwBytes} (hbs : bs.length = 32) :
    Symbolic.Swarm.TRREF.SpqrSemOf.bytesToVec 32 bs = vec32 bs := by
  apply List.Vector.eq
  change (bs ++ List.replicate 32 0#8).take 32 = (vec32 bs).toList
  rw [List.take_append_of_le_length (Nat.le_of_eq hbs.symm),
    List.take_of_length_le (Nat.le_of_eq hbs), Proofs.libsignal.Hooks2.vec32_toList_of_length_32' bs hbs]

/-- Alice party-directory invariant matching `PqPartyInv` on `r.alice` without
assuming `FilesBounded` upfront. -/
structure AliceInitPartyInv (interp : ExternInterpretation) (P : PEParams)
    (r : ProtocolSetup) (d : DirectorySnapshot) (st : PqParty) : Prop where
  alice : AlicePqParty interp r st
  session_reach : ∀ x g, st.session = some (x, g) →
    (∃ g₀ : GhostState HwBytes, ReachablePqxdhSession P st.me x g₀ ∧
      g₀.party = g.party ∧ g₀.session = g.session) ∧
    g.party = st.party
  dir_eq : d = filesOf (encodeDir P st)

theorem AliceInitPartyInv.records_eq {interp : ExternInterpretation} {P : PEParams}
    (hagree : ModelAgree interp P) (hEq : ExternCryptoLawsHold interp)
    {r : ProtocolSetup} (hwf : ProtocolSetupWF r) {t : CliTurn} {st : PqParty}
    (hinv : AliceInitPartyInv interp P r (t.dirs r.alice) st) :
    t.records r r.alice = st.session.map fun (x, g) => encodeRecordUnderExtras (fun _ => x) g :=
  alicePqParty_records_eq hagree hEq hwf hinv.alice hinv.dir_eq

theorem AliceInitPartyInv.toAliceDirState_of_records_none
    {interp : ExternInterpretation} {P : PEParams} (hagree : ModelAgree interp P)
    (hEq : ExternCryptoLawsHold interp) {r : ProtocolSetup} (hwf : ProtocolSetupWF r)
    {t : CliTurn} {st : PqParty} (hinv : AliceInitPartyInv interp P r (t.dirs r.alice) st)
    (hrec : t.records r r.alice = none) :
    st.session = none ∧ AliceDirState interp P r (t.dirs r.alice) st := by
  have hsess : st.session = none := by
    rwa [hinv.records_eq hagree hEq hwf, Option.map_eq_none_iff] at hrec
  have hst_eq : st = aliceInitPqParty interp r := by
    cases st; cases hinv.alice; simp_all [aliceInitPqParty]
  exact ⟨hsess, ⟨hinv.alice, hst_eq ▸ wfPq_aliceInitPqParty hagree hEq hwf, hinv.dir_eq⟩⟩

end Slots

theorem slotsModelAgree_iff (interp : ExternInterpretation) (P : PEParams) :
    Slots.ModelAgree interp P ↔ ModelAgree interp P :=
  Iff.rfl

theorem aliceInitPartyInv_of_pqPartyInv {interp : ExternInterpretation} {P : PEParams}
    {r : ProtocolSetup} {accepted : List HwBytes} {st : PqParty} {d : DirectorySnapshot}
    (hext : ExternContractsHoldCli interp) (hwf : ProtocolSetupWF r)
    (hA : PqPartyInv interp P r accepted r.alice st d) :
    Slots.AliceInitPartyInv interp P r d st where
  alice := by
    obtain ⟨hsig, hot, hkot, hklr⟩ := hA.alice_stores rfl
    refine ⟨hA.party_eq.trans (partyOf_alice r), ?_, ?_, hsig, hot, hkot, hklr⟩
    · rw [hA.me_eq, show idSecret r r.alice = secretBytes r 0 by simp [idSecret, ProtocolSetup.ikASecBytes],
        show regIdOf r r.alice = r.regIdA by simp [regIdOf],
        Slots.bytesToVec_32_eq_vec32 (secretBytes_0_length hwf)]
    · rw [hA.peerId_eq, show peerIdSecret r r.alice = secretBytes r 1 by simp [peerIdSecret, ProtocolSetup.ikBSecBytes]]
      dsimp only [pubBytes]
      rw [Slots.bytesToVec_32_eq_vec32 (hext.1.x25519_public_key_length (clamp (secretBytes r 1)))]
  session_reach := hA.session_reach
  dir_eq := hA.dir_eq

theorem pqDirInv_update_alice {interp : ExternInterpretation} {P : PEParams}
    {r : ProtocolSetup} {t t' : CliTurn} {accepted : List HwBytes} {st' : PqParty}
    (hext : ExternContractsHoldCli interp) (hwf : ProtocolSetupWF r)
    (hDir : PqDirInv interp P r t accepted)
    (hdirs_other : ∀ q, q ≠ r.alice → t'.dirs q = t.dirs q) (hbobOff : t'.bobOff = t.bobOff)
    (hd' : Slots.AliceDirState interp P r (t'.dirs r.alice) st') :
    PqDirInv interp P r t' accepted := by
  have hA' : PqPartyInv interp P r accepted r.alice st' (t'.dirs r.alice) := by
    refine ⟨hd'.alice.party_eq.trans (partyOf_alice r).symm, ?_, ?_,
      fun _ => ⟨hd'.alice.signed_nil, hd'.alice.oneTime_nil,
        hd'.alice.kyberOneTime_nil, hd'.alice.kyberLastResort_nil⟩,
      fun hne => absurd rfl hne, fun x g hs => ⟨(hd'.wf.1 x g hs).1, (hd'.wf.1 x g hs).2.1⟩,
      hd'.dir_eq⟩
    · rw [hd'.alice.me_eq, show idSecret r r.alice = secretBytes r 0 by simp [idSecret, ProtocolSetup.ikASecBytes],
        show regIdOf r r.alice = r.regIdA by simp [regIdOf],
        Slots.bytesToVec_32_eq_vec32 (secretBytes_0_length hwf)]
    · rw [hd'.alice.peerId_eq, show peerIdSecret r r.alice = secretBytes r 1 by simp [peerIdSecret, ProtocolSetup.ikBSecBytes]]
      dsimp only [pubBytes]
      rw [Slots.bytesToVec_32_eq_vec32 (hext.1.x25519_public_key_length (clamp (secretBytes r 1)))]
  obtain ⟨_, ⟨stB, hB⟩, hoth⟩ := hDir
  exact ⟨⟨st', hA'⟩, ⟨stB, by rw [hbobOff, hdirs_other r.bob hwf.1.symm]; exact hB⟩,
    fun p ha hb => (hdirs_other p ha).trans (hoth p ha hb)⟩

theorem keyToBytes32_inj {a b : BitVec 256} (h : keyToBytes32 a = keyToBytes32 b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hj := congrArg (fun l => l[k / 8]?) h
  simp only [keyToBytes32, List.getElem?_ofFn, show k / 8 < 32 by omega, ↓reduceDIte,
    Option.some.injEq] at hj
  simpa only [BitVec.getLsbD_extractLsb', show k % 8 < 8 by omega, decide_true, Bool.true_and,
    show 8 * (k / 8) + k % 8 = k by omega] using congrArg (fun v => v.getLsbD (k % 8)) hj

end Symbolic.Swarm.CREF.Cli
