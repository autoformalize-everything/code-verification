/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTieAuxPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.RngG.R3ModelInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Hooks2.BridgeXPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.SR.SendSpecWPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SessionPrimsPure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoAPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.RecvDecStepRatchetDHaPure
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Refinement.X25519Covered -- shake: keep

/-!
# Normalized Pre-Decrypt `StateRel`, DH-Ratchet Lift, and `AcceptTieD`

Defines `RpkDHa.rpkSessionNorm`, lifts `stateRel_and_consumeMessageKey_of_dhRatchetStep_tr` across
`rpkSessionNorm`, defines `AcceptD.AcceptTieD`, and proves `rpkN_stateRel_norm`.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.RpkDHa

cref_open
open DY.Libsignal.TripleRatchet
open DY.Libsignal.Refinement (sha256CompressFunction ExternCryptoLawsHold)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoProofLib.Refinement (ExternInterpretation)
open Proofs.libsignal.Hooks2
open Symbolic.Swarm.CREF.CliPure.RpkCli (pinCoins)
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec)
open Proofs.libsignal.RngG.R3 Proofs.libsignal.RngG.CliPure.R3
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.RecvDec (trDhRatchetState)

/-- Replaces the sender chain's public key in `s` with `P` and sets `previousCounter := 0`. -/
@[expose] def rpkSessionNorm (P : PublicKey) (s : Session (List (BitVec 8))) :
    Session (List (BitVec 8)) :=
  { s with
    state :=
      { s.state with
        previousCounter := 0
        senderChain := s.state.senderChain.map fun sc =>
          { sc with ratchetKey := { sc.ratchetKey with publicKey := P } } } }

private theorem rpkD_dhRatchetStep_norm {C : Crypto} {their : PublicKey} {coins : BitVec 256}
    {s : Session (List (BitVec 8))} {r1 : RatchetState} {ck : ChainKey} (P : PublicKey)
    (hok : Mut.exec (RatchetState.dhRatchetStep C their coins)
      (ratchetStateOf s.state) = (.ok ck, r1)) :
    Mut.exec (RatchetState.dhRatchetStep C their coins)
      (ratchetStateOf (rpkSessionNorm P s).state) = (.ok ck, r1) := by
  obtain ⟨sc, newRk, finalRk, sck, hsc0, hrc1, hrc2, hr1⟩ := dhRatchetStep_ok_inv hok
  subst hr1
  dsimp only [ratchetStateOf, rpkSessionNorm] at hsc0 hrc1 ⊢
  rw [hsc0, Option.map_some]
  unfold RatchetState.dhRatchetStep RatchetState.takeRootKey Mut.exec
  simp [hrc1, hrc2, liftE, ExceptT.run, ExceptT.bind, ExceptT.bindCont, ExceptT.mk, StateT.run,
    StateT.bind, bind, get, getThe, MonadStateOf.get, StateT.get, modifyGet,
    MonadStateOf.modifyGet, StateT.modifyGet, pure, ExceptT.pure, StateT.pure, Functor.map,
    StateT.map, ExceptT.lift, liftM, monadLift, MonadLift.monadLift, modify]

/-- Establishes post-step `StateRel` and `consumeMessageKey` properties for `dhRatchetStep` on `s`
from `StateRel` on the normalized session `rpkSessionNorm P s`. -/
theorem rpkD_stateRel_and_consumeMessageKey_of_dhRatchetStep
    (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (hEquations : ExternCryptoLawsHold interpretation)
    (E D : CryptoGames.CBC.AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block := fun _ b => b)
    {st : TRState} {s : Session (List (BitVec 8))} (P : PublicKey)
    (hrel : StateRel interpretation S g st (sessionToRecordRec (rpkSessionNorm P s)))
    (hRkLen : (gamma interpretation S g st.rk).length = 32)
    (hDhsLen : (gamma interpretation S g st.dhs).length = 32)
    (hCkLens : ∀ c ∈ st.recv, (gamma interpretation S g c.chainKey).length = 32)
    {their : PublicKey} {pk : DY.Bytes} {counter : BitVec 32}
    (hTheir : their = ⟨vec32 (gamma interpretation S g pk)⟩)
    (hPkLen : (gamma interpretation S g pk).length = 32)
    {rngIdx : Nat} {rngBytes : List (BitVec 8)} (hRng : g.σ rngIdx 32 = rngBytes)
    (hRngLen : rngBytes.length = 32)
    {spqr' : DY.Bytes} {newPqrState : List (BitVec 8)}
    (hspqr' : gamma interpretation S g spqr' = newPqrState)
    {ck_r ck_adv ck_next : ChainKey} {r1 r_adv r2 : RatchetState}
    (hFindNone : (ratchetStateOf s.state).findReceiverChainKey their = .ok none)
    (hStep : Mut.exec
        (RatchetState.dhRatchetStep (cryptoOf' interpretation E D) their (pinCoins (some rngBytes)))
        (ratchetStateOf s.state) = (.ok ck_r, r1))
    (hNotLt : ¬ (counter < ck_r.index))
    (hJump : (counter - ck_r.index).toNat ≤ CryptoGames.LibsignalSession.maxForwardJumps)
    (hAdv : Mut.exec (RatchetState.advanceChain (sha256CompressFunction interpretation)
          their counter (counter - ck_r.index).toNat ck_r) r1 = (.ok ck_adv, r_adv))
    (hNext : ck_adv.nextChainKey (sha256CompressFunction interpretation) = .ok ck_next)
    (hSet : Mut.exec (RatchetState.setReceiverChainKey their ck_next) r_adv = (.ok (), r2)) :
    let F := sha256CompressFunction interpretation
    let msgCounter := UInt32.ofBitVec counter
    let (st1, c) := trDhRatchetState st pk rngIdx
    findRecvChain st.recv pk = none ∧
    ∃ (mks' : List MessageKeyGenerator) (seed : DY.Bytes) (c' : RecvChain),
      consumeMessageKey c msgCounter = some (seed, c') ∧
      (ck_adv.messageKeys F).seed = gamma interpretation S g seed ∧
      (ck_adv.messageKeys F).counter = counter ∧
      c'.ratchetKey = pk ∧ c'.rIdx = st.rIdx + 2 ∧ c.index = 0 ∧ c.rIdx = st.rIdx + 2 ∧
      r2 = { r1 with
        receiverChains := r1.receiverChains.set (r1.receiverChains.length - 1)
          { senderRatchetKey := their, chainKey := some ck_next, messageKeys := mks' } } ∧
      StateRel interpretation S g { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }
        (sessionToRecordRec
          { s with
            state :=
              { s.state with
                rootKey := r2.rootKey, previousCounter := r2.previousCounter,
                senderChain := r2.senderChain, receiverChains := r2.receiverChains,
                pqRatchetState := newPqrState, pendingPreKey := false }
            pendingPreKey := none, pendingKyberPreKey := none }) ∧
      (∀ rc ∈ r2.receiverChains, rc ∈ s.state.receiverChains ∨
        rc = { senderRatchetKey := their, chainKey := some ck_next, messageKeys := mks' }) ∧
      (∀ k ∈ mks', ∃ j < msgCounter.toNat - c.index.toNat,
          k.counter = c.index.toBitVec + BitVec.ofNat 32 j ∧
          UInt32.ofBitVec k.counter = c.index + UInt32.ofNat j ∧
          UInt32.ofBitVec k.counter ≠ msgCounter ∧
          k.seed = gamma interpretation S g (kdfCk (chainKeyAt c.chainKey j)).2 ∧
          k.seed.length = 32) :=
  TR.RecvDecStep.stateRel_and_consumeMessageKey_of_dhRatchetStep_tr
    interpretation S g hEquations E D hrel hRkLen hDhsLen hCkLens hTheir hPkLen hRng hRngLen
    hspqr' (s := rpkSessionNorm P s) hFindNone (rpkD_dhRatchetStep_norm P hStep) hNotLt hJump
    hAdv hNext hSet

end Symbolic.Swarm.CREF.CliPure.RpkDHa

namespace Symbolic.Swarm.CREF.CliPure.AcceptD

cref_open
open CryptoGames CryptoGames.LibsignalSession
open CryptoVerification CryptoVerification.LibsignalTripleRatchet
open CryptoProofLib.Refinement
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (StateAndMessage)
open DY.Libsignal.Refinement (sha256CompressFunction)
open DY.Libsignal.PQXDH
open Proofs.libsignal.SR (interpW)
open Symbolic.Swarm.CREF.CliPure (AcceptRecTie AcceptSt0ModelInvs pureSpqrEmptyAsNone)
open Symbolic.Swarm.CREF.CliPure.RpkCli (pureCoinsOf)

/-- Tie between the pre-decrypt session `st0`, post-decrypt session `st'`, random draw `d`,
plaintext `pt`, and encoded record `sm` for an accepting pre-key call. -/
@[expose] def AcceptTieD (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (p : PreKeyFields) (d pt : HwBytes) (sm : StateAndMessage) : Prop :=
  ∃ (st0 st' : SessionState HwBytes) (expected : Option HwBytes),
    AcceptRecTie r p (p.baseKey.take 33) st' sm ∧
    AcceptSt0ModelInvs interpretation r p st0 ∧
    (∀ sc, st0.senderChain = some sc → sc.ratchetKey.privateKey.bytes = List.Vector.ofFn (fun i =>
        (DY.Libsignal.TripleRatchet.Refinement.clamp (secretBytes r 2)).getD i.val 0#8)) ∧
    Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
        (Proofs.libsignal.Hooks2.cryptoOf' interpretation) (interpW interpretation)
        (pureSpqrEmptyAsNone (sha256CompressFunction interpretation)
          (Symbolic.Swarm.SHARED.HookAuth.mlkemOf interpretation)
          (Symbolic.Swarm.SHARED.HookAuth.hmacFnOf interpretation))
        expected p.inner .preKey (pureCoinsOf d)) st0 = (.ok pt, st')

end Symbolic.Swarm.CREF.CliPure.AcceptD

namespace Symbolic.Swarm.CREF.CliPure

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec)

/-- Bob's signed pre-key public key as a `PublicKey`, matching `dhPk (setupSecret r 2)` under
`gamma`. -/
@[expose] def rpkSpkPub (interpretation : ExternInterpretation) (r : ProtocolSetup) :
    CryptoGames.LibsignalSession.PublicKey :=
  ⟨DY.Libsignal.TripleRatchet.Refinement.vec32 ((interpretation
      DY.Libsignal.Refinement.x25519PublicKeySymbol
      [DY.Libsignal.TripleRatchet.Refinement.clamp (secretBytes r 2)]).getD [])⟩

theorem rpkSpkPub_serialize {interpretation : ExternInterpretation}
    (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold interpretation) (r : ProtocolSetup) :
    (rpkSpkPub interpretation r).serialize =
      TR.serializedKey ((interpretation DY.Libsignal.Refinement.x25519PublicKeySymbol
        [DY.Libsignal.TripleRatchet.Refinement.clamp (secretBytes r 2)]).getD []) :=
  congrArg (0x05#8 :: ·) (Proofs.libsignal.RngG.CliPure.DecCrypto.vec32_toList_of_length_eq_32 _
    (hEq.x25519_public_key_length _))

theorem rpkN_acceptSt0ModelInvs_norm {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {p : PreKeyFields}
    {s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8))}
    (P : CryptoGames.LibsignalSession.PublicKey)
    (hinv : AcceptSt0ModelInvs interpretation r p s.state) :
    AcceptSt0ModelInvs interpretation r p (RpkDHa.rpkSessionNorm P s).state := by
  obtain ⟨ct_wire, hver, hrc, hct, hlen, hbase, hmsg, hrem, hloc, hrk, ⟨_, hsc⟩, hpq⟩ := hinv
  exact ⟨ct_wire, hver, hrc, hct, hlen, hbase, hmsg, hrem, hloc, hrk,
    ⟨P, by show s.state.senderChain.map _ = _; rw [hsc]; rfl⟩, hpq⟩

/-- Normalized form of `rpkTie_stateRel_init` on `RpkDHa.rpkSessionNorm`, discharging the sender
ratchet public key and `previousCounter = 0` obligations directly. -/
theorem rpkN_stateRel_norm {interpretation : ExternInterpretation}
    (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold interpretation)
    {r : ProtocolSetup} (hwf : ProtocolSetupWF r) {S : OpaqueSymbolSemantics}
    (hInit : S.init = Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interpretation)
    {g : Ghost} (hCompat : GhostAndSemMatchSetup interpretation r S g)
    {b : HwBytes} {p : PreKeyFields} (hp : parsePreKeyWire b = some p)
    {ms : List Move} {x : PreKeyRep} (hx : x ∈ preKeyRepresentations interpretation r S g ms b)
    (hnk : ¬ KyberMismatchOn interpretation r S g p x)
    {keys : PQXDH.HandshakeKeys} (hkeys : TR.bobKeys r p x = some keys)
    {s : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8))}
    (hinv : AcceptSt0ModelInvs interpretation r p s.state) (rt : DY.Bytes) :
    TR.StateRel interpretation S g
      { peer := r.alice, myIk := PQXDH.serializedIk (DY.DiffieHellman.dhPk (setupSecret r 1)),
        peerIk := PQXDH.serializedIk (setupPublic r 0), rk := keys.rk, dhs := setupSecret r 2,
        cks := keys.ck, ns := 0, pn := 0,
        sid := DY.Concat.concat (DY.X25519.normalizeX25519Key rt) keys.rk,
        initiator := false, rIdx := 0, recv := [],
        spqr := DY.Spqr.spqrInit keys.pqr DY.Libsignal.TripleRatchet.spqrB2A }
      (sessionToRecordRec (RpkDHa.rpkSessionNorm (rpkSpkPub interpretation r) s)) := by
  refine rpkTie_stateRel_init hEq hwf hInit hCompat hp hx hnk hkeys
    (rpkN_acceptSt0ModelInvs_norm (rpkSpkPub interpretation r) hinv) ?_ rfl rt _ rfl
  intro sc hsc
  change s.state.senderChain.map _ = some sc at hsc
  rcases hsc0 : s.state.senderChain with _ | sc0
  · rw [hsc0] at hsc; cases hsc
  · rw [hsc0, Option.map_some] at hsc; cases hsc; exact rpkSpkPub_serialize hEq r

end Symbolic.Swarm.CREF.CliPure
