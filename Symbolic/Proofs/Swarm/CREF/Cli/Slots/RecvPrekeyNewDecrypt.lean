/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SessionPrimsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PureSessionBounds -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.SR.ModelW -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.SHARED.HookAuthPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
public import Symbolic.Proofs.LegacyFromInit.Statement
public import LibsignalBinary.UntrustedSpecs.Cli.AddressParamsDefs
import LibsignalBinary.UntrustedSpecs.Cli.AddressParams
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTieCrypto
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.SHARED.HmacLen
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecSizePure

/-!
# Fresh Pre-Key Recipient Session Decryption Inversion

Inverts an accepting `recvPrekeyState` step on Bob's freshly initialized V4 session, establishes
post-accept session record scope and serialization equations, and relates `SpqrSemOf.spqrModelOf`
to empty-key-as-`none` SPQR decryption.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.Cli.Slots
open Symbolic.Swarm.CREF.CliPure

cref_open
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification CryptoVerification.E2E CryptoVerification.E2E.RecordX
open CryptoVerification.SignalSession
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (sha256CompressFunction)
open DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.Cli
open LibsignalBinary.UntrustedSpecs.Cli
  (pqxdhSessionParamsFor recvPrekeyStateFor ReachablePqxdhSessionFor PqxdhPartyInSpecDomainFor)

theorem coinsOf_eq_bytesToKey32 {d : HwBytes} (hd : d.length = 32) :
    RpkCli.pureCoinsOf d = HKDF.bytesToKey32 d := by
  unfold RpkCli.pureCoinsOf
  rw [List.take_append_of_le_length (Nat.le_of_eq hd.symm),
    List.take_of_length_le (Nat.le_of_eq hd)]

theorem rpkNew_record_facts_of_wfPqFor {W : PEParams} {aA aB : Address} {st' : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomainFor W aA aB st') (hsess : st'.session = some (x, g))
    (hppk : g.session.pendingPreKey = false) :
    TR.Pure.slots_RecordInScopeP ⟨some (pqSession x g)⟩ ∧
    TR.Pure.BinSessionInv (pqSession x g) ∧
    (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31 ∧
    encodeRecordUnderExtras (fun _ => x) g =
      CryptoVerification.E2E.Record.encodeRecord ⟨some (pqSession x g)⟩ ∧
    encodeRecordUnderExtras (fun _ => x) g =
      recordBytes (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec (pqSession x g)) := by
  obtain ⟨hinv, _, hlen31⟩ := reachPqInvPure_of_wfPqFor hwf hsess
  obtain ⟨⟨henc, _, hbin⟩, hscopeP, _, _⟩ := recordCanon_of_reachPqInv hinv rfl (by omega)
  exact ⟨hscopeP, hbin, hlen31, henc, by
    rw [henc, ← recordBytes_sessionToRecordRecPending_of_encodeRecord_lt _ (by rw [← henc]; omega),
      sessionToRecordRecPending_eq_sessionToRecordRec _
        (pqSession_pendingPreKey_of_false x g hppk)
        (pqSession_pendingKyberPreKey_of_false x g hppk)]⟩

/-- Address-parametric unpacking of an accepting `recvPrekeyStateFor` call for `.B`. -/
theorem recvPrekeyStateFor_some_some_inv {X : UnreachedPqxdhPrimitives} {P : PEParams}
    {aA aB : Address} {me : LocalIdentity} {k : ResponderPreKeySecrets} {m : PreKeyMessageFields}
    {rc : BitVec 256} {x : RecordExtras} {g : GhostState HwBytes} {pt : HwBytes}
    (h : recvPrekeyStateFor X P aA aB .B me k m rc = some (some (x, g, pt))) :
    ∃ (inner : SignalMessage) (dk : SignalPqxdh.DRKey) (st' : SessionState HwBytes),
      SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec m.inner =
        .ok inner ∧
      m.spkId = k.spkId ∧ m.kpkId = k.kpkId ∧
      SignalPqxdh.Model.acceptKeys (modelPrims X P) (acceptInput P me k m) = some dk ∧
      (let st0 : SessionState HwBytes :=
         initializeRecipientSession (pqxdhSpqrSession P) ⟨(keyPairOf P.C me.idPriv).publicKey⟩
           ⟨⟨m.idPub⟩⟩ (keyPairOf P.C k.spkPriv)
           (HKDF.bytesToKey32 (ofU8 dk.rootKey))
           (HKDF.bytesToKey32 (ofU8 dk.chainKey))
           (HKDF.bytesToKey32 (ofU8 dk.pqrKey))
       SessionState.tryDecryptFromRecord P.C (pqxdhSpqrSession P)
         ((pqxdhSessionParamsFor P aA aB).expectedAddrs .B) inner .preKey rc st0 = (.ok pt, st')) ∧
      x = responderRecordExtras me m ∧ g = ⟨.B, st', 1, [1]⟩ ∧
      ReachablePqxdhSessionFor P aA aB me x g := by
  have hrpq := ReachablePqxdhSessionFor.recvPrekey X .B me k m rc x g pt h
  unfold recvPrekeyStateFor at h
  rcases htf : SignalMessage.tryFrom CryptoVerification.LibsignalProtoCodec.protoSignalCodec
      m.inner with _ | inner
  · simp [htf] at h
  simp only [htf] at h
  split_ifs at h with hids
  · simp at h
  push Not at hids
  rcases hacc : SignalPqxdh.Model.acceptKeys (modelPrims X P) (acceptInput P me k m) with _ | dk
  · simp [hacc] at h
  simp only [hacc] at h
  rcases hdec : SessionState.tryDecryptFromRecord P.C (pqxdhSpqrSession P)
      ((pqxdhSessionParamsFor P aA aB).expectedAddrs .B) inner .preKey rc _ with ⟨e | pt', st'⟩
  · rw [hdec] at h
    cases e <;> simp at h
  simp only [hdec, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  exact ⟨inner, dk, st', rfl, hids.1, hids.2, rfl, hdec, rfl, rfl, hrpq⟩

/-- Transfers an `.ok` run of `SessionState.tryDecryptWithStateW` from `spqrV1WithMac` to an
`Spqr` instance that maps non-32-byte raw keys to `none`. -/
theorem tryDecryptWithStateW_emptyAsNone_of_spqrV1WithMac_ok
    {C : Crypto} {W : Proofs.libsignal.SR.AesW}
    {F : ShaCompress} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {H : Symbolic.Swarm.SHARED.HookAuth.HmacFn} {S₀ S' : Spqr HwBytes HwBytes}
    {expected : Option HwBytes} {msg : SignalMessage} {msgType : MessageType}
    {coins : BitVec 256} {st0 st' : SessionState HwBytes} {pt : HwBytes}
    (hdec : Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW C W
      S₀ expected msg msgType coins) st0 = (.ok pt, st'))
    (hpan_eq : S'.recvPanics = S₀.recvPanics)
    (hrecv0 : S₀.recv = (Symbolic.Swarm.SHARED.HookAuth.spqrV1WithMac F K H).recv)
    (hrecv_eq : S'.recv = (fun s m =>
      match (Symbolic.Swarm.SHARED.HookAuth.spqrV1RecvWithMac F K H).recv s m with
      | .ok (st', key?) =>
        .ok (st', match key? with
                  | some k => if hk : k.length = 32 then some ⟨k, hk⟩ else none
                  | none => none)
      | .error b => .error b)) :
    Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW C W S'
      expected msg msgType coins) st0 = (.ok pt, st') := by
  unfold Proofs.libsignal.SR.SessionState.tryDecryptWithStateW at hdec ⊢
  rw [mut_exec_bind] at hdec ⊢
  rcases hfrom : Mut.exec TripleRatchet.fromSessionState st0 with ⟨_ | sess0, s1⟩
  · simp [hfrom] at hdec
  simp only [hfrom] at hdec ⊢
  rcases hd : Mut.exec (Proofs.libsignal.SR.TripleRatchet.decryptW C W
      S₀ expected msg msgType coins) sess0 with ⟨_ | pt1, sess1⟩
  · simp only [hd, mut_exec_bind, mut_exec_liftE] at hdec
    cases hdec
  have htr : Mut.exec (Proofs.libsignal.SR.TripleRatchet.decryptW C W
      S' expected msg msgType coins) sess0 = (.ok pt1, sess1) := by
    unfold Proofs.libsignal.SR.TripleRatchet.decryptW at hd ⊢
    rw [mut_exec_bind] at hd ⊢
    rcases hens : Mut.exec (TripleRatchet.onRatchet
        (RatchetState.ensureReceiverChain C msg.senderRatchetKey coins)) sess0 with ⟨_ | ck, s2⟩
    · simp [hens] at hd
    simp only [hens, mut_exec_bind] at hd ⊢
    rcases hcon : Mut.exec (TripleRatchet.onRatchet
        (RatchetState.consumeMessageKey C.F msg.senderRatchetKey ck msg.counter msgType)) s2 with
      ⟨_ | mkGen, s3⟩
    · simp [hcon] at hd
    simp only [hcon, mut_exec_get, hpan_eq] at hd ⊢
    cases hpan : S₀.recvPanics s3.pqrState msg.pqRatchet
    · simp only [hpan, Bool.false_eq_true, ↓reduceIte] at hd ⊢
      rcases hsp : S₀.recv s3.pqrState msg.pqRatchet with b | ⟨newPqrState, pqrKey⟩
      · rw [hsp] at hd
        cases b <;> { dsimp only at hd; rw [mut_exec_bind, mut_exec_throw] at hd; cases hd }
      · rw [hsp] at hd
        rw [spqrV1WithMacEmptyAsNone_recv_of_spqrV1WithMac_recv_ok (S' := S') (hrecv0 ▸ hsp) hrecv_eq]
        exact hd
    · simp only [hpan, ↓reduceIte, mut_exec_bind, mut_exec_throw] at hd
      cases hd
  simpa only [hd, htr] using hdec

theorem spqrModelOf_eq_hookAuth_of_ext {interp : ExternInterpretation}
    (hExt : ExternContractsHoldCli interp) :
    Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interp =
      Symbolic.Swarm.SHARED.HookAuth.spqrV1WithMac (sha256CompressFunction interp)
        (Symbolic.Swarm.SHARED.HookAuth.mlkemOf interp)
        (Symbolic.Swarm.SHARED.HookAuth.hmacFnOf interp) := by
  unfold Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf Symbolic.Swarm.TRREF.SpqrSemOf.spqrV1WithMac
    Symbolic.Swarm.SHARED.HookAuth.spqrV1WithMac
  rw [Symbolic.Swarm.TRREF.MacFormBridge.spqrDepsWithMac_spqrSemOf_eq_hookAuth _ _
    (Symbolic.Swarm.SHARED.HmacLen.hmacLen_of_ceh hExt.1)]

end Symbolic.Swarm.CREF.Cli.Slots
