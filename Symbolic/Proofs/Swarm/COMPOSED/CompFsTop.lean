/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompInvDefs -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompSchedule -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.EquationalTheory.Concat
import DY.EquationalTheory.DiffieHellman
import DY.EquationalTheory.KdfExtract
import DY.EquationalTheory.Literal
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.DyWP.CompStepWP
import Symbolic.Proofs.DyWP.ComposedWP
import Symbolic.Proofs.Swarm.COMPOSED.CompHsClass
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompPresBob
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.COMPOSED.CompPubInv
import Symbolic.Specifications.Model.EquationalTheory.Kem
import Symbolic.Specifications.Model.EquationalTheory.X25519

/-!
# Composed Attacker-Knowledge Closure, Forward Secrecy, and Shared Exposure Bridges

Defines `TightClosedInv`, proves preservation across all 22 `MsgEnc`-independent transitions of
`Composed.reachability` (`tightClosedInv_of_reachable`, `tight_preserves_messageEncrypt_of`),
proves `Security.ForwardSecrecy` (`composed_forward_secrecy`), and exports the parametric
`StructuredExposure` disjointness, compromise-inversion, and handshake-excuse bridges shared with
`CompPcsTop`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.COMPOSED.CompRatchet

open DY DY.Comparse
open DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.SymEnc DY.Trunc
open DY.X25519 DY.PQKem DY.Signature DY.Spqr DY.TrWire
open DY.Libsignal.TripleRatchet (SessionInfo KeyDir RecvChain KeyComponent createChain kdfCk
  chainKeyAt findRecvChain setRecvChain consumeMessageKey computeMac TRState TREvent TRSignalMsg
  trMsgKeys parseTrSignalMsg messageEncrypt hmac hkdfBlock1 hkdfBlock2 litByte kdfRk zeroSalt
  DerivesMsgKey RootDescends DerivesChain)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent HandshakeKeys HandshakeKeysAt pqxdhKdf pqxdhIkm
  pqxdhLabel agree HandshakeWasCompromisedAt)
open DY.Libsignal.TripleRatchet.Cheval (TRKeyKnown HandshakeRootCompromised CompromisedKey)
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Security
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompTermAlgebra
open Symbolic.Swarm.COMPOSED.CompKeyInversion
open Symbolic.Swarm.COMPOSED.CompInv
open Symbolic.Swarm.COMPOSED.CompPresPQXDH
open Symbolic.Swarm.COMPOSED.CompTrace.CompRun
open Symbolic.Proofs.Swarm.COMPOSED.CompStep
open Symbolic.Proofs.DyWP

/-! ## `TightClosedInv` and Preservation Across Reachable Traces -/

private theorem isScheduleKey_of_recvChainInv {tr : ExecTrace} (hinv : SpqrInv tr)
    {j : Nat} {keys : HandshakeKeys} (hkeys : HandshakeKeysAt tr j keys)
    {c : RecvChain} (hc : CompPresTRExp.RecvChainInv keys c) : IsScheduleKey c.chainKey := by
  rcases hc with ⟨_, _, hck⟩ | ⟨n, _, _, hck⟩ | ⟨rkChain, pk, sk, n, _, hck⟩
  · obtain ⟨ikm, hikm⟩ := CompPubInv.handshakeKeysAt_eq_pqxdhKdf hinv hkeys
    exact .inr (.inr (.inl ⟨ikm, hck.trans (congrArg HandshakeKeys.ck hikm)⟩))
  · exact .inr (.inr (.inr (.inl ⟨chainKeyAt keys.ck n,
      hck.trans (chainKeyAt_succ_eq_kdfCk_fst keys.ck n)⟩)))
  · rw [hck]; exact isScheduleKey_chainKeyAt_createChain_snd rkChain pk sk n

/-- Parametric trace invariant asserting `TightClosed (StructuredExposure MsgEnc tr)` for every
base attacker-known message and every stored `TRState.spqr` state. -/
structure TightClosedInv (MsgEnc : ExecTrace → Bytes → Prop) (tr : ExecTrace) : Prop where
  baseClosed : ∀ b, tr.BaseAttackerKnows b → TightClosed (StructuredExposure MsgEnc tr) b
  spqrClosed : ∀ me st idx, TRStoredAt tr me st idx →
    TightClosed (StructuredExposure MsgEnc tr) st.spqr

theorem TightClosedInv.of_attackerKnows {MsgEnc : ExecTrace → Bytes → Prop} {tr : ExecTrace}
    (hc : TightClosedInv MsgEnc tr) {b : Bytes} (hk : b.AttackerKnows tr) :
    TightClosed (StructuredExposure MsgEnc tr) b :=
  TightClosed.of_attackerKnows (isAtomic_structuredExposure MsgEnc tr) hc.baseClosed hk

section SharedPreservation

variable {MsgEnc : ExecTrace → Bytes → Prop}
variable (hM : ∀ {tr tr'}, tr ≤ tr' → ∀ {b}, MsgEnc tr b → MsgEnc tr' b)
include hM

private theorem tight_mono {tr tr' : ExecTrace} (hle : tr ≤ tr') {b : Bytes}
    (h : TightClosed (StructuredExposure MsgEnc tr) b) :
    TightClosed (StructuredExposure MsgEnc tr') b :=
  TightClosed.mono_pred (fun _ => StructuredExposure.mono hM hle) h

private theorem TightClosedInv.append_inert {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} {e : E}
    (hbase : ∀ b, (tr.append e).BaseAttackerKnows b → tr.BaseAttackerKnows b)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option CompTrace.TRStEntry) = none := by rfl)
    (hc : TightClosedInv MsgEnc tr) : TightClosedInv MsgEnc (tr.append e) :=
  ⟨fun b hb => tight_mono hM (by dy_le) (hc.baseClosed b (hbase b hb)),
   fun me st idx hst => tight_mono hM (by dy_le)
     (hc.spqrClosed me st idx (CompPresBob.trStoredAt_append_other hnone hst))⟩

private theorem TightClosedInv.append_net {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr)
    {msg : Bytes} (hmsg : TightClosed (StructuredExposure MsgEnc (tr.append (NetE msg))) msg) :
    TightClosedInv MsgEnc (tr.append (NetE msg)) :=
  ⟨fun b hb => ((CompTrace.baseAttackerKnows_append_net tr msg b).mp hb).elim
     (fun h => h ▸ hmsg) (fun hb' => tight_mono hM (by dy_le) (hc.baseClosed b hb')),
   fun me st idx hst => tight_mono hM (by dy_le)
     (hc.spqrClosed me st idx (CompPresBob.trStoredAt_append_other rfl hst))⟩

private theorem TightClosedInv.append_net_of {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr)
    {msg : Bytes} (hmsg : TightClosed (StructuredExposure MsgEnc tr) msg) :
    TightClosedInv MsgEnc (tr.append (NetE msg)) :=
  hc.append_net hM (tight_mono hM (by dy_le) hmsg)

private theorem TightClosedInv.append_net_rnd {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr)
    (t n : Nat) : TightClosedInv MsgEnc (tr.append (NetE (mkRand t n))) :=
  hc.append_net hM (.exposed (.rand (.inl (Bytes.AttackerKnows.prove_from_base _ _
    ((CompTrace.baseAttackerKnows_append_net tr (mkRand t n) (mkRand t n)).mpr (.inl rfl))))))

private theorem TightClosedInv.append_trSt_at {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr)
    {me : Participant} {st : TRState}
    (hspqr : TightClosed (StructuredExposure MsgEnc (tr.append (TRStE me st))) st.spqr) :
    TightClosedInv MsgEnc (tr.append (TRStE me st)) :=
  ⟨fun b hb => tight_mono hM (by dy_le)
     (hc.baseClosed b ((CompTrace.baseAttackerKnows_append_trSt tr me st b).mp hb)),
   fun me' st' idx hst => (CompPresBob.trStoredAt_append_same hst).elim
     (fun ⟨_, hst'⟩ => tight_mono hM (by dy_le) (hc.spqrClosed me' st' idx hst'))
     (fun ⟨_, _, h⟩ => h ▸ hspqr)⟩

private theorem TightClosedInv.append_trSt {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr)
    {me : Participant} {st : TRState}
    (hspqr : TightClosed (StructuredExposure MsgEnc tr) st.spqr) :
    TightClosedInv MsgEnc (tr.append (TRStE me st)) :=
  hc.append_trSt_at hM (tight_mono hM (by dy_le) hspqr)

private theorem tight_rnd {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr) (n : Nat) :
    TightClosedInv MsgEnc (tr.append (RndE n)) :=
  hc.append_inert hM (fun b => (CompTrace.baseAttackerKnows_append_rnd tr n b).mp)
private theorem tight_ev {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr) (ev : PQXDHEvent) :
    TightClosedInv MsgEnc (tr.append (EvE ev)) :=
  hc.append_inert hM (fun b => (CompTrace.baseAttackerKnows_append_pqEv tr ev b).mp)
private theorem tight_trEv {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr) (ev : TREvent) :
    TightClosedInv MsgEnc (tr.append (TREvE ev)) :=
  hc.append_inert hM (fun b => (CompTrace.baseAttackerKnows_append_trEv tr ev b).mp)
private theorem tight_cEv {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr) (ev : ComposedEvent) :
    TightClosedInv MsgEnc (tr.append (CEvE ev)) :=
  hc.append_inert hM (fun b => (CompTrace.baseAttackerKnows_append_cEv tr ev b).mp)
private theorem tight_st {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr)
    (me : Participant) (st : PQXDHState) : TightClosedInv MsgEnc (tr.append (StE me st)) :=
  hc.append_inert hM (fun b => (CompTrace.baseAttackerKnows_append_pqSt tr me st b).mp)

private theorem tight_decryptTail {tr : ExecTrace} (hc : TightClosedInv MsgEnc tr)
    (me : Participant) (srcIdx : Nat) (st : TRState) (msg : TRSignalMsg) (c c' : RecvChain)
    (seed pqSalt m spqr' : Bytes) (hcons : consumeMessageKey c msg.counter = some (seed, c'))
    (hspqr : TightClosed (StructuredExposure MsgEnc tr) spqr') :
    TightClosedInv MsgEnc ((decryptTailAct me srcIdx st msg c c' seed pqSalt m spqr').run tr).2.val :=
  step_decryptTail (P := TightClosedInv MsgEnc) me srcIdx st msg c c' seed pqSalt m spqr'
    hcons hc (fun _ _ _ _ _ _ hc' => tight_trEv hM hc' _)
    fun _ hle _ hcSkip => (tight_trEv hM (tight_trEv hM hcSkip _) _).append_trSt hM
      (tight_mono hM (Trace.le_trans _ _ _ hle (by dy_le)) hspqr)

theorem tight_preserves_messageEncrypt_of
    (hEnc : ∀ (me : Participant) (st : TRState) (stateIdx coinsLen : Nat) (pqSalt : Bytes) (tr : ExecTrace),
      let m := mkRand tr.length 32; let tr1 := tr.append (RndE 32)
      let coins := mkRand tr1.length coinsLen; let tr2 := tr1.append (RndE coinsLen)
      let tr3 := tr2.append (NetE (Spqr.spqrSend st.spqr coins).2.1)
      let tr4 := tr3.append (TREvE (TREvent.Sent me st.peer (dhPk st.dhs) st.ns m))
      let tr5 := tr4.append (TREvE (TREvent.MessageKey (st.sessionInfo me) .sender
        (kdfCk st.cks).2 pqSalt st.ns st.rIdx stateIdx))
      let st' : TRState := {
        st with cks := (kdfCk st.cks).1, ns := st.ns + 1, spqr := (Spqr.spqrSend st.spqr coins).1 }
      let tr6 := tr5.append (TRStE me st'); let mk := trMsgKeys pqSalt (kdfCk st.cks).2
      let wire := DY.Libsignal.TripleRatchet.trHonestWireMsg (dhPk st.dhs) st.ns st.pn
        (SymEnc.symEnc mk.cipherKey mk.iv m) (Spqr.spqrSend st.spqr coins).2.2
      MsgEnc tr6 coins ∧ MsgEnc (tr6.append (NetE (Concat.concat wire (computeMac mk.macKey st.myIk st.peerIk wire)))) m)
    (me : Participant) (stateIdx coinsLen pqIdx : Nat) (tr : ExecTrace)
    (hinv : SpqrInv tr) (hc : TightClosedInv MsgEnc tr) :
    TightClosedInv MsgEnc ((messageEncrypt me stateIdx coinsLen pqIdx).run tr).2.val :=
  step_messageEncrypt me stateIdx coinsLen pqIdx hc
    (fun st _ _ => (tight_rnd hM (tight_rnd hM hc 32) coinsLen).append_net_of hM
      (GenClosed.spqrSendKey_of st.spqr _))
    fun st pqSalt hst _ _ _ => by
      obtain ⟨_, _, _, _, _, hdhs, _, _, _, _⟩ := hinv.trStOK me st stateIdx hst
      let coins := mkRand (tr.append (RndE 32)).length coinsLen
      have ⟨hCoins, hMsg⟩ := hEnc me st stateIdx coinsLen pqSalt tr
      have hc3 := (tight_rnd hM (tight_rnd hM hc 32) coinsLen).append_net_of hM
        (GenClosed.spqrSendKey_of st.spqr coins)
      have hc6 := (tight_trEv hM (tight_trEv hM hc3 _) _).append_trSt_at hM
        (.spqrSendState (tight_mono hM (by dy_le) (hc.spqrClosed me st stateIdx hst))
          (.exposed (.rand (.inr hCoins))))
      have hdhs_rnd : ∃ ts sz, st.dhs = mkRand ts sz := by
        rcases hdhs with ⟨_, h, _⟩ | ⟨_, _, h, _, _⟩ <;> exact ⟨_, 32, h⟩
      exact hc6.append_net hM (.concat (.trWireMsg (.dhPkPred hdhs_rnd)
        (.symEnc (.exposed (.rand (.inr hMsg)))) (.spqrSendMsg st.spqr coins)) (.trunc8 _))

theorem tightClosedInv_of_reachable
    (hEnc : ∀ me stateIdx coinsLen pqIdx tr, SpqrInv tr → TightClosedInv MsgEnc tr →
      TightClosedInv MsgEnc ((messageEncrypt me stateIdx coinsLen pqIdx).run tr).2.val)
    {tr : ExecTrace} (hr : tr.Reachable DY.Libsignal.Composed.reachability) :
    TightClosedInv MsgEnc tr := by
  induction hr with
  | Base =>
    exact ⟨fun _ h => ((DY.Trace.BaseAttackerKnows_eq_1 _).mp h).elim,
      fun _ _ idx h => by simp [TRStoredAt, Trace.at?, DY.Trace.length_eq_1] at h⟩
  | @Step tr input hPre hReachPre hc =>
    have hinv : SpqrInv tr := spqrInv_of_reachable tr hReachPre
    rcases input with ⟨⟨i, hi⟩, inp⟩
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    · let msg : Bytes := inp
      change TightClosedInv MsgEnc ((Network.sendMessage msg).run tr).2.val
      rw [CompTrace.CompRun.run_sendMessage_snd]
      exact hc.append_net_of hM (hc.of_attackerKnows hPre)
    · exact step_registerIdentity inp hc
        (tight_st hM (((tight_ev hM (tight_rnd hM hc 32) _).append_net_of hM
          (.dhPkPred ⟨tr.length, 32, rfl⟩)).append_net_of hM (.vk _)) inp _)
    · exact CompStepWP.preserves_registerCorruptIdentity (Inv := TightClosedInv MsgEnc)
        (fun _ _ _ _ h => tight_ev hM h _) (fun _ _ _ h => tight_ev hM h _) inp.1 inp.2 tr hc
    · exact step_genSignedPrekey inp.1 inp.2 hc fun _ _ =>
        ((tight_st hM (tight_ev hM (tight_rnd hM (tight_rnd hM hc 32) 64) _) inp.1 _).append_net_of
          hM (.dhPkPred ⟨tr.length, 32, rfl⟩)).append_net_of hM (.sign _ _ _)
    · exact step_genPQPrekey inp.1 inp.2 hc fun _ _ =>
        ((tight_st hM (tight_ev hM (tight_rnd hM (tight_rnd hM hc 64) 64) _) inp.1 _).append_net_of
          hM (.kemPkPred ⟨tr.length, 64, rfl⟩)).append_net_of hM (.sign _ _ _)
    · exact step_genOneTimePrekey inp
        ((tight_st hM (tight_ev hM (tight_rnd hM hc 32) _) inp _).append_net_of hM
          (.dhPkPred ⟨tr.length, 32, rfl⟩))
    · exact step_aliceStart inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 hc (tight_rnd hM hc 32)
        fun _ _ _ _ _ pqPk _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
          (tight_cEv hM (tight_trEv hM (tight_ev hM (((tight_rnd hM (tight_rnd hM (tight_rnd hM hc 32)
            32) 32).append_net_of hM (.dhPkPred ⟨tr.length, 32, rfl⟩)).append_net_of hM
            (.kemEncap pqPk _)) _) _) _).append_trSt hM
            (.spqrInit (.exposed StructuredExposure.pqr) (.literal _))
    · exact step_bobStart inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2.1 inp.2.2.2.2.2.1
        inp.2.2.2.2.2.2 hc (tight_rnd hM hc 32)
        (fun _ _ _ _ hspqr => (tight_rnd hM hc 32).append_net_of hM (GenClosed.spqrRecvKey_of hspqr))
        (fun _ _ _ _ _ hspqr _ =>
          tight_ev hM ((tight_rnd hM hc 32).append_net_of hM (GenClosed.spqrRecvKey_of hspqr)) _)
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbob _ hrawAk hparse _
          hcons hspqr _ _ _ hle34 hc4 _ => by
          obtain ⟨_, _, hkeys_eq⟩ := CompPresBob.kemDecap_of_bobAgreement hbob
          have hpq := TightClosed.parseTrSignalMsg_pqRatchet
            (isAtomic_structuredExposure MsgEnc tr) (hc.of_attackerKnows hrawAk) hparse
          have hspqr4 := tight_mono hM (Trace.le_trans _ _ _ (by dy_le) hle34)
            (GenClosed.spqrRecvState_of hspqr
              (.spqrInit (by rw [hkeys_eq]; exact .exposed StructuredExposure.pqr) (.literal _)) hpq)
          exact tight_decryptTail hM
            (tight_cEv hM (tight_trEv hM (tight_trEv hM (tight_ev hM hc4 _) _) _) _)
            inp.1 _ _ _ _ _ _ _ _ _ hcons (tight_mono hM (by dy_le) hspqr4)
    · exact hEnc inp.1 inp.2.1 inp.2.2.1 inp.2.2.2 tr hinv hc
    · exact CompStepWP.preserves_messageEncryptAbort (Inv := TightClosedInv MsgEnc)
        (fun _ n h => tight_rnd hM h n) inp.1 inp.2 tr hc
    · exact step_messageDecrypt inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2 hc
        (tight_rnd hM hc 32)
        (fun t _ _ _ _ ht hspqr => by
          rcases ht with rfl | rfl
          · exact hc.append_net_of hM (GenClosed.spqrRecvKey_of hspqr)
          · exact (tight_rnd hM hc 32).append_net_of hM (GenClosed.spqrRecvKey_of hspqr))
        (fun st msg _ _ _ _ _ _ _ _ hst _ hrawAk hparse _ hcons hspqr _ _ _ =>
          have hpq := TightClosed.parseTrSignalMsg_pqRatchet
            (isAtomic_structuredExposure MsgEnc tr) (hc.of_attackerKnows hrawAk) hparse
          tight_decryptTail hM (hc.append_net_of hM (GenClosed.spqrRecvKey_of hspqr))
            inp.1 inp.2.1 st msg _ _ _ _ _ _ hcons
            (tight_mono hM (by dy_le) (GenClosed.spqrRecvState_of hspqr
              (hc.spqrClosed inp.1 st inp.2.1 hst) hpq)))
        (fun st0 msg _ _ _ _ _ _ _ hst0 _ hrawAk hparse _ _ hcons hspqr _ _ _ =>
          have hpq := TightClosed.parseTrSignalMsg_pqRatchet
            (isAtomic_structuredExposure MsgEnc tr) (hc.of_attackerKnows hrawAk) hparse
          tight_decryptTail hM (tight_trEv hM (tight_trEv hM
            ((tight_rnd hM hc 32).append_net_of hM (GenClosed.spqrRecvKey_of hspqr)) _) _)
            inp.1 inp.2.1 _ msg _ _ _ _ _ _ hcons
            (tight_mono hM (by dy_le) (GenClosed.spqrRecvState_of hspqr
              (hc.spqrClosed inp.1 st0 inp.2.1 hst0) hpq)))
    · exact step_messageDecryptSkipped inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2.1
        inp.2.2.2.2.2 hc (fun _ _ _ _ hspqr => hc.append_net_of hM (GenClosed.spqrRecvKey_of hspqr))
        fun st _ _ _ _ _ _ _ _ _ _ _ _ hst _ hrawAk hparse _ _ _ _ _ hspqr _ _ _ =>
          have hpq := TightClosed.parseTrSignalMsg_pqRatchet
            (isAtomic_structuredExposure MsgEnc tr) (hc.of_attackerKnows hrawAk) hparse
          (tight_trEv hM (tight_trEv hM (tight_trEv hM
            (hc.append_net_of hM (GenClosed.spqrRecvKey_of hspqr)) _) _) _).append_trSt hM
            (tight_mono hM (by dy_le) (GenClosed.spqrRecvState_of hspqr
              (hc.spqrClosed inp.1 st inp.2.1 hst) hpq))
    · exact step_exposeKey inp.1 inp.2.1 inp.2.2 hc
        (fun st hst => by
          obtain ⟨_, _, _, _, _, _, _, hrk, _, _⟩ := hinv.trStOK inp.1 st inp.2.1 hst
          exact (tight_trEv hM hc _).append_net_of hM
            (.exposed (.exposedRK hrk (CompTrace.eventLogged_here tr _))))
        (fun st hst => by
          obtain ⟨_, _, _, _, _, hdhs, _, _, _, _⟩ := hinv.trStOK inp.1 st inp.2.1 hst
          have hc1 := tight_trEv hM hc (TREvent.ExposedDHs (st.sessionInfo inp.1) st.dhs st.rIdx)
          rcases hdhs with ⟨_, hdhs_eq, _⟩ | ⟨_, _, hdhs_eq, _, _⟩ <;>
            (rw [hdhs_eq] at hc1 ⊢; exact hc1.append_net_rnd hM _ 32))
        (fun st hst => by
          obtain ⟨_, _, _, _, _, _, _, _, ⟨rkC, pk, sk, n, _, hcks⟩, _⟩ := hinv.trStOK inp.1 st inp.2.1 hst
          exact (tight_trEv hM hc _).append_net_of hM (.exposed (.exposedCKs
            (hcks ▸ isScheduleKey_chainKeyAt_createChain_snd rkC pk sk n)
            (CompTrace.eventLogged_here tr _))))
        (fun st _ c hst hfind => by
          obtain ⟨_, keys, _, hkeys, _, _, _, _, _, hrecv⟩ := hinv.trStOK inp.1 st inp.2.1 hst
          exact (tight_trEv hM hc _).append_net_of hM (.exposed (.exposedCKr
            (isScheduleKey_of_recvChainInv hinv hkeys (hrecv c (CompPresTRExp.findRecvChain_mem hfind)))
            (CompTrace.eventLogged_here tr _))))
    · exact step_exposeSpqr inp.1 inp.2 hc fun st hst =>
        (tight_trEv hM hc _).append_net_of hM (tight_mono hM (by dy_le) (hc.spqrClosed inp.1 st inp.2 hst))
    · exact step_exposeSkipped inp hc fun s pk n seed rIdx src he => by
        obtain ⟨_, _, _, _, hseed⟩ := hinv.skipOK s pk n seed rIdx src inp he
        have hshape : ∃ c, seed = (kdfCk c).2 := by
          rcases hseed with ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact ⟨_, rfl⟩
        exact (tight_trEv hM hc _).append_net_of hM
          (.exposed (.exposedMK hshape (CompTrace.eventLogged_here tr _)))
    · exact step_compromiseIK inp.1 inp.2 hc fun sk hst => by
        obtain ⟨t, rfl, _, _⟩ := hinv.stOK inp.1 { kind := .identity, sk } inp.2 hst
        exact (tight_ev hM hc _).append_net_rnd hM t 32
    · exact step_compromiseSPK inp.1 inp.2 hc fun sk hst => by
        obtain ⟨t, rfl, _, _, _⟩ := hinv.stOK inp.1 { kind := .signedPrekey, sk } inp.2 hst
        exact (tight_ev hM hc _).append_net_rnd hM t 32
    · exact step_compromisePQSPK inp.1 inp.2 hc fun sk hst => by
        obtain ⟨t, rfl, _, _, _⟩ := hinv.stOK inp.1 { kind := .pqPrekey, sk } inp.2 hst
        exact (tight_ev hM hc _).append_net_rnd hM t 64
    · exact step_compromiseOPK inp.1 inp.2 hc fun sk hst _ => by
        obtain ⟨t, rfl, _, _⟩ := hinv.stOK inp.1 { kind := .oneTimePrekey, sk } inp.2 hst
        exact (tight_ev hM hc _).append_net_rnd hM t 32
    · exact CompStepWP.preserves_breakDH (Inv := TightClosedInv MsgEnc)
        (fun _ h => tight_ev hM h _) tr hc
    · exact CompStepWP.preserves_breakKEM (Inv := TightClosedInv MsgEnc)
        (fun _ h => tight_ev hM h _) tr hc
    · exact step_invertDH inp hc fun pk _ _ _ hpk hdh => by
        have hpk_c := TightClosed.normalizeX25519Key
          (isAtomic_structuredExposure MsgEnc tr) (hc.of_attackerKnows hpk)
        rw [dhSkOf_eq_some hdh] at hpk_c
        exact (TightClosed.inv_dhPk (fun _ => StructuredExposure.exists_mkRand_or_kdfExtract) hpk_c).elim
          (fun ⟨t, n, h⟩ => h ▸ hc.append_net_rnd hM t n) (hc.append_net_of hM)
    · exact step_invertKEM inp hc fun pk _ _ _ hpk hkem => by
        have hpk_c := hc.of_attackerKnows hpk
        rw [kemPkInvert_eq_some hkem] at hpk_c
        exact (TightClosed.inv_kemPk (fun _ => StructuredExposure.exists_mkRand_or_kdfExtract) hpk_c).elim
          (fun ⟨t, n, h⟩ => h ▸ hc.append_net_rnd hM t n) (hc.append_net_of hM)
    · omega

end SharedPreservation

private abbrev CompStructuredExposure : ExecTrace → Bytes → Prop := StructuredExposure MsgEncRandAt

private theorem attackerKnows_implies_compTrClosed {tr : ExecTrace}
    (hr : tr.Reachable DY.Libsignal.Composed.reachability) {t : Bytes} (hk : t.AttackerKnows tr) :
    CompTrClosed (CompStructuredExposure tr) t :=
  (TightClosedInv.of_attackerKnows
    (tightClosedInv_of_reachable MsgEncRandAt.mono (tight_preserves_messageEncrypt_of MsgEncRandAt.mono
      fun me st _ coinsLen _ tr => by
        let m := mkRand tr.length 32; let tr1 := tr.append (RndE 32)
        let coins := mkRand tr1.length coinsLen; let tr2 := tr1.append (RndE coinsLen)
        let tr3 := tr2.append (NetE (Spqr.spqrSend st.spqr coins).2.1)
        let tr4 := tr3.append (TREvE (TREvent.Sent me st.peer (dhPk st.dhs) st.ns m))
        have h1 : tr1.length = tr.length + 1 := ComposedWP.append_len tr _
        have h2 : tr2.length = tr.length + 2 := by rw [ComposedWP.append_len tr1, h1]
        have h3 : tr3.length = tr.length + 3 := by rw [ComposedWP.append_len tr2, h2]
        have hr_m : RandAt tr4 tr.length 32 := RandAt.mono (by dy_le) (CompTrace.randAt_here tr 32)
        have hr_c : RandAt tr4 (tr.length + 1) coinsLen :=
          h1 ▸ RandAt.mono (by dy_le) (CompTrace.randAt_here tr1 coinsLen)
        have hn_k : NetAt tr4 (Spqr.spqrSend st.spqr coins).2.1 (tr.length + 2) :=
          h2 ▸ NetAt.mono (by dy_le) (CompTrace.at?_append_here tr2 _)
        have hev : tr4.EventLoggedAt (TREvent.Sent me st.peer (dhPk st.dhs) st.ns m) (tr.length + 3) :=
          (DY.Trace.EventLoggedAt_eq_1 _ _ _).mpr (h3 ▸ CompTrace.at?_append_here tr3 _)
        exact ⟨MsgEncRandAt.mono (by dy_le) (show MsgEncRandAt tr4 coins from by
            rw [show coins = mkRand (tr.length + 1) coinsLen by dsimp [coins]; rw [h1]]
            exact .inr ⟨tr.length, coinsLen, _, rfl, hr_m, hr_c, hn_k, _, hev⟩),
          MsgEncRandAt.mono (by dy_le) (show MsgEncRandAt tr4 m from
            .inl ⟨tr.length, coinsLen, _, rfl, hr_m, hr_c, hn_k, _, hev⟩)⟩) hr)
    hk).to_compTrClosed

/-! ## Schedule Disjointness and KDF Genealogy -/

private theorem mkRand_ne_kdfExtract (ts sz : Nat) (s m : Bytes) : mkRand ts sz ≠ kdfExtract s m :=
  fun h => by dsimp [mkRand, kdfExtract] at h; exact DY.BytesView.pack_ne_pack_of_proj_none h

private theorem dh_ne_concat (p s a b : Bytes) : DiffieHellman.dh p s ≠ Concat.concat a b := fun h => by
  dsimp [DiffieHellman.dh, DiffieHellman.CanDH.dh, Concat.concat] at h
  split at h
  · split at h <;> exact DY.BytesView.pack_ne_pack_of_proj_none h
  · exact DY.BytesView.pack_ne_pack_of_proj_none h

private theorem dh_ne_litByte (p s : Bytes) (x : UInt8) : DiffieHellman.dh p s ≠ litByte x := fun h => by
  dsimp [DiffieHellman.dh, DiffieHellman.CanDH.dh, litByte, literalToBytes] at h
  split at h
  · split at h <;> exact DY.BytesView.pack_ne_pack_of_proj_none h
  · exact DY.BytesView.pack_ne_pack_of_proj_none h

private theorem zeroSalt_ne_kdfExtract (s m : Bytes) : zeroSalt ≠ kdfExtract s m := fun h => by
  dsimp [zeroSalt, literalToBytes, kdfExtract] at h; exact DY.BytesView.pack_ne_pack_of_proj_none h

private theorem CompRkSteps.exists_hkdfBlock1 {dh₁ ikm rk : Bytes} {d : Nat}
    (hrk : CompRkSteps dh₁ d (pqxdhKdf ikm).rk rk) : ∃ p i, rk = hkdfBlock1 p i := by
  cases hrk <;> exact ⟨_, _, rfl⟩

private theorem CompChainRootFrom1.exists_hkdfBlock2 {dh₁ ikm ck₀ : Bytes} {m : Nat}
    (hroot : CompChainRootFrom1 dh₁ ikm m ck₀) : ∃ p i, ck₀ = hkdfBlock2 p i := by
  rcases m with _ | _ | _
  · rw [hroot]; exact ⟨_, _, rfl⟩
  · rw [hroot]; exact ⟨_, _, rfl⟩
  · obtain ⟨_, _, _, _, rfl⟩ := hroot; exact ⟨_, _, rfl⟩

private theorem compChainRootFrom1_chainKeyAt_ne_kdfCk_snd {dh₁ ikm ck₀ ck : Bytes} {m : Nat}
    (hroot : CompChainRootFrom1 dh₁ ikm m ck₀) (j : Nat) :
    chainKeyAt ck₀ j ≠ (kdfCk ck).2 := by
  cases j with
  | zero => obtain ⟨p, i, rfl⟩ := hroot.exists_hkdfBlock2; exact hkdfBlock2_ne_kdfCk_snd p i ck
  | succ _ => rw [chainKeyAt_succ_eq_kdfCk_fst]; exact kdfCk_fst_ne_snd _ _

private theorem hkdfBlock1_ne_compChainRootFrom1_chainKeyAt {dh₁ ikm ck₀ p i : Bytes} {m j : Nat}
    (hroot : CompChainRootFrom1 dh₁ ikm m ck₀) : hkdfBlock1 p i ≠ chainKeyAt ck₀ j := by
  cases j with
  | zero => obtain ⟨p₂, i₂, rfl⟩ := hroot.exists_hkdfBlock2; exact hkdfBlock1_ne_hkdfBlock2 p i p₂ i₂
  | succ _ => rw [chainKeyAt_succ_eq_kdfCk_fst]; exact hkdfBlock1_ne_kdfCk_fst p i _

theorem CompRkSteps.to_rootDescends {dh₁ rk₀ rk : Bytes} {d : Nat}
    (hd : ∃ p sk, dh₁ = DiffieHellman.dh (X25519.normalizeX25519Key p) sk)
    (hrk : CompRkSteps dh₁ d rk₀ rk) : RootDescends rk₀ rk := by
  induction hrk with
  | zero => exact .refl
  | step_one _ => obtain ⟨p, sk, rfl⟩ := hd; exact .step (theirPk := p) (ourSk := sk) .refl
  | @step_succ _ _ _ pk' sk' _ ih => exact .step (theirPk := pk') (ourSk := sk') ih

private theorem CompChainRootFrom1.derivesChain_root_of_pos {dh₁ ikm ck₀ : Bytes} {m : Nat}
    (hm : 1 ≤ m) (hd : ∃ p sk, dh₁ = DiffieHellman.dh (X25519.normalizeX25519Key p) sk)
    (hroot : CompChainRootFrom1 dh₁ ikm m ck₀) : DerivesChain (pqxdhKdf ikm).rk ck₀ := by
  rcases m with _ | _ | _
  · omega
  · obtain ⟨p, sk, hdh⟩ := hd
    exact ⟨(pqxdhKdf ikm).rk, p, sk, .refl, hroot.trans (by rw [hdh]; rfl)⟩
  · obtain ⟨rk, pk, sk, hrk, rfl⟩ := hroot
    exact ⟨rk, pk, sk, hrk.to_rootDescends hd, rfl⟩

theorem derivesMsgKey_of_chainKeyAt_le {ck₀ mk : Bytes} {j n : Nat}
    (hj : j ≤ n) (hmk : mk = (kdfCk (chainKeyAt ck₀ n)).2) :
    DerivesMsgKey (chainKeyAt ck₀ j) mk :=
  ⟨n - j, by rw [hmk, ← chainKeyAt_add, Nat.add_sub_of_le hj]⟩

/-! ## Parametric `StructuredExposure` Disjointness and Inversion -/

theorem structuredExposure_mkRand_iff (MsgEnc : ExecTrace → Bytes → Prop) (tr : ExecTrace)
    (ts sz : Nat) :
    StructuredExposure MsgEnc tr (mkRand ts sz) ↔
      ((mkRand ts sz).AttackerKnows tr ∨ MsgEnc tr (mkRand ts sz)) := by
  refine ⟨fun h => ?_, StructuredExposure.rand⟩
  generalize hq : mkRand ts sz = q at h
  cases h with
  | rand hk => obtain ⟨rfl, rfl⟩ := mkRand_inj hq; exact hk
  | pqr => exact (mkRand_ne_kdfExtract ts sz _ _ hq).elim
  | exposedRK hrk _ => obtain ⟨_, _, _, rfl⟩ := hrk; exact (mkRand_ne_kdfExtract ts sz _ _ hq).elim
  | exposedCKs hsk _ | exposedCKr hsk _ =>
    obtain ⟨_, _, hEq⟩ := hsk.exists_kdfExtract
    exact (mkRand_ne_kdfExtract ts sz _ _ (hq.trans hEq)).elim
  | exposedMK hseed _ => obtain ⟨_, rfl⟩ := hseed; exact (mkRand_ne_kdfExtract ts sz _ _ hq).elim

private theorem not_structuredExposure_of {MsgEnc : ExecTrace → Bytes → Prop} {tr : ExecTrace}
    {b : Bytes} (hrand : ∀ ts sz, b ≠ mkRand ts sz) (hpqr : ∀ ikm, b ≠ (pqxdhKdf ikm).pqr)
    (hsk : ¬ IsScheduleKey b) : ¬ StructuredExposure MsgEnc tr b := by
  intro h; generalize hq : b = q at h
  cases h with
  | rand _ => exact hrand _ _ hq
  | pqr => exact hpqr _ hq
  | exposedRK hrk' _ => obtain ⟨r, p, sk, rfl⟩ := hrk'; exact hsk (.inl ⟨r, p, sk, hq⟩)
  | exposedCKs hsk' _ | exposedCKr hsk' _ => exact hsk (hq ▸ hsk')
  | exposedMK hseed _ => obtain ⟨c, rfl⟩ := hseed; exact hsk (.inr (.inr (.inr (.inr ⟨c, hq⟩))))

theorem not_structuredExposure_kdfExtract_dh (MsgEnc : ExecTrace → Bytes → Prop)
    (tr : ExecTrace) (r p s : Bytes) :
    ¬ StructuredExposure MsgEnc tr (kdfExtract r (DiffieHellman.dh p s)) :=
  not_structuredExposure_of (fun _ _ h => mkRand_ne_kdfExtract _ _ _ _ h.symm)
    (fun _ h => dh_ne_concat p s _ _ (hmac_inj h).2) <| by
    rintro (⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · exact dh_ne_concat p s _ _ (hmac_inj h).2
    · exact dh_ne_concat p s _ _ (hmac_inj h).2
    · exact dh_ne_concat p s _ _ (hmac_inj h).2
    · exact dh_ne_litByte p s _ (hmac_inj h).2
    · exact dh_ne_litByte p s _ (hmac_inj h).2

theorem not_structuredExposure_trMsgKeys_cipherKey (MsgEnc : ExecTrace → Bytes → Prop)
    (tr : ExecTrace) (pqSalt ck : Bytes) :
    ¬ StructuredExposure MsgEnc tr (trMsgKeys pqSalt (kdfCk ck).2).cipherKey :=
  not_structuredExposure_of (fun _ _ h => trMsgKeys_cipherKey_ne_mkRand pqSalt (kdfCk ck).2 _ _ h)
    (fun _ h => hkdfBlock1_ne_hkdfBlock3 _ _ _ pqxdhLabel h) <| by
    rintro (⟨r, p, sk, h⟩ | ⟨r, p, sk, h⟩ | ⟨_, h⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · exact trMsgKeys_cipherKey_ne_createChain_fst pqSalt ck r p sk h
    · exact trMsgKeys_cipherKey_ne_createChain_snd pqSalt ck r p sk h
    · exact hkdfBlock1_ne_hkdfBlock2 _ _ _ pqxdhLabel h
    · exact trMsgKeys_cipherKey_ne_kdfCk_fst pqSalt (kdfCk ck).2 c h
    · exact trMsgKeys_cipherKey_ne_kdfCk_snd pqSalt (kdfCk ck).2 c h

theorem not_structuredExposure_hmac_kdfCk_snd (MsgEnc : ExecTrace → Bytes → Prop)
    (tr : ExecTrace) (pqSalt ck : Bytes) :
    ¬ StructuredExposure MsgEnc tr (hmac pqSalt (kdfCk ck).2) :=
  not_structuredExposure_of (fun _ _ h => hmac_kdfCk_snd_ne_mkRand pqSalt ck _ _ h)
    (fun _ h => concat_ne_kdfExtract _ _ _ _ (hmac_inj h).2.symm) <| by
    rintro (⟨r, p, sk, h⟩ | ⟨r, p, sk, h⟩ | ⟨_, h⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · exact hmac_kdfCk_snd_ne_createChain_fst pqSalt ck r p sk h
    · exact hmac_kdfCk_snd_ne_createChain_snd pqSalt ck r p sk h
    · exact concat_ne_kdfExtract _ _ _ _ (hmac_inj h).2.symm
    · exact hmac_kdfCk_snd_ne_kdfCk_fst pqSalt ck c h
    · exact hmac_kdfCk_snd_ne_kdfCk_snd pqSalt ck c h

theorem not_structuredExposure_pqxdhKdf_rk (MsgEnc : ExecTrace → Bytes → Prop)
    (tr : ExecTrace) (ikm : Bytes) : ¬ StructuredExposure MsgEnc tr (pqxdhKdf ikm).rk :=
  not_structuredExposure_of (fun _ _ h => mkRand_ne_kdfExtract _ _ _ _ h.symm)
    (fun _ h => hkdfBlock1_ne_hkdfBlock3 _ pqxdhLabel _ pqxdhLabel h) <| by
    rintro (⟨r, p, sk, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨c, h⟩ | ⟨c, h⟩)
    · exact pqxdhKdf_rk_ne_createChain_fst ikm r p sk h
    · exact hkdfBlock1_ne_hkdfBlock2 _ pqxdhLabel _ _ h
    · exact hkdfBlock1_ne_hkdfBlock2 _ pqxdhLabel _ pqxdhLabel h
    · exact hkdfBlock1_ne_kdfCk_fst _ pqxdhLabel c h
    · exact hkdfBlock1_ne_kdfCk_snd _ pqxdhLabel c h

private theorem not_structuredExposure_hmac_zeroSalt_concat (MsgEnc : ExecTrace → Bytes → Prop)
    (tr : ExecTrace) (a b : Bytes) :
    ¬ StructuredExposure MsgEnc tr (hmac zeroSalt (Concat.concat a b)) :=
  not_structuredExposure_of (fun _ _ h => mkRand_ne_kdfExtract _ _ _ _ h.symm)
    (fun _ h => zeroSalt_ne_kdfExtract _ _ (hmac_inj h).1) <| by
    rintro (⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · exact zeroSalt_ne_kdfExtract _ _ (hmac_inj h).1
    · exact zeroSalt_ne_kdfExtract _ _ (hmac_inj h).1
    · exact zeroSalt_ne_kdfExtract _ _ (hmac_inj h).1
    · exact litByte_ne_concat _ a b (hmac_inj h).2.symm
    · exact litByte_ne_concat _ a b (hmac_inj h).2.symm

theorem not_structuredExposure_dh_pack (MsgEnc : ExecTrace → Bytes → Prop) (tr : ExecTrace)
    (sk pk : Bytes) :
    ¬ StructuredExposure MsgEnc tr (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes).pack) :=
  fun hexp => hexp.exists_mkRand_or_kdfExtract.elim
    (fun ⟨_, _, hq⟩ => by dsimp [mkRand] at hq; exact DY.BytesView.pack_ne_pack_of_proj_none hq)
    (fun ⟨_, _, hq⟩ => by dsimp [kdfExtract] at hq; exact DY.BytesView.pack_ne_pack_of_proj_none hq)

private theorem not_structuredExposure_ss (MsgEnc : ExecTrace → Bytes → Prop) (tr : ExecTrace)
    (pk e : Bytes) : ¬ StructuredExposure MsgEnc tr (PQKem.kemEncap pk e).2 := fun hexp =>
  hexp.exists_mkRand_or_kdfExtract.elim
    (fun ⟨_, _, hq⟩ => by
      dsimp [PQKem.kemEncap, mkRand] at hq; exact DY.BytesView.pack_ne_pack_of_proj_none hq)
    (fun ⟨_, _, hq⟩ => by
      dsimp [PQKem.kemEncap, kdfExtract] at hq; exact DY.BytesView.pack_ne_pack_of_proj_none hq)

theorem inv_structuredExposure_kdfCk_snd {MsgEnc : ExecTrace → Bytes → Prop} {tr : ExecTrace}
    (hevOK : ∀ ev, tr.EventLogged ev → CompEventScheduleOK tr ev)
    (ck : Bytes) (hexp : StructuredExposure MsgEnc tr (kdfCk ck).2) :
    CompromisedKey tr (kdfCk ck).2 := by
  generalize hq : (kdfCk ck).2 = q at hexp
  cases hexp with
  | rand _ => exact (mkRand_ne_kdfExtract _ _ _ _ hq.symm).elim
  | pqr => exact (litByte_ne_concat _ _ _ (hmac_inj hq).2).elim
  | exposedRK hrk _ => obtain ⟨_, _, _, hrk⟩ := hrk; exact (hkdfBlock1_ne_kdfCk_snd _ _ ck (hq.trans hrk).symm).elim
  | exposedCKs _ hev | exposedCKr _ hev =>
    obtain ⟨_, _, _, _, _, _, _, hroot', hck⟩ := hevOK _ hev
    exact (compChainRootFrom1_chainKeyAt_ne_kdfCk_snd hroot' _ (hck.symm.trans hq.symm)).elim
  | @exposedMK s' _ n' rIdx' _ hev => exact .inr (.inr (.inr (.inr (.inl ⟨s', n', rIdx', hev⟩))))

theorem inv_structuredExposure_chainKeyAt {MsgEnc : ExecTrace → Bytes → Prop} {tr : ExecTrace}
    {dh₁ ikm ck₀ : Bytes} {m j : Nat} (hroot : CompChainRootFrom1 dh₁ ikm m ck₀)
    (hexp : StructuredExposure MsgEnc tr (chainKeyAt ck₀ j)) :
    CompromisedKey tr (chainKeyAt ck₀ j) := by
  generalize hq : chainKeyAt ck₀ j = q at hexp
  cases hexp with
  | rand _ =>
    cases j with
    | zero => obtain ⟨_, _, rfl⟩ := hroot.exists_hkdfBlock2; exact (mkRand_ne_kdfExtract _ _ _ _ hq.symm).elim
    | succ _ => rw [chainKeyAt_succ_eq_kdfCk_fst] at hq; exact (mkRand_ne_kdfExtract _ _ _ _ hq.symm).elim
  | pqr =>
    cases j with
    | zero => obtain ⟨p, i, rfl⟩ := hroot.exists_hkdfBlock2; exact (hkdfBlock2_ne_hkdfBlock3 p i _ _ hq).elim
    | succ _ => rw [chainKeyAt_succ_eq_kdfCk_fst] at hq; exact (litByte_ne_concat _ _ _ (hmac_inj hq).2).elim
  | exposedRK hrk _ =>
    obtain ⟨_, _, _, hrk⟩ := hrk
    exact (hkdfBlock1_ne_compChainRootFrom1_chainKeyAt hroot (hq.trans hrk).symm).elim
  | exposedMK hseed _ => obtain ⟨_, rfl⟩ := hseed; exact (compChainRootFrom1_chainKeyAt_ne_kdfCk_snd hroot j hq).elim
  | @exposedCKs s' _ ns rIdx' _ hev => exact .inr (.inr (.inl ⟨s', ns, rIdx', hev⟩))
  | @exposedCKr s' _ nr rIdx' _ hev => exact .inr (.inr (.inr (.inl ⟨s', nr, rIdx', hev⟩)))

theorem inv_structuredExposure_hkdfBlock1 {MsgEnc : ExecTrace → Bytes → Prop} {tr : ExecTrace}
    (hevOK : ∀ ev, tr.EventLogged ev → CompEventScheduleOK tr ev)
    {rk : Bytes} (hb1 : ∃ p i, rk = hkdfBlock1 p i) (hexp : StructuredExposure MsgEnc tr rk) :
    CompromisedKey tr rk := by
  obtain ⟨p, i, hrk_eq⟩ := hb1
  generalize hq : rk = q at hexp
  cases hexp with
  | rand _ => exact (mkRand_ne_kdfExtract _ _ _ _ (hrk_eq.symm.trans hq).symm).elim
  | pqr => exact (hkdfBlock1_ne_hkdfBlock3 p i _ _ (hrk_eq.symm.trans hq)).elim
  | exposedCKs _ hev | exposedCKr _ hev =>
    obtain ⟨_, _, _, _, _, _, _, hroot', hck⟩ := hevOK _ hev
    exact (hkdfBlock1_ne_compChainRootFrom1_chainKeyAt hroot' (hrk_eq.symm.trans (hq.trans hck))).elim
  | exposedMK hseed _ => obtain ⟨_, rfl⟩ := hseed; exact (hkdfBlock1_ne_kdfCk_snd p i _ (hrk_eq.symm.trans hq)).elim
  | @exposedRK s' _ rIdx' _ hev => exact .inl ⟨s', rIdx', hev⟩

/-! ## Parametric Handshake-Compromise Bridge & `composed_forward_secrecy` -/

private theorem handshakeExcusedAt_of_structured_hmac_zeroSalt {MsgEnc : ExecTrace → Bytes → Prop}
    {tr : ExecTrace} (hinv : SpqrInv tr)
    (hMsgPub : ∀ t sz, MsgEnc tr (mkRand t sz) → Pub tr (mkRand t sz))
    {doneIdx : Nat} {ikm : Bytes} (hhk : HandshakeKeysAt tr doneIdx (pqxdhKdf ikm))
    (hclosed : CompTrClosed (StructuredExposure MsgEnc tr) (hmac zeroSalt ikm)) :
    HandshakeWasCompromisedAt tr doneIdx := by
  have hE := isAtomic_structuredExposure MsgEnc tr
  have hpub_rnd : ∀ {t sz}, CompTrClosed (StructuredExposure MsgEnc tr) (rnd t sz) → Pub tr (rnd t sz) :=
    fun h => ((structuredExposure_mkRand_iff MsgEnc tr _ _).mp (CompTrClosed.inv_rnd h)).elim
      (pub_of_knows hinv) (hMsgPub _ _)
  have hinv_ag := @CompTrClosed.inv_agree_dhPk_of_nonDh (StructuredExposure MsgEnc tr)
    (not_structuredExposure_dh_pack MsgEnc tr)
  have hinv_ss := @CompTrClosed.inv_ss_of_nonSs (StructuredExposure MsgEnc tr)
    (not_structuredExposure_ss MsgEnc tr)
  have hikm_inv : ∀ d1 d2 d3 d4 ss, pqxdhKdf ikm = pqxdhKdf (pqxdhIkm d1 d2 d3 d4 ss) →
      (CompTrClosed (StructuredExposure MsgEnc tr) d1 ∧
       CompTrClosed (StructuredExposure MsgEnc tr) d2 ∧
       CompTrClosed (StructuredExposure MsgEnc tr) d3 ∧
       (∀ d, d4 = some d → CompTrClosed (StructuredExposure MsgEnc tr) d) ∧
       CompTrClosed (StructuredExposure MsgEnc tr) ss) ∨ False := fun d1 d2 d3 d4 ss hEq => by
    have heq : ikm = pqxdhIkm d1 d2 d3 d4 ss := pqxdhKdf_rk_inj (congrArg HandshakeKeys.rk hEq)
    exact .inl (pqxdhIkm_inv_generic (CompTrClosed.inv_concat hE)
      ((CompTrClosed.inv_kdfExtract_ikm (heq ▸ hclosed)).resolve_left
        (not_structuredExposure_hmac_zeroSalt_concat MsgEnc tr _ _)))
  rcases hhk with ⟨a, b, ikA, ikB, spk, pqpk, opk, ⟨ek, ct, hA⟩ | ⟨ek, ct, hB⟩⟩
  · exact .inl ⟨a, b, ikA, ikB, spk, pqpk, opk, ek, ct, pqxdhKdf ikm, hA,
      (aliceHandshakeWasCompromised_of_closed hinv hpub_rnd hinv_ag hinv_ss hA hikm_inv).resolve_right id⟩
  · exact .inr ⟨b, a, ikB, ikA, spk, pqpk, opk, ek, ct, pqxdhKdf ikm, hB,
      (bobHandshakeWasCompromised_of_closed hinv hpub_rnd hinv_ag hinv_ss hB hikm_inv).resolve_right id⟩

theorem handshakeRootCompromised_of_structured_hmac_zeroSalt {MsgEnc : ExecTrace → Bytes → Prop}
    {tr : ExecTrace} (hinv : SpqrInv tr)
    (hMsgPub : ∀ t sz, MsgEnc tr (mkRand t sz) → Pub tr (mkRand t sz))
    {doneIdx : Nat} {ikm k : Bytes} (hhk : HandshakeKeysAt tr doneIdx (pqxdhKdf ikm))
    (hclosed : CompTrClosed (StructuredExposure MsgEnc tr) (hmac zeroSalt ikm))
    (hk : k = (pqxdhKdf ikm).rk ∨ k = (pqxdhKdf ikm).ck) :
    HandshakeRootCompromised tr k := by
  refine ⟨⟨pqxdhKdf ikm, doneIdx, hhk, hk⟩, fun keys' j' hhk' hk' => ?_⟩
  obtain ⟨ikm', rfl⟩ := CompPubInv.handshakeKeysAt_eq_pqxdhKdf hinv hhk'
  have hikm : ikm = ikm' := by
    rcases hk with rfl | rfl <;> rcases hk' with h₂ | h₂
    · exact pqxdhKdf_rk_inj h₂
    · exact (hkdfBlock1_ne_hkdfBlock2 _ _ _ _ h₂).elim
    · exact (hkdfBlock1_ne_hkdfBlock2 _ _ _ _ h₂.symm).elim
    · exact pqxdhKdf_ck_inj h₂
  subst hikm; exact handshakeExcusedAt_of_structured_hmac_zeroSalt hinv hMsgPub hhk' hclosed

private theorem inv_kdfRk_pair {E : Bytes → Prop}
    (hprk : ∀ r p s, ¬ E (kdfExtract r (DiffieHellman.dh p s)))
    {rk dh₁ : Bytes} (hd : ∃ p s, dh₁ = DiffieHellman.dh p s) :
    (CompTrClosed E (kdfRk rk dh₁).1 → E (kdfRk rk dh₁).1 ∨ CompTrClosed E rk) ∧
    (CompTrClosed E (kdfRk rk dh₁).2 → E (kdfRk rk dh₁).2 ∨ CompTrClosed E rk) := by
  have step : ∀ {x}, CompTrClosed E (kdfExtract (hmac rk dh₁) x) →
      E (kdfExtract (hmac rk dh₁) x) ∨ CompTrClosed E rk := fun h =>
    (CompTrClosed.inv_kdfExtract_salt h).elim .inl fun h1 =>
      let ⟨_, _, hdh⟩ := hd
      (CompTrClosed.inv_kdfExtract_salt (hdh ▸ h1)).elim (fun e => (hprk _ _ _ e).elim) .inr
  exact ⟨step, step⟩

private theorem inv_compRkSteps_descends {E : Bytes → Prop}
    (hprk : ∀ r p s, ¬ E (kdfExtract r (DiffieHellman.dh p s)))
    {dh₁ rk₀ rk : Bytes} {d : Nat} (hd : ∃ p s, dh₁ = DiffieHellman.dh p s)
    (hrk : CompRkSteps dh₁ d rk₀ rk) (h : CompTrClosed E rk) :
    (∃ d' ≤ d, ∃ rk', CompRkSteps dh₁ d' rk₀ rk' ∧ RootDescends rk' rk ∧ E rk') ∨
      CompTrClosed E rk₀ := by
  induction hrk with
  | zero => exact .inr h
  | @step_one rk₀' =>
    exact ((inv_kdfRk_pair hprk hd).1 h).elim
      (fun hexp => .inl ⟨1, Nat.le_refl 1, _, .step_one rk₀', .refl, hexp⟩) .inr
  | @step_succ k _ _ _ _ hprev ih =>
    rcases CompTrClosed.inv_createChain_fst hprk h with hexp | hprev_c
    · exact .inl ⟨k + 2, Nat.le_refl _, _, .step_succ hprev, .refl, hexp⟩
    · exact (ih hprev_c).elim
        (fun ⟨d', hd', rk', hrk', hdesc, hexp⟩ =>
          .inl ⟨d', Nat.le_succ_of_le hd', rk', hrk', .step hdesc, hexp⟩) .inr

/-- Forward secrecy (`FSQuery`) holds on every reachable trace of the composed protocol. -/
theorem composed_forward_secrecy : Security.ForwardSecrecy := fun tr hreach => by
  have hinv := spqrInv_of_reachable tr hreach
  have hevOK := (compScheduleInv_reachable hreach).eventOK
  have hMsgPub : ∀ t sz, MsgEncRandAt tr (mkRand t sz) → Pub tr (mkRand t sz) :=
    fun _ _ hmsg => Pub.rand (.inr (.inr (.inr (.inr (.inr (.inr (.inr hmsg)))))))
  have hprk := not_structuredExposure_kdfExtract_dh MsgEncRandAt tr
  intro mk pqSalt ⟨_, dir, n, _, _, hev⟩ htrkn
  have hknown := htrkn.imp (attackerKnows_implies_compTrClosed hreach)
    (attackerKnows_implies_compTrClosed hreach)
  have hdo : ∀ {doneIdx m : Nat} {dh₁ ikm ck₀ : Bytes},
      HandshakeKeysAt tr doneIdx (pqxdhKdf ikm) →
      (∃ p sk, dh₁ = DiffieHellman.dh (X25519.normalizeX25519Key p) sk) →
      CompChainRootFrom1 dh₁ ikm m ck₀ → mk = (kdfCk (chainKeyAt ck₀ n.toNat)).2 →
      CompromisedKey tr mk ∨ (∃ ck, DerivesMsgKey ck mk ∧ CompromisedKey tr ck) ∨
      (∃ rk ck, DerivesChain rk ck ∧ DerivesMsgKey ck mk ∧ CompromisedKey tr rk) := by
    intro doneIdx m dh₁ ikm ck₀ hhk hd hroot hseed
    subst hseed
    have hd_any : ∃ p s, dh₁ = DiffieHellman.dh p s := let ⟨p, sk, hdh⟩ := hd; ⟨_, sk, hdh⟩
    have hdm₀ : DerivesMsgKey ck₀ (kdfCk (chainKeyAt ck₀ n.toNat)).2 := ⟨n.toNat, rfl⟩
    have hrk0_exc : 1 ≤ m → CompTrClosed (CompStructuredExposure tr) (pqxdhKdf ikm).rk →
        ∃ rk ck, DerivesChain rk ck ∧ DerivesMsgKey ck (kdfCk (chainKeyAt ck₀ n.toNat)).2 ∧
          CompromisedKey tr rk := fun hm hrk₀ => by
      rcases CompTrClosed.inv_kdfExtract_salt hrk₀ with hexp | hprk_c
      · exact (not_structuredExposure_pqxdhKdf_rk MsgEncRandAt tr ikm hexp).elim
      · exact ⟨(pqxdhKdf ikm).rk, ck₀, hroot.derivesChain_root_of_pos hm hd, hdm₀,
          .inr (.inr (.inr (.inr (.inr (.inl
            (handshakeRootCompromised_of_structured_hmac_zeroSalt hinv hMsgPub hhk hprk_c (.inl rfl)))))))⟩
    have hseed_c := CompTrClosed.inv_trKeyKnown
      (not_structuredExposure_trMsgKeys_cipherKey MsgEncRandAt tr)
      (not_structuredExposure_hmac_kdfCk_snd MsgEncRandAt tr) hknown
    rcases CompTrClosed.inv_kdfCk_snd_chainKeyAt hseed_c with hexp | ⟨j, hj, hexp⟩ | hck₀
    · exact .inl (inv_structuredExposure_kdfCk_snd hevOK _ hexp)
    · exact .inr (.inl ⟨chainKeyAt ck₀ j, derivesMsgKey_of_chainKeyAt_le hj rfl,
        inv_structuredExposure_chainKeyAt hroot hexp⟩)
    · rcases m with _ | _ | k
      · rcases CompTrClosed.inv_kdfExtract_salt (hroot ▸ hck₀) with hexp | hprk_c
        · exact .inr (.inl ⟨ck₀, hdm₀,
            inv_structuredExposure_chainKeyAt (m := 0) (j := 0) hroot (by rw [chainKeyAt, hroot]; exact hexp)⟩)
        · exact .inr (.inl ⟨ck₀, hdm₀, .inr (.inr (.inr (.inr (.inr (.inl
            (handshakeRootCompromised_of_structured_hmac_zeroSalt hinv hMsgPub hhk hprk_c (.inr hroot)))))))⟩)
      · rcases (inv_kdfRk_pair hprk hd_any).2 (hroot ▸ hck₀) with hexp | hrk₀
        · exact .inr (.inl ⟨ck₀, hdm₀,
            inv_structuredExposure_chainKeyAt (m := 1) (j := 0) hroot (by rw [chainKeyAt, hroot]; exact hexp)⟩)
        · exact .inr (.inr (hrk0_exc (Nat.le_refl 1) hrk₀))
      · obtain ⟨rk_prev, pk, sk, hrk, hck_eq⟩ := hroot
        rcases CompTrClosed.inv_createChain_snd hprk (hck_eq ▸ hck₀) with hexp | hrk_prev
        · exact .inr (.inl ⟨ck₀, hdm₀,
            inv_structuredExposure_chainKeyAt (m := k + 2) (j := 0) ⟨rk_prev, pk, sk, hrk, hck_eq⟩
              (by rw [chainKeyAt, hck_eq]; exact hexp)⟩)
        · rcases inv_compRkSteps_descends hprk hd_any hrk hrk_prev with
            ⟨_, _, rk', hrk', hdesc, hexp⟩ | hrk₀
          · exact .inr (.inr ⟨rk', ck₀, ⟨rk_prev, pk, sk, hdesc, hck_eq⟩, hdm₀,
              inv_structuredExposure_hkdfBlock1 hevOK hrk'.exists_hkdfBlock1 hexp⟩)
          · exact .inr (.inr (hrk0_exc (by omega) hrk₀))
  cases dir <;> {
    obtain ⟨_, _, _, _, _, _, hs, hroot, hseed⟩ := hevOK _ hev
    exact hdo hs.2.1 hs.exists_dh hroot hseed }

end Symbolic.Swarm.COMPOSED.CompRatchet
