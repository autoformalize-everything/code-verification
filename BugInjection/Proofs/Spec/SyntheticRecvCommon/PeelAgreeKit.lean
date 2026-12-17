/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanTraceKit
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.EncMsgRepKit
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
public import Symbolic.Proofs.Swarm.CREF.Initiate.PostTrace -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie -- proof-setup: allow-public-import
public import Symbolic.Proofs.Tests.Shared.Composed.HonestSession
import BugInjection.Proofs.Spec.Common443.CompPrefixInvAlice
import BugInjection.Proofs.Spec.Common443.CompRPreMemoSound
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyStart
import Symbolic.Proofs.Swarm.CREF.Initiate.InitOk35Pure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.UA.BI.Step
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import DY.Trace.Basic
import DY.Trace.Monad
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Shared Peeling, `Preserves`, PKI/Party Invariants, and Gamma Congruence Kit (`PeelAgreeKit`)

Consolidates duplicated clean-prefix proof infrastructure across `SyntheticKeepOpk` and
`SyntheticRecvChainPrivRetained`:
1. `gamma_spqr*`, `gamma_symEncE`, `gamma_KemPk`, `gamma_Sign`, `SpqrStateAgree`,
   `StateBytesAgree`, `spqrSend_gamma_congr`, `createChain_gamma_congr`, `stateBytesAgree_encrypt`.
2. Step projections (`step_le_next`, `runSteps_append`, `step_ok_*`, `step_next_*`,
   `step_messageEncrypt_inv`), front-to-back event peeling (`PeeledCall`, `evsRangeOf`,
   `PeeledValidOf`, `peel_evsRangeOf`), and `DrawsMatch` coin pinning (`drawsMatch_single_pin`,
   `alice_draws_pin`).
3. Trace entry peeling (`at?_of_le_lt`, `peel_non`, `runSteps_network_preserves`), the generic
   6-step `preserves_party_step` engine, `PkiUnchangedAt`, `NoPartyState`, `NoNewPartyState`,
   `pin_current_snapshot`, and `t4`/`t4Opk` case pins.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PeelAgreeKit

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes Participant Trace Traceful ExecTrace ExecTraceTypes TraceEntryHas)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent KeyKind agree)
open DY.Libsignal.TripleRatchet
  (TRState TREvent createChain kdfCk trMsgKeys computeMac trHonestWireMsg messageVersion
   isCurrentSnapshot messageDecrypt messageDecryptSkipped u32Max)
open DY.Libsignal.Composed (ComposedEvent reachability)
open DY.Libsignal.Refinement (ExternCryptoLawsHold aesCbcEncryptSymbol canonicalVariation)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step Move VisEntry BundlePreKeyIds
   gamma gamma' concretizeAll concretizeSpqrInit concretizeSpqrSendState concretizeSpqrSendKey
   concretizeSpqrSendMsg concretizeKemPk concretizeSign trWireBytes spqrKeyBytes
   randTerm rngEntry kyberCoinEntries slice setupTrace runSteps StepsWF GhostWF DrawsMatch
   RunMatches MatchesEventsAt nextBundleIds stepIn)
open Symbolic.Swarm.COMPOSED.CompTrace
  (Preserves TRStEntry RndE NetE TRStE PQStE PQEvE CEvE TREvE
   at?_append_cases proj_inj_eq run_bind_fst)
open Symbolic.Swarm.CREF
  (bks_stored_of_getLocalState bks_lt_length_of_at? isCurrentSnapshot_false_of_later)
open Symbolic.Swarm.CREF.TR
  (Runs gamma_rand gamma_concat gamma_hmac gamma_dhPk gamma_spqrChainKey gamma_trMsgKeys_cipherKey
   gamma_trMsgKeys_iv gamma_trMsgKeys_macKey gamma_computeMac gamma_agree gamma_createChain_snd
   gamma_kdfCk_fst gamma_kdfCk_snd gamma_hkdfBlock1 gamma_whisperRatchet gamma_spqrIdx)
open Symbolic.Swarm.CREF.TR.RecvHistStep2 (traceStatesP_setupTrace traceStatesP_at?_st)
open Symbolic.Proofs.Swarm.UA.BI.Step (stepIn_ok next_network)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next run_bind_pure_snd gamma_randTerm_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (storeLocalState_tr_snd_eq logEvent_snd_eq)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (rnd encSt encSig encMsg StT registerIdentityTr genSignedPrekeyTr genPQPrekeyTr
   genOneTimePrekeyTr)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB opkB t1 t2 t3 t4 t4Opk t1_length t2_length t3_length t4_length t4Opk_length)
open Symbolic.BugInjection.Proofs.Common443.CompRPreMemoSound (ms_pack_sym)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit
  (append_len at?_append_at encTrGen t4_entry_facts)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.EncMsgRepKit (gamma_trHonestWireMsgE)

/-! ## 1. Gamma Equations, `SpqrStateAgree`, and `StateBytesAgree` -/

theorem gamma_spqrInitE (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (a p : Bytes) :
    gamma interp S g (DY.Spqr.spqrInit a p) =
      S.init (gamma interp S g a) (gamma interp S g p) := by
  unfold gamma gamma' DY.Spqr.spqrInit
  rw [DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll interp S g)]; rfl

theorem gamma_spqrSendStateE (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (st c : Bytes) :
    gamma interp S g (({ st, coins := c } : DY.Spqr.SendState.SubF Bytes).pack) =
      S.sendState (gamma interp S g st) (gamma interp S g c) := by
  unfold gamma gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll interp S g)]; rfl

theorem gamma_spqrSendKeyE (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (st c : Bytes) :
    gamma interp S g (({ st, coins := c } : DY.Spqr.SendKey.SubF Bytes).pack) =
      spqrKeyBytes (S.sendKey (gamma interp S g st) (gamma interp S g c)) := by
  unfold gamma gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrSendKey S) (concretizeAll interp S g)]; rfl

theorem gamma_spqrSendMsgE (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (st c : Bytes) :
    gamma interp S g (({ st, coins := c } : DY.Spqr.SendMsg.SubF Bytes).pack) =
      S.sendMsg (gamma interp S g st) (gamma interp S g c) := by
  unfold gamma gamma'
  rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll interp S g)]; rfl

theorem gamma_KemPk (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (sk : Bytes) :
    gamma interp S g (DY.PQKem.kemPk sk) = S.kemPk (gamma interp S g sk) := by
  unfold gamma gamma'
  show ((({ sk } : DY.PQKem.Pk.SubF Bytes).pack).rec (concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll interp S g)]; rfl

theorem gamma_Sign (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (sk n m : Bytes) :
    gamma interp S g (DY.Signature.sign sk n m) =
      S.sign (gamma interp S g sk) (gamma interp S g n) (gamma interp S g m) := by
  unfold gamma gamma'
  show ((({ sk, nonce := n, msg := m } : DY.Signature.Sign.SubF Bytes).pack).rec
    (concretizeAll interp S g)).bytes = _
  rw [DY.Bytes.rec_eq (concretizeSign S) (concretizeAll interp S g)]; rfl

theorem gamma_symEncE (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (k iv m : Bytes) :
    gamma interp S g (DY.SymEnc.symEnc k iv m) =
      (interp aesCbcEncryptSymbol
        [gamma interp S g m, gamma interp S g k, (gamma interp S g iv).take 16]).getD [] := by
  unfold gamma
  have hpack : DY.SymEnc.symEnc k iv m =
      (({ key := k, iv := iv, msg := m } : DY.SymEnc.Enc.SubF Bytes).pack) := rfl
  rw [hpack, ms_pack_sym interp S g ⟨k, iv, m⟩]; rfl

theorem trHonestWireMsg_rk_inj {rk1 rk2 ct1 ct2 pq1 pq2 : Bytes} {ns1 pn1 ns2 pn2 : UInt32}
    (h : trHonestWireMsg rk1 ns1 pn1 ct1 pq1 = trHonestWireMsg rk2 ns2 pn2 ct2 pq2) :
    rk1 = rk2 := by
  have hpack :
      (({ version := messageVersion, senderRatchetKey := rk1, counter := ns1,
          previousCounter := pn1, ciphertext := ct1, pqRatchet := pq1,
          encodingVariation := canonicalVariation } : DY.TrWire.TrWireMsg.SubF Bytes).pack) =
      (({ version := messageVersion, senderRatchetKey := rk2, counter := ns2,
          previousCounter := pn2, ciphertext := ct2, pqRatchet := pq2,
          encodingVariation := canonicalVariation } : DY.TrWire.TrWireMsg.SubF Bytes).pack) := h
  exact congrArg DY.TrWire.TrWireMsg.SubF.senderRatchetKey (DY.BytesView.pack_inj.mp hpack)

theorem dhPk_rnd_inj {ts1 ts2 n1 n2 : Nat}
    (h : dhPk (rnd ts1 n1) = dhPk (rnd ts2 n2)) : ts1 = ts2 := by
  have hsk := congrArg DY.DiffieHellman.DhPk.SubF.sk
    (DY.BytesView.pack_inj.mp
      (h : (({ sk := rnd ts1 n1 } : DY.DiffieHellman.DhPk.SubF Bytes).pack) =
           (({ sk := rnd ts2 n2 } : DY.DiffieHellman.DhPk.SubF Bytes).pack)))
  exact congrArg DY.Random.Random.timestamp
    (DY.BytesView.pack_inj.mp
      (hsk : (({ timestamp := ts1, size := n1 } : DY.Random.Random Bytes).pack) =
             (({ timestamp := ts2, size := n2 } : DY.Random.Random Bytes).pack)))

def SpqrStateAgree (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g g' : Ghost) (spqr spqr' : Bytes) : Prop :=
  gamma interp S g spqr = gamma interp S g' spqr' ∧
    ((∃ k k' p, spqr = DY.Spqr.spqrInit k p ∧ spqr' = DY.Spqr.spqrInit k' p ∧
        gamma interp S g k = gamma interp S g' k' ∧
        gamma interp S g p = gamma interp S g' p) ∨
     (spqr.view? DY.Spqr.InitState.SubF = none ∧ spqr'.view? DY.Spqr.InitState.SubF = none))

structure StateBytesAgree (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g g' : Ghost) (st st' : TRState) : Prop where
  myIk_eq : gamma interp S g st.myIk = gamma interp S g' st'.myIk
  peerIk_eq : gamma interp S g st.peerIk = gamma interp S g' st'.peerIk
  rk_eq : gamma interp S g st.rk = gamma interp S g' st'.rk
  cks_eq : gamma interp S g st.cks = gamma interp S g' st'.cks
  dhs_eq : gamma interp S g st.dhs = gamma interp S g' st'.dhs
  spqr_agree : SpqrStateAgree interp S g g' st.spqr st'.spqr
  ns_eq : st.ns = st'.ns
  pn_eq : st.pn = st'.pn

theorem spqrStateAgree_init {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {k k' : Bytes} (p : Bytes)
    (hk : gamma interp S g k = gamma interp S g' k')
    (hp : gamma interp S g p = gamma interp S g' p) :
    SpqrStateAgree interp S g g' (DY.Spqr.spqrInit k p) (DY.Spqr.spqrInit k' p) := by
  refine ⟨?_, Or.inl ⟨k, k', p, rfl, rfl, hk, hp⟩⟩
  rw [gamma_spqrInitE, gamma_spqrInitE, hk, hp]

theorem spqrSend_gamma_congr {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g g' : Ghost} {spqr spqr' c c' : Bytes}
    (hsp : SpqrStateAgree interp S g g' spqr spqr')
    (hc : gamma interp S g c = gamma interp S g' c') :
    SpqrStateAgree interp S g g' (DY.Spqr.spqrSend spqr c).1 (DY.Spqr.spqrSend spqr' c').1 ∧
    gamma interp S g (DY.Spqr.spqrSend spqr c).2.1 =
      gamma interp S g' (DY.Spqr.spqrSend spqr' c').2.1 ∧
    gamma interp S g (DY.Spqr.spqrSend spqr c).2.2 =
      gamma interp S g' (DY.Spqr.spqrSend spqr' c').2.2 := by
  have hst1 : gamma interp S g (DY.Spqr.spqrSend spqr c).1 =
      gamma interp S g' (DY.Spqr.spqrSend spqr' c').1 := by
    unfold DY.Spqr.spqrSend; rw [gamma_spqrSendStateE, gamma_spqrSendStateE, hsp.1, hc]
  have hmsg : gamma interp S g (DY.Spqr.spqrSend spqr c).2.2 =
      gamma interp S g' (DY.Spqr.spqrSend spqr' c').2.2 := by
    unfold DY.Spqr.spqrSend; rw [gamma_spqrSendMsgE, gamma_spqrSendMsgE, hsp.1, hc]
  have hnone1 : (DY.Spqr.spqrSend spqr c).1.view? DY.Spqr.InitState.SubF = none :=
    DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF
      ({ st := spqr, coins := c } : DY.Spqr.SendState.SubF Bytes)
  have hnone2 : (DY.Spqr.spqrSend spqr' c').1.view? DY.Spqr.InitState.SubF = none :=
    DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF
      ({ st := spqr', coins := c' } : DY.Spqr.SendState.SubF Bytes)
  refine ⟨⟨hst1, Or.inr ⟨hnone1, hnone2⟩⟩, ?_, hmsg⟩
  rcases hsp.2 with ⟨k, k', p, rfl, rfl, hk, hp⟩ | ⟨hn1, hn2⟩
  · unfold DY.Spqr.spqrSend DY.Spqr.spqrInit
    rw [DY.BytesView.view_pack, DY.BytesView.view_pack]; dsimp only
    rw [gamma_spqrChainKey, gamma_spqrChainKey, hk, hp, gamma_spqrIdx, gamma_spqrIdx]
  · unfold DY.Spqr.spqrSend; rw [hn1, hn2]; dsimp only
    rw [gamma_spqrSendKeyE, gamma_spqrSendKeyE, hsp.1, hc]

theorem createChain_gamma_congr {interp : ExternInterpretation}
    (hEq : ExternCryptoLawsHold interp) {S : OpaqueSymbolSemantics} {g g' : Ghost}
    {rk rk' theirPk theirPk' ourSk ourSk' : Bytes}
    (hrk : gamma interp S g rk = gamma interp S g' rk')
    (hpk : gamma interp S g theirPk = gamma interp S g' theirPk')
    (hsk : gamma interp S g ourSk = gamma interp S g' ourSk') :
    gamma interp S g (createChain rk theirPk ourSk).1 =
      gamma interp S g' (createChain rk' theirPk' ourSk').1 ∧
    gamma interp S g (createChain rk theirPk ourSk).2 =
      gamma interp S g' (createChain rk' theirPk' ourSk').2 := by
  refine ⟨?_, ?_⟩
  · change gamma interp S g
        (DY.Libsignal.TripleRatchet.hkdfBlock1
          (DY.Libsignal.TripleRatchet.hmac rk (agree theirPk ourSk))
          (DY.Libsignal.TripleRatchet.lit "WhisperRatchet")) =
      gamma interp S g'
        (DY.Libsignal.TripleRatchet.hkdfBlock1
          (DY.Libsignal.TripleRatchet.hmac rk' (agree theirPk' ourSk'))
          (DY.Libsignal.TripleRatchet.lit "WhisperRatchet"))
    rw [gamma_hkdfBlock1, gamma_hkdfBlock1, gamma_hmac, gamma_hmac,
        gamma_agree interp hEq, gamma_agree interp hEq,
        gamma_whisperRatchet, gamma_whisperRatchet, hrk, hpk, hsk]
  · rw [gamma_createChain_snd interp hEq, gamma_createChain_snd interp hEq, hrk, hpk, hsk]

theorem stateBytesAgree_encrypt {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g g' : Ghost} {st st' : TRState} {coins coins' pt pt' : Bytes}
    (hst : StateBytesAgree interp S g g' st st')
    (hc : gamma interp S g coins = gamma interp S g' coins')
    (hpt : gamma interp S g pt = gamma interp S g' pt')
    (haddr : g.addr (encSig st coins (DY.Spqr.spqrSend st.spqr coins).2.1 pt).wire =
             g'.addr (encSig st' coins' (DY.Spqr.spqrSend st'.spqr coins').2.1 pt').wire) :
    StateBytesAgree interp S g g' (encSt st coins) (encSt st' coins') ∧
    gamma interp S g (encMsg st coins (DY.Spqr.spqrSend st.spqr coins).2.1 pt) =
      gamma interp S g' (encMsg st' coins' (DY.Spqr.spqrSend st'.spqr coins').2.1 pt') := by
  obtain ⟨hsp1, hpqKey, hpqMsg⟩ := spqrSend_gamma_congr hst.spqr_agree hc
  have hck1 : gamma interp S g (kdfCk st.cks).1 = gamma interp S g' (kdfCk st'.cks).1 := by
    rw [gamma_kdfCk_fst, gamma_kdfCk_fst, hst.cks_eq]
  have hseed : gamma interp S g (kdfCk st.cks).2 = gamma interp S g' (kdfCk st'.cks).2 := by
    rw [gamma_kdfCk_snd, gamma_kdfCk_snd, hst.cks_eq]
  refine ⟨⟨hst.myIk_eq, hst.peerIk_eq, hst.rk_eq, hck1, hst.dhs_eq, hsp1,
    congrArg (· + 1) hst.ns_eq, hst.pn_eq⟩, ?_⟩
  let pq1 := (DY.Spqr.spqrSend st.spqr coins).2.1
  let pq2 := (DY.Spqr.spqrSend st'.spqr coins').2.1
  have hckey : gamma interp S g (trMsgKeys pq1 (kdfCk st.cks).2).cipherKey =
      gamma interp S g' (trMsgKeys pq2 (kdfCk st'.cks).2).cipherKey := by
    rw [gamma_trMsgKeys_cipherKey, gamma_trMsgKeys_cipherKey, hpqKey, hseed]
  have hiv : gamma interp S g (trMsgKeys pq1 (kdfCk st.cks).2).iv =
      gamma interp S g' (trMsgKeys pq2 (kdfCk st'.cks).2).iv := by
    rw [gamma_trMsgKeys_iv, gamma_trMsgKeys_iv, hpqKey, hseed]
  have hmkey : gamma interp S g (trMsgKeys pq1 (kdfCk st.cks).2).macKey =
      gamma interp S g' (trMsgKeys pq2 (kdfCk st'.cks).2).macKey := by
    rw [gamma_trMsgKeys_macKey, gamma_trMsgKeys_macKey, hpqKey, hseed]
  have hct : gamma interp S g
      (DY.SymEnc.symEnc (trMsgKeys pq1 (kdfCk st.cks).2).cipherKey
        (trMsgKeys pq1 (kdfCk st.cks).2).iv pt) =
      gamma interp S g'
      (DY.SymEnc.symEnc (trMsgKeys pq2 (kdfCk st'.cks).2).cipherKey
        (trMsgKeys pq2 (kdfCk st'.cks).2).iv pt') := by
    rw [gamma_symEncE, gamma_symEncE, hckey, hiv, hpt]
  have hrk : gamma interp S g (dhPk st.dhs) = gamma interp S g' (dhPk st'.dhs) := by
    rw [gamma_dhPk, gamma_dhPk, hst.dhs_eq]
  have hwire : gamma interp S g (encSig st coins pq1 pt).wire =
      gamma interp S g' (encSig st' coins' pq2 pt').wire := by
    dsimp only [encSig]
    rw [gamma_trHonestWireMsgE, gamma_trHonestWireMsgE]
    change trWireBytes (g.addr (encSig st coins pq1 pt).wire) canonicalVariation _ _ =
      trWireBytes (g'.addr (encSig st' coins' pq2 pt').wire) canonicalVariation _ _
    rw [haddr, hrk, hst.ns_eq, hst.pn_eq, hct, hpqMsg]
  unfold encMsg
  rw [gamma_concat, gamma_concat]
  change gamma interp S g (encSig st coins pq1 pt).wire ++
      gamma interp S g (computeMac (trMsgKeys pq1 (kdfCk st.cks).2).macKey
        st.myIk st.peerIk (encSig st coins pq1 pt).wire) =
    gamma interp S g' (encSig st' coins' pq2 pt').wire ++
      gamma interp S g' (computeMac (trMsgKeys pq2 (kdfCk st'.cks).2).macKey
        st'.myIk st'.peerIk (encSig st' coins' pq2 pt').wire)
  rw [gamma_computeMac, gamma_computeMac, hmkey, hst.myIk_eq, hst.peerIk_eq, hwire]

/-! ## 2. Step Projections, Peeling (`PeeledValidOf`), and `DrawsMatch` Coin Pinning -/

theorem step_le_next (s : Step) (tr : ExecTrace) : tr ≤ s.next tr :=
  ((reachability.step s.toInput).2.run tr).2.property

theorem runSteps_append : ∀ (xs ys : List Step) (tr : ExecTrace),
    runSteps (xs ++ ys) tr = runSteps ys (runSteps xs tr)
  | [], _, _ => rfl
  | s :: xs, ys, tr => runSteps_append xs ys (s.next tr)

theorem runSteps_le : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => DY.Trace.le_refl tr
  | s :: ss, tr => DY.Trace.le_trans _ _ _ (step_le_next s tr) (runSteps_le ss (s.next tr))

theorem stepsWF_append_right :
    ∀ (pre : List Step) {ss : List Step} {tr : ExecTrace},
      StepsWF (pre ++ ss) tr → StepsWF ss (runSteps pre tr)
  | [], _, _, hwf => hwf
  | _ :: pre, _, _, ⟨_, _, hwf⟩ => stepsWF_append_right pre hwf

theorem preCond_of_stepIn (c : DY.ReachabilityConfig)
    [inst : DY.ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) (h : reachability.PreCond (stepIn c x) tr) :
    c.PreCond x tr :=
  (inst.pf_pre x tr).mpr h

theorem step_invisible_eq_network {s : Step} (h : s.cls = .invisible) :
    ∃ msg, s = .network msg := by
  cases s <;> simp [Step.cls] at h
  exact ⟨_, rfl⟩

theorem preCond_messageEncrypt {me : Participant} {stateIdx cl pq : Nat} {tr : ExecTrace}
    (h : (Step.messageEncrypt me stateIdx cl pq).PreCond tr) :
    isCurrentSnapshot tr stateIdx = true :=
  preCond_of_stepIn DY.Libsignal.TripleRatchet.messageEncrypt.reachability
    (me, stateIdx, cl, pq) tr h

theorem preCond_messageDecrypt {me : Participant} {stateIdx mIdx pq : Nat} {spqr : UInt32}
    {tr : ExecTrace} (h : (Step.messageDecrypt me stateIdx mIdx pq spqr).PreCond tr) :
    isCurrentSnapshot tr stateIdx = true :=
  preCond_of_stepIn messageDecrypt.reachability (me, stateIdx, mIdx, pq, spqr) tr h

theorem preCond_messageDecryptSkipped {me : Participant} {stateIdx mIdx sk pq : Nat}
    {spqr : UInt32} {tr : ExecTrace}
    (h : (Step.messageDecryptSkipped me stateIdx mIdx sk pq spqr).PreCond tr) :
    isCurrentSnapshot tr stateIdx = true :=
  preCond_of_stepIn messageDecryptSkipped.reachability (me, stateIdx, mIdx, sk, pq, spqr) tr h

theorem step_next_bobStart (b a : Participant) (kh : DY.Libsignal.PQXDH.BobKeyHandles)
    (regA : Nat) (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqr : UInt32)
    (tr : ExecTrace) :
    (Step.bobStart b a kh regA mh pqIdx spqr).next tr =
      (Move.bobStart b a kh regA mh pqIdx spqr 0).next tr := by
  dsimp only [Move.next, Move.act, Step.next, Step.toInput]
  erw [stepIn_next]; exact (run_bind_pure_snd _ tr).symm

theorem step_ok_encrypt (me : Participant) (stateIdx cl pq : Nat) (tr : ExecTrace) :
    (Step.messageEncrypt me stateIdx cl pq).ok tr =
      ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx cl pq).run tr).1.isSome :=
  stepIn_ok DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, cl, pq) tr

theorem step_next_encrypt (me : Participant) (stateIdx cl pq : Nat) (tr : ExecTrace) :
    (Step.messageEncrypt me stateIdx cl pq).next tr =
      ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx cl pq).run tr).2.val :=
  stepIn_next DY.Libsignal.TripleRatchet.messageEncrypt.reachability (me, stateIdx, cl, pq) tr

theorem step_ok_encryptAbort_false (me : Participant) (stateIdx : Nat) (tr : ExecTrace) :
    (Step.messageEncryptAbort me stateIdx).ok tr = false := by
  unfold Step.ok Step.toInput
  rw [stepIn_ok DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability (me, stateIdx) tr]
  dsimp only [DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability,
    DY.Libsignal.TripleRatchet.messageEncryptAbort]
  rw [run_bind_fst]
  rcases ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 with
    _ | _
  · rfl
  · dsimp only; rw [run_bind_fst, (Runs.genRand _ 32).1]; dsimp only
    rw [DY.Traceful.run_failure]; rfl

theorem step_ok_decrypt (me : Participant) (stateIdx mIdx pq : Nat) (spqr : UInt32)
    (tr : ExecTrace) :
    (Step.messageDecrypt me stateIdx mIdx pq spqr).ok tr =
      ((messageDecrypt me stateIdx mIdx pq spqr).run tr).1.isSome :=
  stepIn_ok messageDecrypt.reachability (me, stateIdx, mIdx, pq, spqr) tr

theorem step_next_decrypt (me : Participant) (stateIdx mIdx pq : Nat) (spqr : UInt32)
    (tr : ExecTrace) :
    (Step.messageDecrypt me stateIdx mIdx pq spqr).next tr =
      (Move.decrypt me stateIdx mIdx pq spqr false).next tr := by
  dsimp only [Move.next, Move.act, Step.next, Step.toInput]
  erw [stepIn_next]; exact (run_bind_pure_snd _ tr).symm

theorem step_ok_decryptSkipped (me : Participant) (stateIdx mIdx sk pq : Nat) (spqr : UInt32)
    (tr : ExecTrace) :
    (Step.messageDecryptSkipped me stateIdx mIdx sk pq spqr).ok tr =
      ((messageDecryptSkipped me stateIdx mIdx sk pq spqr).run tr).1.isSome :=
  stepIn_ok messageDecryptSkipped.reachability (me, stateIdx, mIdx, sk, pq, spqr) tr

theorem step_messageEncrypt_inv {tr : ExecTrace} {me : Participant} {stateIdx cl pq : Nat}
    (hlok : (Step.messageEncrypt me stateIdx cl pq).LocalOk tr)
    (hok : (Step.messageEncrypt me stateIdx cl pq).ok tr = true) :
    pq = tr.length + 2 ∧ ∃ st,
      ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      (Step.messageEncrypt me stateIdx cl (tr.length + 2)).next tr =
        encTrGen tr me stateIdx cl st (DY.Spqr.spqrSend st.spqr (rnd (tr.length + 1) cl)).2.1 := by
  have hpq_eq : pq = tr.length + 2 := by
    rcases hlok.2 with hpq2 | hpq3
    · exact hpq2
    · rw [hpq3] at hok; unfold DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx at hok
      rw [Symbolic.Proofs.Swarm.UA.XlateSteps.messageEncrypt_fail_not_ok] at hok; cases hok
  subst hpq_eq
  have hok_run :
      ((DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx cl (tr.length + 2)).run tr).1.isSome =
        true := by rwa [step_ok_encrypt] at hok
  unfold DY.Libsignal.TripleRatchet.messageEncrypt at hok_run; rw [run_bind_fst] at hok_run
  rcases hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 with
    _ | st
  · simp [hst] at hok_run
  · have hat_st : tr.at? stateIdx = some (StT me st) := bks_stored_of_getLocalState hst
    rw [hst, Symbolic.Swarm.COMPOSED.CompTrace.getLocalState_tr_snd] at hok_run
    dsimp only at hok_run
    have hns : st.ns ≠ u32Max := fun hmax => by
      rw [run_bind_fst] at hok_run
      simp only [_root_.guard, hmax, ne_eq, not_true_eq_false, ↓reduceIte,
        DY.Traceful.run_failure] at hok_run
      cases hok_run
    let pqSalt := (DY.Spqr.spqrSend st.spqr (rnd (tr.length + 1) cl)).2.1
    have hpq_at : (((tr.append (RndE 32)).append (RndE cl)).append (NetE pqSalt)).at?
        (tr.length + 2) = some (NetE pqSalt) :=
      at?_append_at _ _ (by simp only [append_len])
    exact ⟨rfl, st, rfl,
      (step_next_encrypt ..).trans (CleanTraceKit.Runs.messageEncryptGen hat_st hns hpq_at).2⟩

/-- One peeled party step `(pre, s, v)` matching `ev j`. -/
structure PeeledCall where
  pre : List Step
  s : Step
  v : List VisEntry

def evsRangeOf (ev : Nat → RunEvent) (j k : Nat) : List CliEvent :=
  if _ : j < k then .run (ev j) :: evsRangeOf ev (j + 1) k else []
termination_by k - j

theorem evsRangeOf_self (ev : Nat → RunEvent) (k : Nat) : evsRangeOf ev k k = [] := by
  unfold evsRangeOf; simp

theorem evsRangeOf_lt (ev : Nat → RunEvent) {j k : Nat} (h : j < k) :
    evsRangeOf ev j k = .run (ev j) :: evsRangeOf ev (j + 1) k := by
  conv => lhs; unfold evsRangeOf
  simp [h]

theorem evsRangeOf_snoc (ev : Nat → RunEvent) {j k : Nat} (h : j ≤ k) :
    evsRangeOf ev j (k + 1) = evsRangeOf ev j k ++ [.run (ev k)] := by
  by_cases hlt : j < k
  · rw [evsRangeOf_lt ev (by omega), evsRangeOf_lt ev hlt, List.cons_append,
        evsRangeOf_snoc ev hlt]
  · obtain rfl : j = k := by omega
    rw [evsRangeOf_self, List.nil_append, evsRangeOf_lt ev (by omega), evsRangeOf_self]
termination_by k - j

theorem take_eq_evsRangeOf {trace : List CliEvent} {ev : Nat → RunEvent} {N : Nat}
    (htake : ∀ {k}, k < N → trace.take (k + 1) = trace.take k ++ [.run (ev k)]) :
    ∀ {k : Nat}, k ≤ N → trace.take k = evsRangeOf ev 0 k
  | 0, _ => by simp [evsRangeOf_self]
  | k + 1, hk => by
    rw [htake (by omega), take_eq_evsRangeOf htake (by omega), evsRangeOf_snoc ev (Nat.zero_le k)]

/-- Inductive validity of a peeled call sequence `cs` for `evsRangeOf ev j (j + cs.length)`. -/
inductive PeeledValidOf (ev : Nat → RunEvent) (interp : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (visAll : List VisEntry) :
    Nat → Option BundlePreKeyIds → ExecTrace → List PeeledCall → List Step → Prop where
  | nil {j initIds tr tail} :
      (∀ x ∈ tail, ∃ msg, x = .network msg) →
      PeeledValidOf ev interp r S g visAll j initIds tr [] tail
  | cons {j initIds tr c cs rest} :
      (∀ x ∈ c.pre, ∃ msg, x = .network msg) →
      c.s.PreCond (runSteps c.pre tr) →
      c.s.LocalOk (runSteps c.pre tr) →
      RunMatches interp r S g (runSteps c.pre tr) c.s (ev j) c.v initIds →
      (∀ w ∈ c.v, w ∈ visAll) →
      PeeledValidOf ev interp r S g visAll (j + 1) (nextBundleIds initIds (ev j))
        (c.s.next (runSteps c.pre tr)) cs rest →
      PeeledValidOf ev interp r S g visAll j initIds tr (c :: cs) (c.pre ++ c.s :: rest)

theorem peel_evsRangeOf {ev : Nat → RunEvent} {N : Nat}
    (hnotrej : ∀ j < N, ¬ DY.Libsignal.Composed.Refinement.RunRejected (ev j))
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {visAll : List VisEntry} :
    ∀ (n j : Nat) {initIds : Option BundlePreKeyIds} {tr : ExecTrace}
      {ss : List Step} {vis : List VisEntry},
      j + n ≤ N → StepsWF ss tr →
      MatchesEventsAt interp r S g initIds tr ss (evsRangeOf ev j (j + n)) vis →
      (∀ w ∈ vis, w ∈ visAll) →
      ∃ cs : List PeeledCall, cs.length = n ∧
        PeeledValidOf ev interp r S g visAll j initIds tr cs ss
  | 0, j, _, _, _, _, _, _, hm, _ => by
    rw [Nat.add_zero, evsRangeOf_self] at hm
    cases hm with
    | nil hinv => exact ⟨[], rfl, .nil (fun x hx => step_invisible_eq_network (hinv x hx))⟩
  | n + 1, j, _, _, _, _, hjn, hwf, hm, hsub => by
    rw [evsRangeOf_lt ev (by omega)] at hm
    cases hm with
    | run0 _ hrej _ => exact False.elim (hnotrej j (by omega) hrej)
    | @run1 _ _ pre s _ _ _ v vs hinv hrm hrest =>
      obtain ⟨hpre, hlok, hwf_tail⟩ := stepsWF_append_right pre hwf
      rw [show j + (n + 1) = (j + 1) + n by omega] at hrest
      obtain ⟨cs, hlen, hpv⟩ := peel_evsRangeOf hnotrej n (j + 1) (by omega) hwf_tail hrest
        (fun w hw => hsub w (List.mem_append_right _ hw))
      exact ⟨⟨pre, s, v⟩ :: cs, by simp [hlen],
        .cons (fun x hx => step_invisible_eq_network (hinv x hx))
          hpre hlok hrm (fun w hw => hsub w (List.mem_append_left _ hw)) hpv⟩

theorem peeledValidOf_localOk_at {ev : Nat → RunEvent} {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {visAll : List VisEntry} :
    ∀ {j : Nat} {initIds : Option BundlePreKeyIds} {tr : ExecTrace}
      {cs : List PeeledCall} {ss : List Step},
      PeeledValidOf ev interp r S g visAll j initIds tr cs ss →
      ∀ (i : Nat) (c : PeeledCall), cs[i]? = some c → ∃ tr_i, c.s.LocalOk tr_i
  | _, _, _, _, _, .nil _, _, _, hget => by simp at hget
  | _, _, _, _, _, .cons _ _ hlok _ _ _, 0, _, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget; exact ⟨_, hlok⟩
  | _, _, _, _, _, .cons _ _ _ _ _ hpv, i + 1, c, hget => by
    simp only [List.getElem?_cons_succ] at hget
    exact peeledValidOf_localOk_at hpv i c hget

theorem forall₂_append_inv {α β : Type} {R : α → β → Prop} {xs : List α} {ys₁ ys₂ : List β}
    (h : List.Forall₂ R xs (ys₁ ++ ys₂)) :
    xs.take ys₁.length ++ xs.drop ys₁.length = xs ∧
    List.Forall₂ R (xs.take ys₁.length) ys₁ ∧ List.Forall₂ R (xs.drop ys₁.length) ys₂ := by
  refine ⟨List.take_append_drop _ _, ?_⟩
  induction ys₁ generalizing xs with
  | nil => exact ⟨.nil, by simpa using h⟩
  | cons y ys₁ ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      cases h with
      | cons hx hxs => obtain ⟨h1, h2⟩ := ih hxs; exact ⟨.cons hx h1, h2⟩

theorem flatten_len_of_all_4 :
    ∀ {xs : List HwBytes}, (∀ x ∈ xs, x.length = 4) → xs.flatten.length = 4 * xs.length
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x List.mem_cons_self
    have hxs := flatten_len_of_all_4 (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatten_cons, List.length_append, List.length_cons, hx, hxs]; omega

theorem flatten_drop_4mul_head? {xs : List HwBytes} (h4 : ∀ x ∈ xs, x.length = 4) :
    ∀ {j : Nat} (hj : j < xs.length), (xs.flatten.drop (4 * j)).head? = xs[j].head? := by
  induction xs with
  | nil => intro j hj; simp at hj
  | cons x xs ih =>
    intro j hj
    have hx4 : x.length = 4 := h4 x List.mem_cons_self
    cases j with
    | zero =>
      simp only [Nat.mul_zero, List.drop_zero, List.flatten_cons, List.getElem_cons_zero]
      cases x with | nil => simp at hx4 | cons _ _ => rfl
    | succ j' =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      rw [show 4 * (j' + 1) = x.length + 4 * j' by omega, List.drop_append,
          List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]
      exact ih (fun y hy => h4 y (List.mem_cons_of_mem _ hy)) (Nat.lt_of_succ_lt_succ hj)

theorem drawsMatch_single_pin_n {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {visAll rest : List VisEntry}
    {ts n : Nat} {coins : HwBytes} (hn : n ≠ 0)
    (hgwf : GhostWF g visAll) (hmem : rngEntry (randTerm ts n) ∈ visAll)
    (hdr : DrawsMatch interp r S g (rngEntry (randTerm ts n) :: rest) coins) :
    gamma interp S g (randTerm ts n) = coins.take n := by
  obtain ⟨_, _, ⟨tail, hcoins⟩, hfa⟩ := hdr
  obtain ⟨p, ps, hbm, _, rfl⟩ := List.forall₂_cons_right_iff.mp hfa
  have hp_eq : gamma interp S g (randTerm ts n) = p := List.singleton_inj.mp hbm.2
  have hp_len : p.length = n := by
    rw [← hp_eq, gamma_randTerm_eq _ _ _ _ _ hn]
    exact hgwf.1 _ hmem rfl ts n hn (by simp [rngEntry])
  change p ++ ps.flatten ++ tail = coins at hcoins
  rw [hp_eq, ← hcoins, List.append_assoc, ← hp_len, List.take_left]

theorem drawsMatch_single_pin {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {visAll rest : List VisEntry}
    {ts : Nat} {coins : HwBytes}
    (hgwf : GhostWF g visAll) (hmem : rngEntry (randTerm ts 32) ∈ visAll)
    (hdr : DrawsMatch interp r S g (rngEntry (randTerm ts 32) :: rest) coins) :
    gamma interp S g (randTerm ts 32) = coins.take 32 :=
  drawsMatch_single_pin_n (by decide) hgwf hmem hdr

theorem alice_draws_pin {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {visAll : List VisEntry} {ts0 : Nat}
    {anc : Option Nat} {coins kyberEnt : HwBytes}
    (hcoins_len : coins.length = 192) (hent_len : kyberEnt.length = 32)
    (hent_idx : ∀ j < 32, kyberEnt[j]? = (coins.drop (32 + 4 * j)).head?)
    (hgwf : GhostWF g visAll)
    (hsub : ∀ w ∈ (rngEntry (randTerm ts0 32) ::
        kyberCoinEntries (randTerm (ts0 + 1) 32) ++
          [{ rngEntry (randTerm (ts0 + 2) 32) with anchor := anc }]), w ∈ visAll)
    (hdr : DrawsMatch interp r S g
      (rngEntry (randTerm ts0 32) ::
        kyberCoinEntries (randTerm (ts0 + 1) 32) ++
          [{ rngEntry (randTerm (ts0 + 2) 32) with anchor := anc }]) coins) :
    gamma interp S g (randTerm ts0 32) = slice coins 0 32 ∧
    gamma interp S g (randTerm (ts0 + 1) 32) = kyberEnt ∧
    gamma interp S g (randTerm (ts0 + 2) 32) = slice coins 160 32 := by
  obtain ⟨pieces, _, ⟨tail_rem, hcoins_eq⟩, hrel⟩ := hdr
  simp only [List.cons_append] at hrel hsub
  rcases pieces with _ | ⟨p0, ps1⟩; · cases hrel
  cases hrel with | cons h0 hrel1 =>
  have hp0_eq : gamma interp S g (randTerm ts0 32) = p0 := by simpa [rngEntry] using h0.2
  have hp0_len : p0.length = 32 := by
    rw [← hp0_eq]; unfold randTerm; rw [gamma_rand]
    simpa using hgwf.1 _ (hsub _ List.mem_cons_self) rfl ts0 32 (by decide) (by simp [rngEntry])
  obtain ⟨hps1_split, hrel_kem, hrel_last⟩ := forall₂_append_inv hrel1
  have hkem_len : (kyberCoinEntries (randTerm (ts0 + 1) 32)).length = 32 := by
    simp [kyberCoinEntries]
  rw [hkem_len] at hrel_kem hrel_last hps1_split
  set ps_kem := ps1.take 32
  rcases hdrop : ps1.drop 32 with _ | ⟨p33, _ | _⟩
  · rw [hdrop] at hrel_last; cases hrel_last
  · rw [hdrop] at hrel_last hps1_split
    cases hrel_last with | cons hlast _ =>
    have hp33_eq : gamma interp S g (randTerm (ts0 + 2) 32) = p33 := by
      simpa [rngEntry] using hlast.2
    have hp33_len : p33.length = 32 := by
      have hm := hsub _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton_self _)))
      rw [← hp33_eq]; unfold randTerm; rw [gamma_rand]
      simpa using hgwf.1 _ hm rfl (ts0 + 2) 32 (by decide) (by simp [rngEntry])
    have hps_kem_len : ps_kem.length = 32 := hrel_kem.length_eq.trans hkem_len
    have hkem_item : ∀ (j : Nat) (hj : j < 32), (ps_kem[j]'(by omega)).length = 4 ∧
        (gamma interp S g (randTerm (ts0 + 1) 32)).length = 32 ∧
        (ps_kem[j]'(by omega)).head? = (gamma interp S g (randTerm (ts0 + 1) 32))[j]? := by
      intro j hj
      have hget := (List.forall₂_iff_get.mp hrel_kem).2 j (by omega) (by rw [hkem_len]; exact hj)
      simp only [List.get_eq_getElem, kyberCoinEntries, List.getElem_map, List.getElem_range] at hget
      obtain ⟨_, hlen4, t, ht_eq, hlen32, hhead⟩ := hget
      simp only [List.cons.injEq, and_true] at ht_eq; subst ht_eq; exact ⟨hlen4, hlen32, hhead⟩
    have hall4 : ∀ q ∈ ps_kem, q.length = 4 := fun q hq => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq; exact (hkem_item j (by omega)).1
    have hflat_kem_len : ps_kem.flatten.length = 128 := by
      rw [flatten_len_of_all_4 hall4, hps_kem_len]
    rw [show (p0 :: ps1).flatten = p0 ++ (ps_kem.flatten ++ p33) by
      rw [← hps1_split]; simp [List.flatten_cons, List.flatten_append]] at hcoins_eq
    have htail_nil : tail_rem = [] := List.eq_nil_of_length_eq_zero (by
      have hlen := congrArg List.length hcoins_eq
      simp only [List.length_append, hp0_len, hflat_kem_len, hp33_len, hcoins_len] at hlen; omega)
    rw [htail_nil, List.append_nil] at hcoins_eq
    have hs0 : slice coins 0 32 = p0 := by
      rw [← hcoins_eq]; unfold slice; simp only [List.drop_zero]; exact List.take_left' hp0_len
    have hs160 : slice coins 160 32 = p33 := by
      rw [← hcoins_eq, ← List.append_assoc]; unfold slice
      rw [List.drop_left' (by simp [hp0_len, hflat_kem_len]), List.take_of_length_le (by omega)]
    refine ⟨hp0_eq.trans hs0.symm, List.ext_getElem? fun j => ?_, hp33_eq.trans hs160.symm⟩
    have hlen_e1 := (hkem_item 0 (by decide)).2.1
    by_cases hj : j < 32
    · have hcoins_drop : (coins.drop (32 + 4 * j)).head? = (ps_kem.flatten.drop (4 * j)).head? := by
        rw [← hcoins_eq, show 32 + 4 * j = p0.length + 4 * j by omega, List.drop_append,
            List.drop_of_length_le (Nat.le_add_right _ _), List.nil_append,
            Nat.add_sub_cancel_left, List.drop_append]
        cases hdk : ps_kem.flatten.drop (4 * j) with
        | nil =>
          have h := congrArg List.length hdk
          simp only [List.length_drop, List.length_nil, hflat_kem_len] at h; omega
        | cons _ _ => rfl
      rw [← (hkem_item j hj).2.2, ← flatten_drop_4mul_head? hall4 (j := j) (by omega),
          ← hcoins_drop, hent_idx j hj]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rw [hdrop] at hrel_last; cases hrel_last with | cons _ hrem => cases hrem

/-! ## 3. Entry Peeling, Generic `preserves_party_step`, `PkiUnchangedAt`, and `NoNewPartyState` -/

abbrev PQStEntry :=
  DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState)
abbrev PQEvEntry := DY.ProtocolEvent.ExecEntryT PQXDHEvent
abbrev CEvEntry := DY.ProtocolEvent.ExecEntryT ComposedEvent

theorem at?_of_le_lt {E : Type} [ExecTraceTypes.Has E] {tr tr' : ExecTrace}
    (hle : tr ≤ tr') {i : Nat} (hi : i < tr.length) :
    (tr'.at? i : Option E) = (tr.at? i : Option E) := by
  have hi' : i < tr'.length := Nat.lt_of_lt_of_le hi (DY.Trace.length_le tr tr' hle)
  simp only [DY.Trace.at?, hi, hi', ↓reduceDIte]; rw [← DY.Trace.at_le tr tr' i hi hle]

theorem peel_non {E F : Type} [ExecTraceTypes.Has E] [ExecTraceTypes.Has F]
    {tr0 : ExecTrace} {e : E} {j : Nat} {v : F}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option F) = none)
    (h : ((tr0.append e).at? j : Option F) = some v) : (tr0.at? j : Option F) = some v := by
  rcases at?_append_cases h with ⟨_, h0⟩ | ⟨_, hp⟩
  · exact h0
  · rw [hnone] at hp; cases hp

theorem runSteps_network_preserves {Inv : ExecTrace → Prop}
    (hnet_step : ∀ m tr, Inv tr → Inv (tr.append (NetE m))) :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, ∃ msg, x = .network msg) → Inv tr → Inv (runSteps pre tr)
  | [], _, _, h => h
  | s :: pre, tr, hnet, h => by
    obtain ⟨m, rfl⟩ := hnet s List.mem_cons_self
    exact runSteps_network_preserves hnet_step pre
      (fun x hx => hnet x (List.mem_cons_of_mem _ hx))
      (by rw [next_network]; exact hnet_step m tr h)

theorem preserves_prodCasesOn {Inv : ExecTrace → Prop} {α β γ : Type} (p : α × β)
    (f : α → β → Traceful γ) (hf : ∀ a b, Preserves Inv (f a b)) :
    Preserves Inv (Prod.casesOn p f) := by rcases p with ⟨a, b⟩; exact hf a b

theorem preserves_optionCasesOn {Inv : ExecTrace → Prop} {α β : Type} (o : Option α)
    (noneCase : Traceful β) (someCase : α → Traceful β) (hn : Preserves Inv noneCase)
    (hs : ∀ a, Preserves Inv (someCase a)) : Preserves Inv (Option.casesOn o noneCase someCase) := by
  rcases o with _ | a; exact hn; exact hs a

local macro "preserves_step_tac" pg:ident ps:ident pst:ident pgk:ident plk:ident pe:ident
    psk:ident plm:ident plpq:ident plc:ident pltr:ident : tactic => `(tactic| repeat (first
  | with_reducible apply Preserves.bind | with_reducible apply Preserves.pure
  | with_reducible apply Preserves.failure | with_reducible apply $pg | with_reducible apply $ps
  | (apply $pst; rfl) | with_reducible apply Preserves.getLocalState_tr
  | with_reducible apply $pgk | with_reducible apply $plk
  | with_reducible apply Preserves.receiveMessage | with_reducible apply Preserves.getEntry
  | with_reducible apply Preserves.receiveSignalMsg
  | with_reducible apply Preserves.verifyMacAndDecrypt | with_reducible apply $pe
  | with_reducible apply $psk | with_reducible apply Preserves.guardP
  | with_reducible apply Preserves.guardTrace
  | with_reducible apply Preserves.requireTracePredicate
  | with_reducible apply Preserves.traceLength
  | (apply $plm; rfl) | (apply $plpq; intros; rintro ⟨⟩) | (apply $plc; rfl)
  | with_reducible apply $pltr | split | with_reducible intro))

theorem preserves_party_step {Inv : ExecTrace → Prop} {s : Step} {tr : ExecTrace}
    (hcls : s.cls = .party) (h0 : Inv tr)
    (hgen : ∀ n t, Inv t → Inv (t.append (RndE n)))
    (hsend : ∀ m t, Inv t → Inv (t.append (NetE m)))
    (hstoreTR : ∀ p (st : TRState) t, s.party? = some p → Inv t → Inv (t.append (TRStE p st)))
    (hlogPQ : ∀ (ev0 : PQXDHEvent) t,
      (∀ p pk vk c, ev0 ≠ PQXDHEvent.IdentityRegistered p pk vk c) →
      Inv t → Inv (t.append (PQEvE ev0)))
    (hlogC : ∀ p (st : TRState) d t, s.party? = some p →
      Inv t → Inv (t.append (CEvE (.HandshakeSession (st.sessionInfo p) d))))
    (hlogTR : ∀ (ev0 : TREvent) t, Inv t → Inv (t.append (TREvE ev0))) :
    Inv (s.next tr) := by
  have pgen : ∀ n, Preserves Inv (DY.Random.genRand n : Traceful Bytes) :=
    fun n t h => (Runs.genRand t n).2.symm ▸ hgen n t h
  have psend : ∀ m, Preserves Inv (DY.Network.sendMessage m) :=
    fun m t h => (Runs.sendMessage t m).2.symm ▸ hsend m t h
  have pstoreTR : ∀ p (st : TRState), s.party? = some p →
      Preserves Inv (DY.PersistentLocalState.storeLocalState p st) :=
    fun p st hp t h => by rw [storeLocalState_tr_snd_eq]; exact hstoreTR p st t hp h
  have plogPQ : ∀ (ev0 : PQXDHEvent),
      (∀ p pk vk c, ev0 ≠ PQXDHEvent.IdentityRegistered p pk vk c) →
      Preserves Inv (DY.ProtocolEvent.logEvent ev0) :=
    fun ev0 hnr t h => (Runs.logEvent t ev0).2.symm ▸ hlogPQ ev0 t hnr h
  have plogC : ∀ p (st : TRState) d, s.party? = some p →
      Preserves Inv (DY.ProtocolEvent.logEvent (ComposedEvent.HandshakeSession (st.sessionInfo p) d)) :=
    fun p st d hp t h => by rw [logEvent_snd_eq]; exact hlogC p st d t hp h
  have plogTR : ∀ ev0 : TREvent, Preserves Inv (DY.ProtocolEvent.logEvent ev0) :=
    fun ev0 t h => by rw [logEvent_snd_eq]; exact hlogTR ev0 t h
  have pgetK : ∀ p idx kind, Preserves Inv (DY.Libsignal.PQXDH.getKey p idx kind) :=
    fun p idx _ => Preserves.bind (Preserves.getLocalState_pq p idx) fun _ =>
      Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _
  have plook : ∀ p idx, Preserves Inv (DY.Libsignal.PQXDH.lookupIdentity p idx) := fun p idx => by
    unfold DY.Libsignal.PQXDH.lookupIdentity
    refine Preserves.bind (Preserves.getEntry idx) fun _ => ?_
    split; exact Preserves.bind (Preserves.guardP _) fun _ => Preserves.pure _
    exact Preserves.failure
  have pdhr : ∀ st pk, Preserves Inv (DY.Libsignal.TripleRatchet.dhRatchetStep st pk) := fun st pk => by
    rw [DY.Libsignal.TripleRatchet.dhRatchetStep_eq_guard]
    exact Preserves.bind (Preserves.guardP _) fun _ =>
      Preserves.bind (pgen 32) fun _ => Preserves.pure _
  have pens : ∀ st pk, Preserves Inv (DY.Libsignal.TripleRatchet.ensureReceiverChain st pk) := fun st pk => by
    rw [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]; split
    · exact Preserves.pure _
    · exact Preserves.bind (pdhr st pk) fun _ => Preserves.pure _
    · exact Preserves.failure
  have pskip : ∀ s0 pk rIdx src ck n k,
      Preserves Inv (DY.Libsignal.TripleRatchet.logSkippedKeys s0 pk rIdx src ck n k) :=
    fun s0 pk rIdx src ck n k => by
      induction k generalizing ck n with
      | zero => exact Preserves.pure _
      | succ k ih => exact Preserves.bind (plogTR _) fun _ => ih _ _
  have plmk : ∀ me s0 dir seed pqSalt n r par (st : TRState), s.party? = some me →
      Preserves Inv (DY.Libsignal.TripleRatchet.logMessageKeyAndStore me s0 dir seed pqSalt n r par st) :=
    fun me _ _ _ _ _ _ _ st hp => Preserves.bind (plogTR _) fun _ => pstoreTR me st hp
  have run_step : ∀ {α : Type} {f : Traceful α}, Preserves Inv f → Inv (f.run tr).2 := fun hf => hf tr h0
  cases s with
  | aliceStart a b idIdx regB bh =>
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    refine run_step (f := DY.Libsignal.Composed.aliceStart a b idIdx regB bh) (by
      unfold DY.Libsignal.Composed.aliceStart DY.Libsignal.PQXDH.aliceHandshake
      preserves_step_tac pgen psend pstoreTR pgetK plook pens pskip plmk plogPQ plogC plogTR)
  | bobStart b a kh regA mh pqIdx spqr =>
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    refine run_step (f := DY.Libsignal.Composed.bobStart b a kh regA mh pqIdx spqr) (by
      rw [DY.Libsignal.Composed.bobStart_eq_inline]; unfold DY.Libsignal.PQXDH.bobHandshake
      preserves_step_tac pgen psend pstoreTR pgetK plook pens pskip plmk plogPQ plogC plogTR)
  | messageEncrypt me stateIdx cl pq =>
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    refine run_step (f := DY.Libsignal.TripleRatchet.messageEncrypt me stateIdx cl pq) (by
      unfold DY.Libsignal.TripleRatchet.messageEncrypt
      preserves_step_tac pgen psend pstoreTR pgetK plook pens pskip plmk plogPQ plogC plogTR)
  | messageEncryptAbort me stateIdx =>
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    refine run_step (f := DY.Libsignal.TripleRatchet.messageEncryptAbort me stateIdx) (by
      unfold DY.Libsignal.TripleRatchet.messageEncryptAbort
      preserves_step_tac pgen psend pstoreTR pgetK plook pens pskip plmk plogPQ plogC plogTR)
  | messageDecrypt me stateIdx mIdx pq spqr =>
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    refine run_step (f := messageDecrypt me stateIdx mIdx pq spqr) (by
      rw [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
      preserves_step_tac pgen psend pstoreTR pgetK plook pens pskip plmk plogPQ plogC plogTR)
  | messageDecryptSkipped me stateIdx mIdx sk pq spqr =>
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
    refine run_step (f := messageDecryptSkipped me stateIdx mIdx sk pq spqr) (by
      unfold messageDecryptSkipped
      preserves_step_tac pgen psend pstoreTR pgetK plook pens pskip plmk plogPQ plogC plogTR)
  | _ => simp [Step.cls] at hcls

def PkiUnchangedAt (base : ExecTrace) (bound : Nat) (tr : ExecTrace) : Prop :=
  base ≤ tr ∧
  (∀ i p kst, bound ≤ i → (tr.at? i : Option PQStEntry) ≠ some ⟨⟨p, kst⟩⟩) ∧
  (∀ i p pk vk c, bound ≤ i → (tr.at? i : Option PQEvEntry) ≠ some ⟨.IdentityRegistered p pk vk c⟩)

theorem pkiUnchangedAt_base {base : ExecTrace} {bound : Nat} (hlen : base.length = bound) :
    PkiUnchangedAt base bound base :=
  ⟨DY.Trace.le_refl base,
   fun i _ _ hi hat => by
     have hlt := DY.Trace.at?_eq_some_implies_length_le (EntryT := PQStEntry) base i
     rw [hat, hlen] at hlt; simp at hlt; omega,
   fun i _ _ _ _ hi hat => by
     have hlt := DY.Trace.at?_eq_some_implies_length_le (EntryT := PQEvEntry) base i
     rw [hat, hlen] at hlt; simp at hlt; omega⟩

private theorem pkiUnchangedAt_append_non {base tr : ExecTrace} {bound : Nat} {E : Type}
    [ExecTraceTypes.Has E] (h : PkiUnchangedAt base bound tr) (e : E)
    (hnoneSt : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQStEntry) = none)
    (hnoneEv : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQEvEntry) = none) :
    PkiUnchangedAt base bound (tr.append e) :=
  ⟨DY.Trace.le_trans _ _ _ h.1 (DY.Trace.append_le tr e),
   fun i p kst hi hat => h.2.1 i p kst hi (peel_non hnoneSt hat),
   fun i p pk vk c hi hat => h.2.2 i p pk vk c hi (peel_non hnoneEv hat)⟩

theorem pkiUnchangedAt_runSteps_network {base : ExecTrace} {bound : Nat} :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, ∃ msg, x = .network msg) →
      PkiUnchangedAt base bound tr → PkiUnchangedAt base bound (runSteps pre tr) :=
  runSteps_network_preserves fun m _ h => pkiUnchangedAt_append_non h (NetE m) rfl rfl

theorem pkiUnchangedAt_step_party {base tr : ExecTrace} {bound : Nat} {s : Step}
    (hcls : s.cls = .party) (hpki : PkiUnchangedAt base bound tr) :
    PkiUnchangedAt base bound (s.next tr) :=
  preserves_party_step hcls hpki
    (fun n _ h => pkiUnchangedAt_append_non h (RndE n) rfl rfl)
    (fun m _ h => pkiUnchangedAt_append_non h (NetE m) rfl rfl)
    (fun p st _ _ h => pkiUnchangedAt_append_non h (TRStE p st) rfl rfl)
    (fun ev0 _ hnr h => ⟨DY.Trace.le_trans _ _ _ h.1 (DY.Trace.append_le _ _),
      fun i p kst hi hat => h.2.1 i p kst hi (peel_non rfl hat),
      fun i p pk vk c hi hat => by
        rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hproj⟩
        · exact h.2.2 i p pk vk c hi hat0
        · simp only [PQEvE, proj_inj_eq, Option.some.injEq] at hproj
          injection hproj with hev; exact hnr p pk vk c hev⟩)
    (fun p st d _ _ h =>
      pkiUnchangedAt_append_non h (CEvE (.HandshakeSession (st.sessionInfo p) d)) rfl rfl)
    (fun ev0 _ h => pkiUnchangedAt_append_non h (TREvE ev0) rfl rfl)

theorem t4_pqSt_cases {i : Nat} {p : Participant} {kst : PQXDHState}
    (hat : (t4.at? i : Option PQStEntry) = some ⟨⟨p, kst⟩⟩) :
    (p = "alice" ∧ kst = { kind := .identity, sk := ikA }) ∨
    (p = "bob" ∧ kst = { kind := .identity, sk := ikB }) ∨
    (p = "bob" ∧ kst = { kind := .signedPrekey, sk := spkB }) ∨
    (p = "bob" ∧ kst = { kind := .pqPrekey, sk := pqskB }) := by
  obtain ⟨ht1, ht2, ht3, ht4, _⟩ := t4_entry_facts
  rw [ht4] at hat; dsimp only [genPQPrekeyTr] at hat; iterate 2 replace hat := peel_non rfl hat
  rcases at?_append_cases hat with ⟨_, hat3⟩ | ⟨_, hproj4⟩
  · iterate 3 replace hat3 := peel_non rfl hat3
    rw [ht3] at hat3; dsimp only [genSignedPrekeyTr] at hat3; iterate 2 replace hat3 := peel_non rfl hat3
    rcases at?_append_cases hat3 with ⟨_, hat2⟩ | ⟨_, hproj3⟩
    · iterate 3 replace hat2 := peel_non rfl hat2
      rw [ht2] at hat2; dsimp only [registerIdentityTr] at hat2
      rcases at?_append_cases hat2 with ⟨_, hat2'⟩ | ⟨_, hproj2⟩
      · iterate 4 replace hat2' := peel_non rfl hat2'
        rw [ht1] at hat2'; dsimp only [registerIdentityTr] at hat2'
        rcases at?_append_cases hat2' with ⟨_, hat1'⟩ | ⟨_, hproj1⟩
        · iterate 4 replace hat1' := peel_non rfl hat1'
          have hlt := DY.Trace.at?_eq_some_implies_length_le (EntryT := PQStEntry) (Trace.nil : ExecTrace) i
          rw [hat1', DY.Trace.length_eq_1] at hlt; simp at hlt
        · rw [DY.Trace.length_eq_1] at hproj1; cases hproj1; exact Or.inl ⟨rfl, rfl⟩
      · rw [t1_length] at hproj2; cases hproj2; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rw [t2_length] at hproj3; cases hproj3; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · rw [t3_length] at hproj4; cases hproj4; exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

theorem t4_pqReg_cases {i : Nat} {p : Participant} {pk vk : Bytes} {c : Bool}
    (hat : (t4.at? i : Option PQEvEntry) = some ⟨.IdentityRegistered p pk vk c⟩) :
    (p = "alice" ∧ pk = dhPk ikA ∧ vk = DY.Signature.vk ikA) ∨
    (p = "bob" ∧ pk = dhPk ikB ∧ vk = DY.Signature.vk ikB) := by
  obtain ⟨ht1, ht2, ht3, ht4, _⟩ := t4_entry_facts
  rw [ht4] at hat; dsimp only [genPQPrekeyTr] at hat; iterate 3 replace hat := peel_non rfl hat
  rcases at?_append_cases hat with ⟨_, hat3⟩ | ⟨_, hproj4⟩
  · iterate 2 replace hat3 := peel_non rfl hat3
    rw [ht3] at hat3; dsimp only [genSignedPrekeyTr] at hat3; iterate 3 replace hat3 := peel_non rfl hat3
    rcases at?_append_cases hat3 with ⟨_, hat2⟩ | ⟨_, hproj3⟩
    · iterate 2 replace hat2 := peel_non rfl hat2
      rw [ht2] at hat2; dsimp only [registerIdentityTr] at hat2; iterate 3 replace hat2 := peel_non rfl hat2
      rcases at?_append_cases hat2 with ⟨_, hat1⟩ | ⟨_, hproj2⟩
      · replace hat1 := peel_non rfl hat1; rw [ht1] at hat1; dsimp only [registerIdentityTr] at hat1
        iterate 3 replace hat1 := peel_non rfl hat1
        rcases at?_append_cases hat1 with ⟨_, hat0⟩ | ⟨_, hproj1⟩
        · replace hat0 := peel_non rfl hat0
          have hlt := DY.Trace.at?_eq_some_implies_length_le (EntryT := PQEvEntry) (Trace.nil : ExecTrace) i
          rw [hat0, DY.Trace.length_eq_1] at hlt; simp at hlt
        · rw [DY.Trace.length_eq_1] at hproj1; cases hproj1; exact Or.inl ⟨rfl, rfl, rfl⟩
      · rw [t1_length] at hproj2; cases hproj2; exact Or.inr ⟨rfl, rfl, rfl⟩
    · cases hproj3
  · cases hproj4

theorem t4Opk_pqSt_cases {i : Nat} {p : Participant} {kst : PQXDHState}
    (hat : (t4Opk.at? i : Option PQStEntry) = some ⟨⟨p, kst⟩⟩) :
    (p = "alice" ∧ kst = { kind := .identity, sk := ikA }) ∨
    (p = "bob" ∧ kst = { kind := .identity, sk := ikB }) ∨
    (p = "bob" ∧ kst = { kind := .signedPrekey, sk := spkB }) ∨
    (p = "bob" ∧ kst = { kind := .pqPrekey, sk := pqskB }) ∨
    (p = "bob" ∧ kst = { kind := .oneTimePrekey, sk := opkB }) := by
  dsimp only [t4Opk, genOneTimePrekeyTr] at hat; replace hat := peel_non rfl hat
  rcases at?_append_cases hat with ⟨_, hat4⟩ | ⟨_, hprojOpk⟩
  · replace hat4 := peel_non rfl (peel_non rfl hat4)
    rcases t4_pqSt_cases hat4 with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rw [t4_length] at hprojOpk; cases hprojOpk; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

theorem t4Opk_pqReg_cases {i : Nat} {p : Participant} {pk vk : Bytes} {c : Bool}
    (hat : (t4Opk.at? i : Option PQEvEntry) = some ⟨.IdentityRegistered p pk vk c⟩) :
    (p = "alice" ∧ pk = dhPk ikA ∧ vk = DY.Signature.vk ikA) ∨
    (p = "bob" ∧ pk = dhPk ikB ∧ vk = DY.Signature.vk ikB) := by
  dsimp only [t4Opk, genOneTimePrekeyTr] at hat; iterate 2 replace hat := peel_non rfl hat
  rcases at?_append_cases hat with ⟨_, hat4⟩ | ⟨_, hprojOpk⟩
  · exact t4_pqReg_cases (peel_non rfl hat4)
  · cases hprojOpk

theorem t4Opk_no_entry {F : Type} [ExecTraceTypes.Has F]
    (hRnd : ∀ n, (TraceEntryHas.proj (TraceEntryHas.inj (⟨n⟩ : DY.Random.ExecEntryT) : ExecTrace.Entry) : Option F) = none)
    (hNet : ∀ m, (TraceEntryHas.proj (TraceEntryHas.inj (⟨m⟩ : DY.Network.ExecEntryT) : ExecTrace.Entry) : Option F) = none)
    (hPQSt : ∀ p s, (TraceEntryHas.proj (TraceEntryHas.inj (⟨⟨p, s⟩⟩ : PQStEntry) : ExecTrace.Entry) : Option F) = none)
    (hPQEv : ∀ e, (TraceEntryHas.proj (TraceEntryHas.inj (⟨e⟩ : PQEvEntry) : ExecTrace.Entry) : Option F) = none)
    {i : Nat} {v : F} (hat : (t4Opk.at? i : Option F) = some v) : False := by
  obtain ⟨ht1, ht2, ht3, ht4, _⟩ := t4_entry_facts
  dsimp only [t4Opk, genOneTimePrekeyTr] at hat
  repeat (first
    | (replace hat := peel_non (hRnd _) hat)
    | (replace hat := peel_non (hNet _) hat)
    | (replace hat := peel_non (hPQSt _ _) hat)
    | (replace hat := peel_non (hPQEv _) hat)
    | (rw [ht4] at hat; dsimp only [genPQPrekeyTr] at hat)
    | (rw [ht3] at hat; dsimp only [genSignedPrekeyTr] at hat)
    | (rw [ht2] at hat; dsimp only [registerIdentityTr] at hat)
    | (rw [ht1] at hat; dsimp only [registerIdentityTr] at hat))
  have hlt := DY.Trace.at?_eq_some_implies_length_le (EntryT := F) (Trace.nil : ExecTrace) i
  rw [hat, DY.Trace.length_eq_1] at hlt; simp at hlt

def NoPartyState (party : Participant) (tr : ExecTrace) : Prop :=
  ∀ i st, (tr.at? i : Option TRStEntry) ≠ some ⟨⟨party, st⟩⟩

theorem noPartyState_setupTrace (party : Participant) (r : ProtocolSetup) :
    NoPartyState party (setupTrace r) := fun _ _ hat =>
  traceStatesP_at?_st (traceStatesP_setupTrace (P := fun _ => False) r) hat

def NoNewPartyState (party : Participant) (tr₀ tr : ExecTrace) : Prop :=
  tr₀ ≤ tr ∧ ∀ j st, tr₀.length ≤ j → (tr.at? j : Option TRStEntry) ≠ some ⟨⟨party, st⟩⟩

theorem noNewPartyState_refl (party : Participant) (tr : ExecTrace) :
    NoNewPartyState party tr tr :=
  ⟨DY.Trace.le_refl tr, fun _ _ hj hat => absurd (bks_lt_length_of_at? hat) (by omega)⟩

theorem noNewPartyState_trans {party : Participant} {tr₀ tr₁ tr₂ : ExecTrace}
    (h01 : NoNewPartyState party tr₀ tr₁) (h12 : NoNewPartyState party tr₁ tr₂) :
    NoNewPartyState party tr₀ tr₂ :=
  ⟨DY.Trace.le_trans _ _ _ h01.1 h12.1, fun j st hj hat => by
    by_cases hlt : j < tr₁.length
    · rw [at?_of_le_lt h12.1 hlt] at hat; exact h01.2 j st hj hat
    · exact h12.2 j st (Nat.le_of_not_lt hlt) hat⟩

theorem noPartyState_of_noNew {party : Participant} {tr tr' : ExecTrace}
    (hnew : NoNewPartyState party tr tr') (h0 : NoPartyState party tr) :
    NoPartyState party tr' := fun i st hat => by
  by_cases hlt : i < tr.length
  · rw [at?_of_le_lt hnew.1 hlt] at hat; exact h0 i st hat
  · exact hnew.2 i st (Nat.le_of_not_lt hlt) hat

private theorem noNewPartyState_append_other {E : Type} [ExecTraceTypes.Has E]
    {party : Participant} {tr₀ tr : ExecTrace} (h : NoNewPartyState party tr₀ tr) (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option TRStEntry) = none) :
    NoNewPartyState party tr₀ (tr.append e) :=
  ⟨DY.Trace.le_trans _ _ _ h.1 (DY.Trace.append_le tr e),
   fun j st hj hat => h.2 j st hj (peel_non hnone hat)⟩

theorem noNewPartyState_runSteps_network {party : Participant} :
    ∀ (pre : List Step) (tr : ExecTrace),
      (∀ x ∈ pre, ∃ msg, x = .network msg) → NoNewPartyState party tr (runSteps pre tr) :=
  fun pre tr hnet =>
    runSteps_network_preserves (Inv := NoNewPartyState party tr)
      (fun m _ h => noNewPartyState_append_other h (NetE m) rfl) pre hnet
      (noNewPartyState_refl party tr)

theorem noNewPartyState_step_other {party : Participant} {s : Step} (tr : ExecTrace)
    (hcls : s.cls = .party) (hne : s.party? ≠ some party) :
    NoNewPartyState party tr (s.next tr) :=
  preserves_party_step hcls (noNewPartyState_refl party tr)
    (fun n _ h => noNewPartyState_append_other h (RndE n) rfl)
    (fun m _ h => noNewPartyState_append_other h (NetE m) rfl)
    (fun p st _ hp h => ⟨DY.Trace.le_trans _ _ _ h.1 (DY.Trace.append_le _ _), fun j st' hj hat => by
      rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hproj⟩
      · exact h.2 j st' hj hat0
      · simp only [TRStE, proj_inj_eq, Option.some.injEq] at hproj
        injection hproj with h1; injection h1 with hp_eq _; exact hne (hp_eq ▸ hp)⟩)
    (fun ev0 _ _ h => noNewPartyState_append_other h (PQEvE ev0) rfl)
    (fun p st d _ _ h =>
      noNewPartyState_append_other h (CEvE (.HandshakeSession (st.sessionInfo p) d)) rfl)
    (fun ev0 _ h => noNewPartyState_append_other h (TREvE ev0) rfl)

theorem pin_current_snapshot {party : Participant} {tr : ExecTrace} {idxP stateIdx : Nat}
    {stP st : TRState} {role : Bool}
    (hatP : (tr.at? idxP : Option TRStEntry) = some ⟨⟨party, stP⟩⟩)
    (hmaxP : ∀ j s, idxP < j → (tr.at? j : Option TRStEntry) ≠ some ⟨⟨party, s⟩⟩)
    (hrole : ∀ i s, (tr.at? i : Option TRStEntry) = some ⟨⟨party, s⟩⟩ → s.initiator = role)
    (hst : ((DY.PersistentLocalState.getLocalState party stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hcur : isCurrentSnapshot tr stateIdx = true) : stateIdx = idxP ∧ st = stP := by
  have hat := bks_stored_of_getLocalState hst
  have hle : stateIdx ≤ idxP := by by_contra hgt; exact hmaxP stateIdx st (by omega) hat
  by_cases hlt : stateIdx < idxP
  · rw [isCurrentSnapshot_false_of_later hat hatP hlt (by rw [hrole _ _ hatP, hrole _ _ hat])] at hcur
    cases hcur
  · obtain rfl : stateIdx = idxP := by omega
    rw [hatP] at hat; cases hat; exact ⟨rfl, rfl⟩

/-! ## 4. Shared Step-Inversion & Trace-Uniqueness Helpers -/

theorem findRecvChain_none_of_map_inj {α : Type} {f : α → HwBytes}
    (hinj : ∀ {a b}, f a = f b → a = b) {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {recv : List DY.Libsignal.TripleRatchet.RecvChain} {idxs : List α} {pk : Bytes} {idx : α}
    (hrecv : recv.map (fun c => gamma interp S g c.ratchetKey) = idxs.map f)
    (hpk : gamma interp S g pk = f idx) (hnot : idx ∉ idxs) :
    DY.Libsignal.TripleRatchet.findRecvChain recv pk = none := by
  unfold DY.Libsignal.TripleRatchet.findRecvChain
  cases hf : recv.find? (fun x => x.ratchetKey == pk) with
  | none => rfl
  | some c =>
    exfalso
    have heq := beq_iff_eq.mp (List.find?_some (p := fun x : DY.Libsignal.TripleRatchet.RecvChain => x.ratchetKey == pk) hf)
    have hmem : gamma interp S g c.ratchetKey ∈ recv.map (fun x => gamma interp S g x.ratchetKey) :=
      List.mem_map_of_mem (List.mem_of_find?_eq_some hf)
    rw [heq, hpk, hrecv, List.mem_map] at hmem
    obtain ⟨a, ha, hae⟩ := hmem
    exact hnot (hinj hae ▸ ha)

theorem encTrGen_at_and_unique (tr : ExecTrace) (me : Participant) (stH cl : Nat)
    (st : TRState) (pqSalt : Bytes) :
    ((encTrGen tr me stH cl st pqSalt).at? (tr.length + 5) : Option TRStEntry) =
      some ⟨⟨me, encSt st (rnd (tr.length + 1) cl)⟩⟩ ∧
    (∀ j s0, tr.length ≤ j →
      ((encTrGen tr me stH cl st pqSalt).at? j : Option TRStEntry) = some ⟨⟨me, s0⟩⟩ →
      j = tr.length + 5 ∧ s0 = encSt st (rnd (tr.length + 1) cl)) := by
  refine ⟨by dsimp only [encTrGen]
             rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ (by simp only [append_len]; omega)]
             exact at?_append_at _ _ (by simp only [append_len]), fun j s0 hj hat => ?_⟩
  dsimp only [encTrGen] at hat
  rcases at?_append_cases hat with ⟨_, h6⟩ | ⟨_, hp⟩; swap; · cases hp
  rcases at?_append_cases h6 with ⟨_, h5⟩ | ⟨heq5, hp5⟩
  · rcases at?_append_cases h5 with ⟨_, h4⟩ | ⟨_, hp⟩; swap; · cases hp
    rcases at?_append_cases h4 with ⟨_, h3⟩ | ⟨_, hp⟩; swap; · cases hp
    rcases at?_append_cases h3 with ⟨_, h2⟩ | ⟨_, hp⟩; swap; · cases hp
    rcases at?_append_cases h2 with ⟨_, h1⟩ | ⟨_, hp⟩; swap; · cases hp
    rcases at?_append_cases h1 with ⟨_, _⟩ | ⟨_, hp⟩; · omega
    · cases hp
  · obtain rfl : j = tr.length + 5 := by simp only [append_len] at heq5; omega
    simp only [StT, proj_inj_eq, Option.some.injEq] at hp5
    injection hp5 with h1; injection h1 with _ hs0; exact ⟨rfl, hs0.symm⟩

theorem decrypt_noPartyState_absurd {party : Participant} {tr : ExecTrace}
    {stateIdx msgIdx pq : Nat} {spqr : UInt32} (hno : NoPartyState party tr)
    (hok : (Step.messageDecrypt party stateIdx msgIdx pq spqr).ok tr = true) : False := by
  rw [step_ok_decrypt] at hok; unfold messageDecrypt at hok; rw [run_bind_fst] at hok
  rcases hst : ((DY.PersistentLocalState.getLocalState party stateIdx : Traceful TRState).run tr).1 with _ | st
  · rw [hst] at hok; cases hok
  · exact hno stateIdx st (bks_stored_of_getLocalState hst)

theorem decryptSkipped_noPartyState_absurd {party : Participant} {tr : ExecTrace}
    {stateIdx msgIdx sk pq : Nat} {spqr : UInt32} (hno : NoPartyState party tr)
    (hok : (Step.messageDecryptSkipped party stateIdx msgIdx sk pq spqr).ok tr = true) : False := by
  rw [step_ok_decryptSkipped] at hok; unfold messageDecryptSkipped at hok; rw [run_bind_fst] at hok
  rcases hst : ((DY.PersistentLocalState.getLocalState party stateIdx : Traceful TRState).run tr).1 with _ | st
  · rw [hst] at hok; cases hok
  · exact hno stateIdx st (bks_stored_of_getLocalState hst)

theorem bobStart_accept_inv {tr : ExecTrace} {b a : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqr : UInt32}
    {wrap : Bool} {inp w_out : VisEntry} {drs v : List VisEntry}
    (hok : (Step.bobStart b a kh regA mh pqIdx spqr).ok tr = true)
    (hv_split : v = inp :: (drs ++ [w_out]))
    (hvis_eq : v = DY.Libsignal.Composed.Refinement.stepView
      (.bobStart b a kh regA mh pqIdx spqr) tr wrap)
    (hw_accept : w_out.kind = .accept) :
    ∃ w : Symbolic.Swarm.CREF.BobStartOk tr b a kh regA mh pqIdx spqr,
      (Step.bobStart b a kh regA mh pqIdx spqr).next tr =
        Symbolic.Swarm.CREF.bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m ∧
      inp = ⟨.recv, [w.ek, w.ct, w.raw] ++ (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr).toList,
        .preKeyRecv, none⟩ ∧
      v = ⟨.recv, [w.ek, w.ct, w.raw] ++ (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr).toList,
        .preKeyRecv, none⟩ ::
        rngEntry (randTerm tr.length 32) ::
        ⟨.accept, [w.m], .single,
          DY.Libsignal.Composed.Refinement.eventIdx DY.Libsignal.Composed.Refinement.isBobDone tr
            (Symbolic.Swarm.CREF.bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m)⟩ ::
        DY.Libsignal.Composed.Refinement.exposures tr
          (Symbolic.Swarm.CREF.bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m) := by
  have hnext_mv := step_next_bobStart b a kh regA mh pqIdx spqr tr
  have hview : DY.Libsignal.Composed.Refinement.stepView (.bobStart b a kh regA mh pqIdx spqr) tr wrap =
      DY.Libsignal.Composed.Refinement.bobVis tr ((Move.bobStart b a kh regA mh pqIdx spqr 0).next tr)
        mh (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr) ++
      DY.Libsignal.Composed.Refinement.exposures tr ((Move.bobStart b a kh regA mh pqIdx spqr 0).next tr) := by
    unfold DY.Libsignal.Composed.Refinement.stepView; simp only [hok, ↓reduceIte]; rw [hnext_mv]
  have hpt_some : ∃ pt, DY.Libsignal.Composed.Refinement.receivedPlaintext tr
      ((Move.bobStart b a kh regA mh pqIdx spqr 0).next tr) = some pt := by
    rcases hpt : DY.Libsignal.Composed.Refinement.receivedPlaintext tr
        ((Move.bobStart b a kh regA mh pqIdx spqr 0).next tr) with _ | pt
    · exfalso; have hw_mem : w_out ∈ v := by rw [hv_split]; simp
      rw [hvis_eq, hview, List.mem_append] at hw_mem
      rcases hw_mem with hw_bob | hw_exp
      · simp only [DY.Libsignal.Composed.Refinement.bobVis, hpt, Option.map_none, Option.toList_none,
          List.append_nil, List.mem_cons, List.mem_map] at hw_bob
        rcases hw_bob with rfl | ⟨_, _, rfl⟩ <;> simp [rngEntry] at hw_accept
      · rw [EncMsgRepKit.exposures_kind_leak hw_exp] at hw_accept; cases hw_accept
    · exact ⟨pt, rfl⟩
  obtain ⟨_, hpt⟩ := hpt_some; obtain ⟨w⟩ := Symbolic.Swarm.CREF.rpkT_bobStart_inv hpt
  have hrec : DY.Libsignal.Composed.Refinement.received tr [mh.ek, mh.ct, mh.msg] = [w.ek, w.ct, w.raw] := by
    simp only [DY.Libsignal.Composed.Refinement.received, List.filterMap_cons, List.filterMap_nil,
      Symbolic.Swarm.CREF.rpkT_getMessageSentAt_of_at? w.hek,
      Symbolic.Swarm.CREF.rpkT_getMessageSentAt_of_at? w.hct,
      Symbolic.Swarm.CREF.rpkT_getMessageSentAt_of_at? w.hmsg]
  have hvis_full : v =
      ⟨.recv, [w.ek, w.ct, w.raw] ++ (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr).toList, .preKeyRecv, none⟩ ::
      rngEntry (randTerm tr.length 32) ::
      ⟨.accept, [w.m], .single,
        DY.Libsignal.Composed.Refinement.eventIdx DY.Libsignal.Composed.Refinement.isBobDone tr
          (Symbolic.Swarm.CREF.bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m)⟩ ::
      DY.Libsignal.Composed.Refinement.exposures tr
        (Symbolic.Swarm.CREF.bobStartTr tr b a w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m) := by
    rw [hvis_eq, hview, w.next_eq 0]; unfold DY.Libsignal.Composed.Refinement.bobVis
    rw [hrec, Symbolic.Swarm.CREF.CliPure.newRandoms_bobStartTr,
        Symbolic.Swarm.CREF.CliPure.receivedPlaintext_bobStartTr]; rfl
  exact ⟨w, hnext_mv.trans (w.next_eq 0), List.head_eq_of_cons_eq (hv_split.symm.trans hvis_full), hvis_full⟩

theorem bobStart_whisper_absurd {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {b a : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqr : UInt32}
    {e : RunEvent} {inp : VisEntry} {drs outs v : List VisEntry}
    (hok : (Step.bobStart b a kh regA mh pqIdx spqr).ok tr = true)
    (hv_split : v = inp :: (drs ++ outs))
    (hvis_eq : v = DY.Libsignal.Composed.Refinement.stepView
      (.bobStart b a kh regA mh pqIdx spqr) tr (DY.Libsignal.Composed.Refinement.runWrapped e))
    (hbm : DY.Libsignal.Composed.Refinement.BytesMatchEntry interp r S g .recv e.input inp)
    (hnpk : DY.Libsignal.Composed.Refinement.parsePreKeyWire e.input = none) : False := by
  have hinp : inp = ⟨.recv, DY.Libsignal.Composed.Refinement.received tr [mh.ek, mh.ct, mh.msg] ++
      (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr).toList, .preKeyRecv, none⟩ := by
    have hv0 := hv_split.symm.trans hvis_eq
    unfold DY.Libsignal.Composed.Refinement.stepView DY.Libsignal.Composed.Refinement.bobVis at hv0
    simp only [hok, ↓reduceIte, List.cons_append] at hv0; injection hv0
  rw [hinp] at hbm; have hpk := hbm.2
  unfold DY.Libsignal.Composed.Refinement.PreKeyRecvOpkMatches at hpk
  rcases hts : DY.Libsignal.Composed.Refinement.received tr [mh.ek, mh.ct, mh.msg] ++
      (DY.Libsignal.Composed.Refinement.bobOpkPk b kh tr).toList with
    _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> rw [hts] at hpk
  · exact hpk
  · exact hpk
  · exact hpk
  · obtain ⟨_, hp, _⟩ := hpk.1; rw [hnpk] at hp; cases hp
  · obtain ⟨_, hp, _⟩ := hpk.1; rw [hnpk] at hp; cases hp
  · exact hpk

theorem decryptStep_unpack {me : Participant} {tr : ExecTrace} {stateIdx msgIdx pq : Nat}
    {spqr : UInt32} {wrap : Bool} {s : Step} {inp : VisEntry} {drs outs v : List VisEntry}
    (hs : s = .messageDecrypt me stateIdx msgIdx pq spqr ∨
          ∃ sk, s = .messageDecryptSkipped me stateIdx msgIdx sk pq spqr)
    (hok : s.ok tr = true) (hv_split : v = inp :: (drs ++ outs))
    (hvis_eq : v = DY.Libsignal.Composed.Refinement.stepView s tr wrap) :
    ∃ st msg t,
      ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      ((DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx).run tr).1 = some msg ∧
      (tr.at? msgIdx : Option DY.Network.ExecEntryT) = some ⟨t⟩ ∧
      DY.Libsignal.TripleRatchet.parseTrSignalMsg t = some msg ∧
      inp = ⟨.recv, [t],
        if wrap then .preKeyInner (DY.Libsignal.Composed.Refinement.sessionBaseKeys tr stateIdx)
        else .whisper, none⟩ := by
  have h1 : ∃ st msg,
      ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
      ((DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx).run tr).1 = some msg := by
    have hsplit : ∀ {α : Type} {f : TRState → DY.Libsignal.TripleRatchet.TRSignalMsg → Traceful α},
        ((DY.PersistentLocalState.getLocalState me stateIdx >>= fun st =>
          DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx >>= f st).run tr).1.isSome = true →
        ∃ st msg,
          ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st ∧
          ((DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx).run tr).1 = some msg := fun hc => by
      rw [run_bind_fst] at hc
      cases hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 with
      | none => simp [hst] at hc
      | some st =>
        rw [hst, Symbolic.Swarm.CREF.TR.RecvDec.getLocalState_snd] at hc; dsimp only at hc; rw [run_bind_fst] at hc
        cases hm : ((DY.Libsignal.TripleRatchet.receiveSignalMsg msgIdx).run tr).1 with
        | none => simp [hm] at hc
        | some msg => exact ⟨st, msg, rfl, rfl⟩
    rcases hs with rfl | ⟨sk, rfl⟩
    · exact hsplit (by rw [step_ok_decrypt] at hok; exact hok)
    · exact hsplit (by rw [step_ok_decryptSkipped] at hok; exact hok)
  obtain ⟨st, msg, hst, hmsg⟩ := h1
  obtain ⟨t, hat, hparse, _⟩ := Symbolic.Swarm.CREF.rpkT_receiveSignalMsg_some hmsg
  refine ⟨st, msg, t, hst, hmsg, hat, hparse, ?_⟩
  have hv0 := hv_split.symm.trans hvis_eq
  rcases hs with rfl | ⟨sk, rfl⟩ <;>
    · unfold DY.Libsignal.Composed.Refinement.stepView DY.Libsignal.Composed.Refinement.decVis at hv0
      simp only [hok, ↓reduceIte, Symbolic.Swarm.CREF.rpkT_getMessageSentAt_of_at? hat,
        Option.map_some, Option.toList_some, List.cons_append] at hv0; injection hv0

theorem decTailTr_at_and_unique (tr : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st1 : TRState) (c c' : DY.Libsignal.TripleRatchet.RecvChain)
    (rk key seed pqSalt ptTerm spqr' : Bytes) (cnt : UInt32) :
    let tr_pre := Symbolic.Swarm.CREF.TR.RecvDec.decRatchetPreTr tr me st1 rk key
    let tr_out := Symbolic.Swarm.CREF.TR.RecvDec.decTailTr tr_pre me stateIdx st1 c c' rk seed pqSalt ptTerm spqr' cnt
    let stOut : TRState := { st1 with recv := DY.Libsignal.TripleRatchet.setRecvChain st1.recv c', spqr := spqr' }
    ∃ idx, tr.length ≤ idx ∧
      (tr_out.at? idx : Option TRStEntry) = some ⟨⟨me, stOut⟩⟩ ∧
      (∀ j s0, tr.length ≤ j → (tr_out.at? j : Option TRStEntry) = some ⟨⟨me, s0⟩⟩ →
        j = idx ∧ s0 = stOut) := by
  intro tr_pre tr_out stOut
  let tr_sk := Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr
    (st1.sessionInfo me) rk c.rIdx stateIdx c.chainKey c.index (cnt.toNat - c.index.toNat) tr_pre
  let tr_mk := (tr_sk.append (TREvE (.Received me st1.peer rk cnt ptTerm))).append
    (TREvE (.MessageKey (st1.sessionInfo me) .receiver seed pqSalt cnt c.rIdx stateIdx))
  have hmk_none : ∀ j, tr.length ≤ j → (tr_mk.at? j : Option TRStEntry) = none := fun j hj => by
    dsimp only [tr_mk, tr_sk, tr_pre]
    rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_non_entry _ _ rfl,
        Symbolic.Swarm.CREF.TR.RecvDec.at?_append_non_entry _ _ rfl,
        Symbolic.Swarm.CREF.TR.RecvDec.at?_stEntry_logSkippedKeysTr]
    unfold Symbolic.Swarm.CREF.TR.RecvDec.decRatchetPreTr
    iterate 4 rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_non_entry _ _ rfl]
    exact Symbolic.Swarm.CREF.TR.RecvDec.at?_eq_none_of_le tr hj
  have hge : tr.length ≤ tr_mk.length := by
    dsimp only [tr_mk, tr_sk]
    rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2, DY.Trace.append_eq_1, DY.Trace.length_eq_2,
        Symbolic.Swarm.CREF.TR.RecvDec.logSkippedKeysTr_length,
        Symbolic.Swarm.CREF.TR.RecvDec.decRatchetPreTr_length]; omega
  refine ⟨tr_mk.length, hge, Symbolic.Swarm.CREF.at?_append_length tr_mk (⟨⟨me, stOut⟩⟩ : TRStEntry),
    fun j s0 hj hat => ?_⟩
  change ((tr_mk.append (⟨⟨me, stOut⟩⟩ : TRStEntry)).at? j : Option TRStEntry) = _ at hat
  by_cases hlt : j < tr_mk.length
  · rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_append_of_lt _ _ hlt, hmk_none j hj] at hat; cases hat
  · by_cases heq : j = tr_mk.length
    · subst heq; rw [Symbolic.Swarm.CREF.at?_append_length] at hat
      injection hat with h1; injection h1 with h2; injection h2 with _ hs0; exact ⟨rfl, hs0.symm⟩
    · rw [Symbolic.Swarm.CREF.TR.RecvDec.at?_eq_none_of_le (tr_mk.append (⟨⟨me, stOut⟩⟩ : TRStEntry))
        (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)] at hat; cases hat

theorem aliceStart_step_inv {tr : ExecTrace} {a b : Participant} {idS regB : Nat}
    {bh : DY.Libsignal.PQXDH.BundleHandles} {wrap : Bool} {inp : VisEntry} {drs v : List VisEntry}
    (hok : (Step.aliceStart a b idS regB bh).ok tr = true)
    (hv_split : v = inp :: drs)
    (hvis_eq : v = DY.Libsignal.Composed.Refinement.stepView (.aliceStart a b idS regB bh) tr wrap) :
    ∃ (ik_a ik_b vk_b spk spkSig pqpk pqpkSig : Bytes) (opk : Option Bytes) (honest : Bool),
      (tr.at? idS : Option PQStEntry) = some ⟨⟨a, { kind := .identity, sk := ik_a }⟩⟩ ∧
      (tr.at? regB : Option PQEvEntry) = some ⟨.IdentityRegistered b ik_b vk_b honest⟩ ∧
      Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt spk bh.spk tr ∧
      Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt spkSig bh.spkSig tr ∧
      Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt pqpk bh.pqpk tr ∧
      Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt pqpkSig bh.pqpkSig tr ∧
      ((bh.opk = none ∧ opk = none) ∨
        ∃ idx u, bh.opk = some idx ∧ opk = some u ∧
          Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt u idx tr) ∧
      (Step.aliceStart a b idS regB bh).next tr =
        Symbolic.Swarm.CREF.aliceStartTrOfOut tr a b
          (Symbolic.Swarm.COMPOSED.CompTrace.aliceOut tr ik_a ik_b spk pqpk opk) ∧
      inp = ⟨.recv,
        DY.Libsignal.Composed.Refinement.received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList),
        .bundle, none⟩ ∧
      drs = rngEntry (randTerm tr.length 32) ::
        (kyberCoinEntries (randTerm (tr.length + 1) 32) ++
          [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]) := by
  have hnext_mv : (Step.aliceStart a b idS regB bh).next tr =
      (Move.aliceStart a b idS regB bh 35).next tr := by
    dsimp only [Move.next, Move.act, Step.next, Step.toInput]
    erw [stepIn_next]; exact (run_bind_pure_snd _ tr).symm
  obtain ⟨o0_ok, ho0_ok⟩ := Symbolic.Proofs.Swarm.UA.XlateSteps.aliceStart_ok_trOfOut hok
  have hlen_o0 := Symbolic.Swarm.CREF.length_aliceStartTrOfOut tr a b o0_ok
  rcases Symbolic.Swarm.CREF.aliceStart_next_cases a b idS regB bh 35 tr with
    h0 | h1 | ⟨ik_a, ik_b, vk_b, spk, spkSig, pqpk, pqpkSig, opk, honest,
      hstA, hregB, hspk, hspkSig, hpq, hpqSig, hopk, h3⟩
  · have := (congrArg DY.Trace.length (h0.symm.trans ho0_ok)).trans hlen_o0; omega
  · have := (append_len tr (RndE 32)).symm.trans ((congrArg DY.Trace.length (h1.symm.trans ho0_ok)).trans hlen_o0); omega
  · have htr'_ofOut := hnext_mv.trans h3
    have hvis_full : v =
        ⟨.recv,
          DY.Libsignal.Composed.Refinement.received tr ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList),
          .bundle, none⟩ ::
        rngEntry (randTerm tr.length 32) ::
        (kyberCoinEntries (randTerm (tr.length + 1) 32) ++
          [{ rngEntry (randTerm (tr.length + 2) 32) with anchor := some (tr.length + 5) }]) := by
      rw [hvis_eq]; unfold DY.Libsignal.Composed.Refinement.stepView
      simp only [hok, ↓reduceIte, htr'_ofOut, Symbolic.Swarm.CREF.exposures_aliceStartTrOfOut, List.append_nil]
      exact Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.aliceVis_iniAliceStartTr tr a b _ bh
    injection hv_split.symm.trans hvis_full with hinp hdrs
    exact ⟨ik_a, ik_b, vk_b, spk, spkSig, pqpk, pqpkSig, opk, honest,
      hstA, by rwa [DY.Trace.EventLoggedAt_eq_1] at hregB,
      hspk, hspkSig, hpq, hpqSig, hopk, htr'_ofOut, hinp, hdrs⟩

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PeelAgreeKit
