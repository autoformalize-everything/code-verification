/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Tests.Shared.Composed.HonestSession -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Sign

/-!
# Shared Adversarial Combinators, Knowledge Lemmas, and Witness Traces

Defines symbolic `Runs` combinators, trace builders, reachability wrappers, `AttackerKnows`
derivation lemmas, parametric `bobFinishTr` / `PqWit` witness constructors, and concrete
reachable compromise witness bundles for the composed PQXDH + Triple Ratchet protocol.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Tests.Shared.Composed.Adversary

open Symbolic.Proofs.DyWP.ComposedWP (append1_ev_at append2_ev_at append2_snd_at append_len
  at?_append_at at?_mono bytesToLiteral_spqrSendMsg evIdxOf evIdxOf_append_ev
  evIdxOf_append_ev_false evIdxOf_append_non evIdxOf_nil eventLoggedAt_mono eventLoggedAt_of_at?
  isCanonicalKey_dhPk isCurrentSnapshot_append_self le_append2 le_append_of_le mem_evIdxOf
  messageSentAt_of_at? normalizeX25519Key_dhPk not_logged_of_evIdxOf someEventB_of_at?
  someEventB_of_evIdxOf_nil x25519LowOrder_dhPk)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (bh1 coins0Opk dhsAOpk evIdx
  evIdx_t4_false ikA ikB isCompromise key0Opk keys1 keysOpk kh1 khOpk m0Opk mem_evIdx mhOpk
  not_logged o1 oOpk opkB pqm0Opk pqskB recv7Opk seedB0Opk_eq spkB stA0Opk t1_eq t2_eq t3_eq t4
  t4_eq t4_facts t4_ikA_at t4_ikB_at t4Opk t4Opk_length t4_length t4_reach t5 t5Opk t5Opk_length
  t5_aliceDone_at t5_length t5_reach t6 t6Opk t6Opk_length t6Opk_reach t7 t8 t8_bobDone_at
  t8_length t8_reach wTr_le_facts)
open Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas (spqrRecv_init_agree)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (EvC EvP EvT NetE RndE Runs StP StT agree_comm
  aliceOut aliceOutOpt aliceSt aliceStart_reachable aliceTr aliceTrOpk aliceTrOpt aliceTrOpt_le
  bobAgreement_honest bobAgreement_honest_opk bobSt0 bobStart_reachable breakDH_reachable
  breakKEM_reachable compromiseIK_reachable compromiseOPK_reachable compromisePQSPK_reachable
  compromiseSPK_reachable createChain_comm dec_ok encMsg encSig encTr encTr_le encTr_msg_at
  encTr_pq_at encTr_pq_pre evIdxOf_aliceTrOpt_false evIdxOf_encTr_pq exposeCkrTr exposeCksTr
  exposeDhsTr exposeKey_reachable exposeRkTr exposeSkippedTr exposeSkipped_reachable
  genOneTimePrekeyTr genPQPrekeyTr genSignedPrekeyTr invertDH_reachable invertKEM_reachable
  kemDecap_kemEncap mac_ok messageEncrypt_reachable parse_encMsg ratchetState reach_of_runs recvSt
  registerCorruptIdentity_reachable registerIdentityTr rnd runs_cast sendMessage_reachable
  skipTr_zero)
open DY DY.Comparse DY.DiffieHellman DY.PQKem DY.Literal DY.Concat DY.Libsignal DY.Libsignal.Composed
open TripleRatchet (RecvChain SessionInfo hmac kdfCk createChain maxReceiverChains u32Max lit
  hkdfBlock1 hkdfBlock2 hkdfBlock3 findRecvChain setRecvChain TRState TREvent spqrA2B spqrB2A)
open PQXDH (PQXDHEvent HandshakeKeys BundleHandles BobKeyHandles PreKeyMsgHandles serializedIk
  AliceHandshakeOut aliceAgreement bobAgreement pqxdhKdf pqxdhIkm isCanonicalKey encodeEC encodeKEM
  IsHandshakeBlock LoggedBefore SessionStateExposed)
open Bytes.AttackerKnows (prove)

/-! ## Adversary and Compromise Transition Wrappers -/

theorem sendAttacker_reach {tr : ExecTrace} (h : tr.Reachable reachability) {b : Bytes}
    (hb : b.AttackerKnows tr) : (tr.append (NetE b)).Reachable reachability := sendMessage_reachable h hb

private def regCorruptTr (tr : ExecTrace) (p : Participant) (ik : Bytes) : ExecTrace :=
  (tr.append (EvP (.IdentityRegistered p (dhPk ik) (Signature.vk ik) false))).append
    (EvP (.CompromisedIK p (dhPk ik)))

private theorem regCorruptTr_reach {tr : ExecTrace} {p : Participant} {skIdx : Nat} {ik : Bytes}
    (hr : tr.Reachable reachability) (hunreg : (!PQXDH.isRegisteredB tr p) = true)
    (hnet : tr.at? skIdx = some (NetE ik)) : (regCorruptTr tr p ik).Reachable reachability :=
  reach_of_runs (x := PQXDH.registerCorruptIdentity p skIdx)
    (by unfold PQXDH.registerCorruptIdentity
        exact Runs.bind (Runs.requireTracePredicate hunreg)
          (Runs.bind (Runs.receiveMessage hnet) (Runs.bind (Runs.logEvent _ _) (Runs.logEvent _ _))))
    (registerCorruptIdentity_reachable hr)

@[expose] def compIkTr (tr : ExecTrace) (p : Participant) (ik : Bytes) : ExecTrace :=
  (tr.append (EvP (.CompromisedIK p (dhPk ik)))).append (NetE ik)
private def compSpkTr (tr : ExecTrace) (b : Participant) (spk : Bytes) : ExecTrace :=
  (tr.append (EvP (.CompromisedSPK b (dhPk spk)))).append (NetE spk)
private def compPqTr (tr : ExecTrace) (b : Participant) (pqsk : Bytes) : ExecTrace :=
  (tr.append (EvP (.CompromisedPQSPK b (kemPk pqsk)))).append (NetE pqsk)
private def compOpkTr (tr : ExecTrace) (b : Participant) (opk : Bytes) : ExecTrace :=
  (tr.append (EvP (.CompromisedOPK b (dhPk opk)))).append (NetE opk)
@[expose] def breakDHTr (tr : ExecTrace) : ExecTrace := tr.append (EvP .BrokenDH)
private def breakKEMTr (tr : ExecTrace) : ExecTrace := tr.append (EvP .BrokenKEM)
@[expose] def invertTr (tr : ExecTrace) (sk : Bytes) : ExecTrace := tr.append (NetE sk)

theorem compIkTr_reach {tr : ExecTrace} {p : Participant} {idx : Nat} {ik : Bytes}
    (hr : tr.Reachable reachability) (hst : tr.at? idx = some (StP p { kind := .identity, sk := ik })) :
    (compIkTr tr p ik).Reachable reachability :=
  reach_of_runs (runs_cast (Runs.bind (Runs.getKey hst) (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _)))
    (append_len _ _) rfl) (compromiseIK_reachable hr)

private theorem compSpkTr_reach {tr : ExecTrace} {b : Participant} {idx : Nat} {spk : Bytes}
    (hr : tr.Reachable reachability) (hst : tr.at? idx = some (StP b { kind := .signedPrekey, sk := spk })) :
    (compSpkTr tr b spk).Reachable reachability :=
  reach_of_runs (runs_cast (Runs.bind (Runs.getKey hst) (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _)))
    (append_len _ _) rfl) (compromiseSPK_reachable hr)

private theorem compPqTr_reach {tr : ExecTrace} {b : Participant} {idx : Nat} {pqsk : Bytes}
    (hr : tr.Reachable reachability) (hst : tr.at? idx = some (StP b { kind := .pqPrekey, sk := pqsk })) :
    (compPqTr tr b pqsk).Reachable reachability :=
  reach_of_runs (runs_cast (Runs.bind (Runs.getKey hst) (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _)))
    (append_len _ _) rfl) (compromisePQSPK_reachable hr)

private theorem compOpkTr_reach {tr : ExecTrace} {b : Participant} {idx : Nat} {opk : Bytes}
    (hr : tr.Reachable reachability) (hst : tr.at? idx = some (StP b { kind := .oneTimePrekey, sk := opk }))
    (hguard : (!PQXDH.opkUsedB tr b (dhPk opk)) = true) : (compOpkTr tr b opk).Reachable reachability :=
  reach_of_runs (runs_cast (Runs.bind (Runs.getKey hst)
    (Runs.bind (Runs.requireTracePredicate hguard) (Runs.bind (Runs.logEvent _ _) (Runs.sendMessage _ _))))
    (append_len _ _) rfl) (compromiseOPK_reachable hr)

theorem breakDHTr_reach {tr : ExecTrace} (hr : tr.Reachable reachability) :
    (breakDHTr tr).Reachable reachability :=
  reach_of_runs (Runs.logEvent tr PQXDHEvent.BrokenDH) (breakDH_reachable hr)

private theorem breakKEMTr_reach {tr : ExecTrace} (hr : tr.Reachable reachability) :
    (breakKEMTr tr).Reachable reachability :=
  reach_of_runs (Runs.logEvent tr PQXDHEvent.BrokenKEM) (breakKEM_reachable hr)

theorem invertDH_reach_sk {tr : ExecTrace} {pkIdx : Nat} {sk : Bytes}
    (hr : tr.Reachable reachability) (hbr : PQXDH.brokenDHB tr = true)
    (hpk : tr.at? pkIdx = some (NetE (dhPk sk))) : (invertTr tr sk).Reachable reachability := by
  have hsk : PQXDH.extractDhSecretKey (X25519.normalizeX25519Key (dhPk sk)) = some sk := by
    rw [normalizeX25519Key_dhPk]; simp only [PQXDH.extractDhSecretKey, dhPk, BytesView.view_pack]
  refine reach_of_runs (a := tr.length) (x := PQXDH.invertDH pkIdx) ?_ (invertDH_reachable hr)
  unfold PQXDH.invertDH
  refine Runs.bind (Runs.requireTracePredicate hbr) (Runs.bind (Runs.receiveMessage hpk) ?_)
  rw [hsk]; exact Runs.sendMessage _ _

private theorem invertKEM_reach_sk {tr : ExecTrace} {pkIdx : Nat} {sk : Bytes}
    (hr : tr.Reachable reachability) (hbr : PQXDH.brokenKEMB tr = true)
    (hpk : tr.at? pkIdx = some (NetE (kemPk sk))) : (invertTr tr sk).Reachable reachability := by
  have hsk : PQKem.invertKemPublicKey (kemPk sk) = some sk := by
    simp only [PQKem.invertKemPublicKey, kemPk, BytesView.view_pack]
  refine reach_of_runs (a := tr.length) (x := PQXDH.invertKEM pkIdx) ?_ (invertKEM_reachable hr)
  unfold PQXDH.invertKEM
  refine Runs.bind (Runs.requireTracePredicate hbr) (Runs.bind (Runs.receiveMessage hpk) ?_)
  rw [hsk]
  exact Runs.bind ⟨by dsimp only [liftM, monadLift, MonadLift.monadLift]; rw [Traceful.run_mk],
    by dsimp only [liftM, monadLift, MonadLift.monadLift]; rw [Traceful.run_mk]⟩ (Runs.sendMessage _ _)

theorem exposeRk_reach {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState}
    (hr : tr.Reachable reachability) (hst : tr.at? stH = some (StT me st)) :
    (exposeRkTr tr me st).Reachable reachability := reach_of_runs (Runs.exposeRk hst) (exposeKey_reachable hr)
theorem exposeDhs_reach {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState}
    (hr : tr.Reachable reachability) (hst : tr.at? stH = some (StT me st)) :
    (exposeDhsTr tr me st).Reachable reachability := reach_of_runs (Runs.exposeDhs hst) (exposeKey_reachable hr)
theorem exposeCks_reach {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState}
    (hr : tr.Reachable reachability) (hst : tr.at? stH = some (StT me st)) :
    (exposeCksTr tr me st).Reachable reachability := reach_of_runs (Runs.exposeCks hst) (exposeKey_reachable hr)
theorem exposeCkr_reach {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState}
    {pk : Bytes} {c : RecvChain} (hr : tr.Reachable reachability)
    (hst : tr.at? stH = some (StT me st)) (hfind : findRecvChain st.recv pk = some c) :
    (exposeCkrTr tr me st c).Reachable reachability :=
  reach_of_runs (Runs.exposeCkr hst hfind) (exposeKey_reachable hr)
theorem exposeSkipped_reach {tr : ExecTrace} {skH : Nat} {s : SessionInfo} {pk : Bytes}
    {n : UInt32} {seed : Bytes} {rIdx srcIdx : Nat} (hr : tr.Reachable reachability)
    (hsk : tr.at? skH = some (EvT (.SkippedKeyStored s pk n seed rIdx srcIdx)))
    (hunused : (!TripleRatchet.receiverKeyUsedB tr s seed n rIdx) = true) :
    (exposeSkippedTr tr s seed n rIdx).Reachable reachability :=
  reach_of_runs (Runs.exposeSkipped hsk hunused) (exposeSkipped_reachable hr)

/-! ## Attacker-Knowledge Combinators and Handshake Key Derivations -/

theorem ak_net {tr : ExecTrace} {i : Nat} {b : Bytes} (h : tr.at? i = some (NetE b)) :
    b.AttackerKnows tr := Trace.MessageSentAt_implies_AttackerKnows tr b i (messageSentAt_of_at? h)
theorem ak_lit {tr : ExecTrace} (b : ByteArray) : Bytes.AttackerKnows (literalToBytes b) tr :=
  Literal.attacker_knows_literalToBytes b tr
theorem ak_concat {tr : ExecTrace} {a b : Bytes} (ha : a.AttackerKnows tr) (hb : b.AttackerKnows tr) :
    (concat a b).AttackerKnows tr := Concat.attacker_knows_concat a b tr ha hb
private theorem ak_trunc8 {tr : ExecTrace} {a : Bytes} (ha : a.AttackerKnows tr) :
    (Trunc.trunc8 a).AttackerKnows tr := prove Trunc.trunc8.attackerKnowledge _ tr ⟨a, rfl, ha⟩
theorem ak_dhPk {tr : ExecTrace} {sk : Bytes} (hsk : sk.AttackerKnows tr) :
    (dhPk sk).AttackerKnows tr := DiffieHellman.attacker_knows_dhPk sk tr hsk
private theorem ak_dh {tr : ExecTrace} {pk sk : Bytes} (hpk : pk.AttackerKnows tr) (hsk : sk.AttackerKnows tr) :
    (DiffieHellman.dh pk sk).AttackerKnows tr := DiffieHellman.attacker_knows_dh pk sk tr hpk hsk
private theorem ak_agree {tr : ExecTrace} {skA skB : Bytes} (hpkA : (dhPk skA).AttackerKnows tr)
    (hskB : skB.AttackerKnows tr) : (PQXDH.agree (dhPk skB) skA).AttackerKnows tr := by
  rw [agree_comm skB skA]; unfold PQXDH.agree; rw [normalizeX25519Key_dhPk]; exact ak_dh hpkA hskB
private theorem ak_agree_direct {tr : ExecTrace} {skA skB : Bytes} (hpkB : (dhPk skB).AttackerKnows tr)
    (hskA : skA.AttackerKnows tr) : (PQXDH.agree (dhPk skB) skA).AttackerKnows tr := by
  unfold PQXDH.agree; rw [normalizeX25519Key_dhPk]; exact ak_dh hpkB hskA
private theorem ak_kemPk {tr : ExecTrace} {sk : Bytes} (hsk : sk.AttackerKnows tr) :
    (kemPk sk).AttackerKnows tr := prove PQKem.kemPk.attackerKnowledge _ tr ⟨sk, rfl, hsk⟩
private theorem ak_kemEncap_ct {tr : ExecTrace} {pk e : Bytes} (hpk : pk.AttackerKnows tr)
    (he : e.AttackerKnows tr) : (kemEncap pk e).1.AttackerKnows tr :=
  prove PQKem.kemEncapCipher.attackerKnowledge _ tr ⟨pk, e, (kemEncap pk e).2, rfl, hpk, he⟩
private theorem ak_kemEncap_ss {tr : ExecTrace} {pk e : Bytes} (hpk : pk.AttackerKnows tr)
    (he : e.AttackerKnows tr) : (kemEncap pk e).2.AttackerKnows tr :=
  prove PQKem.kemEncapSS.attackerKnowledge _ tr ⟨pk, e, (kemEncap pk e).1, rfl, hpk, he⟩
private theorem ak_kemDecap_ss {tr : ExecTrace} {sk e : Bytes} (hsk : sk.AttackerKnows tr)
    (hct : (kemEncap (kemPk sk) e).1.AttackerKnows tr) : (kemEncap (kemPk sk) e).2.AttackerKnows tr :=
  prove PQKem.kemDecap.attackerKnowledge _ tr ⟨sk, (kemEncap (kemPk sk) e).1, (kemDecap_kemEncap sk e).symm, hsk, hct⟩
theorem ak_sign {tr : ExecTrace} {sk n m : Bytes} (hsk : sk.AttackerKnows tr)
    (hn : n.AttackerKnows tr) (hm : m.AttackerKnows tr) : (Signature.sign sk n m).AttackerKnows tr :=
  prove Signature.sign.attackerKnowledge _ tr
    (by rw [DY.Signature.sign.attackerKnowledge_pred]; exact ⟨sk, n, m, rfl, hsk, hn, hm⟩)
theorem ak_hmac {tr : ExecTrace} {k m : Bytes} (hk : k.AttackerKnows tr) (hm : m.AttackerKnows tr) :
    (hmac k m).AttackerKnows tr := KdfExtract.attacker_knows_kdfExtract k m tr hk hm
private theorem ak_symEnc {tr : ExecTrace} {k iv m : Bytes} (hk : k.AttackerKnows tr)
    (hiv : iv.AttackerKnows tr) (hm : m.AttackerKnows tr) : (SymEnc.symEnc k iv m).AttackerKnows tr :=
  prove SymEnc.symEnc.attackerKnowledge _ tr ⟨k, iv, m, rfl, hk, hiv, hm⟩

private theorem prove_of_step {SubF₁ SubF₂ : Type → Type}
    (att₁ : SubAttackerKnowledge SubF₁) (att₂ : SubAttackerKnowledge SubF₂)
    [hstep : AttackerKnowledge.HasStep att₁ att₂] [hhas : AttackerKnowledge.Has att₂]
    {b : Bytes} {tr : ExecTrace} (h : att₁.pred (Bytes.AttackerKnows · tr) b) : b.AttackerKnows tr :=
  letI : AttackerKnowledge.Has att₁ := ⟨fun p b' hb => hhas.pf p b' (hstep.pf p b' hb)⟩
  prove att₁ b tr h

theorem ak_spqrInit {tr : ExecTrace} {authKey params : Bytes} (hk : authKey.AttackerKnows tr)
    (hp : params.AttackerKnows tr) : (Spqr.spqrInit authKey params).AttackerKnows tr :=
  prove_of_step Spqr.spqrInit.attackerKnowledge Spqr.attackerKnowledge ⟨authKey, params, rfl, hk, hp⟩
private theorem ak_spqrSendKey {tr : ExecTrace} {st coins : Bytes} (hst : st.AttackerKnows tr)
    (hc : coins.AttackerKnows tr) : (Spqr.spqrSend st coins).2.1.AttackerKnows tr :=
  prove_of_step Spqr.spqrSendKey.attackerKnowledge Spqr.attackerKnowledge ⟨st, coins, rfl, hst, hc⟩
private theorem ak_spqrSendMsg {tr : ExecTrace} {st coins : Bytes} (hst : st.AttackerKnows tr)
    (hc : coins.AttackerKnows tr) : (Spqr.spqrSend st coins).2.2.AttackerKnows tr :=
  prove_of_step Spqr.spqrSendMsg.attackerKnowledge Spqr.attackerKnowledge ⟨st, coins, rfl, hst, hc⟩
private theorem ak_trWireMsg {tr : ExecTrace} (v : UInt8) {rk : Bytes} (n pn : UInt32) {ct pq : Bytes}
    (enc : TrWire.EncodingVariation) (hrk : rk.AttackerKnows tr) (hct : ct.AttackerKnows tr)
    (hpq : pq.AttackerKnows tr) : (TrWire.trWireMsg v rk n pn ct pq enc).AttackerKnows tr :=
  prove_of_step TrWire.trWireMsg.attackerKnowledge TrWire.attackerKnowledge ⟨⟨v, rk, n, pn, ct, pq, enc⟩, rfl, hrk, hct, hpq⟩

private theorem ak_hkdf1 {tr : ExecTrace} {prk info : Bytes} (hp : prk.AttackerKnows tr)
    (hi : info.AttackerKnows tr) : (hkdfBlock1 prk info).AttackerKnows tr := ak_hmac hp (ak_concat hi (ak_lit _))
private theorem ak_hkdf2 {tr : ExecTrace} {prk info : Bytes} (hp : prk.AttackerKnows tr)
    (hi : info.AttackerKnows tr) : (hkdfBlock2 prk info).AttackerKnows tr :=
  ak_hmac hp (ak_concat (ak_hkdf1 hp hi) (ak_concat hi (ak_lit _)))
private theorem ak_hkdf3 {tr : ExecTrace} {prk info : Bytes} (hp : prk.AttackerKnows tr)
    (hi : info.AttackerKnows tr) : (hkdfBlock3 prk info).AttackerKnows tr :=
  ak_hmac hp (ak_concat (ak_hkdf2 hp hi) (ak_concat hi (ak_lit _)))
private theorem ak_chain_rk {tr : ExecTrace} {rk sk pk : Bytes} (hrk : rk.AttackerKnows tr)
    (hpk : (dhPk pk).AttackerKnows tr) (hsk : sk.AttackerKnows tr) : (createChain rk (dhPk pk) sk).1.AttackerKnows tr := by
  unfold createChain DY.X25519.agree; rw [normalizeX25519Key_dhPk]; exact ak_hkdf1 (ak_hmac hrk (ak_dh hpk hsk)) (ak_lit _)
theorem ak_chain_ck {tr : ExecTrace} {rk sk pk : Bytes} (hrk : rk.AttackerKnows tr)
    (hpk : (dhPk pk).AttackerKnows tr) (hsk : sk.AttackerKnows tr) : (createChain rk (dhPk pk) sk).2.AttackerKnows tr := by
  unfold createChain DY.X25519.agree; rw [normalizeX25519Key_dhPk]; exact ak_hkdf2 (ak_hmac hrk (ak_dh hpk hsk)) (ak_lit _)
theorem ak_chain_rk_comm {tr : ExecTrace} {rk s1 s2 : Bytes} (hrk : rk.AttackerKnows tr)
    (hpk2 : (dhPk s2).AttackerKnows tr) (hs1 : s1.AttackerKnows tr) :
    (createChain rk (dhPk s1) s2).1.AttackerKnows tr :=
  (congrArg (fun p : Bytes × Bytes => p.1.AttackerKnows tr) (createChain_comm rk s1 s2)).mpr (ak_chain_rk hrk hpk2 hs1)
theorem ak_chain_ck_comm {tr : ExecTrace} {rk s1 s2 : Bytes} (hrk : rk.AttackerKnows tr)
    (hpk2 : (dhPk s2).AttackerKnows tr) (hs1 : s1.AttackerKnows tr) :
    (createChain rk (dhPk s1) s2).2.AttackerKnows tr :=
  (congrArg (fun p : Bytes × Bytes => p.2.AttackerKnows tr) (createChain_comm rk s1 s2)).mpr (ak_chain_ck hrk hpk2 hs1)
theorem ak_seed {tr : ExecTrace} {ck : Bytes} (hck : ck.AttackerKnows tr) :
    (kdfCk ck).2.AttackerKnows tr := ak_hmac hck (ak_lit _)

theorem ak_encMsg {tr : ExecTrace} {st : TRState} {coins pq m : Bytes}
    (hcks : st.cks.AttackerKnows tr) (hdhs : (dhPk st.dhs).AttackerKnows tr) (hspqr : st.spqr.AttackerKnows tr)
    (hikS : st.myIk.AttackerKnows tr) (hikR : st.peerIk.AttackerKnows tr) (hc : coins.AttackerKnows tr)
    (hpq : pq.AttackerKnows tr) (hm : m.AttackerKnows tr) : (encMsg st coins pq m).AttackerKnows tr :=
  let hprk := ak_hmac hpq (ak_seed hcks)
  let hwire := ak_trWireMsg _ _ _ _ hdhs (ak_symEnc (ak_hkdf1 hprk (ak_lit _)) (ak_hkdf3 hprk (ak_lit _)) hm)
    (ak_spqrSendMsg hspqr hc)
  ak_concat hwire (ak_trunc8 (ak_hmac (ak_hkdf2 hprk (ak_lit _)) (ak_concat hikS (ak_concat hikR hwire))))

private theorem ak_pqxdhIkm {tr : ExecTrace} {dh1 dh2 dh3 ss : Bytes} {dh4 : Option Bytes}
    (h1 : dh1.AttackerKnows tr) (h2 : dh2.AttackerKnows tr) (h3 : dh3.AttackerKnows tr)
    (h4 : match dh4 with | none => True | some d => d.AttackerKnows tr) (hss : ss.AttackerKnows tr) :
    (pqxdhIkm dh1 dh2 dh3 dh4 ss).AttackerKnows tr := by
  cases dh4 with
  | none => exact ak_concat (ak_lit _) (ak_concat h1 (ak_concat h2 (ak_concat h3 hss)))
  | some _ => exact ak_concat (ak_lit _) (ak_concat h1 (ak_concat h2 (ak_concat h3 (ak_concat h4 hss))))

private theorem ak_pqxdhKdf_block {tr : ExecTrace} {ikm : Bytes} (hikm : ikm.AttackerKnows tr)
    {k : Bytes} (hk : IsHandshakeBlock (pqxdhKdf ikm) k) : k.AttackerKnows tr := by
  rcases hk with rfl | rfl | rfl
  · exact ak_hkdf1 (ak_hmac (ak_lit _) hikm) (ak_lit _)
  · exact ak_hkdf2 (ak_hmac (ak_lit _) hikm) (ak_lit _)
  · exact ak_hkdf3 (ak_hmac (ak_lit _) hikm) (ak_lit _)

private theorem ak_aliceAgreement_block_of_responderSecrets {tr : ExecTrace}
    {ikA ek ikB spkSk pqSk e : Bytes} {opkSk : Option Bytes}
    (hikA : (dhPk ikA).AttackerKnows tr) (hek : (dhPk ek).AttackerKnows tr) (hikB : ikB.AttackerKnows tr)
    (hspk : spkSk.AttackerKnows tr) (hpq : pqSk.AttackerKnows tr)
    (hopk : match opkSk with | none => True | some sk => sk.AttackerKnows tr)
    (hct : (kemEncap (kemPk pqSk) e).1.AttackerKnows tr) {k : Bytes}
    (hk : IsHandshakeBlock (aliceAgreement ikA ek (dhPk ikB) (dhPk spkSk) (kemPk pqSk) (opkSk.map dhPk) e).2 k) :
    k.AttackerKnows tr :=
  ak_pqxdhKdf_block (ak_pqxdhIkm (ak_agree hikA hspk) (ak_agree hek hikB) (ak_agree hek hspk)
    (by cases opkSk with | none => trivial | some _ => exact ak_agree hek hopk) (ak_kemDecap_ss hpq hct)) hk

private theorem ak_aliceAgreement_block_of_initiatorSecrets {tr : ExecTrace}
    {ikA ek ikB spkSk pqSk e : Bytes} {opkSk : Option Bytes} (hikA : ikA.AttackerKnows tr)
    (hek : ek.AttackerKnows tr) (hikB : (dhPk ikB).AttackerKnows tr) (hspk : (dhPk spkSk).AttackerKnows tr)
    (hpq : pqSk.AttackerKnows tr) (hopk : match opkSk with | none => True | some sk => (dhPk sk).AttackerKnows tr)
    (hct : (kemEncap (kemPk pqSk) e).1.AttackerKnows tr) {k : Bytes}
    (hk : IsHandshakeBlock (aliceAgreement ikA ek (dhPk ikB) (dhPk spkSk) (kemPk pqSk) (opkSk.map dhPk) e).2 k) :
    k.AttackerKnows tr :=
  ak_pqxdhKdf_block (ak_pqxdhIkm (ak_agree_direct hspk hikA) (ak_agree_direct hikB hek) (ak_agree_direct hspk hek)
    (by cases opkSk with | none => trivial | some _ => exact ak_agree_direct hopk hek) (ak_kemDecap_ss hpq hct)) hk

/-! ## Forged-Bundle `aliceStart` and Forged-Message-0 `bobStart` -/

abbrev advSpkSk : Bytes := lit "adv-spk-secret-key-32-bytes-0001"
abbrev advPqSk : Bytes := lit "adv-pq-secret-key-64-bytes-00001-padding-for-mlkem1024-seed-0001"
abbrev advSpkNonce : Bytes := lit "adv-spk-xeddsa-nonce-64-bytes-01-padding-for-signature-nonce-001"
abbrev advPqNonce : Bytes := lit "adv-pq-xeddsa-nonce-64-bytes-002-padding-for-signature-nonce-002"
abbrev advEkSk : Bytes := lit "adv-ephemeral-ek-32-bytes-000001"
abbrev advEntropy : Bytes := lit "adv-kem-encap-entropy-32-bytes-1"
abbrev advDhsA : Bytes := lit "adv-ratchet-secret-32-bytes-0001"
abbrev advCoins : Bytes := lit "adv-spqr-send-coins-64-bytes-001-padding-for-spqr-encap-coins-01"
abbrev advPlain : Bytes := lit "adv-initial-plaintext-32-bytes-1"
abbrev advIkA : Bytes := ikA
abbrev advIkB : Bytes := ikB
abbrev advSpkB : Bytes := spkB
abbrev advPqskB : Bytes := pqskB
abbrev advSetup : ExecTrace := t4

@[expose] def forgedBundlePrefix (tr : ExecTrace) (ikB : Bytes) : ExecTrace :=
  (((tr.append (NetE (dhPk advSpkSk))).append
    (NetE (Signature.sign ikB advSpkNonce (encodeEC (dhPk advSpkSk))))).append
    (NetE (kemPk advPqSk))).append (NetE (Signature.sign ikB advPqNonce (encodeKEM (kemPk advPqSk))))

private def forgedBundleHandles (tr : ExecTrace) : BundleHandles :=
  let n := tr.length; { spk := n, spkSig := n + 1, pqpk := n + 2, pqpkSig := n + 3, opk := none }

abbrev forgedBobKeys (ikA ikB spkB pqskB : Bytes) : HandshakeKeys :=
  (aliceAgreement ikA advEkSk (dhPk ikB) (dhPk spkB) (kemPk pqskB) none advEntropy).2
abbrev forgedBobCt (ikA ikB spkB pqskB : Bytes) : Bytes :=
  (aliceAgreement ikA advEkSk (dhPk ikB) (dhPk spkB) (kemPk pqskB) none advEntropy).1
abbrev advForgedBobKeys : HandshakeKeys := forgedBobKeys advIkA advIkB advSpkB advPqskB
abbrev advForgedBobCt : Bytes := forgedBobCt advIkA advIkB advSpkB advPqskB

@[expose] def stFakeMsg0 (ikAPk ikBPk spkPk : Bytes) (keys : HandshakeKeys) : TRState :=
  { peer := "bob", myIk := serializedIk ikAPk, peerIk := serializedIk ikBPk,
    rk := (createChain keys.rk spkPk advDhsA).1, dhs := advDhsA,
    cks := (createChain keys.rk spkPk advDhsA).2, ns := 0, pn := 0,
    sid := concat (dhPk advDhsA) keys.rk, initiator := true, rIdx := 1,
    recv := [{ ratchetKey := spkPk, chainKey := keys.ck, index := 0, rIdx := 1 }],
    spqr := Spqr.spqrInit keys.pqr spqrA2B }

@[expose] def forgedSpqrKey (keys : HandshakeKeys) : Bytes :=
  (Spqr.spqrSend (Spqr.spqrInit keys.pqr spqrA2B) advCoins).2.1
@[expose] def forgedSpqrMsg (keys : HandshakeKeys) : Bytes :=
  (Spqr.spqrSend (Spqr.spqrInit keys.pqr spqrA2B) advCoins).2.2
@[expose] def forgedPreKeyStage2 (tr : ExecTrace) (ikA ikB spkB pqskB : Bytes) : ExecTrace :=
  (tr.append (NetE (dhPk advEkSk))).append (NetE (forgedBobCt ikA ikB spkB pqskB))
@[expose] def forgedPreKeyPrefix (tr : ExecTrace) (ikA ikB spkB pqskB : Bytes) : ExecTrace :=
  let keys := forgedBobKeys ikA ikB spkB pqskB
  (forgedPreKeyStage2 tr ikA ikB spkB pqskB).append
    (NetE (encMsg (stFakeMsg0 (dhPk ikA) (dhPk ikB) (dhPk spkB) keys) advCoins (forgedSpqrKey keys) advPlain))

@[expose] def bobFinishTr (trPre : ExecTrace) (b a : Participant) (ikB spkB pqskB : Bytes)
    (opkPk : Option Bytes) (ikAPk ek ct : Bytes) (keys : HandshakeKeys)
    (stS : TRState) (dhsA m0 coins0 key0 pqm0 : Bytes) : ExecTrace :=
  let stB00 := bobSt0 a ikB spkB ikAPk keys (encSig stS coins0 key0 m0)
  let rc := ratchetState stB00 (dhPk dhsA) (rnd trPre.length 32)
  let c' : RecvChain := { rc.2 with chainKey := (kdfCk rc.2.chainKey).1, index := 1 }
  let stOut : TRState := { rc.1 with recv := [c'], spqr := recvSt (Spqr.spqrInit keys.pqr spqrB2A) pqm0 }
  let tr0 := (trPre.append (RndE 32)).append (NetE key0)
  let tr1 := match opkPk with | none => tr0 | some opkP => tr0.append (EvP (.OPKUsed b opkP))
  let tr5 := (((tr1.append (EvP (.BobDone b a (dhPk ikB) ikAPk (dhPk spkB) (kemPk pqskB) opkPk ek ct keys))).append
      (EvT (.DHRatchet b rc.1.peer (dhPk dhsA) (dhPk rc.1.dhs)))).append
      (EvT (.HonestDH (rc.1.sessionInfo b) rc.1.dhs (rc.1.rIdx - 2)))).append
      (EvC (.HandshakeSession (rc.1.sessionInfo b) tr1.length))
  ((tr5.append (EvT (.Received b rc.1.peer (dhPk dhsA) 0 m0))).append
    (EvT (.MessageKey (rc.1.sessionInfo b) .receiver (kdfCk rc.2.chainKey).2 key0 0 rc.2.rIdx (tr5.length + 2)))).append
    (StT b stOut)

@[expose] def forgedBobStartTr (trPre : ExecTrace) (b a : Participant) (ikA ikB spkB pqskB : Bytes) : ExecTrace :=
  let keys := forgedBobKeys ikA ikB spkB pqskB
  bobFinishTr trPre b a ikB spkB pqskB none (dhPk ikA) (dhPk advEkSk) (forgedBobCt ikA ikB spkB pqskB) keys
    (stFakeMsg0 (dhPk ikA) (dhPk ikB) (dhPk spkB) keys) advDhsA advPlain advCoins
    (forgedSpqrKey keys) (forgedSpqrMsg keys)

theorem bobFinish_reach {trPre : ExecTrace} {b a : Participant} {kh : BobKeyHandles}
    {regA : Nat} {mh : PreKeyMsgHandles} {pqIdx : Nat} {ikB spkB pqskB ikAPk ek ct : Bytes}
    {opkSk : Option Bytes} {keys : HandshakeKeys} {stS : TRState} {dhsA m0 coins0 key0 pqm0 : Bytes}
    {honest : Bool} (hr : trPre.Reachable reachability)
    (hik : trPre.at? kh.ik = some (StP b { kind := .identity, sk := ikB }))
    (hspk : trPre.at? kh.spk = some (StP b { kind := .signedPrekey, sk := spkB }))
    (hpqk : trPre.at? kh.pqspk = some (StP b { kind := .pqPrekey, sk := pqskB }))
    (hopk : match kh.opk, opkSk with
      | none, none => True
      | some oi, some sk => trPre.at? oi = some (StP b { kind := .oneTimePrekey, sk })
      | _, _ => False)
    (hreg : ∃ vk, trPre.at? regA = some (EvP (.IdentityRegistered a ikAPk vk honest)))
    (hek : trPre.at? mh.ek = some (NetE ek)) (hct : trPre.at? mh.ct = some (NetE ct))
    (hcan : isCanonicalKey ek = true)
    (hagree : bobAgreement ikB spkB pqskB opkSk ikAPk ek ct = some keys)
    (hmsg : trPre.at? mh.msg = some (NetE (encMsg stS coins0 key0 m0)))
    (hdhs : stS.dhs = dhsA) (hns : stS.ns = 0)
    (hmyIk : stS.myIk = serializedIk ikAPk) (hpeerIk : stS.peerIk = serializedIk (dhPk ikB))
    (hspqr : Spqr.spqrSend stS.spqr coins0 = ((Spqr.spqrSend stS.spqr coins0).1, key0, pqm0))
    (hrecv : Spqr.spqrRecv (Spqr.spqrInit keys.pqr spqrB2A) pqm0 1 =
      some (recvSt (Spqr.spqrInit keys.pqr spqrB2A) pqm0, key0))
    (hpq : ((trPre.append (RndE 32)).append (NetE key0)).at? pqIdx = some (NetE key0))
    (hseed : (kdfCk stS.cks).2 = (kdfCk (ratchetState (bobSt0 a ikB spkB ikAPk keys (encSig stS coins0 key0 m0))
      (dhPk dhsA) (rnd trPre.length 32)).2.chainKey).2)
    (hunused : ∀ sk, opkSk = some sk →
      (!PQXDH.opkUsedB ((trPre.append (RndE 32)).append (NetE key0)) b (dhPk sk)) = true := by
      intro _ h; nomatch h) :
    (bobFinishTr trPre b a ikB spkB pqskB (match opkSk with | none => none | some sk => some (dhPk sk))
      ikAPk ek ct keys stS dhsA m0 coins0 key0 pqm0).Reachable reachability := by
  obtain ⟨vk, hreg'⟩ := hreg
  let stB00 := bobSt0 a ikB spkB ikAPk keys (encSig stS coins0 key0 m0)
  let rc := ratchetState stB00 (dhPk dhsA) (rnd trPre.length 32)
  let c' : RecvChain := { rc.2 with chainKey := (kdfCk rc.2.chainKey).1, index := 1 }
  let stOut : TRState := { rc.1 with recv := [c'], spqr := recvSt (Spqr.spqrInit keys.pqr spqrB2A) pqm0 }
  have hpqm : (Spqr.spqrSend stS.spqr coins0).2.2 = pqm0 := by rw [hspqr]
  have hrk : (encSig stS coins0 key0 m0).ratchetKey = dhPk dhsA := by simp [encSig, hdhs]
  have hcnt : (encSig stS coins0 key0 m0).counter = 0 := by simp [encSig, hns]
  have hhs := Runs.bobHandshakeOpt (opkSk := opkSk) hik hspk hpqk hopk hreg' hek hct hcan hagree
  have hrun := Runs.bobStart_of_hs (opkSk := opkSk) (kh := kh) (mh := mh) (keys := keys)
    (msg := encSig stS coins0 key0 m0) (t := encMsg stS coins0 key0 m0) (st' := rc.1) (c := rc.2) (c' := c')
    (seed := (kdfCk rc.2.chainKey).2) (pq := key0) (m := m0) hhs hmsg (parse_encMsg _ _ _ _) rfl
    (hrk ▸ x25519LowOrder_dhPk dhsA) (by rw [hrk]) (by rw [hcnt]; rfl)
    (by simpa [encSig, hpqm, rc, ratchetState, stB00, bobSt0] using hrecv) hpq
    (mac_ok hseed (by rw [hmyIk]; rfl) (by rw [hpeerIk]; rfl)) (dec_ok hseed)
    (by cases opkSk with | none => trivial | some sk => exact hunused sk rfl) (stOut := stOut)
    (by simp [setRecvChain, rc, ratchetState, c', stB00, bobSt0, maxReceiverChains, stOut])
  exact reach_of_runs (runs_cast hrun rfl
    (by cases opkSk <;> (
          rw [skipTr_zero _ _ _ _ _ _ (by simp [hcnt, rc, ratchetState])]
          dsimp only [bobFinishTr, Runs.bobOutOpt, Runs.ComposedRuns.bobOutOpt, Option.map]
          simp only [hrk, hcnt, dylean_trace_simps, UInt32.toNat_zero, Nat.zero_sub, Nat.add_zero, Nat.add_assoc]; rfl)))
    (bobStart_reachable hr)

/-! ## Event-Filtering Helpers and `PqWit` Bundle -/

abbrev isCompIK : PQXDHEvent → Bool := fun | .CompromisedIK .. => true | _ => false
abbrev isCompIkOf (p : Participant) : PQXDHEvent → Bool := fun | .CompromisedIK p' _ => p' == p | _ => false
abbrev isCompSPK : PQXDHEvent → Bool := fun | .CompromisedSPK .. => true | _ => false
abbrev isCompPQ : PQXDHEvent → Bool := fun | .CompromisedPQSPK .. => true | _ => false
abbrev isCompOPK : PQXDHEvent → Bool := fun | .CompromisedOPK .. => true | _ => false
abbrev isBrokenDH : PQXDHEvent → Bool := fun | .BrokenDH => true | _ => false
abbrev isBrokenKEM : PQXDHEvent → Bool := fun | .BrokenKEM => true | _ => false
abbrev isAliceDoneAny : PQXDHEvent → Bool := fun | .AliceDone .. => true | _ => false

theorem isCompIK_imp : ∀ e, isCompIK e = true → isCompromise e = true := fun e h => by cases e <;> first | rfl | nomatch h
theorem isCompIkOf_imp (a : Participant) : ∀ e, isCompIkOf a e = true → isCompromise e = true := fun e h => by cases e <;> first | rfl | nomatch h
theorem isCompSPK_imp : ∀ e, isCompSPK e = true → isCompromise e = true := fun e h => by cases e <;> first | rfl | nomatch h
theorem isCompPQ_imp : ∀ e, isCompPQ e = true → isCompromise e = true := fun e h => by cases e <;> first | rfl | nomatch h
theorem isCompOPK_imp : ∀ e, isCompOPK e = true → isCompromise e = true := fun e h => by cases e <;> first | rfl | nomatch h
theorem isBrokenDH_imp : ∀ e, isBrokenDH e = true → isCompromise e = true := fun e h => by cases e <;> first | rfl | nomatch h
theorem isBrokenKEM_imp : ∀ e, isBrokenKEM e = true → isCompromise e = true := fun e h => by cases e <;> first | rfl | nomatch h

@[expose] def isAnyTRExposure : TREvent → Bool
  | .ExposedDHs .. | .ExposedRK .. | .ExposedCKs .. | .ExposedCKr .. | .ExposedMK .. | .ExposedSpqr .. => true
  | _ => false

@[expose] def trEvIdx (tr : ExecTrace) (p : TREvent → Bool) : List Nat := evIdxOf TREvent tr p

theorem mem_trEvIdx {tr : ExecTrace} {p : TREvent → Bool} {e : TREvent} {i : Nat}
    (h : tr.EventLoggedAt e i) (hp : p e = true) : i ∈ trEvIdx tr p := mem_evIdxOf h hp
theorem not_tr_logged {tr : ExecTrace} {p : TREvent → Bool} (hidx : trEvIdx tr p = [])
    {e : TREvent} (hp : p e = true) : ¬ tr.EventLogged e := not_logged_of_evIdxOf hidx hp

private theorem not_sessionStateExposed_of_no_trExposure {tr : ExecTrace}
    (hidx : trEvIdx tr isAnyTRExposure = []) (keys : HandshakeKeys) (k : Bytes) : ¬ SessionStateExposed tr keys k := by
  rintro ⟨s, j, _, _, ⟨_, sp, r, h⟩ | ⟨_, n, r, h⟩ | ⟨_, n, r, h⟩ | ⟨_, r, h⟩⟩
  · exact not_tr_logged hidx (e := .ExposedSpqr s sp r) rfl h
  · exact not_tr_logged hidx (e := .ExposedCKr s keys.ck n r) rfl h
  · exact not_tr_logged hidx (e := .ExposedCKs s keys.ck n r) rfl h
  · exact not_tr_logged hidx (e := .ExposedRK s keys.rk r) rfl h

theorem logged_after_of_singleton {tr : ExecTrace} {p : PQXDHEvent → Bool} {e : PQXDHEvent} {i k : Nat}
    (hidx : evIdx tr p = [k]) (hp : p e = true) (hik : i < k) : ∀ j, tr.EventLoggedAt e j → i < j :=
  fun _ hj => by have hm := mem_evIdx hj hp; rw [hidx, List.mem_singleton] at hm; omega

theorem not_loggedBefore_of_singleton {tr : ExecTrace} {p : PQXDHEvent → Bool} {e : PQXDHEvent} {i k : Nat}
    (hidx : evIdx tr p = [k]) (hp : p e = true) (hik : i ≤ k) : ¬ LoggedBefore e i tr :=
  fun ⟨_, hj, _⟩ => by have hm := mem_evIdx hj hp; rw [hidx, List.mem_singleton] at hm; omega

theorem not_loggedBefore_of_none {tr : ExecTrace} {p : PQXDHEvent → Bool} {e : PQXDHEvent} {i : Nat}
    (hidx : evIdx tr p = []) (hp : p e = true) : ¬ LoggedBefore e i tr := fun ⟨j, hj, _⟩ => not_logged hidx hp ⟨j, hj⟩

theorem not_gap_lt_of_singleton {tr : ExecTrace} {p : PQXDHEvent → Bool} {e : PQXDHEvent} {g i j k : Nat}
    (hj : tr.EventLoggedAt e j) (hidx : evIdx tr p = [k]) (hp : p e = true) (hg : i - k ≤ g) : ¬ j + g < i := by
  have hm := mem_evIdx hj hp; rw [hidx, List.mem_singleton] at hm; omega

theorem not_atOrAfter_of_singleton {tr : ExecTrace} {p : PQXDHEvent → Bool} {e : PQXDHEvent} {i j k : Nat}
    (hj : tr.EventLoggedAt e j) (hidx : evIdx tr p = [k]) (hp : p e = true) (hki : k < i) : ¬ i ≤ j := by
  have hm := mem_evIdx hj hp; rw [hidx, List.mem_singleton] at hm; omega

private theorem evIdx_comp_list {tr : ExecTrace} {p : PQXDHEvent → Bool}
    (hp : ∀ e, p e = true → isCompromise e = true) (l : List (Nat × PQXDHEvent))
    (hidx : evIdx tr isCompromise = l.map Prod.fst) (hevs : ∀ x ∈ l, tr.EventLoggedAt x.2 x.1) :
    evIdx tr p = (l.filter (fun x => p x.2)).map Prod.fst := by
  have hfilt : evIdx tr p = (evIdx tr isCompromise).filter fun i =>
      match tr.getEventAt PQXDHEvent i with | some e => p e | none => false := by
    dsimp only [evIdx, evIdxOf]; rw [List.filter_filter]; congr 1; funext i
    cases tr.getEventAt PQXDHEvent i with | none => rfl | some e => cases hc : p e <;> simp_all
  rw [hfilt, hidx]; clear hidx hfilt
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons, (DY.Trace.EventLoggedAt_eq_getEventAt _ _ _).mp (hevs x (.head _))]
    cases p x.2 <;> simp [ih fun y hy => hevs y (.tail _ hy)]

structure PqWit (tr : ExecTrace) (compEvs : List (Nat × PQXDHEvent)) : Prop where
  reach : tr.Reachable reachability
  compIdx : evIdx tr isCompromise = compEvs.map Prod.fst
  compLogged : ∀ x ∈ compEvs, tr.EventLoggedAt x.2 x.1
  trExpNil : trEvIdx tr isAnyTRExposure = []

theorem PqWit.evIdx_eq {tr : ExecTrace} {l : List (Nat × PQXDHEvent)} (w : PqWit tr l)
    {p : PQXDHEvent → Bool} (hp : ∀ e, p e = true → isCompromise e = true) :
    evIdx tr p = (l.filter (fun x => p x.2)).map Prod.fst := evIdx_comp_list hp l w.compIdx w.compLogged

theorem PqWit.no_ev {tr : ExecTrace} {l : List (Nat × PQXDHEvent)} (w : PqWit tr l)
    {p : PQXDHEvent → Bool} (hp : ∀ e, p e = true → isCompromise e = true)
    (hnil : (l.filter (fun x => p x.2)).map Prod.fst = [] := by rfl)
    {e : PQXDHEvent} (he : p e = true := by rfl) : ¬ tr.EventLogged e :=
  not_logged ((w.evIdx_eq hp).trans hnil) he

theorem PqWit.noSSE {tr : ExecTrace} {l : List (Nat × PQXDHEvent)} (w : PqWit tr l)
    (keys : HandshakeKeys) (k : Bytes) : ¬ SessionStateExposed tr keys k :=
  not_sessionStateExposed_of_no_trExposure w.trExpNil keys k

/-! ### Shared Index, Prefix, and Parametric Witness Helpers -/

theorem trEvIdx_encTr (tr : ExecTrace) (me : Participant) (stH : Nat) (st : TRState) (pq : Bytes) :
    trEvIdx (encTr tr me stH st pq) isAnyTRExposure = trEvIdx tr isAnyTRExposure := by
  change evIdxOf TREvent _ _ = _; dsimp only [encTr]; dy_ev_peel; rfl

private theorem trEvIdx_aliceTrOpt (tr : ExecTrace) (a b : Participant) (ikA ikBPk spkPk pqPk : Bytes)
    (opkPk : Option Bytes) : trEvIdx (aliceTrOpt tr a b ikA ikBPk spkPk pqPk opkPk) isAnyTRExposure =
      trEvIdx tr isAnyTRExposure := by
  change evIdxOf TREvent _ _ = _; dsimp only [aliceTrOpt]; dy_ev_peel; rfl

private theorem trEvIdx_t4 : trEvIdx t4 isAnyTRExposure = [] := by
  change evIdxOf TREvent t4 isAnyTRExposure = []
  rw [t4_eq]; dsimp only [genPQPrekeyTr]; dy_ev_peel; rw [t3_eq]; dsimp only [genSignedPrekeyTr]; dy_ev_peel
  rw [t2_eq]; dsimp only [registerIdentityTr]; dy_ev_peel; rw [t1_eq]; dsimp only [registerIdentityTr]; dy_ev_peel
  exact evIdxOf_nil TREvent _

private theorem trEvIdx_t5 : trEvIdx t5 isAnyTRExposure = [] := by
  dsimp only [t5, aliceTr]; rw [trEvIdx_aliceTrOpt]; exact trEvIdx_t4

theorem trEvIdx_t8 : trEvIdx t8 isAnyTRExposure = [] := by
  change evIdxOf TREvent t8 isAnyTRExposure = []; dsimp only [t8]; dy_ev_peel; dsimp only [t7, t6]
  exact (trEvIdx_encTr _ _ _ _ _).trans ((trEvIdx_encTr _ _ _ _ _).trans trEvIdx_t5)

private theorem evIdx_t4_comp : evIdx t4 isCompromise = [] := evIdx_t4_false isCompromise

private theorem evIdx_t5_comp : evIdx t5 isCompromise = [] := by
  change evIdxOf PQXDHEvent t5 isCompromise = []; dsimp only [t5, aliceTr]
  rw [evIdxOf_aliceTrOpt_false (p := isCompromise)]; exact evIdx_t4_comp

theorem evIdx_t8_comp : evIdx t8 isCompromise = [] := by
  change evIdxOf PQXDHEvent t8 isCompromise = []; dsimp only [t8]; dy_ev_peel; dsimp only [t7, t6]
  rw [evIdxOf_encTr_pq, evIdxOf_encTr_pq]; exact evIdx_t5_comp

theorem evIdx_bobFinishTr {trPre : ExecTrace} {b a : Participant} {ikB spkB pqskB : Bytes}
    {opkPk : Option Bytes} {ikAPk ek ct : Bytes} {keys : HandshakeKeys}
    {stS : TRState} {dhsA m0 coins0 key0 pqm0 : Bytes} {p : PQXDHEvent → Bool}
    (hb : ∀ ikB' ikA' spk' pq' opk' ek' ct' ks',
      p (.BobDone b a ikB' ikA' spk' pq' opk' ek' ct' ks') = false := by intros; rfl)
    (ho : ∀ opkP, opkPk = some opkP → p (.OPKUsed b opkP) = false := by intro _ h; cases h <;> rfl) :
    evIdx (bobFinishTr trPre b a ikB spkB pqskB opkPk ikAPk ek ct keys stS dhsA m0 coins0 key0 pqm0) p =
      evIdx trPre p := by
  change evIdxOf PQXDHEvent _ _ = _; dsimp only [bobFinishTr]; dy_ev_peel
  rw [evIdxOf_append_ev_false _ _ _ (hb _ _ _ _ _ _ _ _)]
  cases opkPk with
  | none => dy_ev_peel; rfl
  | some opkP => rw [evIdxOf_append_ev_false _ _ _ (ho opkP rfl)]; dy_ev_peel; rfl

private theorem trEvIdx_bobFinishTr {trPre : ExecTrace} {b a : Participant} {ikB spkB pqskB : Bytes}
    {opkPk : Option Bytes} {ikAPk ek ct : Bytes} {keys : HandshakeKeys}
    {stS : TRState} {dhsA m0 coins0 key0 pqm0 : Bytes} :
    trEvIdx (bobFinishTr trPre b a ikB spkB pqskB opkPk ikAPk ek ct keys stS dhsA m0 coins0 key0 pqm0)
        isAnyTRExposure = trEvIdx trPre isAnyTRExposure := by
  change evIdxOf TREvent _ _ = _; dsimp only [bobFinishTr]; dy_ev_peel; cases opkPk <;> (dy_ev_peel; rfl)

theorem bobFinish_bobDone {trPre : ExecTrace} {b a : Participant} {ikB spkB pqskB : Bytes}
    {opkPk : Option Bytes} {ikAPk ek ct : Bytes} {keys : HandshakeKeys}
    {stS : TRState} {dhsA m0 coins0 key0 pqm0 : Bytes} {i : Nat}
    (hi : trPre.length + (match opkPk with | none => 2 | some _ => 3) = i) :
    (bobFinishTr trPre b a ikB spkB pqskB opkPk ikAPk ek ct keys stS dhsA m0 coins0 key0 pqm0).EventLoggedAt
      (PQXDHEvent.BobDone b a (dhPk ikB) ikAPk (dhPk spkB) (kemPk pqskB) opkPk ek ct keys) i := by
  subst hi; dsimp only [bobFinishTr]; cases opkPk <;> exact eventLoggedAt_of_at? (by dy_at [])

theorem evIdx_aliceTrOpt_true (tr : ExecTrace) (a b : Participant) (ikA ikBPk spkPk pqPk : Bytes)
    (opkPk : Option Bytes) (p : PQXDHEvent → Bool)
    (hp : ∀ ikA' ikB' spk' pq' opk' ek' ct' ks',
      p (.AliceDone a b ikA' ikB' spk' pq' opk' ek' ct' ks') = true := by intros; rfl) :
    evIdx (aliceTrOpt tr a b ikA ikBPk spkPk pqPk opkPk) p = evIdx tr p ++ [tr.length + 5] := by
  dsimp only [evIdx, aliceTrOpt]; dy_ev_peel
  rw [evIdxOf_append_ev, hp, Bool.cond_true]; dy_ev_peel; simp only [dylean_trace_simps]

theorem aliceTrOpt_facts (tr : ExecTrace) (a b : Participant) (ikA ikBPk spkPk pqPk : Bytes)
    (opkPk : Option Bytes) :
    let o := aliceOutOpt tr ikA ikBPk spkPk pqPk opkPk
    (aliceTrOpt tr a b ikA ikBPk spkPk pqPk opkPk).at? (tr.length + 3) = some (NetE o.ek) ∧
    (aliceTrOpt tr a b ikA ikBPk spkPk pqPk opkPk).at? (tr.length + 4) = some (NetE o.ct) ∧
    (aliceTrOpt tr a b ikA ikBPk spkPk pqPk opkPk).EventLoggedAt
      (PQXDHEvent.AliceDone a b o.ikA o.ikB o.spk o.pqpk o.opk o.ek o.ct o.keys) (tr.length + 5) ∧
    (aliceTrOpt tr a b ikA ikBPk spkPk pqPk opkPk).at? (tr.length + 8) =
      some (StT a (aliceSt b o (rnd (tr.length + 2) 32))) := by
  dsimp only [aliceTrOpt]; exact ⟨by dy_at [], by dy_at [], eventLoggedAt_of_at? (by dy_at []), by dy_at []⟩

private theorem evIdx_append_ev_net (tr : ExecTrace) (ev : PQXDHEvent) (x : Bytes)
    (p : PQXDHEvent → Bool) (hp : p ev = true) :
    evIdx ((tr.append (EvP ev)).append (NetE x)) p = evIdx tr p ++ [tr.length] := by
  change evIdxOf PQXDHEvent _ _ = _; rw [evIdxOf_append_non _ _ _ rfl, evIdxOf_append_ev, hp]; rfl

private theorem at?_idx_eq {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} {i j : Nat} {x : E}
    (h : tr.at? i = some x) (hij : i = j) : tr.at? j = some x := hij ▸ h
private theorem eventLoggedAt_idx_eq {Ev : Type} [ExecTraceTypes.Has (ProtocolEvent.ExecEntryT Ev)]
    {tr : ExecTrace} {ev : Ev} {i j : Nat} (h : tr.EventLoggedAt ev i) (hij : i = j) : tr.EventLoggedAt ev j := hij ▸ h

private theorem t4_le_t5 : t4 ≤ t5 := aliceTrOpt_le _ _ _ _ _ _ _ _
private theorem t4_le_t8 : t4 ≤ t8 := Trace.le_trans _ _ _ t4_le_t5 wTr_le_facts.1
private theorem t5_ek_at : t5.at? 25 = some (NetE (dhPk (rnd t4.length 32))) := by
  have h := (aliceTrOpt_facts t4 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) none).1; rwa [t4_length] at h
private theorem t5_ct_at : t5.at? 26 = some (NetE (kemEncap (kemPk pqskB) (rnd (t4.length + 1) 32)).1) := by
  have h := (aliceTrOpt_facts t4 "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) none).2.1; rwa [t4_length] at h

private theorem forgedBundle_alice_core {ev0 : PQXDHEvent}
    (hr : ((t4.append (EvP ev0)).append (NetE ikB)).Reachable reachability) (hc : isCompromise ev0 = true) :
    let pre := forgedBundlePrefix ((t4.append (EvP ev0)).append (NetE ikB)) ikB
    let tr := aliceTr pre "alice" "bob" ikA (dhPk ikB) (dhPk advSpkSk) (kemPk advPqSk)
    let o := aliceOut pre ikA (dhPk ikB) (dhPk advSpkSk) (kemPk advPqSk)
    PqWit tr [(22, ev0)] ∧
    tr.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB) (dhPk advSpkSk)
      (kemPk advPqSk) none o.ek o.ct o.keys) 33 ∧
    ∀ {k}, IsHandshakeBlock o.keys k → k.AttackerKnows tr := by
  let base := (t4.append (EvP ev0)).append (NetE ikB)
  have h4 : t4 ≤ base := by dsimp only [base]; dy_le
  have hik : base.at? 23 = some (NetE ikB) := append2_snd_at _ _ _ (by rw [t4_length])
  have hlen : base.length = 24 := by dsimp only [base]; simp only [dylean_trace_simps, t4_length]
  obtain ⟨_, ha4, hb6, _, _, _, _, _, _, _⟩ := t4_facts
  have hleF : base ≤ forgedBundlePrefix base ikB := by dsimp only [forgedBundlePrefix]; dy_le
  have h4_pre : t4 ≤ forgedBundlePrefix base ikB := Trace.le_trans _ _ _ h4 hleF
  have rf : (forgedBundlePrefix base ikB).Reachable reachability :=
    sendAttacker_reach (sendAttacker_reach (sendAttacker_reach (sendAttacker_reach hr (ak_dhPk (ak_lit _)))
      (ak_sign (ak_net (at?_mono (Trace.append_le _ _) hik)) (ak_lit _) (ak_concat (ak_lit _) (ak_dhPk (ak_lit _)))))
      (ak_kemPk (ak_lit _)))
      (ak_sign (ak_net (at?_mono (by dy_le) hik)) (ak_lit _) (ak_concat (ak_lit _) (ak_kemPk (ak_lit _))))
  have hreach : (aliceTr (forgedBundlePrefix base ikB) "alice" "bob" ikA (dhPk ikB)
      (dhPk advSpkSk) (kemPk advPqSk)).Reachable reachability :=
    reach_of_runs (Runs.aliceStart (idH := 4) (regB := 6) (h := forgedBundleHandles base) (honest := true)
      (at?_mono h4_pre ha4) (at?_mono h4_pre hb6)
      (by dsimp only [forgedBundlePrefix, forgedBundleHandles]; dy_at [])
      (by dsimp only [forgedBundlePrefix, forgedBundleHandles]; dy_at [])
      (by dsimp only [forgedBundlePrefix, forgedBundleHandles]; dy_at [])
      (by dsimp only [forgedBundlePrefix, forgedBundleHandles]; dy_at [])
      (Signature.verify_sign _ _ _) (Signature.verify_sign _ _ _) rfl (x25519LowOrder_dhPk advSpkSk))
      (aliceStart_reachable rf)
  have hb_tr : base ≤ aliceTr (forgedBundlePrefix base ikB) "alice" "bob" ikA (dhPk ikB)
      (dhPk advSpkSk) (kemPk advPqSk) := Trace.le_trans _ _ _ hleF (aliceTrOpt_le _ _ _ _ _ _ _ _)
  have af := aliceTrOpt_facts (forgedBundlePrefix base ikB) "alice" "bob" ikA (dhPk ikB) (dhPk advSpkSk) (kemPk advPqSk) none
  refine ⟨⟨hreach, ?_, fun x hx => by rw [List.mem_singleton.mp hx]; exact eventLoggedAt_mono hb_tr (append2_ev_at _ _ _ t4_length), ?_⟩,
    eventLoggedAt_idx_eq af.2.2.1 (by dsimp only [forgedBundlePrefix]; simp only [dylean_trace_simps, hlen]),
    fun hk => ak_aliceAgreement_block_of_responderSecrets (opkSk := none)
      (ak_net (at?_mono (Trace.le_trans _ _ _ h4 hb_tr) t4_ikA_at)) (ak_net af.1) (ak_net (at?_mono hb_tr hik))
      (ak_lit _) (ak_lit _) trivial (ak_net af.2.1) hk⟩
  · change evIdxOf PQXDHEvent _ _ = _; dsimp only [aliceTr, forgedBundlePrefix]
    rw [evIdxOf_aliceTrOpt_false (p := isCompromise)]; dy_ev_peel
    rw [evIdxOf_append_ev, hc]; change evIdx t4 isCompromise ++ [t4.length] = _
    rw [evIdx_t4_comp, t4_length]; rfl
  · dsimp only [aliceTr, forgedBundlePrefix]; rw [trEvIdx_aliceTrOpt]
    change evIdxOf TREvent _ _ = _; dy_ev_peel; exact trEvIdx_t4

private theorem forgedPreKey_bob_core {ev0 : PQXDHEvent} {sk : Bytes}
    (hr : ((t4.append (EvP ev0)).append (NetE sk)).Reachable reachability)
    (hc : isCompromise ev0 = true) (hna : isAliceDoneAny ev0 = false)
    (hdh1 : ∀ {tr'}, (t4.append (EvP ev0)).append (NetE sk) ≤ tr' → t4 ≤ tr' →
      (PQXDH.agree (dhPk spkB) ikA).AttackerKnows tr') :
    let pre := forgedPreKeyPrefix ((t4.append (EvP ev0)).append (NetE sk)) ikA ikB spkB pqskB
    let tr := forgedBobStartTr pre "bob" "alice" ikA ikB spkB pqskB
    PqWit tr [(22, ev0)] ∧
    tr.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none (dhPk advEkSk) advForgedBobCt advForgedBobKeys) 29 ∧
    (∀ {k}, IsHandshakeBlock advForgedBobKeys k → k.AttackerKnows tr) ∧
    evIdx tr isAliceDoneAny = [] := by
  let base := (t4.append (EvP ev0)).append (NetE sk)
  have h4 : t4 ≤ base := by dsimp only [base]; dy_le
  have hlen : base.length = 24 := by dsimp only [base]; simp only [dylean_trace_simps, t4_length]
  obtain ⟨ha1, _, _, hb9, hs13, hs14, _, hp19, hp20, _⟩ := t4_facts
  have hleS2 : base ≤ forgedPreKeyStage2 base ikA ikB spkB pqskB := by dsimp only [forgedPreKeyStage2]; dy_le
  have h4_s2 : t4 ≤ forgedPreKeyStage2 base ikA ikB spkB pqskB := Trace.le_trans _ _ _ h4 hleS2
  have h4_pre : t4 ≤ forgedPreKeyPrefix base ikA ikB spkB pqskB := Trace.le_trans _ _ _ h4_s2 (Trace.append_le _ _)
  have hb_tr : base ≤ forgedBobStartTr (forgedPreKeyPrefix base ikA ikB spkB pqskB) "bob" "alice" ikA ikB spkB pqskB :=
    Trace.le_trans _ _ _ (Trace.le_trans _ _ _ hleS2 (Trace.append_le _ _)) (by dsimp only [forgedBobStartTr, bobFinishTr]; dy_le)
  have h4_tr : t4 ≤ forgedBobStartTr (forgedPreKeyPrefix base ikA ikB spkB pqskB) "bob" "alice" ikA ikB spkB pqskB :=
    Trace.le_trans _ _ _ h4 hb_tr
  have hikm : (pqxdhIkm (PQXDH.agree (dhPk spkB) ikA) (PQXDH.agree (dhPk ikB) advEkSk)
      (PQXDH.agree (dhPk spkB) advEkSk) none (kemEncap (kemPk pqskB) advEntropy).2).AttackerKnows
      (forgedPreKeyStage2 base ikA ikB spkB pqskB) :=
    ak_pqxdhIkm (hdh1 hleS2 h4_s2) (ak_agree_direct (ak_net (at?_mono h4_s2 t4_ikB_at)) (ak_lit _))
      (ak_agree_direct (ak_net (at?_mono h4_s2 hs14)) (ak_lit _)) trivial (ak_kemEncap_ss (ak_net (at?_mono h4_s2 hp20)) (ak_lit _))
  have hspqr : (stFakeMsg0 (dhPk ikA) (dhPk ikB) (dhPk spkB) advForgedBobKeys).spqr.AttackerKnows
      (forgedPreKeyStage2 base ikA ikB spkB pqskB) := ak_spqrInit (ak_pqxdhKdf_block hikm (.inr (.inr rfl))) (ak_lit _)
  have rf : (forgedPreKeyPrefix base ikA ikB spkB pqskB).Reachable reachability :=
    sendAttacker_reach (sendAttacker_reach (sendAttacker_reach hr (ak_dhPk (ak_lit _)))
      (ak_kemEncap_ct (ak_net (at?_mono (le_append_of_le h4 _) hp20)) (ak_lit _)))
      (ak_encMsg (ak_chain_ck (ak_pqxdhKdf_block hikm (.inl rfl)) (ak_net (at?_mono h4_s2 hs14)) (ak_lit _))
        (ak_dhPk (ak_lit _)) hspqr (ak_concat (ak_lit _) (ak_net (at?_mono h4_s2 t4_ikA_at)))
        (ak_concat (ak_lit _) (ak_net (at?_mono h4_s2 t4_ikB_at))) (ak_lit _) (ak_spqrSendKey hspqr (ak_lit _)) (ak_lit _))
  have hreach := bobFinish_reach (opkSk := none) (kh := kh1) (regA := 1) (honest := true)
    (mh := { ek := base.length, ct := base.length + 1, msg := base.length + 2 }) (pqIdx := base.length + 4)
    (stS := stFakeMsg0 (dhPk ikA) (dhPk ikB) (dhPk spkB) advForgedBobKeys)
    (key0 := forgedSpqrKey advForgedBobKeys) (pqm0 := forgedSpqrMsg advForgedBobKeys) rf
    (at?_mono h4_pre hb9) (at?_mono h4_pre hs13) (at?_mono h4_pre hp19) trivial ⟨_, at?_mono h4_pre ha1⟩
    (by dsimp only [forgedPreKeyPrefix, forgedPreKeyStage2]; dy_at [])
    (by dsimp only [forgedPreKeyPrefix, forgedPreKeyStage2]; dy_at []) (isCanonicalKey_dhPk _)
    (bobAgreement_honest ikA advEkSk ikB spkB pqskB advEntropy)
    (by dsimp only [forgedPreKeyPrefix, forgedPreKeyStage2]; dy_at []) rfl rfl rfl rfl rfl
    (spqrRecv_init_agree advForgedBobKeys.pqr advCoins (forgedSpqrMsg advForgedBobKeys) .b2a (bytesToLiteral_spqrSendMsg _ _))
    (by dsimp only [forgedPreKeyPrefix, forgedPreKeyStage2]; dy_at [])
    (by show (kdfCk (createChain advForgedBobKeys.rk (dhPk spkB) advDhsA).2).2 =
          (kdfCk (createChain advForgedBobKeys.rk (dhPk advDhsA) spkB).2).2; rw [createChain_comm advForgedBobKeys.rk advDhsA spkB])
  refine ⟨⟨hreach, ?_, fun x hx => by rw [List.mem_singleton.mp hx]; exact eventLoggedAt_mono hb_tr (append2_ev_at _ _ _ t4_length), ?_⟩,
    bobFinish_bobDone (by dsimp only [forgedPreKeyPrefix, forgedPreKeyStage2]; simp only [dylean_trace_simps, t4_length]),
    fun hk => ak_pqxdhKdf_block (ak_pqxdhIkm (hdh1 hb_tr h4_tr) (ak_agree_direct (ak_net (at?_mono h4_tr t4_ikB_at)) (ak_lit _))
      (ak_agree_direct (ak_net (at?_mono h4_tr hs14)) (ak_lit _)) trivial (ak_kemEncap_ss (ak_net (at?_mono h4_tr hp20)) (ak_lit _))) hk,
    ?_⟩
  · dsimp only [forgedBobStartTr]; rw [evIdx_bobFinishTr (opkPk := none) (p := isCompromise)]
    change evIdxOf PQXDHEvent _ _ = _; dsimp only [forgedPreKeyPrefix, forgedPreKeyStage2]; dy_ev_peel
    rw [evIdxOf_append_ev, hc]; change evIdx t4 isCompromise ++ [t4.length] = _
    rw [evIdx_t4_comp, t4_length]; rfl
  · dsimp only [forgedBobStartTr]; rw [trEvIdx_bobFinishTr]
    change evIdxOf TREvent _ _ = _; dsimp only [forgedPreKeyPrefix, forgedPreKeyStage2, base]; dy_ev_peel
    exact trEvIdx_t4
  · dsimp only [forgedBobStartTr]; rw [evIdx_bobFinishTr (opkPk := none) (p := isAliceDoneAny)]
    change evIdxOf PQXDHEvent _ _ = _; dsimp only [forgedPreKeyPrefix, forgedPreKeyStage2, base]; dy_ev_peel
    rw [evIdxOf_append_ev_false _ _ _ hna]; exact evIdx_t4_false _

/-! ### Witness Traces `trIKB`, `trBrokenDHA`, `trIKA`, `trSPKB`, `trBrokenDHB` -/

@[expose] def trIKB_pre : ExecTrace := forgedBundlePrefix (compIkTr advSetup "bob" advIkB) advIkB
@[expose] def trIKB : ExecTrace := aliceTr trIKB_pre "alice" "bob" advIkA (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk)
abbrev trIKB_out : AliceHandshakeOut := aliceOut trIKB_pre advIkA (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk)

theorem witIKB_bundle :
    PqWit trIKB [(22, .CompromisedIK "bob" (dhPk advIkB))] ∧
    trIKB.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk advIkA) (dhPk advIkB)
      (dhPk advSpkSk) (kemPk advPqSk) none trIKB_out.ek trIKB_out.ct trIKB_out.keys) 33 ∧
    ∀ {k}, IsHandshakeBlock trIKB_out.keys k → k.AttackerKnows trIKB :=
  forgedBundle_alice_core (compIkTr_reach (idx := 9) t4_reach t4_facts.2.2.2.1) rfl

def trBrokenDHA_pre : ExecTrace := forgedBundlePrefix (invertTr (breakDHTr advSetup) advIkB) advIkB
def trBrokenDHA : ExecTrace := aliceTr trBrokenDHA_pre "alice" "bob" advIkA (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk)
abbrev trBrokenDHA_out : AliceHandshakeOut := aliceOut trBrokenDHA_pre advIkA (dhPk advIkB) (dhPk advSpkSk) (kemPk advPqSk)

theorem witBrokenDHA_bundle :
    PqWit trBrokenDHA [(22, .BrokenDH)] ∧
    trBrokenDHA.EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk advIkA) (dhPk advIkB)
      (dhPk advSpkSk) (kemPk advPqSk) none trBrokenDHA_out.ek trBrokenDHA_out.ct trBrokenDHA_out.keys) 33 ∧
    ∀ {k}, IsHandshakeBlock trBrokenDHA_out.keys k → k.AttackerKnows trBrokenDHA :=
  forgedBundle_alice_core (invertDH_reach_sk (pkIdx := 7) (breakDHTr_reach t4_reach)
    (someEventB_of_at? (Trace.at?_append _ _) rfl) (at?_mono (Trace.append_le _ _) t4_ikB_at)) rfl

@[expose] def trIKA_pre : ExecTrace := forgedPreKeyPrefix (compIkTr advSetup "alice" advIkA) advIkA advIkB advSpkB advPqskB
@[expose] def trIKA : ExecTrace := forgedBobStartTr trIKA_pre "bob" "alice" advIkA advIkB advSpkB advPqskB

theorem witIKA_bundle :
    PqWit trIKA [(22, .CompromisedIK "alice" (dhPk advIkA))] ∧
    trIKA.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk advIkB) (dhPk advIkA)
      (dhPk advSpkB) (kemPk advPqskB) none (dhPk advEkSk) advForgedBobCt advForgedBobKeys) 29 ∧
    (∀ {k}, IsHandshakeBlock advForgedBobKeys k → k.AttackerKnows trIKA) ∧ evIdx trIKA isAliceDoneAny = [] :=
  forgedPreKey_bob_core (compIkTr_reach (idx := 4) t4_reach t4_facts.2.1) rfl rfl
    (fun hle h4 => ak_agree_direct (ak_net (at?_mono h4 t4_facts.2.2.2.2.2.1)) (ak_net (at?_mono hle (append2_snd_at _ _ _ rfl))))

private def trSPKB_pre : ExecTrace := forgedPreKeyPrefix (compSpkTr advSetup "bob" advSpkB) advIkA advIkB advSpkB advPqskB
def trSPKB : ExecTrace := forgedBobStartTr trSPKB_pre "bob" "alice" advIkA advIkB advSpkB advPqskB

theorem witSPKB_bundle :
    PqWit trSPKB [(22, .CompromisedSPK "bob" (dhPk advSpkB))] ∧
    trSPKB.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk advIkB) (dhPk advIkA)
      (dhPk advSpkB) (kemPk advPqskB) none (dhPk advEkSk) advForgedBobCt advForgedBobKeys) 29 ∧
    (∀ {k}, IsHandshakeBlock advForgedBobKeys k → k.AttackerKnows trSPKB) ∧ evIdx trSPKB isAliceDoneAny = [] :=
  forgedPreKey_bob_core (compSpkTr_reach (idx := 13) t4_reach t4_facts.2.2.2.2.1) rfl rfl
    (fun hle h4 => ak_agree (ak_net (at?_mono h4 t4_ikA_at)) (ak_net (at?_mono hle (append2_snd_at _ _ _ rfl))))

private def trBrokenDHB_pre : ExecTrace := forgedPreKeyPrefix (invertTr (breakDHTr advSetup) advIkA) advIkA advIkB advSpkB advPqskB
def trBrokenDHB : ExecTrace := forgedBobStartTr trBrokenDHB_pre "bob" "alice" advIkA advIkB advSpkB advPqskB

theorem witBrokenDHB_bundle :
    PqWit trBrokenDHB [(22, .BrokenDH)] ∧
    trBrokenDHB.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk advIkB) (dhPk advIkA)
      (dhPk advSpkB) (kemPk advPqskB) none (dhPk advEkSk) advForgedBobCt advForgedBobKeys) 29 ∧
    (∀ {k}, IsHandshakeBlock advForgedBobKeys k → k.AttackerKnows trBrokenDHB) ∧ evIdx trBrokenDHB isAliceDoneAny = [] :=
  forgedPreKey_bob_core (invertDH_reach_sk (pkIdx := 2) (breakDHTr_reach t4_reach)
      (someEventB_of_at? (Trace.at?_append _ _) rfl) (at?_mono (Trace.append_le _ _) t4_ikA_at)) rfl rfl
    (fun hle h4 => ak_agree_direct (ak_net (at?_mono h4 t4_facts.2.2.2.2.2.1)) (ak_net (at?_mono hle (append2_snd_at _ _ _ rfl))))

/-! ### Full-Session Helper, `trAlias`, and Split-Compromise `trR2` -/

private def fullSessionTr (base : ExecTrace) (peer : Participant) : ExecTrace :=
  let tA := aliceTr base "alice" peer ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB)
  let o := aliceOut base ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB)
  let dhsA := rnd (base.length + 2) 32
  let stA0 := aliceSt peer o dhsA
  let m0 := rnd tA.length 32
  let coins0 := rnd (tA.length + 1) 32
  let key0 := (Spqr.spqrSend stA0.spqr coins0).2.1
  let pqm0 := (Spqr.spqrSend stA0.spqr coins0).2.2
  let tE := encTr tA "alice" (base.length + 8) stA0 key0
  bobFinishTr tE "bob" "alice" ikB spkB pqskB none (dhPk ikA) o.ek o.ct o.keys stA0 dhsA m0 coins0 key0 pqm0

private theorem evIdx_fullSessionTr (base : ExecTrace) (peer : Participant) (p : PQXDHEvent → Bool)
    (ha : ∀ ikA' ikB' spk' pq' opk' ek' ct' ks',
      p (.AliceDone "alice" peer ikA' ikB' spk' pq' opk' ek' ct' ks') = false := by intros; rfl)
    (hb : ∀ ikB' ikA' spk' pq' opk' ek' ct' ks',
      p (.BobDone "bob" "alice" ikB' ikA' spk' pq' opk' ek' ct' ks') = false := by intros; rfl) :
    evIdx (fullSessionTr base peer) p = evIdx base p := by
  dsimp only [fullSessionTr]; rw [evIdx_bobFinishTr (opkPk := none) hb (fun _ h => nomatch h)]
  change evIdxOf PQXDHEvent _ _ = _; rw [evIdxOf_encTr_pq]; dsimp only [aliceTr]
  exact evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ ha

private theorem fullSession_core {base : ExecTrace} (peer : Participant) {regB : Nat} {honest : Bool}
    (hr : base.Reachable reachability) (h4 : t4 ≤ base)
    (hregB : base.at? regB = some (EvP (.IdentityRegistered peer (dhPk ikB) (Signature.vk ikB) honest))) :
    let o := aliceOut base ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB)
    let tr := fullSessionTr base peer
    tr.Reachable reachability ∧
    tr.EventLoggedAt (PQXDHEvent.AliceDone "alice" peer (dhPk ikA) (dhPk ikB) (dhPk spkB)
      (kemPk pqskB) none o.ek o.ct o.keys) (base.length + 5) ∧
    tr.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none o.ek o.ct o.keys) (base.length + 18) ∧
    base ≤ tr ∧ tr.length = base.length + 25 ∧
    evIdx tr isCompromise = evIdx base isCompromise ∧ trEvIdx tr isAnyTRExposure = trEvIdx base isAnyTRExposure ∧
    tr.at? (base.length + 3) = some (NetE o.ek) ∧ tr.at? (base.length + 4) = some (NetE o.ct) := by
  obtain ⟨ha1, ha4, _, hb9, hs13, hs14, hs15, hp19, hp20, hp21⟩ := t4_facts
  let tA := aliceTr base "alice" peer ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB)
  let o := aliceOut base ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB)
  let dhsA := rnd (base.length + 2) 32
  let stA0 := aliceSt peer o dhsA
  let m0 := rnd tA.length 32
  let coins0 := rnd (tA.length + 1) 32
  let key0 := (Spqr.spqrSend stA0.spqr coins0).2.1
  let pqm0 := (Spqr.spqrSend stA0.spqr coins0).2.2
  let tE := encTr tA "alice" (base.length + 8) stA0 key0
  have rA : tA.Reachable reachability := reach_of_runs (Runs.aliceStart (idH := 4) (regB := regB) (h := bh1)
    (honest := honest) (at?_mono h4 ha4) hregB (at?_mono h4 hs14) (at?_mono h4 hs15) (at?_mono h4 hp20)
    (at?_mono h4 hp21) (Signature.verify_sign _ _ _) (Signature.verify_sign _ _ _) rfl (x25519LowOrder_dhPk spkB))
    (aliceStart_reachable hr)
  have af := aliceTrOpt_facts base "alice" peer ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) none
  have rE : tE.Reachable reachability := reach_of_runs (Runs.messageEncrypt (tr := tA) (stH := base.length + 8)
    (pqH := tA.length + 2) (st := stA0) (pq := key0) af.2.2.2 (show (0 : UInt32) ≠ u32Max by decide)
    (encTr_pq_pre tA stA0 key0 rfl rfl))
    (messageEncrypt_reachable rA (by dsimp only [tA, aliceTr, aliceTrOpt]; exact isCurrentSnapshot_append_self _ _ _ (by dy_trace_simp)))
  have hAE : tA ≤ tE := encTr_le _ _ _ _ _
  have h4E : t4 ≤ tE := Trace.le_trans _ _ _ h4 (Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _) hAE)
  have rB := bobFinish_reach (opkSk := none) (kh := kh1) (regA := 1) (honest := true)
    (mh := { ek := base.length + 3, ct := base.length + 4, msg := tA.length + 6 }) (pqIdx := tA.length + 2) rE
    (at?_mono h4E hb9) (at?_mono h4E hs13) (at?_mono h4E hp19) trivial ⟨_, at?_mono h4E ha1⟩
    (at?_mono hAE af.1) (at?_mono hAE af.2.1) (isCanonicalKey_dhPk _)
    (bobAgreement_honest ikA (rnd base.length 32) ikB spkB pqskB (rnd (base.length + 1) 32))
    (encTr_msg_at tA "alice" (base.length + 8) stA0 coins0 key0 m0 rfl rfl rfl) rfl rfl rfl rfl rfl
    (spqrRecv_init_agree o.keys.pqr coins0 pqm0 .b2a (bytesToLiteral_spqrSendMsg _ _))
    (at?_mono (by dy_le) (encTr_pq_at tA "alice" (base.length + 8) stA0 key0 key0 rfl rfl))
    (by show (kdfCk (createChain o.keys.rk (dhPk spkB) dhsA).2).2 =
          (kdfCk (createChain o.keys.rk (dhPk dhsA) spkB).2).2; rw [createChain_comm o.keys.rk dhsA spkB])
  have hAtr : tA ≤ fullSessionTr base peer := Trace.le_trans _ _ _ hAE (by dsimp only [fullSessionTr, bobFinishTr]; dy_le)
  refine ⟨rB, eventLoggedAt_mono hAtr af.2.2.1, bobFinish_bobDone (by dsimp only [tE, encTr]; dy_trace_simp),
    Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _) hAtr, by dsimp only [fullSessionTr, bobFinishTr]; dy_trace_simp,
    evIdx_fullSessionTr base peer isCompromise,
    ?_, at?_mono hAtr af.1, at?_mono hAtr af.2.1⟩
  dsimp only [fullSessionTr]; rw [trEvIdx_bobFinishTr, trEvIdx_encTr]; exact trEvIdx_aliceTrOpt _ _ _ _ _ _ _ _

private def trAlias1 : ExecTrace := compIkTr t4 "bob" ikB
def trAlias2 : ExecTrace := regCorruptTr trAlias1 "carol" ikB
abbrev trAlias_out : AliceHandshakeOut := aliceOut trAlias2 ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB)
abbrev trAlias_keys : HandshakeKeys := trAlias_out.keys
def trAlias : ExecTrace := fullSessionTr trAlias2 "carol"

theorem witAlias_bundle :
    PqWit trAlias [(22, .CompromisedIK "bob" (dhPk ikB)), (25, .CompromisedIK "carol" (dhPk ikB))] ∧
    trAlias.EventLoggedAt (PQXDHEvent.AliceDone "alice" "carol" (dhPk ikA) (dhPk ikB) (dhPk spkB)
      (kemPk pqskB) none trAlias_out.ek trAlias_out.ct trAlias_keys) 31 ∧
    trAlias.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none trAlias_out.ek trAlias_out.ct trAlias_keys) 44 := by
  have r1 := compIkTr_reach (idx := 9) t4_reach t4_facts.2.2.2.1
  have hunreg : (!PQXDH.isRegisteredB trAlias1 "carol") = true := by
    unfold PQXDH.isRegisteredB; rw [someEventB_of_evIdxOf_nil]; rfl
    dsimp only [trAlias1, compIkTr]; dy_ev_peel; rw [t4_eq]; dsimp only [genPQPrekeyTr]; dy_ev_peel
    rw [t3_eq]; dsimp only [genSignedPrekeyTr]; dy_ev_peel; rw [t2_eq]; dsimp only [registerIdentityTr]; dy_ev_peel
    rw [t1_eq]; dsimp only [registerIdentityTr]; dy_ev_peel; exact evIdxOf_nil PQXDHEvent _
  have hl1 : trAlias1.length = 24 := by dsimp only [trAlias1, compIkTr]; simp only [dylean_trace_simps, t4_length]
  have hl2 : trAlias2.length = 26 := by dsimp only [trAlias2, regCorruptTr]; simp only [dylean_trace_simps, hl1]
  have r2 : trAlias2.Reachable reachability :=
    regCorruptTr_reach (skIdx := 23) r1 hunreg (append2_snd_at _ _ _ (by rw [t4_length]))
  have hf := fullSession_core (base := trAlias2) "carol" (regB := 24) (honest := false) r2
    (by dsimp only [trAlias2, regCorruptTr, trAlias1, compIkTr]; dy_le)
    (at?_mono (Trace.append_le _ _) (at?_append_at _ _ hl1))
  refine ⟨⟨hf.1, ?_, fun x hx => ?_, ?_⟩,
    eventLoggedAt_idx_eq hf.2.1 (by rw [hl2]), eventLoggedAt_idx_eq hf.2.2.1 (by rw [hl2])⟩
  · dsimp only [trAlias]; rw [hf.2.2.2.2.2.1]; change evIdxOf PQXDHEvent _ _ = _; dsimp only [trAlias2, regCorruptTr]
    rw [evIdxOf_append_ev, show isCompromise (.CompromisedIK "carol" (dhPk ikB)) = true from rfl]; dy_ev_peel
    rw [show evIdxOf PQXDHEvent trAlias1 isCompromise = [22] from
      (evIdx_append_ev_net _ _ _ _ rfl).trans (by rw [evIdx_t4_comp, t4_length]; rfl)]
    simp only [dylean_trace_simps, hl1]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact eventLoggedAt_mono (Trace.le_trans _ _ _ (by dsimp only [trAlias2, regCorruptTr]; dy_le) hf.2.2.2.1)
        (append2_ev_at _ _ _ t4_length)
    · exact eventLoggedAt_mono hf.2.2.2.1 (eventLoggedAt_of_at? (append2_snd_at _ _ _ (by rw [hl1])))
  · dsimp only [trAlias]; rw [hf.2.2.2.2.2.2.1]; change evIdxOf TREvent _ _ = _
    dsimp only [trAlias2, regCorruptTr, trAlias1, compIkTr]; dy_ev_peel; exact trEvIdx_t4

theorem trAlias_no_aliceDone_bob (ikA' ikB' spk' pqpk' : Bytes) (opk' : Option Bytes)
    (ek' ct' : Bytes) (keys' : HandshakeKeys) :
    ¬ trAlias.EventLogged (PQXDHEvent.AliceDone "alice" "bob" ikA' ikB' spk' pqpk' opk' ek' ct' keys') :=
  not_logged (p := fun | .AliceDone "alice" "bob" .. => true | _ => false) (by
    rw [show trAlias = fullSessionTr trAlias2 "carol" from rfl,
      evIdx_fullSessionTr trAlias2 "carol" (fun | .AliceDone "alice" "bob" .. => true | _ => false)]
    change evIdxOf PQXDHEvent _ _ = _; dsimp only [trAlias2, regCorruptTr, trAlias1, compIkTr]; dy_ev_peel
    exact evIdx_t4_false _) rfl

@[expose] def trR2_base : ExecTrace := compIkTr t4 "bob" ikB
abbrev trR2_out : AliceHandshakeOut := aliceOut trR2_base ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB)
abbrev trR2_keys : HandshakeKeys := trR2_out.keys
def trR2 : ExecTrace := compPqTr (compSpkTr (fullSessionTr trR2_base "bob") "bob" spkB) "bob" pqskB

theorem witR2_bundle :
    PqWit trR2 [(22, .CompromisedIK "bob" (dhPk ikB)), (49, .CompromisedSPK "bob" (dhPk spkB)),
      (51, .CompromisedPQSPK "bob" (kemPk pqskB))] ∧
    trR2.EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA) (dhPk spkB)
      (kemPk pqskB) none trR2_out.ek trR2_out.ct trR2_keys) 42 ∧
    ∀ {k}, IsHandshakeBlock trR2_keys k → k.AttackerKnows trR2 := by
  have h4_b : t4 ≤ trR2_base := by dsimp only [trR2_base, compIkTr]; dy_le
  have hlb : trR2_base.length = 24 := by dsimp only [trR2_base, compIkTr]; simp only [dylean_trace_simps, t4_length]
  have r1 : trR2_base.Reachable reachability := compIkTr_reach (idx := 9) t4_reach t4_facts.2.2.2.1
  have hf := fullSession_core (base := trR2_base) "bob" (regB := 6) (honest := true) r1 h4_b (at?_mono h4_b t4_facts.2.2.1)
  have hl4 : (fullSessionTr trR2_base "bob").length = 49 := by rw [hf.2.2.2.2.1, hlb]
  have h4_4 : t4 ≤ fullSessionTr trR2_base "bob" := Trace.le_trans _ _ _ h4_b hf.2.2.2.1
  have r6 := compPqTr_reach (idx := 19) (compSpkTr_reach (idx := 13) hf.1 (at?_mono h4_4 t4_facts.2.2.2.2.1))
    (at?_mono (le_append2 h4_4 _ _) t4_facts.2.2.2.2.2.2.2.1)
  have h4_tr : fullSessionTr trR2_base "bob" ≤ trR2 := by dsimp only [trR2, compPqTr, compSpkTr]; dy_le
  refine ⟨⟨r6, ?_, fun x hx => ?_, ?_⟩, eventLoggedAt_mono h4_tr (eventLoggedAt_idx_eq hf.2.2.1 (by rw [hlb])),
    fun hk => ak_aliceAgreement_block_of_responderSecrets (opkSk := none)
      (ak_net (at?_mono (Trace.le_trans _ _ _ h4_4 h4_tr) t4_ikA_at)) (ak_net (at?_mono h4_tr hf.2.2.2.2.2.2.2.1))
      (ak_net (at?_mono (Trace.le_trans _ _ _ hf.2.2.2.1 h4_tr) (append2_snd_at _ _ _ rfl)))
      (ak_net (at?_mono (by dsimp only [trR2, compPqTr]; dy_le) (append2_snd_at _ _ _ rfl)))
      (ak_net (append2_snd_at _ _ _ rfl)) trivial (ak_net (at?_mono h4_tr hf.2.2.2.2.2.2.2.2)) hk⟩
  · dsimp only [trR2, compPqTr, compSpkTr]
    rw [evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_ev_net _ _ _ _ rfl, hf.2.2.2.2.2.1]
    simp only [dylean_trace_simps, hl4]; dsimp only [trR2_base, compIkTr]
    rw [evIdx_append_ev_net _ _ _ _ rfl, evIdx_t4_comp, t4_length]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact eventLoggedAt_mono (Trace.le_trans _ _ _ hf.2.2.2.1 h4_tr) (append2_ev_at _ _ _ t4_length)
    · exact eventLoggedAt_mono (by dsimp only [trR2, compPqTr]; dy_le) (append2_ev_at _ _ _ hl4)
    · exact append2_ev_at _ _ _ (by dsimp only [compSpkTr]; simp only [dylean_trace_simps, hl4])
  · change evIdxOf TREvent _ _ = _; dsimp only [trR2, compPqTr, compSpkTr]; dy_ev_peel
    exact hf.2.2.2.2.2.2.1.trans (by change evIdxOf TREvent _ _ = _; dsimp only [trR2_base, compIkTr]; dy_ev_peel; exact trEvIdx_t4)

/-! ## Post-Exchange Compromise Witness Bundles on Honest Sessions -/

private def compPqOrKemTr (useKem : Bool) (b : ExecTrace) : ExecTrace :=
  if useKem then invertTr (breakKEMTr b) pqskB else compPqTr b "bob" pqskB

private theorem compPqOrKem_bundle (useKem : Bool) {b : ExecTrace} {n : Nat}
    (hr : b.Reachable reachability) (h4 : t4 ≤ b) (hlen : b.length = n) :
    let tr := compPqOrKemTr useKem b
    let evLast : PQXDHEvent := if useKem then .BrokenKEM else .CompromisedPQSPK "bob" (kemPk pqskB)
    b ≤ tr ∧ tr.Reachable reachability ∧ evIdx tr isCompromise = evIdx b isCompromise ++ [n] ∧
    tr.EventLoggedAt evLast n ∧ trEvIdx tr isAnyTRExposure = trEvIdx b isAnyTRExposure ∧ pqskB.AttackerKnows tr := by
  obtain ⟨_, _, _, _, _, _, _, hp19, hp20, _⟩ := t4_facts
  cases useKem <;>
    refine ⟨by simp only [compPqOrKemTr, Bool.false_eq_true, ↓reduceIte, compPqTr, invertTr, breakKEMTr]; dy_le,
      ?_,
      by simp only [compPqOrKemTr, Bool.false_eq_true, ↓reduceIte, compPqTr, invertTr, breakKEMTr]
         rw [evIdx_append_ev_net _ _ _ _ rfl, hlen],
      append2_ev_at _ _ _ hlen,
      by change evIdxOf TREvent _ _ = _
         simp only [compPqOrKemTr, Bool.false_eq_true, ↓reduceIte, compPqTr, invertTr, breakKEMTr]; dy_ev_peel; rfl,
      ak_net (append2_snd_at _ _ _ rfl)⟩
  · exact compPqTr_reach (idx := 19) hr (at?_mono h4 hp19)
  · exact invertKEM_reach_sk (pkIdx := 20) (breakKEMTr_reach hr)
      (someEventB_of_at? (Trace.at?_append _ _) rfl) (at?_mono (Trace.append_le _ _) (at?_mono h4 hp20))

private def respCompTr (useKem : Bool) (base : ExecTrace) : ExecTrace :=
  compPqOrKemTr useKem (compSpkTr (compIkTr base "bob" ikB) "bob" spkB)

private theorem respComp_bundle (useKem : Bool) {base : ExecTrace} {ek e : Bytes} {opkSk : Option Bytes}
    {n : Nat} {cs : List (Nat × PQXDHEvent)} (hr : base.Reachable reachability) (h4 : t4 ≤ base)
    (hlen : base.length = n) (hcomp : evIdx base isCompromise = cs.map Prod.fst)
    (hlog : ∀ x ∈ cs, base.EventLoggedAt x.2 x.1) (htr : trEvIdx base isAnyTRExposure = [])
    (hek : (dhPk ek).AttackerKnows base) (hct : (kemEncap (kemPk pqskB) e).1.AttackerKnows base)
    (hopk : match opkSk with | none => True | some sk => sk.AttackerKnows base) :
    let tr := respCompTr useKem base
    let evLast : PQXDHEvent := if useKem then .BrokenKEM else .CompromisedPQSPK "bob" (kemPk pqskB)
    base ≤ tr ∧ PqWit tr (cs ++ [(n, .CompromisedIK "bob" (dhPk ikB)), (n + 2, .CompromisedSPK "bob" (dhPk spkB)), (n + 4, evLast)]) ∧
    ∀ {k}, IsHandshakeBlock (aliceAgreement ikA ek (dhPk ikB) (dhPk spkB) (kemPk pqskB) (opkSk.map dhPk) e).2 k →
      k.AttackerKnows tr := by
  obtain ⟨_, _, _, hb9, hs13, _, _, _, _, _⟩ := t4_facts
  let b1 := compIkTr base "bob" ikB
  let b2 := compSpkTr b1 "bob" spkB
  have r2 := compSpkTr_reach (idx := 13) (compIkTr_reach (idx := 9) hr (at?_mono h4 hb9)) (at?_mono (le_append2 h4 _ _) hs13)
  have hle12 : base ≤ b2 := by dsimp only [b2, b1, compSpkTr, compIkTr]; dy_le
  have hl2 : b2.length = n + 4 := by dsimp only [b2, b1, compSpkTr, compIkTr]; simp only [dylean_trace_simps, hlen]
  have hpq := compPqOrKem_bundle useKem r2 (Trace.le_trans _ _ _ h4 hle12) hl2
  have hle : base ≤ respCompTr useKem base := Trace.le_trans _ _ _ hle12 hpq.1
  have h1_tr : b1 ≤ respCompTr useKem base := Trace.le_trans _ _ _ (by dsimp only [b2, compSpkTr]; dy_le) hpq.1
  refine ⟨hle, ⟨hpq.2.1, ?_, fun x hx => ?_, ?_⟩, fun hk =>
    ak_aliceAgreement_block_of_responderSecrets (opkSk := opkSk)
      (ak_net (at?_mono (Trace.le_trans _ _ _ h4 hle) t4_ikA_at)) (Bytes.AttackerKnows_le _ _ _ hle hek)
      (ak_net (at?_mono h1_tr (append2_snd_at _ _ _ rfl))) (ak_net (at?_mono hpq.1 (append2_snd_at _ _ _ rfl)))
      hpq.2.2.2.2.2 (by cases opkSk with | none => trivial | some _ => exact Bytes.AttackerKnows_le _ _ _ hle hopk)
      (Bytes.AttackerKnows_le _ _ _ hle hct) hk⟩
  · change evIdx (compPqOrKemTr useKem b2) isCompromise = _; rw [hpq.2.2.1]; dsimp only [b2, b1, compSpkTr, compIkTr]
    rw [evIdx_append_ev_net _ _ _ _ rfl, evIdx_append_ev_net _ _ _ _ rfl, hcomp]
    simp only [dylean_trace_simps, hlen, List.map_append, List.map_cons, List.map_nil, List.append_assoc]; rfl
  · rcases List.mem_append.mp hx with h | h
    · exact eventLoggedAt_mono hle (hlog x h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact eventLoggedAt_mono h1_tr (append2_ev_at _ _ _ hlen)
      · exact eventLoggedAt_mono hpq.1 (append2_ev_at _ _ _ (by dsimp only [b1, compIkTr]; simp only [dylean_trace_simps, hlen]))
      · exact hpq.2.2.2.1
  · change trEvIdx (compPqOrKemTr useKem b2) isAnyTRExposure = []; rw [hpq.2.2.2.2.1]
    change evIdxOf TREvent _ _ = _; dsimp only [b2, b1, compSpkTr, compIkTr]; dy_ev_peel; exact htr

private theorem breakDHComp_bundle (useKem : Bool) {base : ExecTrace} {s1 s2 : Bytes}
    {pk1 pk2 n : Nat} (hr : base.Reachable reachability) (h4 : t4 ≤ base) (hlen : base.length = n)
    (hp1 : base.at? pk1 = some (NetE (dhPk s1))) (hp2 : base.at? pk2 = some (NetE (dhPk s2)))
    (hcomp : evIdx base isCompromise = []) (htr : trEvIdx base isAnyTRExposure = []) :
    let tr := compPqOrKemTr useKem (invertTr (invertTr (breakDHTr base) s1) s2)
    let evLast : PQXDHEvent := if useKem then .BrokenKEM else .CompromisedPQSPK "bob" (kemPk pqskB)
    base ≤ tr ∧ PqWit tr [(n, .BrokenDH), (n + 3, evLast)] ∧
    s1.AttackerKnows tr ∧ s2.AttackerKnows tr ∧ pqskB.AttackerKnows tr := by
  let b := invertTr (invertTr (breakDHTr base) s1) s2
  have rdh : b.Reachable reachability := invertDH_reach_sk (pkIdx := pk2)
    (invertDH_reach_sk (pkIdx := pk1) (breakDHTr_reach hr) (someEventB_of_at? (Trace.at?_append _ _) rfl)
      (at?_mono (Trace.append_le _ _) hp1))
    (someEventB_of_at? (at?_mono (Trace.append_le _ _) (Trace.at?_append _ _)) rfl) (at?_mono (by dy_le) hp2)
  have hle_b : base ≤ b := by dsimp only [b, invertTr, breakDHTr]; dy_le
  have hlb : b.length = n + 3 := by dsimp only [b, invertTr, breakDHTr]; simp only [dylean_trace_simps, hlen]
  have hpq := compPqOrKem_bundle useKem rdh (Trace.le_trans _ _ _ h4 hle_b) hlb
  refine ⟨Trace.le_trans _ _ _ hle_b hpq.1, ⟨hpq.2.1, ?_, fun x hx => ?_, ?_⟩,
    ak_net (at?_mono (Trace.le_trans _ _ _ (Trace.append_le _ _) hpq.1) (append2_snd_at _ _ _ rfl)),
    ak_net (at?_mono hpq.1 (at?_append_at _ _ rfl)), hpq.2.2.2.2.2⟩
  · rw [hpq.2.2.1]; dsimp only [b, invertTr, breakDHTr]
    rw [show evIdx (((base.append (EvP .BrokenDH)).append (NetE s1)).append (NetE s2)) isCompromise =
        evIdx ((base.append (EvP .BrokenDH)).append (NetE s1)) isCompromise from evIdxOf_append_non _ _ _ rfl,
      evIdx_append_ev_net _ _ _ _ rfl, hcomp, hlen]; rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact eventLoggedAt_mono (Trace.le_trans _ _ _ (by dsimp only [b, invertTr]; dy_le) hpq.1) (append1_ev_at _ _ hlen)
    · exact hpq.2.2.2.1
  · rw [hpq.2.2.2.2.1]; change evIdxOf TREvent _ _ = _; dsimp only [b, invertTr, breakDHTr]; dy_ev_peel; exact htr

def trThm7Case1 (useKem : Bool) : ExecTrace := respCompTr useKem t5
theorem witT7C1 (useKem : Bool) :
    PqWit (trThm7Case1 useKem) [(31, .CompromisedIK "bob" (dhPk ikB)), (33, .CompromisedSPK "bob" (dhPk spkB)),
      (35, if useKem then .BrokenKEM else .CompromisedPQSPK "bob" (kemPk pqskB))] ∧
    (trThm7Case1 useKem).EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB)
      (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 27 ∧
    ∀ {k}, IsHandshakeBlock keys1 k → k.AttackerKnows (trThm7Case1 useKem) :=
  let b := respComp_bundle useKem (opkSk := none) (cs := []) t5_reach t4_le_t5 t5_length
    evIdx_t5_comp (fun _ h => nomatch h) trEvIdx_t5 (ak_net t5_ek_at) (ak_net t5_ct_at) trivial
  ⟨b.2.1, eventLoggedAt_mono b.1 t5_aliceDone_at, b.2.2⟩

def trThm7Case3 (useKem : Bool) : ExecTrace := compPqOrKemTr useKem (invertTr (invertTr (breakDHTr t5) ikB) spkB)
theorem witT7C3 (useKem : Bool) :
    PqWit (trThm7Case3 useKem) [(31, .BrokenDH),
      (34, if useKem then .BrokenKEM else .CompromisedPQSPK "bob" (kemPk pqskB))] ∧
    (trThm7Case3 useKem).EventLoggedAt (PQXDHEvent.AliceDone "alice" "bob" (dhPk ikA) (dhPk ikB)
      (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 27 ∧
    ∀ {k}, IsHandshakeBlock keys1 k → k.AttackerKnows (trThm7Case3 useKem) :=
  let b := breakDHComp_bundle useKem (pk1 := 7) (pk2 := 14) t5_reach t4_le_t5 t5_length
    (at?_mono t4_le_t5 t4_ikB_at) (at?_mono t4_le_t5 t4_facts.2.2.2.2.2.1) evIdx_t5_comp trEvIdx_t5
  ⟨b.2.1, eventLoggedAt_mono b.1 t5_aliceDone_at, fun hk =>
    ak_aliceAgreement_block_of_responderSecrets (opkSk := none) (ak_net (at?_mono (Trace.le_trans _ _ _ t4_le_t5 b.1) t4_ikA_at))
      (ak_net (at?_mono b.1 t5_ek_at)) b.2.2.1 b.2.2.2.1 b.2.2.2.2 trivial (ak_net (at?_mono b.1 t5_ct_at)) hk⟩

def trThm9Case23 (useKem : Bool) : ExecTrace := respCompTr useKem t8
theorem witT9C23 (useKem : Bool) :
    PqWit (trThm9Case23 useKem) [(54, .CompromisedIK "bob" (dhPk ikB)), (56, .CompromisedSPK "bob" (dhPk spkB)),
      (58, if useKem then .BrokenKEM else .CompromisedPQSPK "bob" (kemPk pqskB))] ∧
    (trThm9Case23 useKem).EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA)
      (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 47 ∧
    ∀ {k}, IsHandshakeBlock keys1 k → k.AttackerKnows (trThm9Case23 useKem) :=
  let b := respComp_bundle useKem (opkSk := none) (cs := []) t8_reach t4_le_t8 t8_length evIdx_t8_comp
    (fun _ h => nomatch h) trEvIdx_t8 (ak_net (at?_mono wTr_le_facts.1 t5_ek_at)) (ak_net (at?_mono wTr_le_facts.1 t5_ct_at)) trivial
  ⟨b.2.1, eventLoggedAt_mono b.1 t8_bobDone_at, b.2.2⟩

def trThm9Case56 (useKem : Bool) : ExecTrace := compPqOrKemTr useKem (invertTr (invertTr (breakDHTr t8) ikA) (rnd 22 32))
theorem witT9C56 (useKem : Bool) :
    PqWit (trThm9Case56 useKem) [(54, .BrokenDH),
      (57, if useKem then .BrokenKEM else .CompromisedPQSPK "bob" (kemPk pqskB))] ∧
    (trThm9Case56 useKem).EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA)
      (dhPk spkB) (kemPk pqskB) none o1.ek o1.ct keys1) 47 ∧
    ∀ {k}, IsHandshakeBlock keys1 k → k.AttackerKnows (trThm9Case56 useKem) :=
  let b := breakDHComp_bundle useKem (pk1 := 2) (pk2 := 25) t8_reach t4_le_t8 t8_length
    (at?_mono t4_le_t8 t4_ikA_at) (at?_mono wTr_le_facts.1 (by simpa only [t4_length] using t5_ek_at)) evIdx_t8_comp trEvIdx_t8
  ⟨b.2.1, eventLoggedAt_mono b.1 t8_bobDone_at, fun hk =>
    ak_aliceAgreement_block_of_initiatorSecrets (opkSk := none) b.2.2.1 (by rw [t4_length]; exact b.2.2.2.1)
      (ak_net (at?_mono (Trace.le_trans _ _ _ t4_le_t8 b.1) t4_ikB_at))
      (ak_net (at?_mono (Trace.le_trans _ _ _ t4_le_t8 b.1) t4_facts.2.2.2.2.2.1))
      b.2.2.2.2 trivial (ak_net (at?_mono (Trace.le_trans _ _ _ wTr_le_facts.1 b.1) t5_ct_at)) hk⟩

private def t6Opk_comp : ExecTrace := compOpkTr t6Opk "bob" opkB
private def wTrOpk_comp : ExecTrace :=
  bobFinishTr t6Opk_comp "bob" "alice" ikB spkB pqskB (some (dhPk opkB)) (dhPk ikA) oOpk.ek oOpk.ct
    keysOpk stA0Opk dhsAOpk m0Opk coins0Opk key0Opk pqm0Opk
def trThm9Case23_opk (useKem : Bool) : ExecTrace := respCompTr useKem wTrOpk_comp

theorem witT9C23_opk (useKem : Bool) :
    PqWit (trThm9Case23_opk useKem) [(42, .CompromisedOPK "bob" (dhPk opkB)),
      (54, .CompromisedIK "bob" (dhPk ikB)), (56, .CompromisedSPK "bob" (dhPk spkB)),
      (58, if useKem then .BrokenKEM else .CompromisedPQSPK "bob" (kemPk pqskB))] ∧
    (trThm9Case23_opk useKem).EventLoggedAt (PQXDHEvent.BobDone "bob" "alice" (dhPk ikB) (dhPk ikA)
      (dhPk spkB) (kemPk pqskB) (some (dhPk opkB)) oOpk.ek oOpk.ct keysOpk) 47 ∧
    ∀ {k}, IsHandshakeBlock keysOpk k → k.AttackerKnows (trThm9Case23_opk useKem) := by
  obtain ⟨ha1, _, _, hb9, hs13, _, _, hp19, _, _⟩ := t4_facts
  have h4Opk_6 : t4Opk ≤ t6Opk := Trace.le_trans _ _ _ (aliceTrOpt_le _ _ _ _ _ _ _ _) (encTr_le _ _ _ _ _)
  have h4_6 : t4 ≤ t6Opk := Trace.le_trans _ _ _ (by dsimp only [t4Opk, genOneTimePrekeyTr]; dy_le) h4Opk_6
  have h6_6c : t6Opk ≤ t6Opk_comp := by dsimp only [t6Opk_comp, compOpkTr]; dy_le
  have h6c_w : t6Opk_comp ≤ wTrOpk_comp := by dsimp only [wTrOpk_comp, bobFinishTr]; dy_le
  have h4_6c : t4 ≤ t6Opk_comp := Trace.le_trans _ _ _ h4_6 h6_6c
  have hl6c : t6Opk_comp.length = 44 := by dsimp only [t6Opk_comp, compOpkTr]; simp only [dylean_trace_simps, t6Opk_length]
  have hnoOpk : ∀ p : PQXDHEvent → Bool,
      (∀ p' ik vk h, p (.IdentityRegistered p' ik vk h) = false) → (∀ p' pk, p (.SignedPrekeyPublished p' pk) = false) →
      (∀ p' pk, p (.PQPrekeyPublished p' pk) = false) → (∀ p' pk, p (.OneTimePrekeyPublished p' pk) = false) →
      (∀ a b ikA' ikB' spk' pq' opk' ek' ct' ks', p (.AliceDone a b ikA' ikB' spk' pq' opk' ek' ct' ks') = false) →
      evIdxOf PQXDHEvent t6Opk p = [] := fun p h1 h2 h3 h4' h5 => by
    dsimp only [t6Opk]; rw [evIdxOf_encTr_pq]; dsimp only [t5Opk, aliceTrOpk]
    rw [evIdxOf_aliceTrOpt_false _ _ _ _ _ _ _ _ _ (h5 _ _)]; dsimp only [t4Opk, genOneTimePrekeyTr]; dy_ev_peel
    rw [evIdxOf_append_ev_false _ _ _ (h4' _ _)]; dy_ev_peel; exact evIdx_t4_false _ h1 h2 h3
  have hopk24 : t4Opk.at? 24 = some (StP "bob" { kind := .oneTimePrekey, sk := opkB }) := by
    dsimp only [t4Opk, genOneTimePrekeyTr, opkB]; rw [t4_length]; dy_at [t4_length]
  have r6c := compOpkTr_reach (idx := 24) t6Opk_reach (at?_mono h4Opk_6 hopk24)
    (by unfold PQXDH.opkUsedB; rw [someEventB_of_evIdxOf_nil]; rfl
        exact hnoOpk _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl))
  have af := aliceTrOpt_facts t4Opk "alice" "bob" ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (some (dhPk opkB))
  have hek6 : t6Opk.at? 29 = some (NetE oOpk.ek) := at?_mono (encTr_le _ _ _ _ _) (at?_idx_eq af.1 (by rw [t4Opk_length]))
  have hct6 : t6Opk.at? 30 = some (NetE oOpk.ct) := at?_mono (encTr_le _ _ _ _ _) (at?_idx_eq af.2.1 (by rw [t4Opk_length]))
  have rwOpk := bobFinish_reach (opkSk := some opkB) (kh := khOpk) (regA := 1) (mh := mhOpk)
    (pqIdx := 37) (honest := true) r6c (at?_mono h4_6c hb9) (at?_mono h4_6c hs13) (at?_mono h4_6c hp19)
    (at?_mono h6_6c (at?_mono h4Opk_6 hopk24)) ⟨_, at?_mono h4_6c ha1⟩
    (at?_mono h6_6c hek6) (at?_mono h6_6c hct6) (isCanonicalKey_dhPk _)
    (bobAgreement_honest_opk ikA (rnd t4Opk.length 32) ikB spkB pqskB opkB (rnd (t4Opk.length + 1) 32))
    (at?_mono h6_6c (encTr_msg_at t5Opk "alice" 34 stA0Opk coins0Opk key0Opk m0Opk
      (by rw [t5Opk_length]) (by rw [t5Opk_length]) (by rw [t5Opk_length]; rfl)))
    rfl rfl rfl rfl rfl recv7Opk
    (at?_mono (le_append2 h6_6c _ _) (encTr_pq_at t5Opk "alice" 34 stA0Opk key0Opk key0Opk
      (by rw [t5Opk_length]; rfl) (by rw [t5Opk_length]))) seedB0Opk_eq
    (fun _ h => by
      cases h; unfold PQXDH.opkUsedB; rw [someEventB_of_evIdxOf_nil]; rfl
      dsimp only [t6Opk_comp, compOpkTr]; dy_ev_peel
      exact hnoOpk _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl))
  have hcompW : evIdx wTrOpk_comp isCompromise = [42] := by
    dsimp only [wTrOpk_comp]; rw [evIdx_bobFinishTr (opkPk := some (dhPk opkB)) (p := isCompromise)]
    dsimp only [t6Opk_comp, compOpkTr]; rw [evIdx_append_ev_net _ _ _ _ rfl, t6Opk_length]
    rw [show evIdx t6Opk isCompromise = [] from
      hnoOpk _ (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl)]; rfl
  have htrW : trEvIdx wTrOpk_comp isAnyTRExposure = [] := by
    dsimp only [wTrOpk_comp]; rw [trEvIdx_bobFinishTr]; change evIdxOf TREvent _ _ = _
    dsimp only [t6Opk_comp, compOpkTr]; dy_ev_peel; dsimp only [t6Opk]
    rw [show evIdxOf TREvent (encTr _ _ _ _ _) _ = trEvIdx t5Opk isAnyTRExposure from trEvIdx_encTr _ _ _ _ _]
    dsimp only [t5Opk, aliceTrOpk]; rw [trEvIdx_aliceTrOpt]
    change evIdxOf TREvent _ _ = _; dsimp only [t4Opk, genOneTimePrekeyTr]; dy_ev_peel; exact trEvIdx_t4
  have b := respComp_bundle useKem (opkSk := some opkB) (n := 54) (cs := [(42, .CompromisedOPK "bob" (dhPk opkB))])
    rwOpk (Trace.le_trans _ _ _ h4_6c h6c_w)
    (by dsimp only [wTrOpk_comp, bobFinishTr, compOpkTr]; simp only [dylean_trace_simps, t6Opk_length])
    hcompW (fun x hx => by rw [List.mem_singleton.mp hx]; exact eventLoggedAt_mono h6c_w (append2_ev_at _ _ _ t6Opk_length))
    htrW (ak_net (at?_mono (Trace.le_trans _ _ _ h6_6c h6c_w) hek6))
    (ak_net (at?_mono (Trace.le_trans _ _ _ h6_6c h6c_w) hct6))
    (ak_net (at?_mono h6c_w (append2_snd_at _ _ _ (by rw [t6Opk_length]))))
  exact ⟨b.2.1, eventLoggedAt_mono b.1 (bobFinish_bobDone (by show t6Opk_comp.length + 3 = 47; rw [hl6c])), b.2.2⟩

end Symbolic.Proofs.Tests.Shared.Composed.Adversary
