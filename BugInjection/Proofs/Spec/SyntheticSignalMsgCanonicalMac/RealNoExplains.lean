/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.Defs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealHelpers -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEval -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticRecvCommon.StepPin7003Kit
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PeelAgreeKit
import DY.Trace.BaseAttackerKnowledge
import DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Bytes.AttackerKnowledge
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.DiffieHellman
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.EquationalTheory.Sign
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.TermAlgebra
import Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.PubClosure
import BugInjection.Proofs.Spec.Common443.CliEventBridge
import BugInjection.Proofs.Spec.Common443.CompRTag
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Gamma7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003B
import BugInjection.Proofs.Spec.SyntheticRecvCommon.TraceState7003

/-!
# Whole-Trace Symbolic `Explains` Refutation (`not_explains_real`) for `SignalMsgCanonicalMacCli`
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealNoExplains

open CryptoProofLib.Refinement (ExternInterpretation)
open DY DY.Comparse
open scoped DY.Libsignal.Composed
open DY.Literal DY.Concat DY.DiffieHellman DY.KdfExtract DY.SymEnc DY.Trunc
open DY.X25519 DY.PQKem DY.Signature DY.Spqr DY.TrWire
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH (PQXDHState PQXDHEvent agree pqxdhIkm pqxdhKdf)
open DY.Libsignal.PQXDH.Refinement (parsePreKeyWire)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState TREvent chainKeyAt computeMac consumeMessageKey createChain
   findRecvChain kdfCk parseTrSignalMsg trMsgKeys)
open DY.Libsignal.Composed (ComposedEvent)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds BytesMatchEntry Explains Ghost GhostWF MatchesEventsAt
   OpaqueSymbolSemantics PreKeyBundleLayoutMatches ProtocolSetup ReadsFaithfully
   RunMatches Step StepsWF VisEntry bobDoneBaseKeys bobOpkPk bobVis
   encSendEntry gamma getMessageSentAt_attackerKnows pendingPreKey pubBytes randTerm received
   rngEntry runSteps runWrapped setupTrace slice stepView)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open Symbolic.BugInjection (cliCompShape)
open Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli (setup)
open Symbolic.Swarm.CREF (b1_NetE b1_RndE b1_StE b1_EvE b1_setupTr1 b1_setupTr2 b1_setupTr3 b1_setupTr4)
open Symbolic.Proofs.Swarm.UA.XlateSteps (invisible_eq_network network_preCond stepIn_next)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (EvC EvP EvT NetE RndE Runs StP StT aliceOut aliceSt aliceTr aliceTrOpt encMsg ratchetState rnd)
open Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.TermAlgebra
  (concat_inj dhPk_inj kdfExtract_inj kemDecap_eq_some_iff x25519Key_dhPk)
open Symbolic.Proofs.Tests.Model.ExplanationTightness.F3.PubClosure
  (baseAttackerKnows_append_cEv baseAttackerKnows_append_ev baseAttackerKnows_append_net
   baseAttackerKnows_append_rnd baseAttackerKnows_append_trEv rndTerm rndTerm_inj)
open Symbolic.BugInjection.Proofs.Common443.CliEventBridge (runMatches_filter_send_send)
open Symbolic.BugInjection.Proofs.Common443.CompRTag (sha256With_length)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0Guard (sha256CompressFast)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.Swarm.COMPOSED.CompTrace (baseAttackerKnows_append_pqSt baseAttackerKnows_append_trSt)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_kemEncap_fst_real gamma_concat gamma_dhPk_real gamma_hmac_real
   gamma_trunc8 hmacSha256Fast interp_x25519Pub_real)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CompI7003 (compPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Gamma7003
  (preKeyWire_msg_inj_7003 runSteps_invisible_at?_nonNet runSteps_invisible_at?_pqxdhState
   runSteps_invisible_at?_trState runSteps_invisible_bobDoneBaseKeys runSteps_invisible_getEventAt_comp
   runSteps_invisible_getEventAt_pqxdh)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003
  (append_inj_of_right_len drs_outs_of_stepView_send encTrCl getMessageSentAt_of_at?_net
   ghostWF_append if_neg' if_pos' kyberKey_inj length_append_eq
   matchesEventsAt_run_exit0_inv messageEncrypt_pin_aux setupTr4_bobDone_nil
   setupTr4_compEvent_none setupTr4_pqxdhEvent_eq setupTr4_trState_none stepsWF_append)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003B
  (aliceTr_bobDone_eq aliceTr_pqxdhState_eq bobTr0 encTrCl_bobDone_eq encTrCl_pqxdhEvent_eq
   encTrCl_pqxdhState_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceState7003
  (NoSkippedKeys aliceTr_compEvent_eq aliceTr_pqxdhEvent_eq aliceTr_trState_eq bobTr0_trState_eq
   encTrCl_trState_eq noSkippedKeys_aliceTr noSkippedKeys_bobTr0 noSkippedKeys_encTrCl
   noSkippedKeys_runSteps_invisible noSkippedKeys_setupTr4 not_messageDecryptSkipped_of_noSkippedKeys)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.StepPin7003Kit
  (setupTrace_eq_b1 setupTr4_length step0_aliceStart_core step2_bobStart_core messageDecrypt_inv_gen)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PeelAgreeKit (alice_draws_pin)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs
  (body3M2Bytes bun0Bytes bun0Raw_eq checkPreKey7003_m2 coins0Bytes coins0Raw_eq ek0Bytes ent0Bytes
   ev0 ev1_m2 ev2_m2 ev3_m2 ev4_m2 in4M2Raw_eq in4M2_split_eq kyberCt0Bytes m2Events mac1M2Bytes
   msg1M2Bytes out0Raw out0Raw_eq out1M2Bytes out1M2Raw out1M2Raw_eq out1M2_preKeyWire_eq
   out3M2Raw out3M2Raw_eq out3M2_split_eq peerAddrAlice peerAddrBob pt1M2Raw pt3M2Raw wire1M2Bytes
   wire3M2Bytes)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEval
  (bun0_props coins_slice_props kyber_encaps_7003 kyber_lengths_7003 x25519_pub_facts)

public section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false

/-! ## 1. MAC-Aware Attacker-Knowledge Closure `PubMac W L` -/

private inductive PubMac (W : Bytes → Prop) (L : Nat → Prop) : Bytes → Prop where
  | rand {t n : Nat} (h : L t) : PubMac W L (rndTerm t n)
  | literal (bs : ByteArray) : PubMac W L (Literal.literalToBytes bs)
  | cat {l r : Bytes} (hl : PubMac W L l) (hr : PubMac W L r) : PubMac W L (Concat.concat l r)
  | kdf {s m : Bytes} (hs : PubMac W L s) (hm : PubMac W L m) : PubMac W L (KdfExtract.kdfExtract s m)
  | trunc {m : Bytes} (hm : PubMac W L m) : PubMac W L (Trunc.trunc8 m)
  | honestMac {mk ikS ikR w : Bytes} (hw : W w) : PubMac W L (computeMac mk ikS ikR w)
  | trWire {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes} {ev : TrWire.EncodingVariation}
      (hrk : PubMac W L rk) (hct : PubMac W L ct) (hpq : PubMac W L pq) :
      PubMac W L (TrWire.trWireMsg v rk c pc ct pq ev)
  | enc {k iv m : Bytes} (hm : PubMac W L m) : PubMac W L (SymEnc.symEnc k iv m)
  | var {key : Bytes} (v : Fin 4) {t : Fin 8} (hkey : PubMac W L key) :
      PubMac W L ((({ key := key, variation := v, torsion := t } : X25519.Variant.SubF Bytes)).pack)
  | dhPub (sk : Bytes) : PubMac W L (DiffieHellman.dhPk sk)
  | dhSk (sk pk : Bytes) (h : PubMac W L sk) :
      PubMac W L ((({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes)).pack)
  | dhPeer (sk s : Bytes) (h : PubMac W L s) :
      PubMac W L ((({ sk := sk, pk := DiffieHellman.dhPk s } : DiffieHellman.Dh.SubF Bytes)).pack)
  | kemPub (sk : Bytes) : PubMac W L (PQKem.kemPk sk)
  | encap (pk e : Bytes) : PubMac W L (PQKem.kemEncap pk e).1
  | ss {pk e : Bytes} (hpk : PubMac W L pk) (he : PubMac W L e) : PubMac W L (PQKem.kemEncap pk e).2
  | ssKey {sk : Bytes} (e : Bytes) (h : PubMac W L sk) :
      PubMac W L (PQKem.kemEncap (PQKem.kemPk sk) e).2
  | rejKey {sk ct : Bytes} (hsk : PubMac W L sk) (hct : PubMac W L ct) :
      PubMac W L ((({ sk := sk, cipher := ct } : PQKem.RejKey.SubF Bytes)).pack)
  | vkPub (sk : Bytes) : PubMac W L (Signature.vk sk)
  | sig (sk nonce msg : Bytes) : PubMac W L (Signature.sign sk nonce msg)
  | spqrInit {authKey params : Bytes} (hk : PubMac W L authKey) (hp : PubMac W L params) :
      PubMac W L (Spqr.spqrInit authKey params)
  | spqrChainKey (authKey params idx : Bytes) : PubMac W L (Spqr.spqrChainKey authKey params idx)
  | spqrSendState {st coins : Bytes} (hst : PubMac W L st) (hc : PubMac W L coins) :
      PubMac W L ((({ st := st, coins := coins } : Spqr.SendState.SubF Bytes)).pack)
  | spqrSendKey (st coins : Bytes) :
      PubMac W L ((({ st := st, coins := coins } : Spqr.SendKey.SubF Bytes)).pack)
  | spqrSendMsg (st coins : Bytes) :
      PubMac W L ((({ st := st, coins := coins } : Spqr.SendMsg.SubF Bytes)).pack)
  | spqrRecvState {st msg : Bytes} (hst : PubMac W L st) (hm : PubMac W L msg) :
      PubMac W L ((({ st := st, msg := msg } : Spqr.RecvState.SubF Bytes)).pack)
  | spqrRecvKey (st msg : Bytes) :
      PubMac W L ((({ st := st, msg := msg } : Spqr.RecvKey.SubF Bytes)).pack)

section PubMacInversions
unseal DY.Bytes

local macro "pubmac_disj" : tactic =>
  `(tactic| (
    try dsimp [rndTerm, Literal.literalToBytes, Concat.concat, KdfExtract.kdfExtract,
      Trunc.trunc8, computeMac, TrWire.trWireMsg, SymEnc.symEnc, DiffieHellman.dhPk,
      PQKem.kemPk, PQKem.kemEncap, Signature.vk, Signature.sign, Spqr.spqrInit,
      Spqr.spqrChainKey] at *
    exact False.elim (DY.BytesView.pack_ne_pack_of_proj_none ‹_›)))

variable {W : Bytes → Prop} {L : Nat → Prop}

private theorem PubMac.inv_rand {t n : Nat} (h : PubMac W L (rndTerm t n)) : L t := by
  generalize hq : rndTerm t n = q at h
  cases h with | rand hr => obtain ⟨rfl, rfl⟩ := rndTerm_inj hq; exact hr | _ => pubmac_disj

private theorem PubMac.inv_cat {l r : Bytes} (h : PubMac W L (Concat.concat l r)) :
    PubMac W L l ∧ PubMac W L r := by
  generalize hq : Concat.concat l r = q at h
  cases h with | cat hl hr => obtain ⟨rfl, rfl⟩ := concat_inj hq; exact ⟨hl, hr⟩ | _ => pubmac_disj

private theorem PubMac.inv_kdf {s m : Bytes} (h : PubMac W L (KdfExtract.kdfExtract s m)) :
    PubMac W L s ∧ PubMac W L m := by
  generalize hq : KdfExtract.kdfExtract s m = q at h
  cases h with | kdf hs hm => obtain ⟨rfl, rfl⟩ := kdfExtract_inj hq; exact ⟨hs, hm⟩ | _ => pubmac_disj

private theorem PubMac.inv_computeMac {mk ikS ikR w : Bytes}
    (h : PubMac W L (computeMac mk ikS ikR w)) : PubMac W L mk ∨ W w := by
  generalize hq : computeMac mk ikS ikR w = q at h
  cases h with
  | trunc hm =>
    dsimp only [computeMac, Trunc.trunc8, Trunc.CanTrunc8.trunc8] at hq
    exact .inl (PubMac.inv_kdf (Trunc.Trunc8.SubF.mk.inj (DY.BytesView.pack_inj.mp hq) ▸ hm)).1
  | honestMac hw' =>
    dsimp only [computeMac, Trunc.trunc8, Trunc.CanTrunc8.trunc8] at hq
    exact .inr ((concat_inj (concat_inj (kdfExtract_inj
      (Trunc.Trunc8.SubF.mk.inj (DY.BytesView.pack_inj.mp hq))).2).2).2 ▸ hw')
  | _ => pubmac_disj

private theorem PubMac.inv_dhPack {sk pk : Bytes}
    (h : PubMac W L ((({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes)).pack)) :
    PubMac W L sk ∨ ∃ s, pk = DiffieHellman.dhPk s ∧ PubMac W L s := by
  generalize hq : (({ sk := sk, pk := pk } : DiffieHellman.Dh.SubF Bytes)).pack = q at h
  cases h with
  | dhSk _ _ hsk => obtain ⟨rfl, rfl⟩ := DiffieHellman.Dh.SubF.mk.inj (DY.BytesView.pack_inj.mp hq); exact .inl hsk
  | dhPeer _ s hs => obtain ⟨rfl, rfl⟩ := DiffieHellman.Dh.SubF.mk.inj (DY.BytesView.pack_inj.mp hq); exact .inr ⟨s, rfl, hs⟩
  | _ => pubmac_disj

private theorem PubMac.inv_trWire {v : UInt8} {rk : Bytes} {c pc : UInt32} {ct pq : Bytes}
    {ev : TrWire.EncodingVariation} (h : PubMac W L (TrWire.trWireMsg v rk c pc ct pq ev)) :
    PubMac W L rk ∧ PubMac W L ct ∧ PubMac W L pq := by
  generalize hq : TrWire.trWireMsg v rk c pc ct pq ev = q at h
  cases h with
  | trWire hrk hct hpq =>
    dsimp only [TrWire.trWireMsg, TrWire.CanTrWireMsg.trWireMsg] at hq
    obtain ⟨_, rfl, _, _, rfl, rfl, _⟩ := TrWire.TrWireMsg.SubF.mk.inj (DY.BytesView.pack_inj.mp hq)
    exact ⟨hrk, hct, hpq⟩
  | _ => pubmac_disj

private theorem PubMac.inv_enc {k iv m : Bytes} (h : PubMac W L (SymEnc.symEnc k iv m)) :
    PubMac W L m := by
  generalize hq : SymEnc.symEnc k iv m = q at h
  cases h with
  | enc hm =>
    dsimp only [SymEnc.symEnc, SymEnc.CanSymEnc.symEnc] at hq
    obtain ⟨_, _, rfl⟩ := SymEnc.Enc.SubF.mk.inj (DY.BytesView.pack_inj.mp hq); exact hm
  | _ => pubmac_disj

private theorem PubMac.inv_variant {x : X25519.Variant.SubF Bytes} (h : PubMac W L x.pack) :
    PubMac W L x.key := by
  generalize hq : x.pack = q at h
  cases h with | var _ hkey => cases x; cases (DY.BytesView.pack_inj.mp hq); exact hkey | _ => pubmac_disj

private theorem PubMac.inv_spqrInitPack {x : Spqr.InitState.SubF Bytes} (h : PubMac W L x.pack) :
    PubMac W L x.authKey ∧ PubMac W L x.params := by
  generalize hq : x.pack = q at h
  cases h with
  | spqrInit hk hp =>
    dsimp only [Spqr.spqrInit] at hq; cases x; cases (DY.BytesView.pack_inj.mp hq); exact ⟨hk, hp⟩
  | _ => pubmac_disj

private theorem PubMac.inv_spqrSendStatePack {x : Spqr.SendState.SubF Bytes} (h : PubMac W L x.pack) :
    PubMac W L x.st ∧ PubMac W L x.coins := by
  generalize hq : x.pack = q at h
  cases h with | spqrSendState hst hc => cases x; cases (DY.BytesView.pack_inj.mp hq); exact ⟨hst, hc⟩ | _ => pubmac_disj

private theorem PubMac.inv_spqrRecvStatePack {x : Spqr.RecvState.SubF Bytes} (h : PubMac W L x.pack) :
    PubMac W L x.st ∧ PubMac W L x.msg := by
  generalize hq : x.pack = q at h
  cases h with | spqrRecvState hst hm => cases x; cases (DY.BytesView.pack_inj.mp hq); exact ⟨hst, hm⟩ | _ => pubmac_disj

end PubMacInversions

section PubMacDerived

variable {W : Bytes → Prop} {L : Nat → Prop}

private theorem PubMac.dh {pk sk : Bytes} (hsk : PubMac W L sk) :
    PubMac W L (DiffieHellman.dh pk sk) := by
  dsimp only [DiffieHellman.dh, DiffieHellman.CanDH.dh]
  split
  · rename_i sk2 _; split; exacts [.dhSk sk (DiffieHellman.dhPk sk2) hsk, .dhPeer sk2 sk hsk]
  · exact .dhSk sk pk hsk

private theorem PubMac.inv_dh {pk sk : Bytes} (h : PubMac W L (DiffieHellman.dh pk sk)) :
    PubMac W L sk ∨ ∃ s, pk = DiffieHellman.dhPk s ∧ PubMac W L s := by
  revert h; dsimp only [DiffieHellman.dh, DiffieHellman.CanDH.dh]
  have hp := Bytes.pack_view? DiffieHellman.DhPk.SubF pk
  cases hv : pk.view? DiffieHellman.DhPk.SubF with
  | none => exact PubMac.inv_dhPack
  | some x =>
    rw [hv] at hp; rcases x with ⟨sk2⟩; dsimp only; intro h; split at h
    · exact (PubMac.inv_dhPack h).imp id fun ⟨s, hs, h2⟩ => ⟨s, hp ▸ hs, h2⟩
    · rcases PubMac.inv_dhPack h with h1 | ⟨s, hs, h2⟩
      exacts [.inr ⟨sk2, hp.symm, h1⟩, .inl (dhPk_inj hs ▸ h2)]

private theorem PubMac.normalizeX25519Key {pk : Bytes} (h : PubMac W L pk) :
    PubMac W L (X25519.normalizeX25519Key pk) := by
  unfold X25519.normalizeX25519Key
  have hp := Bytes.pack_view? X25519.Variant.SubF pk
  cases hv : pk.view? X25519.Variant.SubF with
  | none => exact h
  | some _ => rw [hv] at hp; dsimp only at hp; rw [← hp] at h; exact PubMac.inv_variant h

private theorem PubMac.x25519TorsionVariant {key : Bytes} (v : Fin 4) (t : Fin 8)
    (h : PubMac W L key) : PubMac W L (X25519.x25519TorsionVariant key v t) := by
  dsimp [X25519.x25519TorsionVariant]; split
  exacts [PubMac.normalizeX25519Key h, .var v (PubMac.normalizeX25519Key h)]

private theorem PubMac.spqrSendKey_of (st coins : Bytes) :
    PubMac W L (Spqr.spqrSend st coins).2.1 := by
  unfold Spqr.spqrSend; dsimp only
  cases st.view? Spqr.InitState.SubF with
  | none => exact .spqrSendKey st coins
  | some x => exact .spqrChainKey x.authKey x.params (Spqr.encodeSpqrIndexTerm 1)

private theorem PubMac.spqrRecvKey_of {st msg : Bytes} {idx : UInt32} {r : Bytes × Bytes}
    (hrecv : Spqr.spqrRecv st msg idx = some r) : PubMac W L r.2 := by
  unfold Spqr.spqrRecv at hrecv; split at hrecv; · cases hrecv
  cases hv : st.view? Spqr.InitState.SubF with
  | none => rw [hv] at hrecv; injection hrecv with h'; subst h'; exact .spqrRecvKey st msg
  | some x =>
    rw [hv] at hrecv; rcases x with ⟨authKey, params⟩; dsimp only at hrecv
    cases hd : Spqr.spqrParamsDir? params with
    | none => rw [hd] at hrecv; cases hrecv
    | some _ =>
      rw [hd] at hrecv; injection hrecv with h'; subst h'; dsimp only
      split; exacts [.literal _, .spqrChainKey authKey _ (Spqr.encodeSpqrIndexTerm idx)]

private theorem PubMac.attackerKnowledge_implies (W : Bytes → Prop) (L : Nat → Prop) :
    SubAttackerKnowledge.Implies AttackerKnowledge.attackerKnowledge (PubMac W L) := by
  change SubAttackerKnowledge.Implies DY.Libsignal.Composed.attackerKnowledge (PubMac W L)
  dsimp [DY.Libsignal.Composed.attackerKnowledge]; apply SubAttackerKnowledge.combine.implies
  rintro ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n, _⟩
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, Random.attackerKnowledge]
    intro _ hb; rw [DY.Random.attKnowsRand_pred] at hb; exact hb.elim
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, Literal.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _, _⟩
    · intro _ hb; dsimp [Literal.attackerKnowledge.internal] at hb
      rw [DY.Literal.literalToBytes.attackerKnowledge_pred] at hb; rcases hb with ⟨bs, rfl⟩; exact .literal bs
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, Concat.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _ | _ | _, _⟩
    · intro _ hb; dsimp [Concat.attackerKnowledge.internal] at hb
      rw [DY.Concat.concat.attackerKnowledge_pred] at hb; rcases hb with ⟨_, _, rfl, hl, hr⟩; exact .cat hl hr
    · intro _ hb; dsimp [Concat.attackerKnowledge.internal] at hb
      rw [DY.Concat.splitLeft.attackerKnowledge_pred] at hb; rcases hb with ⟨inp, rhs, i, hsp, hinp⟩
      exact (PubMac.inv_cat (Concat.concat_split inp i _ rhs hsp.symm ▸ hinp)).1
    · intro _ hb; dsimp [Concat.attackerKnowledge.internal] at hb
      rw [DY.Concat.splitRight.attackerKnowledge_pred] at hb; rcases hb with ⟨inp, lhs, i, hsp, hinp⟩
      exact (PubMac.inv_cat (Concat.concat_split inp i lhs _ hsp.symm ▸ hinp)).2
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, DiffieHellman.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _ | _, _⟩
    · intro _ hb; dsimp [DiffieHellman.attackerKnowledge.internal] at hb
      rw [DY.DiffieHellman.dhPk.attackerKnowledge_pred] at hb; rcases hb with ⟨sk, rfl, _⟩; exact .dhPub sk
    · intro _ hb; dsimp [DiffieHellman.attackerKnowledge.internal] at hb
      rw [DY.DiffieHellman.dh.attackerKnowledge_pred] at hb; rcases hb with ⟨_, _, rfl, _, hsk⟩; exact PubMac.dh hsk
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, KdfExtract.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _, _⟩
    · intro _ hb; dsimp [KdfExtract.attackerKnowledge.internal] at hb
      rw [DY.KdfExtract.kdfExtract.attackerKnowledge_pred] at hb; rcases hb with ⟨_, _, rfl, hs, hm⟩; exact .kdf hs hm
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, SymEnc.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _ | _, _⟩
    · rintro _ ⟨_, _, _, rfl, _, _, hmsg⟩; exact .enc hmsg
    · rintro _ ⟨_, _, ct, hdec, _, _, hct⟩
      dsimp [SymEnc.symDec, SymEnc.CanSymEnc.symDec] at hdec
      have hp := Bytes.pack_view? SymEnc.Enc.SubF ct
      cases hv : ct.view? SymEnc.Enc.SubF with
      | none => rw [hv] at hdec; cases hdec
      | some x =>
        rw [hv] at hdec hp; rcases x with ⟨_, _, _⟩; dsimp only at hdec hp
        split at hdec; · injection hdec with h'; subst h'; exact PubMac.inv_enc (hp ▸ hct)
        · cases hdec
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, Trunc.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _, _⟩
    · rintro _ ⟨_, rfl, hm⟩; exact .trunc hm
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, X25519.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _ | _, _⟩
    · rintro _ ⟨_, v, t, rfl, hkey⟩; exact PubMac.x25519TorsionVariant v t hkey
    · rintro _ ⟨_, hpack, rfl⟩; exact PubMac.inv_variant hpack
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, PQKem.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _ | _ | _ | _ | _, _⟩
    · rintro _ ⟨sk, rfl, _⟩; exact .kemPub sk
    · rintro b ⟨pk, e, _, heq, _, _⟩
      rw [show b = (kemEncap pk e).1 from congrArg Prod.fst heq]; exact .encap pk e
    · rintro b ⟨pk, e, _, heq, hpk, he⟩
      rw [show b = (kemEncap pk e).2 from congrArg Prod.snd heq]; exact .ss hpk he
    · rintro _ ⟨_, _, hdec, hsk, _⟩; obtain ⟨e, _, rfl⟩ := kemDecap_eq_some_iff.mp hdec.symm; exact .ssKey e hsk
    · rintro _ ⟨_, _, rfl, hsk, hct⟩; exact .rejKey hsk hct
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, Signature.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _ | _, _⟩
    · intro _ hb; dsimp [Signature.attackerKnowledge.internal] at hb
      rw [DY.Signature.vk.attackerKnowledge_pred] at hb; rcases hb with ⟨sk, rfl, _⟩; exact .vkPub sk
    · intro _ hb; dsimp [Signature.attackerKnowledge.internal] at hb
      rw [DY.Signature.sign.attackerKnowledge_pred] at hb; rcases hb with ⟨sk, nonce, msg, rfl, _, _, _⟩; exact .sig sk nonce msg
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, Spqr.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _⟩
    · rintro _ ⟨_, _, rfl, hk, hp⟩; exact .spqrInit hk hp
    · rintro _ ⟨a, p, i, rfl, _, _, _⟩; exact .spqrChainKey a p i
    · rintro _ ⟨_, _, rfl, hst, hc⟩; exact .spqrSendState hst hc
    · rintro _ ⟨st, coins, rfl, _, _⟩; exact PubMac.spqrSendKey_of st coins
    · rintro _ ⟨st, coins, rfl, _, _⟩; exact .spqrSendMsg st coins
    · rintro _ ⟨st, msg, idx, r, hrecv, rfl, hst, hm⟩
      rw [Spqr.spqrRecv_state st msg idx r hrecv]; exact .spqrRecvState hst hm
    · rintro _ ⟨_, _, _, _, hrecv, rfl, _, _⟩; exact PubMac.spqrRecvKey_of hrecv
    · rintro _ (⟨_, hp, rfl | rfl⟩ | ⟨_, hp, rfl | rfl⟩ | ⟨_, hp, rfl | rfl⟩)
      exacts [(PubMac.inv_spqrInitPack hp).1, (PubMac.inv_spqrInitPack hp).2,
        (PubMac.inv_spqrSendStatePack hp).1, (PubMac.inv_spqrSendStatePack hp).2,
        (PubMac.inv_spqrRecvStatePack hp).1, (PubMac.inv_spqrRecvStatePack hp).2]
    · omega
  · dsimp [DY.Libsignal.Composed.attackerKnowledge.internal, TrWire.attackerKnowledge]
    apply SubAttackerKnowledge.combine'.implies; rintro ⟨_ | _ | _, _⟩
    · rintro _ ⟨⟨_, _, _, _, _, _, _⟩, rfl, hrk, hct, hpq⟩; exact .trWire hrk hct hpq
    · rintro _ ⟨⟨_, _, _, _, _, _, _⟩, hw, hmem⟩
      obtain ⟨hrk, hct, hpq⟩ := PubMac.inv_trWire hw; rcases hmem with rfl | rfl | rfl <;> assumption
    · omega
  · omega

private def NetPubMac (W : Bytes → Prop) (L : Nat → Prop) (tr : ExecTrace) : Prop :=
  ∀ y, tr.BaseAttackerKnows y → PubMac W L y

private theorem PubMac.of_attackerKnows {W : Bytes → Prop} {L : Nat → Prop} {tr : ExecTrace}
    (hnet : NetPubMac W L tr) {x : Bytes} (hk : x.AttackerKnows tr) : PubMac W L x :=
  Bytes.AttackerKnows.is_least_fixpoint (PubMac W L) x tr (PubMac.attackerKnowledge_implies W L)
    (fun y hy => by
      simp only [DY.Bytes.AttackerKnows.baseKnowledge_eq_1, SubAttackerKnowledge.fromPred] at hy
      exact hnet y hy) hk

private theorem PubMac.not_agree {ikB ek : Bytes} (hek : ¬ PubMac W L ek) (hikB : ¬ PubMac W L ikB) :
    ¬ PubMac W L (agree (DiffieHellman.dhPk ikB) ek) := fun h => by
  unfold agree at h; rw [x25519Key_dhPk] at h
  exact (PubMac.inv_dh h).elim hek fun ⟨_, hs, h2⟩ => hikB (dhPk_inj hs ▸ h2)

private theorem PubMac.not_pqxdhIkm {d1 d2 d3 : Bytes} {d4 : Option Bytes} {ss : Bytes}
    (h2 : ¬ PubMac W L d2) : ¬ PubMac W L (pqxdhIkm d1 d2 d3 d4 ss) := fun h =>
  h2 (PubMac.inv_cat (PubMac.inv_cat (PubMac.inv_cat h).2).2).1

private theorem PubMac.not_pqxdhKdf {ikm : Bytes} (h : ¬ PubMac W L ikm) :
    ¬ PubMac W L (pqxdhKdf ikm).rk ∧ ¬ PubMac W L (pqxdhKdf ikm).ck :=
  ⟨fun hp => h (PubMac.inv_kdf (PubMac.inv_kdf (hp : PubMac W L (KdfExtract.kdfExtract (KdfExtract.kdfExtract _ ikm) _))).1).2,
   fun hp => h (PubMac.inv_kdf (PubMac.inv_kdf (hp : PubMac W L (KdfExtract.kdfExtract (KdfExtract.kdfExtract _ ikm) _))).1).2⟩

private theorem PubMac.not_createChain {rk : Bytes} (theirPk ourSk : Bytes) (h : ¬ PubMac W L rk) :
    ¬ PubMac W L (createChain rk theirPk ourSk).1 ∧ ¬ PubMac W L (createChain rk theirPk ourSk).2 :=
  ⟨fun hp => h (PubMac.inv_kdf (PubMac.inv_kdf (hp : PubMac W L (KdfExtract.kdfExtract (KdfExtract.kdfExtract rk _) _))).1).1,
   fun hp => h (PubMac.inv_kdf (PubMac.inv_kdf (hp : PubMac W L (KdfExtract.kdfExtract (KdfExtract.kdfExtract rk _) _))).1).1⟩

private theorem PubMac.not_chainKeyAt {ck : Bytes} (h : ¬ PubMac W L ck) :
    ∀ n, ¬ PubMac W L (chainKeyAt ck n)
  | 0 => h
  | n + 1 => PubMac.not_chainKeyAt (fun hp => h (PubMac.inv_kdf (hp : PubMac W L (KdfExtract.kdfExtract ck _))).1) n

private theorem PubMac.not_trMsgKeys_macKey {seed : Bytes} (pqSalt : Bytes) (h : ¬ PubMac W L seed) :
    ¬ PubMac W L (trMsgKeys pqSalt seed).macKey := fun hp =>
  h (PubMac.inv_kdf (PubMac.inv_kdf (hp : PubMac W L (KdfExtract.kdfExtract (KdfExtract.kdfExtract pqSalt seed) _))).1).2

end PubMacDerived

/-! ## 2. Trace Preservation Lemmas for `NetPubMac W L` -/

private theorem baseAttackerKnows_append_stT (tr : ExecTrace)
    (ls : PersistentLocalState.LocalState TRState) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (PersistentGlobalState.State.ExecEntryT.mk ls)) b ↔
      Trace.BaseAttackerKnows tr b := baseAttackerKnows_append_trSt tr ls.participant ls.state b

private theorem baseAttackerKnows_append_stP (tr : ExecTrace)
    (ls : PersistentLocalState.LocalState PQXDHState) (b : Bytes) :
    Trace.BaseAttackerKnows (tr.append (PersistentGlobalState.State.ExecEntryT.mk ls)) b ↔
      Trace.BaseAttackerKnows tr b := baseAttackerKnows_append_pqSt tr ls.participant ls.state b

private theorem netPubMac_setupTr4 (W : Bytes → Prop) (L : Nat → Prop) :
    NetPubMac W L (b1_setupTr4 "alice" "bob") := fun _ hy => by
  unfold b1_setupTr4 b1_setupTr3 b1_setupTr2 b1_setupTr1 b1_RndE b1_NetE b1_EvE b1_StE at hy
  simp only [baseAttackerKnows_append_net, baseAttackerKnows_append_rnd, baseAttackerKnows_append_ev,
    baseAttackerKnows_append_stP, DY.Trace.BaseAttackerKnows_eq_1, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact .sig _ _ _ | exact .kemPub _ | exact .dhPub _ | exact .vkPub _

private theorem netPubMac_and_len_runSteps_invisible {W : Bytes → Prop} {L : Nat → Prop} :
    ∀ {pre : List Step} {tr : ExecTrace},
      (∀ x ∈ pre, x.cls = .invisible) → StepsWF pre tr → NetPubMac W L tr →
      NetPubMac W L (runSteps pre tr) ∧ tr.length ≤ (runSteps pre tr).length
  | [], _, _, _, hnet => ⟨hnet, Nat.le_refl _⟩
  | s :: pre, tr, hinv, ⟨hpre, _, hswf⟩, hnet => by
    obtain ⟨msg, rfl⟩ := invisible_eq_network (hinv s (List.mem_cons_self ..))
    rw [network_preCond] at hpre
    have hmsg := PubMac.of_attackerKnows hnet hpre
    have hnext : (Step.network msg).next tr = tr.append (NetE msg) := by
      dsimp only [Step.next, Step.toInput]; erw [stepIn_next]; exact (Runs.sendMessage tr msg).2
    have hnet' : NetPubMac W L ((Step.network msg).next tr) := fun y hy => by
      rw [hnext, NetE, baseAttackerKnows_append_net] at hy; exact hy.elim (· ▸ hmsg) (hnet y)
    obtain ⟨hnet_end, hlen_end⟩ := netPubMac_and_len_runSteps_invisible
      (fun x hx => hinv x (List.mem_cons_of_mem _ hx)) hswf hnet'
    exact ⟨hnet_end, Nat.le_trans (by rw [hnext, length_append_eq]; omega) hlen_end⟩

private theorem netPubMac_aliceTr {W : Bytes → Prop} {L : Nat → Prop} {tr : ExecTrace}
    {ikA ikB spk pqpk : Bytes} (hnet : NetPubMac W L tr) :
    NetPubMac W L (aliceTr tr "alice" "bob" ikA ikB spk pqpk) := fun y hy => by
  unfold aliceTr aliceTrOpt at hy
  simp only [NetE, RndE, EvP, EvT, EvC, StT, baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_ev, baseAttackerKnows_append_trEv, baseAttackerKnows_append_cEv,
    baseAttackerKnows_append_stT] at hy
  rcases hy with rfl | rfl | hy'; exacts [.encap pqpk _, .dhPub _, hnet y hy']

private theorem netPubMac_encTrCl {W : Bytes → Prop} {L : Nat → Prop} {tr : ExecTrace}
    {me : Participant} {stH : Nat} {st : TRState} {cl : Nat}
    (hnet : NetPubMac W L tr) (hpt : L tr.length)
    (hw : W (DY.Libsignal.TripleRatchet.trHonestWireMsg (DiffieHellman.dhPk st.dhs) st.ns st.pn
      (SymEnc.symEnc
        (trMsgKeys (Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1 (kdfCk st.cks).2).cipherKey
        (trMsgKeys (Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1 (kdfCk st.cks).2).iv
        (randTerm tr.length 32))
      (Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.2)) :
    NetPubMac W L (encTrCl tr me stH st cl) := fun y hy => by
  unfold encTrCl at hy
  simp only [NetE, RndE, EvT, StT, baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_trEv, baseAttackerKnows_append_stT] at hy
  rcases hy with rfl | rfl | hy'
  exacts [.cat (.trWire (.dhPub _) (.enc (.rand hpt)) (.spqrSendMsg _ _)) (.honestMac hw),
    PubMac.spqrSendKey_of _ _, hnet y hy']

private theorem netPubMac_bobTr0 {W : Bytes → Prop} {L : Nat → Prop} {tr : ExecTrace}
    {ek ct : Bytes} {keys : DY.Libsignal.PQXDH.HandshakeKeys} {msg : TRSignalMsg}
    {seed pq m key : Bytes} {st' stOut : TRState} {c : RecvChain} {spqr' : Bytes} {idx : UInt32}
    (hnet : NetPubMac W L tr) (hrecv : Spqr.spqrRecv st'.spqr msg.pqRatchet idx = some (spqr', key)) :
    NetPubMac W L (bobTr0 tr ek ct keys msg seed pq m key st' stOut c) := fun y hy => by
  unfold bobTr0 at hy
  simp only [NetE, RndE, EvP, EvT, EvC, StT, baseAttackerKnows_append_net, baseAttackerKnows_append_rnd,
    baseAttackerKnows_append_ev, baseAttackerKnows_append_trEv, baseAttackerKnows_append_cEv,
    baseAttackerKnows_append_stT] at hy
  exact hy.elim (· ▸ PubMac.spqrRecvKey_of hrecv) (hnet y)

/-! ## 3. Modular Per-Step Pinning Helpers -/

private theorem gamma_computeMac_len8 {interp : ExternInterpretation}
    (S : OpaqueSymbolSemantics) (g : Ghost) (hReal : RealPrimsMatch interp) (mk ikS ikR w : Bytes) :
    (gamma interp S g (computeMac mk ikS ikR w)).length = 8 := by
  have h32 : ∀ k m, (hmacSha256Fast k m).length = 32 := fun _ _ => by
    unfold hmacSha256Fast; rw [forceListBV8_eq, forceListBV8_eq, forceListBV8_eq]
    exact sha256With_length sha256CompressFast _
  unfold computeMac; rw [gamma_trunc8, gamma_hmac_real S g hReal, List.length_take, h32]; decide

private theorem not_pubMac_seed_of_consume {W : Bytes → Prop} {L : Nat → Prop}
    {c : RecvChain} {cnt : UInt32} {seed : Bytes} {c' : RecvChain}
    (hc : ¬ PubMac W L c.chainKey) (hcons : consumeMessageKey c cnt = some (seed, c')) :
    ¬ PubMac W L seed := by
  unfold consumeMessageKey at hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  split at hcons; · cases hcons
  injection hcons with hpair; rw [(Prod.mk.inj hpair.symm).1]
  exact fun hp => PubMac.not_chainKeyAt hc _ (PubMac.inv_kdf (hp : PubMac W L (KdfExtract.kdfExtract _ _))).1

private theorem pubMac_mac_of_parseTrSignalMsg {W : Bytes → Prop} {L : Nat → Prop}
    {raw : Bytes} {msg : TRSignalMsg} (hraw : PubMac W L raw)
    (hparse : parseTrSignalMsg raw = some msg) : PubMac W L msg.mac := by
  unfold parseTrSignalMsg at hparse; dsimp only [Bind.bind, Option.bind, Pure.pure] at hparse
  rcases hsp : Concat.split raw (raw.length - Trunc.trunc8Length) with _ | ⟨w, mc⟩ <;> rw [hsp] at hparse
  · cases hparse
  · dsimp only at hparse
    rcases hfw : TrWire.trWireMsgFields? w with _ | x <;> rw [hfw] at hparse
    · cases hparse
    · dsimp only at hparse; injection hparse with hm_eq; subst hm_eq
      exact (PubMac.inv_cat ((Concat.concat_split raw _ w mc hsp).symm ▸ hraw)).2

private theorem stT_state_inj {p₁ p₂ : Participant} {s₁ s₂ : TRState}
    (h : StT p₁ s₁ = StT p₂ s₂) : s₁ = s₂ := by
  dsimp only [StT] at h; injection h with hls; exact (PersistentLocalState.LocalState.mk.inj hls).2

private theorem no_send_in_enc_nil {inp : VisEntry} {drs : List VisEntry} {vo : VisEntry}
    {pt c : Bytes} {cl : Nat} (hkind : vo.kind = .send)
    (heq : inp :: (drs ++ [vo]) = ⟨.pt, [pt], .single, none⟩ :: (if cl = 0 then [] else [rngEntry c])) :
    False := by
  have hmem : vo ∈ inp :: (drs ++ [vo]) := by simp
  rw [heq] at hmem
  by_cases hcl0 : cl = 0 <;> simp [hcl0, rngEntry] at hmem
  · subst hmem; cases hkind
  · rcases hmem with rfl | rfl <;> cases hkind

private theorem step0_aliceStart_pin {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pre₀ : List Step} {s₀ : Step} {v₀ : List VisEntry}
    (hReal : RealPrimsMatch interp) (hb : r.bob = "bob") (hst_b1 : setupTrace r = b1_setupTr4 "alice" "bob")
    (hinv₀ : ∀ x ∈ pre₀, x.cls = .invisible) (hgwf₀ : GhostWF g v₀)
    (hrm₀ : RunMatches interp r S g (runSteps pre₀ (setupTrace r)) s₀ ev0 v₀ none) :
    let tr₀ := runSteps pre₀ (setupTrace r)
    ∃ spkPk pqPk,
      s₀.next tr₀ = aliceTr tr₀ "alice" "bob" (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk ∧
      gamma interp S g (aliceOut tr₀ (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk).ek =
        compPubOfIdx 3 ∧
      gamma interp S g (aliceOut tr₀ (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk).ct =
        kyberCt0Bytes := by
  set tr₀ := runSteps pre₀ (setupTrace r)
  obtain ⟨spkPk, _, pqPk, _, hnext0, hinp, hdrs, hv_eq⟩ :=
    step0_aliceStart_core hb hst_b1 hinv₀ rfl rfl (by dsimp only [ev0]; rw [out0Raw_eq]; rfl)
      (by dsimp only [ev0]; rw [bun0Raw_eq]; exact bun0_props.2.1) hrm₀
  dsimp only [BytesMatchEntry, PreKeyBundleLayoutMatches,
    DY.Libsignal.Composed.Refinement.BundleSignedKeysMatch, ev0] at hinp
  rw [bun0Raw_eq] at hinp
  have hg_pqpk : gamma interp S g pqPk = setup.kyberPk :=
    kyberKey_inj (hinp.2.1.2.2.2.1.symm.trans bun0_props.2.2.2.2.2.1)
  dsimp only [ev0] at hdrs; rw [coins0Raw_eq] at hdrs
  have hent_idx : ∀ j < 32, ent0Bytes[j]? = (coins0Bytes.drop (32 + 4 * j)).head? := fun j hj => by
    have hlt : 32 + 4 * j < coins0Bytes.length := by rw [coins_slice_props.1]; omega
    rw [← coins_slice_props.2.2.1, List.getElem?_ofFn]
    simp only [hj, ↓reduceDIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
      Option.getD_some, List.head?_drop]
  obtain ⟨hg_ek0_sl, hg_ent0, _⟩ := alice_draws_pin coins_slice_props.1 kyber_lengths_7003.2.2.1
    hent_idx hgwf₀ (fun v hv => by rw [hv_eq]; exact List.mem_cons_of_mem _ hv) hdrs
  have hg_ek0 : gamma interp S g (randTerm tr₀.length 32) = ek0Bytes :=
    hg_ek0_sl.trans (by unfold slice; simp [coins_slice_props.2.1])
  have h_crnd : ∀ t n, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd t n = randTerm t n :=
    fun _ _ => rfl
  refine ⟨spkPk, pqPk, hnext0, ?_, ?_⟩
  · dsimp only [aliceOut, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
    rw [h_crnd, gamma_dhPk_real S g hReal (by rw [hg_ek0]; exact coins_slice_props.2.2.2.2.2.2.2.2.1), hg_ek0]
    exact x25519_pub_facts.2.2.2.1
  · dsimp only [aliceOut, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt, DY.Libsignal.PQXDH.aliceAgreement]
    unfold gamma
    rw [gamma'_kemEncap_fst_real S g hReal (by rw [hg_pqpk]; exact kyber_lengths_7003.1)
      (by rw [h_crnd, hg_ent0]; exact kyber_lengths_7003.2.2.1)
      (by rw [hg_pqpk, h_crnd, hg_ent0]; exact kyber_encaps_7003)]; rfl

private theorem step2_bobStart_pin {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pre₀ pre₁ pre₂ : List Step} {tr₂ : ExecTrace}
    {s₂ : Step} {v₂ : List VisEntry} {initIds : Option BundlePreKeyIds}
    {spkPk pqPk : Bytes} {stA₀ : TRState} {cl₁ : Nat}
    (ha : r.alice = "alice") (hst_b1 : setupTrace r = b1_setupTr4 "alice" "bob")
    (hinv₀ : ∀ x ∈ pre₀, x.cls = .invisible) (hinv₁ : ∀ x ∈ pre₁, x.cls = .invisible)
    (hinv₂ : ∀ x ∈ pre₂, x.cls = .invisible)
    (htr₂_eq : tr₂ = runSteps pre₂ (encTrCl (runSteps pre₁ (aliceTr (runSteps pre₀ (setupTrace r))
      "alice" "bob" (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk))
      "alice" ((runSteps pre₀ (setupTrace r)).length + 8) stA₀ cl₁))
    (hrm₂ : RunMatches interp r S g tr₂ s₂ ev2_m2 v₂ initIds) :
    ∃ ek₂ ct₂ keys₂ msg₂ seed₂ pq₂ m₂ key₂ st'₂ stB₁ c₂ spqr'₂ idx₂,
      s₂.next tr₂ = bobTr0 tr₂ ek₂ ct₂ keys₂ msg₂ seed₂ pq₂ m₂ key₂ st'₂ stB₁ c₂ ∧
      Spqr.spqrRecv st'₂.spqr msg₂.pqRatchet idx₂ = some (spqr'₂, key₂) := by
  have hbd₂ : bobDoneBaseKeys tr₂ = [] := by
    rw [htr₂_eq, runSteps_invisible_bobDoneBaseKeys hinv₂, encTrCl_bobDone_eq,
        runSteps_invisible_bobDoneBaseKeys hinv₁, aliceTr_bobDone_eq,
        runSteps_invisible_bobDoneBaseKeys hinv₀, hst_b1, setupTr4_bobDone_nil]
  have hpqState₂ : ∀ i, (tr₂.at? i :
      Option (PersistentGlobalState.State.ExecEntryT (PersistentLocalState.LocalState PQXDHState))) =
      (b1_setupTr4 "alice" "bob").at? i := fun i => by
    rw [htr₂_eq, runSteps_invisible_at?_pqxdhState hinv₂, encTrCl_pqxdhState_eq,
        runSteps_invisible_at?_pqxdhState hinv₁, aliceTr_pqxdhState_eq,
        runSteps_invisible_at?_pqxdhState hinv₀, hst_b1]
  have hregA₂ : ∀ i ik vk hon,
      (tr₂.at? i : Option (ProtocolEvent.ExecEntryT PQXDHEvent)) =
        some (EvP (.IdentityRegistered "alice" ik vk hon)) → ik = DiffieHellman.dhPk (randTerm 0 32) := by
    intro i ik vk hon hat
    rw [htr₂_eq, runSteps_invisible_at?_nonNet (fun _ => rfl) hinv₂, encTrCl_pqxdhEvent_eq,
        runSteps_invisible_at?_nonNet (fun _ => rfl) hinv₁, aliceTr_pqxdhEvent_eq] at hat
    split at hat; · simp [EvP] at hat
    rw [runSteps_invisible_at?_nonNet (fun _ => rfl) hinv₀, hst_b1, setupTr4_pqxdhEvent_eq] at hat
    by_cases h18 : i = 18 <;> simp [h18, EvP] at hat
    by_cases h12 : i = 12 <;> simp [h12, EvP] at hat
    by_cases h6 : i = 6 <;> simp [h6, EvP] at hat
    by_cases h1 : i = 1 <;> simp [h1, EvP] at hat; exact hat.1.symm
  have hchk := checkPreKey7003_m2
  unfold Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs.checkPreKey7003 at hchk
  rcases hp_parse : parsePreKeyWire out1M2Bytes with _ | p <;> rw [hp_parse] at hchk; · cases hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨ek₂, ct₂, keys₂, _, msg₂, seed₂, pq₂, m₂, key₂, spqr'₂, st'₂, stB₁, c₂, _, _, spqrIdx,
    _, hnext₂, _, _, _, _, _, _, hrecv₂, _, _, _⟩ :=
    step2_bobStart_core ha hbd₂ hpqState₂ hregA₂ rfl rfl
      (by dsimp only [ev2_m2]; rw [out1M2Raw_eq]; exact hp_parse) hchk.1.1.1.1.2 hrm₂
  exact ⟨ek₂, ct₂, keys₂, msg₂, seed₂, pq₂, m₂, key₂, st'₂, stB₁, c₂, spqr'₂, spqrIdx, hnext₂, hrecv₂⟩

private theorem step_enc_send_pin {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {s : Step} {ev : RunEvent}
    {v : List VisEntry} {initIds : Option BundlePreKeyIds} {peer : CryptoVerification.SignalSession.Address}
    {outBytes : HwBytes} {wrapped : Bool}
    (hcmd : ev.cmd = .send peer) (hexit : ev.exit = some (0, outBytes))
    (hwrap : runWrapped ev = wrapped) (hlok : s.LocalOk tr)
    (hrm : RunMatches interp r S g tr s ev v initIds) :
    ∃ stH cl st,
      s = Step.messageEncrypt ev.party stH cl (tr.length + 2) ∧
      tr.at? stH = some (StT ev.party st) ∧
      s.next tr = encTrCl tr ev.party stH st cl ∧
      let w := encMsg st (randTerm (tr.length + 1) cl)
        (Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1 (randTerm tr.length 32)
      if wrapped then
        ∃ ek ct, pendingPreKey tr stH = some (ek, ct) ∧
          BytesMatchEntry interp r S g .send outBytes ⟨.send, [ek, ct, w], .preKeySend, none⟩ initIds
      else
        pendingPreKey tr stH = none ∧
        BytesMatchEntry interp r S g .send outBytes ⟨.send, [w], .whisper, none⟩ initIds := by
  obtain ⟨stH, cl, pqH, w_sent, hs_eq, hls, _, _⟩ := runMatches_filter_send_send hcmd hrm
  subst hs_eq
  obtain ⟨st, hat_st, rfl, hnext, hls', hexp, hedr⟩ := messageEncrypt_pin_aux hlok hrm.2.2.2.2.1
  obtain rfl : w_sent = encMsg st (randTerm (tr.length + 1) cl)
      (Spqr.spqrSend st.spqr (randTerm (tr.length + 1) cl)).2.1 (randTerm tr.length 32) :=
    Option.some.inj (hls.symm.trans hls')
  obtain ⟨_, _, _, _, hok, _, hv_eq, inp, drs, outs, hv_split, _, _, houts, _, _⟩ := hrm
  unfold DY.Libsignal.Composed.Refinement.OutputsMatch at houts; rw [hexit, hcmd] at houts
  dsimp only [stepView] at hv_eq
  rw [ite_eq_left_iff.mpr (fun h => absurd hok h), hexp, List.append_nil, hwrap, hedr] at hv_eq
  have extract_bm : ∀ (ve : VisEntry),
      encSendEntry tr ((Step.messageEncrypt ev.party stH cl (tr.length + 2)).next tr) stH wrapped = [ve] →
      BytesMatchEntry interp r S g .send outBytes ve initIds := fun ve hve => by
    rw [hve, List.cons_append] at hv_eq
    have hinp_eq := (List.cons.inj (hv_split.symm.trans hv_eq)).1; subst hinp_eq
    have houts_k : ∃ vo, outs = [vo] ∧ vo.kind = .send := by obtain ⟨vo, rfl, hvo⟩ := houts; exact ⟨vo, rfl, hvo.1.symm⟩
    obtain ⟨_, houts_eq⟩ := drs_outs_of_stepView_send houts_k (hv_split.symm.trans hv_eq)
    rw [houts_eq] at houts; obtain ⟨vo, hvo_eq, hbm⟩ := houts
    obtain rfl := List.singleton_injective hvo_eq.symm; exact hbm
  refine ⟨stH, cl, st, rfl, hat_st, hnext, ?_⟩
  cases wrapped
  · dsimp only
    cases hpp : pendingPreKey tr stH with
    | none => exact ⟨rfl, extract_bm _ (by unfold encSendEntry; rw [hls', hpp])⟩
    | some _ =>
      unfold encSendEntry at hv_eq; rw [hls', hpp, List.append_nil] at hv_eq
      obtain ⟨vo, rfl, hvo_bm⟩ := houts; exact (no_send_in_enc_nil hvo_bm.1.symm (hv_split.symm.trans hv_eq)).elim
  · dsimp only
    cases hpp : pendingPreKey tr stH with
    | none =>
      unfold encSendEntry at hv_eq; rw [hls', hpp, List.append_nil] at hv_eq
      obtain ⟨vo, rfl, hvo_bm⟩ := houts; exact (no_send_in_enc_nil hvo_bm.1.symm (hv_split.symm.trans hv_eq)).elim
    | some pair =>
      rcases pair with ⟨ek, ct⟩
      exact ⟨ek, ct, rfl, extract_bm _ (by unfold encSendEntry; rw [hls', hpp])⟩

private theorem pendingPreKey_tr1_eq {pre₀ pre₁ : List Step} {r : ProtocolSetup}
    {spkPk pqPk : Bytes} {ek ct : Bytes}
    (hst_b1 : setupTrace r = b1_setupTr4 "alice" "bob")
    (hinv₀ : ∀ x ∈ pre₀, x.cls = .invisible) (hinv₁ : ∀ x ∈ pre₁, x.cls = .invisible)
    (hpp : pendingPreKey (runSteps pre₁ (aliceTr (runSteps pre₀ (setupTrace r))
      "alice" "bob" (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk))
      ((runSteps pre₀ (setupTrace r)).length + 8) = some (ek, ct)) :
    let o₀ := aliceOut (runSteps pre₀ (setupTrace r)) (randTerm 0 32)
      (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk
    ek = o₀.ek ∧ ct = o₀.ct := by
  set tr₀ := runSteps pre₀ (setupTrace r)
  set trA₀ := aliceTr tr₀ "alice" "bob" (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk
  set tr₁ := runSteps pre₁ trA₀
  set o₀ := aliceOut tr₀ (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk
  unfold pendingPreKey at hpp
  have hat_ls : tr₁.getLocalStateAt TRState (tr₀.length + 8) =
      some ⟨"alice", aliceSt "bob" o₀ (rnd (tr₀.length + 2) 32)⟩ := by
    unfold DY.ExecTrace.getLocalStateAt; dsimp only [tr₁, trA₀]
    rw [runSteps_invisible_at?_trState hinv₁, aliceTr_trState_eq, if_pos' rfl]; rfl
  rw [hat_ls] at hpp; dsimp only at hpp; split at hpp; · cases hpp
  obtain ⟨ev_p, hmem_ev, hfind_p⟩ := List.exists_of_findSome?_eq_some hpp
  obtain ⟨idx_hs, _, hget_hs⟩ := List.mem_filterMap.mp hmem_ev
  cases hc_ev : tr₁.getEventAt ComposedEvent idx_hs <;> rw [hc_ev] at hget_hs
  · cases hget_hs
  · rename_i cev; cases cev with
    | HandshakeSession _ d_hs =>
      dsimp only at hget_hs; split at hget_hs; swap; · cases hget_hs
      dsimp only [tr₁, trA₀] at hc_ev hget_hs
      rw [runSteps_invisible_getEventAt_comp hinv₁, DY.Trace.getEventAt_eq_1, aliceTr_compEvent_eq] at hc_ev
      by_cases h7 : idx_hs = tr₀.length + 7
      · rw [if_pos' h7] at hc_ev
        have hd_eq : d_hs = tr₀.length + 5 :=
          (congrArg (fun x : Option ComposedEvent => match x with | some (.HandshakeSession _ d) => d | _ => 0) hc_ev).symm
        subst hd_eq
        rw [runSteps_invisible_getEventAt_pqxdh hinv₁, DY.Trace.getEventAt_eq_1,
            aliceTr_pqxdhEvent_eq, if_pos' rfl] at hget_hs
        rw [Option.some.inj hget_hs.symm] at hfind_p
        injection hfind_p with hpair; exact Prod.mk.inj hpair.symm
      · rw [if_neg' h7] at hc_ev
        rw [runSteps_invisible_at?_nonNet (E := ProtocolEvent.ExecEntryT ComposedEvent) (fun _ => rfl) hinv₀,
            hst_b1, setupTr4_compEvent_none] at hc_ev; cases hc_ev

private theorem step4_aliceRecv_absurd {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {L : Nat → Prop}
    {trE₃ : ExecTrace} {pre₄ : List Step} {s₄ : Step} {v₄ : List VisEntry}
    {initIds : Option BundlePreKeyIds}
    (hinv₄ : ∀ x ∈ pre₄, x.cls = .invisible)
    (hnet₄ : NetPubMac (fun w => gamma interp S g w = wire1M2Bytes ∨ gamma interp S g w = wire3M2Bytes) L
      (runSteps pre₄ trE₃))
    (hno_trE₃ : NoSkippedKeys trE₃)
    (halice_trE₃ : ∀ i st, trE₃.at? i = some (StT "alice" st) →
      ¬ PubMac (fun w => gamma interp S g w = wire1M2Bytes ∨ gamma interp S g w = wire3M2Bytes) L st.rk ∧
      ∀ c ∈ st.recv, ¬ PubMac (fun w => gamma interp S g w = wire1M2Bytes ∨ gamma interp S g w = wire3M2Bytes) L c.chainKey)
    (hrm₄ : RunMatches interp r S g (runSteps pre₄ trE₃) s₄ ev4_m2 v₄ initIds) : False := by
  let W : Bytes → Prop := fun w => gamma interp S g w = wire1M2Bytes ∨ gamma interp S g w = wire3M2Bytes
  set tr₄ := runSteps pre₄ trE₃
  cases s₄ with
  | bobStart b _ kh _ mh _ _ =>
    obtain ⟨_, _, _, _, hok₄, _, hv₄_eq, _, _, _, hv₄_split, hinp₄, _, _, _, _⟩ := hrm₄
    dsimp only [stepView, bobVis] at hv₄_eq
    rw [ite_eq_left_iff.mpr (fun h => absurd hok₄ h), List.cons_append] at hv₄_eq
    rw [(List.cons.inj (hv₄_split.symm.trans hv₄_eq)).1] at hinp₄
    dsimp only [BytesMatchEntry, ev4_m2] at hinp₄; rw [in4M2Raw_eq] at hinp₄
    rcases hrec₄ : received tr₄ [mh.ek, mh.ct, mh.msg] ++ (bobOpkPk b kh tr₄).toList with
      _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> rw [hrec₄] at hinp₄
    · exact hinp₄.2
    · exact hinp₄.2
    · exact hinp₄.2
    · obtain ⟨_, hp, _⟩ := hinp₄.2.1; rw [in4M2_split_eq.2.2.2.2.2] at hp; cases hp
    · obtain ⟨_, hp, _⟩ := hinp₄.2.1; rw [in4M2_split_eq.2.2.2.2.2] at hp; cases hp
    · exact hinp₄.2
  | messageDecryptSkipped _ _ _ _ _ _ =>
    exact not_messageDecryptSkipped_of_noSkippedKeys (noSkippedKeys_runSteps_invisible hinv₄ hno_trE₃) hrm₄.2.2.2.2.1
  | messageDecrypt me stH msgH pqH idx =>
    obtain ⟨st₄, raw, msg, hme, hat_st₄, hat_msg₄, hparse₄, hrf₄, hcases₄⟩ := messageDecrypt_inv_gen hrm₄
    dsimp only [ev4_m2] at hme; subst hme
    rw [runSteps_invisible_at?_trState hinv₄] at hat_st₄
    obtain ⟨hnot_rk₄, hnot_recv₄⟩ := halice_trE₃ stH st₄ hat_st₄
    have hmac_pub := pubMac_mac_of_parseTrSignalMsg
      (PubMac.of_attackerKnows hnet₄ (getMessageSentAt_attackerKnows (getMessageSentAt_of_at?_net hat_msg₄))) hparse₄
    have hwrap₄ : runWrapped ev4_m2 = false := by dsimp only [runWrapped, ev4_m2]; rw [in4M2Raw_eq]; decide +kernel
    rw [hwrap₄] at hrf₄; dsimp only [ReadsFaithfully, ev4_m2] at hrf₄
    rw [in4M2Raw_eq, in4M2_split_eq.1] at hrf₄
    obtain ⟨_, _, _, hmsg_f⟩ := hrf₄; obtain ⟨hg_wire₄, _, _, _⟩ := hmsg_f msg hparse₄
    rw [in4M2_split_eq.2.2.1] at hg_wire₄
    have hnot_W₄ : ¬ W msg.wire := by
      rintro (h1 | h3)
      · have hlen := congrArg List.length (hg_wire₄.symm.trans h1)
        rw [in4M2_split_eq.2.2.2.2.1, (by decide : wire1M2Bytes.length = 151)] at hlen; omega
      · have hlen := congrArg List.length (hg_wire₄.symm.trans h3)
        rw [in4M2_split_eq.2.2.2.2.1, out3M2_split_eq.2.2.2.2.1] at hlen; omega
    have ⟨pq, seed, hnot_seed, hmac⟩ : ∃ pq seed, ¬ PubMac W L seed ∧
        msg.mac = computeMac (trMsgKeys pq seed).macKey st₄.peerIk st₄.myIk msg.wire := by
      rcases hcases₄ with ⟨c, seed, _, pq, hfind, hcons, hmac⟩ | ⟨st', c, seed, _, pq, _, hrs, hcons, hmac⟩
      · exact ⟨pq, seed, not_pubMac_seed_of_consume (hnot_recv₄ c (List.mem_of_find?_eq_some hfind)) hcons, hmac⟩
      · have hst'_eq : st'.peerIk = st₄.peerIk ∧ st'.myIk = st₄.myIk := by
          have := (Prod.mk.inj hrs.symm).1; subst this; exact ⟨rfl, rfl⟩
        have hnot_ck : ¬ PubMac W L c.chainKey := by
          rw [(Prod.mk.inj hrs.symm).2]; exact (PubMac.not_createChain _ _ hnot_rk₄).2
        rw [hst'_eq.1, hst'_eq.2] at hmac
        exact ⟨pq, seed, not_pubMac_seed_of_consume hnot_ck hcons, hmac⟩
    rw [hmac] at hmac_pub
    exact (PubMac.inv_computeMac hmac_pub).elim (PubMac.not_trMsgKeys_macKey pq hnot_seed) hnot_W₄
  | _ => exact absurd hrm₄.2.2.1 (by simp [Step.FitsCmd, ev4_m2])

/-! ## 4. Main Refutation Theorem (`not_explains_real`) -/

theorem not_explains_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hFits : CliSetupMatchesRealPinned setup iw r) :
    ¬ Explains iw.1 r S g ss vis m2Events := by
  intro hex
  let interp := iw.1
  have hReal : RealPrimsMatch interp := hFits.1.2.2
  have ha : r.alice = "alice" := hFits.2.2.1; have hb : r.bob = "bob" := hFits.2.2.2
  have hopk : r.withOpk = false := hFits.1.1.2.1; have hregA : r.regIdA = 1111 := hFits.1.1.2.2.1
  have hs0 : r.ikASecBytes = setup.aliceId := hFits.1.1.2.2.2.2.2.2.1
  have hst_b1 : setupTrace r = b1_setupTr4 "alice" "bob" := setupTrace_eq_b1 ha hb hopk
  obtain ⟨_, hgwf, ⟨_, _, hswf, _⟩, hm⟩ := hex
  -- Step 0 (`ev0`)
  obtain ⟨pre₀, s₀, ss₁, v₀, vs₁, rfl, rfl, hinv₀, hrm₀, hm₁⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev0.exit = some (0, out0Raw)) hm
  obtain ⟨hgwf₀, _⟩ := ghostWF_append hgwf
  obtain ⟨hswf_pre₀, _, _, hswf₁⟩ := (stepsWF_append pre₀ (s₀ :: ss₁) (setupTrace r)).mp hswf
  set tr₀ := runSteps pre₀ (setupTrace r)
  let W : Bytes → Prop := fun w => gamma interp S g w = wire1M2Bytes ∨ gamma interp S g w = wire3M2Bytes
  let L : Nat → Prop := fun t => t ≠ 5 ∧ t ≠ tr₀.length
  obtain ⟨hnet₀, hlen₀⟩ := netPubMac_and_len_runSteps_invisible hinv₀ hswf_pre₀ (hst_b1 ▸ netPubMac_setupTr4 W L)
  have htr₀_ge22 : 22 ≤ tr₀.length := by rw [← setupTr4_length, ← hst_b1]; exact hlen₀
  obtain ⟨spkPk, pqPk, hnext₀, hg_ek_pk, hg_ct_pk⟩ := step0_aliceStart_pin hReal hb hst_b1 hinv₀ hgwf₀ hrm₀
  set o₀ := aliceOut tr₀ (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk
  set stA₀ := aliceSt "bob" o₀ (rnd (tr₀.length + 2) 32)
  set trA₀ := aliceTr tr₀ "alice" "bob" (randTerm 0 32) (DiffieHellman.dhPk (randTerm 5 32)) spkPk pqPk
  rw [hnext₀] at hswf₁ hm₁
  have hstA₀_sec : ¬ PubMac W L stA₀.rk ∧ ∀ c ∈ stA₀.recv, ¬ PubMac W L c.chainKey := by
    have hnot_ikm₀ : ¬ PubMac W L (pqxdhIkm (agree spkPk (randTerm 0 32))
        (agree (DiffieHellman.dhPk (randTerm 5 32)) (randTerm tr₀.length 32))
        (agree spkPk (randTerm tr₀.length 32)) none (PQKem.kemEncap pqPk (randTerm (tr₀.length + 1) 32)).2) :=
      PubMac.not_pqxdhIkm (PubMac.not_agree (fun h => (PubMac.inv_rand h).2 rfl) (fun h => (PubMac.inv_rand h).1 rfl))
    dsimp only [stA₀, aliceSt, DY.Libsignal.TripleRatchet.initAliceState, o₀, aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.PQXDH.aliceAgreement, Option.map]
    have h_crnd : ∀ t n, Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd t n = randTerm t n := fun _ _ => rfl
    simp only [h_crnd]; have hkdf := PubMac.not_pqxdhKdf hnot_ikm₀
    exact ⟨(PubMac.not_createChain _ _ hkdf.1).1, fun c hc => (List.mem_singleton.mp hc) ▸ hkdf.2⟩
  have hnet_trA₀ : NetPubMac W L trA₀ := netPubMac_aliceTr hnet₀
  have hno_trA₀ : NoSkippedKeys trA₀ :=
    noSkippedKeys_aliceTr (noSkippedKeys_runSteps_invisible hinv₀ (hst_b1 ▸ noSkippedKeys_setupTr4))
  have hlen_trA₀ : trA₀.length = tr₀.length + 9 := by simp only [trA₀, aliceTr, aliceTrOpt, length_append_eq, Nat.add_assoc]
  -- Step 1 (`ev1_m2`)
  obtain ⟨pre₁, s₁, ss₂, v₁, vs₂, rfl, rfl, hinv₁, hrm₁, hm₂⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev1_m2.exit = some (0, out1M2Raw)) hm₁
  obtain ⟨hswf_pre₁, _, hs₁_lok, hswf₂⟩ := (stepsWF_append pre₁ (s₁ :: ss₂) trA₀).mp hswf₁
  set tr₁ := runSteps pre₁ trA₀
  obtain ⟨hnet₁, hlen₁⟩ := netPubMac_and_len_runSteps_invisible hinv₁ hswf_pre₁ hnet_trA₀
  have hwrap₁ : runWrapped ev1_m2 = true := by dsimp only [runWrapped, ev1_m2]; rw [out1M2Raw_eq]; decide +kernel
  obtain ⟨stH₁, cl₁, st₁, hs₁_eq, hat_st₁, hnext₁, ek₁, ct₁, hpp₁, hbm_out₁⟩ :=
    step_enc_send_pin (rfl : ev1_m2.cmd = .send peerAddrBob) (rfl : ev1_m2.exit = some (0, out1M2Raw))
      hwrap₁ hs₁_lok hrm₁
  have hst₁_pin : stH₁ = tr₀.length + 8 ∧ st₁ = stA₀ := by
    dsimp only [tr₁] at hat_st₁; rw [runSteps_invisible_at?_trState hinv₁, aliceTr_trState_eq] at hat_st₁
    split at hat_st₁
    · rename_i hidx; injection hat_st₁ with hst_eq; exact ⟨hidx, (stT_state_inj hst_eq).symm⟩
    · rw [runSteps_invisible_at?_trState hinv₀, hst_b1, setupTr4_trState_none] at hat_st₁; cases hat_st₁
  obtain ⟨rfl, rfl⟩ := hst₁_pin
  obtain ⟨rfl, rfl⟩ := pendingPreKey_tr1_eq hst_b1 hinv₀ hinv₁ hpp₁
  obtain ⟨_, _, _, hids, hwire₁_eq⟩ := hbm_out₁.2
  have hinitIds₁ : DY.Libsignal.Composed.Refinement.nextBundleIds none ev0 = some (none, 7#32, 9#32) := by
    unfold DY.Libsignal.Composed.Refinement.nextBundleIds; dsimp only [ev0]; rw [bun0Raw_eq]
    exact congrArg some bun0_props.2.2.1
  rw [hinitIds₁] at hids; injection hids with hids'; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.injEq .. ▸ hids'
  have hpub_ikA : pubBytes interp r.ikASecBytes = compPubOfIdx 0 := by
    unfold pubBytes; rw [hs0, interp_x25519Pub_real hReal coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.1, x25519_pub_facts.1]
  rw [out1M2Raw_eq, hregA, hpub_ikA, hg_ek_pk, hg_ct_pk] at hwire₁_eq
  have hg_w₁ := preKeyWire_msg_inj_7003 (by decide : msg1M2Bytes.length = 159) (hwire₁_eq.symm.trans out1M2_preKeyWire_eq)
  have hg_wire₁ := (append_inj_of_right_len (gamma_computeMac_len8 S g hReal _ _ _ _)
    (by decide : mac1M2Bytes.length = 8)
    (by simpa [encMsg, gamma_concat] using hg_w₁.trans (by decide +kernel : msg1M2Bytes = wire1M2Bytes ++ mac1M2Bytes))).1
  set trE₁ := encTrCl tr₁ "alice" (tr₀.length + 8) stA₀ cl₁
  rw [hnext₁] at hswf₂ hm₂
  have hnet_trE₁ : NetPubMac W L trE₁ := netPubMac_encTrCl hnet₁
    ⟨by dsimp only [tr₁, tr₀] at hlen₁ hlen_trA₀ htr₀_ge22 ⊢; omega,
     by dsimp only [tr₁, tr₀] at hlen₁ hlen_trA₀ htr₀_ge22 ⊢; omega⟩ (Or.inl hg_wire₁)
  have hno_trE₁ : NoSkippedKeys trE₁ := noSkippedKeys_encTrCl (noSkippedKeys_runSteps_invisible hinv₁ hno_trA₀)
  have hlen_trE₁ : trE₁.length = tr₁.length + 7 := by simp only [trE₁, encTrCl, length_append_eq, Nat.add_assoc]
  have halice_trE₁ : ∀ i st, trE₁.at? i = some (StT "alice" st) →
      ¬ PubMac W L st.rk ∧ ∀ c ∈ st.recv, ¬ PubMac W L c.chainKey := fun i st hat => by
    dsimp only [trE₁] at hat; rw [encTrCl_trState_eq] at hat; split at hat
    · injection hat with heq; exact stT_state_inj heq ▸ hstA₀_sec
    · rw [runSteps_invisible_at?_trState hinv₁, aliceTr_trState_eq] at hat; split at hat
      · injection hat with heq; exact stT_state_inj heq ▸ hstA₀_sec
      · rw [runSteps_invisible_at?_trState hinv₀, hst_b1, setupTr4_trState_none] at hat; cases hat
  -- Step 2 (`ev2_m2`, `bobStart`)
  obtain ⟨pre₂, s₂, ss₃, v₂, vs₃, rfl, rfl, hinv₂, hrm₂, hm₃⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev2_m2.exit = some (0, pt1M2Raw)) hm₂
  obtain ⟨hswf_pre₂, _, _, hswf₃⟩ := (stepsWF_append pre₂ (s₂ :: ss₃) trE₁).mp hswf₂
  set tr₂ := runSteps pre₂ trE₁
  obtain ⟨hnet₂, hlen₂⟩ := netPubMac_and_len_runSteps_invisible hinv₂ hswf_pre₂ hnet_trE₁
  obtain ⟨ek₂, ct₂, keys₂, msg₂, seed₂, pq₂, m₂, key₂, st'₂, stB₁, c₂, spqr'₂, idx₂, hnext₂, hrecv₂⟩ :=
    step2_bobStart_pin (tr₂ := tr₂) ha hst_b1 hinv₀ hinv₁ hinv₂ rfl hrm₂
  set trB := bobTr0 tr₂ ek₂ ct₂ keys₂ msg₂ seed₂ pq₂ m₂ key₂ st'₂ stB₁ c₂
  rw [show ev1_m2.party = "alice" from rfl] at hm₃; rw [hnext₂] at hswf₃ hm₃
  have hnet_trB : NetPubMac W L trB := netPubMac_bobTr0 hnet₂ hrecv₂
  have hno_trB : NoSkippedKeys trB := noSkippedKeys_bobTr0 (noSkippedKeys_runSteps_invisible hinv₂ hno_trE₁)
  have hlen_trB : trB.length = tr₂.length + 9 := by simp only [trB, bobTr0, length_append_eq, Nat.add_assoc]
  have halice_trB : ∀ i st, trB.at? i = some (StT "alice" st) →
      ¬ PubMac W L st.rk ∧ ∀ c ∈ st.recv, ¬ PubMac W L c.chainKey := fun i st hat => by
    dsimp only [trB] at hat; rw [bobTr0_trState_eq] at hat; split at hat
    · simp [StT] at hat
    · rw [runSteps_invisible_at?_trState hinv₂] at hat; exact halice_trE₁ i st hat
  -- Step 3 (`ev3_m2`, `bob send`)
  obtain ⟨pre₃, s₃, ss₄, v₃, vs₄, rfl, rfl, hinv₃, hrm₃, hm₄⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev3_m2.exit = some (0, out3M2Raw)) hm₃
  obtain ⟨hswf_pre₃, _, hs₃_lok, hswf₄⟩ := (stepsWF_append pre₃ (s₃ :: ss₄) trB).mp hswf₃
  set tr₃ := runSteps pre₃ trB
  obtain ⟨hnet₃, hlen₃⟩ := netPubMac_and_len_runSteps_invisible hinv₃ hswf_pre₃ hnet_trB
  have hwrap₃ : runWrapped ev3_m2 = false := by dsimp only [runWrapped, ev3_m2]; rw [out3M2Raw_eq]; decide +kernel
  obtain ⟨stH₃, cl₃, st₃, hs₃_eq, _, hnext₃, _, hbm_out₃⟩ :=
    step_enc_send_pin (rfl : ev3_m2.cmd = .send peerAddrAlice) (rfl : ev3_m2.exit = some (0, out3M2Raw))
      hwrap₃ hs₃_lok hrm₃
  dsimp only [BytesMatchEntry] at hbm_out₃; rw [out3M2Raw_eq, out3M2_split_eq.1] at hbm_out₃
  have hg_w₃ : gamma interp S g (encMsg st₃ (randTerm (tr₃.length + 1) cl₃)
      (Spqr.spqrSend st₃.spqr (randTerm (tr₃.length + 1) cl₃)).2.1 (randTerm tr₃.length 32)) = body3M2Bytes := by
    obtain ⟨_, ht_w, htag_w⟩ := hbm_out₃.2
    rw [List.singleton_injective ht_w]; exact (List.cons.inj htag_w).2.symm
  have hg_wire₃ := (append_inj_of_right_len (gamma_computeMac_len8 S g hReal _ _ _ _)
    out3M2_split_eq.2.2.2.2.2 (by simpa [encMsg, gamma_concat] using hg_w₃.trans out3M2_split_eq.2.1)).1
  set trE₃ := encTrCl tr₃ "bob" stH₃ st₃ cl₃
  rw [hnext₃] at hswf₄ hm₄
  have hnet_trE₃ : NetPubMac W L trE₃ := netPubMac_encTrCl hnet₃
    ⟨by dsimp only [tr₃, tr₂, tr₁, tr₀] at hlen₃ hlen_trB hlen₂ hlen_trE₁ hlen₁ hlen_trA₀ htr₀_ge22 ⊢; omega,
     by dsimp only [tr₃, tr₂, tr₁, tr₀] at hlen₃ hlen_trB hlen₂ hlen_trE₁ hlen₁ hlen_trA₀ htr₀_ge22 ⊢; omega⟩
    (Or.inr hg_wire₃)
  have hno_trE₃ : NoSkippedKeys trE₃ := noSkippedKeys_encTrCl (noSkippedKeys_runSteps_invisible hinv₃ hno_trB)
  have halice_trE₃ : ∀ i st, trE₃.at? i = some (StT "alice" st) →
      ¬ PubMac W L st.rk ∧ ∀ c ∈ st.recv, ¬ PubMac W L c.chainKey := fun i st hat => by
    dsimp only [trE₃] at hat; rw [encTrCl_trState_eq] at hat; split at hat
    · simp [StT] at hat
    · rw [runSteps_invisible_at?_trState hinv₃] at hat; exact halice_trB i st hat
  -- Step 4 (`ev4_m2`, `alice recv`) -> `PubMac` contradiction
  obtain ⟨pre₄, s₄, ss₅, _, _, rfl, rfl, hinv₄, hrm₄, _⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev4_m2.exit = some (0, pt3M2Raw)) hm₄
  obtain ⟨hswf_pre₄, _, _, _⟩ := (stepsWF_append pre₄ (s₄ :: ss₅) trE₃).mp hswf₄
  obtain ⟨hnet₄, _⟩ := netPubMac_and_len_runSteps_invisible hinv₄ hswf_pre₄ hnet_trE₃
  exact step4_aliceRecv_absurd hinv₄ hnet₄ hno_trE₃ halice_trE₃ hrm₄

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealNoExplains
